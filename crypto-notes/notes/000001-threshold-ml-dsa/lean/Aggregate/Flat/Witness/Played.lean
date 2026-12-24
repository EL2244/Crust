import Aggregate.Flat.Main
import Fips204.Main

/-! # The game of flat Moraine is played to its end

Honest keys and signatures give an accepted proof, and whoever names a claim with valid signatures that were never asked
for wins the game. So the bound cannot lose its terms on ML-DSA-65. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Form Aggregate.Hashed
open scoped ENNReal
open Fips204 (real Bound ml65 keyGenInternal signInternal verifyInternal expandA pkDecode)

/-- **An honest run.** Up to 1,024 keys come from key generation, and each signer's signature from signing, under one bound
that stops SampleInBall within 264 bytes. Then some prover's proof is accepted but for a chance of 2^-35. -/
def HonestRun : Prop := ∀ (b : Bound) (x : Claim) (ξ sk rnd sig : ℕ → Bytes), b.ball ≤ 264 → x.keys.length ≤ 1024 →
  x.signers.Nonempty → x.signers ⊆ range x.keys.length →
  (∀ i < x.keys.length, keyGenInternal ml65 real b (ξ i) = some (x.key i, sk i)) →
  (∀ i ∈ x.signers, signInternal ml65 real b (sk i) (x.message i) (rnd i) = some (sig i)) →
  Completes system x (2 ^ 32) (1 / 2 ^ 35)

/-- **The game is won by a forger of signatures.** A program `pick` gets the honest keys and names a claim, with no call to
the signers. Some adversary with 2^32 calls of the hash wins with `1 - 2^-35` times the chance that the claim has fit size and
valid signatures, and that an honest key is among its signers. -/
def Won : Prop := ∀ b U (pick : (Fin U → Bytes) → Closed Claim), ∃ A : (form b).Adversary U, Hashes A (2 ^ 32) ∧
  (1 - 1 / 2 ^ 35) * chance (do
    let keys ← each U fun _ => (mldsa65 real b).keygen
    let x ← pick (Form.pub keys)
    pure (x.Sized ∧ x.Signed ∧ ∃ i ∈ x.signers, ∃ u, x.key i = Form.pub keys u)) ≤ advantage A.machine

/-- An adversary among two honest keys. It asks key 0 to sign `m₀`, corrupts key 1, names a submission from both answers, and
runs the prover `P` on the hash. -/
def scripted {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} (m₀ : Bytes)
    (pick : (Fin 2 → Γ.PK) → Option Γ.Sig → Γ.SK → Closed F.Sub)
    (P : F.Sub → Prog F.proof.In (fun _ => F.proof.Out) F.proof.Pf) : F.Adversary 2 := fun pk _ _ =>
  .ask (.inl (.sign 0 m₀)) fun s => .ask (.inl (.corrupt 1)) fun k => (inside (pick pk s k)).bind fun o =>
    ((P o).via fun c => call (Sum.inr c)).bind fun π => .ret (o, π)
/-- **The moves of the game.** The request is answered by the signer and the corruption by the secret key, and neither bars a
win on another message under key 0. The adversary keeps within 2^32 calls of the hash. -/
def Moves : Prop := ∃ P : Claim → Prog system.In (fun _ => system.Out) system.Pf, ∀ b m₀ pick,
  Hashes (scripted (F := form b) m₀ pick P) (2 ^ 32) ∧
  (1 - 1 / 2 ^ 35) * chance (do
    let keys ← each 2 fun _ => (mldsa65 real b).keygen
    let s ← (mldsa65 real b).sign (keys 0).2 m₀
    let x : Claim ← pick (Form.pub keys) s (keys 1).2
    pure (x.Sized ∧ x.Signed ∧ ∃ i ∈ x.signers, x.key i = Form.pub keys 0 ∧ x.message i ≠ m₀)) ≤
    advantage (scripted (F := form b) m₀ pick P).machine

theorem paired_expands {b : Bound} {ξ pk sk : Bytes} (h : keyGenInternal ml65 real b ξ = some (pk, sk)) :
    pk.length = 1952 ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome := by
  have c := (Fips204.correct ml65 (.inr (.inl rfl)) real b pk sk).1 ξ h
  obtain ⟨A, hA, -, -, -, e, -⟩ := c.2.2
  have l : (Fips204.skDecode ml65 sk).rho.length = 32 := by
    have : sk.length = 4032 := c.2.1
    simp [Fips204.skDecode, Fips204.part, this]
  refine ⟨c.1, b, ?_⟩
  have r : (pkDecode ml65 pk).1 = (Fips204.skDecode ml65 sk).rho := by
    rw [e, Fips204.pkDecode, Fips204.pkEncode]
    exact List.take_left' l
  rw [r, Option.mem_def.1 hA]
  rfl

theorem honestRun : HonestRun := fun b x ξ sk rnd sig hb h1 h2 h3 hk hs => by
  refine accepted x sig ⟨h1, h2, h3, fun pk hpk => ?_⟩ fun i hi => ⟨b, hb, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpk
    have := hk i hi
    rw [Claim.key, List.getD_eq_getElem _ _ hi] at this
    exact paired_expands this
  · have c := Fips204.correct ml65 (.inr (.inl rfl)) real b (x.key i) (sk i)
    have k := c.1 (ξ i) (hk i (mem_range.1 (h3 hi)))
    exact (c.2 k.2.1 k.2.2 _ _ [] [] _).2.1 (hs i hi)

section
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
theorem serve_hash {β : Type} (P : Prog F.proof.In (fun _ => F.proof.Out) β) (log) :
    (P.via fun c => (call (Sum.inr c) : Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) _)).serve
      (keeps fun _ => unif F.proof.Out) log = P.serve F.proof.oracle log := by
  induction P generalizing log with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun a => ih a log)
  | ask c k ih => exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
theorem calls_hash {β : Type} {P : Prog F.proof.In (fun _ => F.proof.Out) β} {n} (h : P.Calls (fun _ => true) n) :
    (P.via fun c => (call (Sum.inr c) : Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) _)).Calls
      (·.isRight) n := by
  induction P generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun a => ih a (h a)
  | ask c k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩

theorem scale {β : Type} (p : Closed β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : c * wp p f = wp p fun a => c * f a := by
  have := wp_tsum p (fun _ : Unit => c) fun _ => f
  simpa using this.symm
theorem le_mean {β : Type} (μ : PMF β) {c : ℝ≥0∞} {f : β → ℝ≥0∞} (e : ∀ a, c ≤ f a) : c ≤ ∑' a, μ a * f a := by
  calc c = ∑' a, μ a * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun a => mul_le_mul_right (e a) _

theorem moves_of {ε : ℝ} (h0 : 0 ≤ 1 - ε) (m₀ pick P) (good : (Fin 2 → Γ.PK) → F.Sub → Prop)
    (h : ∀ pk o T s, good pk o → (1 - ε ≤ chance (do
      let (π, log) ← (P o).serve F.proof.oracle fun _ => none
      let (ok, _) ← (F.proof.verify (F.stmt T s o) π).serve F.proof.oracle log
      pure ok)) ∧ F.admitted T [] o ∧ ∃ e ∈ F.asserts o, e.1 = pk 0 ∧ e.2 ≠ m₀) :
    (1 - ε) * chance (do
      let keys ← each 2 fun _ => Γ.keygen
      let s ← Γ.sign (keys 0).2 m₀
      let o ← pick (Form.pub keys) s (keys 1).2
      pure (good (Form.pub keys) o)) ≤ advantage (scripted (F := F) m₀ pick P).machine := by
  rw [advantage_eq, chance_eq, ← ENNReal.toReal_ofReal h0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
  simp only [onTables, bind_eq, pure_eq, wp_bind, wp_ret]
  rw [scale]
  refine wp_mono _ fun keys => ?_
  rw [scale]
  refine le_mean _ fun T => le_mean _ fun s => ?_
  simp only [play, scripted, Adversary.machine, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, serve_bind, serve_ret, serve_ask, keeps,
    call_bind, ask_bind, Form.host, serve_inside, bind_assoc', ret_bind, inside_closed, serve_hash, oracle_behind]
  refine wp_mono _ fun sig => ?_
  rw [scale]
  refine wp_mono _ fun o => ?_
  by_cases g : good (Form.pub keys) o
  · obtain ⟨hc, ha, e, he, hu, hm⟩ := h _ o T s g
    rw [chance_eq] at hc
    rw [ind_true g, mul_one]
    refine (ENNReal.ofReal_le_of_le_toReal hc).trans ?_
    simp only [bind_eq, pure_eq, wp_bind, wp_ret]
    exact wp_mono _ fun a => wp_mono _ fun r => ind_mono fun ok => ⟨0, e, ⟨ok, ha⟩, he, hu, by simp, by simpa using hm⟩
  · rw [ind_false g, mul_zero]
    exact zero_le

theorem won_of [Inhabited F.proof.Pf] {n : ℕ} {ε : ℝ} (pick : (Fin U → Γ.PK) → Closed F.Sub)
    (good : (Fin U → Γ.PK) → F.Sub → Prop) (h : ∀ pk o T s, good pk o → Completes F.proof (F.stmt T s o) n ε ∧
      F.admitted T [] o ∧ ∃ u, ∃ e ∈ F.asserts o, e.1 = pk u) :
    ∃ A : F.Adversary U, Hashes A n ∧ (1 - ε) * chance (do
      let keys ← each U fun _ => Γ.keygen
      let o ← pick (Form.pub keys)
      pure (good (Form.pub keys) o)) ≤ advantage A.machine := by
  let P (pk o T s) : Prog F.proof.In (fun _ => F.proof.Out) F.proof.Pf :=
    if g : good pk o then (h pk o T s g).1.choose else .ret default
  have hP (pk o T s) : (P pk o T s).Calls (fun _ => true) n := by
    simp only [P]
    split
    · exact (h pk o T s ‹_›).1.choose_spec.1
    · trivial
  refine ⟨fun pk T s => (inside (pick pk)).bind fun o => ((P pk o T s).via fun c => call (Sum.inr c)).bind fun π => .ret (o, π),
    fun pk T s => calls_mono (calls_bind (calls_inside _ _) fun o => calls_bind (b := 0) (calls_hash (hP pk o T s))
      fun _ => trivial) (by omega), ?_⟩
  rw [advantage_eq, chance_eq]
  rcases le_or_gt (1 - ε) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_ofReal h0.le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
  simp only [onTables, bind_eq, pure_eq, wp_bind, wp_ret]
  rw [scale]
  refine wp_mono _ fun keys => ?_
  rw [scale]
  refine le_mean _ fun T => le_mean _ fun s => ?_
  simp only [play, Adversary.machine, bind_eq, pure_eq, wp_bind, wp_ret, serve_bind, serve_ret, serve_inside, bind_assoc',
    ret_bind, inside_closed, serve_hash, oracle_behind]
  refine wp_mono _ fun o => ?_
  by_cases g : good (Form.pub keys) o
  · obtain ⟨hc, ha, u, e, he, hu⟩ := h _ o T s g
    have := (h _ o T s g).1.choose_spec.2
    rw [chance_eq] at this
    rw [ind_true g, mul_one]
    refine (ENNReal.ofReal_le_of_le_toReal (le_of_eq_of_le (by norm_num) this)).trans ?_
    simp only [P, dif_pos g, bind_eq, pure_eq, wp_bind, wp_ret]
    exact wp_mono _ fun a => wp_mono _ fun r => ind_mono fun ok => ⟨u, e, ⟨ok, ha⟩, he, hu, nofun, nofun⟩
  · rw [ind_false g, mul_zero]
    exact zero_le
end

theorem won : Won := by
  intro b U pick
  have : Inhabited (form b).proof.Pf := ⟨([] : List Iop.Word)⟩
  refine won_of (F := form b) (n := 2 ^ 32) (ε := 1 / 2 ^ 35) pick
    (fun pk (x : Claim) => x.Sized ∧ x.Signed ∧ ∃ i ∈ x.signers, ∃ u, x.key i = pk u) ?_
  rintro pk (x : Claim) T s ⟨h1, ⟨sig, h2⟩, i, hi, u, hu⟩
  have a : Completes system x (2 ^ 32) (1 / 2 ^ 35) := accepted x sig h1 h2
  refine ⟨a, trivial, u, (x.key i, x.message i), ?_, hu⟩
  exact List.mem_map.2 ⟨i, (mem_sort _).2 hi, rfl⟩

theorem moves : Moves := by
  have e (x : Claim) : ∃ P : Prog system.In (fun _ => system.Out) system.Pf, P.Calls (fun _ => true) (2 ^ 32) ∧
      (x.Sized ∧ x.Signed → (1 : ℝ) - 1 / 2 ^ 35 ≤ chance (do
        let (π, log) ← P.serve system.oracle fun _ => none
        let (ok, _) ← (system.verify x π).serve system.oracle log
        pure ok)) := by
    by_cases g : x.Sized ∧ x.Signed
    · obtain ⟨h1, sig, h2⟩ := g
      obtain ⟨P, a, c⟩ := accepted x sig h1 h2
      exact ⟨P, a, fun _ => le_of_eq_of_le (by norm_num) c⟩
    · exact ⟨.ret ([] : List Iop.Word), trivial, fun h => absurd h g⟩
  choose P hP hw using e
  refine ⟨P, fun b m₀ pick => ⟨fun pk T s => ?_, ?_⟩⟩
  · exact ⟨Nat.zero_le _, fun sig => ⟨Nat.zero_le _, fun k => calls_mono (calls_bind (calls_inside _ _) fun o =>
      calls_bind (b := 0) (calls_hash (F := form b) (hP o)) fun _ => trivial) (by simp)⟩⟩
  · refine moves_of (F := form b) (ε := 1 / 2 ^ 35) (by norm_num) m₀ pick P
      (fun pk (x : Claim) => x.Sized ∧ x.Signed ∧ ∃ i ∈ x.signers, x.key i = pk 0 ∧ x.message i ≠ m₀) ?_
    rintro pk (x : Claim) T s ⟨h1, h2, i, hi, hu, hm⟩
    refine ⟨le_of_eq_of_le (by norm_num) (hw x ⟨h1, h2⟩), trivial, (x.key i, x.message i), ?_, hu, hm⟩
    exact List.mem_map.2 ⟨i, (mem_sort _).2 hi, rfl⟩

end Aggregate.Flat
