import Meta.Num
import Sylvanite.Witness.NizkGrind
import Sylvanite.Witness.NizkKeyGame
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Final.LazySame
/-! The attack of Witness/NizkGrind.lean on the key proof, for each number of grinding bits up to 64 that meets `Odds`. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Witness.Cheat
open Params Suite Seeding Final Final.Scheme Final.Model Bridge Privacy Nizk Consts
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
open Classical

section
variable {F St X Con Grp : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq g g' : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

/-- Another rule for the nonce. -/
def regrind (gr : X → Bool) (pos : X → Option (List ℕ)) : TailB F St X Con Grp m k l η nz ρ nb dq :=
  { T with grind := gr, pos := pos }

theorem regrind_self {gr pos} (h : T.grind = gr) (h' : T.pos = pos) : regrind T gr pos = T := by
  subst h h'; rfl

theorem regrind_wf {gr pos} (wf : T.Wf g) (h : PosOk gr pos T.logN l g') : (regrind T gr pos).Wf g' :=
  { wf with pos := h }
end

theorem repair_isSome {q : ℕ} [Fact q.Prime] {St X Con Grp : Type} [Inhabited X] [Fintype Con]
    [Fintype Grp] {m k l η J₀ J₁ ρ nb dq bits z₀ z₁ : ℕ}
    (T : TailB (ZMod q) St X Con Grp m k l η (J₀ + J₁) ρ nb dq)
    (hz : ∀ st z, T.front.zok st z = true → (encZ z₀ z₁ z).isSome) (Z gr st W r) (xs : List X) (i)
    (hx : xs.length = i + 1) (hi : i < T.iop.n)
    (h : T.iop.ok st ((aim T.iop (repair T Z) gr).transcript st W r xs) xs = true) :
    (TailB.encMsg bits z₀ z₁ i (repair T Z st W r xs)).isSome := by
  match xs, hx, hi with
  | [_], hx, _ => obtain rfl : i = 0 := by simpa using hx
                  rfl
  | [x₀, x₁], hx, _ =>
    obtain rfl : i = 1 := by simpa using hx
    exact hz st _ h
  | [_, _, _], hx, _ => obtain rfl : i = 2 := by simpa using hx
                        rfl
  | _ :: _ :: _ :: _ :: _, hx, hi => exact absurd (show i < 3 from hi) (by simp at hx; omega)

variable (k) in
/-- Tail B of the key proof with `g` grinding bits. -/
noncomputable def ground (H : Hashes P) (g : ℕ) (A : P.MatA) :
    TailB (ZMod P.q) (PubKey H) (Raw k.B) (Fin k.nc) (Fin k.nr) k.nr k.k k.l k.η (k.J + 0) k.ρ k.nb k.dq :=
  regrind (underA k H A) (Raw.grind g) (Raw.pos g k.logD k.l)

theorem ground_self (H A) : ground k H k.g A = underA k H A :=
  regrind_self _ (by simp only [underA, pull, KeyCfg.tail, TailB.ofStreams])
    (by simp only [underA, pull, KeyCfg.tail, TailB.ofStreams])

variable (C k) in
/-- The key verifier with `g` grinding bits in place of `k.g`. -/
noncomputable def grinding (g : ℕ) : KeyVerifier C k := fun A => whole (ground k C.hashes g A).iop

variable (C k) in
noncomputable def patcher (g : ℕ) (S : Finset ℕ) (Z : Polynomial (ZMod P.q)) (A : P.MatA) :=
  aim (ground k C.hashes g A).iop (repair (ground k C.hashes g A) Z)
    (inside (Raw.grind g) (Raw.pos g k.logD k.l) S)

/-- Bounds on the sizes, and the inequality by which a nonce passes `g` grinding bits and opens only positions among `dq`
given ones with probability at least `2^-E`. -/
structure Odds (k : KeyCfg P) (g E : ℕ) : Prop where
  g_le : g ≤ 64
  E_le : 32 ≤ E ∧ E ≤ 210
  n : k.η * (k.nr + k.ρ * k.nb + k.ρ) + k.ρ * (k.J + k.nc) ≤ 2 ^ 20
  l : k.l ≤ 26 ∧ 2 * k.l ≤ 2 ^ k.logD
  dq : k.dq < 2 ^ k.logD
  hit : (2 ^ (250 - E) + 1) * (2 ^ g * (2 ^ k.logD).fast_choose k.l) ≤ k.dq.fast_choose k.l * 2 ^ 250

variable {a g E : ℕ} (ok : k.Ok num(level) a) (o : Odds k g E)
include ok o

theorem ground_wf (H A) : (ground k H g A).Wf g :=
  regrind_wf _ (pull_wf _ (·, A) (ok.wf H)) (by
    simp only [underA, pull, KeyCfg.tail, TailB.ofStreams]
    exact Raw.posOk o.g_le ok.num.logN_le (by have := ok.blocks; omega))

theorem ground_patch (H) : ∃ S Z, S ⊆ Finset.range (2 ^ k.logD) ∧ S.card = k.dq ∧
    ∀ A, Patch (ground k H g A) S Z := by
  have e : ∀ A, (ground k H g A).logN = k.logD ∧ (ground k H g A).pt = (k.tail H).pt ∧
      (ground k H g A).sumΩ = (k.tail H).sumΩ := fun A => by
    refine ⟨?_, ?_, funext fun p => ?_⟩ <;>
      simp only [TailB.sumΩ, ground, regrind, underA, pull, KeyCfg.tail, TailB.ofStreams]
  obtain ⟨S, Z, hS, hc, h1, h2, h3⟩ := exists_patch _ (ground_wf ok o H 0) ((e 0).1 ▸ o.dq)
  rw [(e 0).1] at hS; rw [(e 0).2.1] at h2; rw [(e 0).2.2] at h3
  exact ⟨S, Z, hS, hc, fun A => ⟨h1, by rw [(e A).2.1]; exact h2, by rw [(e A).2.2]; exact h3⟩⟩

theorem inside_odds {S : Finset ℕ} (hS : S ⊆ Finset.range (2 ^ k.logD)) (hc : S.card = k.dq) :
    (2 ^ E)⁻¹ ≤ Pr (U (Raw k.B)) fun x => inside (Raw.grind g) (Raw.pos g k.logD k.l) S x = true := by
  have hB : k.l * 256 + 1 ≤ 17 * k.B := by have := ok.blocks; omega
  have φ : Pr (U (Raw k.B)) (fun x => Raw.grind g x = true ∧ Raw.pos g k.logD k.l x = none) ≤
      (2 ^ 250)⁻¹ := by
    refine (Raw.pos_none o.g_le ok.num.logN_le hB).trans ((mul_le_of_le_one_right' (Pr_le_one ..)).trans ?_)
    have : (k.l : ℝ≥0∞) / 2 ^ k.logD ≤ 2⁻¹ := by simpa using div_le_inv_of_nat (z := 2) o.l.2
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' this _)) ?_
    have := div_le_inv_of_nat (x := k.l) (y := 2 ^ 256) (z := 2 ^ 250)
      ((Nat.mul_le_mul_left _ o.l.1).trans (by norm_num))
    rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow] at this
  have h := inside_ge (Raw.posOk o.g_le ok.num.logN_le hB) hS ok.l_le
    (Raw.grind_true o.g_le (by omega)) φ
  refine (ENNReal.add_le_add_iff_right (a := (2 ^ 250)⁻¹) (by simp)).1 (le_trans ?_ h)
  have hit := o.hit
  rw [← Nat.choose_eq_fast_choose] at hit
  have p : 0 < 2 ^ g * (2 ^ k.logD).choose k.l := Nat.mul_pos (by positivity) (Nat.choose_pos ok.l_le)
  have e : ((2 : ℝ≥0∞) ^ E)⁻¹ = 2 ^ (250 - E) * (2 ^ 250)⁻¹ := by
    rw [show 250 = 250 - E + E by have := o.E_le; omega, pow_add, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, Nat.add_sub_cancel, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [e, hc, ← add_one_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast p.ne')) (.inl (ENNReal.natCast_ne_top _)),
    mul_right_comm, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp)]
  exact_mod_cast hit

theorem patcher_forges {S Z} (hS : S ⊆ Finset.range (2 ^ k.logD)) (hc : S.card = k.dq)
    (hZ : ∀ A, Patch (ground k C.hashes g A) S Z) (pk A) :
    Forges (grinding C k g A) (Sendable (C.pkCodec k) k.l k.logD) (forger (patcher C k g S Z A) pk 0)
      pk 0 (1 - 2 ^ 32 * (2 ^ E)⁻¹ / 2 + 4 * (2 ^ 200)⁻¹) := by
  have wf := ground_wf ok o C.hashes A
  have : Inhabited (KeyMsg k) := ⟨.z 0⟩
  have : Inhabited (ZMod P.q) := ⟨0⟩
  refine ⟨fun H π e => ⟨(aim_sound (repair_works wf (hZ A) pk 0).1 (wf.pos.opens ok.num.l_pos) e).2
    (repair_works wf (hZ A) pk 0).2, aim_sendable (c := C.pkCodec k) rfl le_rfl
      (fun x S e => (wf.pos.shape x S e).1) (repair_isSome _ (fun st z hz => ?_) _ _) e⟩, fun L hL => ?_⟩
  · simp only [ground, regrind, underA, pull, KeyCfg.tail, TailB.ofStreams] at hz
    exact encZ_isSome hz
  have key : ∀ a b l B : ℕ, 256 * (a + b + l) + 1 ≤ 17 * B → a + b ≤ 2 ^ 20 → a * 256 ≤ 17 * B ∧
    b * 256 ≤ 17 * B ∧ a ≤ 2 ^ 20 ∧ b ≤ 2 ^ 20 := by omega
  obtain ⟨k1, k2, k4, k5⟩ := key _ _ _ _ ok.blocks o.n
  have u : ∀ {a b : ℕ}, a ≤ b → ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ := fun h =>
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h)
  have v : ∀ n : ℕ, n ≤ 2 ^ 20 → (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ 200)⁻¹ := fun n h => by
    have := div_le_inv_of_nat (x := n) (y := 2 ^ 256) (z := 2 ^ 200)
      ((Nat.mul_le_mul_left _ h).trans (by norm_num))
    rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have h4 := ok.num.fresh_le.trans (u (show 200 ≤ num(digestBits) by norm_num))
  have hΓ : Pr (U (Raw k.B)) (fun x => (ground k C.hashes g A).decΓ x = none) ≤ (2 ^ 200)⁻¹ := by
    simp only [ground, regrind, underA, pull, KeyCfg.tail, TailB.ofStreams]
    exact (Raw.mat_none ok.num.bits_le ok.num.le_q (TailB.rowIx k.nr k.ρ k.nb) k1).trans (v _ k4)
  have hβ : Pr (U (Raw k.B)) (fun x => (ground k C.hashes g A).decβ x = none) ≤ (2 ^ 200)⁻¹ := by
    simp only [ground, regrind, underA, pull, KeyCfg.tail, TailB.ofStreams]
    exact (Raw.mat_none (n := k.J + 0 + k.nc) ok.num.bits_le ok.num.le_q finSumFinEquiv k2).trans (v _ k5)
  have hz : ∀ x, (ground k C.hashes g A).front.zok pk ((ground k C.hashes g A).front.proj pk x 0) = true :=
    fun x => by
      have : (ground k C.hashes g A).front.proj pk x 0 = 0 := by
        funext r
        simp only [ground, regrind, underA, pull, KeyCfg.tail, TailB.ofStreams, Front.proj,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Front.ofProj]
        refine Fin.addCases (fun i => ?_) (fun i => i.elim0) r
        rw [Fin.addCases_left]; simp [Proj.b, KeyLayout.guard]
      rw [this]
      simp [ground, regrind, underA, pull, KeyCfg.tail, TailB.ofStreams, Front.ofProj, Proj.zok]
  refine (repair_fails (S := S) (Z := Z) wf hΓ hβ hz L hL).trans ?_
  have m := miss_le (n := 2 ^ 32) (inside_odds ok o hS hc) (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul' le_rfl (u o.E_le.1)).trans_eq (ENNReal.mul_inv_cancel (by simp) (by simp)))
  rw [Nat.cast_pow, Nat.cast_ofNat] at m
  rw [KeyCfg.card_digest, ZMod.card]
  refine (add_le_add (add_le_add le_rfl m) (add_le_add h4 (u (show 200 ≤ num(digestBits) by norm_num)))).trans_eq ?_
  ring

/-! ### Reading few blocks per nonce -/

omit ok o

variable (β : Bridge Final.Bytes Block (C.seeded c k).Q (C.seeded c k).R) in
noncomputable def thrifty : ∀ q : (C.seeded c k).Q,
    Comp Final.Bytes (RB Final.Bytes Block) ((C.seeded c k).R q)
  | .inl (.inr (.inr (.inr (.query h n)))) => askNonce k.B (domOf C 0x80) 0 h n
  | q => β.read q

variable (β : Bridge Final.Bytes Block (C.seeded c k).Q (C.seeded c k).R) in
noncomputable def thriftyFn (O : Final.Bytes → Block) : ∀ q : (C.seeded c k).Q, (C.seeded c k).R q
  | .inl (.inr (.inr (.inr (.query h n)))) => nonceFn O k.B (domOf C 0x80) 0 h n
  | q => β.typedFn O q

theorem eval_thrifty (β : Bridge Final.Bytes Block (C.seeded c k).Q (C.seeded c k).R) (O q) :
    (thrifty β q).eval (R := RB Final.Bytes Block) O =
    PMF.pure (thriftyFn β O q) := by
  rcases q with (_ | _ | _ | _ | _) | _
  all_goals first | exact eval_askNonce .. | exact eval_of_val (β.val_read O _)

theorem nonce_zero {O B dom logN l h n} (hl : l ≤ num(17 * nonceBlocks / 256)) {x : Raw B}
    (hx : ∀ j : Fin B, x 0 j = O (nonceAt dom h n j) ∧ Used (nonceAt dom h n j)) (g) :
    Raw.grind g (nonceFn O B dom 0 h n) = x.grind g ∧
      Raw.pos g logN l (nonceFn O B dom 0 h n) = x.pos g logN l := by
  have m : ∀ j : Fin B, mask O (nonceAt dom h n j) = x 0 j := fun j =>
    (if_pos (hx j).2).trans (hx j).1.symm
  have e : ∀ i, i / 17 < num(nonceBlocks) → (nonceFn O B dom 0 h n).stream 0 i = x.stream 0 i := fun i hi => by
    simp only [Raw.stream, Hash.flat, Sampler.extend]
    split
    · rename_i hb
      rw [← m ⟨_, hb⟩, nonceFn, if_pos (by simp [Sampler.low, Nat.mod_one])]
      rcases eq_or_ne (i / 17) 0 with e | e
      · simp only [e, Function.update_self]
      · simp only [Function.update_of_ne e, if_pos hi]
    · rfl
  exact ⟨by rw [Raw.grind, e 0 (by norm_num)]; rfl, (Sampler.reads_queries g logN l).run_congr
    fun i hi => e i (by simp only [Sampler.cap] at hi; omega)⟩

theorem inside_congr {X : Type} {gr : X → Bool} {pos S x y} (h : gr x = gr y) (h' : pos x = pos y) :
    inside gr pos S x = inside gr pos S y := by simp only [inside, h, h']

theorem read_strings {Q : Type} {R : Q → Type} (β : Bridge Final.Bytes Block Q R) (q) :
    (β.read q).QBound (Fintype.card (β.I q)) := by
  have : ∀ l, (β.readList q l).QBound l.length := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih => exact Cost.query' (fun _ => ih.map _) (by simp; omega)
  exact ((this Finset.univ.toList).map _).mono (by simp)

variable (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)

include s z in
theorem thrifty_same (g S Z mat O) :
    ((forgeKey c mat fun A => forger (patcher C k g S Z A) ⟨(0 : Digest), mat⟩ 0).subst
      (thrifty (bridge h (proofBytes h f)))).eval (R := RB Final.Bytes Block) O =
    ((forgeKey c mat fun A => forger (patcher C k g S Z A) ⟨(0 : Digest), mat⟩ 0).subst
      (bridge h (proofBytes h f)).read).eval (R := RB Final.Bytes Block) O := by
  refine SameLaw.subst (eval_thrifty _ O) (fun q => eval_of_val ((bridge h (proofBytes h f)).val_read O q))
    (Near.lift (SameLaw.bind (.ask rfl) fun r => ?_))
  split
  swap; · exact .pure _
  rename_i A _
  refine SameLaw.map (Near.liftPk ((SameLaw.coin _).bind fun r => same_prove (P := patcher C k g S Z A) (enc := fun _ _ => True)
    (H := fun q => thriftyFn (bridge h (proofBytes h f)) O (.inl (.inr (.inr q))))
    (H' := fun q => (bridge h (proofBytes h f)).typedFn O (.inl (.inr (.inr q))))
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ => rfl, fun d n hn => ?_⟩
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.pk.2.2), show 3 ≤ 2 ^ 32 by decide, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2, fun _ _ _ _ _ _ _ _ => trivial⟩ ..)) _
  have := nonce_zero (O := O) (B := k.B) (dom := domOf C 0x80) (logN := k.logD) (h := d) (n := n)
    (x := (bridge h (proofBytes h f)).typedFn O (.inl (.inr (.inr (.inr (.query d n)))))) z.pk.2.1
    (fun j => by
      have e : (C.pkCodec k).toWire.str (B := k.B) ⟨.inr (.query d n), (0, j)⟩ =
          some (nonceAt (domOf C 0x80) d n j) := if_pos ⟨hn, j.2.trans_le z.pk.1, rfl⟩
      refine ⟨?_, used_pk h s e⟩
      change O (((C.pkCodec k).toWire.str (B := k.B) ⟨.inr (.query d n), (0, j)⟩).getD _) = _
      rw [e]; rfl) g
  exact ⟨inside_congr this.1 this.2, this.2⟩

include z in
theorem thrifty_count (hw : ∀ q, Fintype.card ((bridge h (proofBytes h f)).I q) ≤ 2 ^ 32) (g S Z mat) :
    ((forgeKey c mat fun A => forger (patcher C k g S Z A) ⟨(0 : Digest), mat⟩ 0).subst
      (thrifty (bridge h (proofBytes h f)))).QBound (2 ^ 41) := by
  have rd := fun q => read_strings (bridge h (proofBytes h f)) q
  refine asks_lift (Asks.bind (n := 2 ^ 32) (m := 2 ^ 41 - 2 ^ 32)
    (Asks.ask (Asks.ask (ι := thrifty _) (q := .inl (.inl (.expA (0 : Digest)))) ((rd _).mono (hw _)))) (fun r => ?_) (by norm_num))
  split
  swap; · exact .pure ..
  rename_i A _
  let ι := onPk (Z := C.seeded c k) (thrifty (bridge h (proofBytes h f)))
  have nonce : ∀ d r t, Asks ι ((patcher C k g S Z A).findNonce romOracle d r t) (num(nonceBlocks + 1) * r) := by
    intro d r
    induction r with
    | zero => exact fun _ => .pure ..
    | succ r ih =>
      refine fun t => Asks.bind (n := num(nonceBlocks + 1)) (m := num(nonceBlocks + 1) * r)
        (Asks.ask (askNonce_cost (a := 1) fun _ _ => le_rfl)) (fun x => ?_) (by omega)
      split
      exacts [.pure .., ih _]
  refine Asks.map (asks_pk (Asks.bind (Asks.coin _) (fun r => weighted_prove (G := gradedAsks ι)
    (O := romOracle) (a := 2 ^ 32) (b := num(nonceBlocks + 1) * 2 ^ 32)
    (fun q => Asks.ask ((rd (.inl (.inr (.inr (.inl q))))).mono
      (Fintype.card_congr (Equiv.refl Unit)).le))
    (fun i d => Asks.ask ((rd (.inl (.inr (.inr (.inr (.chal i d)))))).mono (hw _)))
    (patcher C k g S Z A) (fun d => nonce d _ 0) _ _ r) ?_)) _
  have : 2 ^ k.logD ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) z.pk.2.2
  change 0 + (2 * 2 ^ k.logD + 3 * _ + _ + 1) ≤ _
  omega

theorem odds_le (hE : 32 ≤ E ∧ E ≤ 210) : (1 : ℝ≥0∞) / 2 ^ (E - 30) ≤
    1 - (1 - 2 ^ 32 * (2 ^ E)⁻¹ / 2 + 4 * (2 ^ 200)⁻¹ + 1 / 2 ^ 200) := by
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 32 := ⟨E - 32, by omega⟩
  have he : e ≤ 178 := by omega
  rw [show e + 32 - 30 = e + 2 by omega]
  have x1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
  have x2 : (2 : ℝ) ^ e ≤ 2 ^ 178 := pow_le_pow_right₀ one_le_two he
  have y : (2 : ℝ≥0∞) ^ 32 * (2 ^ (e + 32))⁻¹ / 2 ≤ 1 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_one, pow_add]
    field_simp; linarith
  refine ENNReal.le_sub_of_add_le_right (by finiteness) ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_sub_of_le y one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, pow_add]
  generalize (2 : ℝ) ^ e = x at x1 x2
  field_simp
  nlinarith

variable {T : Setting C (proofs C.hashes c k)} (hW : T.W = C.wire c k)
  (hβ : T.β = bridge h (proofBytes h f))
  (hA : Pr (PMF.uniformOfFintype (C.full c k).H.RA) (fun r => C.toA r = none) ≤ 1 / 2 ^ 200)
include ok o s z hW hβ hA

/-- With `2^41` hash calls, a key without a witness is accepted with probability at least `2^(30 - E)`. -/
theorem grinding_lost (hw : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32) {mat}
    (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨mat, A⟩ ∧ T.Good w) :
    ∃ gen : Comp Final.Bytes (RB Final.Bytes Block) (Option Final.Bytes), gen.QBound (2 ^ 41) ∧
      1 / 2 ^ (E - 30) ≤ keyLoss T (grinding C k g) (keyLoader gen fun b => [.full b none]) := by
  obtain ⟨S, Z, hS, hc, hZ⟩ := ground_patch ok o C.hashes
  refine ⟨_, thrifty_count h f z (hβ ▸ hw) g S Z mat, le_trans (odds_le o.E_le) (keyAdv_ge hW h f s hA
    (fun A => patcher_forges ok o hS hc hZ _ A) hm
    fun O => hβ ▸ thrifty_same h f s z g S Z mat O)⟩

end Sylvanite.Witness.Cheat
