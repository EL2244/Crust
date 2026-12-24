import Aggregate.Built.Witness.Toy
import Aggregate.Honest.Proof.Complete
/-! # A control: with matrices that test no inner proof the scheme is forged -/
noncomputable section
namespace Aggregate
open Classical Common Form
open scoped ENNReal

section
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
variable (Γ D) in
/-- The chance that `good` holds of an honest key and a uniform table. -/
def atKey (good : Γ.PK → D.Table → Prop) : ℝ := chance do
  let keys ← each 1 fun _ => Γ.keygen
  let T ← sample (unif D.Table)
  pure (good (keys 0).1 T)
/-- The adversary that registers one list and then calls the hash alone. -/
def registering (l : Γ.PK → F.List')
    (Q : Γ.PK → D.Table → F.Salt → Prog F.proof.In (fun _ => F.proof.Out) (F.Sub × F.proof.Pf)) : F.Adversary 1 :=
  fun pk T _ => .ask (.inl (.register (l (pk 0)))) fun σ => (Q (pk 0) T σ).via fun c => call (Sum.inr c)

omit [Fintype Place] in
theorem via_keeps {β : Type} (q : Prog F.proof.In (fun _ => F.proof.Out) β) (log) :
    (q.via (Q' := F.Call 1 ⊕ F.proof.In) (R' := Two Call.Answer fun _ => F.proof.Out) fun c => call (Sum.inr c)).serve
      (keeps fun _ => unif F.proof.Out) log = q.serve F.proof.oracle log := by
  induction q generalizing log with
  | ret a => rfl
  | draw μ k ih => simp only [Prog.via, serve_draw, ih]
  | ask x k ih => simp only [Prog.via, call_bind, serve_ask, ih]; rfl

omit [Fintype Place] in
theorem via_calls {β : Type} (o : F.Call 1 ⊕ F.proof.In → Bool) (q : Prog F.proof.In (fun _ => F.proof.Out) β) {n}
    (h : q.Calls (fun _ => true) n ∨ ∀ c, o (.inr c) = false) :
    (q.via (Q' := F.Call 1 ⊕ F.proof.In) (R' := Two Call.Answer fun _ => F.proof.Out) fun c => call (Sum.inr c)).Calls o n := by
  induction q generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h.imp_left fun h => h b)
  | ask x k ih =>
    rcases h with h | h
    · exact ⟨(Bool.toNat_le _).trans h.1, fun r => calls_mono (ih r (.inl (h.2 r)))
        (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
    · exact ⟨by simp [h], fun r => ih r (.inr h)⟩

omit [Fintype Place] in
theorem registering_calls (l : Γ.PK → F.List') (Q) {n} (h : ∀ pk T σ, Prog.Calls (fun _ => true) (Q pk T σ) n) :
    Hashes (registering l Q) n ∧
      ∀ pk T s, (registering l Q pk T s).Calls (· matches .inl (.sign ..) | .inl (.corrupt _)) 0 :=
  ⟨fun _ _ _ => ⟨Nat.zero_le _, fun _ => via_calls _ _ (.inl (h _ _ _))⟩,
    fun _ _ _ => ⟨le_rfl, fun _ => via_calls _ _ (.inr fun _ => rfl)⟩⟩

theorem registering_wins (l : Γ.PK → F.List') (hl : ∀ pk, ¬ F.hashed (l pk)) (Q) (good : Γ.PK → D.Table → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ pk T s₀ σ, good pk T → c ≤ chance (do
      let (a, log) ← (Q pk T σ).serve F.proof.oracle fun _ => none
      let (ok, _) ← (F.proof.verify (F.stmt T s₀ a.1) a.2).serve F.proof.oracle log
      pure (ok ∧ F.admitted T [(l pk, σ)] a.1 ∧ ∃ m, (pk, m) ∈ F.asserts a.1))) :
    c * atKey Γ D good ≤ advantage (registering l Q).machine := by
  rw [advantage_eq, atKey, chance_eq, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
  have mul {α : Type} (p : Closed α) (x : ℝ≥0∞) (f : α → ℝ≥0∞) : x * wp p f = wp p fun a => x * f a := by
    induction p with
    | ret a => rfl
    | draw μ k ih => simp only [wp_draw, ← ih, ← ENNReal.tsum_mul_left, mul_left_comm]
    | ask x _ => exact x.elim
  simp only [onTables, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  rw [mul]
  refine wp_mono _ fun keys => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun T => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  by_cases g : good (keys 0).1 T
  swap
  · simp [ind_false g]
  have mean {α : Type} (μ : PMF α) {x : ℝ≥0∞} {f : α → ℝ≥0∞} (h : ∀ a, x ≤ f a) : x ≤ ∑' a, μ a * f a :=
    le_trans (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]) (ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _)
  rw [ind_true g, mul_one]
  refine mean _ fun s₀ => ?_
  simp only [play, Adversary.machine, registering, bind_eq, pure_eq, map_eq, serve_ask, keeps, call_bind, ask_bind, ret_bind,
    via_keeps, host, if_neg (hl _), sample_bind, draw_bind, wp_draw, wp_bind, wp_ret, serve_bind, serve_ret, oracle_behind]
  refine mean _ fun σ => ?_
  have := h _ T s₀ σ g
  rw [chance_eq] at this
  refine (ENNReal.ofReal_le_of_le_toReal this).trans ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  exact wp_mono _ fun a => wp_mono _ fun b => ind_mono fun ⟨h1, h2, m, h3⟩ =>
    ⟨0, _, ⟨h1, h2⟩, h3, rfl, List.not_mem_nil, List.not_mem_nil⟩
end

namespace Built
open Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Iop.KeyLists Aggregate.Hashed
open Fips204 (real)

/-- **A broken circuit loses the game.** At toy matrices, which test no inner proof, an adversary that asks for no signature,
corrupts no key and calls the outer hash at most 2^34 times forges under an honest key whenever registration takes this key,
except with chance 2^-35. `Headline` and `OnRequest` hold at these matrices too, so it is `Premises` that parts them from the built circuit. -/
def Broken : Prop := ∀ sol b, SolverOk sol → let G := form (closedForm (Mod.Scheme.toy Nw) sol) b onRequest
  ∃ A : G.Adversary 1, Hashes A (2 ^ 34) ∧ (∀ pk T s, (A pk T s).Calls (· matches .inl (.sign ..) | .inl (.corrupt _)) 0) ∧
    (1 - 1 / 2 ^ 35 : ℝ) * atKey (mldsa65 real b) (moduleDigest Addr) (fun pk T => Taken T [(pk, 1)]) ≤ advantage A.machine

theorem broken_at (F : Mod.Scheme.Fixed Nw) (T pk σ b) (ht : Taken T [(pk, 1)])
    (hM : F.Ms 16 = CoreWit.stack (Mod.Compiled.pinOf Mod.Compiled.own 16).ly) (hF : Mod.Scheme.Fidelity F)
    (hC : ∀ (x : Outer.Claim) w, x.Formed → Outer.Relation F x w → Completes (Outer.opened F) x (2 ^ 34) (1 / 2 ^ 35)) :
    let G := form F b onRequest
    ∃ Q : Prog G.proof.In (fun _ => G.proof.Out) (G.Sub × G.proof.Pf), Q.Calls (fun _ => true) (2 ^ 34) ∧ ∀ s₀,
      (1 - 1 / 2 ^ 35 : ℝ) ≤ chance (do
        let (a, log) ← Q.serve G.proof.oracle fun _ => none
        let (ok, _) ← (G.proof.verify (G.stmt T s₀ a.1) a.2).serve G.proof.oracle log
        pure (ok ∧ G.admitted T [(.inl [(pk, 1)], σ)] a.1 ∧ ∃ m, (pk, m) ∈ G.asserts a.1)) := by
  intro G
  have hn : listSize (Mod.Scheme.build F [(pk, 1)] (mats T [(pk, 1)]) σ) = 1 := (listSize_build F (by decide) (by simp) _ _).1
  have ho := Outer.controls.2.1 F [(pk, 1)] (mats T [(pk, 1)]) σ ht.1
  obtain ⟨tail, hl, w, rel⟩ := Toy.rel_len F hM hF _ hn
  obtain ⟨com, hcom⟩ : ∃ com, com = Mod.Scheme.build F [(pk, 1)] (mats T [(pk, 1)]) σ := ⟨_, rfl⟩
  rw [← hcom] at hn ho rel
  obtain ⟨Pr, h1, h2⟩ := hC _ w ⟨ho, by
    show tail.length + 3 = 1 + innerCount 16 * Mod.entryLen (listSize com) + 32 * (Mod.Scheme.cz 16 + 24)
    rw [hl, hn]; decide +kernel⟩ rel
  let o (π : List Word) : Sub := ⟨[(pk, 1)], σ, com, .one [], 16 :: 0 :: 1 :: tail ++ Outer.bytesOf π⟩
  refine ⟨Pr.bind fun π => .ret (o π, ()), calls_bind (b := 0) h1 fun _ => trivial, fun s₀ => le_trans (le_trans (by norm_num) h2) ?_⟩
  have st (π) : G.stmt T s₀ (o π) = Outer.Claim.proved ⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ π :=
    (if_pos trivial).trans (congrArg (Outer.Claim.mk · com (.one []) _) hcom.symm)
  have as (π) : (pk, []) ∈ G.asserts (o π) := by
    refine List.mem_map.2 ⟨(0, []), ?_, rfl⟩
    refine List.mem_map.2 ⟨0, (mem_sort _).2 (mem_biUnion.2 ⟨0, mem_range.2 Nat.one_pos, ?_⟩), rfl⟩
    have el : Mod.entryLen 1 = 2 := by decide
    simp only [o, Sub.indices, Sub.entry, hn, el]
    exact mem_image.2 ⟨0, by show 0 ∈ (entryOf [0, 1]).bm; decide, rfl⟩
  simp only [chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  erw [serve_bind, wp_bind]
  refine wp_mono _ fun a => ?_
  erw [serve_ret, wp_ret]
  change _ ≤ wp ((G.proof.verify (G.stmt T s₀ (o a.1)) ()).serve G.proof.oracle a.2) _
  erw [st]
  exact wp_mono _ fun r => ind_mono fun h => ⟨h, ⟨.inl (.head _), ht⟩, _, as _⟩

theorem broken : Broken := by
  intro sol b hs G
  have key (pk T σ) : ∃ Q : Prog G.proof.In (fun _ => G.proof.Out) (G.Sub × G.proof.Pf), Q.Calls (fun _ => true) (2 ^ 34) ∧
      (Taken T [(pk, 1)] → ∀ s₀, (1 - 1 / 2 ^ 35 : ℝ) ≤ chance (do
        let (a, log) ← Q.serve G.proof.oracle fun _ => none
        let (ok, _) ← (G.proof.verify (G.stmt T s₀ a.1) a.2).serve G.proof.oracle log
        pure (ok ∧ G.admitted T [(.inl [(pk, 1)], σ)] a.1 ∧ ∃ m, (pk, m) ∈ G.asserts a.1))) := by
    by_cases ht : Taken T [(pk, 1)]
    · exact (broken_at _ T pk σ b ht rfl (Outer.Proof.closed.2 _ sol hs).1 (Outer.Proof.complete _ sol)).imp
        fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨.ret (⟨[], σ, Reader.cut [], .one [], []⟩, ()), trivial, fun h => (ht h).elim⟩
  choose Q h1 h2 using key
  have hn := registering_calls (F := G) (fun pk => .inl [(pk, 1)]) Q h1
  refine ⟨_, hn.1, fun pk T s => ?_, ?_⟩
  · refine (congrArg (Prog.Calls · _ 0) ?_).mp (hn.2 pk T s)
    funext x; rcases x with (x | x)
    · cases x <;> rfl
    · rfl
  have hc : (0 : ℝ) ≤ 1 - 1 / 2 ^ 35 := by norm_num
  generalize (1 - 1 / 2 ^ 35 : ℝ) = c at h2 hc ⊢
  exact registering_wins (F := G) (fun pk => .inl [(pk, 1)]) (fun _ h => by cases h) Q (fun pk T => Taken T [(pk, 1)]) c hc
    fun pk T s₀ σ g => h2 pk T σ g s₀
end Built
end Aggregate
