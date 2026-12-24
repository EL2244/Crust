import Refine.RimeEarned.Proof.Groups.Base
/-! # Loops on the coefficients of a vector -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Signed
section
variable {T σ : Type} [Inhabited T]
/-- A loop that writes coefficient p of a vector at turn p, from the value that stands there. -/
theorem flat_loop (v : σ → List (Array T 256#usize)) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
    (e : Usize) (s : σ) (he : e.val = 256 * (v s).length)
    (hs : ∀ (p : Usize) it it' (x : σ), p.val < e.val → nextOf it = ok (some p, it') → (v x).length = (v s).length →
      ((v x)[p.val / 256]!).val[p.val % 256]! = ((v s)[p.val / 256]!).val[p.val % 256]! →
      body (it, x) ⦃ r => ∃ y u, ∃ a : Array T 256#usize, P p.val u ∧ a.val = ((v x)[p.val / 256]!).val.set (p.val % 256) u ∧
        v y = (v x).set (p.val / 256) a ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, e⟩, s) ⦃ r => (v r).length = (v s).length ∧ ∀ p < e.val, P p ((v r)[p / 256]!).val[p % 256]! ⦄ := by
  refine index_loop body (fun k x => (v x).length = (v s).length ∧ (∀ p < k, P p ((v x)[p / 256]!).val[p % 256]!) ∧
    ∀ p, k ≤ p → ((v x)[p / 256]!).val[p % 256]! = ((v s)[p / 256]!).val[p % 256]!) _ _ e s (by simp)
    ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro p it it' x hp en ⟨hl, h1, h2⟩
    refine spec_mono (hs p it it' x hp en hl (h2 _ le_rfl)) ?_
    rintro _ ⟨y, u, a, hu, ha, hy, rfl⟩
    have key (j : ℕ) : ((v y)[j / 256]!).val[j % 256]! = if j = p.val then u else ((v x)[j / 256]!).val[j % 256]! := by
      rw [hy, get_set _ _ _ _ (by omega)]
      split_ifs with c d d
      · rw [ha, get_set _ _ _ _ (by simp; omega), if_pos (by rw [d])]
      · rw [ha, get_set _ _ _ _ (by simp; omega), if_neg (by omega), c]
      · exact absurd (by rw [d]) c
      · rfl
    refine ⟨_, rfl, by rw [hy, List.length_set, hl], fun j hj => ?_, fun j hj => by rw [key, if_neg (by omega), h2 j (by omega)]⟩
    rw [key]
    split_ifs with c
    exacts [c ▸ hu, h1 j (by omega)]
  · rintro it it' x en ⟨hl, h1, -⟩
    exact spec_mono (hd it it' x en) fun _ h => ⟨x, h, hl, h1⟩
/-- A loop that writes coefficient c of polynomial l at turn c, from the value that stands there. -/
theorem row_loop (v : σ → List (Array T 256#usize)) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
    (l : ℕ) (s : σ) (hl : l < (v s).length)
    (hs : ∀ (c : Usize) it it' (x : σ), c.val < 256 → nextOf it = ok (some c, it') → (v x).length = (v s).length →
      ((v x)[l]!).val[c.val]! = ((v s)[l]!).val[c.val]! →
      body (it, x) ⦃ r => ∃ y u, ∃ a : Array T 256#usize, P c.val u ∧ a.val = ((v x)[l]!).val.set c.val u ∧
        v y = (v x).set l a ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => ∃ a : Array T 256#usize, (∀ c < 256, P c a.val[c]!) ∧ v r = (v s).set l a ⦄ := by
  refine index_loop body (fun k x => ∃ a : Array T 256#usize, (∀ c < k, P c a.val[c]!) ∧ (∀ c, k ≤ c → a.val[c]! = ((v s)[l]!).val[c]!) ∧
    v x = (v s).set l a) _ _ _ s (by simp) ⟨(v s)[l]!, by simp, fun _ _ => rfl, by rw [getElem!_pos _ l hl, List.set_getElem_self]⟩ ?_ ?_
  · rintro c it it' x hc en ⟨a, h1, h2, h3⟩
    have hc : c.val < 256 := hc
    have e : (v x)[l]! = a := by rw [h3, get_set _ _ _ _ hl, if_pos rfl]
    refine spec_mono (hs c it it' x hc en (by rw [h3, List.length_set]) (by rw [e, h2 _ le_rfl])) ?_
    rintro _ ⟨y, u, a', hu, ha, hy, rfl⟩
    rw [e] at ha
    refine ⟨_, rfl, a', fun j hj => ?_, fun j hj => by rw [ha, get_set _ _ _ _ (by simpa using hc), if_neg (by omega), h2 j (by omega)],
      by rw [hy, h3, List.set_set]⟩
    rw [ha, get_set _ _ _ _ (by simpa using hc)]
    split_ifs with d
    exacts [d ▸ hu, h1 j (by omega)]
  · rintro it it' x en ⟨a, h1, -, h3⟩
    exact spec_mono (hd it it' x en) fun _ h => ⟨x, h, a, h1, h3⟩
end
omit [rime_earned.Ext] in
theorem mapM_app {α β : Type} (f : α → Option β) (a b : List α) :
    (a ++ b).mapM f = (a.mapM f).bind fun u => (b.mapM f).map (u ++ ·) := by
  rw [List.mapM_append]
  cases a.mapM f <;> cases b.mapM f <;> rfl
omit [rime_earned.Ext] in
theorem mapM_one {α β : Type} (f : α → Option β) (a : α) : [a].mapM f = (f a).map ([·]) := by
  rw [List.mapM_cons]
  cases f a <;> rfl
omit [rime_earned.Ext] in
theorem low_word {ty : IScalarTy} (u : IScalar ty) {y : ℤ} (h : u.val ≡ y [ZMOD 2 ^ 32]) :
    bytes (core.num.U32.to_le_bytes (IScalar.hcast .U32 u)).val = le 4 (y % 2 ^ 32).toNat := by
  rw [u32_to_le, IScalar.hcast_val_eq, ← h.eq]; rfl
omit [rime_earned.Ext] in
theorem _root_.Refine.RimeEarned.Holds.wraps {ty : IScalarTy} {n e} {v : List (Array (IScalar ty) 256#usize)} {y} (h : Holds n v y) : Wraps e n v y :=
  ⟨h.1, fun p hp => by rw [h.2 p hp]⟩
theorem zeros_spec {ty : IScalarTy} (inst : core.clone.Clone (IScalar ty)) (hc : ∀ x, inst.clone x = ok x) (z : IScalar ty) (hz : z.val = 0)
    (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize inst) (Array.repeat 256#usize z) n ⦃ v => Holds n.val v.val 0 ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst (Array.repeat 256#usize z) fun x _ => hc x)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (by rw [← e'] at e; exact e)) fun v hv => ⟨hv.2, fun p hp => ?_⟩
  rw [hv.1, List.getElem!_eq_getElem?_getD (l := List.replicate _ _), List.getElem?_replicate, if_pos (by omega), Option.getD_some,
    Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (show p % 256 < (256#usize).val from Nat.mod_lt _ (by norm_num))]
  exact hz
omit [rime_earned.Ext] in
/-- A flag that tells whether o holds a value, and a result for that value. -/
theorem rel_of {α β : Type} {R : α → β → Prop} {good : Bool} {o : Option β} {a : α} (h : good = true ↔ o.isSome) (h' : ∀ y ∈ o, R a y) :
    (if good = true then ok (some a) else ok none : Result (Option α)) ⦃ (Option.Rel R · o) ⦄ := by
  cases o with
  | none => rw [if_neg (by simp [h])]; exact (spec_ok _).2 .none
  | some y => rw [if_pos (by simp [h])]; exact (spec_ok _).2 (.some (h' y rfl))
end Refine.RimeEarned.Groups
