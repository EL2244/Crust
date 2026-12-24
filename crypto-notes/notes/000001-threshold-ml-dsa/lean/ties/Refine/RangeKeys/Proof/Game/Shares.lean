import Refine.RangeKeys.Proof.Game.Acts
import Refine.RangeKeys.Proof.Lot
/-! # Holds, shares and openings -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

theorem flatten_get {α : Type} [Inhabited α] {n m : ℕ} (f : Fin n → List α) (hf : ∀ a, (f a).length = m) (a : Fin n) {k : ℕ}
    (hk : k < m) : (List.ofFn f).flatten[m * a.val + k]! = (f a)[k]! := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, append_get!, hf]
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [hk]
    · rw [if_neg (by simp [Nat.mul_succ]; omega), show m * b.succ.val + k - m = m * b.val + k by simp [Nat.mul_succ]; omega]
      exact ih _ (fun c => hf c.succ) b
theorem flatten_length {α : Type} {n m : ℕ} (f : Fin n → List α) (hf : ∀ a, (f a).length = m) :
    (List.ofFn f).flatten.length = m * n := by
  simp [List.length_flatten, List.map_ofFn, comp_def, hf, mul_comm]
theorem ofFn_get {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (k : Fin n) : (List.ofFn f)[k.val]! = f k := by simp
theorem cut_flatten {α : Type} [Inhabited α] {n m : ℕ} (f : Fin n → List α) (hf : ∀ a, (f a).length = m) (a : Fin n) :
    cut (List.ofFn f).flatten (m * a.val) m = f a := by
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt a.isLt)
  have l : (cut (List.ofFn f).flatten (m * a.val) m).length = m := by
    rw [cut_length, flatten_length f hf]; rw [Nat.mul_succ] at this; omega
  refine list_ext! (l.trans (hf a).symm) fun k hk => ?_
  rw [l] at hk
  rw [cut_get _ _ _ _ hk, flatten_get f hf a hk]
theorem flat_length {n : ℕ} (σ : Fin n → Op) (v : Fin n → Share) : (flat σ v).length = 1314 * n :=
  flatten_length _ fun _ => by simp only [List.length_append, List.length_ofFn]
theorem flat_get {n : ℕ} (σ : Fin n → Op) (v : Fin n → Share) (u : Vals) (a : Fin n) {k : ℕ} (hk : k < 1314) :
    (flat σ v ++ u)[1314 * a.val + k]! = (List.ofFn (σ a) ++ List.ofFn (v a).1 ++ List.ofFn (v a).2)[k]! := by
  have := a.isLt
  rw [append_get!, flat_length, if_pos (by omega)]
  exact flatten_get _ (fun _ => by simp only [List.length_append, List.length_ofFn]) a hk
theorem shareAt_flat {n : ℕ} (σ : Fin n → Op) (v : Fin n → Share) (u : Vals) (a : Fin n) :
    shareAt (flat σ v ++ u) a.val = v a := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · have := k.isLt
    show (flat σ v ++ u)[1314 * a.val + 17 + k.val]! = _
    rw [add_assoc, flat_get _ _ _ _ (by omega), append_get!, if_pos (by simp only [List.length_append, List.length_ofFn]; omega),
      append_get!, if_neg (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, ofFn_get]
  · have := k.isLt
    show (flat σ v ++ u)[1314 * a.val + 34 + k.val]! = _
    rw [add_assoc, flat_get _ _ _ _ (by omega), append_get!, if_neg (by simp only [List.length_append, List.length_ofFn]; omega)]
    simp only [List.length_append, List.length_ofFn, show 34 + k.val - (17 + 17) = k.val by omega, ofFn_get]
theorem joinDigs_length {n : ℕ} (cm : Fin n → Dig) : (joinDigs cm).length = 64 * n := flatten_length _ fun _ => by simp
theorem cut_joinDigs {n : ℕ} (cm : Fin n → Dig) (a : Fin n) : cut (joinDigs cm) (64 * a.val) 64 = List.ofFn (cm a) :=
  cut_flatten _ (fun _ => by simp) a
theorem joinDigs_inj {n : ℕ} {cm cm' : Fin n → Dig} (h : joinDigs cm = joinDigs cm') : cm = cm' := funext fun a =>
  List.ofFn_injective (by rw [← cut_joinDigs, h, cut_joinDigs])
theorem flatMap_range {α : Type} (n : ℕ) (f : ℕ → List α) : (List.range n).flatMap f = (List.ofFn fun j : Fin n => f j.val).flatten := by
  rw [List.flatMap_def, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
/-- Fifty-one bytes with values below q are the bytes of the opening that they stand for. -/
theorem opBytes_opsOf {n : ℕ} {x : Bytes} (h : SeedsFit x) (j : Fin n) (hl : 51 * (j.val + 1) ≤ x.length) :
    opBytes (opsOf x j) = cut x (51 * j.val) 51 := by
  have piece : ∀ k : Fin 17, le 3 (opsOf x j k).val = cut x (51 * j.val + 3 * k.val) 3 := fun k => by
    have hk := k.isLt
    have fit := h (17 * j.val + k.val) (by omega)
    rw [show 3 * (17 * j.val + k.val) = 51 * j.val + 3 * k.val by ring] at fit
    have len : (cut x (51 * j.val + 3 * k.val) 3).length = 3 := by rw [cut_length]; omega
    rw [opsOf, val_cast fit]
    match e : cut x (51 * j.val + 3 * k.val) 3, len with
    | [a, b, c], _ =>
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
      simp only [le_three, number, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, List.cons.injEq, and_true]
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Fin.val_ofNat] <;> omega
  have e : opBytes (opsOf x j) = (List.ofFn fun k : Fin 17 => cut x (51 * j.val + 3 * k.val) 3).flatten := by
    rw [opBytes, seedBytes, List.flatMap_def, List.map_ofFn]; exact congrArg _ (congrArg _ (funext piece))
  have l3 : ∀ k : Fin 17, (cut x (51 * j.val + 3 * k.val) 3).length = 3 := fun k => by have := k.isLt; rw [cut_length]; omega
  rw [e]
  refine list_ext! (by rw [flatten_length _ l3, cut_length]; omega) fun i hi => ?_
  rw [flatten_length _ l3] at hi
  have := flatten_get _ l3 ⟨i / 3, by omega⟩ (Nat.mod_lt i (by norm_num : 0 < 3))
  rw [Nat.div_add_mod] at this
  rw [this, cut_get _ _ _ _ (Nat.mod_lt _ (by norm_num)), cut_get _ _ _ _ (by omega)]
  congr 1; show 51 * j.val + 3 * (i / 3) + i % 3 = _; omega

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles}
theorem Frame.Ok.f (h : F.Ok) : F.G.f = F.g.f := by
  unfold _root_.RangeKeys.Setting.f Group.f; rw [h.2.2.2.1]
/-- A hold of the code is a quorum of the game. -/
theorem quorum_of_hold (hF : F.Ok) (hl : l ∉ F.G.C) {k : Links} (hk : k.me = l.val + 1) {d tags : Bytes}
    (h : k.hold O F.g d tags = .ok ()) {P : Party F.G → Prop} (hP : Heard O k d tags P) (own : P l) :
    _root_.RangeKeys.Quorum P := by
  have hN := hF.2.2.2.1
  have h1 : F.g.quorum ≤ 1 + ((Finset.range F.g.n).filter (k.Counts O d tags)).card := by
    unfold Links.hold at h; split at h
    · cases h
    · split at h
      · assumption
      · cases h
  have h2 : ((Finset.range F.g.n).filter (k.Counts O d tags)).card =
      (Finset.univ.filter fun j : Party F.G => k.Counts O d tags j.val).card := by
    symm
    refine Finset.card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ e => Fin.ext e) fun j hj => ?_
    · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact ⟨hN ▸ j.isLt, hj.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hj; exact ⟨⟨j, hN ▸ hj.1⟩, by simpa using hj.2, rfl⟩
  have h3 : insert l (Finset.univ.filter fun j : Party F.G => k.Counts O d tags j.val) ⊆
      (Finset.univ.filter fun j => j ∉ F.G.C ∧ P j) ∪ F.G.C := fun j hj => by
    by_cases c : j ∈ F.G.C
    · exact Finset.mem_union_right _ c
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, c, ?_⟩)
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact own
      · exact hP j c (Finset.mem_filter.1 hj).2
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_notMem (fun c => (Finset.mem_filter.1 c).2.1 hk.symm)] at h4
  unfold _root_.RangeKeys.Quorum
  have := hF.f; unfold Group.quorum at h1
  have h5 : F.G.N - F.G.f ≤ _ := le_trans (by omega) h4
  convert h5
/-- A share is the game's share or the part that a corrupt dealer gave. -/
theorem sharesAt_eq (π : GamePlan F) (w : Option ℕ) (j : Fin F.G.D) : sharesAt W κ l π w j =
    _root_.RangeKeys.Witness.shareAt (lower W.T) κ l π w j + theirs W κ l π w j := by
  unfold theirs _root_.RangeKeys.Witness.shareAt
  split
  · simp
  · rename_i c; rw [add_zero, sharesAt, held, if_neg c, holding, shareAt_flat]; rfl
theorem eval_pads (π : GamePlan F) (w : Option ℕ) (ops : Fin F.G.D → Op) :
    eval (needs W) (_root_.RangeKeys.pads κ π w ops) = some (
      let y j : Dig × Cover F.G := W.T (.g (κ, π.place w j) (ops j))
      if ∀ j, (y j).1 = π.deal.cm (π.place w j).1 (π.place w j).2 then some (∑ j, (y j).2) else none) := by
  unfold _root_.RangeKeys.pads
  rw [eval_bind, eval_each (v := fun j => some (W.T (.g (κ, π.place w j) (ops j)))) fun _ => rfl]
  simp only [Option.bind_some, eval_pure, Option.map_some, Option.some.injEq, Option.elim_some]

end Refine.RangeKeys.Bridge
