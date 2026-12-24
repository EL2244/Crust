import Glaze.Committees.Proof.Circuit.Computes
import Ogive.Proof.Circuit.Moves
/-! # What an adversary sees of a pool -/
noncomputable section
namespace Glaze.Committees.Pool
open Classical Function
open Finset hiding ext
open Common hiding beside square
open Ogive hiding Form Point
open Ogive.Wires
variable {ρ : Row} {τ : Test} {J : ℕ}
attribute [local irreducible] made
/-- The index, the coin and the chain of each attempt, and the masks of the group g. -/
def parts (ρ : Row) (τ : Test) (R : Fin 3 → Fin (circuit ρ τ).rands → Bits J) (g : Fin 3) (b : Fin (circuit ρ τ).rands → Bits J) :
    (Fin J → Fin (2 ^ ρ.g) × (Fin 80 → Bool) × (Fin τ.chain → Bool)) × (Fin J → ρ.Circle) :=
  (fun n => let x (f : ℕ) := ∑ g', ext (update R g b g') f n
    (Fin.ofNat _ (numeral ρ.g x), fun j => x (ρ.g + j) = 1, fun j => x (ρ.g + 80 + j) = 1), mask ρ τ (ext b))
theorem parts_bijective (h : Form ρ τ) (R : Fin 3 → Fin (circuit ρ τ).rands → Bits J) (g : Fin 3) : Bijective (parts ρ τ R g) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' e => funext fun f => funext fun n => ?_, ?_⟩
  · have sum (b) (f : ℕ) : ∑ g', ext (update R g b g') f n = ext b f n + ∑ g' ∈ univ.erase g, ext (R g') f n := by
      rw [← add_sum_erase _ _ (mem_univ g), update_self]
      exact congrArg _ (sum_congr rfl fun g' hg => by rw [update_of_ne (ne_of_mem_erase hg)])
    have coin {a a' : ZMod 2} (e : decide (a = 1) = decide (a' = 1)) : a = a' := by rw [← bit_eq a, e, bit_eq]
    obtain ⟨e₁, e₂, e₃⟩ : _ ∧ _ ∧ _ := by simpa only [parts, Prod.mk.injEq, sum] using congrFun (congrArg Prod.fst e) n
    have e₄ := congrArg ZMod.val (congrFun (congrArg Prod.snd e) n)
    simp only [parts, mask, ZMod.val_cast_of_lt (numeral_lt _ _), h.masks] at e₄
    rw [← ext_val b, ← ext_val b']
    have lt := f.2.trans_eq h.rands
    generalize f.val = f at *
    by_cases c₁ : f < ρ.g
    · rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (numeral_lt _ _), Nat.mod_eq_of_lt (numeral_lt _ _)] at e₁
      exact add_right_cancel (numeral_inj e₁ f c₁)
    by_cases c₂ : f < ρ.g + 80
    · simpa only [show ρ.g + (f - ρ.g) = f by omega, add_left_inj] using coin (congrFun e₂ ⟨f - ρ.g, by omega⟩)
    by_cases c₃ : f < ρ.g + 80 + τ.chain
    · simpa only [show ρ.g + 80 + (f - (ρ.g + 80)) = f by omega, add_left_inj] using coin (congrFun e₃ ⟨f - (ρ.g + 80), by omega⟩)
    · have := numeral_inj e₄ (f - (ρ.g + 80 + τ.chain)) (by omega)
      rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range', one_mul, Nat.add_sub_cancel' (by omega)] at this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, ZMod.card, Fintype.card_bool, h.rands, Row.G, ← pow_add, ← pow_mul]
    congr 1; ring
theorem draws (h : Shaped ρ τ) (R : Fin 3 → Fin (circuit ρ τ).rands → Bits J) (g) (φ : (Fin J → ℕ) → (Fin J → ρ.Circle) → ENNReal) :
    mean (unif _) (fun b => φ (drawn ρ τ fun g' => ext (update R g b g')) (mask ρ τ (ext b))) = mean (each J fun _ => numberLaw ρ τ) fun E => mean (unif _) (φ E) := by
  refine (mean_bij (parts_bijective h.form R g) fun p => φ (fun n => number ρ τ (p.1 n).1 (p.1 n).2.1 (p.1 n).2.2) p.2).trans ?_
  simp only [mean_unif_prod, numberLaw, Ladder.pmf_map, Ladder.each_map, Ladder.each_unif, mean_map]
theorem has_at (h : Shaped ρ τ) (j : ℕ) : (circuit ρ τ).Has (At (outputs ρ τ).e j) := by
  by_cases l : j < (outputs ρ τ).e.length
  · exact (counts.2 ρ τ h).2.1 _ (List.mem_append_right _ (by rw [At, List.getD_eq_getElem _ _ l]; exact List.getElem_mem l))
  · rw [At, List.getD_eq_default _ _ (not_lt.1 l)]; exact Nat.zero_le _
/-- Stores that meet all relations open the number plus the masks. -/
theorem opened_meets (h : Shaped ρ τ) {x : Fin 3 → Store J} (m : ∀ i, (circuit ρ τ).Meets i (x i) (x (i + 2))) :
    opened ρ (∑ g, pieces ρ τ g (x g)) = fun n => (drawn ρ τ (fun g => (x g).bit) n : ρ.Circle) + ∑ g, mask ρ τ (x g).bit n := funext fun n => by
  rw [← (computes ρ τ h J _ n).2]
  exact congrArg (opened ρ · n) (funext fun j => (Finset.sum_apply ..).trans (sums _ h.ordered J x m _ (has_at h j)))
theorem besides : Beside := fun ρ τ h J c s lie x hx => ext_mean fun φ => by
  obtain ⟨n₁, n₂, n₃, -⟩ := three c
  have fst (b η) : (fun g => ext (update s (c + 1) (b, η) g).1) = fun g => ext (update (fun g => (s g).1) (c + 1) b g) :=
    funext fun g => by rw [apply_update (fun _ => Prod.fst)]
  have bij (b) : Bijective fun p : (circuit ρ τ).Strings J × (circuit ρ τ).Strings J => (circuit ρ τ).seen c p.2 (x ((b, p.1), p.2)) :=
    Finite.injective_iff_bijective.1 fun p p' e => by
      have := (hx ((b, p.1), p.2)).fixes h.ordered (hx ((b, p'.1), p'.2)) e (by simp) (by simp) (by simp)
      exact Prod.ext (by simpa using this.1) this.2
  let ψ (y : (circuit ρ τ).View J) (E : Fin J → ℕ) (m : Fin J → ρ.Circle) := φ (y, if (lie y).2 = y.2 ∧ (circuit ρ τ).Meets c (store (s c) (lie y).1) (store (s (c + 2)) y.1) then
    some (fun n => E n + (mask ρ τ (ext (s c).1) n + m n + mask ρ τ (ext (s (c + 2)).1) n), E, m) else none)
  simp only [mean_map', mean_bind', mean_pure']
  refine Eq.trans (b := mean (unif _) fun y => mean (each J fun _ => numberLaw ρ τ) fun E => mean (unif _) (ψ y E)) ?_
    (congrArg _ (funext fun y => congrArg _ (funext fun E => ?_)))
  · simp only [← draws h (fun g => (s g).1) (c + 1)]
    rw [mean_comm (unif (_ × _)), mean_unif_prod, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [← mean_bij (bij b), mean_unif_prod]
    refine congrArg _ (funext fun η => congrArg _ (funext fun pad => ?_))
    have e := (hx ((b, η), pad)).tested_iff
    rw [update_of_ne n₁.symm, update_of_ne n₃] at e
    simp only [ψ, ← e, fst]; split_ifs with k
    · rw [opened_meets h ((hx _).tested k)]
      simp only [(hx _).bits, fst, sum_from c, update_self, update_of_ne n₁.symm, update_of_ne n₃]
    · rfl
  · rw [← mean_unif_equiv (Equiv.subRight fun n => E n + mask ρ τ (ext (s c).1) n + mask ρ τ (ext (s (c + 2)).1) n)]
    refine congrArg _ (funext fun e => ?_)
    simp only [ψ, Equiv.subRight_apply]
    congr 5
    · funext n; simp only [Pi.sub_apply]; ring
    · congr 1; funext n; simp only [Pi.sub_apply]; ring

/-! ## A faithful run -/
theorem mean_masks (h : Shaped ρ τ) (φ : (Fin J → ℕ) → (Fin 3 → Fin J → ρ.Circle) → ENNReal) :
    mean (unif (Fin 3 → Fin (circuit ρ τ).rands → Bits J)) (fun R => φ (drawn ρ τ fun g => ext (R g)) fun g => mask ρ τ (ext (R g))) =
      mean (each J fun _ => numberLaw ρ τ) fun E => mean (unif _) (φ E) := by
  have one (ψ : (Fin J → ρ.Circle) → ENNReal) : mean (unif _) (fun a : Fin (circuit ρ τ).rands → Bits J => ψ (mask ρ τ (ext a))) = mean (unif _) ψ := by
    simpa only [mean_const] using draws h 0 0 fun _ => ψ
  have upd (R : Fin 3 → Fin (circuit ρ τ).rands → Bits J) (g a) : (fun g' => mask ρ τ (ext (update R g a g'))) = update (fun g' => mask ρ τ (ext (R g'))) g (mask ρ τ (ext a)) :=
    funext fun g' => apply_update (fun _ (a : Fin (circuit ρ τ).rands → Bits J) => mask ρ τ (ext a)) ..
  have step (g) (ψ : (Fin 3 → Fin J → ρ.Circle) → ENNReal) : mean (unif _) (fun R : Fin 3 → Fin (circuit ρ τ).rands → Bits J => ψ fun g => mask ρ τ (ext (R g))) =
      mean (unif _) fun R : Fin 3 → Fin (circuit ρ τ).rands → Bits J => mean (unif _) fun r => ψ (update (fun g => mask ρ τ (ext (R g))) g r) := by
    rw [mean_entry g, mean_comm]; simp only [upd]
    exact congrArg _ (funext fun s => one fun r => ψ (update _ g r))
  have full (f : Fin 3 → Fin J → ρ.Circle) (a b c) : update (update (update f 2 c) 1 b) 0 a = ![a, b, c] := by funext g; fin_cases g <;> rfl
  rw [mean_entry 0, mean_comm]
  simp only [upd]
  rw [funext fun R => draws h R 0 fun E r => φ E (update (fun g => mask ρ τ (ext (R g))) 0 r), mean_comm]
  refine congrArg _ (funext fun E => ?_)
  rw [step 1 fun r => mean (unif _) fun a => φ E (update r 0 a), step 2 fun r => mean (unif _) fun b => mean (unif _) fun a => φ E (update (update r 1 b) 0 a), mean_three (φ E)]
  simp only [full, mean_const]
/-- The random wires, one string of values η and the strings of two places fix the streams. -/
theorem strings_bijective {C : Circuit} (ord : C.Ordered) : Bijective fun s : Fin 3 → C.Streams J =>
    ((fun g => (s g).1, (s 0).2, fun t => (C.run faithful s 1).1.z t, fun t => (C.run faithful s 2).1.z t) :
      (Fin 3 → Fin C.rands → Bits J) × C.Strings J × C.Strings J × C.Strings J) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun s s' e => ?_, ?_⟩
  · obtain ⟨eR, e0, e1, e2⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
    have a := settles C ord J faithful s; have a' := settles C ord J faithful s'
    have bits (g) : (s g).1 = (s' g).1 := congrFun eR g
    have key : ∀ t < C.size, (∀ i, (C.run faithful s i).1.z t = (C.run faithful s' i).1.z t) ∧ ∀ g, ext (s g).2 t = ext (s' g).2 t := fun t => by
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        have z (i) : (C.run faithful s i).1.z t = (C.run faithful s' i).1.z t ↔ ext (s i).2 t + ext (s (i + 2)).2 t = ext (s' i).2 t + ext (s' (i + 2)).2 t := by
          rw [a.meets i t ht, a'.meets i t ht, Circuit.term_eq, Circuit.term_eq, a.ledBlind, a'.ledBlind, a.heldBlind, a'.heldBlind,
            Circuit.cross_congr (led' := (C.run faithful s' i).1) (held' := (C.run faithful s' i).2) (by rw [a.ledBit, a'.ledBit, bits]) (by rw [a.heldBit, a'.heldBit, bits])
              (ord.reads ht fun u hu => ⟨(ih u hu (hu.trans ht)).1 i, by rw [a.faithful_held, a'.faithful_held, (ih u hu (hu.trans ht)).1]⟩), add_left_inj]
        have h0 : ext (s 0).2 t = ext (s' 0).2 t := by rw [e0]
        have h1 : ext (s 1).2 t = ext (s' 1).2 t := add_right_cancel (((z 1).1 (congrFun e1 ⟨t, ht⟩)).trans (congrArg _ h0.symm))
        have h2 : ext (s 2).2 t = ext (s' 2).2 t := add_right_cancel (((z 2).1 (congrFun e2 ⟨t, ht⟩)).trans (congrArg _ h1.symm))
        have all (g : Fin 3) : ext (s g).2 t = ext (s' g).2 t := by fin_cases g; exacts [h0, h1, h2]
        exact ⟨fun i => (z i).2 (by rw [all, all]), all⟩
    exact funext fun g => Prod.ext (bits g) (funext fun t => by rw [← ext_val (s g).2, ← ext_val (s' g).2, (key t t.2).2])
  · simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]; ring
theorem piece_shift (g : Fin 3) (bit blind z : ℕ → Bits J) {n : ℕ} (D : ℕ → ℕ → Bool) (v : Fin n → Bits J) : ∀ w : Wire,
    w.piece g ⟨bit, blind, z + fun t => ∑ j : Fin n, if D j t then v j else 0⟩ = w.piece g ⟨bit, blind, z⟩ + ∑ j : Fin n, if hit (D j) w then v j else 0
  | .gate _ => rfl
  | .add x y => by
    simp only [Wire.piece, piece_shift g bit blind z D v, hit]
    rw [add_add_add_comm, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun j _ => by by_cases a : hit (D j) x <;> by_cases b : hit (D j) y <;> simp [a, b, twice])
  | .zero | .one | .rand _ | .only .. => by simp [Wire.piece, hit]
/-- On uniform strings the pieces of e are uniform. -/
theorem mean_pieces (h : Shaped ρ τ) (g : Fin 3) (bit : ℕ → Bits J) (φ : (Fin ρ.bits → Bits J) → ENNReal) :
    mean (unif ((circuit ρ τ).Strings J)) (fun z => φ (pieces ρ τ g ⟨bit, 0, ext z⟩)) = mean (unif _) φ := by
  obtain ⟨D, hD⟩ := h.form.spans
  refine (mean_shift (G := fun _ => ()) (fun v => ⟨Equiv.addRight fun t : Fin (circuit ρ τ).size => ∑ j : Fin ρ.bits, if D j t then v j else 0, fun z => ⟨funext fun k => ?_, rfl⟩⟩) fun _ => φ).trans (mean_const ..)
  have := piece_shift g bit 0 (ext z) D v (At (outputs ρ τ).e k)
  rw [sum_eq_single k (fun j _ ne => if_neg (by simp [hD j j.2 k k.2, Fin.val_inj, ne])) (by simp), if_pos (by simp [hD k k.2 k k.2])] at this
  refine Eq.trans (Wire.piece_congr (by rfl) ((has_at h k).reads fun u hu => ?_)) this
  simp [ext, hu]
theorem spreads (h : Shaped ρ τ) (φ : (Fin J → ℕ) → (Fin 3 → Fin J → ρ.Circle) → (Fin ρ.bits → Bits J) → (Fin ρ.bits → Bits J) → ENNReal) :
    mean (unif (Fin 3 → (circuit ρ τ).Streams J)) (fun s => φ (drawn ρ τ fun g => ext (s g).1) (fun g => mask ρ τ (ext (s g).1))
      (pieces ρ τ 1 ((circuit ρ τ).run faithful s 1).1) (pieces ρ τ 2 ((circuit ρ τ).run faithful s 2).1)) =
    mean (each J fun _ => numberLaw ρ τ) fun E => mean (unif _) fun r => mean (unif _) fun a => mean (unif _) (φ E r a) := by
  have p (s : Fin 3 → (circuit ρ τ).Streams J) (g) : pieces ρ τ g ((circuit ρ τ).run faithful s g).1 =
      pieces ρ τ g ⟨ext (s g).1, 0, ext fun t : Fin (circuit ρ τ).size => ((circuit ρ τ).run faithful s g).1.z t⟩ := funext fun k =>
    Wire.piece_congr ((settles _ h.ordered J faithful s).ledBit g) ((has_at h k).reads fun u hu => by simp [ext, hu])
  simp only [p]
  refine (mean_bij (strings_bijective h.ordered) fun q => φ (drawn ρ τ fun g => ext (q.1 g)) (fun g => mask ρ τ (ext (q.1 g)))
    (pieces ρ τ 1 ⟨ext (q.1 1), 0, ext q.2.2.1⟩) (pieces ρ τ 2 ⟨ext (q.1 2), 0, ext q.2.2.2⟩)).trans ?_
  simp only [mean_unif_prod, mean_const, mean_pieces h]
  rw [← mean_masks h]
  exact congrArg _ (funext fun R => mean_pieces h 1 _ fun a => mean (unif _) (φ _ _ a))
theorem outside : Outside := fun ρ τ h J lie x hx => ext_mean fun φ => by
  have ord := h.ordered
  have bij (s) : Bijective fun pad => (circuit ρ τ).wire pad (x (s, pad)) := Finite.injective_iff_bijective.1 fun p p' e => (hx (s, p)).fixes ord (hx (s, p')) e
  let ψ (y : Fin 3 → (circuit ρ τ).Strings J) (E : Fin J → ℕ) (r : Fin 3 → Fin J → ρ.Circle) (a b : Fin ρ.bits → Bits J) :=
    φ (y, if lie y = y then some (fun n => E n + ∑ g, r g n, E, r, a, b) else none)
  simp only [mean_map', mean_bind', mean_pure', mean_unif_prod]
  refine .trans ?_ (congrArg _ (funext fun y => spreads h (ψ y)))
  rw [mean_comm (unif (Fin 3 → (circuit ρ τ).Strings J))]
  refine congrArg _ (funext fun s => ?_)
  refine Eq.trans (congrArg _ (funext fun pad => ?_)) (mean_bij (bij s) _)
  simp only [ψ, ← (hx (s, pad)).arrived_iff]; split_ifs with k
  · have st := settles _ ord J faithful s
    have e := (hx (s, pad)).faithful ord k
    simp only [congrFun e, opened_meets h fun i => st.faithful_held i ▸ st.meets i, st.ledBit]
  · rfl
theorem solved : Solved := fun C ord J => ⟨fun lie causal s pad => by
  let at' (g : Fin 3) (z : ℕ → Bits J) : Store J := ⟨ext (s g).1, ext (s g).2, z⟩
  let view (X : Bool × Fin 3 × ℕ → Bits J) : Fin 3 → C.Strings J := fun i t => X (false, i, t) + pad i t
  let F (X : Bool × Fin 3 × ℕ → Bits J) (v : Bool × Fin 3 × ℕ) : Bits J := match v with
    | (false, i, t) => if t < C.size then C.term i (at' i fun t => X (false, i, t)) (at' (i + 2) fun t => X (true, i + 2, t)) t else 0
    | (true, i, t) => ext (lie (view X) i + pad i) t
  obtain ⟨X, hX⟩ := exists_fix (fun v : Bool × Fin 3 × ℕ => 2 * C.layer v.2.2 + if v.1 then 1 else 0) F fun X X' ⟨k, i, t⟩ h => by
    by_cases ht : t < C.size; swap
    · cases k <;> simp [F, ext, ht]
    cases k
    · exact if_congr .rfl (Circuit.term_congr rfl rfl rfl rfl (ord.lower ht fun u hu => ⟨h (false, i, u) (by simp; omega), h (true, i + 2, u) (by simp; omega)⟩)) rfl
    · exact (dif_pos ht).trans ((congrArg (· + pad i _) (causal _ _ i ⟨t, ht⟩ fun l u hu => congrArg (· + pad l u) (h (false, l, u) (by simp at hu ⊢; omega)))).trans
        (dif_pos (c := t < C.size) (t := fun h => (lie (view X') i + pad i) ⟨t, h⟩) ht).symm)
  refine ⟨fun i => (at' i fun t => X (false, i, t), at' (i + 2) fun t => X (true, i + 2, t)), fun i => ⟨⟨rfl, rfl, rfl, rfl, fun t => (congrFun hX (false, i, t)).symm⟩, funext fun t => ?_⟩⟩
  have e : i + 1 + 2 = i := (by decide : ∀ i : Fin 3, i + 1 + 2 = i) i
  show X (true, i + 1 + 2, t) = _
  rw [e]; exact (congrFun hX (true, i, t)).symm, fun c _ _ _ _ h k => by
  obtain ⟨a, b, -, -, e, -, -⟩ := three c
  exact Store.ext' (by rw [(h.1 _ b).2.2.1, e, (h.1 _ a).1]) (by rw [(h.1 _ b).2.2.2.1, e, (h.1 _ a).2.1]) k.1⟩

/-! ## Controls -/
theorem needs : Needs := fun ρ τ h J c j hj => by
  have f := h.form
  obtain ⟨t, ht, e⟩ := f.carry j hj
  refine ⟨⟨t, ht⟩, fun s zero => ?_⟩
  have st := settles _ h.ordered J faithful s
  simp only [st.faithful_held c, st.meets _ t ht, Circuit.term, e, st.ledBlind, st.heldBlind, (three c).2.2.2.2.1, zero, f.masks]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range', one_mul, ← ext_val (s (c + 2)).2]
  simp only [List.map_singleton, List.sum_singleton, show ∀ a b : Wire, a + b = .add a b from fun _ _ => rfl, Wire.piece, st.ledBit, st.heldBit, (three c).2.2.2.2.1]
  rw [show ext (0 : (circuit ρ τ).Strings J) t = 0 by simp [ext], add_zero, add_right_comm, twice, zero_add]
  fin_cases c <;> simp [mul_add, square, add_comm, mul_comm]
theorem number_lt (h : Shaped ρ τ) : numberLaw ρ τ 16 < numberLaw ρ τ 0 := by
  have c : 0 < τ.chain := by have := h.cases.2; omega
  have l : ENNReal.ofReal (link τ.chain 0) ≠ 0 := (ENNReal.ofReal_pos.2 (by rw [link, if_pos c]; positivity)).ne'
  rw [number_link ρ τ h.cases.1, number_link ρ τ h.cases.1]
  refine ENNReal.mul_lt_mul_left l ENNReal.ofReal_ne_top ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_)
  gcongr; decide +kernel
attribute [local irreducible] early
theorem moves : Moves := fun ρ τ h => ⟨number_lt h, fun J c s => by
  have ord := h.ordered
  obtain ⟨t₀, first, lt, low, w, hw, e⟩ := h.form.flip
  obtain ⟨n₁, n₂, n₃, -⟩ := three c
  let δ : (circuit ρ τ).Strings J := fun t => if t.val = t₀ then 1 else 0
  let s' := update s c ((s c).1, (s c).2 + δ)
  refine ⟨_, mine_follows ord c s', fun a pad x hx n => ?_⟩
  have told := hx.told_eq; have heard := hx.heard_eq
  rw [update_of_ne n₁.symm] at told; rw [update_of_ne n₃] at heard
  have link : (x (c + 2)).2.z = (x (c + 1)).1.z := hx.changed.trans (add_eq_left.2 (ext_sum_zero.2 rfl))
  have off (t) (ht : t < (circuit ρ τ).size) : (x (c + 1)).2.z t = (circuit ρ τ).term c (x (c + 1)).2 (x (c + 2)).1 t + if t = t₀ then 1 else 0 := by
    have := mine_meets ord c s' ((circuit ρ τ).seen c pad x).1 t ht
    simp only [s', update_self, update_of_ne n₂, Circuit.term_eq, ext_add, Pi.add_apply, show ext δ t = if t = t₀ then 1 else 0 from dif_pos ht] at this
    rw [told, heard, Circuit.term_eq, add_right_comm, add_right_comm _ _ (ite ..)]
    exact this.trans (congrArg _ (Circuit.cross_congr rfl rfl (ord.reads ht fun _ _ => ⟨rfl, rfl⟩)))
  refine ⟨fun k => ?_, ?_⟩
  · have := congrFun (add_eq_left.1 ((off t₀ lt).symm.trans (k.2 t₀ lt))) n
    rw [if_pos rfl] at this; exact one_ne_zero this
  let R g := ext (update s (c + 1) a g).1
  let Z t := ∑ g, (beside c x g).z t
  have eq (t) (ht : t < (circuit ρ τ).size) : Z t = Gate.value R Z ((circuit ρ τ).gates.getD t []) + if t = t₀ then 1 else 0 := by
    rw [← show (fun g => (beside c x g).bit) = R from funext hx.bits, ← sum_term, sum_from c, ← hx.others link n₁ t ht, ← hx.others link n₂ t ht]
    simp only [Z, sum_from c, beside, if_true, if_neg n₂, off t ht]; abel
  have below (t) : t ≤ t₀ → Z t = ((circuit ρ τ).plain R).getD t 0 + if t = t₀ then 1 else 0 := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      rw [eq t (by omega), show ((circuit ρ τ).plain R).getD t 0 = _ from ord.plain R t (by omega), Gate.value_congr (z' := (((circuit ρ τ).plain R).getD · 0))
        (ord.reads (by omega) fun u hu => by rw [ih u hu (by omega), if_neg (by omega), add_zero])]
  have same {w : Wire} (hw : w.most (· + 1) ≤ t₀) : w.value R Z = (circuit ρ τ).value R w :=
    Wire.value_congr (Wire.reads_of_most (fun u hu => by rw [below u (by omega), if_neg (by omega), add_zero]) hw)
  obtain ⟨-, len, num⟩ := number_clear h R n
  have four : 4 < ρ.bits := by have := h.cases.2; omega
  have o := opened_of h R n (z := Z) (good := (· ≠ t₀)) (fun t ht g => (eq t ht).trans (by rw [if_neg g, add_zero])) fun t ht => by omega
  have flip : Point.num ⟨J, R, Z, n, (· ≠ t₀)⟩ (outputs ρ τ).number = drawn ρ τ R n ^^^ 2 ^ 4 := by
    rw [← num]
    refine numeral_flip (len ▸ four) fun i _ => ?_
    split_ifs with hi
    · rw [hi, e]
      show w.value R Z n + Z (t₀ + 0) n = w.value R _ n + ((circuit ρ τ).plain R).getD (t₀ + 0) 0 n + 1
      rw [same hw, add_zero, below t₀ le_rfl, if_pos rfl, add_assoc]; rfl
    · exact (congrFun (same (low i hi)) n).trans (add_zero _).symm
  rw [flip] at o
  refine Eq.trans (congrArg (opened ρ · n) (funext fun j => (Finset.sum_apply ..).trans ?_)) o
  rw [← show (fun g => (beside c x g).bit) = R from funext hx.bits, ← sum_pieces]; rfl⟩
end Glaze.Committees.Pool
