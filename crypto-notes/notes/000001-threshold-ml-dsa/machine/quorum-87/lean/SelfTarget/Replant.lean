import SelfTarget.Mass
import SelfTarget.Terms
import SelfTarget.ReplantA
import Oracle.Tools
import Model.PF.FilterB
/-! Laws of replant. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT bytesOf)
open MM (univ card)
open Fields (Fq)
namespace Rep
open Sig E2E.PF

theorem byte_bits : ∀ x : Fin 256, byte x.val.testBit = x.val := by decide +kernel
theorem bits_byte (f : Nat → Bool) : byte f < 256 ∧ ∀ t, t < 8 → (byte f).testBit t = f t := by
  have k : ∀ a b c d e g h i : Bool, let l := [a, b, c, d, e, g, h, i]
      byte (l.getD · false) < 256 ∧ ∀ t, t < 8 → (byte (l.getD · false)).testBit t = l.getD t false := by decide +kernel
  have e : ∀ t, t < 8 → [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7].getD t false = f t := fun t h =>
    match t, h with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  have x := k (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
  exact ⟨x.1, fun t h => (x.2 t h).trans (e t h)⟩
theorem byte_congr {f g : Nat → Bool} (h : ∀ t, t < 8 → f t = g t) : byte f = byte g :=
  congrArg List.sum (List.map_congr_left fun t m => by rw [h t (List.mem_range.1 m)])

section
variable {n : Nat}
def build (sg : Nat → Bool) (l : List Nat) : Fin n → Fin 256 :=
  fun i => .ofNat 256 (if i.val < 8 then byte fun t => sg (8 * i + t) else l.getD (i - 8) 0)
def bit (s : Fin n → Fin 256) (t : Nat) : Bool := ((bytesOf s).getD (t / 8) 0).testBit (t % 8)
theorem bytes_lt (s : Fin n → Fin 256) : ∀ x ∈ (bytesOf s).drop 8, x < 256 := fun x m => by
  obtain ⟨i, -, e⟩ := List.mem_map.1 (List.mem_of_mem_drop m)
  exact e ▸ (s i).isLt
theorem bit_build (hn : 8 ≤ n) (sg : Nat → Bool) (l : List Nat) {t : Nat} (h : t < 64) : bit (build (n := n) sg l) t = sg t := by
  unfold bit
  rw [bytesOf_getD _ (by omega : t / 8 < n)]
  show Nat.testBit ((if t / 8 < 8 then byte fun u => sg (8 * (t / 8) + u) else _) % 256) _ = _
  rw [if_pos (by omega), Nat.mod_eq_of_lt (bits_byte _).1, (bits_byte _).2 _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
theorem drop_build (sg : Nat → Bool) {l : List Nat} (hl : l.length = n - 8) (lt : ∀ x ∈ l, x < 256) :
    (bytesOf (build (n := n) sg l)).drop 8 = l := by
  refine List.ext_getElem (by rw [List.length_drop, bytesOf_length, hl]) fun i a b => ?_
  simp only [bytesOf, build, List.getElem_drop, List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_ofNat]
  rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
  exact Nat.mod_eq_of_lt (lt _ (List.getElem_mem b))
theorem build_self (s : Fin n → Fin 256) {sg : Nat → Bool} (h : ∀ t, t < 64 → sg t = bit s t) :
    build sg ((bytesOf s).drop 8) = s := funext fun i => Fin.ext (by
  show (if i.val < 8 then byte fun t => sg (8 * i + t) else _) % 256 = _
  split
  · next a =>
    rw [byte_congr (g := (s i).val.testBit) fun t b => by
      rw [h _ (by omega), bit, show (8 * i.val + t) / 8 = i by omega, show (8 * i.val + t) % 8 = t by omega,
        bytesOf_getD _ i.isLt], byte_bits]
    exact Nat.mod_eq_of_lt (s i).isLt
  · next a =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 8 + (i.val - 8) = i by omega, ← List.getD_eq_getElem?_getD,
      bytesOf_getD _ i.isLt]
    exact Nat.mod_eq_of_lt (s i).isLt)
end

/-- A challenge as a state of the loop, and back. -/
def ext (c : Ball) (n : Nat) : Int := if h : n < 256 then c.coef ⟨n, h⟩ else 0
def tern (d : Nat → Int) : Tern := fun j => if d j = 0 then 0 else if d j = 1 then 1 else 2
theorem coef_cases : ∀ x : Fin 3, let v : Int := if x = 2 then -1 else x.val
    (v = -1 ∨ v = 0 ∨ v = 1) ∧ (v ≠ 0 ↔ x ≠ 0) ∧ (if v = 0 then 0 else if v = 1 then 1 else 2) = x := by decide
theorem count_fin (p : Nat → Bool) (n : Nat) :
    ((List.range n).filter p).length = (List.finRange n).countP fun j => p j.val := by
  rw [range_eq, ← List.countP_eq_length_filter, List.countP_map]; rfl
theorem ext_inv (c : Ball) : SibInv (ext c) 256 := by
  refine ⟨by decide, Nat.le_refl _, fun k => ?_, fun k h => dif_neg (by omega), ?_⟩
  · unfold ext
    split
    · exact (coef_cases _).1
    · exact .inr (.inl rfl)
  · rw [count_eq, count_fin, List.countP_congr (q := fun j => decide (c.1 j ≠ 0)) fun j _ => by
      rw [decide_eq_true_iff, decide_eq_true_iff, ext, dif_pos j.isLt]; exact (coef_cases _).2.1, c.2]
    rfl
theorem tern_ext (c : Ball) : tern (ext c) = c.1 := funext fun j => by
  unfold tern ext
  rw [dif_pos j.isLt]
  exact (coef_cases _).2.2
def ballOf {d : Nat → Int} (h : SibInv d 256) : Ball := ⟨tern d, by
  have a := places_len h
  rw [places, count_fin] at a
  refine Eq.trans (List.countP_congr fun j _ => ?_) a
  rw [decide_eq_true_iff, decide_eq_true_iff, tern]
  split
  · next e => simp [e]
  · next e => split <;> simp [e]⟩
theorem ext_ballOf {d : Nat → Int} (h : SibInv d 256) : ext (ballOf h) = d := funext fun n => by
  unfold ext
  split
  · show (if tern d _ = 2 then -1 else ((tern d _).val : Int)) = d n
    unfold tern
    rcases h.tern n with e | e | e <;> simp [e]
  · exact (h.zero n (by omega)).symm
theorem start : SibInv (fun _ => 0) 196 :=
  ⟨by omega, by omega, fun _ => by simp, fun _ _ => rfl, sumTo_eq_zero (fun _ _ => by simp [iv])⟩
theorem start_eq {e : Nat → Int} (h : SibInv e 196) : e = fun _ => 0 := funext fun n => byContradiction fun z => by
  have a := places_len h
  have m : n ∈ places e := mem_places.2 ⟨Nat.lt_of_not_le fun x => z (h.zero n (by omega)), z⟩
  rw [List.length_eq_zero_iff.1 a] at m
  cases m

def loop (s : Str) : (Nat → Int) × Nat := sibLoop (bit s) ((bytesOf s).drop 8) 196 fun _ => 0
theorem loop_inv {s : Str} (h : Fills s) : SibInv (loop s).1 256 := by
  have a : SibInv (loop s).1 (loop s).2 := sibLoop_inv _ _ start
  exact Nat.le_antisymm a.hi h ▸ a
theorem replant_out {s : Str} (h : ¬ Fills s) (c : Ball) : replant s c = s := if_pos (Nat.lt_of_not_le h)
theorem replant_in {s : Str} (h : Fills s) (c : Ball) {r} (e : r = rerun (bit s) (ext c) ((bytesOf s).drop 8) 196 fun _ => 0) :
    replant s c = build r.2.1 r.1 := by
  subst e
  exact if_neg (Nat.not_lt_of_le h)
theorem both {s : Str} (h : Fills s) (c : Ball) :
    loop (replant s c) = (ext c, 256) ∧ replant (replant s c) (ballOf (loop_inv h)) = s := by
  have sp := rerun_spec (bit s) (ext_inv c) _ 196 _ start h
  generalize hr : rerun (bit s) (ext c) ((bytesOf s).drop 8) 196 (fun _ => 0) = r at sp
  have z := start_eq sp.inv
  have e := replant_in h c hr.symm
  have dr : (bytesOf (replant s c)).drop 8 = r.1 := by
    rw [e]; exact drop_build _ (by rw [sp.len, List.length_drop, bytesOf_length]) (sp.lt (bytes_lt s))
  have sg : ∀ t, t < 64 → bit (replant s c) t = r.2.1 t := fun t x => by rw [e]; exact bit_build (by decide) _ _ x
  have a : loop (replant s c) = (ext c, 256) := by
    rw [loop, dr, ← z]; exact sp.ends _ fun t _ x => sg t (by omega)
  have f : Fills (replant s c) := Nat.le_of_eq (congrArg Prod.snd a).symm
  refine ⟨a, ?_⟩
  have s2 := rerun_spec (bit (replant s c)) (ext_inv (ballOf (loop_inv h))) _ 196 _ start f
  rw [replant_in f _ rfl]
  rw [ext_ballOf, dr] at s2 ⊢
  have y := sp.again (bit (replant s c)) (fun t _ x => sg t (by omega)) _ rfl
  rw [z] at y
  have y1 : (rerun (bit (replant s c)) (loop s).1 r.1 196 fun _ => 0).1 = _ := y.1
  rw [y1]
  refine build_self s fun t x => ?_
  by_cases w : t < 60
  · exact y.2.2 t (Nat.zero_le _) w
  · exact (s2.rest t (by omega)).trans ((sg t x).trans (sp.rest t (by omega)))
/-- The involution. -/
noncomputable def turn (p : Str × Ball) : Str × Ball :=
  if h : Fills p.1 then (replant p.1 p.2, ballOf (loop_inv h)) else p
theorem turn_turn (p : Str × Ball) : turn (turn p) = p := by
  by_cases h : Fills p.1
  · have b := both h p.2
    have f : Fills (replant p.1 p.2) := Nat.le_of_eq (congrArg Prod.snd b.1).symm
    rw [show turn p = _ from dif_pos h]
    refine (dif_pos f).trans (Prod.ext b.2 (Subtype.ext ?_))
    show tern (loop (replant p.1 p.2)).1 = _
    rw [b.1, tern_ext]
  · rw [show turn p = p from dif_neg h]; exact dif_neg h
theorem turn_fst (p : Str × Ball) : (turn p).1 = replant p.1 p.2 := by
  unfold turn
  split
  · rfl
  · next h => exact (replant_out h _).symm
theorem law {A B : Type} [MM.FinT A] [MM.FinT B] [Nonempty B] (σ : A × B → A × B) (h : ∀ p, σ (σ p) = p) (g : A → Rat) :
    ((unifT A).E fun a => (unifT B).E fun b => g (σ (a, b)).1) = (unifT A).E g := by
  rw [← LazyTools.unifT_prod fun p => g (σ p).1, unifT_inj σ (fun a b e => by rw [← h a, e, h]) fun p => g p.1, LazyTools.unifT_prod]
  exact Dist.E_congr _ fun a => (Dist.E_const _ (g a)).trans (by rw [mass_one, Rat.one_mul])
end Rep

theorem replant_chal {s : Str} (h : Fills s) (c : Ball) : chal (replant s c) = c.poly := by
  show Sig.NP.ofCoeffs (Rep.loop (replant s c)).1 = _
  rw [(Rep.both h c).1]
  refine Sig.NP.ext_coeff fun i hi => ?_
  rw [Ball.poly, Sig.NP.coeff_ofCoeffs _ hi, Sig.NP.coeff_ofCoeffs _ hi]
  exact (dif_pos hi).trans (congrArg c.coef (Fin.ext (Nat.mod_eq_of_lt hi).symm))
theorem replant_fills (s : Str) (c : Ball) : Fills (replant s c) ↔ Fills s := by
  by_cases h : Fills s
  · exact ⟨fun _ => h, fun _ => Nat.le_of_eq (congrArg Prod.snd (Rep.both h c).1).symm⟩
  · rw [Rep.replant_out h]
theorem replant_law (g : Str → Rat) : ((unifT Str).E fun s => (unifT Ball).E fun c => g (replant s c)) = (unifT Str).E g := by
  have : Nonempty Ball := ⟨first⟩
  rw [← Rep.law Rep.turn Rep.turn_turn g]
  simp only [Rep.turn_fst]
end Threshold.Target
