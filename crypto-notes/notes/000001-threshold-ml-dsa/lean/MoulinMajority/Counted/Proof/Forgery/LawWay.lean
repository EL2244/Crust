import MoulinMajority.Counted.Proof.Forgery.Flat
import MoulinMajority.Counted.Proof.Programs.LawLight
open MoulinMajority.Counted.Programs
noncomputable section
set_option exponentiation.threshold 11000
namespace MoulinMajority.Counted.Forgery.Laws
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs
open Moulin.Proof.Box (Ora)
variable {Z Q α : Type} {R : Q → Type}

theorem low_cat (u : Low) (v : High) : partIn (cat u v) .low = u := funext fun i => dif_pos i.isLt
theorem high_cat (u : Low) (v : High) : partIn (cat u v) .high = v := funext fun i => by
  simp only [partIn, cat]
  rw [dif_neg (by omega)]
  simp only [Nat.add_sub_cancel]
theorem cat_parts (u : Stream) : cat (partIn u .low) (partIn u .high) = u := funext fun i => by
  unfold cat; split_ifs with h
  exacts [rfl, congrArg u (Fin.ext (Nat.sub_add_cancel (not_lt.1 h)))]
theorem digits_split {a b n : ℕ} (e : n = a + b) (s : Fin n → Fin 256) :
    digits s = digits (fun i : Fin a => s ⟨i, by omega⟩) + digits (fun i : Fin b => s ⟨i + a, by omega⟩) * 256 ^ a := by
  subst e
  simp only [digits, Fin.sum_univ_add, Finset.sum_mul, Fin.val_castAdd, Fin.val_natAdd]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_assoc, ← pow_add, show Fin.natAdd a i = ⟨i + a, by omega⟩ from Fin.ext (add_comm ..), add_comm a i.val]
theorem digits_parts (u : Stream) : digits u = joined (partIn u .low) (partIn u .high) :=
  (digits_split (a := 1280) (b := 2 ^ 25 - 1280) (by omega) u).trans
    (congrArg (digits (partIn u .low) + digits (partIn u .high) * ·) (pow_mul 2 8 1280).symm)
theorem digits_cat (u : Low) (v : High) : digits (cat u v) = joined u v := by rw [digits_parts, low_cat, high_cat]

theorem only_full (z : Z) : Only (fun u : Z × Part => u.1 = z) (full z) := ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩
theorem lazy_full (z : Z) {_ : Fintype Stream} :
    lazy (V := Parts Z) (fun u => Part.law u.2) (full z) (fun _ => none) = unif Stream := by
  have e : (unif (Low × High)).map (fun x => cat x.1 x.2) = unif Stream :=
    unif_onto _ (fun u => (partIn u .low, partIn u .high)) (fun x => congrArg₂ Prod.mk (low_cat x.1 x.2) (high_cat x.1 x.2)) cat_parts
  rw [← e, _root_.Cost.unif_pair, PMF.map_bind]
  refine (lazy_ask_none _ rfl).trans (congrArg _ (funext fun u => ?_))
  rw [PMF.map_comp]
  exact lazy_ask_none _ (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) ..)
theorem pieces_fun : Pieces (V' := Parts Fun) Fun.law (fun z => Part.law z.2) (fun z => funWay (true, z)) Prod.fst where
  only | .hash _ => Only.call rfl | .g .. => only_full _ | .prf .. => only_full _
  law | .hash _ => lazy_call _ | .g .. => lazy_full _ | .prf .. => lazy_full _
theorem pieces_even : Pieces (V := Programs.Even) (V' := Parts (Fun ⊕ Place)) (laws Fun.law fun _ => unif _) (fun z => Part.law z.2)
    (fun z => evenWay (true, z)) Prod.fst where
  only | .inl (.hash _) => Only.call rfl | .inl (.g ..) => only_full _ | .inl (.prf ..) => only_full _ | .inr _ => only_full _
  law | .inl (.hash _) => lazy_call _ | .inl (.g ..) => lazy_full _ | .inl (.prf ..) => lazy_full _ | .inr _ => lazy_full _
def owner : Piece → Ora | .h y => .h y | .a rho => .a rho | .tie rid ω _ => .tie rid ω
theorem pieces_ora : Pieces Ora.law Piece.law oraWay owner where
  only | .h _ => Only.call rfl | .a _ => Only.call rfl | .tie .. => Only.each fun _ => ⟨rfl, fun _ => trivial⟩
  law
    | .h _ => lazy_call _ | .a _ => lazy_call _
    | .tie rid ω => by
      have e : lazy Piece.law (each 21 fun l => call (R := Piece.Ans) (Piece.tie rid ω l)) (fun _ => none) = unif _ :=
        lazy_calls _ (fun l u => u = Piece.tie rid ω l) (fun _ => ⟨rfl, fun _ => trivial⟩)
          (fun _ _ _ a b => by rw [a] at b; cases b; rfl) fun _ => lazy_call _
      refine e.trans ((PMF.map_id _).symm.trans ?_)
      change _ = unif Weights
      exact unif_onto _ id (fun _ => rfl) fun _ => rfl

def oraVal (P : (z : Piece) → z.Ans) : (z : Ora) → z.Ans
  | .h y => P (.h y) | .a rho => P (.a rho) | .tie rid ω => fun l => P (.tie rid ω l)
theorem worth_ora (P) : ∀ z, worth P (oraWay z) = some (oraVal P z)
  | .h _ => rfl | .a _ => rfl
  | .tie rid ω => by
    rw [oraWay, oraVal]
    exact worth_each (F := P) (f := fun l => call (R := Piece.Ans) (Piece.tie rid ω l)) (v := fun l => P (.tie rid ω l)) fun _ => rfl
def streamAt (P : (z : Z × Part) → Parts Z z) (z : Z) : Stream := cat (P (z, .low)) (P (z, .high))
theorem part_streamAt (P : (z : Z × Part) → Parts Z z) (z : Z) (p : Part) (h : p ≠ .hash) : partIn (streamAt P z) p = P (z, p) := by
  cases p
  · exact absurd rfl h
  · rw [streamAt, low_cat]
  · rw [streamAt, high_cat]
def funVal (P : (z : Fun × Part) → Parts Fun z) : (f : Fun) → f.Ans
  | .hash y => P (.hash y, .hash) | .g w y => streamAt P (.g w y) | .prf key w y => streamAt P (.prf key w y)
theorem worth_fun (P) : ∀ f, worth P (funWay (true, f)) = some (funVal P f) | .hash _ => rfl | .g .. => rfl | .prf .. => rfl
def evenVal (P : (z : (Fun ⊕ Place) × Part) → Parts (Fun ⊕ Place) z) : (z : Fun ⊕ Place) → Programs.Even z
  | .inl (.hash y) => P (.inl (.hash y), .hash) | .inl (.g w y) => streamAt P (.inl (.g w y))
  | .inl (.prf key w y) => streamAt P (.inl (.prf key w y)) | .inr x => streamAt P (.inr x)
theorem worth_even (P) : ∀ z, worth P (evenWay (true, z)) = some (evenVal P z)
  | .inl (.hash _) => rfl | .inl (.g ..) => rfl | .inl (.prf ..) => rfl | .inr _ => rfl

def lowOf (u : Stream) : Stream := cat (partIn u .low) 0
theorem trunc_low (u : Stream) : trunc (lowOf u) = trunc u := funext fun i => by
  unfold trunc; split_ifs with h
  exacts [dif_pos (by omega), rfl]
theorem worth_short (P : (z : Z × Part) → Parts Z z) (z : Z) : worth P (short z) = some (lowOf (streamAt P z)) :=
  congrArg (fun u => some (cat u 0)) (low_cat ..).symm
def funLow : (f : Fun) → f.Ans → f.Ans | .hash _, v => v | .g .., v => lowOf v | .prf .., v => lowOf v
def evenLow : (z : Fun ⊕ Place) → Programs.Even z → Programs.Even z | .inl f, v => funLow f v | .inr _, v => lowOf v
theorem cut_fun (P) : ∀ f, ∃ v, worth P (funWay (true, f)) = some v ∧ worth P (funWay (false, f)) = some (funLow f v)
  | .hash _ => ⟨_, rfl, rfl⟩ | .g .. => ⟨_, rfl, worth_short _ _⟩ | .prf .. => ⟨_, rfl, worth_short _ _⟩
theorem cut_even (P) : ∀ z, ∃ v, worth P (evenWay (true, z)) = some v ∧ worth P (evenWay (false, z)) = some (evenLow z v)
  | .inl (.hash _) => ⟨_, rfl, rfl⟩ | .inl (.g ..) => ⟨_, rfl, worth_short _ _⟩
  | .inl (.prf ..) => ⟨_, rfl, worth_short _ _⟩ | .inr _ => ⟨_, rfl, worth_short _ _⟩
theorem light_of {t t' : (x : Q) → R x → R x} (e : ∀ x v, t x (t' x v) = t x v) : ∀ {p : Prog Q R α}, Light t p → Light t' p
  | .ret _, _ => trivial
  | .draw _ _, h => fun b => light_of e (h b)
  | .ask x k, h => ⟨fun v => (h.1 _).symm.trans ((congrArg k (e x v)).trans (h.1 v)), fun v => light_of e (h.2 v)⟩
theorem fun_low : ∀ f v, funPart f (funLow f v) = funPart f v | .hash _, _ => rfl | .g .., _ => trunc_low _ | .prf .., _ => trunc_low _
variable {G : Setup} (k : Kit G)
theorem safe_light (x : SecretCall G) (s : Safe G) (e : heavy x = false) : Light (ownPart funLow) ((safe k false).host x s) :=
  light_of (fun | .inl _, _ => rfl | .inr f, v => fun_low f v) (Programs.safe_light k x s e)
theorem relay_light (x) (t : Programs.Shelf G) (e : heavier x = false) : Light (ownPart evenLow) ((relay' k α).host x t) :=
  light_of (fun | .inl _, _ => rfl | .inr (.inl f), v => fun_low f v | .inr (.inr _), v => trunc_low v) (Programs.relay_light k x t e)
end MoulinMajority.Counted.Forgery.Laws
