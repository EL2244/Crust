import MoulinMajority.Sealed.OnBytes.Keys.Tables.Atoms
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # The involution between the tables of the two sides, with the further points -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
/-! ## Further values as prefixes of strings -/
section Cuts
variable {T : Site} {pk : Party G → Bytes} {cx : Bytes} {x : More G} {f : Fun} {k : ℕ}
def lenOf : More G → ℕ | .half .. | .source _ => 64 | .coins .. => 32 | _ => 0
theorem fixes_none' (y : x.Ans) (h : lenOf x ≤ k) : x.fixes y k = none := by
  cases x
  all_goals first | rfl | exact (ofFn_at ..).trans (dif_neg (not_lt.2 h))
theorem fixes_cut' (u : ℕ → Fin 256) (h : k < lenOf x) : x.fixes (x.cut u) k = some (u k) := by
  cases x
  all_goals first | exact absurd h (Nat.not_lt_zero _) | exact (ofFn_at ..).trans (dif_pos h)
theorem cut_fixes' (y : x.Ans) {u : ℕ → Fin 256} (pos : lenOf x ≠ 0) (h : ∀ k < lenOf x, ∀ v, x.fixes y k = some v → u k = v) : x.cut u = y := by
  cases x
  all_goals first | exact absurd rfl pos | exact funext fun k => h k k.2 _ ((ofFn_at ..).trans (dif_pos k.2))
theorem len_le' (h : T.input pk cx x = some f) : lenOf x ≠ 0 ∧ lenOf x ≤ sizeOf' f := by
  cases x
  all_goals simp only [Site.input] at h
  all_goals first | (obtain ⟨-, rfl⟩ := ite_some h; exact ⟨by simp [lenOf], by simp [lenOf, sizeOf', prfIn]⟩) |
    (cases h; exact ⟨by simp [lenOf], by simp [lenOf, sizeOf', xofIn]⟩) | cases h
/-- A point that is neither the streams of wide integers nor a pad. -/
def Single : More G → Prop | .wide _ | .pad .. => False | _ => True
theorem single_of' (h : T.input pk cx x = some f) : Single x := by cases x <;> trivial
end Cuts

/-! ## The involution -/
/-- The slots of the first family, the further values of the process, and the spare ones. -/
abbrev Slot (G : Setup) := OnBytes.Slot G ⊕ More G ⊕ More G
abbrev Slot.Ans (G : Setup) : Slot G → Type := Two (OnBytes.Slot.Ans G) (Two More.Ans More.Ans)
abbrev Slots (G : Setup) := (z : Slot G) → Slot.Ans G z
variable (T : Site) (pk : Party G → Bytes) (cx : Bytes) (g : Slots G)
def inner : OnBytes.Slots G := fun z => g (.inl z)
def padHalf (y : Pad) (h : Bool) : MoulinMajority.Drawn := fun n => if h then (y n).2.val else (y n).1.val
def atomAt (f : Fun) : Atom G → f.Ans
  | .whole x => ofBytes f fun k => (x.fixes (g (.inr (.inl x))) k).getD (bytesOf f (g (.inl (.inr (.inl f)))) k)
  | .wide seed j => ofBytes f (nth (g (.inr (.inl (.wide seed))) j))
  | .pad k rid a b h => if (str (inner g) f).Spent (modulus h) then g (.inl (.inr (.inl f))) else
      ofBytes f (nth ((str (inner g) f).fill (modulus h) (padHalf (g (.inr (.inl (.pad k rid a b)))) h)))
def drawnOn {m : ℕ} (f : Fun) (h : Bool) (t : ZMod m) (n : Fin (2 ^ 21)) : ZMod m :=
  if (str (inner g) f).Spent (modulus h) then t else ((str (inner g) f).draw (modulus h) n : ZMod m)
def valueAt : (x : More G) → x.Ans
  | .wide seed => fun j => str (inner g) (wideIn seed j)
  | .pad k rid a b => if (T.setting pk).Names [a, b] then fun n =>
      (drawnOn g (padIn k rid a b false) false (g (.inr (.inl (.pad k rid a b))) n).1 n, drawnOn g (padIn k rid a b true) true (g (.inr (.inl (.pad k rid a b))) n).2 n)
    else g (.inr (.inr (.pad k rid a b)))
  | x => (T.input pk cx x).elim (g (.inr (.inr x))) fun f => x.cut (bytesOf f (g (.inl (.inr (.inl f)))))
def flipped : Slots G
  | .inl (.inr (.inl f)) => if h : ∃ a : Atom G, a.input T pk cx = some f then atomAt g f h.choose
    else OnBytes.flipped (T.setting pk) (inner g) (.inr (.inl f))
  | .inl z => OnBytes.flipped (T.setting pk) (inner g) z
  | .inr (.inl x) => valueAt T pk cx g x
  | .inr (.inr x) => if T.Reads pk cx x then g (.inr (.inr x)) else g (.inr (.inl x))
/-- A slot of the first family that no further atom names. -/
def Other (z : OnBytes.Slot G) : Prop := ∀ f, z = .inr (.inl f) → ¬ ∃ a : Atom G, a.input T pk cx = some f
variable {T pk cx g} {x : More G} {f : Fun}
theorem flip_other {z} (h : Other T pk cx z) : flipped T pk cx g (.inl z) = OnBytes.flipped (T.setting pk) (inner g) z := by
  rcases z with x | f | x
  exacts [rfl, dif_neg (h f rfl), rfl]
theorem other_point (x : Point G) : Other T pk cx (.inl x) := nofun
theorem other_spare (x : Point G) : Other T pk cx (.inr (.inr x)) := nofun
theorem other_atom {b : OnBytes.Atom G} (e : b.input (T.setting pk) = some f) : Other T pk cx (.inr (.inl f)) := fun _ u ⟨_, h⟩ => by
  cases u; exact Atom.apart h ⟨b, e⟩
theorem valueAt_single (h : Single x) : valueAt T pk cx g x = (T.input pk cx x).elim (g (.inr (.inr x))) fun f => x.cut (bytesOf f (g (.inl (.inr (.inl f))))) := by
  cases x <;> first | rfl | exact h.elim
theorem reads_single (h : Single x) : T.Reads pk cx x ↔ (T.input pk cx x).isSome := by
  cases x <;> first | exact Iff.rfl | exact h.elim
theorem padHalf_lt (y : Pad) (h n) : padHalf y h n < modulus h := by
  cases h; exacts [ZMod.val_lt (y n).1, ZMod.val_lt (y n).2]
theorem flip_spare (x : More G) : flipped T pk cx g (.inr (.inr x)) = if T.Reads pk cx x then g (.inr (.inr x)) else g (.inr (.inl x)) := rfl
theorem val_pad {k rid : Dig} {a b : Party G} : flipped T pk cx g (.inr (.inl (.pad k rid a b))) = if (T.setting pk).Names [a, b] then fun n =>
      (drawnOn g (padIn k rid a b false) false (g (.inr (.inl (.pad k rid a b))) n).1 n, drawnOn g (padIn k rid a b true) true (g (.inr (.inl (.pad k rid a b))) n).2 n)
    else g (.inr (.inr (.pad k rid a b))) := rfl
theorem str_pad (g : Slots G) (k rid a b h) : str (inner g) (padIn (G := G) k rid a b h) = g (.inl (.inr (.inl (padIn k rid a b h)))) := funext fun k => dif_pos k.2
theorem str_wide (g : Slots G) (s j) : str (inner g) (wideIn s j) = g (.inl (.inr (.inl (wideIn s j)))) := funext fun k => dif_pos k.2
/-- The groups of the first family meet no further atom. -/
theorem other_of_group {y z} (h : Other T pk cx z) (e : groupOf (T.setting pk) y = groupOf (T.setting pk) z) : Other T pk cx y := fun f u ⟨a, c⟩ => by
  subst u
  have : groupOf (T.setting pk) (.inr (.inl f)) = .inr f := dif_neg (Atom.apart c)
  rw [this] at e
  rcases z with x | f' | x
  · cases e
  · simp only [groupOf] at e
    split_ifs at e
    cases e; exact h f rfl ⟨a, c⟩
  · cases e
variable (first : ∀ (a a' : OnBytes.Atom G) f, a.input (T.setting pk) = some f → a'.input (T.setting pk) = some f → a = a')
  (one : ∀ (a a' : Atom G) f, a.input T pk cx = some f → a'.input T pk cx = some f → a = a')
include first in
theorem flip_back {z} (h : Other T pk cx z) : OnBytes.flipped (T.setting pk) (inner (flipped T pk cx g)) z = g (.inl z) :=
  (flip_near first z fun _ e => flip_other (other_of_group h e)).trans (congrFun (OnBytes.flip_flip first (inner g)) z)
include one
theorem flip_atom {a : Atom G} (h : a.input T pk cx = some f) : flipped T pk cx g (.inl (.inr (.inl f))) = atomAt g f a := by
  have e : ∃ a : Atom G, a.input T pk cx = some f := ⟨a, h⟩
  exact (dif_pos e).trans (congrArg _ (one _ _ _ e.choose_spec h))
theorem str_flip {k rid a b h} (n : (T.setting pk).Names [a, b]) : let f := padIn k rid a b h
    str (inner (flipped T pk cx g)) f = if (str (inner g) f).Spent (modulus h) then str (inner g) f
      else (str (inner g) f).fill (modulus h) (padHalf (g (.inr (.inl (.pad k rid a b)))) h) := by
  intro f
  rw [str_pad, flip_atom one (a := .pad k rid a b h) (if_pos n), atomAt]
  split_ifs with c
  · exact (str_pad ..).symm
  · exact funext fun k => dif_pos k.2
theorem spent_flip {k rid a b h} (n : (T.setting pk).Names [a, b]) :
    (str (inner (flipped T pk cx g)) (padIn k rid a b h)).Spent (modulus h) ↔ (str (inner g) (padIn k rid a b h)).Spent (modulus h) := by
  rw [str_flip one n]; split_ifs with c
  · rfl
  · exact iff_of_false (full_fill c (padHalf_lt _ h)) c
include first in
theorem flip_flip : Involutive (flipped T pk cx) := fun g => funext fun z => by
  rcases z with z | x | x
  · by_cases o : Other T pk cx z
    · exact (flip_other o).trans (flip_back first o)
    simp only [Other, not_forall, not_not] at o
    obtain ⟨f, rfl, a, e⟩ := o
    rw [flip_atom one e]
    cases a with
    | whole x =>
      have e : T.input pk cx x = some f := e
      refine (of_congr fun k hk => ?_).trans (of_bytes _)
      rw [show flipped T pk cx g (.inr (.inl x)) = _ from valueAt_single (single_of' e), e]
      by_cases l : k < lenOf x
      · exact congrArg (Option.getD · _) (fixes_cut' _ l)
      · rw [fixes_none' _ (not_lt.1 l), flip_atom one (a := .whole x) e, atomAt, Option.getD_none, bytes_of _ hk, fixes_none' _ (not_lt.1 l)]; rfl
    | wide s j =>
      obtain rfl : wideIn s j = f := Option.some.inj e
      exact Eq.trans (funext fun k => dif_pos k.2) (str_wide ..)
    | pad k rid a b h =>
      obtain ⟨n, rfl⟩ := ite_some e
      rw [atomAt]
      by_cases c : (str (inner g) (padIn k rid a b h)).Spent (modulus h)
      · rw [if_pos ((spent_flip one n).2 c), flip_atom one e, atomAt, if_pos c]
      · have hv : padHalf (flipped T pk cx g (.inr (.inl (.pad k rid a b)))) h = fun i : Fin (2 ^ 21) => (str (inner g) (padIn k rid a b h)).draw (modulus h) i :=
          funext fun i => by
            have lt := drawn_lt h (str (inner g) (padIn k rid a b h)) i
            cases h
            · show (flipped T pk cx g (.inr (.inl (.pad k rid a b))) i).1.val = _
              rw [val_pad, if_pos n]; simp only [drawnOn, if_neg c]; exact ZMod.val_cast_of_lt lt
            · show (flipped T pk cx g (.inr (.inl (.pad k rid a b))) i).2.val = _
              rw [val_pad, if_pos n]; simp only [drawnOn, if_neg c]; exact ZMod.val_cast_of_lt lt
        rw [if_neg fun d => c ((spent_flip one n).1 d), str_flip one n, if_neg c, fill_fill c (padHalf_lt _ h), hv, fill_self c, str_pad]
        exact funext fun k => dif_pos k.2
  · by_cases s : Single x
    · refine (valueAt_single s).trans ?_
      cases e : T.input pk cx x with
      | none => exact (flip_spare x).trans (if_neg fun c => by have := (reads_single s).1 c; rw [e] at this; cases this)
      | some f =>
        obtain ⟨p, l⟩ := len_le' e
        refine cut_fixes' _ p fun k hk v ev => ?_
        rw [flip_atom one (a := .whole x) e, atomAt, bytes_of _ (hk.trans_le l), ev]; rfl
    cases x with
    | wide u =>
      funext j
      exact (str_wide _ u j).trans ((flip_atom one (a := .wide u j) rfl).trans (funext fun k => dif_pos k.2))
    | pad k rid a b =>
      rw [val_pad]; split_ifs with n
      swap; · exact (flip_spare _).trans (if_neg n)
      funext i
      have go {m : ℕ} [NeZero m] (h : Bool) (t t' : ZMod m) (ht : padHalf (g (.inr (.inl (.pad k rid a b)))) h i = t.val)
          (e₁ : t' = drawnOn g (padIn k rid a b h) h t i) : drawnOn (flipped T pk cx g) (padIn k rid a b h) h t' i = t := by
        unfold drawnOn at *
        by_cases c : (str (inner g) (padIn k rid a b h)).Spent (modulus h)
        · rw [if_pos ((spent_flip one n).2 c), e₁, if_pos c]
        · rw [if_neg fun d => c ((spent_flip one n).1 d), str_flip one n, if_neg c, fill_draw _ (padHalf_lt _ h), ht, ZMod.natCast_zmod_val]
      exact Prod.ext (go (m := Moulin.P) false _ _ rfl (by rw [val_pad, if_pos n])) (go (m := q) true _ _ rfl (by rw [val_pad, if_pos n]))
    | _ => exact (s trivial).elim
  · rw [flip_spare]
    split_ifs with c
    · exact (flip_spare x).trans (if_pos c)
    by_cases s : Single x
    · refine (valueAt_single s).trans ?_
      rw [Option.not_isSome_iff_eq_none.1 fun u => c ((reads_single s).2 u)]; rfl
    cases x with
    | wide => exact (c trivial).elim
    | pad => exact val_pad.trans (if_neg c)
    | _ => exact (s trivial).elim
end MoulinMajority.Sealed.OnBytes.Keys.Making
