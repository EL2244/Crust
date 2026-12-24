import MoulinMajority.Sealed.OnBytes.Moves.Tables.Cuts
/-! # The involution between the tables of the two sides -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
/-- The values of the process, the strings, and the spare values. -/
abbrev Slot (G : Setup) := Pt G ⊕ Fun ⊕ Pt G
abbrev Slot.Ans (G : Setup) : Slot G → Type := Two (Pt.Ans G) (Two Fun.Ans (Pt.Ans G))
abbrev Slots (G : Setup) := (z : Slot G) → Slot.Ans G z
abbrev Row' := Fin (2 ^ 21) → Twin
variable (T : Site) (w : Pinned G) (top : Made → Bytes) (g : Slots G)
def str (f : Fun) : Stream := fun k => bytesOf f (g (.inr (.inl f))) k
def halfAt (y : Row') (h : Bool) : Drawn := fun n => if h then (y n).2.val else (y n).1.val
/-- The string whose draws are the values y. -/
def fillAt (f : Fun) (h : Bool) (y : Row') : f.Ans :=
  if (str g f).Spent (modulus h) then g (.inr (.inl f)) else ofBytes f (nth ((str g f).fill (modulus h) (halfAt y h)))
def drawnOn {m : ℕ} (o : Option Fun) (h : Bool) (t s : ZMod m) (n : Fin (2 ^ 21)) : ZMod m :=
  o.elim s fun f => if (str g f).Spent (modulus h) then t else ((str g f).draw (modulus h) n : ZMod m)
/-- The values in both fields from the strings at o: t are the values of the process and s the spare ones. -/
def pairAt (o : Bool → Option Fun) (t s : Row') : Row' := fun n => (drawnOn g (o false) false (t n).1 (s n).1 n, drawnOn g (o true) true (t n).2 (s n).2 n)
def spareOf (o : Bool → Option Fun) (t s : Row') : Row' := fun n => (if (o false).isSome then (s n).1 else (t n).1, if (o true).isSome then (s n).2 else (t n).2)
def wholeAt (f : Fun) (x : Pt G) : f.Ans := ofBytes f fun k => (fixAt x (g (.inl x)) k).getD (bytesOf f (g (.inr (.inl f))) k)
def atomAt (f : Fun) : Atom G → f.Ans
  | .whole x => wholeAt g f (.inl x)
  | .more x => wholeAt g f (.inr x)
  | .stream rk n u h => fillAt g f h (g (.inl (.inl (.streams rk n))) u)
  | .pad k rid n h => fillAt g f h (g (.inl (.inr (.pad k rid n))))
  | .dither seed rid salt n c j => ofBytes f (nth (g (.inl (.inl (.dither seed rid salt n c))) j))
  | .wide key j => ofBytes f (nth (g (.inl (.inr (.wide key))) j))
def flipValue : (x : Pt G) → Pt.Ans G x
  | .inl (.streams rk n) => fun u => pairAt g (streamIn rk n u) (g (.inl (.inl (.streams rk n))) u) (g (.inr (.inr (.inl (.streams rk n)))) u)
  | .inr (.pad k rid n) => pairAt g (padIn k rid n) (g (.inl (.inr (.pad k rid n)))) (g (.inr (.inr (.inr (.pad k rid n)))))
  | .inl (.dither seed rid salt n c) => if n < 2 ^ 16 then fun j => str g (ditherIn seed rid salt n c j) else g (.inr (.inr (.inl (.dither seed rid salt n c))))
  | .inr (.wide key) => fun j => str g (wideIn key j)
  | x => (inp T w top x).elim (g (.inr (.inr x))) fun f => cutAt x (bytesOf f (g (.inr (.inl f))))
def spareAt : (x : Pt G) → Pt.Ans G x
  | .inl (.streams rk n) => fun u => spareOf (streamIn rk n u) (g (.inl (.inl (.streams rk n))) u) (g (.inr (.inr (.inl (.streams rk n)))) u)
  | .inr (.pad k rid n) => spareOf (padIn k rid n) (g (.inl (.inr (.pad k rid n)))) (g (.inr (.inr (.inr (.pad k rid n)))))
  | .inl (.dither seed rid salt n c) => if n < 2 ^ 16 then g (.inr (.inr (.inl (.dither seed rid salt n c)))) else g (.inl (.inl (.dither seed rid salt n c)))
  | .inr (.wide key) => g (.inr (.inr (.inr (.wide key))))
  | x => if (inp T w top x).isSome then g (.inr (.inr x)) else g (.inl x)
def flipped : Slots G
  | .inl x => flipValue T w top g x
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input T w.1 w.cx top = some f then atomAt g f h.choose else g (.inr (.inl f))
  | .inr (.inr x) => spareAt T w top g x
variable {T w top g} {g' : Slots G} {x : Pt G} {f : Fun}
theorem flipValue_single (h : Single x) : flipValue T w top g x = (inp T w top x).elim (g (.inr (.inr x))) fun f => cutAt x (bytesOf f (g (.inr (.inl f)))) := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem spareAt_single (h : Single x) : spareAt T w top g x = if (inp T w top x).isSome then g (.inr (.inr x)) else g (.inl x) := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem many (h : ¬ Single x) : (∃ rk n, x = .inl (.streams rk n)) ∨ (∃ k rid n, x = .inr (.pad k rid n)) ∨ (∃ seed rid salt n c, x = .inl (.dither seed rid salt n c)) ∨
    ∃ key, x = .inr (.wide key) := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | exact (h trivial).elim | simp
theorem atomAt_of (x : Pt G) : atomAt g f (atomOf x) = wholeAt g f x := by cases x <;> rfl
theorem halfAt_lt (y : Row') (h n) : halfAt y h n < modulus h := by
  cases h; exacts [ZMod.val_lt (y n).1, ZMod.val_lt (y n).2]
theorem str_of (wide : sizeOf' f = 2 ^ 25) {S : Stream} (e : g (.inr (.inl f)) = ofBytes f (nth S)) : str g f = S := funext fun k => by
  rw [str, e, bytes_of _ (k.2.trans_eq wide.symm)]; exact dif_pos k.2
theorem of_str (g : Slots G) (f : Fun) : ofBytes f (nth (str g f)) = g (.inr (.inl f)) :=
  (of_congr fun k u => dif_pos (u.trans_le (size_le f))).trans (of_bytes _)
theorem str_congr (h : g (.inr (.inl f)) = g' (.inr (.inl f))) : str g f = str g' f := by unfold str; rw [h]
theorem str_fill (wide : sizeOf' f = 2 ^ 25) {h y} (e : g' (.inr (.inl f)) = fillAt g f h y) :
    str g' f = if (str g f).Spent (modulus h) then str g f else (str g f).fill (modulus h) (halfAt y h) := by
  unfold fillAt at e; split_ifs at e ⊢
  exacts [str_congr e, str_of wide e]
theorem spent_fill (wide : sizeOf' f = 2 ^ 25) {h y} (e : g' (.inr (.inl f)) = fillAt g f h y) : (str g' f).Spent (modulus h) ↔ (str g f).Spent (modulus h) := by
  rw [str_fill wide e]; split_ifs with c
  exacts [Iff.rfl, iff_of_false (full_fill c (halfAt_lt _ h)) c]
section Field
variable {o : Bool → Option Fun} {t s : Row'} (H : ∀ h f, o h = some f → sizeOf' f = 2 ^ 25 ∧ g' (.inr (.inl f)) = fillAt g f h t)
include H
theorem pair_back : pairAt g' o (pairAt g o t s) (spareOf o t s) = t := by
  funext k
  have go {m : ℕ} [NeZero m] (h : Bool) (a b : ZMod m) (ht : halfAt t h k = a.val) :
      drawnOn g' (o h) h (drawnOn g (o h) h a b k) (if (o h).isSome then b else a) k = a := by
    unfold drawnOn
    cases e : o h with
    | none => rfl
    | some f =>
      obtain ⟨u, v⟩ := H h f e
      dsimp only [Option.elim]
      by_cases c : (str g f).Spent (modulus h)
      · rw [if_pos ((spent_fill u v).2 c), if_pos c]
      · rw [if_neg fun d => c ((spent_fill u v).1 d), str_fill u v, if_neg c, fill_draw _ (halfAt_lt _ h), ht, ZMod.natCast_zmod_val]
  exact Prod.ext (go (m := Moulin.P) false _ _ rfl) (go (m := q) true _ _ rfl)
theorem fill_back {h} (e : o h = some f) : fillAt g' f h (pairAt g o t s) = g (.inr (.inl f)) := by
  obtain ⟨u, v⟩ := H h f e
  rw [fillAt]
  by_cases c : (str g f).Spent (modulus h)
  · rw [if_pos ((spent_fill u v).2 c), v, fillAt, if_pos c]
  have hv : halfAt (pairAt g o t s) h = fun k : Fin (2 ^ 21) => (str g f).draw (modulus h) k := funext fun k => by
    have lt := drawn_lt h (str g f) k
    cases h <;> simp only [halfAt, pairAt, drawnOn, e, Option.elim, if_neg c, if_true, Bool.false_eq_true, if_false] <;> exact ZMod.val_cast_of_lt lt
  rw [if_neg fun d => c ((spent_fill u v).1 d), str_fill u v, if_neg c, fill_fill c (halfAt_lt _ h), hv, fill_self c, of_str]
omit H in
theorem spare_back : spareOf o (pairAt g o t s) (spareOf o t s) = s := by
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [spareOf, pairAt, drawnOn]
  · cases o false <;> rfl
  · cases o true <;> rfl
end Field
variable (one : ∀ (a a' : Atom G) f, a.input T w.1 w.cx top = some f → a'.input T w.1 w.cx top = some f → a = a')
include one
theorem flip_atom {a : Atom G} (h : a.input T w.1 w.cx top = some f) : flipped T w top g (.inr (.inl f)) = atomAt g f a := by
  have e : ∃ a : Atom G, a.input T w.1 w.cx top = some f := ⟨a, h⟩
  exact (dif_pos e).trans (congrArg _ (one _ _ _ e.choose_spec h))
theorem fills_stream (rk n u) (h f) (e : streamIn rk n u h = some f) :
    sizeOf' f = 2 ^ 25 ∧ flipped T w top g (.inr (.inl f)) = fillAt g f h (g (.inl (.inl (.streams rk n))) u) :=
  ⟨by obtain ⟨_, _, rfl⟩ := stream_wide e; rfl, flip_atom one (a := .stream rk n u h) e⟩
theorem fills_pad (k rid n) (h f) (e : padIn k rid n h = some f) :
    sizeOf' f = 2 ^ 25 ∧ flipped T w top g (.inr (.inl f)) = fillAt g f h (g (.inl (.inr (.pad k rid n)))) :=
  ⟨by obtain ⟨_, _, _, rfl⟩ := pad_wide e; rfl, flip_atom one (a := .pad k rid n h) e⟩
theorem flip_flip : Involutive (flipped T w top) := fun g => funext fun z => by
  rcases z with x | f | x
  · by_cases s : Single x
    · refine (flipValue_single s).trans ?_
      cases e : inp T w top x with
      | none => exact (spareAt_single s).trans (by rw [e]; rfl)
      | some f =>
        obtain ⟨p, l⟩ := len_within e
        refine cut_fix _ p fun k hk v ev => ?_
        rw [flip_atom one e, atomAt_of, wholeAt, bytes_of _ (hk.2.trans_le l), ev]; rfl
    obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c, rfl⟩ | ⟨key, rfl⟩ := many s
    · exact funext fun u => pair_back (fills_stream one rk n u)
    · exact pair_back (fills_pad one k rid n)
    · by_cases u : n < 2 ^ 16
      · exact (if_pos u).trans (funext fun j => str_of rfl (flip_atom one (a := .dither seed rid salt n c j) (if_pos u)))
      · exact (if_neg u).trans (if_neg u)
    · exact funext fun j => str_of rfl (flip_atom one (a := .wide key j) rfl)
  · by_cases c : ∃ a : Atom G, a.input T w.1 w.cx top = some f
    swap; · exact (dif_neg c).trans (dif_neg c)
    obtain ⟨a, e⟩ := c
    rw [flip_atom one e]
    have whole (x : Pt G) (e : inp T w top x = some f) : wholeAt (flipped T w top g) f x = g (.inr (.inl f)) := by
      refine (of_congr fun k hk => ?_).trans (of_bytes _)
      rw [show flipped T w top g (.inl x) = _ from flipValue_single (single_of e), e]
      by_cases l : Covers x k
      · exact congrArg (Option.getD · _) (fix_cut _ l)
      · have lt := hk.trans_le (size_le f)
        rw [fix_none _ l lt, flip_atom one e, atomAt_of, wholeAt, Option.getD_none, bytes_of _ hk, fix_none _ l lt]; rfl
    cases a with
    | whole x => exact whole (.inl x) e
    | more x => exact whole (.inr x) e
    | stream rk n u h => exact fill_back (fills_stream one rk n u) e
    | pad k rid n h => exact fill_back (fills_pad one k rid n) e
    | dither seed rid salt n c j =>
      obtain ⟨u, rfl⟩ := ite_some e
      rw [atomAt, show flipped T w top g (.inl (.inl (.dither seed rid salt n c))) = _ from if_pos u, of_str]
    | wide key j => cases e; exact of_str g (wideIn key j)
  · by_cases s : Single x
    · refine (spareAt_single s).trans ?_
      split_ifs with c
      · exact (spareAt_single s).trans (if_pos c)
      · refine (flipValue_single s).trans ?_
        rw [Option.not_isSome_iff_eq_none.1 c]; rfl
    obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c, rfl⟩ | ⟨key, rfl⟩ := many s
    · exact funext fun u => spare_back
    · exact spare_back
    · by_cases u : n < 2 ^ 16
      · exact (if_pos u).trans (if_pos u)
      · exact (if_neg u).trans (if_neg u)
    · rfl
end MoulinMajority.Sealed.OnBytes.Moves.Making
