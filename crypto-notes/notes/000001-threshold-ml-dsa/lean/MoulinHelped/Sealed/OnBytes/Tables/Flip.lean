import MoulinHelped.Sealed.OnBytes.Tables.Cuts
/-! # The involution between the tables of the two sides -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

open MoulinHelped.Byte
/-- The values of the process, the strings, and the spare values. -/
abbrev Slot (G : Setup) := Point G ⊕ Fun ⊕ Point G
abbrev Slot.Ans (G : Setup) : Slot G → Type := Two Point.Ans (Two Fun.Ans Point.Ans)
abbrev Slots (G : Setup) := (z : Slot G) → Slot.Ans G z
variable (N : Setting G V) (g : Slots G)
def str (f : Fun) : Stream := fun k => bytesOf f (g (.inr (.inl f))) k
def half (y : PairStreams) (u : Use) (h : Bool) : Drawn := fun n => if h then (y u n).2.val else (y u n).1.val
def lane (y : Lane) (h : Bool) : Drawn := fun n => if h then (y n).2.val else (y n).1.val
def atomAt (f : Fun) : Atom G → f.Ans
  | .whole x => ofBytes f fun k => (x.fixes (g (.inl x)) k).getD (bytesOf f (g (.inr (.inl f))) k)
  | .stream rk a b u h => if (str g f).Spent (modulus h) then g (.inr (.inl f)) else
      ofBytes f (nth ((str g f).fill (modulus h) (half (g (.inl (.streams rk a b))) u h)))
  | .dither seed rid salt i c j => ofBytes f (nth (g (.inl (.dither seed rid salt i c)) j))
  | .pad k v p h => if (str g f).Spent (modulus h) then g (.inr (.inl f)) else
      ofBytes f (nth ((str g f).fill (modulus h) (lane (g (.inl (.keyed k (.pad v p)))) h)))
/-- One half of the streams of a pair, from the strings: t are the values of the process and s the spare ones. -/
def drawnAt {m : ℕ} (o : Option Fun) (h : Bool) (t s : ZMod m) (n : Fin (2 ^ 21)) : ZMod m :=
  o.elim s fun f => if (str g f).Spent (modulus h) then t else ((str g f).draw (modulus h) n : ZMod m)
def flipValue : (x : Point G) → x.Ans
  | .streams rk a b => if N.Names [a, b] then fun u n =>
      (drawnAt g (streamIn rk a b u false) false (g (.inl (.streams rk a b)) u n).1 (g (.inr (.inr (.streams rk a b))) u n).1 n,
       drawnAt g (streamIn rk a b u true) true (g (.inl (.streams rk a b)) u n).2 (g (.inr (.inr (.streams rk a b))) u n).2 n)
    else g (.inr (.inr (.streams rk a b)))
  | .dither seed rid salt i c => if N.Names [i] then fun j => str g (ditherIn seed rid salt i c j)
    else g (.inr (.inr (.dither seed rid salt i c)))
  | .keyed k (.pad v p) => if N.Names [p.1, p.2] then fun n =>
      (drawnAt g (some (padIn k v p false)) false (g (.inl (.keyed k (.pad v p))) n).1 0 n, drawnAt g (some (padIn k v p true)) true (g (.inl (.keyed k (.pad v p))) n).2 0 n)
    else g (.inr (.inr (.keyed k (.pad v p))))
  | x => (N.input x).elim (g (.inr (.inr x))) fun f => x.cut (bytesOf f (g (.inr (.inl f))))
def spareAt : (x : Point G) → x.Ans
  | .streams rk a b => if N.Names [a, b] then fun u n =>
      (if (streamIn rk a b u false).isSome then (g (.inr (.inr (.streams rk a b))) u n).1 else (g (.inl (.streams rk a b)) u n).1,
       if (streamIn rk a b u true).isSome then (g (.inr (.inr (.streams rk a b))) u n).2 else (g (.inl (.streams rk a b)) u n).2)
    else g (.inl (.streams rk a b))
  | .dither seed rid salt i c => if N.Names [i] then g (.inr (.inr (.dither seed rid salt i c))) else g (.inl (.dither seed rid salt i c))
  | .keyed k (.pad v p) => if N.Names [p.1, p.2] then g (.inr (.inr (.keyed k (.pad v p)))) else g (.inl (.keyed k (.pad v p)))
  | x => if (N.input x).isSome then g (.inr (.inr x)) else g (.inl x)
def flipped : Slots G
  | .inl x => flipValue N g x
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input N = some f then atomAt g f h.choose else g (.inr (.inl f))
  | .inr (.inr x) => spareAt N g x
/-- A point that is neither the streams of a pair nor a dither nor a pad. -/
def Point.Single : Point G → Prop | .streams .. | .dither .. | .keyed _ (.pad ..) => False | _ => True
variable {N g} {x : Point G} {f : Fun}
theorem single_of (h : N.input x = some f) : x.Single := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> trivial
theorem flipValue_single (h : x.Single) : flipValue N g x = (N.input x).elim (g (.inr (.inr x))) fun f => x.cut (bytesOf f (g (.inr (.inl f)))) := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem spareAt_single (h : x.Single) : spareAt N g x = if (N.input x).isSome then g (.inr (.inr x)) else g (.inl x) := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem half_lt (y : PairStreams) (u h n) : half y u h n < modulus h := by
  cases h; exacts [ZMod.val_lt (y u n).1, ZMod.val_lt (y u n).2]
theorem lane_lt (y : Lane) (h n) : lane y h n < modulus h := by
  cases h; exacts [ZMod.val_lt (y n).1, ZMod.val_lt (y n).2]
theorem not_single (s : ¬ x.Single) : (∃ rk a b, x = .streams rk a b) ∨ (∃ seed rid salt i c, x = .dither seed rid salt i c) ∨ ∃ k v p, x = .keyed k (.pad v p) := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | exact (s trivial).elim | exact .inl ⟨_, _, _, rfl⟩ | exact .inr (.inl ⟨_, _, _, _, _, rfl⟩) | exact .inr (.inr ⟨_, _, _, rfl⟩)
section
variable (g) {rk seed rid salt : Dig} {a b i : Party G} {c : Fin 64}
theorem val_streams : flipped N g (.inl (.streams rk a b)) = if N.Names [a, b] then fun u n =>
      (drawnAt g (streamIn rk a b u false) false (g (.inl (.streams rk a b)) u n).1 (g (.inr (.inr (.streams rk a b))) u n).1 n,
       drawnAt g (streamIn rk a b u true) true (g (.inl (.streams rk a b)) u n).2 (g (.inr (.inr (.streams rk a b))) u n).2 n)
    else g (.inr (.inr (.streams rk a b))) := rfl
theorem val_dither (n : N.Names [i]) (j) : flipped N g (.inl (.dither seed rid salt i c)) j = str g (ditherIn seed rid salt i c j) :=
  congrFun (show flipValue N g (.dither seed rid salt i c) = fun j => str g (ditherIn seed rid salt i c j) from if_pos n) j
theorem val_dither' (n : ¬ N.Names [i]) : flipped N g (.inl (.dither seed rid salt i c)) = g (.inr (.inr (.dither seed rid salt i c))) :=
  show flipValue N g (.dither seed rid salt i c) = _ from if_neg n
theorem spare_streams : flipped N g (.inr (.inr (.streams rk a b))) = if N.Names [a, b] then fun u n =>
      (if (streamIn rk a b u false).isSome then (g (.inr (.inr (.streams rk a b))) u n).1 else (g (.inl (.streams rk a b)) u n).1,
       if (streamIn rk a b u true).isSome then (g (.inr (.inr (.streams rk a b))) u n).2 else (g (.inl (.streams rk a b)) u n).2)
    else g (.inl (.streams rk a b)) := rfl
theorem spare_dither (n : N.Names [i]) : flipped N g (.inr (.inr (.dither seed rid salt i c))) = g (.inr (.inr (.dither seed rid salt i c))) :=
  show spareAt N g (.dither seed rid salt i c) = _ from if_pos n
theorem spare_dither' (n : ¬ N.Names [i]) : flipped N g (.inr (.inr (.dither seed rid salt i c))) = g (.inl (.dither seed rid salt i c)) :=
  show spareAt N g (.dither seed rid salt i c) = _ from if_neg n
variable {k v : Dig} {p : Party G × Party G}
theorem val_pad (n : N.Names [p.1, p.2]) : flipped N g (.inl (.keyed k (.pad v p))) = fun n =>
    (drawnAt g (some (padIn k v p false)) false (g (.inl (.keyed k (.pad v p))) n).1 0 n, drawnAt g (some (padIn k v p true)) true (g (.inl (.keyed k (.pad v p))) n).2 0 n) :=
  show flipValue N g (.keyed k (.pad v p)) = _ from if_pos n
theorem val_pad' (n : ¬ N.Names [p.1, p.2]) : flipped N g (.inl (.keyed k (.pad v p))) = g (.inr (.inr (.keyed k (.pad v p)))) :=
  show flipValue N g (.keyed k (.pad v p)) = _ from if_neg n
theorem spare_pad (n : N.Names [p.1, p.2]) : flipped N g (.inr (.inr (.keyed k (.pad v p)))) = g (.inr (.inr (.keyed k (.pad v p)))) :=
  show spareAt N g (.keyed k (.pad v p)) = _ from if_pos n
theorem spare_pad' (n : ¬ N.Names [p.1, p.2]) : flipped N g (.inr (.inr (.keyed k (.pad v p)))) = g (.inl (.keyed k (.pad v p))) :=
  show spareAt N g (.keyed k (.pad v p)) = _ from if_neg n
end
theorem str_pad (g : Slots G) (k v : Dig) (p : Party G × Party G) (h) : str g (padIn k v p h) = g (.inr (.inl (padIn k v p h))) := funext fun k => dif_pos k.2
theorem str_g (g : Slots G) (l y) : str g (.g l y) = g (.inr (.inl (.g l y))) := funext fun k => dif_pos k.2
variable (one : ∀ (a a' : Atom G) f, a.input N = some f → a'.input N = some f → a = a')
include one
theorem flip_atom {a : Atom G} (h : a.input N = some f) : flipped N g (.inr (.inl f)) = atomAt g f a := by
  have e : ∃ a : Atom G, a.input N = some f := ⟨a, h⟩
  exact (dif_pos e).trans (congrArg _ (one _ _ _ e.choose_spec h))
theorem str_flip {rk a b u h} (n : N.Names [a, b]) (e : streamIn rk a b u h = some f) : str (flipped N g) f =
    if (str g f).Spent (modulus h) then str g f else (str g f).fill (modulus h) (half (g (.inl (.streams rk a b))) u h) := by
  have := flip_atom (g := g) one (a := .stream rk a b u h) ((if_pos n).trans e)
  obtain ⟨l, y, rfl⟩ := stream_form e
  rw [str_g, this, atomAt]
  split_ifs with c
  · exact (str_g ..).symm
  · exact funext fun k => dif_pos k.2
theorem spent_flip {rk a b u h} (n : N.Names [a, b]) (e : streamIn rk a b u h = some f) :
    (str (flipped N g) f).Spent (modulus h) ↔ (str g f).Spent (modulus h) := by
  rw [str_flip one n e]; split_ifs with c
  · rfl
  · exact iff_of_false (full_fill c (half_lt _ u h)) c
theorem pad_flip {k v p h} (n : N.Names [p.1, p.2]) : str (flipped N g) (padIn k v p h) = if (str g (padIn k v p h)).Spent (modulus h) then str g (padIn k v p h)
    else (str g (padIn k v p h)).fill (modulus h) (lane (g (.inl (.keyed k (.pad v p)))) h) := by
  have := flip_atom (g := g) one (a := .pad k v p h) (if_pos n)
  rw [str_pad, this, atomAt]
  split_ifs with c
  · exact (str_pad ..).symm
  · exact funext fun k => dif_pos k.2
theorem spent_pad {k v p h} (n : N.Names [p.1, p.2]) : (str (flipped N g) (padIn k v p h)).Spent (modulus h) ↔ (str g (padIn k v p h)).Spent (modulus h) := by
  rw [pad_flip one n]; split_ifs with c
  · rfl
  · exact iff_of_false (full_fill c (lane_lt _ h)) c
theorem flip_flip : Involutive (flipped N) := fun g => funext fun z => by
  rcases z with x | f | x
  · by_cases s : x.Single
    · refine (flipValue_single s).trans ?_
      cases e : N.input x with
      | none => exact (spareAt_single s).trans (by rw [e]; rfl)
      | some f =>
        obtain ⟨p, l⟩ := len_le e
        refine cut_fixes _ p fun k hk v ev => ?_
        rw [flip_atom one (a := .whole x) e, atomAt, bytes_of _ (hk.trans_le l), ev]; rfl
    cases x with
    | streams rk a b =>
      rw [val_streams]; split_ifs with n
      swap; · rw [spare_streams, if_neg n]
      funext u k
      have go {m : ℕ} [NeZero m] (h : Bool) (t s t' s' : ZMod m) (ht : half (g (.inl (.streams rk a b))) u h k = t.val)
          (e₁ : t' = drawnAt g (streamIn rk a b u h) h t s k) (e₂ : s' = if (streamIn rk a b u h).isSome then s else t) :
          drawnAt (flipped N g) (streamIn rk a b u h) h t' s' k = t := by
        unfold drawnAt at *
        cases e : streamIn rk a b u h with
        | none => rw [e] at e₂; exact e₂
        | some f =>
          rw [e] at e₁
          dsimp only [Option.elim] at e₁ ⊢
          by_cases c : (str g f).Spent (modulus h)
          · rw [if_pos ((spent_flip one n e).2 c), e₁, if_pos c]
          · rw [if_neg fun d => c ((spent_flip one n e).1 d), str_flip one n e, if_neg c, fill_draw _ (half_lt _ u h), ht, ZMod.natCast_zmod_val]
      exact Prod.ext (go (m := Moulin.P) false _ (g (.inr (.inr (.streams rk a b))) u k).1 _ _ rfl (by rw [val_streams, if_pos n]) (by rw [spare_streams, if_pos n]))
        (go (m := q) true _ (g (.inr (.inr (.streams rk a b))) u k).2 _ _ rfl (by rw [val_streams, if_pos n]) (by rw [spare_streams, if_pos n]))
    | dither seed rid salt i c =>
      by_cases n : N.Names [i]
      · funext j
        refine (val_dither _ n j).trans ((str_g ..).trans ((flip_atom one (a := .dither seed rid salt i c j) (if_pos n)).trans ?_))
        exact funext fun k => dif_pos k.2
      · exact (val_dither' _ n).trans (spare_dither' _ n)
    | keyed k u =>
      cases u with
      | pad v p =>
        by_cases n : N.Names [p.1, p.2]
        swap; · exact (val_pad' _ n).trans (spare_pad' _ n)
        rw [val_pad _ n]; funext j
        have go {m : ℕ} [NeZero m] (h : Bool) (t t' : ZMod m) (ht : lane (g (.inl (.keyed k (.pad v p)))) h j = t.val)
            (e₁ : t' = drawnAt g (some (padIn k v p h)) h t 0 j) : drawnAt (flipped N g) (some (padIn k v p h)) h t' 0 j = t := by
          unfold drawnAt at *
          dsimp only [Option.elim] at e₁ ⊢
          by_cases c : (str g (padIn k v p h)).Spent (modulus h)
          · rw [if_pos ((spent_pad one n).2 c), e₁, if_pos c]
          · rw [if_neg fun d => c ((spent_pad one n).1 d), pad_flip one n, if_neg c, fill_draw _ (lane_lt _ h), ht, ZMod.natCast_zmod_val]
        exact Prod.ext (go (m := Moulin.P) false _ _ rfl (by rw [val_pad _ n])) (go (m := q) true _ _ rfl (by rw [val_pad _ n]))
      | _ => exact (s trivial).elim
    | _ => exact (s trivial).elim
  · by_cases c : ∃ a : Atom G, a.input N = some f
    swap; · exact (dif_neg c).trans (dif_neg c)
    obtain ⟨a, e⟩ := c
    rw [flip_atom one e]
    cases a with
    | whole x =>
      have e : N.input x = some f := e
      refine (of_congr fun k hk => ?_).trans (of_bytes _)
      rw [show flipped N g (.inl x) = _ from flipValue_single (single_of e), e]
      by_cases l : k < x.len
      · exact congrArg (Option.getD · _) (fixes_cut _ l)
      · have lt := hk.trans_le (size_le f)
        rw [fixes_none _ (not_lt.1 l) lt, flip_atom one (a := .whole x) e, atomAt, Option.getD_none, bytes_of _ hk, fixes_none _ (not_lt.1 l) lt]; rfl
    | stream rk a b u h =>
      have n : N.Names [a, b] := by by_contra n; cases (if_neg n).symm.trans e
      have e' : streamIn rk a b u h = some f := (if_pos n).symm.trans e
      rw [atomAt]
      by_cases c : (str g f).Spent (modulus h)
      · rw [if_pos ((spent_flip one n e').2 c), flip_atom one e, atomAt, if_pos c]
      · have hv : half (flipped N g (.inl (.streams rk a b))) u h = fun k : Fin (2 ^ 21) => (str g f).draw (modulus h) k := funext fun k => by
          have lt := drawn_lt h (str g f) k
          cases h
          · show (flipped N g (.inl (.streams rk a b)) u k).1.val = _
            rw [val_streams, if_pos n]; simp only [drawnAt, e', Option.elim, if_neg c]; exact ZMod.val_cast_of_lt lt
          · show (flipped N g (.inl (.streams rk a b)) u k).2.val = _
            rw [val_streams, if_pos n]; simp only [drawnAt, e', Option.elim, if_neg c]; exact ZMod.val_cast_of_lt lt
        rw [if_neg fun d => c ((spent_flip one n e').1 d), str_flip one n e', if_neg c, fill_fill c (half_lt _ u h), hv, fill_self c]
        obtain ⟨l, y, rfl⟩ := stream_form e'
        rw [str_g]; exact funext fun k => dif_pos k.2
    | dither seed rid salt i c j =>
      have n : N.Names [i] := by by_contra n; cases (if_neg n).symm.trans e
      obtain rfl : ditherIn seed rid salt i c j = f := Option.some.inj ((if_pos n).symm.trans e)
      rw [atomAt, val_dither _ n]
      exact Eq.trans (funext fun k => dif_pos k.2) (str_g ..)
    | pad k v p h =>
      have n : N.Names [p.1, p.2] := by by_contra n; cases (if_neg n).symm.trans e
      obtain rfl : padIn k v p h = f := Option.some.inj ((if_pos n).symm.trans e)
      rw [atomAt]
      by_cases c : (str g (padIn k v p h)).Spent (modulus h)
      · rw [if_pos ((spent_pad one n).2 c), flip_atom one e, atomAt, if_pos c]
      · have hv : lane (flipped N g (.inl (.keyed k (.pad v p)))) h = fun j : Fin (2 ^ 21) => (str g (padIn k v p h)).draw (modulus h) j := funext fun j => by
          have lt := drawn_lt h (str g (padIn k v p h)) j
          cases h
          · show (flipped N g (.inl (.keyed k (.pad v p))) j).1.val = _
            rw [val_pad _ n]; simp only [drawnAt, Option.elim, if_neg c]; exact ZMod.val_cast_of_lt lt
          · show (flipped N g (.inl (.keyed k (.pad v p))) j).2.val = _
            rw [val_pad _ n]; simp only [drawnAt, Option.elim, if_neg c]; exact ZMod.val_cast_of_lt lt
        rw [if_neg fun d => c ((spent_pad one n).1 d), pad_flip one n, if_neg c, fill_fill c (lane_lt _ h), hv, fill_self c]
        rw [str_pad]; exact funext fun k => dif_pos k.2
  · by_cases s : x.Single
    · refine (spareAt_single s).trans ?_
      split_ifs with c
      · exact (spareAt_single s).trans (if_pos c)
      · refine (flipValue_single s).trans ?_
        rw [Option.not_isSome_iff_eq_none.1 c]; rfl
    cases x with
    | streams rk a b =>
      by_cases n : N.Names [a, b]
      swap; · rw [spare_streams, if_neg n, val_streams, if_neg n]
      funext u k
      rw [spare_streams, if_pos n, spare_streams, if_pos n, val_streams, if_pos n]
      dsimp only
      refine Prod.ext ?_ ?_
      · cases streamIn rk a b u false <;> rfl
      · cases streamIn rk a b u true <;> rfl
    | dither seed rid salt i c =>
      by_cases n : N.Names [i]
      · exact (spare_dither _ n).trans (spare_dither _ n)
      · exact (spare_dither' _ n).trans (val_dither' _ n)
    | keyed k u =>
      cases u with
      | pad v p =>
        by_cases n : N.Names [p.1, p.2]
        · exact (spare_pad _ n).trans (spare_pad _ n)
        · exact (spare_pad' _ n).trans (val_pad' _ n)
      | _ => exact (s trivial).elim
    | _ => exact (s trivial).elim
end MoulinHelped.Sealed.OnBytes
