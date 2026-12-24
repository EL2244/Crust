import MoulinMajority.Sealed.Adaptive.Moves.Tables.Flip
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Swaps
/-! # How each side reads the tables -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
variable {T : Site} {w : Pinned G} {g : Slots G} {x : Pt G} {f : Fun} {o : (z : Ora) → z.Ans}
variable (g) in
/-- No stream of a run key or of a pad is spent. -/
def Full : Prop := (∀ rk (n : Labels G) u h f, streamIn rk n u h = some f → ¬ (str g f).Spent (modulus h)) ∧
  ∀ k rid (n : Labels G) h f, padIn k rid n h = some f → ¬ (str g f).Spent (modulus h)
theorem str_g (g : Slots G) (l y) : str g (.g l y) = g (.inr (.inl (.g l y))) := funext fun k => dif_pos k.2
def leftOf (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Octet G) → Octet.Ans G z
  | .inl z => o z | .inr (.inl f) => g (.inr (.inl f)) | .inr (.inr x) => g (.inr (.inr x))
def rightOf (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Broad G) → Broad.Ans G z
  | .inl (.inl (.inl z)) => o z | .inl (.inl (.inr x)) => g (.inl (.inl x)) | .inl (.inr x) => g (.inl (.inr x))
  | .inr (.inl f) => g (.inr (.inl f)) | .inr (.inr x) => g (.inr (.inr x))

/-! ## Values on bytes -/
theorem quiet_drawn (p : Option Fun) (h) : NoDraw (drawnAt (G := G) p h) := by cases p; exacts [trivial, fun _ => trivial]
theorem eval_drawn (p : Option Fun) (h) : Hop.eval (leftOf o g) (drawnAt p h) = p.map fun f (n : Fin (2 ^ 21)) => (str g f).draw (modulus h) n := by cases p <;> rfl
theorem drawn_on {m : ℕ} {p : Option Fun} {h} (full : ∀ f, p = some f → ¬ (str g f).Spent (modulus h)) (t s : ZMod m) (k : Fin (2 ^ 21)) :
    ((p.map fun f (n : Fin (2 ^ 21)) => (str g f).draw (modulus h) n).elim s fun d => (d k : ZMod m)) = drawnOn g p h t s k := by
  cases p with
  | none => rfl
  | some f => exact (if_neg (full f rfl)).symm
def valueAt (T : Site) (w : Pinned G) : (x : Pt G) → Octets G (Pt.Ans G x) | .inl x => T.value w.1 x | .inr x => valueMore w.1 w.cx x
theorem value_single (h : Single x) : valueAt T w x = (inp T w x).elim (.ask (.inr (.inr x)) .ret) fun f => (fun y => cutAt x (bytesOf f y)) <$> fn f := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem value_at (h : Full g) (x : Pt G) : NoDraw (valueAt T w x) ∧ Hop.eval (leftOf o g) (valueAt T w x) = flipValue T w g x := by
  by_cases c : Single x
  · rw [value_single c, flipValue_single c]
    cases inp T w x
    exacts [⟨fun _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
  obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c, rfl⟩ | ⟨key, rfl⟩ := many c
  · have two (u) : (Prod.mk <$> drawnAt (streamIn rk n u false) false <*> drawnAt (streamIn rk n u true) true : Octets G _) =
        drawnAt (streamIn rk n u false) false >>= fun y => drawnAt (streamIn rk n u true) true >>= fun z => pure (y, z) := by
      simp only [seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
    refine ⟨fun _ => Hop.noDraw_bind (quiet_mapM (fun u => ?_) _) fun _ => trivial, ?_⟩
    · exact two u ▸ Hop.noDraw_bind (quiet_drawn ..) fun _ => Hop.noDraw_bind (quiet_drawn ..) fun _ => trivial
    refine (eval_bind ..).trans ?_
    rw [eval_mapM', eval_pure]
    funext u k
    have hu : u ∈ uses := by simp [uses]
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
    erw [two]
    simp only [eval_bind, eval_pure, eval_drawn]
    exact Prod.ext (drawn_on (m := Moulin.P) (h.1 rk n u false) _ _ k) (drawn_on (m := q) (h.1 rk n u true) _ _ k)
  · refine ⟨fun _ => Hop.noDraw_bind (quiet_drawn ..) fun _ => Hop.noDraw_bind (quiet_drawn ..) fun _ => trivial, (eval_bind ..).trans ((eval_bind ..).trans ?_)⟩
    rw [eval_pure, eval_drawn, eval_drawn]
    exact funext fun j => Prod.ext (drawn_on (m := Moulin.P) (h.2 k rid n false) _ _ j) (drawn_on (m := q) (h.2 k rid n true) _ _ j)
  · simp only [valueAt, Site.value, flipValue]; split_ifs
    exacts [⟨noDraw_each fun _ _ => trivial, (eval_each ..).trans (funext fun j => (str_g g ..).symm)⟩, ⟨fun _ => trivial, rfl⟩]
  · exact ⟨noDraw_each fun _ _ => trivial, (eval_each ..).trans (funext fun j => (str_g g ..).symm)⟩

/-! ## The relay -/
theorem spare_all {p : Bool → Option Fun} {t s : Row'} (h : ∀ b, (p b).isSome) : spareOf p t s = s := funext fun _ => Prod.ext (if_pos (h _)) (if_pos (h _))
theorem spare_none {p : Bool → Option Fun} {t s : Row'} (h : ∀ b, ¬ (p b).isSome) : spareOf p t s = t := funext fun _ => Prod.ext (if_neg (h _)) (if_neg (h _))
theorem back_more (y : More G) : back T w.1 w.cx (.inr (.inr (.inr y))) =
    if (further w.1 w.cx y).isSome ∨ (y matches .wide _) ∨ ∃ k rid n, y = .pad k rid n ∧ (inParts n).isSome then .ask (.inr (.inr (.inr y))) .ret else below (.inr y) := rfl
theorem back_dither (seed rid salt n c) : back T w.1 w.cx (.inr (.inr (.inl (.dither seed rid salt n c)))) =
    if n < 2 ^ 16 then .ask (.inr (.inr (.inl (.dither seed rid salt n c)))) .ret else below (.inl (.inr (.dither seed rid salt n c))) := by
  have e : back T w.1 w.cx (.inr (.inr (.inl (.dither seed rid salt n c)))) = if (T.input w.1 (.dither seed rid salt n c)).isSome ∨ ∃ seed' rid' salt' n' c', n' < 2 ^ 16 ∧
      Spot.dither (G := G) seed rid salt n c = .dither seed' rid' salt' n' c' then .ask (.inr (.inr (.inl (.dither seed rid salt n c)))) .ret
      else below (.inl (.inr (.dither seed rid salt n c))) := rfl
  rw [e]
  by_cases u : n < 2 ^ 16
  · rw [if_pos u, if_pos (.inr ⟨_, _, _, _, _, u, rfl⟩)]
  · rw [if_neg u, if_neg]
    rintro (v | ⟨_, _, _, n', _, v', v⟩)
    · exact Bool.false_ne_true v
    · obtain rfl : n = n' := by injection v
      exact u v'
theorem single_more {y : More G} : Single (.inr y) → ¬ ((y matches .wide _) ∨ ∃ k rid n, y = .pad k rid n ∧ (inParts n).isSome) := by
  rintro c (v | ⟨_, _, _, rfl, -⟩)
  · cases y <;> first | exact c | exact Bool.false_ne_true v
  · exact c
variable (one : ∀ (a a' : Atom G) f, a.input T w.1 w.cx = some f → a'.input T w.1 w.cx = some f → a = a')
include one
theorem Full.flip (h : Full g) : Full (flipped T w g) :=
  ⟨fun rk n u b f e c => h.1 rk n u b f e ((spent_fill (fills_stream (g := g) one rk n u b f e).1 (fills_stream one rk n u b f e).2).1 c),
    fun k rid n b f e c => h.2 k rid n b f e ((spent_fill (fills_pad (g := g) one k rid n b f e).1 (fills_pad one k rid n b f e).2).1 c)⟩
theorem answer_at (h : Full g) {a : Atom G} (e : a.input T w.1 w.cx = some f) : NoDraw (a.answer f) ∧
    Hop.eval (rightOf o g) (a.answer f) = flipped T w g (.inr (.inl f)) := by
  rw [flip_atom one e]
  have row (y : Row') (b : Bool) : (fun n : Fin (2 ^ 21) => if b then (nth y n).2.val else (nth y n).1.val) = halfAt y b := funext fun n => by rw [nth, dif_pos n.2]; rfl
  rcases a with x | ⟨rk, n, u, b⟩ | _ | (_ | _ | _ | _ | _ | _) | _ | ⟨k, rid, n, b⟩
  case stream => exact ⟨fun _ _ => trivial, (congrArg (fun y => ofBytes f (nth ((str g f).fill _ y))) (row ..)).trans (if_neg (h.1 _ _ _ _ _ e)).symm⟩
  case pad => exact ⟨fun _ _ => trivial, (congrArg (fun y => ofBytes f (nth ((str g f).fill _ y))) (row ..)).trans (if_neg (h.2 _ _ _ _ _ e)).symm⟩
  case more.wide | more.pad => cases e
  all_goals first | exact ⟨fun _ _ => trivial, rfl⟩ | exact ⟨fun _ => trivial, rfl⟩
theorem back_at (h : Full g) (z : Octet G) : NoDraw (back T w.1 w.cx z) ∧ Hop.eval (rightOf o g) (back T w.1 w.cx z) = leftOf o (flipped T w g) z := by
  rcases z with z | f | x
  · exact ⟨fun _ => trivial, rfl⟩
  · rw [show back T w.1 w.cx (.inr (.inl f)) = if h : ∃ a : Atom G, a.input T w.1 w.cx = some f then h.choose.answer f else string f from rfl]; split_ifs with c
    · exact answer_at one h c.choose_spec
    · exact ⟨fun _ => trivial, (show flipped T w g (.inr (.inl f)) = g (.inr (.inl f)) from dif_neg c).symm⟩
  show _ ∧ _ = spareAt T w g x
  by_cases c : Single x
  · rw [spareAt_single c]
    have e : back T w.1 w.cx (.inr (.inr x)) = if (inp T w x).isSome then .ask (.inr (.inr x)) .ret else (x.rec (motive := fun x => Broads G (Pt.Ans G x))
        (fun x => below (.inl (.inr x))) fun x => below (.inr x)) := by
      rcases x with x | x
      · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact c.elim | exact if_congr (or_iff_left nofun) rfl rfl
      · exact (back_more x).trans (if_congr (or_iff_left (single_more c)) rfl rfl)
    rw [e]; split_ifs
    · exact ⟨fun _ => trivial, rfl⟩
    · cases x <;> exact ⟨fun _ => trivial, rfl⟩
  obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c, rfl⟩ | ⟨key, rfl⟩ := many c
  · exact ⟨fun _ _ => trivial, rfl⟩
  · have p (b) : (padIn k rid n b).isSome = (inParts n).isSome := Option.isSome_map ..
    have s : spareAt T w g (.inr (.pad k rid n)) = spareOf (padIn k rid n) (g (.inl (.inr (.pad k rid n)))) (g (.inr (.inr (.inr (.pad k rid n))))) := by rw [spareAt]
    rw [back_more, s]
    by_cases u : (inParts n).isSome
    · rw [if_pos (.inr (.inr ⟨_, _, _, rfl, u⟩)), spare_all fun b => (p b).trans u]
      exact ⟨fun _ => trivial, rfl⟩
    · have no : ¬ ((further w.1 w.cx (.pad k rid n)).isSome ∨ ((More.pad k rid n : More G) matches .wide _) ∨
          ∃ k' rid' n', More.pad k rid n = .pad k' rid' n' ∧ (inParts n').isSome) := by
        rintro (v | v | ⟨_, _, _, v, v'⟩)
        exacts [Bool.false_ne_true v, Bool.false_ne_true v, u ((More.pad.inj v).2.2 ▸ v')]
      rw [if_neg no, spare_none fun b v => u ((p b).symm.trans v)]
      exact ⟨fun _ => trivial, rfl⟩
  · rw [back_dither, spareAt]; split_ifs
    exacts [⟨fun _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
  · rw [back_more, if_pos (.inr (.inl rfl))]; exact ⟨fun _ => trivial, rfl⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
