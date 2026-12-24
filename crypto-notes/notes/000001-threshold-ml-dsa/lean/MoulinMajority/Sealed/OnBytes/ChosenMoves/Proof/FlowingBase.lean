import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Labels
import MoulinMajority.Sealed.OnBytes.Proof.TablesTop
/-! # The hosts before and after the step, as one skeleton over a few special reads -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
/-- A read of a cell; a run key of a batch, under the first name or not; seeds of a batch; a stream of a key run, under the true name
or not; and the streams of wide integers. -/
inductive Read (G : Setup)
  | cell (z : At G) | run (h : Option (Handle G)) (rid : Dig) (p : Party G × Party G) (first : Bool) | seeds (i : Party G) (u : Source) (th : Dig)
  | flow (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G)) (sure : Bool) | wide (i : Party G) (u : Source) (th : Dig)
abbrev Read.Ans : Read G → Type
  | cell z => Below G z | run .. => Dig | seeds .. => Fin 64 → Dig | flow .. => PairStreams | wide .. => Fin 4 → Stream
abbrev Reads (G : Setup) := Prog (Read G) Read.Ans
def get (a : Read G) : Reads G a.Ans := .ask a .ret
def plainly (p : Low G α) : Reads G α := p.via fun z => get (.cell z)
def skeleton : (x : Svc G) → Mid G → Reads G (x.Ans × Mid G)
  | .wish i (.old _ (.seeds u th)), s => if s.Crossed th false then pure (0, s) else (·, s.note th false) <$> get (.seeds i u th)
  | .wish i (.old κ (.runKey j rid)), s => if s.Crossed rid false ∨ κ.new ≠ ∅ then pure (0, s) else
      let p := pairOf i j; let s' := { s.note rid false with names := s.names ++ [((rid, p), κ j)] }
      (·, s') <$> if j ∈ G.corrupt then plainly (s.runKey i j (κ j) rid κ.new) else get (.run (κ j) rid p (s'.names.lookup (rid, p) = some (κ j)))
  | .wish i (.flow j h rid out R), s => if s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R then pure (0, s) else
      let p := pairOf i j; let x := if out then (i, j) else (j, i); let s : Mid G := { s.note rid true with roles := (rid, R) :: s.roles }
      if j ∈ G.corrupt then (·, s) <$> plainly (do pure (update (← look (.base (.streams (← s.runKey i j h rid R) (nums h R x.1 x.2)))) .online (← s.pad i j h rid x R)))
      else if s.truth.lookup (rid, p) = some h ∨ s.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ s.offs ∧ s.Hint i j h rid then
        (·, { s with truth := s.truth ++ [((rid, p), h)] }) <$> get (.flow h rid x.1 x.2 R true)
      else (·, { s with offs := (rid, p, h) :: s.offs }) <$> get (.flow h rid x.1 x.2 R false)
  | .wish i (.wide u th), s => if s.Crossed th true then pure (0, s) else (fun y => (wideOf y, s.note th true)) <$> get (.wide i u th)
  | x, s => plainly (mid true true false x s)
/-- The reads before the step. -/
def before : (a : Read G) → Low G a.Ans
  | .cell z => call z | .run h rid p _ => peek (.run h rid p (rising h ∅ p)) | .seeds i u th => look (.seeds i u th)
  | .flow h rid a b R _ => do
    pure (update (← look (.base (.streams (← peek (.run h rid (pairOf a b) (rising h R (pairOf a b)))) (nums h R a b)))) .online (← peek (.pad h rid a b (marks h R a b))))
  | .wide i u th => do peek (.base (.wide (← peek (.base (.source ((← look (.seeds i u th)) 0))))))
/-- The reads after it, where a changed name reads its own table, or the sum of the true table and a difference. -/
def after' (sum : Bool) : (a : Read G) → Low G a.Ans
  | .cell z => call z | .run h rid p first => if first then look (.key rid p) else peek (.run h rid p (rising h ∅ p)) | .seeds i u th => look (.seeds i u th)
  | .flow h rid a b _ sure => if sure then peek (.flow rid a b) else if sum then do pure ((← peek (.flow rid a b)) + (← peek (.off h rid a b)))
      else peek (.off h rid a b)
  | .wide i u th => peek (.wide i u th)
/-- The reads between the two searches: the key of the wide integers is a private cell. -/
def halfway : (a : Read G) → Low G a.Ans
  | .wide i u th => do peek (.base (.wide (← peek (.source i u th))))
  | a => after' false a
theorem via_plainly (g : (a : Read G) → Low G a.Ans) (e : ∀ z, g (.cell z) = call z) (p : Low G α) : (plainly p).via g = p := by
  rw [plainly, via_twice]; exact (congrArg p.via (funext fun z => by show g (.cell z) >>= _ = _; rw [e]; rfl)).trans (via_call' p)
theorem via_get {Q : Type} {R : Q → Type} (g : (a : Read G) → Prog Q R a.Ans) (a : Read G) : (get a).via g = g a := bind_pure (g a)
theorem pair_out (i j : Party G) (out : Bool) : pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2 = pairOf i j := by
  cases out; exacts [pair_swap .., rfl]
theorem flowing_eq (x : Svc G) (s : Mid G) : (skeleton x s).via (after' true) = mid true true false x s := by
  have pl {β} (p : Low G β) := via_plainly (after' true) (fun _ => rfl) p
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _⟩
  any_goals exact pl _
  · cases x with
    | seeds u th =>
      simp only [skeleton, mid, Mid.wish, Mid.want, true_and]; split_ifs
      exacts [rfl, (Hop.via_map ..).trans (by rw [via_get]; rfl)]
    | runKey j rid =>
      simp only [skeleton, mid, Mid.wish, Mid.want, true_and]
      by_cases c : s.Crossed rid false ∨ κ.new ≠ ∅
      · rw [if_pos c, if_pos c]; rfl
      rw [if_neg c, if_neg c, Hop.via_map]
      refine congrArg _ ?_
      by_cases k : j ∈ G.corrupt
      · rw [if_pos k, pl, if_neg fun u => u.1 k]
      · rw [if_neg k, via_get, after']; simp only [k, not_false_eq_true, true_and, decide_eq_true_eq, Mid.runKey, if_false]
        rw [show κ.new = ∅ from not_not.1 (not_or.1 c).2]
    | _ => exact pl _
  · simp only [skeleton, mid, Mid.wish, true_and]
    by_cases c : s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
    · rw [if_pos c, if_pos c]; rfl
    rw [if_neg c, if_neg c]
    by_cases k : j ∈ G.corrupt
    · rw [if_pos k, if_neg (not_not.2 k), Hop.via_map, pl]; simp only [_root_.map_bind, map_pure]
    rw [if_neg k, if_pos k]
    split_ifs <;> rw [Hop.via_map, via_get] <;> rfl
  · simp only [skeleton, mid, Mid.wish, true_and]; split_ifs
    exacts [rfl, (Hop.via_map ..).trans (by rw [via_get]; rfl)]
theorem map_ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {f : α → β} {p q : Low G α} {p' q' : Low G β} (e : c ↔ c') (u : f <$> p = p')
    (w : f <$> q = q') : f <$> (if c then p else q) = if c' then p' else q' := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h), u]
  · rw [if_neg h, if_neg (mt e.2 h), w]
def forget (s : Mid G) : Mid G := { s with truth := [], offs := [] }
theorem close_forget (s : Mid G) (i κ l v S last m) : Prod.map id forget <$> s.close false i κ l v S last m = (forget s).close false i κ l v S last m := by
  simp only [Mid.close, _root_.map_bind]
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases g : s.Gave l v i
  · rw [if_pos g, if_pos (show (forget s).Gave l v i from g)]
    cases last <;> simp only [Bool.false_eq_true, false_and, if_false, if_true, pure_bind, _root_.map_bind, map_pure] <;> rfl
  · rw [if_neg g, if_neg (show ¬ (forget s).Gave l v i from g)]
    cases last <;> simp only [Bool.false_eq_true, false_and, if_false, if_true, pure_bind, _root_.map_bind, map_pure] <;> rfl
theorem guarded_eq (x : Svc G) (s : Mid G) : Prod.map id forget <$> (skeleton x s).via before = mid true false false x (forget s) := by
  have pl {β} (p : Low G β) := via_plainly before (fun _ => rfl) p
  rcases x with _ | _ | _ | _ | _ | _ | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _⟩
  rotate_left 6
  · rw [skeleton, pl]
    · cases x
      exacts [Functor.map_map .., map_ite Iff.rfl (Functor.map_map ..) rfl]
    all_goals nofun
  · cases x with
    | seeds u th =>
      simp only [skeleton, mid, Mid.wish, Mid.want, true_and, show (forget s).Crossed th false ↔ s.Crossed th false from Iff.rfl]; split_ifs
      exacts [rfl, by rw [Hop.via_map, via_get, Functor.map_map]; rfl]
    | runKey j rid =>
      simp only [skeleton, mid, Mid.wish, Mid.want, true_and, show (forget s).Crossed rid false ↔ s.Crossed rid false from Iff.rfl,
        Bool.false_eq_true, false_and, if_false]
      by_cases c : s.Crossed rid false ∨ κ.new ≠ ∅
      · rw [if_pos c, if_pos c]; rfl
      rw [if_neg c, if_neg c, Hop.via_map, Functor.map_map]
      by_cases k : j ∈ G.corrupt
      · rw [if_pos k, pl]; rfl
      · rw [if_neg k, via_get, Mid.runKey, if_neg k, not_not.1 (not_or.1 c).2]; rfl
    | close l v S last m =>
      rw [skeleton, pl]
      · simp only [mid, Mid.wish, Mid.want, show (forget s).Agrees l v S i κ ↔ s.Agrees l v S i κ from Iff.rfl]; split_ifs
        exacts [rfl, close_forget ..]
      all_goals nofun
    | check => rw [skeleton, pl]; exact map_ite Iff.rfl (Functor.map_map ..) rfl; all_goals nofun
    | due | expects => rw [skeleton, pl]; exact map_ite Iff.rfl rfl (Functor.map_map ..); all_goals nofun
    | _ => rw [skeleton, pl]; simp only [mid, Mid.wish, Mid.want, Functor.map_map]; rfl; all_goals nofun
  · rw [skeleton, pl]; simp only [mid, Mid.wish, Functor.map_map]; rfl; all_goals nofun
  · rw [skeleton, pl]; simp only [mid, Mid.wish, Functor.map_map]; rfl; all_goals nofun
  · simp only [skeleton, mid, Mid.wish, true_and, show (forget s).Crossed rid true ↔ s.Crossed rid true from Iff.rfl, show (forget s).roles = s.roles from rfl,
      Bool.false_eq_true, false_and, if_false]
    by_cases c : s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
    · rw [if_pos c, if_pos c]; rfl
    rw [if_neg c, if_neg c]
    by_cases k : j ∈ G.corrupt
    · rw [if_pos k, Hop.via_map, pl]; simp only [_root_.map_bind, map_pure]; rfl
    rw [if_neg k, Mid.runKey, if_neg k, Mid.pad, if_neg k, ← pair_out i j out]
    split_ifs <;> rw [Hop.via_map, via_get] <;> rfl
  · simp only [skeleton, mid, Mid.wish, true_and, show (forget s).Crossed th true ↔ s.Crossed th true from Iff.rfl, Bool.false_eq_true, if_false]; split_ifs
    exacts [rfl, by rw [Hop.via_map, via_get, Functor.map_map]; rfl]
  all_goals refine (congrArg _ (pl _)).trans ?_; first | rfl | exact Functor.map_map ..
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Flow
