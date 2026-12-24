import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Labels
import MoulinHelped.Sealed.OnBytes.Proof.TablesTop
/-! # The hosts before and after the step, as one skeleton over a few special reads -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
/-- A read of a cell; a run key of a batch, under the first name or not; seeds of a batch; a stream of a key run, under the true name
or not; the streams of wide integers; and the pad of an honest pair, under the first name or not. -/
inductive Read (G : Setup)
  | cell (z : At G) | run (h : Option (Handle G)) (rid : Dig) (p : Party G × Party G) (first : Bool) | seeds (i : Party G) (u : Source) (th : Dig)
  | flow (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G)) (sure : Bool) | wide (i : Party G) (u : Source) (th : Dig)
  | pad (h : Option (Handle G)) (v : Dig) (p : Party G × Party G) (first : Bool)
abbrev Read.Ans : Read G → Type
  | cell z => Below G z | run .. => Dig | seeds .. => Fin 64 → Dig | flow .. => PairStreams | wide .. => Fin 4 → Stream | pad .. => Lane
abbrev Reads (G : Setup) := Prog (Read G) Read.Ans
def get (a : Read G) : Reads G a.Ans := .ask a .ret
def plainly (p : Low G α) : Reads G α := p.via fun z => get (.cell z)
/-- The pad of i toward j on the context v. -/
def lane (s : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) : Reads G Lane :=
  if j ∈ G.corrupt then plainly (do look (.base (.keyed (← s.key i j (κ j)) (.pad v (marks (κ j) κ.new (pairOf i j).1 (pairOf i j).2)))))
  else get (.pad (κ j) v (pairOf i j) (s.lanes.lookup (v, pairOf i j) = some (κ j)))
/-- A call that the guard refuses, or that reads the pad of i over S. -/
def laid (s : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (stop : Prop) (a : β) (fin : Vals → β × Mid G) : Reads G (β × Mid G) :=
  if stop then pure (a, s) else fin <$> padOf i S (lane (s.lay i κ v S) i κ v)
/-- The message y under its pad leaves. -/
def spoken' (s : Mid G) (i : Party G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (y : Vals) : Vals × Mid G :=
  (leaves S n own i y, { s with
    uses := (v, .inr (S, n, own)) :: s.uses, spoke := if (s.spoke.lookup (v, i)).isSome then s.spoke else ((v, i), y, y) :: s.spoke })
def bare : (x : Svc G) → Mid G → Reads G (x.Ans × Mid G)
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
  | .wish i (.old κ (.deposit rid v S)), s => laid s i κ v S (¬ s.Serves v (.inl rid) ∨ κ.new ≠ ∅) 0 fun w => (w, { s.lay i κ v S with
      uses := (v, .inl rid) :: s.uses, named := if (s.named.lookup rid).isSome then s.named else (rid, v) :: s.named })
  | .wish i (.old κ (.padded v S n own m)), s => laid s i κ v S (¬ s.Serves v (.inr (S, n, own)) ∨ κ.new ≠ ∅) 0 fun w => spoken' (s.lay i κ v S) i v S n own (m + w)
  | .wish i (.old κ (.verdict v S n m y)), s => laid s i κ v S (¬ (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∨ κ.new ≠ ∅) false
      fun w => (decide (∀ k, Owns S n i k → (y k).2 + ((m + w + 0 : Vals) k).2 = 0), s.lay i κ v S)
  | x, s => plainly (mid true true false false x s)
/-- The value v has served as a context of pads. -/
def Laid (s : Mid G) (v : Dig) : Prop := v ∈ s.uses.map (·.1)
/-- A call that would read a pad both for a key run and for a context is answered with no read, and the clash is noted. -/
def killed : (x : Svc G) → Mid G → Option (x.Ans × Mid G)
  | .wish _ (.flow _ _ rid _ R), s => if ¬ (s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R) ∧ Laid s rid then
      some (0, { s.note rid true with roles := (rid, R) :: s.roles }) else none
  | .wish _ (.old κ (.deposit rid v _)), s => if ¬ (¬ s.Serves v (.inl rid) ∨ κ.new ≠ ∅) ∧ s.Crossed v false then some (0, { s with uses := (v, .inl v) :: s.uses }) else none
  | .wish _ (.old κ (.padded v S n own _)), s =>
    if ¬ (¬ s.Serves v (.inr (S, n, own)) ∨ κ.new ≠ ∅) ∧ s.Crossed v false then some (0, { s with uses := (v, .inl v) :: s.uses }) else none
  | .wish i (.old κ (.verdict v S n ..)), s =>
    if ¬ (¬ (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∨ κ.new ≠ ∅) ∧ (s.Crossed v false ∨ ¬ Laid s v) then some (false, s) else none
  | _, _ => none
def skeleton (x : Svc G) (s : Mid G) : Reads G (x.Ans × Mid G) := match killed x s with | some y => pure y | none => bare x s
/-- The reads before the step. -/
def before : (a : Read G) → Low G a.Ans
  | .cell z => call z | .run h rid p _ => peek (.run h rid p (rising h ∅ p)) | .seeds i u th => look (.seeds i u th)
  | .flow h rid a b R _ => do
    pure (update (← look (.base (.streams (← peek (.run h rid (pairOf a b) (rising h R (pairOf a b)))) (nums h R a b)))) .online (← peek (.pad h rid (a, b) (marks h R a b))))
  | .wide i u th => do peek (.base (.wide (← peek (.base (.source ((← look (.seeds i u th)) 0))))))
  | .pad h v p _ => peek (.pad h v p (marks h ∅ p.1 p.2))
/-- The reads after it, where a changed name reads its own table, or the sum of the true table and a difference. -/
def after' (sum : Bool) : (a : Read G) → Low G a.Ans
  | .cell z => call z | .run h rid p first => if first then look (.key rid p) else peek (.run h rid p (rising h ∅ p)) | .seeds i u th => look (.seeds i u th)
  | .flow h rid a b _ sure => if sure then peek (.flow rid a b) else if sum then do pure ((← peek (.flow rid a b)) + (← peek (.off h rid a b)))
      else peek (.off h rid a b)
  | .wide i u th => peek (.wide i u th)
  | .pad h v p first => if first then look (.pad v p) else if sum then do pure ((← look (.pad v p)) + (← peek (.slip h v p))) else peek (.slip h v p)
/-- The reads between the two searches: the key of the wide integers is a private cell. -/
def halfway : (a : Read G) → Low G a.Ans
  | .wide i u th => do peek (.base (.wide (← peek (.source i u th))))
  | a => after' false a
theorem via_plainly (g : (a : Read G) → Low G a.Ans) (e : ∀ z, g (.cell z) = call z) (p : Low G α) : (plainly p).via g = p := by
  rw [plainly, via_twice]; exact (congrArg p.via (funext fun z => by show g (.cell z) >>= _ = _; rw [e]; rfl)).trans (via_call' p)
theorem via_get {Q : Type} {R : Q → Type} (g : (a : Read G) → Prog Q R a.Ans) (a : Read G) : (get a).via g = g a := bind_pure (g a)
theorem pair_out (i j : Party G) (out : Bool) : pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2 = pairOf i j := by
  cases out; exacts [pair_swap .., rfl]
theorem padded_eq (s : Mid G) (hid i κ v S n own m) : s.padded hid false i κ v S n own m =
    (fun w => spoken' s i v S n own (m + w)) <$> padOf i S (s.lane hid false none i κ v) := by
  rw [Mid.padded, ← bind_pure_comp]
  refine congrArg _ (funext fun w => ?_)
  simp only [spoken']
  cases s.spoke.lookup (v, i) <;> rfl
theorem lane_after (s t : Mid G) (k : t.keys = s.keys) (l : t.lanes = s.lanes) (rid i κ v) :
    (fun j => (lane s i κ v j).via (after' true)) = t.lane true false rid i κ v := by
  funext j
  have e : t.key i j (κ j) = s.key i j (κ j) := by cases κ j; exacts [by simp only [Mid.key, k], rfl]
  simp only [lane, Mid.lane, e, l]
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c, if_pos c, via_plainly (after' true) fun _ => rfl]
  rw [if_neg c, if_neg c, if_neg (by simp), via_get, after']
  by_cases u : s.lanes.lookup (v, pairOf i j) = some (κ j) <;> cases rid <;>
    simp only [u, decide_true, decide_false, Bool.false_eq_true, false_and, if_false, if_true] <;> rfl
theorem lane_before (s t : Mid G) (k : t.keys = s.keys) (rid i) (κ : Ring G) (v) (n : κ.new = ∅) : (fun j => (lane s i κ v j).via before) = t.lane false false rid i κ v := by
  funext j
  have e : t.key i j (κ j) = s.key i j (κ j) := by cases κ j; exacts [by simp only [Mid.key, k], rfl]
  simp only [lane, Mid.lane, e]
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c, if_pos c, via_plainly before fun _ => rfl]
  rw [if_neg c, if_neg c, if_pos (by simp), via_get, before, n]
theorem laid_via (g : (a : Read G) → Low G a.Ans) (s : Mid G) (i κ v S stop) (a : β) (fin) : (laid s i κ v S stop a fin).via g =
    if stop then pure (a, s) else fin <$> padOf i S fun j => (lane (s.lay i κ v S) i κ v j).via g := by
  rw [laid]; split_ifs
  exacts [rfl, by rw [Hop.via_map, via_padOf]]
theorem flowing_eq (x : Svc G) (s : Mid G) : (bare x s).via (after' true) = mid true true false false x s := by
  have pl {β} (p : Low G β) := via_plainly (after' true) (fun _ => rfl) p
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _⟩
  any_goals exact pl _
  · cases x with
    | seeds u th =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and]; split_ifs
      exacts [rfl, (Hop.via_map ..).trans (by rw [via_get]; rfl)]
    | runKey j rid =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and]
      by_cases c : s.Crossed rid false ∨ κ.new ≠ ∅
      · rw [if_pos c, if_pos c]; rfl
      rw [if_neg c, if_neg c, Hop.via_map]
      refine congrArg _ ?_
      by_cases k : j ∈ G.corrupt
      · rw [if_pos k, pl, if_neg fun u => u.1 k]
      · rw [if_neg k, via_get, after']; simp only [k, not_false_eq_true, true_and, decide_eq_true_eq, Mid.runKey, if_false]
        rw [show κ.new = ∅ from not_not.1 (not_or.1 c).2]
    | deposit rid v S =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, laid_via]
      exact ite_congr rfl (fun _ => rfl) fun _ => congrArg _ (congrArg _ (lane_after _ _ (by rfl) (by rfl) (some rid) ..))
    | padded v S n own m =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, laid_via, padded_eq]
      exact ite_congr rfl (fun _ => rfl) fun _ => congrArg _ (congrArg _ (lane_after _ _ rfl rfl ..))
    | verdict v S n m y =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, laid_via, Bool.false_eq_true, false_and, or_false, if_false]
      exact ite_congr rfl (fun _ => rfl) fun _ => congrArg _ (congrArg _ (lane_after _ _ rfl rfl ..))
    | _ => exact pl _
  · simp only [bare, mid, Mid.wish, true_and]
    by_cases c : s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
    · rw [if_pos c, if_pos c]; rfl
    rw [if_neg c, if_neg c]
    by_cases k : j ∈ G.corrupt
    · rw [if_pos k, if_neg (not_not.2 k), Hop.via_map, pl]; simp only [_root_.map_bind, map_pure]
    rw [if_neg k, if_pos k]
    split_ifs <;> rw [Hop.via_map, via_get] <;> rfl
  · simp only [bare, mid, Mid.wish, true_and]; split_ifs
    exacts [rfl, (Hop.via_map ..).trans (by rw [via_get]; rfl)]
theorem map_ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {f : α → β} {p q : Low G α} {p' q' : Low G β} (e : c ↔ c') (u : f <$> p = p')
    (w : f <$> q = q') : f <$> (if c then p else q) = if c' then p' else q' := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h), u]
  · rw [if_neg h, if_neg (mt e.2 h), w]
theorem map_ite' {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {f : α → β} {p q : Low G α} {p' q' : Low G β} (e : c ↔ c') (u : f <$> p = p')
    (w : ¬ c → f <$> q = q') : f <$> (if c then p else q) = if c' then p' else q' := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h), u]
  · rw [if_neg h, if_neg (mt e.2 h), w h]
def forget (s : Mid G) : Mid G := { s with truth := [], offs := [] }
theorem close_forget (s : Mid G) (i κ l v S last m) : Prod.map id forget <$> s.close false i κ l v S last m = (forget s).close false i κ l v S last m := by
  simp only [Mid.close, _root_.map_bind]
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases g : s.Gave l v i
  · rw [if_pos g, if_pos (show (forget s).Gave l v i from g)]
    cases last <;> simp only [Bool.false_eq_true, false_and, if_false, if_true, pure_bind, _root_.map_bind, map_pure] <;> rfl
  · rw [if_neg g, if_neg (show ¬ (forget s).Gave l v i from g)]
    cases last <;> simp only [Bool.false_eq_true, false_and, if_false, if_true, pure_bind, _root_.map_bind, map_pure] <;> rfl
theorem guarded_eq (x : Svc G) (s : Mid G) : Prod.map id forget <$> (bare x s).via before = mid true false false false x (forget s) := by
  have pl {β} (p : Low G β) := via_plainly before (fun _ => rfl) p
  rcases x with _ | _ | _ | _ | _ | _ | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _⟩
  rotate_left 6
  · rw [bare, pl]
    · cases x
      exacts [Functor.map_map .., map_ite Iff.rfl (Functor.map_map ..) rfl]
    all_goals nofun
  · cases x with
    | seeds u th =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, show (forget s).Crossed th false ↔ s.Crossed th false from Iff.rfl]; split_ifs
      exacts [rfl, by rw [Hop.via_map, via_get, Functor.map_map]; rfl]
    | runKey j rid =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, show (forget s).Crossed rid false ↔ s.Crossed rid false from Iff.rfl,
        Bool.false_eq_true, false_and, if_false]
      by_cases c : s.Crossed rid false ∨ κ.new ≠ ∅
      · rw [if_pos c, if_pos c]; rfl
      rw [if_neg c, if_neg c, Hop.via_map, Functor.map_map]
      by_cases k : j ∈ G.corrupt
      · rw [if_pos k, pl]; rfl
      · rw [if_neg k, via_get, Mid.runKey, if_neg k, not_not.1 (not_or.1 c).2]; rfl
    | close l v S last m =>
      rw [bare, pl]
      · simp only [mid, Mid.wish, Mid.want, show (forget s).Agrees l v S i κ ↔ s.Agrees l v S i κ from Iff.rfl]; split_ifs
        exacts [rfl, close_forget ..]
      all_goals nofun
    | deposit rid v S =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, laid_via]
      refine map_ite' Iff.rfl rfl fun c => ?_
      have n : κ.new = ∅ := not_not.1 (not_or.1 c).2
      exact (Functor.map_map ..).trans (congrArg _ (congrArg _ (lane_before _ _ (by rfl) (some rid) _ _ _ n)))
    | padded v S n own m =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, laid_via, padded_eq]
      refine map_ite' Iff.rfl rfl fun c => ?_
      have n : κ.new = ∅ := not_not.1 (not_or.1 c).2
      exact (Functor.map_map ..).trans (congrArg _ (congrArg _ (lane_before _ _ rfl none _ _ _ n)))
    | verdict v S n m y =>
      simp only [bare, mid, Mid.wish, Mid.want, true_and, laid_via, Bool.false_eq_true, false_and, or_false, if_false]
      refine map_ite' Iff.rfl rfl fun c => ?_
      have n : κ.new = ∅ := not_not.1 (not_or.1 c).2
      exact (Functor.map_map ..).trans (congrArg _ (congrArg _ (lane_before _ _ rfl none _ _ _ n)))
    | check => rw [bare, pl]; exact map_ite Iff.rfl (Functor.map_map ..) rfl; all_goals nofun
    | due | expects => rw [bare, pl]; exact map_ite Iff.rfl rfl (Functor.map_map ..); all_goals nofun
    | _ => rw [bare, pl]; simp only [mid, Mid.wish, Mid.want, Functor.map_map]; rfl; all_goals nofun
  · rw [bare, pl]; simp only [mid, Mid.wish, Functor.map_map]; rfl; all_goals nofun
  · rw [bare, pl]; simp only [mid, Mid.wish, Functor.map_map]; rfl; all_goals nofun
  · simp only [bare, mid, Mid.wish, true_and, show (forget s).Crossed rid true ↔ s.Crossed rid true from Iff.rfl, show (forget s).roles = s.roles from rfl,
      Bool.false_eq_true, false_and, if_false]
    by_cases c : s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
    · rw [if_pos c, if_pos c]; rfl
    rw [if_neg c, if_neg c]
    by_cases k : j ∈ G.corrupt
    · rw [if_pos k, Hop.via_map, pl]; simp only [_root_.map_bind, map_pure]; rfl
    rw [if_neg k, Mid.runKey, if_neg k, Mid.pad, if_neg k, ← pair_out i j out]
    split_ifs <;> rw [Hop.via_map, via_get] <;> rfl
  · simp only [bare, mid, Mid.wish, true_and, show (forget s).Crossed th true ↔ s.Crossed th true from Iff.rfl, Bool.false_eq_true, if_false]; split_ifs
    exacts [rfl, by rw [Hop.via_map, via_get, Functor.map_map]; rfl]
  all_goals refine (congrArg _ (pl _)).trans ?_; first | rfl | exact Functor.map_map ..
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
