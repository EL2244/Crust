import Sylvanite.Proof.Math.Passwords.Sealed.TwinKit
import Sylvanite.Proof.Math.Passwords.Yard.Costs
/-! The layer under other names for its keys: the parts of a step. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ δ : Type}

abbrev Ren := Bytes × Option Bytes × Bytes × Option (Opened ⊕ ℕ)

section
variable (f : Bytes → Bytes)
def Sealed.rename (r : Sealed) : Sealed := { r with secret := f r.secret }
def Errand.rename (e : Errand St) : Errand St := { e with task := match e.task with | .set p r => .set p (r.rename f) | t => t }
def Ren.rename (n : Ren) : Ren := (n.1, n.2.1, f n.2.2.1, n.2.2.2)
def Ways.rename (w : Ways K St) : Ways K St := { w with
  jobs := w.jobs.map (Option.map (Errand.rename f)), renewals := w.renewals.map (Option.map (Ren.rename f))
  made := w.made.map (Sealed.rename f), stolen := w.stolen.map fun z => (z.1, z.2.1, f z.2.2) }
end

def Errand.Ok (v : Veil) (e : Errand St) : Prop := match e.task with
  | .set (.inl _) r => r.secret ∈ v.plain
  | .set (.inr _) r => v.Known r.secret
  | _ => True
def Ren.Ok (v : Veil) (n : Ren) : Prop := v.Known n.2.2.1 ∧ ∀ o, n.2.2.2 = some (.inl o) → o.secret ∈ v.plain

structure Named (v : Veil) (w : Ways K St) : Prop where
  sized : v.Sized
  jobs : ∀ e, some e ∈ w.jobs → e.Ok v
  renewals : ∀ n, some n ∈ w.renewals → Ren.Ok v n
  made : ∀ r ∈ w.made, v.Known r.secret
  stolen : ∀ z ∈ w.stolen, v.Known z.2.2

theorem Named.grows {v v' : Veil} {w : Ways K St} (h : Named v w) (g : v.Grows v') (s : v'.Sized) : Named v' w :=
  ⟨s, fun e c => by
    have := h.jobs e c
    obtain ⟨_, _, _, _ | ⟨_ | _, _⟩⟩ := e
    exacts [trivial, g.2 this, Veil.Known.grows this g],
  fun n c => ⟨(h.renewals n c).1.grows g, fun o e => g.2 ((h.renewals n c).2 o e)⟩,
  fun r c => (h.made r c).grows g, fun r c => (h.stolen r c).grows g⟩

theorem Named.same {v v' : Veil} {w : Ways K St} (h : Named v w) (g : v.Grows v') (s : v'.Sized) (x : v'.Whole) :
    w.rename v'.other = w.rename v.other := by
  unfold Ways.rename
  congr 1 <;> refine List.map_congr_left ?_
  · rintro (_ | e) c; · rfl
    have := h.jobs e c
    obtain ⟨_, _, _, _ | ⟨_ | _, _⟩⟩ := e
    · rfl
    · simp only [Option.map, Errand.rename, Sealed.rename, Veil.other_plain x (g.2 this), Veil.other_plain (g.whole x) this]
    · simp only [Option.map, Errand.rename, Sealed.rename, Veil.Known.same this g s x]
  · rintro (_ | n) c; · rfl
    simp only [Option.map, Ren.rename, (h.renewals n c).1.same g s x]
  · intro r c; simp only [Sealed.rename, (h.made r c).same g s x]
  · intro r c; simp only [(h.stolen r c).same g s x]

def ExRel (Q : α → β → Prop) : Except Why α → Except Why β → Prop
  | .ok a, .ok b => Q a b
  | .error e, .error e' => e = e'
  | _, _ => False

theorem Alike.refl' (c : Acts Loud Loud.Ans K St SK α) : Alike Eq c c := by
  induction c with
  | pure a => exact .pure rfl
  | query q k ih => exact .query q fun r _ => ih r
  | sample p k ih => exact .sample p fun r _ => ih r

def Loud.still : Loud → Prop | .call (.enrol ..) => False | _ => True
theorem steer_game (b g) {q} (h : Loud.still q) : steer b g (Acts.game q : Acts Loud Loud.Ans K St SK _) = Acts.game q := by
  cases b; · rfl
  rcases q with q | _ | _
  · cases q <;> first | rfl | exact h.elim
  all_goals rfl

variable (v : Veil) (J : List (Option (Errand St))) (b : Bool) (g : Bytes → Bytes)

def NamedAt (w : Ways K St) : Prop := Named v w ∧ w.jobs = J

structure Z (s : Desk × Ways K St) (p : Way K St SK α) (p' : Way K St SK β) (Q : α → β → Prop) : Prop where
  run : Alike (fun o o' => o.2 = (o'.2.1, o'.2.2.rename v.other) ∧ NamedAt v J o'.2.2 ∧ ExRel Q o.1 o'.1)
    (p.run (s.1, s.2.rename v.other)) (steer b g (p'.run s))

namespace Z
variable {v J b g} {s : Desk × Ways K St} {p : Way K St SK α} {p' : Way K St SK β} {Q : α → β → Prop}
theorem calc' {r r' t} (e : p.run (s.1, s.2.rename v.other) = Pure.pure (r, t.1, t.2.rename v.other))
    (e' : p'.run s = Pure.pure (r', t)) (h : NamedAt v J t.2) (q : ExRel Q r r') : Z v J b g s p p' Q :=
  ⟨by rw [e, e', steer_pure]; exact .pure ⟨rfl, h, q⟩⟩
theorem pure {a a'} (h : NamedAt v J s.2) (q : Q a a') : Z v J b g s (pure a : Way K St SK α) (pure a') Q := calc' rfl rfl h q
theorem throw {e} (h : NamedAt v J s.2) : Z v J b g s (throw e : Way K St SK α) (throw e) Q := calc' rfl rfl h rfl
theorem mk' (r : Except Why α) (h : NamedAt v J s.2) : Z v J b g s (ExceptT.mk (Pure.pure r) : Way K St SK α) (ExceptT.mk (Pure.pure r)) Eq :=
  calc' rfl rfl h (by cases r <;> rfl)
theorem bind {k : α → Way K St SK γ} {k' : β → Way K St SK δ} {Q'} (x : Z v J b g s p p' Q)
    (y : ∀ a a' s, Q a a' → NamedAt v J s.2 → Z v J b g s (k a) (k' a') Q') : Z v J b g s (p >>= k) (p' >>= k') Q' := by
  constructor
  rw [tw_bind, tw_bind, steer_bind]
  refine x.run.bind ?_
  rintro ⟨_ | a, _⟩ ⟨_ | a', t⟩ ⟨⟨⟩, h, q⟩
  · dsimp only; rw [steer_pure]; exact .pure ⟨rfl, h, q⟩
  exacts [q.elim, q.elim, (y a a' t q h).run]
theorem next {p : Way K St SK α} {k : α → Way K St SK γ} {k' : α → Way K St SK δ} {Q'} (x : Z v J b g s p p Eq)
    (y : ∀ a s, NamedAt v J s.2 → Z v J b g s (k a) (k' a) Q') : Z v J b g s (p >>= k) (p >>= k') Q' :=
  x.bind fun _ _ s e h => e ▸ y _ s h
theorem map {f : α → γ} {f' : β → δ} {Q'} (x : Z v J b g s p p' Q) (q : ∀ a a', Q a a' → Q' (f a) (f' a')) :
    Z v J b g s (f <$> p) (f' <$> p') Q' := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact x.bind fun _ _ _ y h => .pure h (q _ _ y)
theorem mono {Q'} (x : Z v J b g s p p' Q) (q : ∀ a a', Q a a' → Q' a a') : Z v J b g s p p' Q' := by
  simpa using x.map (f := id) (f' := id) q
theorem lift {p p' : Way K St SK α} (x : Z v J b g s p p' Eq) :
    Z v J b g s (ExceptT.lift p.run : Way K St SK _) (ExceptT.lift p'.run) Eq := by
  constructor
  rw [tw_lift, tw_lift, steer_map]
  refine x.run.map ?_
  rintro ⟨_ | a, _⟩ ⟨_ | a', t⟩ ⟨e, h, q⟩
  exacts [⟨e, h, congrArg Except.error q⟩, q.elim, q.elim, ⟨e, h, congrArg Except.ok q⟩]
theorem get {k : _ → Way K St SK α} {k' : _ → Way K St SK β} (x : Z v J b g s (k (s.1, s.2.rename v.other)) (k' s) Q) :
    Z v J b g s (get >>= k) (get >>= k') Q := ⟨x.run⟩
theorem own {q : Web.Act K St SK α} {P a n} (x : SpA a P q n) (h : NamedAt v J s.2) :
    Z v J b g s (Way.own q) (Way.own q) fun a a' => a = a' ∧ P a := by
  constructor
  refine (steer_map b g _ _).symm ▸ (steer_own b g _).symm ▸ (Alike.self (Spa.own (x := fun _ => 0) (x s.1))).map ?_
  rintro ⟨_ | a, d⟩ _ ⟨rfl, y⟩
  exacts [⟨rfl, h, rfl⟩, ⟨rfl, h, rfl, y a rfl⟩]
theorem own' (q : Web.Act K St SK α) (h : NamedAt v J s.2) : Z v J b g s (Way.own q) (Way.own q) Eq := by
  constructor
  refine (steer_map b g _ _).symm ▸ (steer_own b g _).symm ▸ (Alike.refl' _).map ?_
  rintro ⟨_ | a, d⟩ _ rfl <;> exact ⟨rfl, h, rfl⟩
theorem ask {q} (x : Loud.still q) (h : NamedAt v J s.2) : Z v J b g s (Way.ask q : Way K St SK _) (Way.ask q) Eq := by
  constructor
  refine (steer_map b g _ _).symm ▸ (steer_game b g x).symm ▸ (Alike.refl' _).map ?_
  rintro _ _ rfl; exact ⟨rfl, h, rfl⟩
theorem luck (h : NamedAt v J s.2) : Z v J b g s (Way.luck : Way K St SK _) Way.luck Eq :=
  calc' (t := (_, s.2)) rfl rfl h (by split <;> rfl)
theorem lucks (l : List Unit) (h : NamedAt v J s.2) :
    Z v J b g s (l.mapM fun _ => Way.luck : Way K St SK _) (l.mapM fun _ => Way.luck) Eq := by
  induction l generalizing s with
  | nil => exact pure h rfl
  | cons _ _ ih => rw [List.mapM_cons]; exact (luck h).next fun _ _ h => (ih h).next fun _ _ h => pure h rfl
theorem count (r : Except Err Bytes) (h : NamedAt v J s.2) : let p : Way K St SK _ := do
      let j ← modifyGet fun s => (s.2.calls, s.1, { s.2 with calls := s.2.calls + 1 })
      (·, j) <$> ExceptT.mk (Pure.pure (r.mapError some))
    Z v J b g s p p Eq :=
  Z.next (calc' (t := (s.1, { s.2 with calls := s.2.calls + 1 })) rfl rfl ⟨{ h.1 with }, h.2⟩ rfl) fun _ _ h =>
    (mk' _ h).map fun _ _ e => e ▸ rfl
theorem opens {q e} (x : Loud.still q) (h : NamedAt v J s.2) : Z v J b g s (Way.opens q e : Way K St SK _) (Way.opens q e) Eq :=
  (ask x h).next fun _ _ h => count _ h
theorem enrols {c a x k} (e : x = if b then (if (g k).length = k.length then g k else k) else k) (h : NamedAt v J s.2) :
    Z v J b g s (Way.opens (.call (.enrol c a x x)) : Way K St SK _) (Way.opens (.call (.enrol c a k k))) Eq := by
  refine Z.bind (Q := Eq) ⟨?_⟩ fun _ _ _ e h => e ▸ count _ h
  cases b <;> cases e
  · exact (Alike.refl' _).map (by rintro _ _ rfl; exact ⟨rfl, h, rfl⟩)
  · exact Alike.enrol c a (by simp only [if_true]; split <;> simp [*]) fun _ => Alike.pure ⟨rfl, h, rfl⟩
theorem ite {c : Prop} [Decidable c] {q : Way K St SK α} {q' : Way K St SK β} (x : Z v J b g s p p' Q) (y : Z v J b g s q q' Q) :
    Z v J b g s (if c then p else q) (if c then p' else q') Q := by split; exacts [x, y]
theorem stop {e} {k : γ → Way K St SK α} {k' : γ → Way K St SK β} (h : NamedAt v J s.2) :
    Z v J b g s (MonadExcept.throw e >>= k) (MonadExcept.throw e >>= k') Q := calc' rfl rfl h rfl

theorem closed (a n) {r : Option Sealed} (hr : ∀ x ∈ r, v.Known x.secret) (h : NamedAt v J s.2) :
    Z v J b g s (Way.closed a n (r.map (Sealed.rename v.other)) : Way K St SK _) (Way.closed a n r) Eq := by
  have rest {s : Desk × Ways K St} (h : NamedAt v J s.2) : let p : Way K St SK _ := do
        let bad := a matches .error .badServer
        let x ← ExceptT.lift (if bad then Pure.pure () else discard ((List.replicate n ()).mapM fun _ => Way.luck) : Way K St SK Unit).run
        if bad then Pure.pure () else discard (ExceptT.lift (Way.own (do write ((← read) - (← MonadState.get).rate.every))).run)
        ExceptT.mk (Pure.pure x)
        ExceptT.mk (Pure.pure (a.mapError some))
      Z v J b g s p p Eq :=
    Z.next (Z.lift (.ite (.pure h rfl) ((lucks _ h).map fun _ _ _ => rfl))) fun x _ h =>
      have k {s : Desk × Ways K St} (h : NamedAt v J s.2) := Z.next (b := b) (g := g) (SK := SK) (mk' x h) fun _ _ h => mk' (a.mapError some) h
      .ite (k h) (Z.next ((own' _ h).lift.map fun _ _ _ => rfl) fun _ _ => k)
  unfold Way.closed
  refine .ite (Z.bind (Q := Eq) ?_ fun _ _ _ _ => rest) (rest h)
  rcases r with _ | r
  · exact calc' (t := (s.1, { s.2 with opened := s.2.opened + 1 })) rfl rfl ⟨{ h.1 with }, h.2⟩ rfl
  · refine calc' (r := .ok ()) (t := (s.1, { s.2 with made := s.2.made ++ [r] })) ?_ rfl
      ⟨{ h.1 with made := List.forall_mem_append.2 ⟨h.1.made, by simpa using hr r rfl⟩ }, h.2⟩ rfl
    simp only [Ways.rename, List.map_append]; rfl

theorem swap (a c n) (h : NamedAt v J s.2) : Z v J b g s (Way.swap a c n : Way K St SK _) (Way.swap a c n) Eq := by
  unfold Way.swap
  refine .get (.ite (.stop h) (.ite (.stop h) (Z.bind (Q := Eq) (calc' (t := (_, { s.2 with
    records := Function.update s.2.records a (some n), past := s.2.past ++ n.getRight?.toList.map (a, ·) })) rfl rfl
    ⟨{ h.1 with }, h.2⟩ rfl) fun _ _ _ _ h => .ite (.throw h) (.pure h rfl))))

theorem still (c n) (h : NamedAt v J s.2) : Z v J b g s (Way.still c n : Way K St SK _) (Way.still c n) Eq := by
  unfold Way.still
  exact .get (.ite (.stop h) (.ite (.throw h) (.pure h rfl)))

theorem sized (l) (h : NamedAt v J s.2) : Z v J b g s (Ways.sized l : Way K St SK _) (Ways.sized l) Eq :=
  .ite (.throw h) (.pure h rfl)
end Z

/-- The same check goes out. -/
def AskAs (n n' : Way.Next St) : Prop := n = n' ∧ ∃ a m kr p r w mv, n' = .send ⟨a, m, kr, .check p r w mv⟩
/-- A password is set, with keys in `P`. -/
def SetAs (P : Waiting St ⊕ ℕ → Bytes → Bytes → Prop) (n n' : Way.Next St) : Prop :=
  ∃ a m kr p r k, n' = .send ⟨a, m, kr, .set p r⟩ ∧ n = .send ⟨a, m, kr, .set p { r with secret := k }⟩ ∧ P p k r.secret
/-- A call ends or passes. -/
def EndAs (own : Prop) (n n' : Way.Next St) : Prop := ∃ k k', (own → k = k') ∧ (¬ own → k = v.other k' ∧ v.Known k') ∧
  (n = .done k ∧ n' = .done k' ∨ ∃ a pw mv, n = .passed (a, pw, k, mv) ∧ n' = .passed (a, pw, k', mv) ∧ k'.length ≤ 32 ∧
    ∀ o, mv = some (.inl o) → own ∧ o.secret = k')

variable {v J b g} {s : Desk × Ways K St} (h : NamedAt v J s.2) (shape : Bytes → Option Shape) (c : Cfg) (w : Web K)
include h

theorem against_Z (a pw y k r n m) : Z v J b g s (Way.against shape c w a pw y k r n m : Way K St SK _)
    (Way.against shape c w a pw y k r n m) AskAs := by
  cases pw
  · exact (Z.opens (by trivial) h).map (by rintro _ _ rfl; exact ⟨rfl, _, _, _, _, _, _, _, rfl⟩)
  · exact (Z.own' _ h).map (by rintro _ _ rfl; exact ⟨rfl, _, _, _, _, _, _, _, rfl⟩)

theorem test_Z (a pw n) : Z v J b g s (Way.test shape c w a pw n : Way K St SK _) (Way.test shape c w a pw n) AskAs := by
  unfold Way.test
  refine .get (.ite (.stop h) ?_)
  simp only [Ways.rename, List.getElem?_map, Option.map_map, Function.comp_def, Sealed.rename]
  split
  swap; · exact against_Z h ..
  refine .ite (.stop h) ?_
  split
  swap; · exact .throw h
  refine .ite ?_ ((Z.own' _ h).next fun _ _ h => against_Z h ..)
  split
  · exact (Z.opens (by trivial) h).map (by rintro _ _ rfl; exact ⟨rfl, _, _, _, _, _, _, _, rfl⟩)
  · exact against_Z h ..

theorem hidden_Z (a) {x k} (e : x = if b then (if (g k).length = k.length then g k else k) else k) (k₀) :
    let p (x k : Bytes) : Way K St SK (Way.Next St) := do
      Way.luck
      let (m, j) ← Way.opens (.call (.enrol c a x x))
      pure (.send ⟨a, m, w.key.1, .set (.inr j) ⟨w.key.1, w.stretch, m.take 32, k⟩⟩)
    Z v J b g s (p x k₀) (p k k) (SetAs fun p y z => p.isRight ∧ y = k₀ ∧ z = k) :=
  (Z.luck h).next fun _ _ h => (Z.enrols e h).bind (by
    rintro ⟨_, _⟩ _ _ rfl h; exact .pure h ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩)

theorem own_Z {e : Errand St} (he : e.Ok v) (x : v.Whole) (r cl) :
    Z v J b g s (Way.resumeOwn (e.rename v.other) r cl : Way K St SK _) (Way.resumeOwn e r cl) (EndAs v True) := by
  obtain ⟨y, msg, kref, ⟨p | _, rec, new, mv⟩ | ⟨p | _, z⟩⟩ := e
  · refine (Z.own (a := {}) (.heard r fun _ => .guarded (verified_cost _ _ _ le_rfl)) h).bind ?_
    rintro o _ s ⟨rfl, l⟩ h
    rcases rec with _ | rec; · exact .throw h
    refine (Z.still _ _ h).next fun _ _ h => .pure h ⟨o.secret, _, fun _ => rfl, fun n => (n trivial).elim, ?_⟩
    cases new
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl, l, by cases mv <;> rintro _ ⟨⟩; exact ⟨trivial, rfl⟩⟩]
  · exact .throw h
  · simp only [Errand.rename, Sealed.rename, Veil.other_plain x he]
    exact (Z.own' _ h).next fun _ _ h => (Z.swap _ _ _ h).next fun _ _ h =>
      .pure h ⟨_, _, fun _ => rfl, fun n => (n trivial).elim, .inl ⟨rfl, rfl⟩⟩
  · exact .throw h

theorem raid_Z {e : Errand St} (he : e.Ok v) (n : e.number ≠ none) (r a cl) :
    Z v J false g s (Way.resumeRaid (e.rename v.other) r a cl : Way K St SK _) (Way.resumeRaid e r a cl) (EndAs v False) := by
  unfold Way.resumeRaid
  refine (Z.own' _ h).next fun _ s h => ?_
  obtain ⟨y, msg, kref, ⟨p, rec, new, mv⟩ | ⟨p | _, z⟩⟩ := e
  · refine (Z.closed _ _ (r := none) nofun h).next fun _ s h => ?_
    rcases rec with _ | rec; · exact .throw h
    refine (Z.still _ _ h).next fun _ s h => .get ?_
    have key (x x' : Option Bytes) (e : x' = x.map v.other) (hx : ∀ k ∈ x, v.Known k) {m : Option (Opened ⊕ ℕ)} (hm : ∀ o, m ≠ some (.inl o)) :
        Z v J false g s ((fun k => Way.opened y new (k.take 32) m) <$> Way.ask (.look x') : Way K St SK _)
          ((fun k => Way.opened y new (k.take 32) m) <$> Way.ask (.look x)) (EndAs (St := St) v False) := by
      subst e
      rcases x with _ | k
      · exact ⟨Alike.stop⟩
      have kn := hx k rfl
      have l := kn.le h.1.sized
      refine Z.map (Q := fun a a' => a = v.other k ∧ a' = k) ⟨Alike.look _ _ (Alike.pure ⟨rfl, h, rfl, rfl⟩)⟩ ?_
      rintro _ _ ⟨rfl, rfl⟩
      rw [List.take_of_length_le l, List.take_of_length_le ((Veil.other_length h.1.sized _).trans_le l)]
      refine ⟨_, _, nofun, fun _ => ⟨rfl, kn⟩, ?_⟩
      cases new
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl, l, fun o e => (hm o e).elim⟩]
    rcases rec with rec | i
    · refine key ((s.2.stolen.find? fun z => z.1 = y ∧ z.2.1 = rec).map (·.2.2)) _ ?_ (fun k c => ?_)
        (m := if mv then some (.inr (s.2.opened - 1)) else none) (by cases mv <;> simp)
      · simp only [Ways.rename, Errand.rename, Sum.elim_inl, List.find?_map, Option.map_map, Function.comp_def]; rfl
      · obtain ⟨z, c', rfl⟩ := Option.map_eq_some_iff.1 c; exact h.1.stolen z (List.mem_of_find?_eq_some c')
    · refine key (s.2.made[i]?.map (·.secret)) _ ?_ (fun k c => ?_)
        (m := if mv then some (.inr (s.2.opened - 1)) else none) (by cases mv <;> simp)
      · simp only [Ways.rename, Errand.rename, Sum.elim_inr, List.getElem?_map, Option.map_map, Function.comp_def, Sealed.rename]
      · obtain ⟨z, c', rfl⟩ := Option.map_eq_some_iff.1 c; exact h.1.made z (List.mem_of_getElem? c')
  · exact (n rfl).elim
  · refine (Z.closed _ _ (r := some z) (by rintro _ ⟨⟩; exact he) h).bind fun _ _ s _ h => .get ?_
    simp only [Ways.rename, List.length_map]
    exact (Z.swap _ _ _ h).next fun _ _ h => .pure h ⟨_, _, nofun, fun _ => ⟨rfl, he⟩, .inl ⟨rfl, rfl⟩⟩

end Sylvanite.Pw.Yard
