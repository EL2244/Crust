import KeyMoves.Bytes.Proof.RunKit
import KeyMoves.Bytes.Proof.PlanKeeps
import KeyMoves.Proof.SetupRuns

/-! # Acts that send no string, and acts that show keys -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {x : Act (On T)} {b : Book F} {α β γ δ : Type}

/-- The step sends values only, and it writes no log and binds no cell. -/
def Quiet (X : Case F) (s' : State (On T)) (v : Store F) (a : List (Val (On T)) × List ℕ × State (On T)) (c : List (Val (On T)) × State (On T)) : Prop :=
  a.1 = c.1 ∧ a.2.1 = [] ∧ X.Rel v.book a.2.2 c.2 ∧ c.2.bound = s'.bound ∧ c.2.logs = s'.logs
theorem StepOk.quiet (hx : Case.untested x = true) (hy : tagsOnly x = true) (h : ∀ k u s s' tr b₀ ev, X.Base C k u s s' tr → X.Kept u.book b₀ x.strings →
    X.Sim (X.Calm s' tr) u (step X.G.P C k x ev s) (val X.t (KeyMoves.step X.G.D (X.G.picks C) k (b₀.act X.G s'.veil x) s')) (X.Quiet s')) : X.StepOk C i x := by
  refine .untested hx fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, ?_⟩
  have e : ¬ Tr.Capped (F := F) s'.veil (b₀.act X.G s'.veil x) ∧ tagsOnly (b₀.act X.G s'.veil x) = true := by
    cases x <;> first | exact ⟨id, rfl⟩ | cases hy
  rw [if_pos e.1]
  refine .of ((h k u₁ s s' tr b₀ ev b (st.kept.up le)).ends fun v a c _ n q => ?_)
  exact .tags e.2 b n.wf n.fine n.le q.1 q.2.2.1 q.2.2.2.1 (t := []) (by simp [q.2.2.2.2]) nofun (l := []) (by simp [q.2.2.2.2]) nofun n.signed q.2.1
/-- A step that calls no oracle. -/
theorem StepOk.same (hx : Case.untested x = true) (hy : tagsOnly x = true) (e : ∀ k ev s, step (F := F) X.G.P C k x ev s = same (KeyMoves.step F.design C k x s))
    (h : ∀ k u s s' tr b₀, X.Base C k u s s' tr → X.Kept u.book b₀ x.strings →
      Option.Rel (fun a c => a.1 = c.1 ∧ X.Rel u.book a.2 c.2 ∧ c.2.bound = s'.bound ∧ c.2.logs = s'.logs) (val 0 (KeyMoves.step F.design C k x s))
        (val X.t (KeyMoves.step X.G.D (X.G.picks C) k (b₀.act X.G s'.veil x) s'))) : X.StepOk C i x :=
  .quiet hx hy fun k u s s' tr b₀ ev b kept => by
    rw [e, ← Option.map_id' (x := val X.t _)]
    exact (Sim.need (h k u s s' tr b₀ b kept)).map fun v a c _ n q => ⟨q.1, rfl, q.2.1.up n.fine n.le, q.2.2⟩
theorem Ends.then {S u} {c : Code F α} {y : β} {y' : δ} {R : Store F → α → β → Prop} {R' : Store F → γ → δ → Prop} (h : X.Ends S u c (some y) R) {j : α → γ}
    (k : ∀ v a, X.Wf v → X.Fine v.book → X.Grows S u v → R v a y → R' v (j a) y') : X.Ends S u (c >>= fun a => Pure.pure (j a)) (some y') R' := fun w good => by
  rw [run_bind] at good ⊢
  rcases e : (X.run c u).1 with _ | a <;> rw [e] at good
  · obtain ⟨-, -, m⟩ := h w good
    rw [e] at m; exact m.elim
  · obtain ⟨w', gr, m⟩ := h w good
    rw [e] at m; exact ⟨w', gr, k _ _ w' ⟨good, w'.fit⟩ gr m⟩
theorem rel_bind {R : α → β → Prop} {R' : γ → δ → Prop} {x : Option α} {y : Option β} {f : α → Option γ} {g : β → Option δ} (h : Option.Rel R x y)
    (k : ∀ a c, x = some a → y = some c → R a c → Option.Rel R' (f a) (g c)) : Option.Rel R' (x.bind f) (y.bind g) := by
  cases h with
  | some h => exact k _ _ rfl rfl h
  | none => exact .none
theorem rel_guard {R' : γ → δ → Prop} {p q : Prop} [Decidable p] [Decidable q] {f : Unit → Option γ} {g : Unit → Option δ} (h : p ↔ q)
    (k : p → q → Option.Rel R' (f ()) (g ())) : Option.Rel R' ((if p then some () else none).bind f) ((if q then some () else none).bind g) := by
  by_cases c : p
  · rw [if_pos c, if_pos (h.1 c)]; exact k c (h.1 c)
  · rw [if_neg c, if_neg (mt h.2 c)]; exact .none
theorem rel_isSome {R : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel R x y) : y.isSome = x.isSome := by cases h <;> rfl
theorem rel_isNone {R : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel R x y) : y.isNone = x.isNone := by cases h <;> rfl
theorem rel_eq {x y : Option α} (h : Option.Rel Eq x y) : y = x := by cases h <;> simp_all
theorem rel_update {A : Type} [DecidableEq A] {R : α → β → Prop} {f : A → Option α} {g : A → Option β} (h : ∀ a, Option.Rel R (f a) (g a)) {a x y}
    (r : Option.Rel R x y) (c : A) : Option.Rel R (update f a x c) (update g a y c) := by
  by_cases e : c = a
  · subst e; simpa only [update_self] using r
  · simpa only [update_of_ne e] using h c
theorem forall₂_filter {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {P : α → Bool} {P' : β → Bool} (e : ∀ a c, R a c → P a = P' c) :
    List.Forall₂ R (l.filter P) (l'.filter P') := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => simp only [List.filter_cons, e _ _ r]; split; exacts [.cons r ih, ih]
section
variable {s s' : State (On T)} {p : ℕ} (h : X.Rel b s s')
include h
theorem seat_rel : Option.Rel (fun a c => c = (X.G.com a.1, a.2) ∧ X.Sits s s' p a.1 a.2) (val 0 (s.seat F.design p)) (val X.t (s'.seat X.G.D p)) := by
  have l := h.place p
  simp only [State.seat, val_bind, val_guard, val_some?]
  refine rel_guard (by simp [l.gone, Frame.design]) fun g g' => ?_
  rw [l.seat]
  rcases e : (s.place p).seat with _ | a
  exacts [.none, .some ⟨rfl, by simpa [Frame.design] using g.1, g.2, g'.2, e, by simp [l.seat, e]⟩]
theorem member_rel : Option.Rel (fun a c => c.1 = X.G.com a.1 ∧ c.2.1 = a.2.1 ∧ X.Sits s s' p a.1 a.2.1 ∧ X.Stays b (·.genesis X.G a.2.2) c.2.2)
    (val 0 (s.member F.design p)) (val X.t (s'.member X.G.D p)) := by
  simp only [State.member, val_bind, val_some?, val_pure]
  refine rel_bind (seat_rel h) fun a c _ _ g => ?_
  obtain ⟨rfl, g⟩ := g
  exact rel_bind (h.place p).gen fun _ _ _ _ q => .some ⟨rfl, rfl, g, q⟩
end
theorem genesis_fields {g g' : Genesis (On T)} (h : X.Stays b (·.genesis X.G g) g') (f : X.Fine b) :
    g'.key = g.key ∧ g'.profile = g.profile ∧ g'.first = X.G.com g.first ∧ X.Name b g.kid g'.kid :=
  ⟨h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, fun c l e => congrArg (·.kid) (h c l e)⟩
theorem birth_fields {g g' : Birth (On T)} (h : X.Stays b (·.birth X.G g) g') (f : X.Fine b) : g'.K = X.G.com g.K ∧ g'.kind = g.kind ∧ g'.L = g.L ∧
    g'.dealer = g.dealer ∧ g'.zero = g.zero ∧ X.Name b g.heard g'.heard ∧ X.Stays b (·.pairs X.G g.list) g'.list :=
  ⟨h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, fun c l e => congrArg (·.heard) (h c l e),
    fun c l e => congrArg (·.list) (h c l e)⟩
/-- The acts whose strings are the keys that are shown. -/
def showing : Act (On T) → Bool | .disclose .. | .complain .. | .showSeed .. => true | _ => false
theorem Post.shown {k u v s s' tr y a c} (hy : showing y = true) (b : X.Base C k u s s' tr) (n : X.Next (X.Calm s' tr) u v) (vals : a.1 = c.1)
    (rel : X.Rel v.book a.2.2 c.2) (bound : c.2.bound = s'.bound) {ks ks' : List (KeyMoves.Key (On T))}
    (logs : c.2.logs = { s'.logs with shown := s'.logs.shown ++ ks' }) (keys : List.Forall₂ (X.Key v.book) ks ks') (out : a.2.1 = ks.map Bytes.bits) :
    X.Post C i u s' tr y (fun _ _ => False) v a c := by
  have d : c.2.logs.sigs.drop s'.logs.sigs.length = [] := by simp [logs]
  have e : ks.map Bytes.bits = ks'.map X.bits := by
    clear logs out d
    induction keys with
    | nil => rfl
    | cons r _ ih => simp only [List.map_cons, ih, r.bits n.fine]
  have from_ {z} (m : z ∈ ks') : ∃ w, X.Key v.book w z := by
    clear logs out d e
    induction keys with
    | nil => cases m
    | cons r _ ih => exact (List.mem_cons.1 m).elim (fun e => ⟨_, e ▸ r⟩) ih
  refine ⟨vals, rel, fun z m => n.le.2 ((b.sealed z).2 (bound ▸ m)), nofun, .inl nofun, d ▸ nofun, d ▸ n.signed, ks'.map X.bits, ?_, fun e' _ => ?_⟩
  · rw [d, out, e]; cases y <;> first | exact (List.append_nil _).symm | cases hy
  · have : Tr.form X.G s'.veil c.2.veil y = ks'.mapM (Tr.bitsOf X.G) := by
      rw [← show c.2.logs.shown.drop s'.logs.shown.length = ks' by simp [logs]]
      cases y <;> first | rfl | cases hy
    rw [this]
    refine (Says.mapM (Q := fun _ _ => True) (fun _ => .true) fun e'' _ z m => ?_).mono fun _ _ _ q => ⟨q.1, nofun⟩
    obtain ⟨w, r⟩ := from_ m
    exact (Says.bitsOf n.fine r (knows_iff.2 (.inl (by simp [logs, m])))).mono fun _ _ _ q => ⟨q.1.trans (r.bits n.fine), trivial⟩
end Case

end KeyMoves.Bytes
