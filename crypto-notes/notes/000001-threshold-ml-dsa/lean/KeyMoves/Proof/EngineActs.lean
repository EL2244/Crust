import KeyMoves.Proof.EnginePlan
import KeyMoves.Proof.SetupFacts
import KeyMoves.Proof.KeyedReal
import KeyMoves.Proof.Reads

/-! # Acts in the ideal world of the moves: what stays, and what is read -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Finset Function Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {x : Act T} {z z' z'' : State T × Named T} {α β : Type}

/-- The places can reach this state on keys of zeros. -/
def Reach (D : Design T) (C : Picks T) (st : State T) : Prop := ∃ tr, Trace D C 0 (st :: tr)
variable (D C) in
/-- A later state, in which all that was named stands. -/
structure Next (z z' : State T × Named T) : Prop where
  reach : Reach D C z'.1
  earlier : Earlier z.1 z'.1
  seeds : ∀ su σ, z.2.seeds su = some σ → z'.2.seeds su = some σ
  pieces : ∀ kid d, z.2.pieces kid = some d → z'.2.pieces kid = some d
theorem earlier_refl (s : State T) : Earlier s s := ⟨.refl _, fun _ _ _ e => e⟩
theorem Next.refl (h : Reach D C z.1) : Next D C z z := ⟨h, earlier_refl _, fun _ _ e => e, fun _ _ e => e⟩
theorem Next.trans (a : Next D C z z') (b : Next D C z' z'') : Next D C z z'' :=
  ⟨b.reach, ⟨a.earlier.toBefore.trans b.earlier.toBefore, fun _ _ _ e => b.earlier.accepted _ _ _ (a.earlier.accepted _ _ _ e)⟩,
    fun _ _ e => b.seeds _ _ (a.seeds _ _ e), fun _ _ e => b.pieces _ _ (a.pieces _ _ e)⟩
theorem keeps_getD {X Y : Type} [DecidableEq X] (f : X → Option Y) (a : X) (d : Y) {b y} (e : f b = some y) : update f a (some ((f a).getD d)) b = some y := by
  by_cases c : b = a
  · subst c; simp [e]
  · rw [update_of_ne c, e]
/-- The acts by which the signer reads. They keep the state of the places. -/
def Act.asks : Act T → Bool | .point .. | .piece .. | .stream .. | .link .. => true | _ => false
theorem ideal_other (hx : Act.asks x = false) : idealStep D C k x z = (fun r => (r.1, r.2, z.2)) <$> step D C 0 x z.1 := by
  cases x <;> first | rfl | cases hx
theorem ideal_asks (hx : Act.asks x = true) {r} (e : Can (idealStep D C k x z) r) : r.2.1 = z.1 ∧
    (∀ su σ, z.2.seeds su = some σ → r.2.2.seeds su = some σ) ∧ ∀ kid d, z.2.pieces kid = some d → r.2.2.pieces kid = some d := by
  cases x <;> cases hx <;> simp only [idealStep, can_bind, can_pure] at e
  · obtain ⟨_, -, _, -, rfl⟩ := e; exact ⟨rfl, fun _ _ e => e, fun _ _ e => e⟩
  · obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e; exact ⟨rfl, fun _ _ e => keeps_getD _ _ _ e, fun _ _ e => keeps_getD _ _ _ e⟩
  · obtain ⟨_, -, _, -, e⟩ := e
    repeat' split at e
    all_goals simp only [can_bind, can_pure] at e; obtain ⟨_, -, rfl⟩ := e; exact ⟨rfl, fun _ _ e => keeps_getD _ _ _ e, fun _ _ e => e⟩
  · obtain ⟨_, -, _, -, e⟩ := e
    split at e <;> simp only [can_bind, can_pure] at e <;> obtain ⟨_, -, rfl⟩ := e <;> exact ⟨rfl, fun _ _ e => e, fun _ _ e => e⟩
theorem ideal_next (hH : Injective D.H) (h : Reach D C z.1) {r} (e : Can (idealStep D C k x z) r) : Next D C z r.2 := by
  cases hx : Act.asks x
  · rw [ideal_other hx, can_map] at e
    obtain ⟨⟨o, st⟩, e, rfl⟩ := e
    obtain ⟨tr, h⟩ := h
    have h' := Trace.step h e
    exact ⟨⟨_, h'⟩, h'.earlier hH (by simp), fun _ _ e => e, fun _ _ e => e⟩
  · obtain ⟨a, b, c⟩ := ideal_asks hx e
    exact ⟨a ▸ h, a ▸ earlier_refl _, b, c⟩

/-- What an act gives, from the result of its step. -/
def outcome (x : Act T) (s : Plan.Moves T) (o : Option (List (Val T) × State T × Named T)) : Reply T × Plan.Moves T :=
  o.elim (none, s) fun r => (some (r.1, r.2.1.logs), r.2, x.handed s.2)
theorem keyed_ideal (s : Plan.Moves T) : keyed (ideal D C) x s = outcome x s <$> (idealStep D C (x.handed s.2) x s.1).run := by
  rw [keyed_eq, ideal, host, Functor.map_map]
  exact congrArg (· <$> _) (funext fun o => by cases o <;> rfl)
/-- The results of an act on any answers. -/
def Gives (D : Design T) (C : Picks T) (x : Act T) (s : Plan.Moves T) (r : Reply T × Plan.Moves T) : Prop :=
  r = (none, s) ∨ ∃ o, Can (idealStep D C (x.handed s.2) x s.1) o ∧ r = outcome x s (some o)
theorem leaves_act (s : Plan.Moves T) : Leaves (Gives D C x s) (keyed (ideal D C) x s) := by
  rw [keyed_ideal, leaves_iff]
  intro r e
  obtain ⟨_ | o, a, rfl⟩ := (tabCan_bind ..).1 e
  exacts [.inl rfl, .inr ⟨o, a, rfl⟩]
theorem Gives.next {s : Plan.Moves T} {r} (e : Gives D C x s r) (hH : Injective D.H) (h : Reach D C s.1.1) : Next D C s.1 r.2.1 := by
  rcases e with rfl | ⟨o, e, rfl⟩
  exacts [.refl h, ideal_next hH h e]

/-! ## Positions that are read -/
/-- The code reads only at positions that meet `S`. -/
def Within (S : Pos T → Prop) (c : Code T α) : Prop := Only S c.run
theorem Only.mono {S S' : Pos T → Prop} {p : Tab T α} (h : Only S p) (i : ∀ y, S y → S' y) : Only S' p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun v => ih v (h v)
  | ask z k ih => exact ⟨i _ h.1, fun v => ih v (h.2 v)⟩
theorem Only.bind_can {S : Pos T → Prop} {p : Tab T α} {f : α → Tab T β} (hp : Only S p) (hf : ∀ a, TabCan p a → Only S (f a)) : Only S (p.bind f) := by
  induction p with
  | ret a => exact hf a rfl
  | draw p k ih => exact fun v => ih v (hp v) fun a e => hf a ⟨v, e⟩
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v) fun a e => hf a ⟨v, e⟩⟩
namespace Within
variable {S : Pos T → Prop}
theorem bind {c : Code T α} {f : α → Code T β} (hc : Within S c) (hf : ∀ a, Can c a → Within S (f a)) : Within S (c >>= f) := by
  unfold Within; rw [run_bind]; exact Only.bind_can hc fun | none, _ => trivial | some a, e => hf a e
theorem map (f : α → β) {c : Code T α} (hc : Within S c) : Within S (f <$> c) := by
  rw [← bind_pure_comp]; exact hc.bind fun _ _ => trivial
theorem mapM {X : Type} (l : List X) {f : X → Code T α} (h : ∀ x, Within S (f x)) : Within S (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ _ => ih.bind fun _ _ => trivial
theorem inner {c : Code T α} (hc : Inner D c) (i : ∀ o w, w.signer = false → S (o, D.H w)) : Within S c :=
  Only.mono hc fun | (o, _), ⟨w, rfl, e⟩ => i o w e
end Within
/-- The positions under labels of the signer that an act may read. -/
def Touches (D : Design T) : Act T → Pos T → Prop
  | .look key w, y => y = (some key, D.H w)
  | .stream _ su U use, y => y.2 = D.H (.seed su U use)
  | .link _ su _ n, y => ∃ a b, y.2 = D.H (.link su a b (.other n))
  | _, _ => False
theorem ideal_within (hH : Injective D.H) (h : Reach D C z.1) :
    Within (fun y => (∃ w, y.2 = D.H w ∧ w.signer = false) ∨ Touches D x y) (idealStep D C k x z) := by
  have inn {β : Type} {c : Code T β} (hc : Inner D c) : Within (fun y => (∃ w, y.2 = D.H w ∧ w.signer = false) ∨ Touches D x y) c :=
    .inner hc fun _ w e => .inl ⟨w, rfl, e⟩
  cases hx : x.outer
  · cases ha : Act.asks x
    · rw [ideal_other ha]; exact (inn (inner_step C 0 _ hx)).map _
    · cases x <;> cases ha <;> cases hx
      exact (inn (inner_member ..)).bind fun _ _ => (inn (.some? _)).bind fun _ _ => trivial
  cases x <;> cases hx
  · exact Within.map _ ((inn (.guard _)).bind fun _ _ => Within.bind ⟨.inr rfl, fun _ => trivial⟩ fun _ _ => trivial)
  · refine (inn (inner_member ..)).bind fun _ _ => (inn (.some? _)).bind fun w hw => (inn (inner_seed ..)).bind fun _ _ =>
      (Within.mapM _ fun X => (inn (.read _ ?_)).map _).bind fun _ _ => trivial
    obtain ⟨tr, h⟩ := h
    obtain ⟨K, j, -, G, -, _, -, -, _, -, ⟨R, _, -, e, -⟩ | ⟨o, -, e, -⟩⟩ := h.work_held hH (.head _) hw <;> rw [e] <;> rfl
  · refine (inn (inner_seed ..)).bind fun _ _ => (inn (.guard _)).bind fun _ _ => ?_
    split
    · split <;> exact Within.bind ⟨.inr rfl, fun _ => trivial⟩ fun _ _ => trivial
    · exact Within.bind ⟨.inr rfl, fun _ => trivial⟩ fun _ _ => trivial
  · refine (inn (inner_admitted ..)).bind fun _ _ => (inn (.guard _)).bind fun _ _ => ?_
    split <;> exact Within.bind ⟨.inr ⟨_, _, rfl⟩, fun _ => trivial⟩ fun _ _ => trivial

end KeyMoves.OnEngine
