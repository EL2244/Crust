import Sylvanite.Proof.Math.Passwords.AccountIdealKit
/-! The layer with and without the left strings. -/
namespace Sylvanite.Pw.Account.Ideal
open Final Harden Web
variable {α β γ δ : Type}

def _root_.Sylvanite.Pw.Account.Filed.bare (f : Filed) : Filed := { f with secret := [] }
def _root_.Sylvanite.Pw.Account.Wait.bare : Wait → Wait
  | .set j f r => .set j f.bare r
  | w => w
structure _root_.Sylvanite.Pw.Account.Table.Near (t t' : Table) : Prop where
  cur : t.cur = t'.cur
  jobs : ∀ g, (t.jobs g).map (·.map Wait.bare) = (t'.jobs g).map (·.map Wait.bare)
  keys : t.keys = t'.keys
  stored : t.stored.map Filed.bare = t'.stored.map Filed.bare
  calls : t.calls = t'.calls
  names : t.names = t'.names
  count : t.count = t'.count
  due : t.due = t'.due
def Near (s s' : Desk × Table) : Prop := s.1 = s'.1 ∧ s.2.Near s'.2
def Res (Φ : α → β → Prop) : Except Why α → Except Why β → Prop
  | .ok a, .ok b => Φ a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- From near states, alike calls, related results and near states. -/
def AL (Φ : α → β → Prop) (p : Lay α) (p' : Lay β) : Prop :=
  ∀ s s', Near s s' → Alike (fun o o' => Res Φ o.1 o'.1 ∧ Near o.2 o'.2) (p.run s) (p'.run s')

namespace AL
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {p : Lay α} {p' : Lay β}
theorem pure {a b} (h : Φ a b) : AL Φ (pure a) (pure b) := fun _ _ n => .pure ⟨h, n⟩
theorem throw (e) : AL Φ (throw e) (throw e) := fun _ _ n => .pure ⟨rfl, n⟩
theorem cases {k : Except Why α → Lay γ} {k' : Except Why β → Lay δ} (h : AL Φ p p')
    (q : ∀ r r', Res Φ r r' → AL Ψ (k r) (k' r')) : AL Ψ (ExceptT.lift p.run >>= k) (ExceptT.lift p'.run >>= k') :=
  fun s s' n => by
    simp only [ExceptT.run_bind_lift]
    exact (h s s' n).bind fun _ _ e => q _ _ e.1 _ _ e.2
theorem bind {k : α → Lay γ} {k' : β → Lay δ} (h : AL Φ p p') (q : ∀ a b, Φ a b → AL Ψ (k a) (k' b)) :
    AL Ψ (p >>= k) (p' >>= k') := fun s s' n => by
  refine (h s s' n).bind ?_
  rintro ⟨_ | a, t⟩ ⟨_ | b, t'⟩ ⟨e, n⟩
  exacts [.pure ⟨e, n⟩, e.elim, e.elim, q a b e t t' n]
theorem map {f : α → γ} {f' : β → δ} (h : AL Φ p p') (q : ∀ a b, Φ a b → Ψ (f a) (f' b)) : AL Ψ (f <$> p) (f' <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ _ e => .pure (q _ _ e)
theorem ite {c : Prop} [Decidable c] {q : Lay α} {q' : Lay β} (h : c → AL Φ p p') (h' : ¬c → AL Φ q q') :
    AL Φ (if c then p else q) (if c then p' else q') := by split; exacts [h ‹_›, h' ‹_›]
theorem get : AL Near (get : Lay _) get := fun _ _ n => .pure ⟨n, n⟩
theorem set {s s'} (h : Near s s') : AL Eq (MonadStateOf.set s : Lay PUnit) (MonadStateOf.set s') := fun _ _ _ => .pure ⟨rfl, h⟩
theorem mk (r : Except Why α) : AL Eq (ExceptT.mk (Pure.pure r) : Lay α) (ExceptT.mk (Pure.pure r)) :=
  fun _ _ n => .pure ⟨by cases r <;> rfl, n⟩
theorem desk (p : ∀ {K St SK}, Act K St SK α) : AL Eq (onDesk p) (onDesk p) := by
  rintro ⟨d, t⟩ ⟨_, t'⟩ ⟨rfl, n⟩
  simp only [onDesk, ExceptT.run]
  split
  · rename_i o _; exact .pure ⟨by cases o.1 <;> rfl, rfl, n⟩
  · exact .pure ⟨rfl, rfl, n⟩
theorem luck : AL Eq luck luck := by
  rintro ⟨d, t⟩ ⟨_, t'⟩ ⟨rfl, n⟩
  exact .pure ⟨by dsimp only; split <;> rfl, rfl, n⟩
theorem fresh : AL Eq fresh fresh := fun _ _ n => .sample _ fun _ => .pure ⟨rfl, n⟩
theorem asks (q) : AL Eq (asks q) (asks q) := fun _ _ n => .same q fun _ => .pure ⟨rfl, n⟩

theorem lift (h : AL Φ p p') : AL (Res Φ) (ExceptT.lift p.run) (ExceptT.lift p'.run) :=
  fun s s' n => (h s s' n).bind fun _ _ e => .pure e
theorem drop (h : AL Φ p p') : AL Eq (discard p) (discard p') := h.map fun _ _ _ => rfl

private theorem tail (r : Except Err Bytes) : let x : Lay (Bytes × ℕ) := do
      let j ← modifyGet fun s => (s.2.calls, s.1, { s.2 with calls := s.2.calls + 1 })
      (·, j) <$> ExceptT.mk (Pure.pure (r.mapError some))
    AL Eq x x :=
  AL.bind (Φ := Eq) (fun _ _ n => .pure ⟨n.2.calls, n.1, { n.2 with calls := congrArg (· + 1) n.2.calls }⟩)
    fun _ _ e => (mk _).map fun _ _ e' => by rw [e, e']
theorem enrol (c) {a a' p p' s s' : Two} (x : a.2 = a'.2) (y : p.2 = p'.2) (z : s.2 = s'.2) :
    AL Eq (opens (.call (.enrol c a p s))) (opens (.call (.enrol c a' p' s'))) :=
  fun _ _ n => .enrol c x y z fun r => tail r _ _ n
theorem known (c i) {p p' : Two} (y : p.2 = p'.2) :
    AL Eq (opens (.call (.verify c (.inl i) p))) (opens (.call (.verify c (.inl i) p'))) :=
  fun _ _ n => .known c i y fun r => tail r _ _ n
theorem unknown (c) {a a' p p' : Two} (x : a.2 = a'.2) (y : p.2 = p'.2) :
    AL Eq (opens (.call (.verify c (.inr a) p))) (opens (.call (.verify c (.inr a') p'))) :=
  fun _ _ n => .unknown c x y fun r => tail r _ _ n
theorem stray (c i) {a a' p p' : Two} (x : a.2 = a'.2) (y : p.2 = p'.2) :
    AL Eq (opens (.stray c i a p)) (opens (.stray c i a' p')) := fun _ _ n => .stray c i x y fun r => tail r _ _ n
theorem quiet (c i) {p p' : Two} (y : p.2 = p'.2) :
    AL Eq (opens (.quiet c i p)) (opens (.quiet c i p')) := fun _ _ n => .quiet c i y fun r => tail r _ _ n

theorem move (c j) : AL Eq (opens (.move c j)) (opens (.move c j)) := fun _ _ n => .same _ fun r => tail r _ _ n

theorem closes (j r n) {f f' : Option Filed} (e : f.map Filed.bare = f'.map Filed.bare) : AL Eq (closes j r n f) (closes j r n f') := by
  unfold Account.closes
  refine (asks _).bind ?_
  rintro a _ rfl
  have lucks (l : List Unit) : AL Eq (l.mapM fun _ => Account.luck) (l.mapM fun _ => Account.luck) := by
    induction l with
    | nil => exact .pure rfl
    | cons _ _ ih => simp only [List.mapM_cons]; exact luck.bind fun _ _ _ => ih.bind fun _ _ e => .pure (by rw [e])
  have rest : AL Eq (do
      if a matches .error .badServer then MonadExcept.throw (some .badServer)
      discard ((List.replicate n ()).mapM fun _ => Account.luck)
      ExceptT.mk (Pure.pure (a.mapError some)) : Lay Unit) (do
      if a matches .error .badServer then MonadExcept.throw (some .badServer)
      discard ((List.replicate n ()).mapM fun _ => Account.luck)
      ExceptT.mk (Pure.pure (a.mapError some))) :=
    .ite (fun _ => (throw _).bind (Φ := Eq) fun _ _ _ => ((lucks _).map (Ψ := Eq) fun _ _ _ => rfl).bind fun _ _ _ => mk _)
      fun _ => ((lucks _).map (Ψ := Eq) fun _ _ _ => rfl).bind fun _ _ _ => mk _
  refine .ite (fun _ => AL.bind (Φ := Eq) (fun s s' n => .pure ⟨rfl, n.1, { n.2 with stored := ?_ }⟩) fun _ _ _ => rest) fun _ => rest
  dsimp only
  rw [List.map_append, List.map_append, ← Option.toList_map, ← Option.toList_map, e, n.2.stored]

theorem guarded {p₁ : Lay α} (h : AL Eq p p₁) : AL Eq (guardedL p) (guardedL p₁) := by
  unfold guardedL
  refine (desk _).bind ?_; rintro old _ rfl
  refine (desk _).bind ?_; rintro (e | new) _ rfl
  · exact (desk _).bind fun _ _ _ => throw _
  refine (desk _).bind fun _ _ _ => h.cases fun r r' e => ?_
  obtain rfl : r = r' := by rcases r with _ | _ <;> rcases r' with _ | _ <;> first | exact e.elim | (cases e; rfl)
  exact .ite (fun _ => mk _) fun _ => (desk _).lift.drop.bind fun _ _ _ => mk _
end AL

end Sylvanite.Pw.Account.Ideal
