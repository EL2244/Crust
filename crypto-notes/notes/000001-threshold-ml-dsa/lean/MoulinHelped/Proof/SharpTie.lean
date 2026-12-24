import Common.Hops.Proof.HiddenBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.LinkHideDefs
import MoulinHelped.Proof.SharpPlan
open Common.Hop MoulinMajority.Linking.Hide
noncomputable section
namespace MoulinHelped.Sharp
open Classical Function Shared.Games Common Shared.Gauss MoulinHelped.Linking MoulinHelped.Linking.Hide
open scoped ENNReal
variable {Q Z Z' α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (S S' : Z → Z' → Prop)

structure Fits : Prop where
  law : ∀ z z', S z z' → ∃ h : V z = V' z', (ν z).map (cast h) = ν' z'
  one : ∀ z z' w w', S z z' → S w w' → (z = w ↔ z' = w')
structure Tie (U : Tab V) (U' : Tab V') : Prop where
  same : ∀ z z' (h : V z = V' z'), S z z' → U' z' = (U z).map (cast h)
  left : ∀ z, (∀ z', ¬ S z z') → U z = none
  right : ∀ z', (∀ z, ¬ S z z') → U' z' = none
inductive Par : Prog Z V α → Prog Z' V' α → Prop
  | ret (a : α) : Par (.ret a) (.ret a)
  | draw {γ : Type} (q : PMF γ) {k k'} (u : ∀ b, Par (k b) (k' b)) : Par (.draw q k) (.draw q k')
  | ask {z z'} (s : S z z') (h : V z = V' z') {k k'} (u : ∀ v, Par (k v) (k' (cast h v))) : Par (.ask z k) (.ask z' k')
variable {ν ν' S S'} {U : Tab V} {U' : Tab V'}
theorem Fits.flip (f : Fits ν ν' S) : Fits ν' ν (_root_.flip S) where
  law z' z s := by
    obtain ⟨h, e⟩ := f.law z z' s
    exact ⟨h.symm, by rw [← e, PMF.map_comp]; convert PMF.map_id _ using 2; funext v; simp⟩
  one z z' w w' a b := (f.one _ _ _ _ a b).symm
theorem Tie.flip (t : Tie S U U') : Tie (_root_.flip S) U' U where
  same z' z h s := by rw [t.same z z' h.symm s, Option.map_map]; cases U z <;> simp
  left := t.right
  right := t.left
theorem Par.flip {p : Prog Z V α} {p' : Prog Z' V' α} (h : Par S p p') : Par (_root_.flip S) p' p := by
  induction h with
  | ret a => exact .ret a
  | draw q u ih => exact .draw q ih
  | @ask z z' s h k k' u ih =>
    exact Par.ask (S := _root_.flip S) (z := z') (z' := z) s h.symm fun v => by simpa using ih (cast h.symm v)
theorem Tie.grow (t : Tie S U U') (f : Fits ν ν' S') (le : ∀ z z', S z z' → S' z z') : Tie S' U U' where
  same z z' h s := by
    by_cases a : ∃ w', S z w'
    · obtain ⟨w', a⟩ := a
      obtain rfl := (f.one _ _ _ _ s (le _ _ a)).1 rfl
      exact t.same _ _ h a
    · rw [t.left z (not_exists.1 a), t.right z' fun w b => a ⟨z', (f.one _ _ _ _ s (le _ _ b)).2 rfl ▸ b⟩]; rfl
  left z a := t.left z fun z' b => a z' (le _ _ b)
  right z a := t.right z fun z' b => a z' (le _ _ b)
theorem Tie.put (t : Tie S U U') (f : Fits ν ν' S) {z z'} (s : S z z') (h : V z = V' z') (v : V z) :
    Tie S (update U z (some v)) (update U' z' (some (cast h v))) where
  same w w' g a := by
    by_cases e : w = z
    · subst e
      obtain rfl := (f.one _ _ _ _ a s).1 rfl
      rw [update_self, update_self]; rfl
    · rw [update_of_ne e, update_of_ne fun e' => e ((f.one _ _ _ _ a s).2 e')]; exact t.same _ _ g a
  left w a := by rw [update_of_ne fun e : w = z => a z' (e ▸ s)]; exact t.left w a
  right w a := by rw [update_of_ne fun e : w = z' => a z (e ▸ s)]; exact t.right w a
theorem Par.coup (f : Fits ν ν' S) {p : Prog Z V α} {p' : Prog Z' V' α} (h : Par S p p') :
    ∀ U U', Tie S U U' → Coup ν ν' p U p' U' fun a U a' U' => a = a' ∧ Tie S U U' := by
  induction h with
  | ret a => exact fun _ _ t => .ret ⟨rfl, t⟩
  | draw q u ih => exact fun U U' t => .draw fun b => ih b U U' t
  | ask s h u ih =>
    exact fun U U' t => .cell (cast h) (f.law _ _ s).2 (t.same _ _ h s) (fun v _ => ih v U U' t) fun _ v => ih v _ _ (t.put f s h v)
theorem Par.bind {p : Prog Z V α} {p' : Prog Z' V' α} {g : α → Prog Z V β} {g' : α → Prog Z' V' β} (h : Par S p p')
    (u : ∀ a, Par S (g a) (g' a)) : Par S (p.bind g) (p'.bind g') := by
  induction h with
  | ret a => exact u a
  | draw q _ ih => exact .draw q ih
  | ask s h _ ih => exact .ask s h ih
theorem Par.via {ok : Q → Prop} {r : (x : Q) → Prog Z V (R x)} {r' : (x : Q) → Prog Z' V' (R x)}
    (u : ∀ x, ok x → Par S (r x) (r' x)) {p : Prog Q R α} (h : Only ok p) : Par S (p.via r) (p.via r') := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .draw q fun b => ih b (h b)
  | ask x k ih => exact (u x h.1).bind fun y => ih y (h.2 y)
theorem leaves_via {P : α → Prop} (r : (x : Q) → Prog Z V (R x)) {p : Prog Q R α} (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)

variable {G : Setup} {σ : Type}
theorem lazy_step (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (x : Q) (k : R x → Prog Q R α) (s : σ) (U) :
    lazy ν ((Prog.ask x k).serve h s >>= fun r => l r.1 r.2) U true =
      avg (lazyT ν (h x s) U) fun y => lazy ν ((k y.1.1).serve h y.1.2 >>= fun r => l r.1 r.2) y.2 true :=
  (congrArg (fun t => lazy ν t U true) (Law.bind_assoc (h x s) _ _)).trans
    ((congrArg (· true) (lazy_bind (h x s) _ U)).trans (bind_true _ _))
theorem fair_le {f : Prog Z V ((Party G → Bytes) × σ)} {f' : Prog Z' V' ((Party G → Bytes) × σ)}
    {h : (x : SecretCall G) → σ → Prog Z V (x.Reply × σ)} {h' : (x : SecretCall G) → σ → Prog Z' V' (x.Reply × σ)} {o o' : Bool → σ → Bool}
    (dead : σ → Prop) (Rel : List (Bytes × ℕ) → σ → Tab V → Tab V' → Prop)
    (first : Coup ν ν' f (fun _ => none) f' (fun _ => none) fun y U y' U' => y = y' ∧ Rel [] y.2 U U')
    (step : ∀ x l s U U', Rel l s U U' → Sec.fair l x → Coup ν ν' (h x s) U (h' x s) U'
      fun y U y' U' => y = y' ∧ Sec.sized x y.1 ∧ (dead y.2 ∨ Rel (Sec.got l x y.1) y.2 U U'))
    (stay : ∀ x s, dead s → Leaves (fun y => dead y.2) (h x s)) (lost : ∀ b s, dead s → o b s = false)
    (last : ∀ b s, o b s → o' b s) {C : Linking.Caller G} (fair : ∀ pk, Fair [] (C pk)) :
    (Game.on ν f h fun b s => pure (o b s)).chance C ≤ (Game.on ν' f' h' fun b s => pure (o' b s)).chance C := by
  have zero (p : Prog (SecretCall G) SecretCall.Reply Bool) : ∀ s U, dead s → lazy ν (p.serve h s >>= fun r => pure (o r.1 r.2)) U true = 0 := by
    induction p with
    | ret a => exact fun s U d => by show (PMF.pure (o a s)) true = 0; simp [lost a s d]
    | draw q k ih => exact fun s U d => (bind_true _ _).trans (le_antisymm ((avg_le_avg fun b _ => (ih b s U d).le).trans (Key.avg_const ..).le) zero_le)
    | ask x k ih =>
      intro s U d
      rw [lazy_step (l := fun a s => pure (o a s))]
      exact le_antisymm ((avg_le_avg fun y m => (ih _ _ _ (leaves_of_path (stay x s d) y m)).le).trans (Key.avg_const ..).le) zero_le
  have run (p : Prog (SecretCall G) SecretCall.Reply Bool) : ∀ l s U U', Fair l p → Rel l s U U' →
      lazy ν (p.serve h s >>= fun r => pure (o r.1 r.2)) U true ≤ lazy ν' (p.serve h' s >>= fun r => pure (o' r.1 r.2)) U' true := by
    induction p with
    | ret a =>
      intro l s U U' _ _
      show (PMF.pure (o a s)) true ≤ (PMF.pure (o' a s)) true
      cases e : o a s
      · simp
      · rw [last a s e]
    | draw q k ih =>
      exact fun l s U U' c r => (bind_true _ _).trans_le ((avg_le_avg fun b hb => ih b l s U U' (c b hb) r).trans_eq (bind_true _ _).symm)
    | ask x k ih =>
      intro l s U U' c r
      rw [lazy_step (l := fun a s => pure (o a s)), lazy_step (l := fun a s => pure (o' a s))]
      refine step x l s U U' r c.1 _ _ ?_
      rintro ⟨y, s₁⟩ U₁ _ U₁' ⟨rfl, z, d | r₁⟩
      · exact (zero _ _ _ d).trans_le zero_le
      · exact ih y _ s₁ U₁ U₁' (c.2 y z) r₁
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [play, play, lazy_bind, lazy_bind, bind_true, bind_true]
  refine first _ _ ?_
  rintro ⟨i, s⟩ U _ U' ⟨rfl, r⟩
  exact run (C i) [] s U U' (fair i) r
end MoulinHelped.Sharp
