import Cost.Proof.Recipe.Top
import Cost.Proof.Control.Coins
import Common.Tools.GaussMass
/-! # What the premise of the counted recipe asks of a signer

The code must have the simulator's law exactly, on calls with standard codes. So a simulator that keeps or shows a Gaussian draw,
or a signer with real numbers in its calls, is outside the premise. -/
noncomputable section
namespace Cost.Ladder.Reach
open Classical Common Common.KeyOnly Val
open Data (code)

/-- A signer with standard codes has countably many calls. If code simulates it, then in each state that the simulator reaches under fixed
hash functions, a step has finitely many outcomes. -/
def Finitely : Prop := ∀ (F : Signer) [Coded F], Countable F.Call ∧ ∀ (O : Oracles) c B, O.Simulates F c B → ∃ S : Set F.Sim, F.simStart ∈ S ∧
  ∀ s ∈ S, ∀ (H : Bytes → Out) k x, let p := fixed (fun ct => H (List.ofFn ct)) (F.sim k x s); p.support.Finite ∧ ∀ r ∈ p.support, r.2 ∈ S
/-- A signer that keeps one draw from `p`, as does its simulator, and shows it at the next call. -/
abbrev keeping (p : PMF ℤ) : Signer :=
  ⟨Unit, ℤ, Unit, ℤ, fun _ => ℤ, pure 0, 0, fun _ _ s => (s, ·) <$> sample p, fun _ => True, 0, fun _ _ s => ((s, []), ·) <$> sample p⟩
instance (p) : Coded (keeping p) := { call_standard := .unit, reply_standard := fun _ => .int }
/-- No code simulates it at a Gaussian of any width, and no signer whose calls are real numbers has standard codes. -/
def Outside : Prop := (∀ a > 0, ∀ (O : Oracles) c B, ¬ O.Simulates (keeping (gauss a)) c B) ∧ ∀ F : Signer, F.Call = ℝ → IsEmpty (Coded F)

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each draw has finitely many values. -/
def Narrow : Prog Q R α → Prop
  | .ret _ => True | .draw p k => p.support.Finite ∧ ∀ b, Narrow (k b) | .ask _ k => ∀ r, Narrow (k r)
theorem Narrow.bind {f : α → Prog Q R β} (h' : ∀ a, Narrow (f a)) : ∀ {p : Prog Q R α}, Narrow p → Narrow (p.bind f)
  | .ret a, _ => h' a
  | .draw _ _, h => ⟨h.1, fun b => .bind h' (h.2 b)⟩
  | .ask _ _, h => fun r => .bind h' (h r)
theorem Narrow.map (f : α → β) {p : Prog Q R α} (h : Narrow p) : Narrow (f <$> p) := .bind (f := fun a => .ret (f a)) (fun _ => trivial) h
theorem Narrow.via {g : (x : Q) → Prog Q' R' (R x)} (h' : ∀ x, Narrow (g x)) : ∀ {p : Prog Q R α}, Narrow p → Narrow (p.via g)
  | .ret _, _ => trivial
  | .draw _ _, h => ⟨h.1, fun b => .via h' (h.2 b)⟩
  | .ask x _, h => .bind (fun r => .via h' (h r)) (h' x)
theorem Narrow.serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h' : ∀ x s, Narrow (g x s)) : ∀ {p : Prog Q R α} (s), Narrow p → Narrow (p.serve g s)
  | .ret _, _, _ => trivial
  | .draw _ _, s, h => ⟨h.1, fun b => .serve h' s (h.2 b)⟩
  | .ask x k, s, h => .bind (f := fun r : R x × σ => (k r.1).serve g r.2) (fun r : R x × σ => .serve h' r.2 (h r.1)) (h' x s)
theorem narrow_call (x : Q) : Narrow (call (R := R) x) := fun _ => trivial
theorem narrow_again {f : Val → Run (Val × ℕ)} (h : ∀ v, Narrow (f v)) : ∀ n s, Narrow (again f n s)
  | 0, _ => trivial
  | n + 1, s => .bind (fun r => .bind (fun _ => by exact trivial) (by split; exacts [trivial, narrow_again h n _])) (h s)
theorem narrow_run (O : Oracles) (c : Code) : ∀ v, Narrow (run O.library c v) := by
  induction c with
  | id | fst | snd | num n | op o => exact fun _ => trivial
  | pair f g a b => exact fun v => .bind (fun _ => .bind (fun _ => by exact trivial) (b v)) (a v)
  | comp f g a b => exact fun v => .bind (fun _ => .bind (fun _ => by exact trivial) (a _)) (b v)
  | ite c t e a b d => exact fun v => .bind (fun _ => .bind (fun _ => by exact trivial) (by split; exacts [d v, b v])) (a v)
  | loop b a => exact fun v => narrow_again a _ _
  | ask => exact fun _ _ => trivial
  | keep j => exact fun _ _ => trivial
  | box j => exact fun _ => trivial
  | draw j =>
    refine fun v => ⟨?_, fun _ => trivial⟩
    obtain ⟨-, n, -, e, -⟩ := Controls.coins O j v
    rw [e, PMF.support_map]; exact (Set.toFinite _).image _
  | serve e h a b => exact fun v => .map _ (.serve (fun | .inl _, _ => .map _ (b _) | .inr _, _ => .map _ (narrow_call _)) _ (a _))
/-- A fixed function as a host. -/
abbrev table (g : (x : Q) → R x) : (x : Q) → Unit → PMF (R x × Unit) := fun x s => .pure (g x, s)
theorem law_table (g : (x : Q) → R x) : ∀ p : Prog Q R α, lawWith (table g) p () = (fixed g p).map (·, ())
  | .ret a => (PMF.pure_map (·, ()) a).symm
  | .draw l k => by rw [lawWith, fixed, PMF.map_bind]; exact congrArg _ (funext fun b => law_table g (k b))
  | .ask x k => by rw [lawWith, fixed, PMF.pure_bind]; exact law_table g _
theorem Narrow.finite (g : (x : Q) → R x) : ∀ {p : Prog Q R α}, Narrow p → (fixed g p).support.Finite
  | .ret a, _ => by rw [fixed, PMF.support_pure]; exact Set.finite_singleton a
  | .draw l k, h => by
    refine (h.1.biUnion fun b _ => (h.2 b).finite g).subset fun a ha => ?_
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 ha
    exact Set.mem_biUnion hb e
  | .ask _ _, h => (h _).finite g
theorem spent (g : (x : Q) → R x) {P : α → Prop} : ∀ {p : Prog Q R α}, Law.Spends (fun _ => false) p 0 (fun a _ => P a) → ∀ a ∈ (fixed g p).support, P a
  | .ret a, h, b, e => by rwa [show b = a by simpa [fixed] using e]
  | .draw _ _, h, a, ha => let ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 ha; spent g (h b hb) a e
  | .ask _ _, h, a, ha => spent g (h.2 _) a ha
theorem fixed_map (g : (x : Q) → R x) (f : α → β) : ∀ p : Prog Q R α, fixed g (f <$> p) = (fixed g p).map f
  | .ret a => (PMF.pure_map f a).symm
  | .draw l k => by rw [fixed, PMF.map_bind]; exact congrArg (PMF.bind l) (funext fun b => fixed_map g f (k b))
  | .ask x k => fixed_map g f (k (g x))
theorem fixed_calls (g : (x : Q') → R' x) (j : (x : Q) → Prog Q' R' (R x)) (g' : (x : Q) → R x)
    (e : ∀ x (k : R x → Prog Q' R' α), fixed g ((j x).bind k) = fixed g (k (g' x))) : ∀ p : Prog Q R α, fixed g (p.via j) = fixed g' p
  | .ret _ => rfl
  | .draw l k => congrArg (PMF.bind l) (funext fun b => fixed_calls g j g' e (k b))
  | .ask x k => (e x _).trans (fixed_calls g j g' e _)
end
theorem finitely : Finitely := fun F h => by
  refine ⟨h.call_standard.faithful.inj.countable, fun O c B ⟨state, ok, h0, e0, H⟩ => ⟨state '' {v | ok v}, ⟨_, h0, e0⟩, ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩ G k x
  obtain ⟨calls, pays, law⟩ := H k x v hv
  let g : (z : O.Q) → O.R z := fun | .inl y => G y | .inr z => (O.some z).some
  have e := law Unit (table g) ()
  rw [law_table, law_table, fixed_map, fixed_calls g _ (fun ct => G (List.ofFn ct)) fun _ _ => rfl] at e
  have e := congrArg (PMF.map Prod.fst) e
  simp only [PMF.map_comp, Function.comp_def] at e
  erw [PMF.map_id] at e
  intro p
  rw [show p = _ from e.symm, PMF.support_map]
  have keeps : Law.Spends (fun _ => false) (O.result c (pair (code k) (pair (code x) v))) 0 fun r _ => ok r.snd := by
    rw [result_eq]
    exact spends_map (G := fun r : Val => ok r.snd) Prod.fst (fun _ h => h)
      (spends_self (P := fun r : Val × ℕ => ok r.1.snd) (Ends.mono (fun _ _ h => h.2.1) pays) (link_eq (R' := O.R) _ _ ▸ calls))
  refine ⟨(Narrow.finite g ?_).image _, ?_⟩
  · rw [result_eq]
    exact .map _ (.via (fun | .inl u => by rw [lower]; split; exacts [.map _ (narrow_call _), trivial] | .inr _ => trivial) (narrow_run O c _))
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, spent g keeps r hr, rfl⟩
theorem outside : Outside := by
  refine ⟨fun a ha O c B h => ?_, fun F e => ⟨fun h => ?_⟩⟩
  · obtain ⟨S, h0, hS⟩ := (finitely _).2 O c B h
    have f := (hS _ h0 0 ((0, 0), 0) ()).1
    rw [fixed_map, PMF.support_map] at f
    have f := f.of_finite_image fun _ _ _ _ e => (Prod.mk.inj e).2
    have all : (fixed (fun ct : Seed => (0 : Bytes → Out) (List.ofFn ct)) (sample (gauss a))).support = Set.univ := by
      rw [show fixed _ (sample (gauss a)) = gauss a from PMF.bind_pure _]
      exact Set.eq_univ_of_forall (Gauss.mem_support_gauss ha.ne' 0)
    exact Set.infinite_univ (all ▸ f)
  · have := (finitely F).1
    rw [e] at this
    exact not_countable this
theorem reach : Finitely ∧ Outside := ⟨finitely, outside⟩
end Cost.Ladder.Reach
