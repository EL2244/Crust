import Ml87.Glaze.Groups.Proof.Session.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Runs` for keys on small groups.
/-! # Sessions: programs whose calls and results meet given tests -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Function Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {ok' : Q' → Prop} {P : α → Prop} {P' : β → Prop}

/-- On each path all calls meet `ok` and the result meets `P`. -/
def Runs (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Runs ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Runs ok P (k r)
namespace Runs
theorem pure {a : α} (h : P a) : Runs ok P (Pure.pure a : Prog Q R α) := h
theorem mono {ok₂ : Q → Prop} {P₂ : α → Prop} {p : Prog Q R α} (h : Runs ok P p) (h1 : ∀ x, ok x → ok₂ x) (h2 : ∀ a, P a → P₂ a) :
    Runs ok₂ P₂ p := by
  induction p with
  | ret a => exact h2 a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h1 x h.1, fun r => ih r (h.2 r)⟩
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Runs ok P p) (hf : ∀ a, P a → Runs ok P' (f a)) : Runs ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {p : Prog Q R α} {f : α → β} (h : Runs ok (fun a => P' (f a)) p) : Runs ok P' (f <$> p) := h.bind fun _ h => h
theorem call {x : Q} (h : ok x) : Runs ok (fun _ => True) (Common.call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem sample (p : PMF α) : Runs ok (fun _ => True) (Common.sample p : Prog Q R α) := fun _ => trivial
theorem call_bind {x : Q} {f : R x → Prog Q R β} (h : ok x) (hf : ∀ a, Runs ok P' (f a)) : Runs ok P' (Common.call x >>= f) := ⟨h, hf⟩
theorem sample_bind {p : PMF α} {f : α → Prog Q R β} (hf : ∀ a, Runs ok P' (f a)) : Runs ok P' (Common.sample p >>= f) := hf
theorem ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} (h : c → Runs ok P p) (h' : ¬ c → Runs ok P p') :
    Runs ok P (if c then p else p') := by split_ifs with e; exacts [h e, h' e]
theorem dite {c : Prop} {_ : Decidable c} {p : c → Prog Q R α} {p' : ¬ c → Prog Q R α} (h : ∀ e, Runs ok P (p e))
    (h' : ∀ e, Runs ok P (p' e)) : Runs ok P (if e : c then p e else p' e) := by split_ifs with e; exacts [h e, h' e]
theorem elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : o = none → Runs ok P p) (h' : ∀ b, o = some b → Runs ok P (f b)) :
    Runs ok P (o.elim p f) := by cases o; exacts [h rfl, h' _ rfl]
theorem all (p : Prog Q R α) : Runs (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Runs ok (P i) (f i)) :
    Runs ok (fun v => ∀ i, P i (v i)) (Common.each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    exact (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun v hv => pure fun i => Fin.cases ha (fun i => hv i) i
theorem forM {l : List β} {f : β → Prog Q R Unit} (h : ∀ b ∈ l, Runs ok (fun _ => True) (f b)) : Runs ok (fun _ => True) (l.forM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => exact (h b List.mem_cons_self).bind fun _ _ => ih fun c hc => h c (List.mem_cons_of_mem _ hc)
theorem foldlM {l : List β} {f : α → β → Prog Q R α} (h : ∀ a b, P a → Runs ok P (f a b)) {a : α} (ha : P a) :
    Runs ok P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => exact (h a b ha).bind fun _ h => ih h
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → Prop} (hh : ∀ x s, ok x → J s → Runs ok' (fun r => J r.2) (h x s))
    {p : Prog Q R α} (hp : Runs ok P p) {s : σ} (hs : J s) : Runs ok' (fun r => P r.1 ∧ J r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact (hh x s hp.1 hs).bind fun r hr => ih r.1 (hp.2 r.1) hr
theorem via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, ok x → Runs ok' (fun _ => True) (h x)) {p : Prog Q R α} (hp : Runs ok P p) :
    Runs ok' P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hh x hp.1).bind fun r _ => ih r (hp.2 r)
theorem law {h : (x : Q) → σ → PMF (R x × σ)} {J : σ → Prop} (hh : ∀ x s, ok x → J s → ∀ r ∈ (h x s).support, J r.2)
    {p : Prog Q R α} (hp : Runs ok P p) {s : σ} (hs : J s) : ∀ r ∈ (lawWith h p s).support, P r.1 ∧ J r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨hp, hs⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hp.2 _) (hh x s hp.1 hs y hy) r hb
theorem only {p : Prog Q R α} (h : Runs ok P p) : KeyOnly.Only ok p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Runs

/-! ## The router of the core, by cases -/
section Route
variable {T : Test} {F : Type → Type} {N : Test.Counts} {k : KeyOnly.Public} {shot : σ → T.Shot} {bare : {α : Type} → α → F α}
  {start : T.Team → T.Entries → Prog Q R (T.Toss × (ℕ → σ))} {run : T.Team → (x : T.Act) → σ → Prog Q R (F (Option x.Ans) × σ)} {s : T.Desk σ}
/-- The state after a call on attempt `n` of block `b`, and after the start of a block. -/
def acted (s : T.Desk σ) (b n : ℕ) (p : T.Head) (z : ℕ → σ) (x : T.Act) (y : σ) : T.Desk σ :=
  { s with blocks := update s.blocks b (some ({ p with released := p.released ∨ x.isRelease }, update z n y)), releases := s.releases + x.isRelease.toNat }
def started (s : T.Desk σ) (b : ℕ) (A : T.Team) (e : T.Entries) (r : T.Toss × (ℕ → σ)) : T.Desk σ :=
  { s with blocks := update s.blocks b (some (⟨A, e, r.1, False⟩, r.2)), attempts := s.attempts + T.size A }
theorem route_some {b n p z} (h : s.blocks b = some (p, z)) (x) : T.route N k shot bare start run (.act b n x) s =
    if n < T.size p.team ∧ p.Allows n (shot (z n)) x ∧ (x.isRelease → s.releases < N.s) then
      (fun r => (r.1, acted s b n p z x r.2)) <$> run p.team x (z n) else pure (bare none, s) := by
  simp only [Test.route, h]; rfl
theorem route_none {b n} (h : s.blocks b = none) (x) : T.route N k shot bare start run (.act b n x) s = pure (bare none, s) := by
  simp only [Test.route, h]
theorem route_start (b A e) : T.route N k shot bare start run (.start b A e) s = if s.blocks b = none ∧ s.attempts + T.size A ≤ N.a then
    (fun r => (bare (some r.1), started s b A e r)) <$> start A e else pure (bare none, s) := rfl
/-- A test of the router's calls and results, by cases. -/
theorem runs_route {P : (x : T.Call) → F x.Reply × T.Desk σ → Prop} (x) (key : x = .key → P .key (bare k, s))
    (new : ∀ b A e, x = .start b A e → P (.start b A e) (bare none, s) ∧ (s.blocks b = none → s.attempts + T.size A ≤ N.a →
      Runs ok (fun r => P (.start b A e) (bare (some r.1), started s b A e r)) (start A e)))
    (step : ∀ b n y, x = .act b n y → P (.act b n y) (bare none, s) ∧ ∀ p z, s.blocks b = some (p, z) → n < T.size p.team → p.Allows n (shot (z n)) y →
      (y.isRelease → s.releases < N.s) → Runs ok (fun r => P (.act b n y) (r.1, acted s b n p z y r.2)) (run p.team y (z n))) :
    Runs ok (P x) (T.route N k shot bare start run x s) := by
  rcases x with _ | ⟨b, A, e⟩ | ⟨b, n, y⟩
  · exact key rfl
  · rw [route_start]; exact Runs.ite (fun c => Runs.map ((new b A e rfl).2 c.1 c.2)) fun _ => (new b A e rfl).1
  · rcases e : s.blocks b with _ | ⟨p, z⟩
    · rw [route_none e]; exact (step b n y rfl).1
    · rw [route_some e]; exact Runs.ite (fun c => Runs.map ((step b n y rfl).2 p z e c.1 c.2.1 c.2.2)) fun _ => (step b n y rfl).1
/-- `update` away from its place, for any test of equality. -/
theorem update_off {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {t : (i : ι) → β i} {i i' : ι} {v : β i} (h : i' ≠ i) :
    update t i v i' = t i' := update_of_ne h ..
theorem update_on {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {t : (i : ι) → β i} {i : ι} {v : β i} : update t i v i = v :=
  update_self ..
end Route
end Glaze.Game.Joined.Sess
