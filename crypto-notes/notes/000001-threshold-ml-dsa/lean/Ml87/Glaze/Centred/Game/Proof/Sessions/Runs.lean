import Ml87.Glaze.Centred.Game.Proof.Sessions.Plan
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Runs` at the constants of ML-DSA-87.
/-! # Sessions: programs whose calls and results meet given tests -/
noncomputable section
namespace Glaze.Game.Sess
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
open JointTest
variable {T : Test} {F : Type → Type} {N : Test.Counts} {seen : σ → T.Seen} {new : T.Team → σ} {no : (x : T.Act) → F x.Reply}
  {run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)} {a : ℕ} {s : (ℕ → Option σ) × ℕ}
theorem route_some {z} (h : s.1 a = some z) (x) : T.route N seen new no run a x s =
    if (seen z).Allows x ∧ (x.isRelease → s.2 < N.s) then
      (fun r => (r.1, update s.1 a (some r.2), s.2 + x.isRelease.toNat)) <$> run x z else pure (no _, s) := by
  unfold Test.route; rw [h]
theorem route_start (h : s.1 a = none) (A) : T.route N seen new no run a (.start A) s =
    pure (no _, if a < N.a then update s.1 a (some (new A)) else s.1, s.2) := by
  unfold Test.route; rw [h]
theorem route_none (h : s.1 a = none) {x} (hx : ∀ A, x ≠ .start A) : T.route N seen new no run a x s = pure (no _, s) := by
  unfold Test.route; rw [h]; cases x <;> first | rfl | exact absurd rfl (hx _)
/-- A test of the router's calls and results, by cases. -/
theorem runs_route {P : (x : T.Act) → F x.Reply × (ℕ → Option σ) × ℕ → Prop} (x) (same : P x (no _, s))
    (start : ∀ A, x = .start A → s.1 a = none → a < N.a → P x (no _, update s.1 a (some (new A)), s.2))
    (step : ∀ z, s.1 a = some z → (seen z).Allows x → (x.isRelease → s.2 < N.s) →
      Runs ok (fun r => P x (r.1, update s.1 a (some r.2), s.2 + x.isRelease.toNat)) (run x z)) :
    Runs ok (P x) (T.route N seen new no run a x s) := by
  rcases e : s.1 a with _ | z
  · by_cases hx : ∃ A, x = .start A
    · obtain ⟨A, rfl⟩ := hx
      rw [route_start e]; refine Runs.pure ?_
      split_ifs with c; exacts [start A rfl e c, same]
    · rw [route_none e fun A c => hx ⟨A, c⟩]; exact same
  · rw [route_some e]; exact Runs.ite (fun c => Runs.map (step z e c.1 c.2)) fun _ => same
/-- `update` away from its place, for any test of equality. -/
theorem update_off {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {t : (i : ι) → β i} {i i' : ι} {v : β i} (h : i' ≠ i) :
    update t i v i' = t i' := update_of_ne h ..
theorem update_on {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {t : (i : ι) → β i} {i : ι} {v : β i} : update t i v i = v :=
  update_self ..
end Route
end Glaze.Game.Sess
