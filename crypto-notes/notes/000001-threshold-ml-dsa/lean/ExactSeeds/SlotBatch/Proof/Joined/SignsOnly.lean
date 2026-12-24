import ExactSeeds.SlotBatch.Proof.Joined.SignsDefs
/-! # Programs whose calls all lie in a given set -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open scoped ENNReal

section Rules
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok ok' : Q → Prop}
theorem Only.pure (a : α) : Only ok (pure a : Prog Q R α) := trivial
theorem Only.call {c : Q} (h : ok c) : Only ok (call (R := R) c) := ⟨h, fun _ => trivial⟩
theorem Only.sample (l : PMF α) : Only ok (sample l : Prog Q R α) := fun _ => trivial
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only ok p) (hf : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Only.map {p : Prog Q R α} (f : α → β) (hp : Only ok p) : Only ok (f <$> p) := hp.bind fun _ => trivial
theorem Only.mono {p : Prog Q R α} (hp : Only ok p) (i : ∀ c, ok c → ok' c) : Only ok' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih => exact ⟨i c hp.1, fun r => ih r (hp.2 r)⟩
theorem Only.all (h : ∀ c, ok c) (p : Prog Q R α) : Only ok p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact ⟨h c, ih⟩
theorem Only.ite {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : Only ok p) (hq : Only ok q) : Only ok (if c then p else q) := by
  split <;> assumption
theorem Only.each : ∀ (n : ℕ) {f : Fin n → Prog Q R α}, (∀ i, Only ok (f i)) → Only ok (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (Only.each n fun i => h i.succ).bind fun _ => trivial
theorem Only.via {ok' : Q' → Prop} {p : Prog Q R α} (hp : Only ok p) {g : (c : Q) → Prog Q' R' (R c)}
    (hg : ∀ c, ok c → Only ok' (g c)) : Only ok' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih => exact (hg c hp.1).bind fun r => ih r (hp.2 r)
theorem Only.serve {ok' : Q' → Prop} {p : Prog Q R α} (hp : Only ok p) {k : (c : Q) → σ → Prog Q' R' (R c × σ)}
    (hk : ∀ c s, ok c → Only ok' (k c s)) (s : σ) : Only ok' (p.serve k s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask c f ih => exact (hk c s hp.1).bind fun r => ih r.1 (hp.2 r.1) r.2
/-- An invariant of the answers to allowed calls holds at the end of a run. -/
theorem Only.inv {h : (c : Q) → σ → PMF (R c × σ)} {Inv : σ → Prop} {p : Prog Q R α} (hp : Only ok p)
    (hh : ∀ c s, ok c → Inv s → ∀ r ∈ (h c s).support, Inv r.2) {s : σ} (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask c k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp.2 y.1) (hh c s hp.1 hs y hy) r hb
/-- The same for a host that is a program, on all answers below it. -/
theorem Only.leaves {k : (c : Q) → σ → Prog Q' R' (R c × σ)} {Inv : σ → Prop} {p : Prog Q R α} (hp : Only ok p)
    (hk : ∀ c s, ok c → Inv s → Leaves (fun r => Inv r.2) (k c s)) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b (hp b) hs
  | ask c f ih =>
    have step {q : Prog Q' R' (R c × σ)} (hq : Leaves (fun r => Inv r.2) q) :
        Leaves (fun r => Inv r.2) (q >>= fun r => (f r.1).serve k r.2) := by
      induction q with
      | ret r => exact ih r.1 (hp.2 r.1) hq
      | draw l g ih' => exact fun b => ih' b (hq b)
      | ask d g ih' => exact fun b => ih' b (hq b)
    exact step (hk c s hp.1 hs)
/-- A potential that no allowed call raises in the mean, on the states of an invariant. -/
theorem Only.potential {h : (c : Q) → σ → PMF (R c × σ)} {Inv : σ → Prop} {Ψ : σ → ℝ≥0∞} {p : Prog Q R α} (hp : Only ok p)
    (hi : ∀ c s, ok c → Inv s → ∀ r ∈ (h c s).support, Inv r.2)
    (hh : ∀ c s, ok c → Inv s → mean (h c s) (fun r => Ψ r.2) ≤ Ψ s) {s : σ} (hs : Inv s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hs)
  | ask c k ih =>
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 r.1) (hi c s hp.1 hs r hr)).trans (hh c s hp.1 hs))
end Rules

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem Only.toAll {ok : J.Calls → Prop} {P : Finset G.H} {y : G.H → J.Ask} (h : ∀ j ∈ P, ok (.inr (y j))) :
    Only ok (toAll P y) :=
  Only.each _ fun j => by
    split
    · exact .call (h j ‹_›)
    · exact .pure _
theorem only_rounds (x : J.Session) : ∀ (left r : ℕ) (g : J.E.Dg) (o : G.H → J.Answer), Only Late (x.rounds left r g o)
  | 0, _, _, _ => (Only.toAll fun _ _ => trivial).map _
  | left + 1, _, _, _ => (Only.call trivial).bind fun _ => (Only.toAll fun _ _ => trivial).bind fun _ => only_rounds x left ..
end ExactSeeds.SlotBatch.Joined.Proof
