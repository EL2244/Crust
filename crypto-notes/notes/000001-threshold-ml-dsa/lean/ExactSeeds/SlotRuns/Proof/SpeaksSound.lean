import ExactSeeds.SlotRuns.Proof.SpeaksSoundRecord
/-! The factors of the hidden blinds cancel exactly if the replies under the check are true. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

/-- The log finds the replies true exactly if the tested wires are zero. -/
theorem sound_iff (o : Order p pend) (w : p.Whole v) (safe : X.Safe p.m p.T (X.vals μ p.m p.st)) (q : v.check X.t = some (k, a))
    (record : ∀ u a y, p.Done u a y → u ≠ v → x.record (u.seen a).name y = (X.vals μ p.m p.st).truth (u.seen a) u.one y)
    (blank : ∀ name y, (∀ u a, p.Done u a y → (u.seen a).name ≠ name) → x.record name y = 0) :
    x.Sound X.t v c ↔ ∀ b, (X.vals μ p.m p.st).tested v k a c b = 0 :=
  (sound_true o w record blank q).trans ⟨true_tested (Leads.grown w.1) q, fair_sound (Leads.fair w.1 safe) q⟩
/-- The test of one ring in the two logs, for a party `i` when all other honest online parties have sent. -/
theorem cancels_iff {m : X.Mem} (h : X.Grown v) (f : Fit v.req) (hi : i ∈ v.req.O \ X.C) (q : v.check X.t = some (k, a))
    (data : ∀ l ∈ (v.req.O \ X.C).erase i, ∃ s, L.sent v.g l = some (X.frame v, X.own μ m st v l, s)) :
    L.Cancels X.C v.g i (X.frame v) (X.own μ m st v i) c ↔ ∀ b, (X.vals μ m st).tested v k a c b = 0 := by
  refine forall_congr' fun b => ?_
  rw [← sum_factors h f q b, ← add_sum_erase _ _ hi]
  refine iff_of_eq (congrArg (fun s => (X.own μ m st v i).κ c b + s = 0) (sum_congr rfl fun l hl => ?_))
  obtain ⟨s, e⟩ := data l hl
  rw [e]; rfl
/-- With tested wires that are zero, the sums of Verdict toward `l` agree. -/
theorem total_eq {m : X.Mem} (h : X.Grown v) (f : Fit v.req) (hi : i ∈ v.req.O \ X.C) (q : v.check X.t = some (k, a)) (t : v.Tests X.t c)
    (data : ∀ l ∈ (v.req.O \ X.C).erase i, ∃ s, L.sent v.g l = some (X.frame v, X.own μ m st v l, s))
    (sent : ∀ l, (L.sent v.g l).map (·.2.2) = x.sent v.g l) (z : ∀ b, (X.vals μ m st).tested v k a c b = 0) (l : X.G.H) :
    (X.own μ m st v i).b l c + L.total X.C v.g v.req.O i (fun s => s.1.b l c - s.2.2.1 l c) =
      offsetTo X.C X.A X.t m v l c - x.toward X.C v l i c := by
  rw [← sum_toward h f q t z l, ← add_sum_erase _ _ hi, add_sub_assoc, Log.toward, Finset.sum_apply, ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  obtain ⟨s, e⟩ := data j hj
  rw [← sent, e]; rfl
/-- The entries of the other honest senders. -/
theorem Tied.entries (t : Tied μ p st₀ L x W) (l : p.Leads v) {S : Finset X.G.H} (h : Others X.C S i (x.sent v.g)) :
    ∀ l ∈ (S \ X.C).erase i, ∃ s, L.sent v.g l = some (X.frame v, X.own μ p.m p.st v l, s) := by
  intro j hj
  have n := h j hj
  rw [← t.sent] at n
  obtain ⟨⟨f, d, s⟩, e⟩ := Option.ne_none_iff_exists'.1 (show L.sent v.g j ≠ none from fun e => n (by rw [e]; rfl))
  obtain ⟨rfl, rfl⟩ := t.data v j _ l e
  exact ⟨s, e⟩
/-- Both claims, from the test of the log. -/
theorem Tied.both (t : Tied μ p st₀ L x W) (l : p.Leads v) (f : Fit v.req ∧ i ∈ v.req.O \ X.C) (h : Others X.C v.req.O i (x.sent v.g))
    (w : v.Tests X.t c) (s : ∀ k a, v.check X.t = some (k, a) → (x.Sound X.t v c ↔ ∀ b, (X.vals μ p.m p.st).tested v k a c b = 0)) :
    (L.Cancels X.C v.g i (X.frame v) (X.own μ p.m p.st v i) c ↔ x.Sound X.t v c) ∧ (x.Sound X.t v c → ∀ l,
      (X.own μ p.m p.st v i).b l c + L.total X.C v.g v.req.O i (fun s => s.1.b l c - s.2.2.1 l c) =
        offsetTo X.C X.A X.t p.m v l c - x.toward X.C v l i c) :=
  let ⟨k, a, q, _⟩ := id w
  ⟨(cancels_iff (Leads.grown l) f.1 f.2 q (t.entries l h)).trans (s k a q).symm,
    fun z => total_eq (Leads.grown l) f.1 f.2 q w (t.entries l h) (t.sent _) ((s k a q).1 z)⟩
/-- The test of Verdict by a party that has sent. -/
theorem Tied.cancels (t : Tied μ p st₀ L x W) (o : Order p pend) (said : ∀ g j, p.said g j ↔ x.sent g j ≠ none) (l : p.Leads v)
    (s : p.said v.g i) (h : Others X.C v.req.O i (x.sent v.g)) (w : v.Tests X.t c) :
    (L.Cancels X.C v.g i (X.frame v) (X.own μ p.m p.st v i) c ↔ x.Sound X.t v c) ∧ (x.Sound X.t v c → ∀ l,
      (X.own μ p.m p.st v i).b l c + L.total X.C v.g v.req.O i (fun s => s.1.b l c - s.2.2.1 l c) =
        offsetTo X.C X.A X.t p.m v l c - x.toward X.C v l i c) := by
  have f := o.fit l s
  refine t.both l f h w fun k a q => sound_iff o ⟨l, f.1.1, fun j hj => ?_⟩ t.safe q (fun u a y d _ => t.record u a y d) t.blank
  by_cases e : j = i
  exacts [e ▸ s, (said _ _).2 (h j (mem_erase.2 ⟨e, hj⟩))]
/-- The same for a party that is about to send. -/
theorem Ready.cancels (R : Ready μ p st₀ L x W i n v) (h : Others X.C v.req.O i (x.sent v.g)) (w : v.Tests X.t c) :
    (L.Cancels X.C v.g i (X.frame v) (X.own μ p.m p.st v i) c ↔ x.Sound X.t v c) ∧ (x.Sound X.t v c → ∀ l,
      (X.own μ p.m p.st v i).b l c + L.total X.C v.g v.req.O i (fun s => s.1.b l c - s.2.2.1 l c) =
        offsetTo X.C X.A X.t p.m v l c - x.toward X.C v l i c) :=
  R.tied.both R.order.leads R.order.fits h w fun _ _ q =>
    sound_iff (p := p.after i n v p.st) R.order.after' (R.whole.1 h) R.tied.safe q
      (fun u a y d e => R.tied.record u a y (R.order.done_old d e)) fun name y d => R.tied.blank name y fun u a t => d u a t.after
end ExactSeeds.SlotRuns.Proof.Setup
