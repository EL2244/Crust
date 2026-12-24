import Gyre.Party.Many.Proof.OuterJoinTools
/-! # The law of the translator's code beside the parties with a mark -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical
open Gyre.Records (Service)
open Gyre.Records.Typed (In)
open Gyre.Records.Typed.Givers (marked serve_same serve_stays)
open Gyre.Records.Typed.Linking (seatsOf)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β γ : Type} (H : Bytes → Out) (E : Rho → Mat) (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table)
  (z : Ring p (primitives p κ K)) (h : (x : Service p.N (primitives p κ K)) → TBook p κ K → PMF (x.Reply × TBook p κ K))

def rm (c : Tr p κ K α) (d : Desk p) (s : TState p κ K × Prop) (b : TBook p κ K) : PMF (((α × Desk p) × TState p κ K × Prop) × TBook p κ K) :=
  rc gt h (((c.run d).via (onTable κ gp)).serve (marked enc (mat E) su H E z.public) s) b
variable {H E gt gp z h} {d : Desk p} {s : TState p κ K} {m : Prop} {b : TBook p κ K}
theorem rm_plain (c : Tr p κ K α) : (rm H E gt gp z h c d (s, m) b).map (fun r => ((r.1.1, r.1.2.1), r.2)) = rt H E gt gp z h c d s b := by
  rw [rt, ← serve_same _ (s, m), rc_map]; rfl
theorem rm_bind (c : Tr p κ K α) (f : α → Tr p κ K β) {s} : rm H E gt gp z h (c >>= f) d s b =
    (rm H E gt gp z h c d s b).bind fun r => rm H E gt gp z h (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  show rc gt h (Prog.serve _ (Prog.via _ (c.run d >>= fun y => (f y.1).run y.2)) s) b = _
  rw [via_bind, serve_seq, rc_bind]; rfl
theorem rm_get (f : Desk p → Tr p κ K β) {s} : rm H E gt gp z h (get >>= f) d s b = rm H E gt gp z h (f d) d s b := rfl
theorem rm_answerM (Ends pub mv) {s} : rm H E gt gp z h (answerM κ K wd H E Ends pub mv) d s b =
    (rm H E gt gp z h (answerB κ K wd H E Ends pub mv) { d with signed := [] } s b).map
      fun r => (((r.1.1.1, { r.1.1.2 with twin := r.1.1.2.twin || d.twin }), r.1.2), r.2) :=
  rm_bind (d := { d with signed := [] }) (answerB κ K wd H E Ends pub mv) fun r => modify (fun s => { s with twin := s.twin || d.twin }) >>= fun _ => pure r
/-- A coupling without the mark holds with it. -/
theorem rm_of {L : PMF γ} {Rel : γ → _ → Prop} {c : Tr p κ K α}
    (k : Coupled (fun l r => ∀ m, Rel l ((r.1.1, r.1.2, m), r.2)) 1 0 L (rt H E gt gp z h c d s b)) : Coupled Rel 1 0 L (rm H E gt gp z h c d (s, m) b) := by
  rw [← rm_plain (m := m), ← PMF.map_id L] at k
  exact k.of_map.mono (fun _ r q => q r.1.2.2) le_rfl le_rfl
/-- A typed move that sets the mark. -/
theorem rm_marks {mv} (f : _ → Tr p κ K β) (k : ∀ r ∈ (rc gt h (marked enc (mat E) su H E z.public (.inr mv) (s, m)) b).support, r.1.2.2) :
    ∀ r ∈ (rm H E gt gp z h (moveT κ K mv >>= f) d (s, m) b).support, r.1.2.2 := fun r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact serve_stays _ _ (k y hy) _ r hr
/-- A coupling may go on from the desk after the notes. -/
theorem Notes.mark {c : Tr p κ K α} {a P} {L : PMF γ} {Rel : γ → _ → Prop} {f : α → Tr p κ K β} (v : Notes gt gp c a P)
    (k : ∀ d' m', Grown d d' → (∀ l, (∀ e ∈ d'.kept, e ∈ l) → P l) → Coupled Rel 1 0 L (rm H E gt gp z h (f a) d' (s, m') b)) :
    Coupled Rel 1 0 L (rm H E gt gp z h (c >>= f) d (s, m) b) := fun F F' top hF => by
  obtain ⟨d', g, q, e⟩ := v d
  rw [rm_bind, mean_bind, one_mul, add_zero, ← mean_const (rm H E gt gp z h c d (s, m) b) (mean L F)]
  refine mean_mono _ fun ⟨⟨⟨_, _⟩, _, m'⟩, _⟩ hy => ?_
  have := (PMF.mem_support_map_iff (fun r => ((r.1.1, r.1.2.1), r.2)) ..).2 ⟨_, hy, rfl⟩
  rw [rm_plain, e] at this
  cases (PMF.mem_support_pure_iff ..).1 this
  simpa only [one_mul, add_zero] using k d' m' g q F F' top hF
variable {Ends : Rho → Prop}
/-- A move couples if its body does. -/
theorem marks_of {dec} {mv : Move p} (k : ∀ (gt : (x : In p (primitives p κ K)) → x.Out) gp v (z : Ring p (primitives p κ K)) x d s m b,
    Ground gt gp z v s.seeds → Mirror H E Ends gt gp v z.toSeeds x d s b →
    Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2.1 ∨ r.1.2.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2.1 r.2)) 1 0
      (fixed (fun _ => ()) (Drawn.answer κ K v.ids (glued κ wd gt gp) H E Ends dec wd v.toVault mv x))
      (rm H E gt gp z (tabSvc z) (answerB κ K wd H E Ends z.public mv) d (s, m) b)) : MoveMarks κ K H E Ends dec mv := by
  intro gt gp v z x d s m b r q _ _ _
  let z' : Ring p (primitives p κ K) := { z with drawn := s.seeds, seat := seatsOf s.procs }
  rw [show markedMove κ H E Ends gt gp z mv d (s, m) b = rm H E gt gp z' (tabSvc z') (answerM κ K wd H E Ends z.public mv) d (s, m) b from rfl,
    rm_answerM, Env.closed, Env.law_fixed, ← PMF.map_id (fixed _ _)]
  refine Coupled.map ((k gt gp v z' x _ s m b ⟨{ r with }, rfl, q.slots⟩ (q.marks [] id)).mono ?_ le_rfl le_rfl)
  rintro l r ((h | h) | h)
  · exact .inl (.inl (by simp [h]))
  · exact .inl (.inr h)
  · exact .inr ⟨h.1, h.2.marks _ fun e => by simp [e]⟩
end Gyre.Party.Many
