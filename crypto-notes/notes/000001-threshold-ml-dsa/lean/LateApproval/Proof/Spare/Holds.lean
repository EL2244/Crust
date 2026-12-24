import LateApproval.Proof.Spare.Walk
import MoulinTables.Proof.Swap

/-! # The response first, for flagged attempts: what the two hosts share -/
noncomputable section
namespace LateApproval.Flagged
open Common Common.KeyOnly Function Classical MoulinTables MoulinTables.Swap
open MoulinCores (Chal redraw)
open scoped ENNReal

/-- Two hosts that can lose. The second has further hidden state: a part `m` with a distribution, and a part `j` that may take any value. -/
theorem sim_kept {Q υ τ C J : Type} {R : Q → Type} {L : (x : Q) → Option υ → PMF (R x × Option υ)} {E : (x : Q) → Option τ → PMF (R x × Option τ)}
    (pr : υ → J → C → τ) (Rel : υ → PMF C → Prop) (w : υ → ℝ≥0∞) (one : ∀ u, 1 ≤ w u) (lost : ∀ x, ∀ r ∈ (L x none).support, r.2 = none)
    (step : ∀ x u μ j, Rel u μ → ∀ (f : R x × Option υ → ℝ≥0∞) (g : R x × Option τ → ℝ≥0∞), (∀ r, f (r, none) = 0) →
      (∀ r u' μ' j', Rel u' μ' → f (r, some u') ≤ w u' * mean μ' fun m => g (r, some (pr u' j' m))) →
      mean (L x (some u)) f ≤ w u * mean μ fun m => mean (E x (some (pr u j m))) g) (D : Prog Q R Prop) :
    ∀ u μ j, Rel u μ → mean (lawWith L D (some u)) (fun r => ind (r.1 ∧ r.2 ≠ none)) ≤
      w u * mean μ fun m => mean (lawWith E D (some (pr u j m))) fun r => ind (r.1 ∧ r.2 ≠ none) := by
  induction D with
  | ret a =>
    intro u μ j _
    simp only [lawWith, mean_pure, ne_eq, reduceCtorEq, not_false_eq_true, and_true, mean_const]
    exact le_mul_of_one_le_left' (one u)
  | draw d k ih =>
    intro u μ j h
    simp only [lawWith, mean_bind]
    rw [mean_comm μ, ← mean_mul]
    exact mean_mono _ fun b _ => ih b u μ j h
  | ask x k ih =>
    intro u μ j h
    simp only [lawWith, mean_bind]
    refine step x u μ j h _ (fun r => mean (lawWith E (k r.1) r.2) fun r => ind (r.1 ∧ r.2 ≠ none)) (fun r => ?_) fun r u' μ' j' h' => ih r u' μ' j' h'
    exact (mean_ind_eq_zero _ _).2 fun y hy t => t.2 (lawWith_inv (Inv := (· = none)) (fun x s hs r hr => lost x r (hs ▸ hr)) _ rfl y hy)

variable {F : Form} {p : Profile} (flag : F.Cover → Bool) (ball : Seed → Out) (k : Public)
/-- The responses of committed attempts with a flag are those of `m`. The others, which never show, are those of `n`. -/
def resp (s : Seen F p) (n m : Name → Vec 5 Fq) (a : Name) : Vec 5 Fq := if s.commits a ≠ none ∧ flag (s.cover a) = true then m a else n a
/-- The state of the simulator. -/
def shadow (u : Early F p) (j : (Name → Vec 5 Fq) × Armed) (m : Name → Vec 5 Fq) : Spare F p :=
  ⟨pr ball u (resp flag u.seen j.1 m), u.seen.calls, j.2⟩
structure Holds (u : Early F p) (μ : PMF (Name → Vec 5 Fq)) : Prop where
  rel : Rel ball k u μ
  covered : ∀ a, u.seen.commits a ≠ none → u.seen.covers a ≠ none
  marked : Marked flag u.seen u.plans

variable {flag ball k} {u : Early F p} {μ : PMF (Name → Vec 5 Fq)}
/-- A record that keeps lists, homes, commitments and the covers of committed attempts. -/
theorem Holds.same (h : Holds flag ball k u μ) {s : Seen F p} (e₁ : s.lists = u.seen.lists) (e₂ : s.home = u.seen.home)
    (e₃ : s.commits = u.seen.commits) (e₄ : ∀ a, u.seen.commits a ≠ none → s.covers a = u.seen.covers a) :
    Holds flag ball k { u with seen := s } μ ∧ resp flag s = resp flag u.seen := by
  have c (a) (ha : u.seen.commits a ≠ none) : s.cover a = u.seen.cover a := by rw [Seen.cover, e₄ a ha, Seen.cover]
  refine ⟨⟨h.rel.same e₁ e₂ e₃, fun a (ha : s.commits a ≠ none) => ?_, fun κ π e z => ?_⟩, ?_⟩
  · rw [e₃] at ha; exact (e₄ a ha).trans_ne (h.covered a ha)
  · exact (congrArg flag (c _ (h.rel.planned κ π e).1)).trans (h.marked κ π e z)
  · funext n m a
    by_cases ha : u.seen.commits a = none
    · simp only [resp, e₃, ha, ne_eq, not_true, false_and, if_false]
    · simp only [resp, e₃, c a ha]
theorem Holds.commit (h : Holds flag ball k u μ) {Q a v} (hc : u.seen.Rules Q (.commit a v)) (o) (r : Vec 5 Fq × Vec 6 Fq) (P : PMF (Vec 5 Fq))
    (hP : ∀ c, pickOf ball o = some c → P = mix k (u.seen.note (.commit a v) r) a c) :
    Holds flag ball k { u with seen := u.seen.note (.commit a v) r, values := update u.values a o } (redraw a P μ) :=
  ⟨h.rel.commit hc o r P hP, fun b hb => by
    by_cases z : b = a
    · exact z ▸ hc.1
    · exact h.covered b (by simpa only [Seen.note, Seen.after, update_of_ne z] using hb), h.marked⟩
theorem resp_commit (s : Seen F p) (a : Name) (v r n m y y') {i i' : DecidableEq Name} :
    resp flag (s.note (.commit a v) r) (@update _ _ i n a y') (@update _ _ i' m a y) = update (resp flag s n m) a (if flag (s.cover a) then y else y') := by
  funext b
  by_cases z : b = a
  · subst z; simp [resp, Seen.note, Seen.after, Seen.cover]; congr
  · simp [resp, Seen.note, Seen.after, Seen.cover, z]; congr

end LateApproval.Flagged
