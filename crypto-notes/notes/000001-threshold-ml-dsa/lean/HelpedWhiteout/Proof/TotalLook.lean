import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.Base
/-! # At a fixed table, the test of the openings neither reads nor changes what is owed -/
noncomputable section
namespace HelpedWhiteout.Sessions.Total
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} (g : (z : Pt G) → Pt.Ans z)

theorem countable (z : Pt G) : Countable (Pt.Ans z) := by
  rcases z with (y | x) | x
  exacts [inferInstanceAs (Countable Out), inferInstanceAs (Countable x.Ans), inferInstanceAs (Countable x.Ans)]
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem leaves_fixed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rwa [(PMF.mem_support_pure_iff ..).1 m]
  | draw q k ih => intro b m; obtain ⟨c, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih c (h c) b m
  | ask z k ih => exact ih _ (h _)

/-- The state `K` with the nonces, the Answers and the sums of `K₀`. -/
def put (K K₀ : Mid G) : Mid G := { K with y := K₀.y, said := K₀.said, owed := K₀.owed, shown := K₀.shown, sum := K₀.sum }
/-- The step draws nothing, leaves the nonces, the Answers and the sums alone, and gives a value that meets `P`. -/
def Frame (P : α → Prop) (m : StateT (Mid G) (On G) α) : Prop :=
  ∀ K, ∃ v K₁, P v ∧ ∀ K₀, fixed g (m.run (put K K₀)) = .pure (v, put K₁ K₀)
variable {g} {P : α → Prop} {P' : β → Prop}
theorem Frame.pure {a : α} (h : P a) : Frame g P (pure a) := fun K => ⟨a, K, h, fun _ => rfl⟩
theorem Frame.bind {m : StateT (Mid G) (On G) α} {f : α → StateT (Mid G) (On G) β} (h : Frame g P m)
    (h' : ∀ v, P v → Frame g P' (f v)) : Frame g P' (m >>= f) := fun K => by
  obtain ⟨v, K₁, p, e⟩ := h K
  obtain ⟨v', K₂, p', e'⟩ := h' v p K₁
  exact ⟨v', K₂, p', fun K₀ => by rw [st_bind, fixed_bind, e, PMF.pure_bind]; exact e' K₀⟩
theorem Frame.each {n : ℕ} {f : Fin n → StateT (Mid G) (On G) α} (h : ∀ i, Frame g (fun _ => True) (f i)) :
    Frame g (fun _ => True) (each n f) := by
  induction n with
  | zero => exact .pure trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => .pure trivial
theorem noDraw_onCom (cells) (x : Label G) (sd : Seed) : NoDraw (onCom cells x sd) := by
  unfold onCom; cases cells (x, sd)
  exacts [fun _ _ => trivial, trivial]
theorem frame_look (x : Label G) (sd : Seed) : Frame g (fun _ => True) (look x sd) := fun K =>
  let v := eval g (onCom K.cells x sd)
  ⟨v, { K with seen := (x, v.1) :: K.seen, lost := K.lost ∨ K.shut x = some v.1 ∨ ∃ e ∈ K.known x, e.1 = v.1 ∧ e.2 ≠ v.2 }, trivial,
    fun K₀ => (fixed_map ..).trans (by rw [fixed_eval g (noDraw_onCom ..), PMF.pure_map]; rfl)⟩
theorem frame_hash (y : Bytes) : Frame g (· = g (.inl (.inl y))) (fun K => (·, K) <$> onH y) := fun K => ⟨_, K, rfl, fun _ => rfl⟩
/-- The challenge that goes with `c~` at the table `g`. -/
def ball (g : (z : Pt G) → Pt.Ans z) (ct : Bytes) : Challenge := sampleInBall (g (.inl (.inl ct)))
theorem frame_looked (A : Mat) (b : Shape G) (rq : Request G) (sd : Party G → Seed) :
    Frame g (fun o => ∀ x ∈ o, x.2 = ball g x.1) (looked A b rq sd) := by
  refine Frame.bind (P := fun _ => True) (Frame.each fun j => ?_) fun got _ => ?_
  · split_ifs
    exacts [frame_look _ _, .pure trivial]
  · split_ifs
    · rw [← bind_pure_comp]
      refine Frame.bind (P := fun x => x.2 = ball g x.1) ((frame_hash _).bind fun _ _ => (frame_hash _).bind fun o e => .pure ?_)
        fun x e => .pure fun y m => ?_
      · dsimp only [ball]; rw [e]
      · cases m; exact e
    · exact .pure fun _ m => nomatch m
end HelpedWhiteout.Sessions.Total
