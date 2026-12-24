import Rime.BoundSessions.Proof.Bound.Bound
import Rime.BoundSessions.Proof.ExpandA.Plan
import Rime.BoundSessions.Proof.HashBytes.Join
import Rime.Proof.ExpandA.Join
open Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Notion)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit chance_nonneg mark pass pos_under)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (Few Sizes)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply Ask.isOra Exact Hides' hidden hidden_of narrow)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
structure Steps : Prop where
  (top : Layers) (bytes : Whole.Steps) (hides : Hides') (exact : Exact) (plants : Plants) (slots : Slotting) (pass : Passing)
  (turn : Commutes)
variable (H : Steps) {G : Setting} {T : Signer G} {w : ℕ} {C' : PieceSet G} {ld : Party G} (f : Keygen.Fit T C' ld w)
  {rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ}
  (h : ∀ (weak : Bool) B v N, Pos v → v.Bounds Dealt.Call.isOra B → Sends Dealt.Call.isOra B N →
    (dealtGame T (if weak then .weak else .released) C').chance B ≤ rest weak B v N)
  {E : Notion G} {more : Gains → ℕ → ℝ} (four : ∀ B (u : Gains) N, u.Bounds Call.isOra B → Sends Call.isOra B N →
    (Recorded.game T E).chance B ≤ (BoundSessions.game T .released).chance B + more u N)
include H f h in
theorem whole_le (c : Win) (A : Attacker T) {v : Gains} {N} (p : Pos v) (b : v.Bounds mark A) (n : Sends mark A N) :
    (BoundSessions.game T c).chance ((toMat T).run A) ≤ whole T w C' ld rest c A v N := by
  obtain ⟨b₀, n₀⟩ := H.pass.1 _ _ _ _ Call.isOra Plain (.ora <| .a ·) (fun _ A => A) A v N (fun _ => rfl) b n
  have p₀ := pos_under p (· + 1) 0
  refine (H.top.key G T c C' ld w _ _ N f p₀ b₀ n₀).trans (H.top.grows G T c C' ld w _ _ N _ _ p₀ fun r _ => ?_)
  obtain ⟨b', n'⟩ := (H.pass.2 G T).2 C' ld w r A v N f b n
  have k (weak : Bool) := h weak _ _ _ (pos_under p _ _) b' n'
  change (dealtGame T c C').chance ((toDealt T C' ld r).run _) ≤ _
  rw [H.plants G T c C' ld r A f.count]
  cases c with
  | weak => simpa using k true
  | released => simpa using k false
  | strong => exact (H.top.two G T C' _).trans (add_le_add (by simpa using k false) (by simp))
include H f h four in
theorem under (A : Attacker T) {v : Gains} {N} (p : Pos v) (b : v.Bounds mark A) (n : Sends mark A N) :
    Under w E (whole T w C' ld rest) more A v N := by
  obtain ⟨b₀, n₀⟩ := H.pass.1 _ _ _ _ Call.isOra Plain (.ora <| .a ·) (fun _ A => A) A v N (fun _ => rfl) b n
  have k (l) (e : Whole.Ending l) {x} (hx : (Whole.typed l).chance ((toMat T).run A) ≤ x) :
      (game l).chance A ≤ hidden v (30 * calls G w N) x := by
    obtain ⟨σ, s⟩ := (H.slots G T C' ld w l f e).1
    exact hidden_of (chance_nonneg _ _) (H.hides _ _ _ _ _ _ _ _ _ _ _ _ A s v N b n)
      ((H.exact _ _ _ _ _ _ _ _ _ _ _ _ A s).trans_le hx)
  exact ⟨fun c => k _ (.inl ⟨c, rfl⟩) (whole_le H f h c A p b n),
    k _ (.inr ⟨E, rfl⟩) ((four _ _ N b₀ n₀).trans (add_le_add (whole_le H f h .released A p b n) le_rfl))⟩
include H f h four in
theorem underBoth {C : Whole.Coding T} (s : C.Sound) (z : Whole.Sizes C.w) (cl : Whole.Clean C) (few : Whole.Few T w) (A : Both C)
    {v : Gains} {N} (p : Pos v) (b : v.Bounds (Ask.isOra Whole.Ask.isOra) A) (n : Sends (Ask.isOra Whole.Ask.isOra) A N) :
    UnderBoth C w E (whole T w C' ld rest) more A v N := by
  obtain ⟨b₀, n₀⟩ := H.pass.1 _ _ _ _ Whole.Ask.isOra (Bare C) (.hash <| .a ·) (fun _ A => A) A v N (fun _ => rfl) b n
  obtain ⟨b₁, n₁⟩ := (H.pass.2 G T).1 C A v N b n
  obtain ⟨b₂, n₂⟩ := H.pass.1 _ _ _ _ Call.isOra Plain (.ora <| .a ·) (fun _ A => A) _ v N (fun _ => rfl) b₁ n₁
  have u := Whole.under H.bytes (whole := false) (E := E) (terms := fun c B _ => (BoundSessions.game T c).chance B)
    (tag := fun B _ => (Recorded.game T E).chance B) s z cl f few (pos_under p (· + 1) 0) b₀ n₀ fun _ _ _ _ _ => ⟨fun _ => le_rfl, le_rfl⟩
  simp only [Whole.Under, H.turn G T C A] at u
  have k (l) (e : Whole.Ending l) {x} (hx : (Whole.game C false l).chance
      ((narrow _ Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A).run A) ≤ x) :
      (both C l).chance A ≤ hidden v (30 * calls G w N) x := by
    obtain ⟨σ, s⟩ := (H.slots G T C' ld w l f e).2 C
    exact hidden_of (chance_nonneg _ _) (H.hides _ _ _ _ _ _ _ _ _ _ _ _ A s v N b n)
      ((H.exact _ _ _ _ _ _ _ _ _ _ _ _ A s).trans_le hx)
  exact ⟨fun c => k _ (.inl ⟨c, rfl⟩) ((u.1 c).1.trans (add_le_add (whole_le H f h c _ p b₁ n₁) le_rfl)),
    k _ (.inr ⟨E, rfl⟩) (u.2.trans (add_le_add ((four _ _ N b₂ n₂).trans (add_le_add (whole_le H f h .released _ p b₁ n₁) le_rfl)) le_rfl))⟩
end Rime.BoundSessions.Wide
