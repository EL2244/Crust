import Common.Hops.Proof.LawVia
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
open Common.Hop
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {Q β γ : Type} {R : Q → Type}

theorem drawless_bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Drawless p) (u : ∀ a, Drawless (f a)) : Drawless (p >>= f) := by
  show Drawless (p.bind f)
  induction p with
  | ret a => exact u a
  | draw q g ih => exact h.elim
  | ask x g ih => exact fun r => ih r (h r)
theorem drawless_map {p : Prog Q R β} (f : β → γ) (h : Drawless p) : Drawless (f <$> p) := drawless_bind h fun _ => trivial
theorem drawless_mapM {ι : Type} {f : ι → Prog Q R β} (h : ∀ i, Drawless (f i)) (l : List ι) : Drawless (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact drawless_bind (h a) fun _ => drawless_bind ih fun _ => trivial
theorem fixed_one (g : (z : Q) → R z) {p : Prog Q R β} (h : Drawless p) : ∃ b, fixed g p = PMF.pure b := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw q f ih => exact h.elim
  | ask x f ih => exact ih _ (h _)
theorem fixed_true (g : (z : Q) → R z) {p : Prog Q R Bool} (h : Drawless p) (t : true ∈ (fixed g p).support) : fixed g p = pure true := by
  obtain ⟨b, e⟩ := fixed_one g h
  rw [e] at t ⊢
  rw [← (PMF.mem_support_pure_iff _ _).1 t]; rfl

theorem drawless_verdict (b : Bool) (w : Win) (s : State G) : Drawless (adversaryWins b w s) := by
  rcases w with ⟨no, m, σ⟩ | ⟨no, x⟩ | ⟨no, x⟩ | ⟨no, x⟩ <;> dsimp only [adversaryWins]
  · cases s.stored[no]?
    exacts [trivial, fun _ _ _ _ _ _ _ => trivial]
  · cases s.stored[no]?
    exacts [trivial, fun _ => trivial]
  all_goals trivial
theorem drawless_unapproved (o : LayerOutput G (ℕ × Bytes × Sig)) (s : State G) : Drawless (unapproved o s) := by
  unfold unapproved
  cases s.stored[o.1.1]?
  exacts [trivial, fun _ _ _ _ _ => trivial]
theorem drawless_wins (u : Bool × Win) (d : Hosts G) (s : State G) (a : Aim) : Drawless (outputWins u d s a) := by
  rcases a with w | ⟨no, r, σ⟩ | ⟨no, r, f⟩
  · cases w
    · exact drawless_bind (drawless_map _ (drawless_verdict ..)) fun _ => drawless_map _ (drawless_unapproved ..)
    exacts [drawless_verdict false (.key ..) s, drawless_verdict false (.shareModP ..) s, drawless_verdict false (.shareModQ ..) s]
  all_goals trivial
theorem drawless_broken (s : State G) : Drawless (inconsistent () s) :=
  by unfold inconsistent; exact drawless_bind (drawless_mapM (fun x => by exact fun _ => trivial) _) fun _ => trivial
theorem drawless_told (bad : RunSummary G → Prop) (o : LayerOutput G (End G)) (s : State G) : Drawless (told bad o s) := by
  unfold told; cases o.1.2.1 <;> trivial
theorem lost_eq (level : ℕ) (o : LayerOutput G (End G)) (s : State G) : lost level o s = told (BlameFails level) o s >>= fun n =>
    outputWins o.2.1 o.2.2 s o.1.1 >>= fun w => inconsistent () s >>= fun b =>
      pure (w || b || decide (SharesMisfiled o.2.2 s ∨ RunUnapproved o.2.2 s) || n) := rfl
theorem drawless_lost (level : ℕ) (o : LayerOutput G (End G)) (s : State G) : Drawless (lost level o s) :=
  drawless_bind (drawless_told ..) fun _ => drawless_bind (drawless_wins ..) fun _ => drawless_bind (drawless_broken s) fun _ => trivial

variable (g : (z : Ora) → z.Ans) (o : LayerOutput G (End G)) (s : State G)
theorem lost_iff (level : ℕ) : true ∈ (fixed g (lost level o s)).support ↔ true ∈ (fixed g (outputWins o.2.1 o.2.2 s o.1.1)).support ∨
    true ∈ (fixed g (inconsistent () s)).support ∨ (SharesMisfiled o.2.2 s ∨ RunUnapproved o.2.2 s) ∨
      true ∈ (fixed g (told (BlameFails level) o s)).support := by
  obtain ⟨n, e₁⟩ := fixed_one g (drawless_told (BlameFails level) o s)
  obtain ⟨w, e₂⟩ := fixed_one g (drawless_wins o.2.1 o.2.2 s o.1.1)
  obtain ⟨b, e₃⟩ := fixed_one g (drawless_broken s)
  rw [lost_eq, fixed_bind, e₁, PMF.pure_bind, fixed_bind, e₂, PMF.pure_bind, fixed_bind, e₃, PMF.pure_bind]
  show true ∈ (PMF.pure _).support ↔ _
  simp only [PMF.mem_support_pure_iff, eq_comm (a := true), Bool.or_eq_true, decide_eq_true_eq, or_assoc]
theorem told_iff (bad : RunSummary G → Prop) : true ∈ (fixed g (told bad o s)).support ↔ ∃ y ∈ o.1.2.1, bad y.1 ∧ ∀ a ∈ s.runs,
    List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports := by
  unfold told
  cases o.1.2.1 with
  | none => exact ⟨fun t => absurd ((PMF.mem_support_pure_iff _ _).1 t) (by decide), fun ⟨_, t, _⟩ => nomatch t⟩
  | some y => exact ⟨fun t => ⟨y, rfl, of_decide_eq_true ((PMF.mem_support_pure_iff _ _).1 t).symm⟩,
      fun ⟨_, t, u⟩ => by cases t; exact (PMF.mem_support_pure_iff _ _).2 (decide_eq_true u).symm⟩
theorem told_or {bad b₁ b₂ : RunSummary G → Prop} (h : ∀ y, bad y → b₁ y ∨ b₂ y) (t : true ∈ (fixed g (told bad o s)).support) :
    true ∈ (fixed g (told b₁ o s)).support ∨ true ∈ (fixed g (told b₂ o s)).support := by
  simp only [told_iff] at t ⊢
  obtain ⟨y, m, b, u⟩ := t
  exact (h _ b).imp (fun c => ⟨y, m, c, u⟩) fun c => ⟨y, m, c, u⟩
theorem told_zero : true ∉ (fixed g (told (BlameFails 0) o s)).support := by
  rw [told_iff]
  rintro ⟨⟨⟨key, p, l, missed⟩, _⟩, -, ⟨h, -⟩ | ⟨h, -⟩, -⟩ <;> omega
theorem lost_split (level : ℕ) (t : true ∈ (fixed g (lost level o s)).support) :
    true ∈ (fixed g (lost 0 o s)).support ∨ true ∈ (fixed g (told (BlameFails level) o s)).support := by
  rw [lost_iff] at t ⊢
  tauto
theorem told_split (level : ℕ) (t : true ∈ (fixed g (told (BlameFails level) o s)).support) :
    true ∈ (fixed g (told (BlameFails 1) o s)).support ∨ true ∈ (fixed g (told (fun y => ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) o s)).support :=
  told_or g o s (fun ⟨_, _, _, _⟩ h => h.imp (fun c => .inl ⟨le_rfl, c.2⟩) fun c => c.2) t
end MoulinMajority.WithoutKeyFile.OnBytes
