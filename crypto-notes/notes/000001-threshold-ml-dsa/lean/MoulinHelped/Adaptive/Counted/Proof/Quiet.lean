import MoulinHelped.Adaptive.Counted.Proof.Plan
import MoulinHelped.Adaptive.Proof.MoreYields
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
import Common.Threshold.Proof.Simulate
/-! # The noise of attempts from number 32 on does not move -/
open Common Moulin MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Adaptive.Code
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped.Adaptive.More
variable {G : Setup} {α γ : Type} {t : Task G} {i : Party G}

theorem Quiet.zero : Quiet 0 := fun _ _ => rfl
theorem Quiet.add {v v' : OutputShares} (h : Quiet v) (h' : Quiet v') : Quiet (v + v') := fun τ l => by
  rw [Pi.add_apply, h τ l, h' τ l, add_zero]
theorem Quiet.single {x : Output} (h : ∀ τ, 32 ≤ τ → x ≠ .noise τ) (y : Vals) : Quiet (Pi.single x y) := fun τ l => by
  simp [(h τ l).symm]

/-- Each result of the steps meets P. -/
abbrev Results (P : γ → Prop) (p : PreCommit G γ) : Prop := Closes (fun _ => True) P p
theorem Results.bind {P : α → Prop} {P' : γ → Prop} {f : α → PreCommit G γ} (hf : ∀ x, P x → Results P' (f x)) :
    ∀ {p : PreCommit G α}, Results P p → Results P' (p >>= f)
  | .done x, h => hf x h | .fail, _ => trivial | .send .., h => fun r l => Results.bind hf (h r l) | .ask x _, _ => x.elim
theorem Results.any : ∀ p : PreCommit G α, Results (fun _ => True) p
  | .done _ => trivial | .fail => trivial | .send _ k => fun r l => Results.any (k r l) | .ask x _ => x.elim
theorem Results.next {P : γ → Prop} {p : PreCommit G α} {f : α → PreCommit G γ} (hf : ∀ x, Results P (f x)) : Results P (p >>= f) :=
  Results.bind (fun x _ => hf x) (Results.any p)
theorem Results.play {P : γ → Prop} : ∀ (h : List (Event G Empty)) {p : PreCommit G γ}, Results P p → Results P (play (fun x _ => x.elim) h p).1
  | .reply r l :: h, .send .., g => Results.play h (g r l)
  | .answer x :: _, _, _ => x.elim
  | [], _, g => by simpa only [Code.play] using g
  | .reply .. :: _, .done _, g => g | .reply .. :: _, .fail, g => g | .reply .. :: _, .ask x _, _ => x.elim
theorem results_openings {P : γ → Prop} (Q : Plan) : ∀ (p : Program Affine γ) n seen a b, Yields P p → Results (fun y => P y.1) (Q.openings t i p n seen a b)
  | .done _, _, _, _, _, h => h
  | .fail, _, _, _, _, _ => trivial
  | .step _ k, _, _, _, _, h => fun _ _ => results_openings Q (k _) _ _ _ _ (h _ (by simp))
section
attribute [local irreducible] Yields
theorem yields_void (K : ℕ) (b : ℕ → ℕ → Affine) : Yields (fun coin => ∀ τ, K ≤ τ → coin τ = none) (noiseAndMasks K b) := by
  unfold noiseAndMasks
  refine (Yields.any _).bind fun p _ => (Yields.any _).bind ?_
  rintro ⟨lt, hot⟩ -
  refine (Yields.any _).bind ?_
  rintro ⟨y, tied⟩ -
  exact yields_pure fun τ l => if_neg (not_lt.2 l)
theorem yields_quiet (ht : t.attempts ≤ 32) (e : ℕ → Affine) (live : ℕ → ℕ) :
    Yields (fun out => ∀ τ, 32 ≤ τ → out.shared (.noise τ) = 0) (t.plan.program e live) := by
  have make := (yields_make t.row (cell true) e).mono fun out h τ (_ : 32 ≤ τ) => funext fun k => h.2 (.noise τ) k (Nat.zero_le k)
  rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> try exact make
  simp only [Task.plan]; unfold batchProgram
  refine Yields.bind (Yields.par (Yields.any _) (yields_void _ _)) ?_
  rintro ⟨⟨shown, nx, u⟩, coin⟩ ⟨-, h⟩
  exact yields_pure fun τ l => by dsimp only at h ⊢; rw [h τ (le_trans ht l)]; rfl
end
theorem results_quiet (ht : t.attempts ≤ 32) : Results (fun κ => ∀ j o, Quiet (κ.out j o)) (t.plan.party t i) := by
  refine .next fun _ => ?_
  split_ifs
  · refine .next fun _ => .next fun ⟨r, _⟩ => .next fun _ => .next fun ⟨ends, l, u⟩ => .next fun _ => .next fun _ => .next fun _ j o τ l => ?_
    funext n; dsimp only; rw [if_neg (by omega)]; rfl
  · refine .next fun _ => .next fun ⟨r, _⟩ => .next fun _ => .bind (fun ⟨out, seen, n⟩ h => .next fun _ => .next fun _ j o τ l => ?_)
      (results_openings _ _ _ _ _ _ (yields_quiet ht _ _))
    funext k; dsimp only at h ⊢; rw [h τ l]; rfl
  · exact .next fun _ => .next fun _ j o τ l => rfl
theorem quiet_out {β : ℕ} {a : PrepRun G} {κ : PrepResult G} {w} (ok : a.transcript.task.Ok) (h : passedBy β a κ w) (j o) : Quiet (κ.out j o) := by
  obtain ⟨_, l, _, _, rfl, -, e, -⟩ := h
  have := (results_quiet (i := a.party) (@Adaptive.tries_le Bad.none _ _ ok)).play l
  rw [show Code.play _ l _ = _ from e] at this
  exact this j o
theorem quiet_opening [Bad] {β : ℕ} {a : PrepRun G} {κ : PrepResult G} {w} (ok : a.transcript.task.Ok) (h : passedBy β a κ w) (z : World G) (n : ℕ)
    (ω : Coins G) : Leaves (fun y => Quiet y.total) (Sim.opening z a κ n ω) := by
  have tot (τ) (l : 32 ≤ τ) : z.secrets a κ (.noise τ) = 0 := by
    rw [World.secrets, if_neg (by simp), secretOf, through, Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply]; cases z.peerRun a.transcript j
    exacts [smul_zero _, (congrArg _ (quiet_out ok h j _ τ l)).trans (smul_zero _)]
  have any {δ : Type} {p : OverIdeal δ} {f : δ → OverIdeal (Moved G)} (H : ∀ x, Leaves (fun y => Quiet y.total) (f x)) :
      Leaves (fun y => Quiet y.total) (p >>= f) := Leaves.bind (Leaves.of_forall (fun _ => trivial) p) fun x _ => H x
  unfold Sim.opening
  dsimp only; split
  · split
    · exact any fun _ => any fun _ => any fun _ => any fun _ => any fun _ τ l => by simp [tot τ l]
    · exact any fun _ τ l => by simp [tot τ l]
    · exact Quiet.zero
  · exact Quiet.zero
theorem leaves_each {Q : Type} {R : Q → Type} {P : α → Prop} : ∀ {n} {f : Fin n → Prog Q R α}, (∀ i, Leaves P (f i)) → Leaves (fun v => ∀ i, P (v i)) (each n f)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => Leaves.bind (h 0) fun _ p => Leaves.bind (leaves_each fun i => h i.succ) fun _ q i => Fin.cases p q i
theorem quiet_step (key : KeyInfo) (a : OnlineRun G) (q) (secret : OutputShares) (x : Step) (M : Mat) : Leaves Quiet (Sim.step key a q secret x M) := by
  have map {δ : Type} {p : OverIdeal δ} {f : δ → OutputShares} (H : ∀ y, Quiet (f y)) : Leaves Quiet (f <$> p) :=
    Leaves.map f (Leaves.of_forall H p)
  have low (τ : Fin 32) (y : Vals) : Quiet (Pi.single (.noise τ) y) := .single (fun _ l e => by cases e; omega) y
  refine Leaves.bind (P := fun v => ∀ τ, Quiet (v τ)) (leaves_each fun τ => ?_) fun v h =>
    sum_induction _ Quiet (fun _ _ => .add) .zero fun τ _ => h τ
  cases x with
  | w A img => dsimp only; split_ifs; exacts [map fun y => by cases y; exacts [.zero, .single (by simp) _], Quiet.zero]
  | testValue c => dsimp only; cases c τ; exacts [Quiet.zero, map fun y => by cases y; exacts [.zero, low τ _]]
  | accept c =>
    dsimp only; cases c τ
    · exact Quiet.zero
    · refine map fun y => ?_
      cases y.join
      · exact .zero
      · refine .add (.single (by simp) _) ?_
        cases List.find? _ (List.range 120); exacts [.zero, low τ _]
  | _ => exact Quiet.zero
end MoulinHelped.Adaptive.Code
