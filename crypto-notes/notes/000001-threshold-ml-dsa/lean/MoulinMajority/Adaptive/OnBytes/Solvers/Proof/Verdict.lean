import MoulinMajority.Adaptive.OnBytes.Solvers.Statement
import MoulinMajority.Adaptive.OnBytes.Proof.SolverCalls
import MoulinMajority.Proof.UniformRelay.Shape
import MoulinMajority.Proof.UniformRelay.Twin
/-! # The solver does not read the verdict, and asks for at most r challenges -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Solvers
open Classical Function Shared.Games Common Moulin.Proof
open Quantum (Same)
open Common.Hop (tools)
open MoulinMajority.UniformRelay (same_run same_then)
open MoulinMajority.UniformRelay.Early (kept low kept_hit kept_miss)
open MoulinMajority.Linking.Fairly (Mon Obeys obeys_run idle obeys_idle)
open MoulinMajority.Adaptive.OnBytes.Linking.Solver (tally of_tally obeys_ite)
variable {G : Setup} {α β γ I Q I' Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
/-- A layer whose last step does not read the output. -/
theorem run_blind (L : Layer I R α I' R' β) (a : α) (h : ∀ b s, L.last b s = L.last a s) (B : I → Prog Q R α) :
    L.run (fun i => (fun _ => a) <$> B i) = L.run B := by
  funext i
  simp only [Layer.run, serve_map, bind_map_left, h _ _]
theorem aside_map (ν : (z : Z) → PMF (V z)) (f : β → γ) (p : Prog (Q ⊕ Z) (Two R V) β) : aside ν (f <$> p) = f <$> aside ν p := by
  simp only [aside, serve_map, Functor.map_map]
/-- A layer whose last step hands the output on. -/
theorem run_map (L : Layer I R α I' R' α) (h : ∀ b s, L.last b s = pure b) (f : α → α) (B : I → Prog Q R α) (i) :
    L.run (fun i => f <$> B i) i = f <$> L.run B i := by
  simp only [Layer.run, ← aside_map, serve_map, bind_map_left, h, _root_.map_bind, map_pure]
theorem kept_quiet (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (c : γ) : ∀ T : Tab V,
    Same (kept (RM := R) ν ((low q).bind fun _ => .ret c) T) (.ret c) := by
  induction q with
  | ret b => exact fun _ => .refl _
  | draw p f ih => exact fun T => Same.drop _ fun b _ => ih b T
  | ask z f ih =>
    intro T
    cases e : T z with
    | some v => exact (Same.of_eq (kept_hit e _)).trans (ih v T)
    | none => exact (Same.of_eq (kept_miss e _)).trans (Same.drop _ fun v _ => ih v _)
theorem kept_bind (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) β) {F F' : β → Prog (Q ⊕ Z) (Two R V) γ}
    (h : ∀ a T, Same (kept ν (F a) T) (kept ν (F' a) T)) (T : Tab V) : Same (kept ν (p.bind F) T) (kept ν (p.bind F') T) := by
  unfold kept
  rw [Law.serve_bind, Law.serve_bind]
  have e (F : β → Prog (Q ⊕ Z) (Two R V) γ) : Prod.fst <$> ((p.serve (keeps ν) T).bind fun r => (F r.1).serve (keeps ν) r.2) =
      p.serve (keeps ν) T >>= fun r => kept ν (F r.1) r.2 := _root_.map_bind ..
  rw [e, e]
  exact same_then (.refl _) fun r => h r.1 r.2
theorem core_mute (last : α → Stand G → Box.X Bool) (B) (pk) : Same ((fun _ => false) <$> (core last).run B pk) ((core (mute (α := α))).run B pk) := by
  rw [Layer.run, ← aside_map, _root_.map_bind]
  refine kept_bind Box.Ora.law (.ret (pk, Stand.init)) (fun y T => ?_) _
  rw [_root_.map_bind]
  exact kept_bind Box.Ora.law _ (fun r T => kept_quiet Box.Ora.law (last r.1 r.2) false T) T
theorem solver_same (k : Kit G) (last : α → Stand G → Box.X Bool) (A : ByteAdversary G α) (p) (y) :
    Same ((toKem k p).run ((safe k false).run ((above k last).run A)) y) ((toKem k p).run ((safe k false).run ((above k mute).run A)) y) := by
  rw [← run_blind (toKem k p) false (fun _ _ => rfl) ((safe k false).run ((above k last).run A))]
  refine same_run _ (fun pk => ?_) y
  rw [← run_map (safe k false) (fun _ _ => rfl)]
  refine same_run _ (fun pk => ?_) pk
  simp only [above, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
  exact core_mute last _ pk
theorem chance_same (Γ : Game I R α) {D D' : I → Prog Q R α} (h : ∀ i, Same (D i) (D' i)) : Γ.chance D = Γ.chance D' := by
  unfold Game.chance Common.odds
  rw [(same_run Γ h ()).fixed_eq]
theorem verdictUnread : VerdictUnread := fun G k α last A p => by
  unfold advantageAt ManyKeys.cca
  rw [chance_same _ (solver_same k last A p), chance_same (ManyKeys.game k.K Unit k.r false) (solver_same k last A p)]

/-- The encapsulations of the pair p so far. -/
def used (p : Party G × Party G) (s : Ring G) : ℕ := s.made.countP fun c => c.sender = p.1 ∧ c.host = p.2
theorem challenge_step (k : Kit G) (p : Party G × Party G) (x : RingCall G) (s : (toKem k p).σ) (c : ℕ) (j : k.r ≤ c + used p s.1) :
    Obeys ((tally (R := ManyKeys.Ask.Reply) (· matches .enc _)).side _) c ((toKem k p).host x s) fun r c' => True ∧ k.r ≤ c' + used p r.2.1 := by
  obtain ⟨s, y, l, stop⟩ := s
  refine obeys_ite (V := fun _ : PairPoint => Stream) ⟨trivial, j⟩ ?_
  refine Obeys.bind (f := fun _ => pure _) (Obeys.serve (w := (tally (R := ManyKeys.Ask.Reply) (· matches .enc _)).side fun _ : PairPoint => Stream)
    (m := c) (fun a b _ => a = b) ?_ (P := fun r c' => k.r ≤ c' + used p r.2) ?_ rfl) fun r c' ⟨_, u, e⟩ => ⟨trivial, e ▸ u⟩
  · rintro (z | z) t a _ rfl u
    exacts [⟨u, fun _ _ => ⟨trivial, rfl⟩⟩, ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩]
  have more (z : Capsule G) : used p s ≤ used p { s with made := s.made ++ [z] } := by simp [used, List.countP_append]
  cases x with
  | ask | mine => exact ⟨trivial, fun _ _ => j⟩
  | fall => exact j
  | enc g h coins =>
    simp only [Ring.step]
    split_ifs with may e e'
    · cases e
      have lt : used (g, h) s < k.r := may.2.2.2.2
      refine ⟨show 1 ≤ c by change k.r ≤ c + used (g, h) s at j; omega, fun _ _ => ?_⟩
      change k.r ≤ c + used (g, h) s at j
      show k.r ≤ c - 1 + used (g, h) _
      simp only [used, List.countP_append, List.countP_singleton, and_self, decide_true, if_true] at *
      omega
    all_goals first | exact j | (cases coins; exacts [fun _ _ => j.trans (Nat.add_le_add_left (more _) _), j.trans (Nat.add_le_add_left (more _) _)])
  | theirs h ct z =>
    simp only [Ring.step]
    split
    · exact ⟨trivial, fun _ _ => j⟩
    · split_ifs
      · exact ⟨Nat.zero_le _, fun _ _ => ⟨trivial, fun _ _ => j⟩⟩
      · exact ⟨trivial, fun _ _ => j⟩
theorem challenges (k : Kit G) (p) (B : Linking.RingCaller G) (y) : Law.Calls (· matches .enc _) ((toKem k p).run B y) k.r :=
  of_tally (obeys_run (w := idle _) (m := ()) (toKem k p) (fun _ c s => k.r ≤ c + used p s.1) (fun _ _ => Nat.le_add_right ..)
    (fun x s _ c j _ => challenge_step k p x s c j) (fun _ _ _ => trivial) (fun _ => obeys_idle _) (i := y))
end MoulinMajority.Adaptive.OnBytes.Solvers
