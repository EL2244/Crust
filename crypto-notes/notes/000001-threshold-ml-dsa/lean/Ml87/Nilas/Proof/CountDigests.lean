import Ml87.Nilas.Statement.Digests
import Ml87.Nilas.Proof.CountSplits
-- A copy of `Nilas.Proof.CountDigests` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Two messages with one digest, in the game with leaks -/
noncomputable section
namespace Nilas.Leak
open Common Common.Hop ShortLived Classical Function Nilas.Plan
open scoped ENNReal
variable (P : Params) (I : SigScheme Bytes fun _ => Out)
abbrev HeldL := ((Rho × Mat) × List (I.PK × I.SK)) × Seen P I
def firstL (n : ℕ) : Code I.PK P.b (((Rho × Mat) × List I.PK) × HeldL P I) :=
  (fun y => (y.1, y.2.1, y.2.2, [])) <$> first P I n
def stepL (x : Call P I) (s : HeldL P I) : Code I.PK P.b (Reply P I x × HeldL P I) :=
  (fun r => (r.1, s.1, r.2)) <$> (host P I s.1.1 x s.2).via (signing P I s.1.2)
def clashGameL (n : ℕ) : Game ((Rho × Mat) × List I.PK) (Reply P I) (Output I) :=
  let r := fun x : Point I.PK P.b => call (R := Two Nothing Point.Ans) (.inr x)
  ⟨HeldL P I, Point I.PK P.b, Point.Ans, Point.law, fun _ => (firstL P I n).via r, fun x s => (stepL P I x s).via r,
    fun out s => (clash P I (s.1.1, out, s.2.1)).via r⟩
variable {P I}
theorem run_playL {β : Type} (n : ℕ) (𝒜 : Adversary P I) (l : (Rho × Mat) × Output I × Seen P I → Code I.PK P.b β) :
    run P I n 𝒜 >>= l = Hop.play (firstL P I n) (stepL P I) (fun out s => l (s.1.1, out, s.2)) 𝒜 := by
  unfold run Hop.play firstL first
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, _root_.map_bind, map_pure]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  have e := serve_const (fun (c : (Rho × Mat) × List (I.PK × I.SK)) x g => (host P I c.1 x g).via (signing P I c.2))
    (a, List.ofFn ks) (𝒜 (a, (List.ofFn ks).map (·.1))) (⟨List.ofFn ks, [], fun _ => none, 0, []⟩, [])
  rw [Hop.via_serve]
  have e' : Prog.serve (stepL P I) (𝒜 (a, (List.ofFn ks).map (·.1))) ((a, List.ofFn ks), ⟨List.ofFn ks, [], fun _ => none, 0, []⟩, []) =
    _ := e
  rw [e']
  exact (Law.map_bind (fun r : Output I × Seen P I => (r.1, (a, List.ofFn ks), r.2)) _
    fun r : Output I × HeldL P I => l (r.2.1.1, r.1, r.2.2)).symm
theorem stepL_inl (x : Move P I) (s : HeldL P I) :
    stepL P I (.inl x) s = (fun r => (r.1, s.1, r.2.2, s.2.2)) <$> Plan.step P I x (s.1, s.2.1) := by
  simp only [stepL, host, Plan.step, Common.via_map, Functor.map_map]
theorem stepL_costs {qI : ℕ} (hI : Bounded I qI) {x : Call P I} (hx : ¬ x.isOracle) (s : HeldL P I) :
    (stepL P I x s).Calls (fun _ => true) (cost P.T 1 1 1 + 1 * qI) ∧
      Leaves (fun y => y.2.2.1.log.length ≤ s.2.1.log.length + 1) (stepL P I x s) := by
  rcases x with x | ℓ
  · have hx' : ¬ x.isOracle := hx
    rw [stepL_inl]
    exact ⟨(calls_step (Marks.all fun _ => true) hI hx' _).map,
      Leaves.map _ (leaves_imp (log_step x (s.1, s.2.1)) fun y h => by simpa [hx'] using h)⟩
  · exact ⟨trivial, Nat.le_succ _⟩
theorem clash_leL {n qS U w qI N : ℕ} {𝒜 : Adversary P I} (hI : Bounded I qI) (hA : Moves P I 𝒜 qS U w) {v : Gains}
    (hv : v.Bounds Call.isOracle 𝒜) (hN : own P n qS w qI ≤ N) : (clashGameL P I n).chance 𝒜 ≤ v.collide 1 N (1 / 2 ^ 512) := by
  obtain ⟨same, rest⟩ := Rule.collides plays fixes splits _ _ _ _ (clashGameL P I n) Call.isOracle isH 𝒜
  have m := Marks.all (IK := I.PK) (b := P.b) fun _ => true
  refine le_trans ?_ (((rest v 1 N (fun x s hx => ?_) hv).1 _ head _ (by positivity) fun z z' y' hz _ _ => ?_).1 fun i => ?_)
  · rw [← same]
    refine on_le (V := Point.Ans) Point.law (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h y.1 y.2 _ rfl)
      (fun g x s t F F' e h => e ▸ avg_le_avg fun y _ => h y.1 y.2 _ rfl) (fun g out s t e => ?_) 𝒜
    subst e
    have e : raise ((clashGameL P I n).last out s.1) = clash P I (s.1.1.1, out, s.1.2.1) := raise_lower _
    rw [e]
    exact logged_last g _ s.2 (fun _ h => @of_decide_eq_true _ (propDecidable _) h) fun _ h => @decide_eq_true _ (propDecidable _) h
  · rcases x with x | ℓ
    · cases x with
      | point x => exact ⟨call (R := Two Nothing Point.Ans) (.inr x), rfl, fun k => weigh_side x le_rfl⟩
      | _ => cases hx
    · cases hx
  · cases z <;> cases hz
    exact head_mass _
  · have via {γ : Type} {c} {p : Code I.PK P.b γ} {k : ℕ} (h : p.Calls (fun _ => true) k) :
        Law.Calls c (p.via fun x : Point I.PK P.b => call (R := Two Nothing Point.Ans) (.inr x)) k := by
      simpa using Hop.calls_via (k := 1) h.law fun x => by simpa using calls_one _
    refine Hop.Pass.spends_up (Hop.spends_of (via (calls_first m hI n).map)
      (Plan.leaves_via (E := fun y : _ × HeldL P I => y.2.2.1.log = []) (Leaves.map _ (log_first n)) _)) ?_ fun y j j' e e' =>
      Hop.Pass.mine_mono (mine_of (L := clashGameL P I n) (fun s : HeldL P I => s.2.1.log.length) (·.sigs.length ≤ w)
        (w₀ := cost P.T 1 1 1 + 1 * qI) (w₁ := 2 + P.T * qI + w * 7 + (qS + 1) * 2) (N := qS) (fun x s hx => ?_)
        (fun out s _ h' => via ?_) (hA y.1).2.2 (hA y.1).1.law (by simp [e])) ?_
    · refine le_trans ?_ hN
      unfold own; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI), Nat.zero_le (qS * qI)]
    · exact Hop.spends_of (via (stepL_costs hI hx s).1) (Plan.leaves_via (stepL_costs hI hx s).2 _)
    · exact Prog.Calls.bind_le (calls_certVouch m ..) (fun _ => Prog.Calls.bind (b := 0) (calls_apart m ..) fun _ => trivial)
        (by dsimp only at h' ⊢; omega)
    · have : n * (1 * qI) + ((cost P.T 1 1 1 + 1 * qI) * qS + (2 + P.T * qI + w * 7 + (qS + 1) * 2)) ≤ own P n qS w qI := by
        unfold own cost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI)]
      omega
end Nilas.Leak

namespace Nilas.Count
open Common Common.Hop Classical Plan
theorem clash_le {P : Params} {I : SigScheme Bytes fun _ => Out} {n qS U w qI N : ℕ} {𝒜 : Leak.Adversary P I} {v : Gains}
    (hI : Bounded I qI) (hA : Leak.Moves P I 𝒜 qS U w) (hv : v.Bounds Leak.Call.isOracle 𝒜) (hN : own P n qS w qI ≤ N) :
    clashChance P I n 𝒜 ≤ v.collide 1 N (1 / 2 ^ 512) := by
  refine le_of_eq_of_le ?_ (Leak.clash_leL (n := n) hI hA hv hN)
  have e : (Leak.clashGameL P I n).chance 𝒜 =
      (lazy Point.law (Leak.run P I n 𝒜 >>= fun x => clash P I (Leak.bare x)) (fun _ => none) true).toReal := by
    rw [Leak.run_playL]; exact chance_on ..
  rw [e, clashChance, ← lazy_decide]
  refine congrArg (fun p => (lazy Point.law p (fun _ => none) true).toReal) ?_
  have k (x) : clash P I (Leak.bare x) = (fun e : Prop => decide e) <$> clashes P I x.1 x.2.1 x.2.2 := by
    simp only [clashes, clash, certVouch, apart, _root_.map_bind, map_pure, LawfulMonad.bind_assoc, pure_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg pure (decide_eq_decide.2 not_not))))
  simp only [k, Late.gameOf, Leak.run, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
theorem digests_all : Digests := fun _ _ _ _ _ _ _ _ _ hI hA hv => clash_le hI hA hv.1 le_rfl
end Nilas.Count
