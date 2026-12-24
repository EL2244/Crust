import Graupel.Flat.Proof.Mirror.Move
import Graupel.Proof.OffsetsAlg
import Common.Tools.Mean
/-! # Flat Graupel: the ideal game gives no more than the acts on shares over real commitments -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val avg_le_avg raise)
open Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure avg_map avg_bind')
open Graupel.Proof.Up (avg_under first_under first_on fix_comp)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

/-! ## The sharing -/
variable (T C) in
def points : Offsets.Setting ZQ Unit 128 := ⟨fun i => (i.val + 1 : ℕ), fun _ => T, fun _ => T, fun _ => C, .pure ()⟩
theorem points_fit (few : #C < T) : (points T C).Fits := Offsets.meets _ _ (fun _ => rfl) (fun _ => le_rfl) fun _ => few
theorem away_eq (j : Party) : (points T C).ell 0 j = away C j := Offsets.Setting.ell_eq ..
theorem away_zero (few : #C < T) {j : Party} (m : j ∈ C) : away C j = 0 := 
  (away_eq (T := T) j).symm.trans ((points_fit few).ell_corrupt m)
/-- Shares of x have the distribution of a sharing of 0 plus multiples of x that vanish at the corrupt parties. -/
theorem avg_shares (few : #C < T) (x : RQ) (X : (Party → RQ) → ℝ≥0∞) :
    avg (zeroShares T) (fun z => X fun i => x + z i) = avg (zeroShares T) fun z => X fun i => away C i • x + z i := by
  let c (k : Fin (T - 1)) : RQ := ((points T C).away 0).coeff (k.val + 1) • x
  rw [zeroShares, avg_map, avg_map, ← unif_map_equiv (Equiv.addRight c), avg_map, unif_map_equiv (Equiv.addRight c)]
  refine congrArg _ (funext fun a => congrArg X (funext fun i => ?_))
  exact ((points_fit few).share_add x a i).trans (by rw [zero_add, add_comm, away_eq]; rfl)

/-! ## The first step -/
theorem keyGen_via {Q : Type} {R : Q → Type} (up : (z : Fixed) → Prog Q R z.Ans) (name) :
    keyGen up name = (keyGen call name).via up := by
  simp only [keyGen, expand, via_bind, via_call, via_sample, via_map, via_pure]
variable (F) in
/-- The keys and the table at the tables g. -/
def keysAt (g : Tables) : PMF (Keys × Table) := fixed (fun z : Fixed => g (.inl (.inl (.inr z)))) (keyGen call F.name)
variable (g : Tables)
theorem left_first (X) : avg (leftGame F T N C g).first X = avg (keysAt F g) fun κ => avg (zeroShares T) fun z =>
    avg (unif (Party × Party → Key)) fun K => let b := begin F T N C κ.2 (dealt F T N κ.2 (fun i => ringElement κ.1.ok + z i) K)
      X (b.1, b.2, κ.1, []) := by
  refine (congrArg (avg · X) ((Ground.fixed_raise ..).trans ((Hop.fixed_map ..).trans
    (congrArg _ (Ground.fixed_ora ..))))).trans ((avg_map ..).trans ?_)
  have e : fixed (fun z : Oracle => g (.inl z)) (keyGen (fun z => call (Sum.inl (Sum.inr z))) F.name) = keysAt F g := by
    rw [keyGen_via, keysAt]
    generalize keyGen call F.name = p
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask z k ih => exact ih _
  refine (congrArg (avg · _) ((Hop.fixed_bind ..).trans (congrArg (PMF.bind · _) e))).trans
    ((avg_bind' ..).trans (congrArg _ (funext fun κ => ?_)))
  exact (avg_bind' ..).trans (congrArg _ (funext fun a => (avg_bind' ..).trans (congrArg _ (funext fun K => avg_pure ..))))
theorem right_first (Y) : avg (rightGame F T N C g).first Y = avg (keysAt F g) fun κ => avg (zeroShares T) fun z =>
    avg (unif (Party × Party → Key)) fun K => let b := begin F T N C κ.2 (dealt F T N κ.2 z K)
      Y (b.1, (b.2, 0), under F T C g ⟨κ.1, κ.2, z⟩ [] [] fun _ => .new) := by
  refine (first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_)))
  refine (val_map ..).trans ((val_bind ..).trans ((congrArg (val _ _ · _) (keyGen_via ..)).trans
    ((val_via (H := base g) (fun z => gives_top (.inr z)) ..).trans (congrArg _ (funext fun κ => ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun z => (val_pure ..).trans ?_)))
  exact (val_map ..).trans (val_sample ..)
theorem rel_first (G : Ground F T N C) : G.Rel ⟨G.d.table, C.toList.map .corrupt⟩ (dealt F T N G.d.table (G.d.share C) G.K) 0 []
    (fun _ => .new) fun _ => 0 := by
  refine ⟨rfl, fun i => ?_, fun i r x o n m => ?_, fun _ _ _ _ ⟨_, _, m⟩ => ?_, fun _ _ _ ⟨_, _, _, m, _⟩ => ?_, fun _ _ => rfl,
    fun i _ => ⟨rfl, fun _ => trivial, nofun⟩, nofun⟩
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a,
      fun m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩⟩
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
/-- At each family of tables, the ideal game gives no more than the game below. -/
theorem worth_le (few : #C < T) (A) : (leftGame F T N C g).worth A ≤ (rightGame F T N C g).worth A := by
  refine Up.Fix.le _ _ (fun a b => ∃ d K w s num l cl u o, let G : Ground F T N C := ⟨g, d, K⟩
    G.Rel w s num cl u o ∧ a = G.leftState w s l ∧ b = G.rightState w s num l cl u) (fun _ => False)
    (fun _ _ => False.elim) (fun _ _ => False.elim) (fun X Y h _ => ?_) ?_ ?_ A
  · rw [left_first, right_first]
    refine avg_le_avg fun κ _ => (avg_shares few (ringElement κ.1.ok) fun share => avg (unif (Party × Party → Key)) fun K =>
      let b := begin F T N C κ.2 (dealt F T N κ.2 share K); X (b.1, b.2, κ.1, [])).trans_le
      (avg_le_avg fun z _ => avg_le_avg fun K _ => ?_)
    have e : (begin F T N C κ.2 (dealt F T N κ.2 (fun i => away C i • ringElement κ.1.ok + z i) K)).1 =
        (begin F T N C κ.2 (dealt F T N κ.2 z K)).1 := congrArg (κ.2, ·) (funext fun i => by
      split_ifs with m
      exacts [congrArg (fun x : RQ => some (dealt F T N κ.2 (fun _ => x) K i)) 
        ((congrArg (· • ringElement κ.1.ok + z i) (away_zero few m)).trans
          ((congrArg (· + z i) (zero_smul ZQ _)).trans (zero_add _))), rfl])
    dsimp only
    rw [e]
    exact h _ _ _ ⟨⟨κ.1, κ.2, z⟩, K, _, _, 0, [], [], _, _, rel_first ⟨g, ⟨κ.1, κ.2, z⟩, K⟩, rfl, rfl⟩
  · rintro x _ _ X Y ⟨d, K, w, s, num, l, cl, u, o, rel, rfl, rfl⟩ h -
    exact Ground.move_le rel x X Y fun r w s num l cl u o rel => h r _ _ ⟨d, K, w, s, num, l, cl, u, o, rel, rfl, rfl⟩
  · rintro f _ _ ⟨d, K, w, s, num, l, cl, u, o, rel, rfl, rfl⟩
    exact Ground.last_le rel f

/-! ## One family of tables for both games -/
variable (F T C) in
def lowPart : Up.Part ((shares F T C).comp (Commit.real seals)) Cell.dist where
  e := Sum.swap
  m | .inl _, v => v | .inr _, v => v
  inj := Sum.swap_leftInverse.injective
  law | .inl _ => PMF.map_id _ | .inr (.inl _) => PMF.map_id _ | .inr (.inr _) => PMF.map_id _
theorem countable_cell : ∀ c : Cell, Countable c.Ans := by
  rintro (((((z | z) | z) | z) | z) | ⟨_, ⟨_, _, m, _⟩ | ⟨_, _, _ | _, _⟩⟩) <;> (try cases z) <;> infer_instance
end Graupel.Flat.Mirror
namespace Graupel.Flat
open Common Graupel.Proof Graupel.Flat.Mirror
/-- The ideal game gives no more than the parties' steps over the acts on shares. -/
theorem mirrors : Mirrors := fun _ F T N C A _ _ few => by
  have : ∀ z : (ideal F T N C true).Z, Countable ((ideal F T N C true).V z) := countable_cell
  have : IsEmpty (toSteps F T N C).Z := inferInstanceAs (IsEmpty Empty)
  refine le_of_le_of_eq ?_ ((Hop.chance_comp ..).trans (Hop.chance_comp ..))
  refine Up.compare' (Up.Part.self _) ((lowPart F T C).bare (toSteps F T N C)) A A fun g => (worth_le g few A).trans_eq ?_
  refine congrArg (Up.Fix.worth · A) (Eq.symm ((Up.fix_comp ..).trans ?_))
  exact congrArg₂ (fun X h => Up.Fix.under X (toSteps F T N C) h) (Up.fix_comp ..) (funext fun e => e.elim)
end Graupel.Flat
