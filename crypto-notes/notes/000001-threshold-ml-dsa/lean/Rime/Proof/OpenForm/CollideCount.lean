import Common.Hops.Proof.PassOwn
import Rime.Proof.OpenForm.CountStep
import Rime.Proof.OpenForm.Join
open Common.Hop
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Shared.Games.Lifted (leaves_any leaves_bind)
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ℓ : Line} {W : World ℓ.n}

def recPts (x : Description (setting ℓ W) × RecoveryData (setting ℓ W)) : N ℓ W (List (Point ℓ W)) := do
  let pid ← call (R := Answer ℓ W) (.inl (.h (.description x.1))); let hp ← call (R := Answer ℓ W) (.inl (.h (.publicValues x.2.publicValues)))
  pure [.inl (.h (.publicValues x.2.publicValues)), .inl (.h (.group pid x.2.view hp))]
def offerPts (l : Wire ℓ W) (f : Seed) : N ℓ W (List (Point ℓ W)) := do
  let lab ← call (R := Answer ℓ W) (.inl (.s (.offer l.g.gid l.i f)))
  let d : Digests ℓ ← each _ fun k => do
    let x ← call (R := Answer ℓ W) (.inl (.s (.ns l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey lab k).1)))
    let y ← call (R := Answer ℓ W) (.inl (.s (.cs l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey lab k).2)))
    pure (x.1, y.1)
  pure (.inl (.s (.offer l.g.gid l.i f)) :: .inl (.s (.handle d)) ::
    List.ofFn (fun k => .inl (.s (.ns l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey lab k).1))) ++
    List.ofFn fun k => .inl (.s (.cs l.g.gid l.i k (seedsAt ℓ W.prf l.a.rootKey lab k).2)))
def linkPts (l : Wire ℓ W) : N ℓ W (List (Point ℓ W)) := do
  let a ← recPts l.origin; let b ← l.drawn.mapM (offerPts l)
  pure (a ++ l.out.map (fun r => .inr (l.g.gid, r)) ++ b.flatten)
def allPts (s : State ℓ W) : N ℓ W (List (Point ℓ W)) := do
  let a ← s.group.toList.mapM fun x => recPts x.1; let b ← s.links.mapM linkPts
  pure (a.flatten ++ b.flatten)
def Equal (r : Seen (Answer ℓ W)) : Prop :=
  ∃ a ∈ r, ∃ b ∈ r, a.1 ≠ b.1 ∧ ∃ d, mark a.1 a.2 = some d ∧ mark b.1 b.2 = some d
def clash (s : State ℓ W) : N ℓ W Bool := allPts s >>= fun l => (fun r => decide (Equal r)) <$> reads l

theorem fix_each (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V β} {v : Fin n → β} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, fix_bind, h, PMF.pure_bind, fix_bind, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fix_reads (g : (z : Z) → V z) (l : List Z) : fixed g (reads l) = .pure (l.map fun z => ⟨z, g z⟩) := by
  induction l with
  | nil => rfl
  | cons z l ih => exact (fix_bind g (reads l) _).trans (by rw [ih, PMF.pure_bind]; rfl)
variable (τ : (z : Point ℓ W) → Answer ℓ W z)
theorem fix_offerPts (l f) : fixed τ (offerPts l f) = .pure (ofOffer τ l f) :=
  (fix_bind τ (each _ _) _).trans (by rw [fix_each τ fun _ => rfl, PMF.pure_bind]; rfl)
theorem fix_linkPts (l) : fixed τ (linkPts l) =
    .pure (ofRec τ l.origin ++ l.out.map (fun r => .inr (l.g.gid, r)) ++ l.drawn.flatMap (ofOffer τ l)) :=
  (fix_bind τ (l.drawn.mapM (offerPts l)) _).trans (by rw [fix_mapM τ (fix_offerPts τ l), PMF.pure_bind]; rfl)
theorem fix_allPts (s) : fixed τ (allPts s) = .pure (named τ s) := by
  rw [allPts, fix_bind, fix_mapM τ (v := fun x => ofRec τ x.1) fun _ => rfl, PMF.pure_bind, fix_bind,
    fix_mapM τ (fix_linkPts τ), PMF.pure_bind]; rfl
theorem fix_clash (s) : fixed τ (clash s) = .pure (decide (Clash τ s)) := by
  rw [clash, fix_bind, fix_allPts, PMF.pure_bind]
  refine (fix_bind τ (reads _) _).trans ?_
  rw [fix_reads, PMF.pure_bind]
  refine congrArg PMF.pure (decide_eq_decide.2 ?_)
  simp only [Equal, Clash, List.mem_map, exists_exists_and_eq_and]

theorem few_after {p : Prog Z V α} {f : α → Prog Z V β} {P : α → Prop} {a b : ℕ} (h : Few p a) (hP : Leaves P p)
    (h' : ∀ x, P x → Few (f x) b) : Few (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (h' x hP).mono (Nat.le_add_left ..)
  | draw q k ih => exact fun x hx => ih x (h x hx) (hP x)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨le_trans h1 (Nat.le_add_right ..), fun r => Few.mono (ih r (h2 r) (hP r)) ?_⟩
    simp only [Bool.toNat_true] at h1 ⊢; omega
theorem few_sum {f : α → Prog Z V β} {w : α → ℕ} (h : ∀ x, Few (f x) (w x)) (l : List α) : Few (l.mapM f) (l.map w).sum := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact few_bind (h x) fun _ => few_bind ih fun _ => few_pure _ 0
theorem leaves_sum {f : α → Prog Z V (List β)} {w : α → ℕ} (h : ∀ x, Leaves (·.length ≤ w x) (f x)) (l : List α) :
    Leaves (·.flatten.length ≤ (l.map w).sum) (l.mapM f) := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.mapM_cons]
    exact leaves_bind (h x) fun a ha => leaves_bind ih fun b hb => show (a ++ b.flatten).length ≤ w x + (l.map w).sum by
      rw [List.length_append]; omega
theorem few_reads (l : List Z) : Few (reads (V := V) l) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨Nat.le_add_left .., fun _ => few_map _ ih⟩
theorem few_recPts (x : Description (setting ℓ W) × RecoveryData (setting ℓ W)) : Few (recPts x) 2 :=
  few_step (few_call _) (by omega) fun _ => few_step (few_call _) (by omega) fun _ => trivial
theorem few_offerPts (l : Wire ℓ W) (f) : Few (offerPts l f) (2 * ℓ.K + 9) :=
  few_step (few_call _) (by omega) fun _ => few_step (few_each (a := 2) fun _ =>
    few_step (few_call _) (by omega) fun _ => few_step (few_call _) (by omega) fun _ => few_pure _ _) (by omega) fun _ => trivial
theorem few_linkPts (l : Wire ℓ W) : Few (linkPts l) (2 + 0 * l.out.length + (2 * ℓ.K + 9) * l.drawn.length) :=
  (few_bind (few_recPts _) fun _ => few_bind (few_mapM (few_offerPts l) _) fun _ => few_pure _ 0).mono (by
    rw [Nat.mul_comm l.drawn.length]; omega)
theorem few_allPts (s : State ℓ W) : Few (allPts s) (2 + weight 2 0 (2 * ℓ.K + 9) s) :=
  (few_bind (few_mapM (fun x : _ × Group (setting ℓ W) => few_recPts x.1) _) fun _ => few_bind (few_sum few_linkPts _) fun _ => few_pure _ 0).mono (by
    have : s.group.toList.length ≤ 1 := by cases s.group <;> simp
    unfold weight; omega)
theorem long_recPts (x : Description (setting ℓ W) × RecoveryData (setting ℓ W)) : Leaves (·.length ≤ 2) (recPts x) := fun _ _ => le_rfl
theorem long_offerPts (l : Wire ℓ W) (f) : Leaves (·.length ≤ 2 * ℓ.K + 10) (offerPts l f) :=
  leaves_any _ fun _ => leaves_any _ fun _ => show List.length _ ≤ _ by simp; omega
theorem long_linkPts (l : Wire ℓ W) : Leaves (·.length ≤ 2 + 1 * l.out.length + (2 * ℓ.K + 10) * l.drawn.length) (linkPts l) :=
  leaves_bind (long_recPts _) fun a ha => leaves_bind (leaves_sum (long_offerPts l) _) fun b hb => show List.length _ ≤ _ by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm l.drawn.length] at hb
    simp only [List.length_append, List.length_map]; omega
theorem long_allPts (s : State ℓ W) : Leaves (·.length ≤ 2 + weight 2 1 (2 * ℓ.K + 10) s) (allPts s) :=
  leaves_bind (leaves_sum (w := fun _ => 2) (fun x : _ × Group (setting ℓ W) => long_recPts x.1) _) fun a ha =>
    leaves_bind (leaves_sum long_linkPts _) fun b hb => show List.length _ ≤ _ by
      have : (s.group.toList.map fun _ => 2).sum ≤ 2 := by cases s.group <;> simp
      rw [List.length_append]; unfold weight; omega
def last (s : State ℓ W) : ℕ := 4 + weight 2 0 (2 * ℓ.K + 9) s + weight 2 1 (2 * ℓ.K + 10) s
theorem few_clash (s : State ℓ W) : Few (clash s) (last s) :=
  (few_after (few_allPts s) (long_allPts s) fun l h => (few_map _ (few_reads l)).mono h).mono (by unfold last; omega)
theorem leaves_via {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (g : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_any (g z) fun r => ih r (h r)
theorem own_clash (c) (A : Attacker ℓ W) (m : ℕ) (h : Sends Call.isOra A m) :
    (game none id clash).Own Call.isOra c A (work ℓ * (m + 1)) := by
  refine (Pass.owns _ _ _ _ _ _ _ _ _ _ c A m h).2.1 (fun s j => (calls ℓ + 4 * ℓ.K + 20) * j + last s) _ ⟨fun _ => ?_, fun x s j _ => ?_, fun _ s j => ?_⟩
  · show _ + last State.empty ≤ _
    have e : last (State.empty (ℓ := ℓ) (W := W)) = 4 := rfl
    have : calls ℓ + 4 * ℓ.K + 20 ≤ work ℓ := by
      unfold calls work; omega
    have := Nat.mul_le_mul_right m this
    have : 4 ≤ work ℓ := by omega
    rw [e, Nat.mul_succ]; omega
  · refine (spends_of c (few_via (few_message none id x s) fun _ => few_call _) (leaves_via (moves none id x s) _)
      (by rw [Nat.mul_succ]; omega)).imp fun y r ⟨h1, h2⟩ => ?_
    have h3 := h1.weight 2 0 (2 * ℓ.K + 9); have h4 := h1.weight 2 1 (2 * ℓ.K + 10)
    rw [Nat.mul_succ] at h2
    unfold last at *; omega
  · exact Law.calls_iff.2 ((spends_of c (few_via (few_clash s) fun _ => few_call _) (Lifted.leaves_true _)
      (Nat.le_add_left ..)).imp fun _ _ _ => trivial)
end Rime.OpenForm.Blame
