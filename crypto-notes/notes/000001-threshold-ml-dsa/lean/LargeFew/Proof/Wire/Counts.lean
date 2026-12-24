import LargeFew.Proof.Wire.Ends.Lift
import LargeTables.Proof.Signer.Counts

/-! # The calls of the translator -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Function Classical Finset Ends
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (elim_of)
variable {p : Profile} {R : Rings p} {α β : Type} {C : Finset p.Helper} {Cs : Finset p.Signer} {a b : ℕ}

/-- A call of H weighs a, a call of the game b, and the tables nothing. -/
def weightOf (a b : ℕ) : (Bytes ⊕ Call p) ⊕ Table R → ℕ | .inl (.inl _) => a | .inl (.inr _) => b | .inr _ => 0
theorem costs_lift (q : Bare R α) : Costs (weightOf a b) (lift q : Relay R α) 0 :=
  Costs.via (c := fun _ => 0) (fun x => by rcases x with x | x; exacts [x.elim, Costs.call le_rfl]) (Costs.zero q 0)
theorem costs_pass (M : Notes R) (x : Call p) : Costs (weightOf a b) (M.pass x) b := (Costs.call le_rfl).map
theorem costs_foldlM {X γ : Type} {Y : X → Type} {c : X → ℕ} {f : α → γ → Prog X Y α} {n : ℕ} (h : ∀ s x, Costs c (f s x) n) (l : List γ) (s : α) :
    Costs c (l.foldlM f s) (l.length * n) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (h s x).bind ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_tested (M : Notes R) (ok x no g) : Costs (weightOf a b) (M.tested ok x no g) b := Costs.ite (costs_pass ..).map (costs_pass ..).map
theorem costs_asking (M : Notes R) (v) : Costs (weightOf a b) (M.asking v) (32 * b) := by
  refine Costs.bind (a := _ * b) (b := _ * b) (costs_foldlM (fun s i => ?_) _ _) (fun s => costs_foldlM (fun s i => ?_) _ _) (by simp; omega)
  · exact elim_of (P := (Costs _ · b)) trivial fun _ => (costs_pass ..).map
  · exact Costs.ite (costs_pass ..).map trivial
/-- The price of a move, in calls of the game. -/
def price (R : Rings p) : Move R → ℕ | .hash _ => 0 | .hand .. => 1 + p.most * R.κ | .step .. => 33 | .list .. | .seeds .. => 2 | _ => 1
theorem costs_move (M : Notes R) (x : Move R) : Costs (weightOf a b) (M.move C Cs x) (price R x * b) := by
  have free {γ : Type} (q : Bare R γ) (n) : Costs (weightOf a b) (lift q : Relay R γ) n := (costs_lift q).le (Nat.zero_le _)
  have look' (z : Table R) (n) : Costs (weightOf a b) (look z : Relay R _) n := Costs.call (Nat.zero_le _)
  cases x with
  | hash z =>
    cases z <;> simp only [Notes.move]
    · rw [← lift_read]; exact (free ..).map
    · exact (look' ..).map
    · rw [← lift_lock]; exact (free ..).map
    · exact (look' ..).map
  | hand c x ν =>
    simp only [Notes.move]
    refine (costs_pass ..).bind (b := p.most * R.κ * b) (fun r => Costs.ite ?_ trivial) (by simp only [price]; nlinarith)
    refine (costs_foldlM (n := b) (fun _ _ => (costs_pass ..).map) _ _).bind (b := 0) (fun M => ?_) (by simp)
    rw [← lift_handing]
    refine (free _ 0).bind (b := 0) (fun u => ?_) le_rfl
    rw [← lift_macs]; exact (free ..).map
  | draw j coins =>
    simp only [Notes.move]
    refine (costs_pass ..).bind (b := 0) (fun r => elim_of (P := (Costs _ · 0)) trivial fun n => Costs.map ?_) (by simp only [price]; omega)
    simpa using LargeTables.Signer.Counting.costs_each (a := 0) fun i => Costs.ite (look' (.seal j n i) 0) (Costs.pure _ 0)
  | take j x w mac =>
    simp only [Notes.move]
    refine Costs.ite ?_ trivial
    rw [← lift_macsHold]
    exact (free _ 0).bind (fun _ => costs_tested ..) (by simp only [price]; omega)
  | list j n msg root pairs =>
    have rest (M : Notes R) (o : Option p.Signer) (l : Listing p) : Costs (weightOf a b) ((o.elim (pure M) fun b => (·.2) <$> M.pass (.void l b)) >>= fun M => do
        let (e, M) ← M.pass (.list j n msg root pairs fun i => (M.coins.found l i).getD 0)
        e.elim (pure (none, M)) fun e => (fun S => (some e, { M with coins := S })) <$> M.coins.tie j (n.1.salt j) n.2 e) (2 * b) := by
      refine Costs.bind (a := b) (b := b) (elim_of (P := (Costs _ · b)) trivial fun _ => (costs_pass ..).map) (fun M => ?_) (by omega)
      refine (costs_pass ..).bind (b := 0) (fun r => elim_of (P := (Costs _ · 0)) trivial fun e => ?_) le_rfl
      rw [← lift_tie]; exact (free ..).map
    simp only [Notes.move]
    refine Costs.ite (Costs.ite ?_ (rest M none _)) trivial
    rw [← lift_barred]
    exact (free _ 0).bind (fun o => rest M o _) (by simp only [price]; omega)
  | seeds j n e =>
    have rest (ok : Prop) (S : Coins p) (o : Option p.Signer) (l : Listing p) : Costs (weightOf a b) (if ok then
        (o.elim (pure M) fun b => (·.2) <$> M.pass (.void l b)) >>= fun M => { M with coins := S }.tested ok (.seeds j n e) (.close j n) id
        else pure M >>= fun M => { M with coins := S }.tested ok (.seeds j n e) (.close j n) id) (2 * b) :=
      Costs.ite (Costs.bind (a := b) (elim_of (P := (Costs _ · b)) trivial fun _ => (costs_pass ..).map) (fun _ => costs_tested ..) (by omega))
        ((costs_tested ..).le (by omega))
    simp only [Notes.move]
    refine elim_of (P := (Costs _ · _)) trivial fun v => Costs.ite ?_ (rest ..)
    rw [← lift_test]
    exact (free _ 0).bind (fun o => rest ..) (by simp only [price]; omega)
  | step j n y count =>
    simp only [Notes.move]
    refine elim_of (P := (Costs _ · _)) trivial fun v => (costs_tested ..).bind (b := 32 * b) (fun r => elim_of (P := (Costs _ · _)) trivial fun v => Costs.ite ?_ ?_)
      (by simp only [price]; omega)
    · refine (costs_asking ..).map.bind (b := 0) (fun d => ?_) le_rfl
      rw [← lift_fake]; exact (free ..).map
    · rw [pure_bind, ← lift_fake]; exact (free ..).map
  | respond j n i =>
    simp only [Notes.move]
    exact (costs_pass ..).bind (b := 0) (fun r => elim_of (P := (Costs _ · 0)) trivial fun v => (look' ..).map) (by simp only [price]; omega)
  | «show» j n i k =>
    simp only [Notes.move]
    exact elim_of (P := (Costs _ · _)) trivial fun v => Costs.ite ((look' _ 0).map.bind (fun _ => costs_tested ..) (by simp only [price]; omega))
      ((costs_tested ..).le (by simp only [price]; omega))
  | call x => exact Costs.ite ((costs_pass ..).le (by simp only [price]; omega)) trivial
theorem costs_translate {A : Player R α} {h g m u k : ℕ} (hA : A.Calls h g m u k) :
    Costs (Sum.elim (fun _ => a) fun _ => b) (translate C Cs A) (a * h + passes R m u * b) := by
  have one : Costs (Sum.elim (fun _ => a) fun x => price R x * b) A (a * h + passes R m u * b) :=
    ((((costs_iff.2 hA.1).times a).add ((costs_iff.2 hA.2.2.1).times b)).add ((costs_iff.2 hA.2.2.2.1).times ((p.most * R.κ + 32) * b))).mono
      (by rintro (x | x); · simp
          · cases x <;> simp [price, add_mul] <;> omega) (by unfold passes; nlinarith)
  refine Costs.map (Costs.map (Costs.serve (c := weightOf a b) ?_ (Costs.serve ?_ one _) _))
  · rintro ((x | x) | x) T
    · exact (Costs.call le_rfl).map
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      · trivial
      · exact (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl
  · rintro (x | x) M
    exacts [(Costs.call le_rfl).map, costs_move M x]
theorem translatorCalls : TranslatorCalls := fun _ _ _ _ _ _ _ _ _ _ _ hA =>
  ⟨costs_iff.1 ((costs_translate (a := 1) (b := 0) hA).mono (by rintro (x | x) <;> simp) (by omega)),
    costs_iff.1 ((costs_translate (a := 0) (b := 1) hA).mono (by rintro (x | x) <;> simp) (by omega))⟩

end LargeFew.Wire
