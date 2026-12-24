import LargeFew.Fine.Statement
import LargeFew.Proof.Ideal.Counts
import LargeFew.Proof.Wire.Counts

/-! # The calls of the forger by signing moves -/
noncomputable section
namespace LargeFew.Fine
open Common Common.KeyOnly Function Classical Finset LargeFew.Wire LargeFew.Wire.Ends
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (elim_of costs_simHost)
variable {p : Profile} {R : Rings p} {α : Type} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q n : ℕ}

/-- The calls of the hash below a call of the vault, a call on the ideal steps, and a move on messages. -/
def onAsk : Bytes ⊕ Ask p → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.complete ..) => 32 | _ => 0
def onCall : Bytes ⊕ Call p → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.list ..) => 32 | .inr (.step ..) => 544 | _ => 0
def onMove (R : Rings p) : Move R → ℕ | .hand .. => 16 * (p.most * R.κ) | .list .. => 32 | .step .. => 544 | _ => 0

theorem adapt_work (x : Bytes ⊕ Ask p) (s : Link p) : Costs LargeTables.Signer.Counting.price (adapt x s) (onAsk x) := by
  rcases x with x | x
  · exact (Costs.call le_rfl).map
  cases x with
  | plus e l i =>
    simp only [adapt]
    split
    · exact Costs.ite (Costs.map (Costs.call le_rfl)) (Costs.sample _ _).map
    · exact (Costs.sample _ _).map
  | commit => exact Costs.ite (Costs.map (Costs.call le_rfl)) (Costs.sample _ _).map
  | seed => exact (Costs.sample _ _).map
  | complete l i known =>
    refine (Costs.sample _ 0).bind (b := 32) (fun u => elim_of (P := (Costs _ · 32)) trivial fun e => ?_) le_rfl
    exact (Costs.call le_rfl).bind (fun _ => (Costs.call le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
  | _ => exact Costs.map (Costs.call le_rfl)
theorem step_work (gate : Prop) (x : Call p) (B : Book p) : Costs onAsk (Book.step C Cs Q gate x B) (onCall (.inr x)) := by
  have all := Ideal.costs_step (C := C) (Cs := Cs) (Q := Q) (c := onAsk) (j := 1) (a := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun x => by cases x <;> simp [onAsk]) le_rfl gate x B
  have v (y : Ask p) {n} (h : onAsk (.inr y) ≤ n) : Costs onAsk (vault y) n := Costs.call h
  cases x with
  | step => exact all
  | _ =>
    unfold Book.step
    split
    swap
    · first | trivial | exact Costs.ite trivial (v _ le_rfl).map
    first
    | trivial
    | exact Costs.ite trivial (v _ le_rfl).map
    | exact Costs.ite (v _ le_rfl).map trivial
    | exact (v _ le_rfl).map
    | exact Costs.ite (Costs.ite (Costs.ite (v _ le_rfl).map (v _ le_rfl).map) (v _ (Nat.zero_le _)).map) trivial
    | exact elim_of (P := (Costs onAsk · 0)) trivial fun r => Costs.ite (v _ le_rfl).map trivial
    | exact elim_of (P := (Costs onAsk · 0)) trivial fun r => elim_of (P := (Costs onAsk · 0)) trivial fun y => Costs.ite (v _ le_rfl).map trivial
theorem forger_work {A : Adversary p (Bytes × Sig)} (h : Costs onCall A n) (k : Public) : Law.Calls (fun _ => true) (forger C Cs Q A k) n := by
  have one : Costs onAsk (around C Cs Q A) n := by
    refine Costs.serve ?_ h _
    rintro (x | x) B
    exacts [(Costs.call le_rfl).map, (step_work _ x B).map]
  exact costs_iff.1 (Costs.serve (costs_simHost k) (Costs.serve adapt_work one _).map _).map
theorem onSteps : OnSteps := fun _ _ _ _ _ _ _ _ k hh hc hs =>
  forger_work ((((costs_iff.2 hh).add ((costs_iff.2 hc).times 16)).add ((costs_iff.2 hs).times 544)).mono
    (by rintro (x | x); · simp [onCall]
        · cases x <;> simp [onCall]) le_rfl) k

/-! ## On messages -/
/-- The tables of the translator weigh nothing. -/
def onRelay : (Bytes ⊕ Call p) ⊕ Table R → ℕ | .inl x => onCall x | .inr _ => 0
theorem lift_work (q : Bare R α) (n) : Costs onRelay (lift q : Relay R α) n :=
  (Costs.via (c := fun _ => 0) (fun x => by rcases x with x | x; exacts [x.elim, Costs.call le_rfl]) (Costs.zero q 0)).le (Nat.zero_le _)
theorem pass_work (M : Notes R) (x : Call p) (h : onCall (.inr x) ≤ n) : Costs onRelay (M.pass x) n :=
  Costs.map (Costs.call (c := onRelay) (x := .inl (.inr x)) h)
theorem tested_work (M : Notes R) (ok x no g) (h : onCall (.inr x) ≤ n) (h' : onCall (.inr no) ≤ n) : Costs onRelay (M.tested ok x no g) n :=
  Costs.ite (pass_work M x h).map (pass_work M no h').map
theorem asking_work (M : Notes R) (v) : Costs onRelay (M.asking v) 0 := by
  refine Costs.bind (a := _ * 0) (b := _ * 0) (costs_foldlM (fun s i => ?_) _ _) (fun s => costs_foldlM (fun s i => ?_) _ _) (by simp)
  · exact elim_of (P := (Costs _ · 0)) trivial fun _ => (pass_work _ _ le_rfl).map
  · exact Costs.ite (pass_work _ _ le_rfl).map trivial
theorem move_work (M : Notes R) (x : Move R) : Costs onRelay (M.move C Cs x) (onMove R x) := by
  have look' (z : Table R) (n) : Costs onRelay (look z : Relay R _) n := Costs.call (Nat.zero_le _)
  cases x with
  | hash z =>
    cases z <;> simp only [Notes.move]
    · rw [← lift_read]; exact (lift_work ..).map
    · exact (look' ..).map
    · rw [← lift_lock]; exact (lift_work ..).map
    · exact (look' ..).map
  | hand c x ν =>
    simp only [Notes.move]
    refine (pass_work (n := 0) _ _ le_rfl).bind (b := p.most * R.κ * 16) (fun r => Costs.ite ?_ trivial) (by simp only [onMove]; omega)
    refine (costs_foldlM (n := 16) (fun _ _ => (pass_work _ _ le_rfl).map) _ _).bind (b := 0) (fun M => ?_) (by simp)
    rw [← lift_handing]
    refine (lift_work _ 0).bind (b := 0) (fun u => ?_) le_rfl
    rw [← lift_macs]; exact (lift_work ..).map
  | draw j coins =>
    simp only [Notes.move]
    refine (pass_work (n := 0) _ _ le_rfl).bind (b := 0) (fun r => elim_of (P := (Costs _ · 0)) trivial fun n => Costs.map ?_) le_rfl
    simpa using LargeTables.Signer.Counting.costs_each (a := 0) fun i => Costs.ite (look' (.seal j n i) 0) (Costs.pure _ 0)
  | take j x w mac =>
    simp only [Notes.move]
    refine Costs.ite ?_ trivial
    rw [← lift_macsHold]
    exact (lift_work _ 0).bind (b := 0) (fun _ => tested_work _ _ _ _ _ le_rfl le_rfl) le_rfl
  | list j n msg root pairs =>
    have rest (M : Notes R) (o : Option p.Signer) (l : Listing p) : Costs onRelay ((o.elim (pure M) fun b => (·.2) <$> M.pass (.void l b)) >>= fun M => do
        let (e, M) ← M.pass (.list j n msg root pairs fun i => (M.coins.found l i).getD 0)
        e.elim (pure (none, M)) fun e => (fun S => (some e, { M with coins := S })) <$> M.coins.tie j (n.1.salt j) n.2 e) 32 := by
      refine Costs.bind (a := 0) (b := 32) (elim_of (P := (Costs _ · 0)) trivial fun _ => (pass_work _ _ le_rfl).map) (fun M => ?_) le_rfl
      refine (pass_work (n := 32) _ _ le_rfl).bind (b := 0) (fun r => elim_of (P := (Costs _ · 0)) trivial fun e => ?_) le_rfl
      rw [← lift_tie]; exact (lift_work ..).map
    simp only [Notes.move]
    refine Costs.ite (Costs.ite ?_ (rest M none _)) trivial
    rw [← lift_barred]
    exact (lift_work _ 0).bind (fun o => rest M o _) le_rfl
  | seeds j n e =>
    have rest (ok : Prop) (S : Coins p) (o : Option p.Signer) (l : Listing p) : Costs onRelay (if ok then
        (o.elim (pure M) fun b => (·.2) <$> M.pass (.void l b)) >>= fun M => { M with coins := S }.tested ok (.seeds j n e) (.close j n) id
        else pure M >>= fun M => { M with coins := S }.tested ok (.seeds j n e) (.close j n) id) 0 :=
      Costs.ite (Costs.bind (a := 0) (b := 0) (elim_of (P := (Costs _ · 0)) trivial fun _ => (pass_work _ _ le_rfl).map)
        (fun _ => tested_work _ _ _ _ _ le_rfl le_rfl) le_rfl) (tested_work _ _ _ _ _ le_rfl le_rfl)
    simp only [Notes.move]
    refine elim_of (P := (Costs _ · _)) trivial fun v => Costs.ite ?_ (rest ..)
    rw [← lift_test]
    exact (lift_work _ 0).bind (fun o => rest ..) le_rfl
  | step j n y count =>
    simp only [Notes.move]
    refine elim_of (P := (Costs _ · _)) trivial fun v => (tested_work (n := 544) _ _ _ _ _ le_rfl (Nat.zero_le _)).bind (b := 0)
      (fun r => elim_of (P := (Costs _ · _)) trivial fun v => Costs.ite ?_ ?_) le_rfl
    · refine (asking_work ..).map.bind (b := 0) (fun d => ?_) le_rfl
      rw [← lift_fake]; exact (lift_work ..).map
    · rw [pure_bind, ← lift_fake]; exact (lift_work ..).map
  | respond j n i =>
    simp only [Notes.move]
    exact (pass_work (n := 0) _ _ le_rfl).bind (b := 0) (fun r => elim_of (P := (Costs _ · 0)) trivial fun v => (look' ..).map) le_rfl
  | «show» j n i k =>
    simp only [Notes.move]
    exact elim_of (P := (Costs _ · _)) trivial fun v => Costs.ite ((look' _ 0).map.bind (b := 0) (fun _ => tested_work _ _ _ _ _ le_rfl le_rfl) le_rfl)
      (tested_work _ _ _ _ _ le_rfl le_rfl)
  | call x =>
    simp only [Notes.move]
    split_ifs with e
    · refine pass_work _ _ ?_
      cases x <;> first | exact le_rfl | exact e.elim
    · trivial
/-- One for a call of the hash, and the price of a move. -/
abbrev onWire (R : Rings p) : Bytes ⊕ Move R → ℕ := Sum.elim (fun _ => 1) (onMove R)
theorem translate_work {A : Player R α} (h : Costs (onWire R) A n) : Costs onCall (translate C Cs A) n := by
  refine Costs.map (Costs.map (Costs.serve (c := onRelay) ?_ (Costs.serve ?_ h _) _))
  · rintro ((x | x) | x) T
    · exact (Costs.call le_rfl).map
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      · trivial
      · exact (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl
  · rintro (x | x) M
    exacts [(Costs.call le_rfl).map, move_work M x]
theorem moving_work (μ) {A : Player R α} (h : Costs (onWire R) A n) : Costs (onWire R) (moving μ A) n := by
  refine Costs.via (fun x => ?_) h
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | hand a x y => exact fun _ _ => Costs.call le_rfl
    | _ => exact Costs.call le_rfl
theorem counted {A : Player R α} {h g m u k : ℕ} (hA : A.Calls h g m u k) : Costs (onWire R) A (calls R h u) :=
  ((costs_iff.2 hA.1).add ((costs_iff.2 hA.2.2.2.1).times (16 * (p.most * R.κ) + 544))).mono
    (by rintro (x | x); · simp
        · cases x <;> simp [onMove] <;> omega) le_rfl
theorem onMessages : OnMessages := fun _ _ _ _ _ _ _ _ _ _ pk =>
  ⟨fun _ hA => forger_work (translate_work (counted hA)) pk,
    fun _ μ fake _ hA => forger_work (translate_work (moving_work μ ((Costs.sample fake 0).bind (fun w => counted (hA w)) (Nat.zero_add _).le))) pk⟩

theorem figures : Figures := fun p R h u hκ hb hh hu => by
  have a := Nat.mul_le_mul hb hκ
  have b := Nat.mul_le_mul (show 16 * (p.most * R.κ) + 544 ≤ 2 ^ 22 by omega) hu
  unfold calls passes
  omega

end LargeFew.Fine
