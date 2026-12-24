import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.More
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Bound
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Opens
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsLast
import MoulinHelped.Proof.UniformRelay.Ask
/-! # Few forks, the finder alone, and the calls for one key -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop
variable {G : Setup} {W : Wire G} {K : MoulinHelped.Kem}

theorem steady_step' (hG : G.Ok) (x) {c : Config (real K W)} (h : Steady (plain c)) :
    Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (real K W)).answer x c) 0 fun y => Steady (plain y.2) := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => h), .ret h]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) ((real K W).step i run x v (c.state i)) 0 fun y => y.2.1.2.Fit (fun _ _ => True) i ∧ ∀ z ∈ y.1.1.mark, z.1.Ok :=
      (Pay.map _ (((desk_keeps (W := W) hG (h.2.1 i) x).via fun _ => Pay.free _).serve (fun _ _ => Pay.free _) _)).via fun _ => Pay.free _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j => ?_, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim (fun e' => ?_) fun m => h.2.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩
    · by_cases e : j = i
      · subst e; simpa only [plain, update_self] using u.1
      · have := h.2.1 j
        simp only [plain] at this ⊢
        rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at this
        exact this
    · obtain ⟨y, l'⟩ := y; cases e'; exact u.2 _ e
theorem steady_start' : Pay (fun _ => 0) (start'' K W) 0 fun y => Steady (plain y.2) :=
  .map _ (Pay.bind (n := 0) (m := 0) (P := fun y => ∀ i, (y.2.1 i).2 = {})
    (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => rfl) fun y u =>
    Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret ⟨fun j v => by
      obtain ⟨k, v, e⟩ := List.mem_map.1 (plain_corrupt.1 v); cases e; exact mem_toList.1 v,
      fun i => by show Desk.Fit _ i (y.2.1 i).2; rw [u i]; exact ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩,
      fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by simp [plain] at v⟩)
theorem or_le {g : (z : Oracle G) → Oracle.Ans G z} {p q : Prog (Oracle G) (Oracle.Ans G) Prop}
    (h : fixed g ((fun b => decide b) <$> p) true ≤ fixed g ((fun b => decide b) <$> q) true) (T : Prop) :
    fixed g ((fun b => decide b) <$> (· ∨ T) <$> p) true ≤ fixed g ((fun b => decide b) <$> (· ∨ T) <$> q) true := by
  by_cases t : T
  · refine (PMF.coe_le_one _ _).trans_eq ?_
    simp only [t, or_true, map_eq_pure_bind, fixed_bind, fixed_pure, PMF.bind_const, PMF.pure_bind, decide_true, PMF.pure_apply_self]
  · simpa only [t, or_false, id_map'] using h
theorem reach_le (hG : G.Ok) {α} {win win' : Goal (layered W) α} (h : ∀ g a c, Steady c →
    fixed g ((fun b => decide b) <$> win a c) true ≤ fixed g ((fun b => decide b) <$> win' a c) true) (A) : reach K W win A ≤ reach K W win' A := by
  have := countable_oracle (G := G)
  rw [reach_eq, reach_eq]
  exact on_le _ (fun _ c c' => c = c' ∧ Steady (plain c)) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, steady_start'.support g y m⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (steady_step' hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => u ▸ or_le (h g f _ s) _) A
theorem borne : Borne := fun G K W e e' hG few => ⟨reach_le hG fun g f c s => by
    simp only [forged, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ Stored c.log f.1 ∧ ¬ Excused c.log f.1 f.2.1 ∧ Forked c.log e e' ∧ Capped c.log
    · simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, budget_of hG few s v.2.2.2.1]
    · simp [v], reach_le hG fun g f c s => by
    simp only [exposed, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ Forked c.log e e' ∧ Capped c.log
    · simp [v.1, v.2.1, v.2.2, budget_of hG few s v.2.1]
    · simp [v]⟩
theorem byFinder_of (h : Steps) (r : ReductionPasses) : SecretQuantumByFinder := fun G K W n d k M S A sz f caps m => by
  intro N v c
  refine near_up (quantum_by h sz f.1 (steps_le f.1 f.2.1) caps m judges_exposed (booked_exposed f.1)) le_rfl (add_le_add ?_ le_rfl)
  obtain ⟨hv, hS, hP, -⟩ := r G K W _ (naming G) A.shadow M f.1.1 m.1
  exact (late_quantum f.1.1 f.2.1 f.2.2 (hv _ ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps)) hS hP true).1.trans
    (bound_finder _ (sq_nonneg _) fun _ => le_rfl)
theorem calls_both {p : Prog (KemCall G) KemCall.Reply Bool} : ∀ a b, Law.Calls (· matches .enc _) p a → Law.Calls (· matches .dec ..) p b →
    Law.Calls (fun _ => !false) p (a + b) := by
  induction p with
  | ret => intros; trivial
  | draw q k ih => exact fun a b u v y m => ih y a b (u y m) (v y m)
  | ask x k ih =>
    intro a b u v
    cases x with
    | enc => exact ⟨le_add_right u.1, fun r => Law.calls_mono (ih r _ _ (u.2 r) (v.2 r)) (by have : 1 ≤ a := u.1; simp; omega)⟩
    | dec => exact ⟨le_add_left v.1, fun r => Law.calls_mono (ih r _ _ (u.2 r) (v.2 r)) (by have : 1 ≤ b := v.1; simp; omega)⟩
theorem oneKeyCalls : OneKeyCalls := fun G K W α named win M S A m c j hG h => by
  have s : Common.Sends (fun _ => false) ((solver K named W win).run A) _ := fun pk =>
    calls_both _ _ (solverCounted G K W α named win M S A hG h pk).1 (solverCounted G K W α named win M S A hG h pk).2
  have o := (tools.owns _ _ _ _ _ _ _ _ (toKem (kit K G m) c j) _ _ _ _ s).1 _ _ (UniformRelay.Approved.kem_sent _ c j)
  rw [one_mul] at o
  exact (tools.passes _ _ _ _ _ _ _ _ (toKem (kit K G m) c j) _ (fun _ => false) (fun _ => 1) fun _ _ u => absurd u (by simp)).2.1 _ _ o
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
