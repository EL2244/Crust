import Graupel.Moves.Quantum.Proof.SteadySound
import Graupel.Moves.Quantum.Proof.SteadyTop
/-! # With looks at the PRF, the layer front simulates the players over the stores on hidden keys -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (lawWith_go)
open Graupel.Adaptive.After (val_after lawWith_widen)
open Graupel.Proof.Up (Fix beside)
open Graupel.Reshare.Moves.Steady (Hatch Cache cached gather)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (S : Source) (F : Prims E L kem.CT) (rel : Bool) (D : Data L kem)

/-! ## The left game -/
/-- The hidden stores at their tables, with looks. -/
def hatch : Fix (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) Bool :=
  { shelves F D with host := fun | .inl x, s => (shelves F D).host x s | .inr z, s => .pure (D.known s.1 z.1 z.2, s) }
abbrev lower' := (hatch F D).under (Steady.checked F S rel) D.oracles
theorem law_up {α : Type} {r} (h : (∀ x, r (.inl x) = call (Sum.inl (Sum.inl x))) ∧ ∀ z, r (.inr z) = call (Sum.inr z)) (p : Over L kem α) (t) :
    lawWith (beside D.oracles (hatch F D).host) (p.via r) t = lawWith (beside D.oracles (shelves F D).host) p t :=
  (lawWith_via ..).trans (congrArg (lawWith · p t) (by funext y t; cases y <;> simp only [h.1, h.2] <;> exact lawWith_call ..))
theorem lower_first : (lower' S F rel D).first = (lower S F rel D).first := by
  refine congrArg (PMF.bind _) (funext fun y => congrArg (PMF.map _) (law_up F D ?_ ((checked F S rel).first y.1) y.2))
  exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem lower_fin (a s) : (lower' S F rel D).fin a s = (lower S F rel D).fin a s := by
  refine congrArg (avg · fun r : Bool × Shelf L kem => (shelves F D).fin r.1 r.2) (law_up F D ?_ ((checked F S rel).last a s.1) s.2)
  exact ⟨fun _ => rfl, fun _ => rfl⟩
/-- The call is a look at the PRF. -/
def Looks (x : Call F S) : Prop := ∃ z, x = .inl (.inl (.oracle (.inr z)))
theorem lower_look (z s) : (lower' S F rel D).host (.inl (.inl (.oracle (.inr z)))) s = .pure (D.known s.2.1 z.1 z.2, s) :=
  (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)
theorem lower_host {x} (n : ¬ Looks S F x) (s) : (lower' S F rel D).host x s = (lower S F rel D).host x s := by
  rcases x with (((_ | _) | _ | _ | _) | _) | _
  case inl.inl.oracle.inr => exact (n ⟨_, rfl⟩).elim
  all_goals
    refine congrArg (PMF.map _) (law_up F D ?_ ((checked F S rel).host _ s.1) s.2)
    exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem lower_gone (p s) (h : Gone F s.1) : val (lower' S F rel D).host (lower' S F rel D).fin p s = 0 := by
  refine Up.val_lost (Gone F ·.1) (fun x s h => ?_) (fun a s h => (lower_fin ..).trans (gone_lost S F rel D a s h)) p s h
  by_cases n : Looks S F x
  · obtain ⟨z, rfl⟩ := n
    intro r m; cases (PMF.mem_support_pure_iff ..).1 (lower_look S F rel D z s ▸ m); exact h
  · exact lower_host S F rel D n s ▸ gone_stays S F rel D x s h

/-! ## The right game -/
abbrev upper' := (floor S F rel D).under (Steady.front F S) D.side
/-- The stores of front at any stage. -/
def vaultOf : Bool × Holding F ⊕ Bool × Holding F → Vault L kem | .inl s => s.2.vault | .inr s => s.2.vault
/-- What front keeps after a call. -/
def collected : Call F S → Vault L kem → Cache → Lower E L kem Cache | .inl (.inl (.corrupt _)), v, c => gather v c | _, _, c => pure c
theorem upper_first : (upper' S F rel D).first = (upper S F rel D).first.map fun y => (y.1, (y.2.1, fun _ _ => none), y.2.2) :=
  Eq.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_comp ..).trans
    (Eq.symm ((congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..))))))
theorem upper_host {x} (n : ¬ Looks S F x) (s c u) : (upper' S F rel D).host x ((s, c), u) = ((upper S F rel D).host x (s, u)).bind fun r =>
    (lawWith (beside D.side (floor S F rel D).host) ((collected S F x (vaultOf F r.2.1) c).via After.widen) r.2.2).map
      fun q => (r.1, (r.2.1, q.1), q.2) := by
  refine Eq.trans ?_ (Eq.symm (PMF.bind_map ..))
  rcases x with (((_ | _) | _ | i | _) | _) | _
  case inl.inl.corrupt =>
    refine (congrArg (PMF.map _) (lawWith_seq ..)).trans ((PMF.map_bind ..).trans (congrArg _ (funext ?_)))
    rintro ⟨⟨_, _ | _⟩, _⟩ <;> exact (congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..)
  all_goals first
    | exact (n ⟨_, rfl⟩).elim
    | exact (congrArg (PMF.map _) (lawWith_map ..)).trans ((PMF.map_comp ..).trans (congrArg (PMF.bind _) (funext fun _ => Eq.symm (PMF.pure_map ..))))
/-- While no party has read the PRF, front keeps nothing. -/
theorem collected_asked (x) {v : Vault L kem} (a : ∀ e ∈ v.log, ∃ k x, e = .asked k x) (c) : collected S F x v c = pure c := by
  unfold collected; split
  exacts [gather_asked a c, rfl]

/-! ## After the change -/
variable (G : World E L kem)
theorem lower_late (p) (s : Left G.F) : val (lower' S G.F G.rel G.D).host (lower' S G.F G.rel G.D).fin p (.inr (true, s.g), s.v, s.l) ≤
    val G.looking G.leftEnd (After.drop p) s := by
  refine (val_after (H := (lower' S G.F G.rel G.D).host) (H₁ := G.looking) (fun s : Left G.F => (.inr (true, s.g), s.v, s.l))
    (fun x s => ?_) (fun d s => ?_) (fun c s => ?_) _ p s).trans_le (avg_le_avg fun r _ => (lower_fin ..).trans_le ?_)
  · obtain ⟨z, rfl⟩ | n := look_cases x
    · exact (lower_look ..).trans (Eq.symm (PMF.pure_map ..))
    refine (lower_host S _ _ _ (by rintro ⟨z, ⟨⟩⟩; exact n z rfl) _).trans ?_
    erw [G.looking_of n, left, ← beside_shelves G.F G.D]
    exact (congrArg (PMF.map _) (lawWith_map ..)).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))
  · exact (lower_host S _ _ _ (by rintro ⟨_, ⟨⟩⟩) _).trans (PMF.pure_map ..)
  · exact (lower_host S _ _ _ (by rintro ⟨_, ⟨⟩⟩) _).trans (PMF.pure_map ..)
  · have := left_le G (.ret r.1) r.2
    unfold After.rest at this
    rwa [val_ret, val_ret] at this
theorem law_late {α : Type} (p : Lower E L kem α) (s) :
    lawWith (beside G.D.side (floor S G.F G.rel G.D).host) (p.via After.widen) (late S G true s) =
      (lawWith (fun y s => .pure (G.reply y s)) p s).map fun r => (r.1, late S G true r.2) := by
  have e : beside G.D.side (fun x s => PMF.pure (G.reply (.inl x) s)) = fun y s => .pure (G.reply y s) := by funext y t; cases y <;> rfl
  rw [lawWith_widen _ (floor_late S G true), e]
theorem upper_late (p) (t : G.Right × Cache) : val G.keeping (fun f t => G.rightEnd f t.1) (After.drop p) t ≤
    val (upper' S G.F G.rel G.D).host (upper' S G.F G.rel G.D).fin p ((.inr (true, t.1.h), t.2), late S G true (t.1.m, t.1.b)) := by
  refine le_of_le_of_eq ?_ (val_after (H := (upper' S G.F G.rel G.D).host) (H₁ := G.keeping)
    (fun t : G.Right × Cache => ((.inr (true, t.1.h), t.2), late S G true (t.1.m, t.1.b))) (fun x t => ?_) (fun d t => ?_) (fun c t => ?_) _ p t).symm
  · refine avg_le_avg fun r _ => ?_
    have := right_le S G (.ret r.1) r.2.1
    unfold After.rest at this
    rwa [val_ret, val_ret] at this
  · obtain ⟨z, rfl⟩ | n := look_cases x
    · refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) ((law_late S G _ _).trans
        (congrArg (PMF.map _) (lawWith_go _ (noDraw_cached ..) _)))))).trans ?_
      simp only [World.keeping, PMF.pure_map]; rfl
    refine (upper_host S _ _ _ (by rintro ⟨z, ⟨⟩⟩; exact n z rfl) ..).trans ?_
    rw [G.keeping_of n, World.right, PMF.map_comp, PMF.map_comp]
    refine (congrArg (PMF.bind · _) ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_late S G _ _)))).trans
      ((PMF.map_comp ..).trans (PMF.map_comp ..)))).trans ((PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
    refine (congrArg (PMF.map _) ((law_late S G _ _).trans (congrArg (PMF.map _) (lawWith_go _ ?_ _)))).trans ?_
    · unfold collected; split
      exacts [noDraw_gather .., trivial]
    · cases x <;> simp only [PMF.pure_map] <;> rfl
  all_goals
    refine (upper_host S _ _ _ ?_ ..).trans ((congrArg (PMF.bind · _) (PMF.pure_map ..)).trans ((PMF.pure_bind ..).trans (PMF.pure_map ..)))
    rintro ⟨_, ⟨⟩⟩

/-! ## Before the change -/
variable {S F rel D} in
theorem Before.vault {b s h u} (r : Before S F rel D b s h u) : h.vault = u.1.1 ∧ ∀ e ∈ u.1.1.log, ∃ k x, e = .asked k x := by
  obtain ⟨κ, C, f, t, t₀, t', ek, l, roll, -, -, e, -, -, -, -, unused⟩ := r
  exact ⟨congrArg (·.vault) e, unused.asked⟩
theorem stages' (size : Sized L) (p b s h u u') (r : Before S F rel D b s h (u, u')) :
    val (lower' S F rel D).host (lower' S F rel D).fin p (.inl (b, s), u) ≤
      val (upper' S F rel D).host (upper' S F rel D).fin p ((.inl (b, h), fun _ _ => none), u') := by
  refine After.val_le_rest (H := (lower' S F rel D).host) (H' := (upper' S F rel D).host) (fun s t => ∃ b g h,
    s.1 = .inl (b, g) ∧ t.1 = (.inl (b, h), fun _ _ => none) ∧ Before S F rel D b g h (s.2, t.2)) ?_ ?_ p _ _ ⟨b, s, h, rfl, rfl, r⟩
  · rintro a ⟨_, u⟩ ⟨_, u'⟩ ⟨b, g, h, rfl, rfl, -⟩
    exact ((val_ret ..).trans (by simp [hatch, shelves, indB])).trans_le zero_le
  rintro x ⟨_, u⟩ ⟨_, u'⟩ k ⟨b, g, h, rfl, rfl, r⟩ ih
  by_cases n : Looks S F x
  · obtain ⟨z, rfl⟩ := n
    have none : u.1.shown z.1 z.2 = none := List.findSome?_eq_none_iff.2 fun e m => by obtain ⟨_, _, rfl⟩ := r.vault.2 e m; rfl
    have right : (upper' S F rel D).host (.inl (.inl (.oracle (.inr z)))) ((.inl (b, h), fun _ _ => .none), u') =
        .pure (D.known u.1 z.1 z.2, (.inl (b, h), fun _ _ => .none), u') := by
      refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (?_ : _ = PMF.pure (D.known u.1 z.1 z.2, u'))))).trans
        ((congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..))
      simp only [Data.known, Vault.peek, show h.vault = u.1 from r.vault.1, none, Option.elim_none]
      exact PMF.pure_bind ..
    erw [lower_look, right, avg_pure, avg_pure]
    exact ih _ _ _ ⟨b, g, h, rfl, rfl, r⟩
  refine (congrArg (avg · _) (lower_host S F rel D n _)).trans_le (le_of_le_of_eq ?_
    ((congrArg (avg · _) (upper_host S F rel D n ..)).trans (Hops.Tool.Hyb.avg_bind' ..)).symm)
  refine early_step S F rel D x r _ _ (fun _ s u => lower_gone S F rel D _ (s, u)) (fun y b g h u u' r => ?_) ?_
  · dsimp only
    rw [collected_asked S F x (v := vaultOf F (.inl (b, h))) (r.vault.1 ▸ r.vault.2 :)]
    exact (ih y (.inl (b, g), u) ((.inl (b, h), fun _ _ => none), u') ⟨b, g, h, rfl, rfl, r⟩).trans_eq
      (Eq.symm ((avg_map ..).trans (avg_pure ..)))
  · rintro y g h ⟨v, l⟩ _ ⟨κ, pick, m, b, rfl, begun⟩
    let G := world F rel D κ pick
    dsimp only
    rw [collected_asked S F x (v := vaultOf F (.inr (true, h))) (begun.vault ▸ begun.first.asked :)]
    exact le_of_le_of_eq ((lower_late S G (k y) ⟨g, v, l⟩).trans ((G.steady size begun _).trans (upper_late S G (k y) (⟨h, m, b⟩, _))))
      (Eq.symm ((avg_map ..).trans (avg_pure ..)))
theorem level_fix : (Steady.level F 5 fun b l => b ∧ Clean l).fix D.spot = hatch F D := by
  have quiet := noDraw_stores F (fun z : Spot L kem.CT => noDraw_call (V := Spot.Ans) z)
  unfold Steady.level
  rw [Steady.upTo_five]
  refine (Up.fix_on ..).trans ?_
  unfold Fix.on hatch shelves
  congr 1
  · exact (fixed_map ..).trans (congrArg _ (Falls.Mirror.fixed_route (fun e => e.elim) _))
  · funext x s
    rcases x with x | ⟨k, x⟩
    · exact (fixed_map ..).trans ((congrArg _ (fixed_eval _ (quiet ..))).trans (PMF.pure_map ..))
    refine (fixed_map ..).trans ((congrArg _ ((fixed_eval _ (noDraw_parts D.spot (quiet (.ask k x) s.1)).1).trans
      (congrArg PMF.pure ?_))).trans (PMF.pure_map ..))
    simp only [Data.known]; cases s.1.shown k x <;> rfl
  · funext b s
    exact (avg_true _).symm.trans ((avg_pure ..).trans (congrArg indB (decide_eq_decide.2 Iff.rfl)))
theorem _root_.Graupel.Reshare.Moves.Steady.mirrors : Steady.Mirrors := fun S E L kem F A rel size => by
  have : ∀ z, Countable (((Steady.front F S).comp ((Wide.gated L S F.base rel).comp Gates.real)).V z) := countable_joint
  rw [← chance_comp, ← chance_comp, ← chance_comp]
  let P : Up.Part ((Steady.checked F S rel).comp (Steady.level F 5 fun b l => b ∧ Clean l))
    ((Steady.front F S).comp ((Wide.gated L S F.base rel).comp Gates.real)).ν := ⟨place, reading, (leftPart S F rel).inj, (leftPart S F rel).law⟩
  refine Up.compare' P (.self _) A A fun g => ?_
  have l : Game.fix ((Steady.checked F S rel).comp (Steady.level F 5 fun b l => b ∧ Clean l)) (P.pull g) = lower' S F rel (data g) := by
    refine (Up.fix_comp ..).trans (congrArg₂ (Fix.under · (Steady.checked F S rel) ·)
      (Eq.trans (congrArg _ (funext fun z => ?_)) (level_fix F (data g))) (funext fun z => ?_))
    · cases z <;> rfl
    · rcases z with z | z
      exacts [by cases z <;> rfl, rfl]
  have r : Game.fix ((Steady.front F S).comp ((Wide.gated L S F.base rel).comp Gates.real)) g = upper' S F rel (data g) :=
    (Up.fix_comp ..).trans (congrArg (Fix.under · _ _) ((Up.fix_comp ..).trans (congrArg (Fix.under · _ _) (real_fix (data g)))))
  refine l ▸ r ▸ ?_
  unfold Fix.worth
  erw [lower_first, upper_first, avg_map]
  exact first_step S F rel (data g) size _ _ fun i s h u u' => stages' S F rel (data g) size (A i) _ s h u u'
end Graupel.Reshare.Moves.Mirror
