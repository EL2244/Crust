import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorMean
import Refine.MoulinMajorityFull.Proof.LevelSpec
import Refine.MoulinMajorityFull.Proof.LevelWholeHost
open Common.Hop Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes
open Moulin.Proof.Box MoulinMajority.Approvals Refine.MoulinMajorityFull.Coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals MeasureTheory
open Refine.MoulinMajorityFull.Coordinator
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup}

abbrev wholeOne (k : Kit G) (level : ℕ) := (approvalLayer k fun o : End G => OnBytes.tested o.1).comp (OnBytes.game k level)
def tabG (k : Kit G) {β : Type} (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) :
    (z : Empty ⊕ (onBytes k last).Z) → Two Nothing (onBytes k last).V z
  | .inl e => e.elim
  | .inr z => tabOn k last X z

theorem tabG_eq (k : Kit G) {β : Type} (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) :
    tabG k last X = ans1 (tabOn k last X) := by
  funext z; rcases z with e | z
  · exact e.elim
  · rfl
theorem lazy_raiseE {Z γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (Empty ⊕ Z) (Two Nothing V) γ) :
    ∀ (T : (z : Empty ⊕ Z) → Option (Two Nothing V z)) (T' : (z : Z) → Option (V z)), (∀ z, T (.inr z) = T' z) →
      lazy (laws (fun e : Empty => e.elim) ν) p T = lazy ν (raise p) T' := by
  induction p with
  | ret a => intro T T' _; rfl
  | draw q f ih => intro T T' h; exact congrArg q.bind (funext fun b => ih b T T' h)
  | ask z f ih =>
    intro T T' h
    rcases z with e | z
    · exact e.elim
    · show _ = lazy ν (Prog.ask z fun r => raise (f r)) T'
      cases hT : T' z with
      | some v =>
        rw [lazy_ask_some _ _ hT, lazy_ask_some (z := (Sum.inr z : Empty ⊕ Z)) _ _ ((h z).trans hT)]
        exact ih v T T' h
      | none =>
        rw [lazy_ask_none _ _ hT, lazy_ask_none (z := (Sum.inr z : Empty ⊕ Z)) _ _ ((h z).trans hT)]
        refine congrArg _ (funext fun v => ih v _ _ fun z' => ?_)
        by_cases e : z' = z
        · subst e; simp
        · have e1 : (Sum.inr z' : Empty ⊕ Z) ≠ Sum.inr z := fun h => e (Sum.inr.inj h)
          rw [Function.update_of_ne e]
          simp only [Function.update, dif_neg e1]
          exact h z'
theorem lazy_gate (k : Kit G) {β : Type} (last : LayerOutput G β → State G → X Bool) (r : Rest)
    (p : Prog (Empty ⊕ (onBytes k last).Z) (Two Nothing (onBytes k last).V) Bool) :
    lazy (laws (fun e : Empty => e.elim) (onBytes k last).ν) p (fun _ => none) true =
      ∫⁻ d, fixed (tabG k last (Tables.of k r d)) p true ∂Drawn.dist := by
  rw [lazy_raiseE _ p _ (fun _ => none) fun _ => rfl, lazy_onBytes k last r]
  refine lintegral_congr fun d => ?_
  rw [fixed_raise, tabG_eq]
theorem measurable_gate (k : Kit G) {β : Type} (last : LayerOutput G β → State G → X Bool) (r : Rest)
    (p : Prog (Empty ⊕ (onBytes k last).Z) (Two Nothing (onBytes k last).V) Bool) :
    Measurable fun d : Drawn => fixed (tabG k last (Tables.of k r d)) p true := by
  have e : (fun d : Drawn => fixed (tabG k last (Tables.of k r d)) p true) =
      fun d => fixed (tabOn k last (Tables.of k r d)) (raise p) true := by
    funext d; rw [fixed_raise, tabG_eq]
  rw [e]; exact measurable_onBytes k last r _

theorem chance_one (k : Kit G) (level : ℕ) (r : Rest) (P : (Party G → Bytes) → Prog (Approvals.Call G) Approvals.Reply (End G)) :
    Game.chance (wholeOne k level) P =
      (∫⁻ d, fixed (tabG k (lost level) (Tables.of k r d)) (Game.play (wholeOne k level) P) true ∂Drawn.dist).toReal := by
  rw [tools.plays.2]
  congr 1
  exact lazy_gate k (lost level) r _
theorem measurable_one (k : Kit G) (level : ℕ) (r : Rest) (P : (Party G → Bytes) → Prog (Approvals.Call G) Approvals.Reply (End G)) :
    Measurable fun d : Drawn => fixed (tabG k (lost level) (Tables.of k r d)) (Game.play (wholeOne k level) P) true :=
  measurable_gate k (lost level) r _

theorem one_le_whole (k : Kit G) (level : ℕ) (P : (Party G → Bytes) → Prog (Approvals.Call G) Approvals.Reply (End G)) :
    Game.chance (wholeOne k level) P ≤ (OnBytes.whole k level).chance P := by
  simp only [OnBytes.whole]
  refine le_trans ?_ (logged_ge _ Approvals.isOra (fun _ => true) _ P)
  exact chance_raise (wholeOne k level) (fun o _ b => o.2.2 || b) (fun a s b h => by simp [h]) P

section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem fixed_comp_last' (U : Layer I R α I' R' α') (M : Game I' R' α') (gU : (z : U.Z) → U.V z)
    (g : (z : M.Z) → M.V z) (a : α) (sU : U.σ) (sM : M.σ) :
    fixed (ans1 (both gU g)) ((U.comp M).last a (sU, sM)) =
      (lawWith (innerDist M gU g) (U.last a sU) sM).bind fun r => fixed (ans1 g) (M.last r.1 r.2) := by
  show fixed _ ((Prog.serve (M.inner U.V) (U.last a sU) sM).bind fun r => right (M.last r.1 r.2)) = _
  rw [fixed_bind', Common.fixed_serve]
  congr 1
  · congr 1
    funext y t
    rcases y with y | z
    · exact fixed_right gU g (M.host y t)
    · rfl
  · funext r; exact fixed_right gU g (M.last r.1 r.2)
end
theorem tabOn_both (k : Kit G) {β : Type} (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) :
    tabOn k last X = both (both (fun e => Empty.elim e) (both (fun e => Empty.elim e) fun z => X.ora z))
      (both (fun f => X.fn f) fun e => Empty.elim e) := by
  funext z; rcases z with (e | e | z) | f | e
  · exact e.elim
  · exact e.elim
  · rfl
  · rfl
  · exact e.elim
theorem fixed_onBytes_last (k : Kit G) {β : Type} (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (o : LayerOutput G β)
    (s : (onBytes k last).σ) :
    fixed (ans1 (tabOn k last X)) ((onBytes k last).last o s) = fixed (fun y => X.ora y) (last o s.1.2.2.2) := by
  rw [tabOn_both]
  rw [show (onBytes k last).last o s = (onBytes k last).last o (s.1, s.2) from rfl]
  erw [fixed_comp_last' (above k last) ((safe k true).comp (kemGame k))]
  have ha : lawWith (innerDist ((safe k true).comp (kemGame k)) (both (fun e => Empty.elim e) (both (fun e => Empty.elim e) fun z => X.ora z))
      (both (fun f => X.fn f) fun e => Empty.elim e)) ((above k last).last o s.1) s.2 =
      (fixed (fun y => X.ora y) (last o s.1.2.2.2)).map (·, s.2) := by
    show lawWith _ (right (right ((last o s.1.2.2.2).via fun y => .ask (.inr y) .ret))) s.2 = _
    generalize last o s.1.2.2.2 = q
    induction q with
    | ret a => simp [Prog.via, right, lawWith, fixed, PMF.pure_map]
    | draw p k ih => simp only [Prog.via, right, lawWith, fixed, ih, PMF.map_bind]
    | ask z k ih =>
      show (PMF.pure (X.ora z, s.2)).bind (fun r => lawWith _ (right (right ((k r.1).via _))) r.2) = _
      rw [PMF.pure_bind]; exact ih (X.ora z)
  erw [ha]
  rw [PMF.map, PMF.bind_bind]
  simp only [Function.comp, PMF.pure_bind]
  exact PMF.bind_pure _

theorem tabW_eq (k : Kit G) (level : ℕ) (X : Tables) :
    tabAns (tabW k level X) = ans1 (both (fun e : Empty => e.elim) (tabOn k (lostOn level) X)) := by
  funext z; rcases z with e | e | z
  · exact e.elim
  · exact e.elim
  · rfl
theorem tabG_ans (k : Kit G) {β : Type} (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) :
    tabAns (tabG k last X) = ans1 (both (fun e : Empty => e.elim) (tabOn k last X)) := by
  funext z; rcases z with e | e | z
  · exact e.elim
  · exact e.elim
  · rfl
theorem fixed_bind_true {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V Bool)
    (hf : ∀ a, fixed g (f a) = PMF.pure true) : fixed g (p.bind f) = PMF.pure true := by
  rw [fixed_bind']; simp only [hf]; exact PMF.bind_const _ _
theorem lost_true (level : ℕ) (X : Tables) (o : LayerOutput G (End G)) (s : State G) (y : Account G)
    (hy : o.1.2.1 = some y) (h : Ends (BlameFails level) y s) : fixed (fun z => X.ora z) (lost level o s) = PMF.pure true := by
  have e : lost level o s = (outputWins o.2.1 o.2.2 s o.1.1) >>= fun _ => (inconsistent () s) >>= fun _ => pure true := by
    unfold lost
    rw [hy]
    unfold Ends at h
    simp only [Option.elim, ByteBlame.ends, pure_bind]
    rw [decide_eq_true h]
    simp only [Bool.or_true]
  rw [e]
  exact fixed_bind_true _ _ _ fun _ => fixed_bind_true _ _ _ fun _ => rfl

theorem via_fmap' {Q Q' γ δ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (f : γ → δ)
    (p : Prog Q R γ) : (f <$> p).via h = f <$> p.via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (h x).bind (fun r => (f <$> k r).via h) = ((h x).bind fun r => (k r).via h).bind fun a => .ret (f a)
    rw [Law.bind_assoc]
    exact congrArg _ (funext ih)
theorem fixed_gate_last (k : Kit G) {β : Type} (M : Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G (OnBytes.Aim × Option β × Bool)))
    (g : (z : M.Z) → M.V z) (v : OnBytes.Aim × Option β × Bool) (s1 : Hosts G) (s2 : M.σ) :
    fixed (ans1 (both (fun e : Empty => e.elim) g)) (((approvalLayer k fun o : OnBytes.Aim × Option β × Bool => OnBytes.tested o.1).comp M).last v (s1, s2)) =
      (lawWith (innerDist M (V₀ := Nothing) (fun e : Empty => e.elim) g) ((OnBytes.tested v.1 s1).via fun y =>
        (Prog.ask (Sum.inl y) Prog.ret : Prog (ByteMove G ⊕ Empty) (Two ByteMove.Reply Nothing) _)) s2).bind
        fun r => fixed (ans1 g) (M.last (v, r.1.1.getD (false, .shareModQ 0 0), r.1.2) r.2) := by
  refine (fixed_comp_last' (approvalLayer k fun o : OnBytes.Aim × Option β × Bool => OnBytes.tested o.1) M (fun e => e.elim) g v s1 s2).trans ?_
  have hq : (approvalLayer k fun o : OnBytes.Aim × Option β × Bool => OnBytes.tested o.1).last v s1 =
      (fun r => (v, r.1.getD (false, .shareModQ 0 0), r.2)) <$> ((OnBytes.tested v.1 s1).via fun y => .ask (.inl y) .ret) := by
    show ((fun r => (v, r.1.getD (false, .shareModQ 0 0), r.2)) <$> OnBytes.tested v.1 s1).via _ = _
    exact via_fmap' _ _ _
  rw [hq, distWith_fmap, map_bind']
  rfl

theorem last_pt (k : Kit G) (level : ℕ) (X : Tables) (a : OnBytes.Aim) (x : Out G) (y : Played G × ByteBlame.CoordRuns G)
    (hxy : Coordinator.Reads x y) (b b' : Bool) (ov : Bool × Win) (held : Hosts G) (s : (onBytes k (lostOn level)).σ) :
    fixed (ans1 (tabOn k (lostOn level) X)) ((onBytes k (lostOn level)).last ((a, some x, b), ov, held) s) true ≤
      fixed (ans1 (tabOn k (lost level) X)) ((OnBytes.game k level).last ((a, some (acct y), b'), ov, held) s) true := by
  have e1 := fixed_onBytes_last k (lostOn level) X ((a, some x, b), ov, held) s
  have e2 : fixed (ans1 (tabOn k (lost level) X)) ((OnBytes.game k level).last ((a, some (acct y), b'), ov, held) s) =
      (fixed (fun z => X.ora z) (lost level ((a, some (acct y), b'), ov, held) s.1.2.2.2)).map fun c =>
        c || decide (Unequal s.1.1 s.2.1 ∨ ¬ Matches s.1.1 (s.1.2.2.2.stored.map fun y => (y.1, y.2.1))) :=
    (fixed_fmap _ _ _).trans (congrArg _ (fixed_onBytes_last k (lost level) X _ s))
  rw [e1, e2]
  by_cases hm : BlameFailsOn level x s.1.2.2.2
  · have he : Ends (BlameFails level) (acct y) s.1.2.2.2 := hm.2 y hxy
    rw [lost_true level X _ _ (acct y) rfl he, PMF.pure_map, Bool.true_or]
    exact (PMF.coe_le_one _ _).trans (le_of_eq (PMF.pure_apply_self true).symm)
  · show (fixed (fun z => X.ora z) (pure (decide (BlameFailsOn level x s.1.2.2.2)) : Box.X Bool)) true ≤ _
    rw [decide_eq_false hm]
    show (PMF.pure false : PMF Bool) true ≤ _
    rw [PMF.pure_apply, if_neg (by decide)]
    exact zero_le

theorem last_le (k : Kit G) (level : ℕ) (X : Tables) (a : OnBytes.Aim) (x : Out G) (y : Played G × ByteBlame.CoordRuns G)
    (hxy : Coordinator.Reads x y) (b b' : Bool) (t : (whole k level).σ) :
    fixed (tabAns (tabW k level X)) ((whole k level).last (a, some x, b) t) true ≤
      fixed (tabAns (tabG k (lost level) X)) ((wholeOne k level).last (a, some (acct y), b') t) true := by
  rw [tabW_eq, tabG_ans]
  show fixed _ (((approvalLayer k fun o : EndOn G => OnBytes.tested o.1).comp (gameOn k level)).last (a, some x, b) (t.1, t.2)) true ≤
    fixed _ (((approvalLayer k fun o : End G => OnBytes.tested o.1).comp (OnBytes.game k level)).last (a, some (acct y), b') (t.1, t.2)) true
  refine (congrArg (fun p : PMF Bool => p true) (fixed_gate_last k (gameOn k level) (tabOn k (lostOn level) X)
    (a, some x, b) t.1 t.2)).le.trans (le_trans ?_ (congrArg (fun p : PMF Bool => p true) (fixed_gate_last k (OnBytes.game k level)
      (tabOn k (lost level) X) (a, some (acct y), b') t.1 t.2)).ge)
  rw [PMF.bind_apply, PMF.bind_apply]
  have hμ : innerDist (gameOn k level) (V₀ := Nothing) (fun e : Empty => e.elim) (tabOn k (lostOn level) X) =
      innerDist (OnBytes.game k level) (V₀ := Nothing) (fun e : Empty => e.elim) (tabOn k (lost level) X) := by
    funext u s; rcases u with u | e
    · show fixed (ans1 (tabOn k (lostOn level) X)) ((onBytes k (lostOn level)).host u s) =
        fixed (ans1 (tabOn k (lost level) X)) ((onBytes k (lost level)).host u s)
      rw [onBytes_host_eq k (lostOn level) (lost level)]
      congr 1
      funext z; rcases z with e | (e | e | z) | f | e <;> first | exact e.elim | rfl
    · exact e.elim
  refine ENNReal.tsum_le_tsum fun r => mul_le_mul' (le_of_eq (by rw [hμ]; rfl)) ?_
  exact last_pt k level X a x y hxy b b' _ _ r.2
end Refine.MoulinMajorityFull.Level
