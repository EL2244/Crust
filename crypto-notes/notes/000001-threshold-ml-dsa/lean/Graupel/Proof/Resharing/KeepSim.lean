import Graupel.Proof.Resharing.KeepInv
open Common.Hop Graupel.Proof Graupel.Proof.Two.Weights
/-! # Graupel across resharing: the simulation under the layer into the box of weights -/
noncomputable section
namespace Graupel.Reshare.Keep
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Reshare.Out Graupel.Reshare.Runs
open Graupel.Proof.Two.Weights (Drawn decode eps)
open Graupel.Proof.Weights (Entries Ora)
open Common (Layer Game Gains Sends onBelow)
open Common.Hop (val)
open Common (avg avg_pure)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
  (G : (z : Beside L kem.CT ⊕ Ora box) → Joint' L kem.CT z) {table : Table} {key : RQ}
attribute [local irreducible] rings

/-! ## The simulation -/
variable (F C moment table key) in
def Rel (w : Left F) (s : Right F × Held) : Prop :=
  s.1.1 = w ∧ s.1.2.1 = key ∧ Inv F C G table key w s.1.2.2 s.2
theorem step_le (x : Move (scheme F)) (w s) (Φ Φ' : _ → ℝ≥0∞) (h : Rel F C G table key w s)
    (le : ∀ r w' s', Rel F C G table key w' s' → Φ (r, w') ≤ Φ' (r, s')) :
    avg (fixed (pulled G) (Out.hosting F cell (keeping F C 2) x w)) Φ ≤
      Hop.val (lower G) (fun r t => Φ' (r.1, r.2, t)) (hosted F C x s.1) s.2 := by
  obtain ⟨⟨_, _, pts⟩, t⟩ := s
  obtain ⟨rfl, rfl, inv⟩ := h
  dsimp only at inv ⊢
  rename_i w key
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · obtain ⟨t', g, -, e⟩ := val_down G false (.inl z) t
    refine le_of_le_of_eq ?_ ((Hyb.val_map ..).trans (e _)).symm
    exact (avg_pure ..).trans_le (le _ _ (_, t') ⟨rfl, rfl, inv.grows g⟩)
  rotate_left
  · refine le_of_le_of_eq ?_ (Hyb.val_pure _ _ (none, w, key, pts) t).symm
    exact (avg_pure ..).trans_le (le _ _ (_, t) ⟨rfl, rfl, inv⟩)
  · exact x.elim
  by_cases ok : Allowed F w.1.log i r x
  swap
  · simp only [hosted, Out.hosting, ok, false_and, dif_neg, not_false_eq_true, if_false]
    refine le_of_le_of_eq ?_ (Hyb.val_pure _ _ (none, w, key, pts) t).symm
    exact (avg_pure ..).trans_le (le _ _ (_, t) ⟨rfl, rfl, inv⟩)
  have hi : i ∉ C := fun u => ok.1 ((inv.tidy.corrupt i).2 u)
  have host : Out.hosting F cell (keeping F C 2) (.step i r x) w = ended F w i r x <$> stepping F cell (keeping F C 2) w i r x :=
    if_pos ok
  by_cases add : ∃ a, Adds (w.1.core i) r x a
  · have u := (And.intro ok add).2.choose_spec
    refine le_of_le_of_eq ?_ (congrArg (Hop.val _ _ · t) (dif_pos ⟨ok, add⟩)).symm
    rw [host, fixed_map, avg_map, adding_eq u, fixed_bind, Hyb.avg_bind', Hyb.val_bind]
    refine via_le G true _ fun z mz t' g => ?_
    have hid := (paths_support hi _ _ _ _ inv.hid (paths_all _) z mz).2
    obtain ⟨_ | s, z⟩ := z
    · refine le_of_le_of_eq ?_ (Hyb.val_pure ..).symm
      refine (avg_pure ..).trans_le (le _ _ (_, t') ⟨rfl, rfl, (inv.grows g).plain ok ?_
        (fun _ _ _ _ _ e => nomatch (run_put _).symm.trans e) fun _ _ _ _ ⟨_, e, _⟩ => nomatch u.1.symm.trans e⟩)
      rw [adding_eq u, fixed_bind]
      exact (PMF.mem_support_bind_iff ..).2 ⟨_, mz, (PMF.mem_support_pure_iff ..).2 rfl⟩
    dsimp only [Option.elim] at hid ⊢
    rw [keeping_bytes hi hid, Text.map_twice, fixed_map, avg_map, Hyb.val_map, val_bytes]
    refine (congrArg (avg · _) (PMF.bind_pure _)).trans_le (avg_le_avg fun b mb => le _ _ (_, _) ⟨rfl, rfl, inv.pub ▸
      (inv.grows g).adds ok u ?_⟩)
    rw [adding_eq u, fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, mz, ?_⟩
    dsimp only [Option.elim]
    rw [keeping_bytes hi hid, Text.map_twice, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨b, (PMF.mem_support_bind_iff ..).2 ⟨b, mb, (PMF.mem_support_pure_iff ..).2 rfl⟩, rfl⟩
  refine le_of_le_of_eq ?_ (congrArg (Hop.val _ _ · t) (dif_neg fun u => add u.2)).symm
  rw [Hyb.val_map, host, Hop.via_map, Hyb.val_map, fixed_map, avg_map]
  by_cases five : ∃ o d p z, Weighs (w.1.core i) r x o d p z
  swap
  · exact via_le G true _ fun y my t' g => le _ _ (_, t') ⟨rfl, rfl, (inv.grows g).plain ok my (fun a => (add a).elim) fun _ _ _ _ u =>
      (five ⟨_, _, _, _, u⟩).elim⟩
  obtain ⟨o, d, p, z, u⟩ := five
  obtain ⟨t', g, read, e⟩ := val_down G true (.inl (.inr (d, z))) t
  have whole := weighing_eq (C := C) u
  rw [whole, Hop.via_bind, Hyb.val_bind]
  erw [via_call, e]
  refine le_of_eq_of_le (by rfl) (via_le G true _ fun y my t'' g' => ?_)
  refine le _ (next F w i r x y) (_, t'') ⟨rfl, rfl,
    ((inv.grows (g.trans g')).plain ok (whole ▸ my) (fun a => (add a).elim) ?_)⟩
  rintro o' d' p' z' ⟨_, a, b, -⟩ c hc m
  obtain ⟨_, a', b', -⟩ := u
  cases a.symm.trans a'
  cases b.symm.trans b'
  exact g'.2.2 (read _ _ rfl rfl hc ((g.trans g').2.1 ▸ m))
theorem inv_start (sized : Sized L) (k : Issued L kem × Out.Lasting L kem) (hk : ∃ g, k.2.2 = .start C 6 g) (κ : Keys)
    (a : Fin (L.t 0 - 1) → RQ) :
    let d : Table × (Party → RQ) := (κ.table, fun i => ringElement κ.ok + ∑ k : Fin (L.t 0 - 1), point i ^ (k.val + 1) • a k)
    opened (begun F C k.1 d).2.core 0 {j | j.val < L.t 0} = ringElement κ.ok ∧
      Inv F C G κ.table (ringElement κ.ok) ((begun F C k.1 d).2, k.2) (fun _ _ => none) (.start box) := by
  obtain ⟨g, e⟩ := hk
  have low := low_dealt (sized 0).1 (ringElement κ.ok) a
  have zero : ringElement κ.ok + ∑ k : Fin (L.t 0 - 1), (0 : ZQ) ^ (k.val + 1) • a k = ringElement κ.ok :=
    add_eq_left.2 (sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ (a j))
  refine ⟨(low _ (card_first ((sized 0).2.1.trans (sized 0).2.2)).ge 0).trans zero, tidy_begun .., e ▸ hid_start (by decide) g, rfl,
    fun _ => ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, fun _ _ => 0, fun _ => none, ?_, ⟨_, low, zero, fun _ => rfl⟩, nofun, nofun, nofun, ⟨.nil, nofun⟩, nofun, nofun, nofun,
      fun s _ ne st m => by simp [begun, cores, ne] at m⟩⟩
  have none : Begun (F := F) (begun F C k.1 (κ.table, fun i => ringElement κ.ok + ∑ k : Fin (L.t 0 - 1),
      point i ^ (k.val + 1) • a k)).2.log = fun _ _ => False := funext₂ fun _ _ => eq_false fun ⟨_, _, _, _, _, m⟩ => by simp [begun] at m
  rw [none, e]
  exact book_start ..
/-- The dealer's key is odd. -/
def odd : Prog (Beside L kem.CT ⊕ Ora box) (Joint' L kem.CT) Bool :=
  (fun κ => decide (¬ Good κ.table (ringElement κ.ok))) <$> keyGen.via fun z => call (Sum.inl (Sum.inl z))
def law : (z : Beside L kem.CT ⊕ Ora box) → PMF (Joint' L kem.CT z) :=
  _root_.Common.laws (_root_.Common.laws Oracle.dist fun c => c.2.dist) (Ora.law box)
theorem worth_le (sized : Sized L) (A : Adversary F) : fixed (pulled G) (stage F C cell (keeping F C 2) (starting C 6) A >>=
      judged F (split F (Both F))) true ≤
    (Game.fix ((toBox F C).comp (Weights.game box)) G).worth A + fixed G odd true := by
  have M : (Up.beside (fun z => G (.inl z)) ((Weights.game box).fix fun z => G (.inr z)).host) = lower G :=
    congrArg _ (funext₂ fun _ _ => Up.host_on ..)
  erw [Up.fix_comp, Up.Fix.worth, Up.first_under, Up.first_on, M]
  erw [fixed_pure, avg_pure, Hyb.val_map]
  have key (F' : Keys → ℝ≥0∞) : avg (fixed (pulled G) (keyGen.via fun z => cell (.inl z))) F' =
      avg (fixed G (keyGen.via fun z => call (Sum.inl (Sum.inl z)))) F' := by
    generalize keyGen = p
    induction p with
    | ret => rfl
    | draw _ _ ih => exact (Hyb.avg_bind' ..).trans ((congrArg _ (funext ih)).trans (Hyb.avg_bind' ..).symm)
    | ask _ _ ih => exact ih _
  let bad (y : Given F × Left F) : ℝ≥0∞ :=
    indB (decide (¬ Good y.2.1.log.pub.1 (opened y.2.1.core 0 {j | j.val < L.t 0})))
  have shape (y) (m : y ∈ (fixed (pulled G) (Out.opening F C cell (starting C 6))).support) : Inv F C G y.2.1.log.pub.1
      (opened y.2.1.core 0 {j | j.val < L.t 0}) y.2 (fun _ _ => none) (.start box) := by
    refine Graupel.Out.leaves_fixed _ (P := fun y : Given F × Left F => Inv F C G y.2.1.log.pub.1
      (opened y.2.1.core 0 {j | j.val < L.t 0}) y.2 (fun _ _ => none) (.start box)) ?_ y m
    refine leaves_bind (P := fun k => ∃ g, k.2.2 = .start C 6 g) (leaves_map _ fun _ => ⟨_, rfl⟩) fun k hk => ?_
    refine Text.leaves_then (Text.leaves_via (P := fun d => ∃ (κ : Keys) (a : Fin (L.t 0 - 1) → RQ),
      d = (κ.table, fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k)) ?_ _) ?_
    · exact leaves_bind (leaves_true _) fun κ _ a => ⟨κ, a, rfl⟩
    · rintro _ ⟨κ, a, rfl⟩
      have := inv_start (F := F) G sized k hk κ a
      exact this.1.symm ▸ this.2
  have avg_le {β : Type} (p : PMF β) {f : β → ℝ≥0∞} {c} (h : ∀ b, f b ≤ c) : avg p f ≤ c :=
    (avg_le_avg fun b _ => h b).trans_eq (Hyb.avg_const ..)
  have rare : avg (fixed (pulled G) (Out.opening F C cell (starting C 6))) bad ≤ fixed G odd true := by
    rw [Out.opening, starting, Text.map_then, fixed_bind, Hyb.avg_bind', odd, fixed_map, map_true]
    refine avg_le _ fun k => ?_
    rw [fixed_map, avg_map, dealt, Hop.via_bind, fixed_bind, Hyb.avg_bind', key]
    refine avg_le_avg fun κ _ => (Hyb.avg_bind' ..).trans_le (avg_le _ fun a => (avg_pure ..).trans_le (le_of_eq ?_))
    exact congrArg (fun x => indB (decide (¬ Good κ.table x)))
      (inv_start (F := F) G sized (_, k, _) ⟨_, rfl⟩ κ a).1
  rw [stage, LawfulMonad.bind_assoc, fixed_bind, bind_true]
  refine le_trans ?_ (add_le_add_right rare _)
  refine tsub_le_iff_right.1 (le_trans (tsub_le_iff_right.2 ?_) (via_le G true _ (Φ := fun y => if Good y.2.1.log.pub.1
    (opened y.2.1.core 0 {j | j.val < L.t 0}) then fixed (pulled G) ((A y.1).serve (Out.hosting F cell (keeping F C 2)) y.2 >>=
      judged F (split F (Both F))) true else 0) fun y m t g => ?_))
  · rw [← Hyb.avg_add]
    refine avg_le_avg fun y _ => ?_
    split_ifs with u
    · exact le_self_add
    · exact (PMF.coe_le_one ..).trans (le_add_left (by simp [bad, u, indB]))
  split_ifs with good; swap; exact zero_le
  refine (fixed_run _ _ (fun f w => judged F (split F (Both F)) (f, w)) _ _).trans_le (val_le_rel (Rel F C G _ _) ?_
    (fun x w s Φ Φ' h le => (step_le G x w s Φ Φ' h le).trans_eq (M ▸ Up.avg_under
      ((Weights.game box).fix fun z => G (.inr z)) (toBox F C) (fun z => G (.inl z)) x s.1 s.2 Φ').symm) _ _ _
    ⟨rfl, rfl, (shape y m).grows g⟩)
  rintro f _ ⟨⟨w, _, pts⟩, t⟩ ⟨rfl, rfl, inv⟩
  refine le_of_le_of_eq ?_ ((Hyb.val_pure ..).trans (Up.fin_on ..)).symm
  have last {a : Bool} {b : Prop} {_ : Decidable b} (h : a → b) : PMF.pure a true ≤ PMF.pure (a && decide b) true := by
    cases a
    exacts [le_rfl, by rw [decide_eq_true (h rfl)]; exact le_rfl]
  refine last fun u => ?_
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 u).1
  exact inv.won sized good this.2 this.1
theorem weighed (sized : Sized L) (A : Adversary F) : Game.chance ((players F C (split F (Both F))).comp (named F C 2 sound)) A ≤
    (Weights.game box).chance ((toBox F C).run A) + (2 ^ (-1248 : ℝ) + 2 ^ (-480000 : ℝ)) := by
  have : ∀ z, Countable (Joint' L kem.CT z) := by
    rintro ((z | c) | _ | _)
    exacts [inferInstanceAs (Countable z.Ans), inferInstanceAs (Countable c.2.Ans), inferInstanceAs (Countable Two.Weights.Drawn),
      inferInstanceAs (Countable Two.Weights.Drawn)]
  let e : Oracles ⊕ Spot L kem.CT → Beside L kem.CT ⊕ Ora box
    | .inl (.inl z) => .inl (.inl z) | .inl (.inr c) => .inr (sorted c) | .inr c => .inl (.inr c)
  let m : (z : _) → Joint' L kem.CT (e z) → Cells L kem.CT z
    | .inl (.inl _) => id | .inl (.inr c) => back (sorted c) | .inr _ => id
  have inj : Injective e := by
    rintro ((_ | _) | _) ((_ | _) | _) h <;> simp only [e, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    exacts [h, sorted_inj h, h]
  have laws (z) : (law (e z)).map (m z) = Cells.law z := by
    rcases z with (z | c) | c
    exacts [PMF.map_id _, by simp only [e, m]; cases sorted c <;> exact PMF.map_id _, PMF.map_id _]
  have rare : lazy (law (L := L) (kem := kem)) odd (fun _ => none) true ≤ .ofReal (2 ^ (-1248 : ℝ)) + 2 ^ (-480000 : ℝ) := by
    rw [odd, lazy_map]
    erw [Moment.tables.1 _ _ _ _ _ Oracle.dist law (fun z => .inl (.inl z)) (fun _ v => v) keyGen (fun _ _ h => by cases h; rfl)
      fun _ => PMF.map_id _]
    refine le_trans (le_of_eq ?_) (odd_le E)
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun κ => by simp)
  have two : (2 : ℝ≥0∞) ^ (-480000 : ℝ) = .ofReal (2 ^ (-480000 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [two, ← ENNReal.ofReal_add (by positivity) (by positivity)] at rare
  rw [named_chance, ← chance_comp, chance_eq, ← Moment.tables.1 _ _ _ _ _ _ law e m _ inj laws]
  refine le_trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_)
    ((ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).trans_le
      (add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (by positivity) rare)))
  refine (lazy_le law _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  have pull : (fun z => m z (G (e z))) = pulled G := funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
  rw [Up.fixed_via, pull, one_mul, add_zero]
  exact (worth_le G sized A).trans (add_le_add (Up.worth_on ..).le le_rfl)
end Graupel.Reshare.Keep
