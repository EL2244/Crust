import Twins.BudgetRows
import Twins.LastStepAnchor
import Twins.NameOrder
import Twins.StepUnfolding
import Twins.InterleavedRuns
import Twins.ProofReadout
import Twins.JudgeNoRecord
import Twins.UnfoldingSmallParts
import Twins.LightTwins
import Twins.HistorySetUp
import Twins.SetUpBudget
import Twins.NestedTwinsWords
import Twins.FinderForgerLight
import Twins.FinderSetup
import Twins.JoinFurtherTables
import Twins.LightSimulatedExtraction
import Twins.HistoryEventBound
import Twins.ToyRare
import Twins.ToyHistoryFormats
import Twins.ToyJoins
import Twins.ToyLightSignedBranch
import Twins.ToyFourTwinsRuns
import Twins.ToyNestedTwin
import Twins.JudgeHistoryToy
import Twins.JudgeConcedes
import Twins.ToyBranchSplices
import Twins.ToyFourTwinsHistory
import Twins.FinderForgerToy
/-! # Statements of the twin theorems. -/
open Classical LazyTwins LazyTwins.Sys
namespace TwinResults
variable {T : Ty} {S : Sys T} {b : Com T} {D D' D0 E : L T}

/-! ## Facts that involve no chance -/
theorem order_unique (h : Free S.Clash D) {p q} (a : p ∈ D) (b : q ∈ D) (f : S.cls p.1 ≠ .free) (c : S.cls p.1 = S.cls q.1)
    (g : S.dg p.2 = S.dg q.2) : p = q := uniq h a b f c g
theorem order_named (h : Free S.Clash D) {c v e c' v' e'} (m : (c, v) ∈ D) (p : S.parse c = some e) (m' : (c', v') ∈ D)
    (p' : S.parse c' = some e') (a : S.Arm (S.find D) e (e'.cls, S.dg v')) : (c', v') ∈ older D c :=
  named_older h m p m' p' a
/-- readings of proof steps and of fold steps, defined or not, are those at the call -/
theorem order_readings (h : Free S.Clash D) {c v n g m} (a : (c, v) ∈ D) : let f := S.find D; let f₀ := S.find (older D c)
    (∀ d, S.parse c = some (.step (.inl d) n g m) →
      chn f (.inl d) (S.sideP f d) n g = chn f₀ (.inl d) (S.sideP f₀ d) n g ∧ S.sideP f d n g m = S.sideP f₀ d n g m) ∧
    ∀ d, S.parse c = some (.step (.inr d) n g m) →
      chn f (.inr d) (S.sideF f d) n g = chn f₀ (.inr d) (S.sideF f₀ d) n g ∧ S.sideF f d n g m = S.sideF f₀ d n g m :=
  ⟨fun d p => let A := agree_at h a p
    ⟨A.chn (A.sideP d) fun j e => .inr (.inl ⟨j, e, rfl⟩), A.sideP _ _ _ _ fun _ => .inr⟩,
   fun d p => let A := agree_at h a p
    ⟨A.chn (A.sideF d) fun j e => .inr (.inl ⟨j, e, rfl⟩), A.sideF _ _ _ _ fun _ => .inr⟩⟩
theorem order_opened (k : S.Keys D) (h : Free S.EvLast D) {u o W z} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (az : S.At D u (S.len u.id) z) (t : S.Opened (get D) u.id (S.Lam u.id W)) :
    S.Opened (get (upto D z)) u.id (S.Lam u.id W) := Sys.anchor_older k h a tb az t
theorem cell_count (H : S.SoundBoth b) (K : S.Keys D) {I k} (a : S.AddsOn I k) {M u Rs r} (i : I u.id)
    (x : Ends (S.TVBoth b M u Rs) D r E) (s : D' <:+ E) (f : Free S.EvLast D'.tail) : S.size D' ≤ S.size D + k + 1 :=
  cell_count_last H K a i x s f
theorem readout_sat (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o} (a : S.Semi D u o) :
    (b.com u.id → ∃ W ∈ S.tab D u, S.Sat D u W) ∧ ∀ y, run (get D) (S.fit b (S.link u o.2) y) = some () →
      ∃ W ∈ S.tab D u, S.Sat D u W ∧ S.Lam u.id W = S.gw u.id y := Sys.readout_table H k h a
theorem readout_fold_true (H : S.Base) (k : S.Keys D) (h : Free S.Ev D) {i rk w ks out} (kw : w.key = S.reg)
    (v : ∀ c ∈ ks, S.leaf c.id = false ∧ run (get D) (S.ver S.reg c) = some (out c))
    (a : run (get D) (S.fold i rk w ks out) = some ()) (ac : S.tru (S.accCl i w.acc)) : ∀ c ∈ ks, S.True' c (out c).2 :=
  foldout H k h kw v a ac
theorem children_opened (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u o W} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (va : S.Sat D u W) (t : S.Opened (get D) u.id (S.Lam u.id W)) : ∃ z, S.FineLast D u W z ∧
    ∀ c ∈ (S.frame u.id W).kids, (∃ r, S.Semi D c r) ∧ ∀ y, S.At D c (S.len c.id) y → (get (older D z) y).isSome :=
  (Sys.children_step H k h a tb va t).imp fun _ x => ⟨x.1, fun c m => ⟨(x.2 c m).1, fun y e => ((x.2 c m).2 y e).1⟩⟩
variable [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ}
  {a k q n Q : ℕ} {α : Type} {P : P T α}
/-! ## Each row alone, at all Q; then their sum -/
theorem budget_rows (R : S.RareRows fam p ε t εf a) (f : Free S.Ev D0) :
    (∀ D c v, S.Ev D c v ↔ ((((∃ j, S.RowN S.BadCoin fam j D c v) ∨ S.RowF S.BadCoin D c v) ∨ S.RowH D c v) ∨ S.RowR D c v) ∨ S.RowL D c v) ∧
    (∀ j, pr P D0 (S.Hits (S.RowN S.BadCoin fam j) Q) ≤ Q * ε j + (t j + 1) / 4 * Q ^ 2 * p) ∧
    pr P D0 (S.Hits (S.RowF S.BadCoin) Q) ≤ Q * εf + (a + 1) / 4 * Q ^ 2 * p ∧ pr P D0 (S.Hits S.RowH Q) ≤ Q ^ 2 / 2 * p ∧
    pr P D0 (S.Hits S.RowR Q) ≤ Q ^ 2 / 2 * p + Q * p ∧ pr P D0 (S.Hits S.RowL Q) ≤ Q ^ 2 / 2 * p + Q * (p + p ^ 2) :=
  have X := stepEv_badCoin R fun D _ => D; have i := rows_iff R X
  ⟨i, fun j => rowN R X j (f.mono fun D c v e => (i D c v).2 (.inl (.inl (.inl (.inl ⟨j, e⟩))))),
    rowF R X (f.mono fun D c v e => (i D c v).2 (.inl (.inl (.inl (.inr e))))),
    rowH R (f.mono fun D c v e => (i D c v).2 (.inl (.inl (.inr e)))), rowR R (f.mono fun D c v e => (i D c v).2 (.inl (.inr e))),
    rowL R (f.mono fun D c v e => (i D c v).2 (.inr e))⟩
theorem budget_sum (R : S.RareRows fam p ε t εf a) (f : Free S.EvLast D0) (s : S.Upto S.EvLast P D0 Q) :
    pr P D0 (fun E => ¬ Free S.EvLast E) ≤ kapRows p ε t εf a Q + Q * p := eventLast_le R f s

/-! ## The unfolding theorem. Gates are whatever pairs lists; b says which ids are committed. The last term is δ_K. -/
section
variable {U : HTy} {Hs : List (HSys T U)} {εh : ℝ} (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include e0 RH
/-- **The twin, whole**: light, tau uniform, set-up, q calls, n runs of TV, history formats. -/
theorem twin_verifier_light {Sec Tau : Type} [Fintype Sec] [Fintype Tau] [Nonempty Tau] (F : Sec → Tau)
    (su : Tau → Sys.P T α) (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (sec : T.Id → T.W → Sec)
    (A : Tau → L T → WorldMemo T) (hyp : ∀ τ D, (Sy τ D).Light (bd τ D) Hs (fun i W => F (sec i W) = τ) ∧
      (Sy τ D).RareRows fam p ε t εf a ∧ (A τ D).Cheap (Sy τ D) k ∧ (A τ D).Bound q n)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → ∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) :
    (avg fun τ => ex (fun _ D0 => pr ((A τ D0).prog (Sy τ D0) (bd τ D0) ∅) D0 fun E =>
      ¬ (Sy τ D0).EndL (bd τ D0) Hs (fun i W => F (sec i W) = τ) D0 E) (su τ) []) ≤
      kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) + Fintype.card Sec / Fintype.card Tau +
      avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D := unfolding_light e0 F su Sy bd sec A hyp RH h0
end
theorem judge_bound_history : type_of% @judge_unfold_hist_setup := @judge_unfold_hist_setup
theorem twin_verifier_history_setup : type_of% @twin_verifier_hist_setup := @twin_verifier_hist_setup
theorem nested_twins_last : type_of% @nested_twins_end := @nested_twins_end
theorem judge_bound_light : type_of% @judge_unfold_light := @judge_unfold_light
theorem beside_sim_light : type_of% @Sys.beside_sim_light := @Sys.beside_sim_light
theorem splice_light : type_of% @Sys.splice_light := @Sys.splice_light
theorem delta_K : type_of% @keys_distinct := @keys_distinct
theorem supply_bound_light : type_of% @Sys.supply_light := @Sys.supply_light
theorem supply_bound_setup : type_of% @Sys.supply_setup := @Sys.supply_setup
theorem authority_bound_light : type_of% @Sys.authority_light := @Sys.authority_light
/-! Anchors at the record cell or at step 2, with and without history formats -/
theorem record_order : type_of% @four_setup := @four_setup
theorem record_order_history : type_of% @unfolding_hist_both := @unfolding_hist_both
/-! ## Joins over any twin. The reading hypotheses and the lemmas they use are premises. -/
variable {Ξ Γ Wt I K I' K' Rq An St Sec Pub Sd VK Ms Sg : Type} [Fintype Sec] [Nonempty Sec] {q' : ℕ} {κ adv : ℝ}
section
variable (su : Sec → Sys.P T (Pub × St)) (S : Pub → Sys T) (V0 : Pub → L T) (ev : Pub → L T → T.C → T.V → Prop)
  {acc : Pub → L T → Node T → Prop} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
  {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (h0 : 0 ≤ κ) (H : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ)
include h0 H
/-- δ: the chance that keys clash, an event shows in the set-up, or its public part V0 lacks a class entry -/
noncomputable abbrev δ : ℝ := setup su fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1
/-- The last term is the chance of one named machine: it runs the party, then the extractor on its own view. -/
theorem authority_bound (dv : St → Rq → Sys.P T (An × St)) (av : ∀ b s r, (S b).Avoids (dv s r))
    (d : ∀ b c, (S b).isApp c → (S b).parse c = none)
    (blocks : Γ → List (Node T)) (theft : Pub → Γ × List (Rq × An) → (T.C → Option T.V) → Prop)
    (h : I → K) (z : K) (f : Pub → Γ × List (Rq × An) → List (Row T) → Ξ → List I)
    (vf : Pub → VK → Ms → Sg → Sys.P T Unit) (fresh : Pub → List (Rq × An) → VK → Ms → Prop)
    (fg : Pub → Γ × List (Rq × An) → List (Row T) → Option (VK × Ms × Sg))
    (unsigned_root_forgery : ∀ b B x l y, (S b).Const B → G b B l y → (S b).Graph B (blocks x.1) l → (S b).Clean B → ¬ Break h z (f b x l y) →
      theft b x B → Forged (vf b) (fresh b) (fg b x l, x.2) B)
    (A : Pub → Game T.C T.V Rq An Γ) (hb : ∀ s o D, Ends (su s) [] (some o) D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ theft b x (get E)) ≤ κ + δ su S V0 ev +
      game su dv A (fun b x E => Break h z (f b x ((S b).gr E Q (blocks x.1)) (X b E))) +
      game su dv (fun b => (A b).forger (fun γ tr W => fg b (γ, tr) ((S b).gr W Q (blocks γ))) [] (V0 b))
        fun b x E => Forged (vf b) (fresh b) x (get E) :=
  authorityX su dv S V0 H av blocks _ _ fg _ (fun b x E k fr ds g _ l => (Classical.em _).imp_right fun n =>
    unsigned_root_forgery b _ x _ _ (k.const fr) g ds (clean (d b) (fr.mono (H b).covers)) n l) A h0 hb
variable (dv : St → T.Root → Sys.P T (Sg × St)) (av : ∀ b s r, (S b).Avoids (dv s r)) (Z : Pub → Signed T Sd VK Sg)
  (pl : ∀ b, (Z b).Plants (S b)) (A : Pub → Game T.C T.V T.Root Sg Γ)
  (hb : ∀ s o D, Ends (su s) [] (some o) D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q)
include av pl hb
theorem signed_branch (blocks : Γ → List (Node T)) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) ∧ (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) ≤ κ + δ su S V0 ev +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) :=
  signedX su dv S V0 Z pl H av blocks A h0 hb
theorem splice_signed (d : ∀ b c, (S b).isApp c → (S b).parse c = none)
    (blocks : Γ → List (Node T)) (spl : Pub → Γ × List (T.Root × Sg) → (T.C → Option T.V) → Prop)
    (h : I → K) (z : K) (f : Pub → Γ × List (T.Root × Sg) → List (Row T) → Ξ → List I)
    (pre : Pub → Γ × List (T.Root × Sg) → List (Row T) → Ξ → (T.C → Option T.V) → Prop)
    (Ap : ∀ b B x l y, (S b).Const B → G b B l y → (Z b).End (S b) B (blocks x.1) l (x.2.map (·.1)) → (S b).Clean B →
      ¬ Break h z (f b x l y) → spl b x B → pre b x l y B) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ spl b x (get E)) ≤ κ + δ su S V0 ev +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F (fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E)) +
      game su dv A (fun b x E => Break h z (f b x ((S b).gr E Q (blocks x.1)) (X b E))) +
      game su dv A (fun b x E => pre b x ((S b).gr E Q (blocks x.1)) (X b E) (get E)) :=
  (game_or su dv A fun b x E a => by_contra fun n => by
    simp only [not_or, not_and, not_forall, not_not] at n
    obtain ⟨k, fr, g, e⟩ := n.1 a.1
    exact n.2.2 (Ap b _ x _ _ (k.const fr) g e (clean (d b) (fr.mono (H b).covers)) n.2.1 a.2)).trans
    (add_le_add (add_le_add (signedX su dv S V0 Z pl H av blocks A h0 hb) le_rfl) le_rfl)
end
/-! ## Non-vacuity -/
theorem toy_rare : type_of% @Toy.rare := @Toy.rare
theorem history_closed_both : type_of% @HistoryToy.closed_both := @HistoryToy.closed_both
theorem join_closed_authority : type_of% @JoinToy.closed_authority := @JoinToy.closed_authority
theorem join_closed_signed : type_of% @JoinToy.closed_signed := @JoinToy.closed_signed
theorem join_closed_splice : type_of% @JoinToy.closed_splice := @JoinToy.closed_splice
theorem light_closed_signed : type_of% @LightBranchToy.closed_signed := @LightBranchToy.closed_signed
theorem joint_sound : type_of% @Joint.sound := @Joint.sound
theorem joint_honest : type_of% @Joint.honest := @Joint.honest
theorem nested_closed : type_of% @NestedToy.closed := @NestedToy.closed
theorem binding_closed_judge_norec : type_of% @BindingToy.closed_judge_norec := @BindingToy.closed_judge_norec
theorem binding_concedes : type_of% @BindingToy.concedes := @BindingToy.concedes
theorem joint_closed_sim : type_of% @Joint.closed_sim := @Joint.closed_sim
theorem joint_history_honest : type_of% @JointHistory.honest := @JointHistory.honest
theorem joint_history_closed_light : type_of% @JointHistory.closed_light := @JointHistory.closed_light
theorem joint_history_closed : type_of% @JointHistory.closed_hist := @JointHistory.closed_hist
theorem joint_closed_supply_light : type_of% @Joint.closed_supply_light := @Joint.closed_supply_light
theorem joint_closed_authority_light : type_of% @Joint.closed_authority_light := @Joint.closed_authority_light
theorem joint_history_closed_supply : type_of% @JointHistory.closed_supply_full := @JointHistory.closed_supply_full
end TwinResults
