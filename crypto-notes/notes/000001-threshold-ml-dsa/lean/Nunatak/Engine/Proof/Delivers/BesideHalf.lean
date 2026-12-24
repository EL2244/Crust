import Nunatak.Engine.Proof.Delivers.Flipped
import Nunatak.Engine.Proof.Delivers.OneLane
import Nunatak.Engine.Proof.Delivers.Refused
import Nunatak.Engine.Proof.Facts.Holds
/-! # The test of a signer's proof refuses a false half

One flipped bit makes a relation false in one lane alone. The tables read no oracle, so the weights are uniform given them,
and the test fails unless the weighted gap of that lane is zero. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T

section Point
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem mean_point_table (x : Z) (B : V x → Prop) (p : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α) (T : Tab V) :
    mean (lawWith (Bound.rh ν) p T) (fun r => ind (∃ v ∈ r.2 x, B v)) ≤
      (T x).elim (mean (ν x) fun v => ind (B v)) fun v => ind (B v) := by
  induction p generalizing T with
  | ret a =>
    refine (mean_pure _ _).trans_le ?_
    cases e : T x with
    | none => rw [ind_neg (by simp [e])]; exact zero_le
    | some v => exact ind_mono fun ⟨w, e', h⟩ => Option.some.inj (e.symm.trans e') ▸ h
  | draw l k ih => exact (mean_bind l _ _).trans_le (mean_le _ fun b _ => ih b T)
  | ask y k ih =>
    rcases y with e | z
    · exact e.elim
    refine (mean_bind (ro ν z T) _ _).trans_le ((mean_mono _ fun r _ => ih r.1 r.2).trans ?_)
    cases hz : T z with
    | some v => rw [ro_some ν hz, mean_pure]
    | none =>
      rw [ro_none ν hz, mean_map]
      by_cases e : z = x
      · subst e; simp [hz]
      · exact mean_le _ fun v _ => by dsimp only; rw [update_of_ne (Ne.symm e)]
/-- If a property holds on every path whenever the value at a new point `x` is not in `B`, it fails with at most the chance of `B`. -/
theorem mean_point_le (x : Z) (B : V x → Prop) {P : α → Prop} {p : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α}
    {T : Tab V} (hT : T x = none) (h : ∀ o : (z : Z) → V z, (∀ z v, T z = some v → o z = v) → ¬ B (o x) → On o P p) :
    mean (lawWith (Bound.rh ν) p T) (fun r => ind (¬ P r.1)) ≤ mean (ν x) fun v => ind (B v) := by
  by_cases all : ∀ v, B v
  · refine (mean_ind_le_one _ _).trans (le_mean _ fun v _ => (ind_pos (all v)).ge)
  obtain ⟨v₀, h0⟩ := not_forall.1 all
  have key := mean_point_table ν x B p T
  rw [hT] at key
  refine le_trans (mean_mono _ fun r hr => ind_mono fun hn => by_contra fun good => hn ?_) key
  obtain ⟨grow, path⟩ := on_of_mem ν hr
  let o : (z : Z) → V z := fun z => (r.2 z).getD (update (fun z => (ν z).support_nonempty.choose) x v₀ z)
  have ho : ∀ z v, r.2 z = some v → o z = v := fun z v e => by simp [o, e]
  refine path o P ho (h o (fun z v e => ho z v (grow z v e)) fun hb => ?_)
  cases e : r.2 x with
  | none => exact h0 (by simpa [o, e] using hb)
  | some v => exact good ⟨v, e, ho x v e ▸ hb⟩
end Point

/-- The relations of lane `x` hold on the tables if they hold at each coordinate of that lane. -/
theorem lane_holds (rq : Request) (rel₁ rel₂ : Facts.Family) (sh : Side → List ℕ) (h₁ : rel₁.Shaped sh) (h₂ : rel₂.Shaped sh)
    {x : ℕ} (hx : x < 16) (h : ∀ (s : Side) (k : Fin cap), k.val < rq.plan.items s → ∀ c : Fin s.coords, c.val % 16 = x →
      List.Forall₂ Adder.Holds (rel₁ s k c) (rel₂ s k c)) {E : Type} [Field E] (φ : Bit →+* E) (w : ℕ → E) :
    Check.gap φ (batchTables rq rel₁).1 (batchTables rq rel₁).2.1 (batchTables rq rel₂).2.1 (batchTables rq rel₁).2.2
      (batchTables rq rel₂).2.2 w x = 0 := by
  have s₁ := fun x hx => Facts.lane_shape rel₁ sh h₁ rq.plan.fresh rq.plan.attempts.length x hx
  have s₂ := fun x hx => Facts.lane_shape rel₂ sh h₂ rq.plan.fresh rq.plan.attempts.length x hx
  have hlen (s : Side) (k : Fin cap) (c : Fin s.coords) : (rel₁ s k c).length = (rel₂ s k c).length := by
    simpa using congrArg List.length ((h₁ s k c).trans (h₂ s k c).symm)
  have side (s : Side) (m : ℕ) (hm : 16 * m = s.coords) : ∀ a ∈ (List.range (m * rq.plan.items s)).map (fun i => 16 * i + x),
      List.Forall₂ Adder.Holds (rel₁ s (split s a).1 (split s a).2) (rel₂ s (split s a).1 (split s a).2) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    refine h s _ ((Nat.mod_le _ _).trans_lt (Nat.div_lt_of_lt_mul ?_)) _ ?_
    · rw [← hm, mul_assoc]; omega
    · show (16 * i + x) % s.coords % 16 = x
      rw [Nat.mod_mod_of_dvd _ ⟨m, hm.symm⟩]; omega
  have key := (Facts.forall₂_holds_iff _ _ _ (s₁ x hx) (s₂ x hx)).1 (by
    rw [Facts.lane_eq _ _ _ _ _ hx, Facts.lane_eq _ _ _ _ _ hx,
      Adder.forall₂_append_iff (Facts.length_flatMap_eq _ _ _ fun c => hlen _ _ _),
      Facts.forall₂_flatMap_iff _ _ _ (fun a _ => hlen _ _ _), Facts.forall₂_flatMap_iff _ _ _ (fun a _ => hlen _ _ _)]
    exact ⟨side .nonce 80 rfl, side .commit 96 rfl⟩)
  unfold batchTables Check.gap
  obtain ⟨hpr, eu₁, el₁⟩ := Facts.tablesOf_eqs _ _ (s₁ 0 (by norm_num))
  obtain ⟨-, eu₂, el₂⟩ := Facts.tablesOf_eqs _ _ (s₂ 0 (by norm_num))
  rw [hpr]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  obtain ⟨hd, hm⟩ := Facts.div_mod_lane x _ j hj
  rw [el₁, el₂, hd, hm, Finset.sum_congr rfl fun t ht => by
    rw [eu₁, eu₂, (Facts.div_mod_lane x _ _ (Facts.slot_lt _ j t hj (Finset.mem_range.1 ht))).1,
      (Facts.div_mod_lane x _ _ (Facts.slot_lt _ j t hj (Finset.mem_range.1 ht))).2], key j hj, map_zero, mul_zero]

variable {F : Field₂} {M : EtaMac}
/-- A signer's relations at one coordinate hold exactly when its bits there are its honest halves. -/
theorem coord_iff (I : Inputs F M) (P : Part F M) (st : RunState F M) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    List.Forall₂ Adder.Holds (Adder.signerRel₁ s.shape I.me (I.loc P st s k c))
      (Adder.signerRel₂ s.shape I.me (I.indices st s k c).2 (I.openedOn st s k c) (I.sentOn st true s k c)) ↔
    ∀ p, s.shape.w ≤ p → p < s.shape.n →
      I.sentOn st true s k c p = halfAt s.shape (I.loc P st s k c) (I.indices st s k c).2 (I.openedOn st s k c) p := by
  rw [Adder.signerFixed s.shape I.me _ _ _ _ (shape_ok s) (Facts.w_lt_b s) (Facts.loc_one I P st s k c)]
  have sum (q) : I.openedOn st s k c q = I.sentOn st true s k c q + (I.openedOn st s k c q + I.sentOn st true s k c q) := by
    generalize I.sentOn st true s k c q = x
    generalize I.openedOn st s k c q = y
    revert x y; decide
  have step (p) (below : ∀ q < p, s.shape.w ≤ q →
      I.sentOn st true s k c q = halfAt s.shape (I.loc P st s k c) (I.indices st s k c).2 (I.openedOn st s k c) q) :=
    (Facts.bridge.1 s.shape _ _ _ (I.sentOn st true s k c) _ p fun q hq hw => ⟨sum q, below q hq hw⟩).2
  refine ⟨fun h p => ?_, fun h p hw hn => (h p hw hn).trans (step p fun q hq hwq => h q hwq (by omega))⟩
  induction p using Nat.strong_induction_on with
  | _ p ih => exact fun hw hn => (h p hw hn).trans (step p fun q hq hwq => ih q hq hwq (by omega)).symm

theorem total_congr {I I' : Inputs F M} (h : I.rq = I'.rq) : I.total = I'.total := by rw [total_cases, total_cases, h]
theorem field_fails (K : Known) {pr : List ℕ} (hpr : pr.sum ≤ Facts.maxSlots) {u v l₁ l₂ : ℕ → Bit} {w : ℕ → F.E} (st₁ : Stream F)
    (pv : F.E) (c : Coins F) {x : ℕ} (hx : x < 16) (h0 : Check.gap (Check.Field.ofBit F) pr u v l₁ l₂ w x ≠ 0)
    (h1 : ∀ y < 16, y ≠ x → Check.gap (Check.Field.ofBit F) pr u v l₁ l₂ w y = 0) :
    ¬ PassesAt pr u v l₁ l₂ st₁ pv w (points c) := by
  obtain ⟨e1, e2⟩ := K.sizes.2.2.2.1 F pr u v l₁ l₂ w st₁ pv (points c) hpr
  unfold PassesAt Check.Field.test Check.Field.pair₂
  rw [e2, funext e1]
  exact Check.fails_one_lane _ _ (K.sizes.2.2.2.2.2.2 F) _ (K.sizes.2.2.1 _ hpr).2.1 _ _ _ _ _ _ _ _
    (fun i => K.sizes.2.2.2.2.2.1 F _) hx h0 h1
theorem myHalf_part (I : Inputs F M) {P P' : Part F M} (st : RunState F M) (h : I.loc P st = I.loc P' st) :
    I.myHalf P st = I.myHalf P' st := by unfold Inputs.myHalf; rw [h]

namespace Ex
variable {e : Ex F M} {j : Signer} {δ : Opening .commit}
theorem hs_congr {e' : Ex F M} (h : ∀ j, (e.I j).myHalf (e.P j) = (e'.I j).myHalf (e'.P j)) (n : ℕ) : e.hs n = e'.hs n := by
  induction n with
  | zero => rfl
  | succ n ih => funext j; rw [hs, hs, ih, h]
theorem sent_fullc (K : Known) (s : Side) (k : Fin cap) (hk : k.val < e.rq.plan.items s) (c : Fin s.coords) (p : ℕ)
    (hw : s.shape.w ≤ p) (hn : p < s.shape.n) : (e.I j).sentOn (e.fullc j δ j) true s k c p =
      halfAt s.shape ((e.I j).loc (e.P j) (e.fullc j δ j) s k c) ((e.I j).indices (e.fullc j δ j) s k c).2
        ((e.I j).openedOn (e.fullc j δ j) s k c) p + if (e.I j).openingOf s p + 1 = e.T then δ k (wide s c) else 0 := by
  have ho := Facts.opening_lt_total (e.I j) s k hk p hn
  rw [e.total_eq] at ho
  rw [← Facts.myHalf_at (e.I j) (e.P j) _ s k hk c p hw hn, myHalf_below K.causal
    (fun y hy => by rw [fullc, only_true, getD_map_range _ (by omega), halfc_lt (by omega)])
    (fun y hy => by rw [fullc, only_false, getD_map_range _ (by omega), halfc_lt (by omega)])]
  unfold Inputs.sentOn
  rw [fullc, only_true, getD_map_range _ ho, halfc]
  by_cases h : (e.I j).openingOf s p + 1 = e.T
  · rw [if_pos ⟨rfl, h⟩, if_pos h]; rfl
  · rw [if_neg fun c => h c.2, if_neg h, add_zero]
theorem tables_eq (K : Known) : e.u j = batchTables e.rq (fun s k c => Adder.signerRel₁ s.shape j
      ((e.I j).loc (e.P j) (e.fullc j δ j) s k c)) ∧
    e.vc j δ = batchTables e.rq fun s k c => Adder.signerRel₂ s.shape j ((e.I j).indices (e.fullc j δ j) s k c).2
      ((e.I j).openedOn (e.fullc j δ j) s k c) ((e.I j).sentOn (e.fullc j δ j) true s k c) :=
  ⟨(K.causal.2.2 F M (e.I j) (e.P j) _ (e.fullc j δ j)).2.1, by
    unfold vc Inputs.secondTables; rw [decide_eq_true (show j = (e.I j).me from rfl)]; rfl⟩
variable {k : Fin cap} {c : Fin (Side.coords .commit)}
theorem other_lanes (K : Known) {x : ℕ} (hx : x < 16) (ne : x ≠ c.val % 16) (w : ℕ → F.E) :
    Check.gap (Check.Field.ofBit F) (e.u j).1 (e.u j).2.1 (e.vc j (Pi.single k (Pi.single c 1))).2.1 (e.u j).2.2
      (e.vc j (Pi.single k (Pi.single c 1))).2.2 w x = 0 := by
  obtain ⟨e1, e2⟩ := tables_eq (e := e) (j := j) (δ := Pi.single k (Pi.single c 1)) K
  rw [e1, e2]
  have sh := K.sizes.1 ((e.I j).loc (e.P j) (e.fullc j (Pi.single k (Pi.single c 1)) j)) j
  refine lane_holds e.rq _ _ _ (sh 0 0 0).2.2.1 (sh _ _ _).2.2.2 hx (fun s k' hk' c' hc' => ?_) _ w
  refine (coord_iff (e.I j) (e.P j) _ s k' c').2 fun p hw hn => ?_
  have : (Pi.single k (Pi.single c 1) : Opening .commit) k' (wide s c') = 0 := by
    by_cases h : k' = k
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_of_ne fun e0 => ne (by rw [← hc', ← e0]; rfl)]
    · rw [Pi.single_eq_of_ne h]; rfl
  rw [sent_fullc K s k' hk' c' p hw hn, this, ite_self, add_zero]
theorem not_holds (K : Known) (hk : k.val < e.rq.plan.attempts.length) :
    ¬ Facts.HoldsOn (e.u j) (e.vc j (Pi.single k (Pi.single c 1))) := by
  obtain ⟨e1, e2⟩ := tables_eq (e := e) (j := j) (δ := Pi.single k (Pi.single c 1)) K
  have sh := K.sizes.1 ((e.I j).loc (e.P j) (e.fullc j (Pi.single k (Pi.single c 1)) j)) j
  rw [e1, e2, K.lanes.2.1 e.rq _ _ _ (sh 0 0 0).2.2.1 (sh _ _ _).2.2.2]
  intro h
  have h1 := (coord_iff (e.I j) (e.P j) _ .commit k c).1 (h .commit k hk c) 17 (by decide) (by decide)
  rw [sent_fullc K .commit k hk c 17 (by decide) (by decide), if_pos (by rw [← e.total_eq j]; rfl),
    show wide .commit c = c from rfl, Pi.single_eq_same, Pi.single_eq_same] at h1
  exact one_ne_zero (add_eq_left.1 h1)
end Ex

namespace Ctx
variable {G : Ctx F M} {me : Signer} {rq : Request} {sd : Sid} (o o' : (x : Call F M) → Call.Reply F M x)
theorem inputs_indep (j : Signer) : (G.exTrue o rq sd).I j = (G.exTrue o' rq sd).I j := by
  have e (o) : (G.exTrue o rq sd).I j = ⟨G.a.2, rq, sd, j, G.seeds rq sd (pieceOf j), G.seeds rq sd 2,
      trueRoundings G.Fpr G.key rq.plan⟩ := by
    unfold Ex.I; rw [exOf_seed]; rfl
  rw [e, e]
theorem hs_indep (K : Known) (n : ℕ) : (G.exTrue o rq sd).hs n = (G.exTrue o' rq sd).hs n := by
  have e (j : Signer) : ((G.exTrue o rq sd).I j).myHalf ((G.exTrue o rq sd).P j) =
      ((G.exTrue o' rq sd).I j).myHalf ((G.exTrue o' rq sd).P j) := by
    funext st
    have e1 : ((G.exTrue o rq sd).I j).loc ((G.exTrue o rq sd).P j) st = (G.deal 0 rq sd).loc j :=
      Deal.loc_eq o (d := G.deal 0 rq sd) _ _ K (Deal.onPlan_zero _) j st
    have e2 : ((G.exTrue o' rq sd).I j).loc ((G.exTrue o' rq sd).P j) st = (G.deal 0 rq sd).loc j :=
      Deal.loc_eq o' (d := G.deal 0 rq sd) _ _ K (Deal.onPlan_zero _) j st
    rw [inputs_indep o o'] at e1 ⊢
    exact myHalf_part _ st (e1.trans e2.symm)
  exact Ex.hs_congr e n
/-- The tables of the corrupt signer's proof read no oracle. -/
theorem tables_indep (K : Known) (δ : Opening .commit) : (G.exTrue o rq sd).u me = (G.exTrue o' rq sd).u me ∧
    (G.exTrue o rq sd).vc me δ = (G.exTrue o' rq sd).vc me δ := by
  have hT : (G.exTrue o rq sd).T = (G.exTrue o' rq sd).T := by
    rw [← Ex.total_eq _ 0, ← Ex.total_eq _ 0, inputs_indep o o']
  have hh : (G.exTrue o rq sd).half = (G.exTrue o' rq sd).half := by
    funext j n
    rw [← Ex.hs_getD _ (Nat.lt_succ_self n), ← Ex.hs_getD _ (Nat.lt_succ_self n), hs_indep o o' K]
  refine ⟨(Deal.u_eq o (d := G.deal 0 rq sd) _ _ K (Deal.onPlan_zero _) me).trans
    (Deal.u_eq o' (d := G.deal 0 rq sd) _ _ K (Deal.onPlan_zero _) me).symm, ?_⟩
  unfold Ex.vc Ex.fullc Ex.halfc
  rw [hT, hh, inputs_indep o o']
theorem coins_true : (G.exTrue o rq sd).coins me = (G.seeds rq sd (pieceOf (1 - me)) sd).coins me := by
  unfold Ex.coins; rw [exOf_seed]; rfl

variable [EarlyRule] (W : World)
/-- If the weighted gap of a lane is not zero, the honest signer refuses the fifth level. -/
theorem on_flip (K : Known) (hG : G.c = ⟨rq.plan.roles (roleOf me), true⟩) {z : RState F M} {st : Protocol.State M}
    (h : Runs G.Fpr G.key z st rq.plan (1 - me)) (hsd : sd = o (.sid rq)) {k : Fin cap} {c : Fin (Side.coords .commit)}
    {u v : List ℕ × (ℕ → Bit) × (ℕ → Bit)} (hu : u = (G.exTrue o rq sd).u me)
    (hv : v = (G.exTrue o rq sd).vc me (Pi.single k (Pi.single c 1))) {x : ℕ} (hx : x < 16)
    (gx : Check.gap (Check.Field.ofBit F) u.1 u.2.1 v.2.1 u.2.2 v.2.2
      (ev o (weightsOf ((G.seeds rq sd (pieceOf (1 - me)) sd).coins me).1)) x ≠ 0) :
    On o (RefusedWith (fun x => (Inputs.levelsIn x).length = 4) z st)
      ((afterOpen me G.a.2 (G.prf rq (pieceOf me)) (G.prf rq 2) (trueRoundings G.Fpr G.key rq.plan) (flipLast k c) z.runs.length rq
        ((G.seeds rq sd (pieceOf (1 - me)) sd).requestTag (1 - me))).serve (G.eng W) (G.zOpen me z rq sd, st)) := by
  have H := honest_ex o K h.1 (trueOld_true (G := G) rq sd)
  have hc : G.c.At rq.plan.roles (roleOf me) := hG ▸ signer_at _ _
  refine on_afterOpen o W K (flipLast k c) (hG ▸ signer_alone _ _ (role_ne me).1) hc h hsd fun z' hz kz _ => ?_
  have ch : flipLast k c (G.liar me rq sd) = addLast (G.exTrue o rq sd).T (Pi.single k (Pi.single c 1)) := by
    rw [← Ex.total_eq _ 0, ← total_congr (I := G.liar me rq sd) (I' := (G.exTrue o rq sd).I 0) rfl]; rfl
  have hm := me.isLt
  obtain ⟨t1, t2, -⟩ := (G.exTrue o rq sd).levelTurn.2 _ hm
  refine on_refusal o W hc (by rw [ch]; exact shapely_addLast _ _) ((who_iff _ _).2 t1) (by omega)
    (fun k' hk' hj => by rw [ch]; exact Ex.takenc_early H hk' hj) (fun ht => ?_) hz kz ?_
  · rw [ch] at ht
    have pass := Ex.passes_of_takenc K H ht
    rw [← coins_true o] at gx
    subst hu hv
    obtain rfl : x = c.val % 16 := by_contra fun ne => gx (Ex.other_lanes K hx ne _)
    exact field_fails K (by rw [Ex.shape_u K me]; exact (K.sizes.2.1 _ _ h.1.1 h.1.2.2.1).2) _ _ _ hx gx
      (fun y hy ne => Ex.other_lanes K hy ne _) pass
  · rw [ch]
    exact (congrArg Cnt.l (Ex.cnt_trc₁ o _ (shapely_addLast _ _) _)).trans t2
end Ctx

theorem length_signerShape {f K : ℕ} (hf : f ≤ cap) (hK : K ≤ cap) : (Facts.laneShape f K Facts.signerShape).length ≤ relCap := by
  simp only [Facts.laneShape, Facts.signerShape, List.length_append, List.length_flatten, List.map_replicate, List.length_cons,
    List.sum_replicate, List.length_replicate, smul_eq_mul]
  norm_num at hf hK ⊢
  omega

theorem falseHalfRefused (K : Known) : FalseHalfRefused := by
  intro _ H expandA F M Fpr key a s piece me n plan k c z st h hk W
  let G : Ctx F M := ⟨⟨plan.roles (roleOf me), true⟩, a, s, piece, Fpr, key⟩
  have card : (Fintype.card F.E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold World.Pr Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top card) ?_).trans_eq (by simp)
  rw [← mean_ind_true, Env.law_map, mean_map]
  refine (Bound.mean_plain_aside H expandA _ fun r => ind (¬ RefusedWith (fun x => (Inputs.levelsIn x).length = 4) z st r)).trans_le ?_
  have e := G.serve_open (Bound.Wp H expandA) me a.2 (seedOf F M Fpr key plan.roles (pieceOf me)) (seedOf F M Fpr key plan.roles 2)
    (trueRoundings Fpr key plan) n (flipLast k c) st (Ctx.signer_alone _ _ (Ctx.role_ne me).2) (Ctx.takes_of_runs (G := G) h)
  refine (congrArg (fun q => mean (lawWith (Bound.rhW H expandA) q fun _ => none) fun r =>
    ind (¬ RefusedWith (fun x => (Inputs.levelsIn x).length = 4) z st r.1)) e).trans_le ?_
  rw [mean_lawWith_sample_seq]
  refine mean_le _ fun m _ => ?_
  have hp := requestOf_plan me plan n m
  generalize requestOf me plan n m = rq at hp ⊢
  subst hp
  refine (mean_lawWith_call_seq (Bound.rhW H expandA) _ (Sum.inr (.sid rq)) _ _).trans_le (mean_le _ ?_)
  rintro ⟨sd, T⟩ hr
  have hT := (mem_ro (ν F M) hr).1
  dsimp only at hT ⊢
  let o₀ : (x : Call F M) → Call.Reply F M x := fun x => (ν F M x).support_nonempty.choose
  let δ : Opening .commit := Pi.single k (Pi.single c 1)
  obtain ⟨u, hu⟩ : ∃ u, u = (G.exTrue o₀ rq sd).u me := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (G.exTrue o₀ rq sd).vc me δ := ⟨_, rfl⟩
  have sh : u.1 = Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.signerShape := hu ▸ Ex.shape_u K me
  have len : u.1.length ≤ relCap := sh ▸ length_signerShape h.1.1 h.1.2.2.1
  refine (mean_point_le (ν F M) (.weights ((G.seeds rq sd (pieceOf (1 - me)) sd).coins me).1) (fun w : Weights F => ¬ ∃ x < 16,
    Check.gap (Check.Field.ofBit F) u.1 u.2.1 v.2.1 u.2.2 v.2.2 (Check.weights w) x ≠ 0) (by rw [hT]; simp)
    fun o ho good => ?_).trans ?_
  · obtain ⟨e1, e2⟩ := Ctx.tables_indep (G := G) (me := me) (rq := rq) (sd := sd) o₀ o K δ
    obtain ⟨x, hx, gx⟩ := not_not.1 good
    exact Ctx.on_flip (G := G) o _ K rfl h (ho (.sid rq) sd (by rw [hT]; simp)).symm (hu.trans e1) (hv.trans e2) hx gx
  · have wrong : ¬ Check.Holds u.1 u.2.1 v.2.1 u.2.2 v.2.2 := by rw [hu, hv]; exact Ex.not_holds K hk
    refine le_trans (le_of_eq ?_) (Check.start_bound (Check.Field.ofBit F) (Check.Field.ofBit F).injective
      (Check.Field.nodes F) u.1 u.2.1 v.2.1 u.2.2 v.2.2 0 0 wrong 0 0)
    rw [← Slips.Dealer.mean_unif_comp (Fin.castLE_injective len)]
    refine congrArg _ (funext fun w => congrArg (fun x => ind (¬ x)) (propext (exists_congr fun x => and_congr_right fun _ => ?_)))
    refine iff_of_eq (congrArg (· ≠ 0) (Finset.sum_congr rfl fun j hj => ?_))
    rw [Finset.mem_range] at hj
    simp only [Check.weights, dif_pos hj, dif_pos (hj.trans_le len)]
    rfl
end Nunatak.Engine.Delivery
