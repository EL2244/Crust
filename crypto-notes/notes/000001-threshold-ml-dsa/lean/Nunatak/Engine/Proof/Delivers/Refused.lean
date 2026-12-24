import Nunatak.Engine.Proof.Delivers.Caught
import Nunatak.Engine.Proof.Delivers.Sound
import Nunatak.Engine.Proof.Tools.Replay
/-! # The test of the dealer's proof refuses a false bit

The second signer takes the first body only if the dealer's proof passes its test, and the dealer ran that proof once, at
new points of the coin oracle. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr turn Ex.T

section Tables
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem ev_of_replay {p : Prog Z V α} {T : Tab V} {a : α} (h : Tools.replay T p = some a) {o : (z : Z) → V z}
    (ho : ∀ z v, T z = some v → o z = v) : ev o p = a := by
  induction p with
  | ret b => exact Option.some.inj h
  | draw l k _ => simp [Tools.replay] at h
  | ask z k ih =>
    cases e : T z with
    | none => simp [Tools.replay, e] at h
    | some v =>
      simp only [Tools.replay, e] at h
      show ev o (k (o z)) = a
      rw [ho z v e]
      exact ih v h
/-- A run beside random oracles is a path under each fixed function that agrees with its last table. -/
theorem on_of_mem {p : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α} {T : Tab V} {r : α × Tab V}
    (hr : r ∈ (lawWith (Bound.rh ν) p T).support) :
    Tools.Extends T r.2 ∧ ∀ (o : (z : Z) → V z) (P : α → Prop), (∀ z v, r.2 z = some v → o z = v) → On o P p → P r.1 := by
  induction p generalizing T with
  | ret a =>
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨Tools.extends_refl _, fun _ _ _ h => h⟩
  | draw l k ih =>
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b hb).1, fun o P ho h => (ih b hb).2 o P ho (h b)⟩
  | ask x k ih =>
    obtain ⟨r', hr', hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases x with e | z
    · exact e.elim
    · have h1 := ih r'.1 hb
      refine ⟨Tools.extends_trans (Tools.extends_ro ν hr') h1.1, fun o P ho h => h1.2 o P ho (h r'.1 ?_)⟩
      exact (ho z r'.1 (h1.1 z r'.1 (by rw [(mem_ro ν hr').1]; simp))).symm
end Tables

variable {F : Field₂} {M : EtaMac}
theorem plain_rest (d : Deal F M) (x) : Plain (d.rest x) := by
  repeat refine ⟨rfl, fun _ => ?_⟩
  trivial
theorem length_shape {f K : ℕ} (hf : f ≤ cap) (hK : K ≤ cap) : (Facts.laneShape f K Facts.dealerShape).length ≤ relCap := by
  simp only [Facts.laneShape, Facts.dealerShape, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, List.length_replicate, smul_eq_mul, Nunatak.Adder.firstCount]
  norm_num at hf hK ⊢
  omega

namespace Ctx
variable [EarlyRule] {G : Ctx F M}
/-- `E₂` refused `E₁`'s first body, and nothing joined signing. -/
def Refused (r : Option (Request × Sid × Bool) × RState F M × Protocol.State M) : Prop :=
  ∃ r₀ r₁ : Run F M, r.2.1.runs = [r₀, r₁] ∧ r₁.st.failed = true ∧ r₁.st.theirs = [] ∧ r.2.1.settled = [] ∧
    r.2.2 = ⟨[], [], [], []⟩
theorem on_refused (o : (x : Call F M) → Call.Reply F M x) (W : World) (K : Known) {rq : Request} {sd : Sid}
    (hh : ∀ j, ¬ G.c.At rq.plan.roles (roleOf j)) {δ : (side : Side) → Halves side} (hδ : OnPlan rq.plan δ)
    {g : Signer → ℕ → Vec 5 (ZMod 8)} {z : RState F M}
    (hz : z.runs = pair [] fun j => (G.exOf o δ rq sd g).run j blank false none) (hs : z.settled = [])
    (hp : ¬ (G.deal δ rq sd).Passes ((G.deal δ rq sd).fs o)) :
    On o Refused ((Net.hash (W := W) ((G.deal δ rq sd).rest ((G.deal δ rq sd).fs o)) >>= afterDeal 0 rq sd).serve (G.eng W)
      (z, ⟨[], [], [], []⟩)) := by
  rw [serve_seq]
  refine on_seq o (on_and o (on_hash_any o W _ _ _) (on_hash_plain o W (plain_rest _ _) _ _)) ?_
  rintro ⟨m, z', st'⟩ ⟨⟨h1, h2, h3⟩, h4, -⟩
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1
  have hm : ev o ((G.deal δ rq sd).rest ((G.deal δ rq sd).fs o)) = (G.deal δ rq sd).msg o := by
    rw [← Deal.ev_prog, Deal.prog_eq, ev_bind, ev_bind]; rfl
  rw [h4, hm]
  have fit : Fit G (G.exOf o δ rq sd g) [] := ⟨rfl, exOf_seed .., hh, fun _ h => absurd h List.not_mem_nil⟩
  refine on_parts W o fit (msg_one o K δ rq sd _) (msg_two o K δ rq sd _) (h2.trans hz) _ fun z₁ k₁ _ _ _ _ r => ?_
  have r' := r.trans (congrArg (pair []) (parted_deal o K hδ sd _))
  have nt : ¬ (G.exOf o δ rq sd g).Taken o 0 := by
    intro ht
    have := (ht.2.2.1 _ ((next_first o _ _ _).trans (if_pos (by rw [tr_zero]; rfl)))).2.2
    rw [show who (0 + 1) = 1 from rfl, show who 0 = 0 from rfl, if_neg (by exact one_ne_zero), exOf,
      Deal.first_one o _ _ K hδ, Deal.first_two o _ _ K hδ] at this
    exact hp this
  obtain ⟨a1, a2, a3⟩ := after_refused (G := G) (pre := []) (g := some ((G.deal δ rq sd).fs o).2.1) (z := z₁)
    ⟨[], [], [], []⟩ nt
  have a4 := after_pair (G := G) r' ⟨[], [], [], []⟩
  refine on_relays_succ o W (Q := (· = _)) (on_relay o W fit r' _) (fun u' hu => ?_)
    fun done u' hu => absurd ((congrArg Prod.fst hu).trans a1) (by simp)
  rw [← hu] at a2 a3 a4
  rw [show who (0 + 1) = 1 from rfl, Ex.result_refused nt] at a4
  refine ⟨_, _, a4, ?_, ?_, a2.trans ((h3.trans k₁).settled.trans hs), a3⟩
  · rw [update_self]; rfl
  · rw [update_self]
    exact congrArg Prod.fst (tr_zero o _)

variable (H : Bytes → Out) (expandA : Rho → Mat)
theorem mean_hash {α β : Type} (p : Ask F M α) (f : α → Net (Bound.Wp H expandA) F M β) (st : Protocol.State M)
    (φ : (β × RState F M × Protocol.State M) × Tab (Call.Reply F M) → ℝ≥0∞) (B : α × Tab (Call.Reply F M) → ℝ≥0∞) :
    ∀ (z : RState F M) (T : Tab (Call.Reply F M)),
    (∀ r ∈ (lawWith (ro (ν F M)) p T).support, ∀ z' : RState F M, z'.runs = z.runs → Keeps z z' →
      mean (lawWith (Bound.rhW H expandA) ((f r.1).serve (G.eng _) (z', st)) r.2) φ ≤ B r) →
    mean (lawWith (Bound.rhW H expandA) ((Net.hash p >>= f).serve (G.eng _) (z, st)) T) φ ≤
      mean (lawWith (ro (ν F M)) p T) B := by
  induction p with
  | ret a =>
    intro z T h
    exact (h (a, T) (mem_lawWith_pure.2 rfl) z rfl (Keeps.refl z)).trans_eq (mean_pure _ _).symm
  | draw l k ih =>
    intro z T h
    refine (mean_bind l _ φ).trans_le (le_trans (mean_mono _ fun b hb => ?_) (mean_bind l _ B).ge)
    exact ih b z T fun r hr => h r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)
  | ask x k ih =>
    intro z T h
    have e : (Net.hash (W := Bound.Wp H expandA) (.ask x k) >>= f).serve (G.eng _) (z, st) =
        call (R := Two (Bound.Wp H expandA).R (Call.Reply F M)) (Sum.inr x) >>= fun v =>
          (Net.hash (k v) >>= f).serve (G.eng _) (noted z x v, st) := by
      show ((call (Sum.inl (Sum.inr x)) >>= fun v => Net.hash (k v)) >>= f).serve (G.eng _) (z, st) = _
      rw [bind_assoc, serve_seq, serve_call, eng_call, bind_map_left]
    rw [e, mean_lawWith_call_seq]
    refine le_trans (mean_mono _ fun r hr => ?_) (mean_bind (ro (ν F M) x T) _ B).ge
    have hn : (noted z x r.1).runs = z.runs ∧ Keeps z (noted z x r.1) := by
      cases x
      · exact ⟨named_runs .., named_kept .., named_dropped .., named_index .., named_settled ..⟩
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ih r.1 _ r.2 fun r' hr' z' h1 h2 =>
      h r' ((PMF.mem_support_bind_iff _ _ _).2 ⟨r, hr, hr'⟩) z' (h1.trans hn.1) (hn.2.trans h2)

theorem mean_afterName (K : Known) {rq : Request} (ok : rq.plan.Ok) (hh : ∀ j, ¬ G.c.At rq.plan.roles (roleOf j))
    {δ : (side : Side) → Halves side} (hδ : OnPlan rq.plan δ) (h0 : δ ≠ 0) (sd : Sid) (t₁ t₂ : B32)
    {T : Tab (Call.Reply F M)} (hT : NoCoin 1 T) :
    mean (lawWith (Bound.rhW H expandA) ((afterName (ownDealer (dealerAdding δ G.a.2 G.piece G.Fpr G.key)) 0 rq sd t₁ t₂).serve
      (G.eng _) (G.zHead (RState.init F M) rq sd sd sd, ⟨[], [], [], []⟩)) T) (fun r => ind (¬ Refused r.1)) ≤
      Check.soundBound F.E (planShape rq).sum := by
  have e : afterName (W := Bound.Wp H expandA) (ownDealer (dealerAdding δ G.a.2 G.piece G.Fpr G.key)) 0 rq sd t₁ t₂ =
      Net.hash (ask' (G.deal δ rq sd).first >>= (G.deal δ rq sd).proof) >>= fun x =>
        Net.hash ((G.deal δ rq sd).rest x) >>= afterDeal 0 rq sd := by
    unfold afterName ownDealer
    rw [adding_eq, Deal.prog_eq, bind_map_left]
    simp only [Net.hash, via_bind, bind_assoc]
    rfl
  rw [e]
  refine (mean_hash H expandA _ _ _ _ (fun r => ind ((G.deal δ rq sd).Passes r.1)) _ T fun r hr z' h1 h2 => ?_).trans ?_
  · by_cases hp : (G.deal δ rq sd).Passes r.1
    · rw [ind_pos hp]
      exact mean_ind_le_one _ _
    · refine mean_le _ fun r' hr' => ?_
      obtain ⟨grow, path⟩ := on_of_mem (ν F M) hr'
      let o : (x : Call F M) → Call.Reply F M x := fun x => (r'.2 x).getD (ν F M x).support_nonempty.choose
      have ho : ∀ x v, r'.2 x = some v → o x = v := fun x v e => by simp [o, e]
      have hx : (G.deal δ rq sd).fs o = r.1 := by
        have := ev_of_replay (Tools.replayRecords (ν F M) _ T
          (noDraw_bind (noDraw_ask' _) (G.deal δ rq sd).noDraw_proof) r hr) (o := o) fun x v e => ho x v (grow x v e)
        exact this
      rw [ind_neg (not_not.2 (path o Refused ho ?_))]
      · exact zero_le
      · rw [← hx] at hp ⊢
        exact on_refused o _ K hh hδ (h1.trans (G.zHead_runs (RState.init F M)
          (G.exOf o δ rq sd (keptOf (RState.init F M) rq.plan)) rfl)) (((G.zHead_keeps _ rq sd sd sd).trans h2).settled) hp
  · have wrong : ¬ Facts.HoldsOn (G.deal δ rq sd).t₁ (G.deal δ rq sd).t₂ := by
      intro hh'
      refine h0 (funext fun s => funext fun k => funext fun c => funext fun l => by_contra fun ne => ne ?_)
      exact add_eq_left.1 (dealt_of_holds K _ _ _ _ _ _ _ hh' s k (hδ s k c l ne).1 c l (hδ s k c l ne).2)
    have len : (G.deal δ rq sd).t₁.1.length ≤ relCap := by
      rw [Deal.t₁, K.lanes.1 _ _ _ (K.sizes.1 ((G.deal δ rq sd).loc 0) 0 0 0 0).1]
      exact length_shape ok.1 ok.2.2.1
    refine digest_step hT _ _ _ _ _ _ fun g0 T' hT' => ?_
    unfold Deal.Passes
    rw [Deal.shape₂ K, ← Deal.shape₁ K, show planShape rq = (G.deal δ rq sd).t₁.1 from (Deal.shape₁ (d := G.deal δ rq sd) K).symm]
    exact proof_le _ (K.sizes.2.2.1 _ (Deal.slots_le K ok)).2.1 len _ _ _ _ wrong _ _ _ _ g0 hT'
end Ctx

theorem falseBitRefused (K : Known) : FalseBitRefused := by
  intro _ H expandA F M Fpr key a s piece plan δ ok old hδ h0 W
  let G : Ctx F M := ⟨⟨plan.roles 0, true⟩, a, s, piece, Fpr, key⟩
  have top : Check.soundBound F.E (planShape ⟨plan, 0, 0⟩).sum ≠ ⊤ := by
    have h1 : (Fintype.card F.E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : ((Fintype.card F.E - 2 ^ 16 : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt (Slips.Dealer.card_field F)).ne'
    exact ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top ENNReal.one_ne_top h1, ENNReal.div_ne_top (ENNReal.natCast_ne_top _) h2⟩
  unfold World.Pr Env.Pr
  refine ENNReal.toReal_mono top ?_
  rw [← mean_ind_true, Env.law_map, mean_map]
  refine (Bound.mean_plain_aside H expandA _ fun r => ind (¬ Ctx.Refused r)).trans_le ?_
  have tk (p : Party) : (RState.init F M).takes p plan := ⟨ok, by simp [old]⟩
  have e := G.serve_head (Bound.Wp H expandA) (ownDealer (dealerAdding δ a.2 piece Fpr key)) (z := RState.init F M)
    ⟨[], [], [], []⟩ (dealer_alone _ 0) (dealer_alone _ 1) (tk _) (tk _)
  refine (congrArg (fun q => mean (lawWith (Bound.rhW H expandA) q fun _ => none) fun r => ind (¬ Ctx.Refused r.1)) e).trans_le ?_
  rw [mean_lawWith_sample_seq]
  refine mean_le _ fun n₁ _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_le _ fun n₂ _ => ?_
  have step {β : Type} {T : Tab (Call.Reply F M)} (f : Sid → HostProg (F := F) (M := M) (Bound.Wp H expandA) β) φ :
      mean (lawWith (Bound.rhW H expandA) (Ctx.nameOf _ ⟨plan, n₁, n₂⟩ >>= f) T) φ =
        mean (ro (ν F M) (.sid ⟨plan, n₁, n₂⟩) T) fun r => mean (lawWith (Bound.rhW H expandA) (f r.1) r.2) φ :=
    mean_lawWith_call_seq (Bound.rhW H expandA) φ (Sum.inr (.sid ⟨plan, n₁, n₂⟩)) f T
  rw [step]
  refine mean_le _ fun r hr => ?_
  have h1 : r.2 (.sid ⟨plan, n₁, n₂⟩) = some r.1 := by rw [(mem_ro _ hr).1]; simp
  have h2 : NoCoin 1 r.2 := NoCoin.other (fun _ _ _ _ => rfl) (fun _ _ _ e => by cases e) hr
  rw [step, ro_some _ h1, mean_pure, step, ro_some _ h1, mean_pure]
  exact Ctx.mean_afterName (G := G) H expandA K (rq := ⟨plan, n₁, n₂⟩) ok (dealer_alone _) hδ h0 r.1 _ _ h2
end Nunatak.Engine.Delivery
