import Nunatak.Engine.Proof.Bound.Calls
import Nunatak.Engine.Proof.Bound.Fresh
/-! # Names: the second kind of slip

The name oracle is a table drawn as it is read. While no clash has come, the engine's names are the table's entries on the
name oracle, one name a request. So a clash can come only at the first call on a request, when its name is a fresh uniform
value, and it comes only if that value is among the `a` names given and the `r` names read, with at most 64 more read by the
call's own plan. A potential that counts, for each call to come, the names given and read that it may meet, gives the
bound `N (65 N + 64 S) / 2^512` for `N` calls and `S` starts. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal

section Rel
variable {F : Field₂} {M : EtaMac}
/-- A step keeps the slips of kind clash, the names and the names read. -/
def ClashRel (z z' : RState F M) : Prop :=
  (SlipKind.clash ∈ z'.slips ↔ SlipKind.clash ∈ z.slips) ∧ z'.names = z.names ∧ z'.read = z.read
theorem clashRel_slip (z : RState F M) {k : SlipKind} (hk : k ≠ .clash) (b : Prop) : ClashRel z (z.slip k b) := by
  refine ⟨⟨fun e => ?_, fun e => (mem_slip_slips z k b).2 (Or.inl e)⟩, by simp, by simp⟩
  rcases (mem_slip_slips z k b).1 e with e | e
  · exact e
  · exact absurd e.2.symm hk
theorem clashOps : KeepOps (ClashRel (F := F) (M := M)) where
  refl z := ⟨Iff.rfl, rfl, rfl⟩
  trans h h' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
  keyCheck z hid := clashRel_slip z (by decide) _
  known z c rq sd seed := ⟨Iff.rfl, rfl, rfl⟩
  coin z b := clashRel_slip z (by decide) b
  dealerRel z b := clashRel_slip z (by decide) b
  signerRel z b := clashRel_slip z (by decide) b
  setRun z i r := ⟨Iff.rfl, rfl, rfl⟩
  drop z p plan := ⟨Iff.rfl, rfl, rfl⟩
  keep z r I := ⟨Iff.rfl, rfl, rfl⟩
  join z rq sd idx := ⟨Iff.rfl, rfl, rfl⟩
  forgerKeys z k := ⟨Iff.rfl, rfl, rfl⟩

/-- The state of the engine before naming: the plan's names read if the plan is well formed. -/
def preNamed (z : RState F M) (rq : Request) : RState F M := if rq.plan.Ok then z.reads rq.plan else z
theorem named_names (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem named_read (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).read = (preNamed z rq).read := by
  unfold RState.named preNamed; split_ifs <;> simp
theorem preNamed_slips (z : RState F M) (rq : Request) : (preNamed z rq).slips = z.slips := by
  unfold preNamed; split_ifs <;> rfl
theorem named_slips_eq (z : RState F M) (rq : Request) (sd : Sid) :
    (z.named rq sd).slips = ((preNamed z rq).slip .clash ((preNamed z rq).clash rq sd)).slips := by
  unfold RState.named preNamed; split_ifs <;> rfl
theorem named_slips (z : RState F M) (rq : Request) (sd : Sid) :
    SlipKind.clash ∈ (z.named rq sd).slips ↔ SlipKind.clash ∈ z.slips ∨ (preNamed z rq).clash rq sd := by
  rw [named_slips_eq, mem_slip_slips, preNamed_slips]
  simp
theorem preNamed_names (z : RState F M) (rq : Request) : (preNamed z rq).names = z.names := by
  unfold preNamed; split_ifs <;> rfl
theorem preNamed_read_length (z : RState F M) (rq : Request) : (preNamed z rq).read.length ≤ z.read.length + 64 := by
  unfold preNamed; split_ifs with h
  · simp only [RState.reads, List.length_append, List.length_map]
    have : rq.plan.old.length ≤ 64 := h.2.1
    omega
  · omega
end Rel

/-! ## The table of names -/
section Table
variable {F : Field₂} {M : EtaMac}
/-- While no clash has come, the names are the table's entries on the name oracle, one name a request. -/
def ClashInv (z : RState F M) (T : Tab (Call.Reply F M)) : Prop :=
  SlipKind.clash ∉ z.slips →
    (∀ y ∈ z.names, T (.sid y.1) = some y.2) ∧ (∀ (rq : Request) (sd : Sid), T (.sid rq) = some sd → (rq, sd) ∈ z.names) ∧
    (∀ y ∈ z.names, ∀ y' ∈ z.names, y.2 = y'.2 → y.1 = y'.1)
theorem clashInv_init : ClashInv (RState.init F M) (fun _ => none) := fun _ =>
  ⟨fun y hy => by simp [RState.init] at hy, fun rq sd h => by simp at h, fun y hy => by simp [RState.init] at hy⟩
/-- A step that keeps the clash slips and the names, and the table on the name oracle, keeps the invariant. -/
theorem ClashInv.keep' {z z' : RState F M} {T T' : Tab (Call.Reply F M)} (hi : ClashInv z T)
    (hs : SlipKind.clash ∈ z'.slips ↔ SlipKind.clash ∈ z.slips) (hn : z'.names = z.names)
    (hT : ∀ rq, T' (.sid rq) = T (.sid rq)) : ClashInv z' T' := fun hc => by
  obtain ⟨h1, h2, h3⟩ := hi (fun e => hc (hs.2 e))
  rw [hn]
  exact ⟨fun y hy => (hT _).trans (h1 y hy), fun rq sd h => h2 rq sd ((hT rq).symm.trans h), h3⟩
theorem ClashInv.keep {z z' : RState F M} {T T' : Tab (Call.Reply F M)} (hi : ClashInv z T) (hr : ClashRel z z')
    (hT : ∀ rq, T' (.sid rq) = T (.sid rq)) : ClashInv z' T' := hi.keep' hr.1 hr.2.1 hT
/-- Naming keeps the invariant, when the table gives the request that name and is as it was at other requests. -/
theorem ClashInv.named {z : RState F M} {T T' : Tab (Call.Reply F M)} (hi : ClashInv z T) (rq : Request) (sd : Sid)
    (hT' : T' (.sid rq) = some sd) (hTo : ∀ rq', rq' ≠ rq → T' (.sid rq') = T (.sid rq'))
    (hold : ∀ sd' : Sid, T (.sid rq) = some sd' → sd' = sd) : ClashInv (z.named rq sd) T' := fun hc => by
  rw [named_slips, not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hi hc.1
  have hcl := hc.2
  unfold RState.clash at hcl
  rw [preNamed_names] at hcl
  push_neg at hcl
  rw [named_names]
  refine ⟨fun y hy => ?_, fun rq' sd' h => ?_, fun y hy y' hy' e => ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · by_cases e : y.1 = rq
      · have := h1 y hy; rw [e] at this
        rw [e, hT', hold _ this]
      · rw [hTo _ e]; exact h1 y hy
    · rw [List.mem_singleton.1 hy]; exact hT'
  · by_cases e : rq' = rq
    · subst e; rw [hT'] at h; cases h; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hTo _ e] at h; exact List.mem_append_left _ (h2 _ _ h)
  · rcases List.mem_append.1 hy with hy | hy <;> rcases List.mem_append.1 hy' with hy' | hy'
    · exact h3 y hy y' hy' e
    · rw [List.mem_singleton.1 hy'] at e ⊢; exact by_contra fun ne => absurd (hcl.1 y hy e) (by simpa using ne)
    · rw [List.mem_singleton.1 hy] at e ⊢; exact (by_contra fun ne => absurd (hcl.1 y' hy' e.symm) (by simpa using ne) : y'.1 = rq).symm
    · rw [List.mem_singleton.1 hy, List.mem_singleton.1 hy']
end Table

/-! ## The potential -/
section Pot
variable {F : Field₂} {M : EtaMac}
/-- Twice the names that the calls to come may meet: `N` calls and `S` starts to come, `a` names given, `r` read. -/
def clashG (N S a r : ℕ) : ℕ := 2 * N * (a + r + 64 * S + 64) + 65 * N * (N - 1)
theorem clashG_mono {N N' S S' a a' r r' : ℕ} (hN : N' ≤ N) (hS : S' ≤ S) (ha : a' ≤ a) (hr : r' ≤ r) :
    clashG N' S' a' r' ≤ clashG N S a r := by
  unfold clashG; gcongr
theorem clashG_step (k S a r : ℕ) : 2 * (a + r + 64) + clashG k S (a + 1) (r + 64) ≤ clashG (k + 1) S a r := by
  unfold clashG
  cases k with
  | zero => simp
  | succ j => simp only [Nat.add_sub_cancel]; ring_nf; omega
theorem clashG_start (N S a r : ℕ) : clashG N S a (r + 64) = clashG N (S + 1) a r := by
  unfold clashG; ring
/-- The potential of names: a clash so far, and twice the names that the calls to come may meet, over `2^513`. -/
def clashPotZ (N S : ℕ) (z : RState F M) : ℝ≥0∞ :=
  ind (SlipKind.clash ∈ z.slips) + (clashG N S z.names.length z.read.length : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 513

theorem card_Sid : (Fintype.card Sid : ℝ≥0∞) = 2 ^ 512 := by
  have : Fintype.card Sid = 2 ^ 512 := by simp only [Sid, B64, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [this, Nat.cast_pow, Nat.cast_ofNat]

/-- Naming keeps the invariant, on each answer of the name oracle. -/
theorem name_inv (z : RState F M) (T : Tab (Call.Reply F M)) (hi : ClashInv z T) (rq : Request) :
    ∀ u ∈ (ro (ν F M) (.sid rq) T).support, ClashInv (z.named rq u.1) u.2 := by
  intro u hu
  obtain ⟨e1, e2⟩ := mem_ro (ν F M) hu
  refine hi.named rq u.1 (by rw [e1]; simp) (fun rq' ne => by rw [e1, update_of_ne (by simpa using ne)])
    (fun sd' h => (e2 sd' h).symm)

/-- **One call of the name oracle**: on the table's answer, the potential with one call less after naming is at most the
potential before, in the mean. -/
theorem name_step (z : RState F M) (T : Tab (Call.Reply F M)) (hi : ClashInv z T) (rq : Request) (k S : ℕ)
    (Φ : Call.Reply F M (.sid rq) × Tab (Call.Reply F M) → ℝ≥0∞)
    (hΦ : ∀ u : Call.Reply F M (.sid rq) × Tab (Call.Reply F M), ClashInv (z.named rq u.1) u.2 →
      Φ u ≤ clashPotZ k S (z.named rq u.1)) :
    mean (ro (ν F M) (.sid rq) T) Φ ≤ clashPotZ (k + 1) S z := by
  have hinv := name_inv z T hi rq
  have hlen : ∀ sd : Sid, (z.named rq sd).read.length ≤ z.read.length + 64 := fun sd => by
    rw [named_read]; exact preNamed_read_length z rq
  have hnames : ∀ sd : Sid, (z.named rq sd).names.length = z.names.length + 1 := fun sd => by
    rw [named_names]; simp
  have hG : ∀ sd : Sid, (clashG k S (z.named rq sd).names.length (z.named rq sd).read.length : ℝ≥0∞) ≤
      clashG k S (z.names.length + 1) (z.read.length + 64) := fun sd => by
    exact_mod_cast clashG_mono le_rfl le_rfl (hnames sd).le (hlen sd)
  rcases hT : T (.sid rq) with _ | sd
  · rw [ro_none _ hT, mean_map]
    let Bad : Set Sid := {sd | (∃ x ∈ z.names, x.2 = sd) ∨ sd ∈ (preNamed z rq).read}
    have hBad : Bad.encard ≤ (z.names.length + (z.read.length + 64) : ℕ) := by
      have e : Bad = ↑((z.names.map (·.2)).toFinset ∪ (preNamed z rq).read.toFinset) := by
        ext sd; simp [Bad]
      rw [e, Set.encard_coe_eq_coe_finsetCard]
      norm_cast
      refine (Finset.card_union_le _ _).trans ?_
      refine add_le_add ((List.toFinset_card_le _).trans (by simp)) ((List.toFinset_card_le _).trans ?_)
      exact preNamed_read_length z rq
    calc _ ≤ mean (ν F M (.sid rq)) (fun sd => ind (SlipKind.clash ∈ z.slips) + ind (sd ∈ Bad) +
            (clashG k S (z.names.length + 1) (z.read.length + 64) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 513) := by
          refine mean_mono _ fun sd hsd => (hΦ (sd, _) (hinv (sd, _) (by
            rw [ro_none _ hT]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨sd, hsd, rfl⟩))).trans ?_
          unfold clashPotZ
          refine add_le_add ?_ (ENNReal.div_le_div_right (hG sd) _)
          refine (ind_mono fun e => ?_).trans (ind_or_le _ _)
          rcases (named_slips z rq sd).1 e with e | e
          · exact Or.inl e
          · right
            unfold RState.clash at e
            rw [preNamed_names] at e
            rcases e with ⟨x, hx, e, -⟩ | ⟨e, -⟩
            · exact Or.inl ⟨x, hx, e⟩
            · exact Or.inr e
      _ ≤ ind (SlipKind.clash ∈ z.slips) + ((z.names.length + (z.read.length + 64) : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            (clashG k S (z.names.length + 1) (z.read.length + 64) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 513 := by
          rw [mean_add, mean_add, mean_const, mean_const]
          gcongr
          have := mean_unif_set Bad _ hBad
          rw [card_Sid] at this
          exact this
      _ ≤ clashPotZ (k + 1) S z := by
          unfold clashPotZ
          rw [add_assoc]
          gcongr
          rw [show (2 : ℝ≥0∞) ^ 513 = 2 * 2 ^ 512 from by rw [pow_succ, mul_comm],
            ← ENNReal.mul_div_mul_left (((z.names.length + (z.read.length + 64) : ℕ) : ℝ≥0∞)) (2 ^ 512)
              (c := 2) (by norm_num) (by norm_num), ← ENNReal.add_div]
          refine ENNReal.div_le_div_right ?_ _
          have := clashG_step k S z.names.length z.read.length
          exact_mod_cast (show 2 * (z.names.length + (z.read.length + 64)) + clashG k S (z.names.length + 1)
            (z.read.length + 64) ≤ clashG (k + 1) S z.names.length z.read.length by omega)
  · rw [ro_some _ hT, mean_pure]
    refine (hΦ (sd, T) (hinv (sd, T) (by rw [ro_some _ hT]; simp))).trans ?_
    unfold clashPotZ
    refine add_le_add ?_ (ENNReal.div_le_div_right ((hG sd).trans ?_) _)
    · by_cases hc : SlipKind.clash ∈ z.slips
      · rw [ind_pos hc]; exact ind_le_one _
      · obtain ⟨h1, h2, h3⟩ := hi hc
        have hmem := h2 rq sd hT
        refine ind_mono fun e => ?_
        exfalso
        rcases (named_slips z rq sd).1 e with e | e
        · exact hc e
        · unfold RState.clash at e
          rw [preNamed_names] at e
          rcases e with ⟨x, hx, e, ne⟩ | ⟨-, e⟩
          · exact ne (h3 x hx (rq, sd) hmem e)
          · exact e _ hmem rfl
    · have := clashG_step k S z.names.length z.read.length
      exact_mod_cast (show clashG k S (z.names.length + 1) (z.read.length + 64) ≤
        clashG (k + 1) S z.names.length z.read.length by omega)
theorem clashPotZ_rel {z z' : RState F M} (hr : ClashRel z z') (N S : ℕ) : clashPotZ N S z' = clashPotZ N S z := by
  unfold clashPotZ; rw [hr.2.1, hr.2.2]; congr 1; exact congrArg ind (propext hr.1)
end Pot

/-! ## One step of the run -/
section Step
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)

/-- The calls of the real hook with random seeds meet a given test of the name oracle's calls. -/
theorem randomCalls : HookCalls (Hook.random (Wp H expandA) c a s piece Fpr keys)
    (fun y => ∀ rq, y ≠ Sum.inr (Call.sid rq)) where
  ora y hy st := allCalls_map (allCalls_call hy)
  src p rq sd st := by
    simp only [Hook.random]
    repeat' (first
      | exact allCalls_pure _
      | exact allCalls_map (allCalls_sample _)
      | refine allCalls_bind ?_ fun _ => ?_
      | split)
  sign x st := allCalls_map (allCalls_via _ (fun y => allCalls_call fun rq e => by cases e) _)
  settle seed rq sd z st := allCalls_pure _

/-- The classes of the budget of names: calls of the name oracle, and starts. -/
def clashCls {W : World} : Bool → FAsk F M W → Bool | true => FAsk.isName | false => FAsk.isStart
/-- The potential of names on a state of the run. -/
def clashPot (n : Bool → ℕ) (st : RunSt F M) : ℝ≥0∞ := clashPotZ (n true) (n false) st.1.1

/-- A part of a step that keeps the clash slips, the names and the names read, and calls no name, keeps the invariant and
the potential. -/
theorem cont_clash {β : Type} (q : Prog ((Wp H expandA).Q ⊕ Call F M) (Two (Wp H expandA).R (Call.Reply F M))
      (β × (RState F M × RandState F M))) (z₀ : RState F M)
    (hl : Leaves (fun r => ClashRel z₀ r.2.1) q) (hc : AllCalls (fun y => ∀ rq, y ≠ Sum.inr (Call.sid rq)) q)
    (T : Tab (Call.Reply F M)) (hi : ClashInv z₀ T) (N S : ℕ) :
    (∀ r ∈ (lawWith (rhW H expandA) q T).support, ClashInv r.1.2.1 r.2) ∧
      mean (lawWith (rhW H expandA) q T) (fun r => clashPotZ N S r.1.2.1) ≤ clashPotZ N S z₀ := by
  have key : ∀ r ∈ (lawWith (rhW H expandA) q T).support, ClashRel z₀ r.1.2.1 ∧ ∀ rq, r.2 (.sid rq) = T (.sid rq) :=
    fun r hr => ⟨lawWith_leaves hl T r hr, fun rq => lawWith_rh_keeps (ν F M) (fun y => ∃ rq, y = Call.sid rq)
      (p := q) (allCalls_mono hc fun y hy z e ⟨rq', e'⟩ => hy rq' (e.trans (congrArg Sum.inr e'))) T r hr _ ⟨rq, rfl⟩⟩
  refine ⟨fun r hr => hi.keep (key r hr).1 (key r hr).2, mean_le _ fun r hr => ?_⟩
  rw [clashPotZ_rel (key r hr).1]
theorem plain_cls {W : World} (x : FAsk F M W) (hx : FAsk.plainAsk x = true) :
    FAsk.isName x = false ∧ FAsk.isStart x = false := by
  rcases x with y | x
  · rcases y with q | y
    · simp [FAsk.isName, FAsk.isStart]
    · cases y <;> simp_all [FAsk.plainAsk, FAsk.isName, FAsk.isStart]
  · cases x <;> simp_all [FAsk.plainAsk, FAsk.isName, FAsk.isStart]

theorem ora_random_bind {β : Type} (y : (Wp H expandA).Q ⊕ Call F M) (st : RandState F M)
    (f : Two (Wp H expandA).R (Call.Reply F M) y × RandState F M →
      Prog ((Wp H expandA).Q ⊕ Call F M) (Two (Wp H expandA).R (Call.Reply F M)) β) :
    ((Hook.random (Wp H expandA) c a s piece Fpr keys).ora y st >>= f) = (call y >>= fun v => f (v, st)) := rfl

/-- The statement of one step of the run for the budget of names. -/
def ClashStep (x : FAsk F M (Wp H expandA)) (st : RunSt F M) (n : Bool → ℕ) : Prop :=
  (∀ r ∈ (engHost H expandA c Fpr a s piece keys x st).support, ClashInv r.2.1.1 r.2.2) ∧
    mean (engHost H expandA c Fpr a s piece keys x st) (fun r => clashPot (spend clashCls n x) r.2) ≤ clashPot n st

theorem clashStep_iff (x : FAsk F M (Wp H expandA)) (z : RState F M) (rs : RandState F M) (T : Tab (Call.Reply F M))
    (n : Bool → ℕ) : ClashStep H expandA c Fpr a s piece keys x ((z, rs), T) n ↔
      (∀ r ∈ (lawWith (rhW H expandA) (engine (Hook.random (Wp H expandA) c a s piece Fpr keys) a.2 c piece x (z, rs))
        T).support, ClashInv r.1.2.1 r.2) ∧
      mean (lawWith (rhW H expandA) (engine (Hook.random (Wp H expandA) c a s piece Fpr keys) a.2 c piece x (z, rs)) T)
        (fun r => clashPotZ (spend clashCls n x true) (spend clashCls n x false) r.1.2.1) ≤
          clashPotZ (n true) (n false) z := by
  unfold ClashStep engHost under
  simp only [mean_map, PMF.support_map, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

section Cases
set_option maxHeartbeats 1000000
variable (z : RState F M) (rs : RandState F M) (T : Tab (Call.Reply F M)) (hi : ClashInv z T) (n : Bool → ℕ)
include hi

theorem clashStep_plain (x : FAsk F M (Wp H expandA)) (hx : FAsk.plainAsk x = true) :
    ClashStep H expandA c Fpr a s piece keys x ((z, rs), T) n := by
  rw [clashStep_iff]
  obtain ⟨hN, hS⟩ := plain_cls x hx
  have h1 : spend clashCls n x true = n true := by simp [spend, clashCls, hN]
  have h2 : spend clashCls n x false = n false := by simp [spend, clashCls, hS]
  rw [h1, h2]
  exact cont_clash H expandA _ z (engine_keeps clashOps _ a.2 c piece x hx
    (fun _ _ _ _ z b => clashRel_slip z (by decide) b) z rs)
    (engine_calls _ a.2 c piece (randomCalls H expandA c Fpr a s piece keys) x hx z rs) T hi _ _

theorem clashStep_sid (rq : Request) (hn : ∀ i, (clashCls i (Sum.inl (Sum.inr (Call.sid rq)) :
    FAsk F M (Wp H expandA))).toNat ≤ n i) :
    ClashStep H expandA c Fpr a s piece keys (Sum.inl (Sum.inr (Call.sid rq))) ((z, rs), T) n := by
  rw [clashStep_iff]
  set hR := Hook.random (Wp H expandA) c a s piece Fpr keys
  obtain ⟨k, hk⟩ : ∃ k, n true = k + 1 := ⟨n true - 1, by
    have := hn true; simp [clashCls, FAsk.isName] at this; omega⟩
  have h1 : spend clashCls n (.inl (.inr (.sid rq)) : FAsk F M (Wp H expandA)) true = k := by
    simp [spend, clashCls, FAsk.isName, hk]
  have h2 : spend clashCls n (.inl (.inr (.sid rq)) : FAsk F M (Wp H expandA)) false = n false := by
    simp [spend, clashCls, FAsk.isStart]
  rw [h1, h2]
  have e : engine hR a.2 c piece (Sum.inl (Sum.inr (Call.sid rq))) (z, rs) =
      (call (Sum.inr (Call.sid rq)) : Prog ((Wp H expandA).Q ⊕ Call F M) (Two (Wp H expandA).R (Call.Reply F M)) _)
        >>= fun sd => pure (sd, ((z.named rq sd).keyCheck (hR.hiddenKeys rs), rs)) := rfl
  rw [e, lawWith_call_seq, mean_bind]
  constructor
  · intro r hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [mem_lawWith_pure.1 hr]
    exact (name_inv z T hi rq u hu).keep (clashOps.keyCheck _ _) (fun _ => rfl)
  · show mean (ro (ν F M) (.sid rq) T) _ ≤ clashPotZ (n true) (n false) z
    rw [hk]
    refine name_step z T hi rq k (n false) (fun u => clashPotZ k (n false) ((z.named rq u.1).keyCheck
      (hR.hiddenKeys rs))) (fun u _ => (clashPotZ_rel (clashOps.keyCheck _ _) _ _).le) |>.trans' ?_
    refine mean_mono _ fun u _ => ?_
    rw [lawWith_pure, mean_pure]

theorem clashStep_start (plan : Plan) (hn : ∀ i, (clashCls i (Sum.inr (RAsk.start plan) :
    FAsk F M (Wp H expandA))).toNat ≤ n i) :
    ClashStep H expandA c Fpr a s piece keys (Sum.inr (RAsk.start plan)) ((z, rs), T) n := by
  rw [clashStep_iff]
  have hS1 : 1 ≤ n false := by have := hn false; simpa [clashCls, FAsk.isStart] using this
  have h1 : spend clashCls n (.inr (.start plan) : FAsk F M (Wp H expandA)) true = n true := by
    simp [spend, clashCls, FAsk.isName]
  have h2 : spend clashCls n (.inr (.start plan) : FAsk F M (Wp H expandA)) false = n false - 1 := by
    simp [spend, clashCls, FAsk.isStart]
  rw [h1, h2]
  simp only [engine]
  split_ifs with hg
  · rw [lawWith_sample_seq, mean_bind]
    constructor
    · intro r hr
      obtain ⟨nb, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [mem_lawWith_pure.1 hr]
      exact hi.keep' (by simpa [RState.reads] using (clashRel_slip z (k := .fresh) (by decide) _).1)
        (by simp [RState.reads]) (fun _ => rfl)
    · refine mean_le _ fun nb _ => ?_
      rw [lawWith_pure, mean_pure]
      show clashPotZ (n true) (n false - 1) _ ≤ clashPotZ (n true) (n false) z
      unfold clashPotZ
      refine add_le_add (le_of_eq ?_) (ENNReal.div_le_div_right ?_ _)
      · exact congrArg ind (propext (by simpa [RState.reads] using (clashRel_slip z (k := .fresh) (by decide) _).1))
      · have hOk : plan.old.length ≤ 64 := hg.2.1.2.1
        have h2 := clashG_start (n true) (n false - 1) z.names.length z.read.length
        rw [Nat.sub_add_cancel hS1] at h2
        have hr : (z.read ++ plan.old.map (·.1)).length ≤ z.read.length + 64 := by
          rw [List.length_append, List.length_map]; omega
        have hle : clashG (n true) (n false - 1) z.names.length (z.read ++ plan.old.map (·.1)).length ≤
            clashG (n true) (n false) z.names.length z.read.length :=
          h2 ▸ clashG_mono le_rfl le_rfl le_rfl hr
        simp only [RState.reads, slip_names, slip_read]
        exact_mod_cast hle
  · rw [lawWith_pure, mean_pure]
    refine ⟨fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hi, ?_⟩
    show clashPotZ (n true) (n false - 1) z ≤ clashPotZ (n true) (n false) z
    unfold clashPotZ
    gcongr
    exact clashG_mono le_rfl (Nat.sub_le _ _) le_rfl le_rfl

theorem clashStep_join (plan : Plan) (n₁ : B32) (hn : ∀ i, (clashCls i (Sum.inr (RAsk.join plan n₁) :
    FAsk F M (Wp H expandA))).toNat ≤ n i) :
    ClashStep H expandA c Fpr a s piece keys (Sum.inr (RAsk.join plan n₁)) ((z, rs), T) n := by
  rw [clashStep_iff]
  set hR := Hook.random (Wp H expandA) c a s piece Fpr keys
  obtain ⟨k, hk⟩ : ∃ k, n true = k + 1 := ⟨n true - 1, by
    have := hn true; simp [clashCls, FAsk.isName] at this; omega⟩
  have h1 : spend clashCls n (.inr (.join plan n₁) : FAsk F M (Wp H expandA)) true = k := by
    simp [spend, clashCls, FAsk.isName, hk]
  have h2 : spend clashCls n (.inr (.join plan n₁) : FAsk F M (Wp H expandA)) false = n false := by
    simp [spend, clashCls, FAsk.isStart]
  rw [h1, h2]
  simp only [engine]
  split_ifs with hg
  · rw [lawWith_sample_seq, mean_bind]
    constructor
    · intro r hr
      obtain ⟨nb, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [ora_random_bind, lawWith_call_seq] at hr
      obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have hi1 : ClashInv (z.slip .fresh (∃ r ∈ z.runs, r.own = nb)) T :=
        hi.keep (clashRel_slip z (k := .fresh) (by decide) _) (fun _ => rfl)
      refine (cont_clash H expandA _ _ ?jl1 ?jc1 u.2 (name_inv _ T hi1 _ u hu) 0 0).1 r hr
      · dsimp only
        exact leaves_bind_with (seedsZ_keeps clashOps hR c _ _ _ _) fun b hb => by
          rcases b with ⟨_, _, _⟩; exact leaves_pure_of (clashOps.trans hb ⟨Iff.rfl, rfl, rfl⟩)
      · dsimp only
        exact allCalls_bind (seedsZ_calls hR c (randomCalls H expandA c Fpr a s piece keys) _ _ _ _) fun b => by
          rcases b with ⟨_, _, _⟩; exact allCalls_pure _
    · refine mean_le _ fun nb _ => ?_
      rw [ora_random_bind, mean_lawWith_call_seq]
      have hi1 : ClashInv (z.slip .fresh (∃ r ∈ z.runs, r.own = nb)) T :=
        hi.keep (clashRel_slip z (k := .fresh) (by decide) _) (fun _ => rfl)
      show mean (ro (ν F M) (.sid _) T) _ ≤ clashPotZ (n true) (n false) z
      rw [hk, ← clashPotZ_rel (clashRel_slip z (k := .fresh) (by decide) (∃ r ∈ z.runs, r.own = nb))]
      refine name_step _ T hi1 _ k (n false) _ (fun u hinv =>
        (cont_clash H expandA _ _ ?jl2 ?jc2 u.2 hinv k (n false)).2)
      · dsimp only
        exact leaves_bind_with (seedsZ_keeps clashOps hR c _ _ _ _) fun b hb => by
          rcases b with ⟨_, _, _⟩; exact leaves_pure_of (clashOps.trans hb ⟨Iff.rfl, rfl, rfl⟩)
      · dsimp only
        exact allCalls_bind (seedsZ_calls hR c (randomCalls H expandA c Fpr a s piece keys) _ _ _ _) fun b => by
          rcases b with ⟨_, _, _⟩; exact allCalls_pure _
  · rw [lawWith_pure, mean_pure]
    refine ⟨fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hi, ?_⟩
    show clashPotZ k (n false) z ≤ clashPotZ (n true) (n false) z
    unfold clashPotZ
    gcongr
    exact clashG_mono (by omega) le_rfl le_rfl le_rfl

theorem clashStep_adopt (i : ℕ) (n₂ : B32) (hn : ∀ j, (clashCls j (Sum.inr (RAsk.adopt i n₂) :
    FAsk F M (Wp H expandA))).toNat ≤ n j) :
    ClashStep H expandA c Fpr a s piece keys (Sum.inr (RAsk.adopt i n₂)) ((z, rs), T) n := by
  rw [clashStep_iff]
  set hR := Hook.random (Wp H expandA) c a s piece Fpr keys
  obtain ⟨k, hk⟩ : ∃ k, n true = k + 1 := ⟨n true - 1, by
    have := hn true; simp [clashCls, FAsk.isName] at this; omega⟩
  have h1 : spend clashCls n (.inr (.adopt i n₂) : FAsk F M (Wp H expandA)) true = k := by
    simp [spend, clashCls, FAsk.isName, hk]
  have h2 : spend clashCls n (.inr (.adopt i n₂) : FAsk F M (Wp H expandA)) false = n false := by
    simp [spend, clashCls, FAsk.isStart]
  rw [h1, h2]
  have hpure : ∀ {β : Type} (d : β), (∀ r ∈ (lawWith (rhW H expandA) (pure (d, z, rs)) T).support, ClashInv r.1.2.1 r.2) ∧
      mean (lawWith (rhW H expandA) (pure (d, z, rs)) T) (fun r => clashPotZ k (n false) r.1.2.1) ≤
        clashPotZ (n true) (n false) z := fun d => by
    rw [lawWith_pure, mean_pure]
    refine ⟨fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hi, ?_⟩
    show clashPotZ k (n false) z ≤ clashPotZ (n true) (n false) z
    unfold clashPotZ
    gcongr
    exact clashG_mono (by omega) le_rfl le_rfl le_rfl
  simp only [engine]
  split
  · split_ifs with hg
    · rw [ora_random_bind, lawWith_call_seq, mean_bind]
      constructor
      · intro r hr
        obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        refine (cont_clash H expandA _ _ ?al1 ?ac1 u.2 (name_inv _ T hi _ u hu) 0 0).1 r hr
        · dsimp only
          exact leaves_bind_with (seedsZ_keeps clashOps hR c _ _ _ _) fun b hb => by
            rcases b with ⟨_, _, _⟩; exact leaves_pure_of (clashOps.trans hb (clashOps.setRun _ _ _))
        · dsimp only
          exact allCalls_bind (seedsZ_calls hR c (randomCalls H expandA c Fpr a s piece keys) _ _ _ _) fun b => by
            rcases b with ⟨_, _, _⟩; exact allCalls_pure _
      · show mean (ro (ν F M) (.sid _) T) _ ≤ clashPotZ (n true) (n false) z
        rw [hk]
        refine name_step _ T hi _ k (n false) _ (fun u hinv =>
          (cont_clash H expandA _ _ ?al2 ?ac2 u.2 hinv k (n false)).2)
        · dsimp only
          exact leaves_bind_with (seedsZ_keeps clashOps hR c _ _ _ _) fun b hb => by
            rcases b with ⟨_, _, _⟩; exact leaves_pure_of (clashOps.trans hb (clashOps.setRun _ _ _))
        · dsimp only
          exact allCalls_bind (seedsZ_calls hR c (randomCalls H expandA c Fpr a s piece keys) _ _ _ _) fun b => by
            rcases b with ⟨_, _, _⟩; exact allCalls_pure _
    · exact hpure _
  · exact hpure _

theorem clashStep_deal (rq : Request) (t₁ t₂ : B32) (hn : ∀ j, (clashCls j (Sum.inr (RAsk.deal rq t₁ t₂) :
    FAsk F M (Wp H expandA))).toNat ≤ n j) :
    ClashStep H expandA c Fpr a s piece keys (Sum.inr (RAsk.deal rq t₁ t₂)) ((z, rs), T) n := by
  rw [clashStep_iff]
  set hR := Hook.random (Wp H expandA) c a s piece Fpr keys
  obtain ⟨k, hk⟩ : ∃ k, n true = k + 1 := ⟨n true - 1, by
    have := hn true; simp [clashCls, FAsk.isName] at this; omega⟩
  have h1 : spend clashCls n (.inr (.deal rq t₁ t₂) : FAsk F M (Wp H expandA)) true = k := by
    simp [spend, clashCls, FAsk.isName, hk]
  have h2 : spend clashCls n (.inr (.deal rq t₁ t₂) : FAsk F M (Wp H expandA)) false = n false := by
    simp [spend, clashCls, FAsk.isStart]
  rw [h1, h2]
  simp only [engine]
  split_ifs with hg
  · rw [ora_random_bind, lawWith_call_seq, mean_bind]
    constructor
    · intro r hr
      obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      refine (cont_clash H expandA _ _ ?dl1 ?dc1 u.2 (name_inv _ T hi _ u hu) 0 0).1 r hr
      · dsimp only
        refine leaves_bind_with (seedsZ_keeps clashOps hR c _ _ _ _) fun b hb => ?_
        rcases b with ⟨_, _, _⟩
        dsimp only
        split_ifs
        · exact leaves_bind_of fun d => by
            rcases d with ⟨_, _⟩; exact leaves_pure_of (clashOps.trans hb ⟨Iff.rfl, rfl, rfl⟩)
        · exact leaves_pure_of hb
      · dsimp only
        refine allCalls_bind (seedsZ_calls hR c (randomCalls H expandA c Fpr a s piece keys) _ _ _ _) fun b => ?_
        rcases b with ⟨_, _, _⟩
        dsimp only
        split_ifs
        · exact allCalls_bind (run_calls hR (randomCalls H expandA c Fpr a s piece keys) (dealer_notSid ..) _)
            fun d => by rcases d with ⟨_, _⟩; exact allCalls_pure _
        · exact allCalls_pure _
    · show mean (ro (ν F M) (.sid _) T) _ ≤ clashPotZ (n true) (n false) z
      rw [hk]
      refine name_step _ T hi _ k (n false) _ (fun u hinv =>
        (cont_clash H expandA _ _ ?dl2 ?dc2 u.2 hinv k (n false)).2)
      · dsimp only
        refine leaves_bind_with (seedsZ_keeps clashOps hR c _ _ _ _) fun b hb => ?_
        rcases b with ⟨_, _, _⟩
        dsimp only
        split_ifs
        · exact leaves_bind_of fun d => by
            rcases d with ⟨_, _⟩; exact leaves_pure_of (clashOps.trans hb ⟨Iff.rfl, rfl, rfl⟩)
        · exact leaves_pure_of hb
      · dsimp only
        refine allCalls_bind (seedsZ_calls hR c (randomCalls H expandA c Fpr a s piece keys) _ _ _ _) fun b => ?_
        rcases b with ⟨_, _, _⟩
        dsimp only
        split_ifs
        · exact allCalls_bind (run_calls hR (randomCalls H expandA c Fpr a s piece keys) (dealer_notSid ..) _)
            fun d => by rcases d with ⟨_, _⟩; exact allCalls_pure _
        · exact allCalls_pure _
  · rw [lawWith_pure, mean_pure]
    refine ⟨fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hi, ?_⟩
    show clashPotZ k (n false) z ≤ clashPotZ (n true) (n false) z
    unfold clashPotZ
    gcongr
    exact clashG_mono (by omega) le_rfl le_rfl le_rfl
end Cases

/-- **One step of the run** keeps the invariant of names, and the potential in the mean. -/
theorem clash_step (x : FAsk F M (Wp H expandA)) (st : RunSt F M) (hi : ClashInv st.1.1 st.2) (n : Bool → ℕ)
    (hn : ∀ i, (clashCls i x).toNat ≤ n i) : ClashStep H expandA c Fpr a s piece keys x st n := by
  obtain ⟨⟨z, rs⟩, T⟩ := st
  by_cases hx : FAsk.plainAsk x = true
  · exact clashStep_plain H expandA c Fpr a s piece keys z rs T hi n x hx
  · rcases x with y | x
    · rcases y with q | y
      · simp [FAsk.plainAsk] at hx
      · cases y
        case sid rq => exact clashStep_sid H expandA c Fpr a s piece keys z rs T hi n rq hn
        all_goals simp [FAsk.plainAsk] at hx
    · cases x
      case start plan => exact clashStep_start H expandA c Fpr a s piece keys z rs T hi n plan hn
      case join plan n₁ => exact clashStep_join H expandA c Fpr a s piece keys z rs T hi n plan n₁ hn
      case adopt i n₂ => exact clashStep_adopt H expandA c Fpr a s piece keys z rs T hi n i n₂ hn
      case deal rq t₁ t₂ => exact clashStep_deal H expandA c Fpr a s piece keys z rs T hi n rq t₁ t₂ hn
      all_goals simp [FAsk.plainAsk] at hx
end Step

theorem clashG_start_le (N S : ℕ) : clashG N S 0 0 ≤ 2 * (N * (65 * N + 64 * S)) := by
  unfold clashG
  cases N with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring_nf; nlinarith

/-- **Names**: the first slip is of kind clash with chance at most `N (65 N + 64 S) / 2^512` for `N` calls of the name
oracle (the forger's, and the joins, adoptions and dealer's answers) and `S` starts. -/
theorem firstClash : FirstSlip .clash := by
  intro _ H expandA F M Fpr c B b hB
  show (Wp H expandA).Pr (slipGame (Wp H expandA) c Fpr B .clash) ≤ kindBound F b .clash
  rw [pr_slipGame]
  have key : outer H expandA c Fpr (fun z => z.slips.head? = some .clash) B ≤
      ((b.names * (65 * b.names + 64 * b.starts) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 512 := by
    unfold outer
    refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
    unfold inner
    refine (mean_lawWith_le_budgets _ clashCls (fun st : RunSt F M => ClashInv st.1.1 st.2) clashPot
      (fun st : RunSt F M => ind (st.1.1.slips.head? = some .clash)) (fun n st _ => ?_)
      (fun x st hst r hr => (clash_step H expandA c Fpr a s _ y.2.1 x st hst (fun i => (clashCls i x).toNat)
        (fun _ => le_rfl)).1 r hr)
      (fun x st n hst hn => (clash_step H expandA c Fpr a s _ y.2.1 x st hst n hn).2)
      (B.rest y.2.2) (n := fun i => if i then b.names else b.starts)
      (fun i => by cases i <;> simp [clashCls] <;> first | exact ((hB y.2.2).2.2.1).law | exact ((hB y.2.2).2.1).law)
      clashInv_init).trans ?_
    · exact (ind_mono fun e => List.mem_of_mem_head? e).trans le_self_add
    · show clashPotZ b.names b.starts (RState.init F M) ≤ _
      unfold clashPotZ
      simp only [RState.init, List.not_mem_nil, ind_neg, not_false_eq_true, zero_add, List.length_nil]
      rw [show (2 : ℝ≥0∞) ^ 513 = 2 * 2 ^ 512 from by rw [pow_succ, mul_comm],
        ← ENNReal.mul_div_mul_left (((b.names * (65 * b.names + 64 * b.starts) : ℕ) : ℝ≥0∞)) (2 ^ 512)
          (c := 2) (by norm_num) (by norm_num)]
      refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast clashG_start_le b.names b.starts
  have hne : ((b.names * (65 * b.names + 64 * b.starts) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 512 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  refine (ENNReal.toReal_mono hne key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  simp only [kindBound]
  push_cast
  ring
end Nunatak.Engine.Bound
