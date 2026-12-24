import ExactSeeds.SlotSpecified.Witness.SignsTop
import ExactSeeds.SlotSpecified.Witness.Wins
import ExactSeeds.SlotSpecified.Proof.TopClaims
import ExactSeeds.SlotBatch.Witness.PlayedKeySignsRate
/-! # The session among 25 holders on nine slots -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite Setup
open SlotRuns (Engine Wire)
open SlotBatch.Witness
open SlotBatch.Witness.Join (profile engine engine_valid engine_fits engine_sized calls flat asked levels_le runs_node)
open SlotBatch.Witness.Full (block)
open ExactSeeds.Witness (layouts)
open Prep.Design (program)
open GyreHelped.Links (Key Digest)
open scoped ENNReal

theorem reading_small {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {z l l' m n t β brief}
    (sized : Z.Sized z l l' m n t β brief) (M : Mat) : reading Z M z n t ≤ 1 / 2 ^ 127 := by
  obtain ⟨hk, short, ha, most, hη⟩ := sized.numbers
  obtain ⟨paired, -, cap, reads, refused, fresh, first, sets⟩ := sized.batches M
  obtain ⟨a, b, c, d⟩ := ExactSeeds.Joined.Specified.Proof.small_terms (Y := Z.Y M) (N := raw n.batch) (p := n.batch.hashes)
    paired.digest ha most hη (Proof.typed_eq _ ▸ cap) reads refused fresh first sets
  rw [Proof.typed_eq] at b
  have e := sized.runs.2
  have f : (1 : ℝ) / 2 ^ 131 + (1 / 2 ^ 129 + 1 / 2 ^ 200) + 1 / 2 ^ 200 + 1 / 2 ^ 150 + 1 / 2 ^ 129 ≤ 1 / 2 ^ 127 := by norm_num
  exact (add_le_add (add_le_add (add_le_add (add_le_add a b) c) d) e).trans f
theorem even_within {n : ℕ} (h : n ≤ 2 ^ 64) : Within (small 1) (even n) 0 := by
  refine ⟨fun c k => ?_, by simp only [even, large]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl <;> simp only [small, even, large] <;> omega

variable (κ : Eight) (lever brief : Bool) (A : Mat) (msg : Bytes)
theorem key_row : (batches κ lever brief A).KeyRow (Batches.ruled κ A lever) where
  short _ := ⟨fun _ => trivial, fun _ => trivial⟩
  long := ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  spread z h := by
    obtain ⟨l, e⟩ := Option.ite_none_right_eq_some.1 h
    cases e
    exact ⟨fun k _ e => .inr ⟨l, k, e, rfl⟩, fun i _ e => .inr ⟨l, i, e, rfl⟩⟩
  lever := ⟨fun h => (if_pos (h.elim id fun ⟨_, p⟩ => p.2 rfl)).trans_ne nofun, fun _ p => p.2 rfl, fun _ p => p.1⟩
theorem table_reread {D : Prep.Design 25} (K : ExactSeeds.Joined.Specified.Witness.Codes D.setting) {y : D.Order} {Λ node} (h : y.Table Λ node) :
    Prep.Design.Order.Table { y with frame := K.reread y.frame } Λ node := { h with }
theorem table : (Batches.order κ A lever false 0 0).Table (Batches.ruled κ A lever) (Batches.circuit κ A).node :=
  table_reread _ (Batches.table κ A lever false 0 0)
/-- Each list of attempts and gates of the first batch has slots that pass the test on sharings of a party that holds its outputs. -/
theorem admits_first (ν) {req : BatchReq 25} (e : req.attempts = (List.range 36).map fun i => ((0, i), (0, i))) (run rid)
    (o : (batches κ lever brief A).E.Result)
    (held : ∀ s z, (program (Batches.order κ A lever false 0 0)).out s z ≠ none → o.held s z ≠ none)
    (r : RunReq 25) (within : ∀ a ∈ r.attempts ++ r.gates, a.1 = 0 ∧ a.2 < 36) :
    ∃ l, Setup.Admits [(⟨(ν, some none), run, rid, req, some o⟩ : (batches κ lever brief A).Book)] r l := by
  have passed {x : Name} (z : x.1 = 0) {Here} (h : Here (Batches.order κ A lever false 0 0)) : Setup.Passed (J := batches κ lever brief A)
      (Batches.ruled κ A lever) (Batches.circuit κ A).node [⟨(ν, some none), run, rid, req, some o⟩] x Here :=
    ⟨⟨(ν, some none), run, rid, req, some o⟩, by rw [z]; rfl, o, rfl, Batches.order κ A lever false 0 0,
      Batches.get_order κ A lever false 0 fun _ => rfl, Batches.order_ok κ A lever false 0 0, table κ lever A, held, h⟩
  have part (fresh : Bool) {i : ℕ} (hi : i < 36) (t : Fin 768) (ht : fresh → t.val < 512) :
      o.held .large (.part fresh ⟨i, show _ < 55575 by omega⟩ t, slot (i + 0)) ≠ none := by
    refine held _ _ ?_
    refine ((Prep.Proof.sharings _ _ (Batches.order κ A lever false 0 0) .large _ _).1.2 ⟨.inl rfl, ?_⟩)
    cases fresh
    · exact (if_pos hi).trans_ne nofun
    · exact (if_pos ⟨hi, ht rfl⟩).trans_ne nofun
  refine (Joined.Proof.admitted _ _ (batches κ lever brief A) (Batches.ruled κ A lever) (Batches.circuit κ A).node _ r (engine_valid ..) rfl
    (fun _ => trivial) (key_row ..) (fun x hx => ?_) fun x hx => ?_).imp fun _ h => h.1
  · obtain ⟨z, lt⟩ := within x (List.mem_append_right _ hx)
    exact passed z lt
  · obtain ⟨z, lt⟩ := within x (List.mem_append_left _ hx)
    refine passed z ⟨⟨x.2, show _ < 55575 by omega⟩, rfl, lt, ((0, x.2), (0, x.2)), ?_, passed rfl lt, passed rfl lt, fun i => ?_,
      fun i => ?_⟩
    · rw [z]
      show req.attempts[x.2]? = _
      simp [e, lt]
    · exact ⟨_, rfl, o, rfl, _, congrArg (Option.map _) (dif_pos (show x.2 < 55575 by omega)), part false lt i nofun⟩
    · have hi : i.val < 512 := i.2
      refine ⟨_, rfl, o, rfl, .part true ⟨x.2, show _ < 55575 by omega⟩ ⟨i, by omega⟩, ?_, part true lt _ fun _ => hi⟩
      simp only [Setup.address, Setup.below]
      rw [dif_pos (show x.2 < (batches κ lever brief A).D.n from show _ < 55575 by omega), dif_pos (show i.val < 768 by omega)]
      rfl
/-- A result that holds the outputs of the first batch and no others. -/
def exact : (batches κ lever brief A).E.Result :=
  ⟨Classical.arbitrary _, 0, fun s z => ((program (Batches.order κ A lever false 0 0)).out s z).map fun _ => ⟨none, 0, none⟩⟩
theorem exists_plan : ∃ l, Admits [(⟨(0, some none), 0, Classical.arbitrary _, Full.request false, some (exact κ lever brief A)⟩ :
    (batches κ lever brief A).Book)] (asked msg) l :=
  admits_first κ lever brief A 0 rfl 0 _ _ (fun _ _ h => by simpa [exact] using h) _ fun a ha => by
    simp only [asked, List.mem_append, List.mem_map, List.mem_range, or_self] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact ⟨rfl, hi⟩
/-- A session on the first request of `Full`, in slots that the parties hold. -/
def session : (batches κ lever brief A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Batches.order κ A lever false 0 0
  name ν := (ν, some none)
  write _ m := (Fintype.equivFin (Batches.design κ A).setting.Msg m : ℕ)
  back := (Batches.room κ A).lanes.value (program (Batches.plain κ A lever false 0 0))
  O := univ
  S := {j | j.val < 9}
  msg := msg
  plan := (exists_plan κ lever brief A msg).choose
theorem reread_back {D : Prep.Design 25} (R : Room D) (K : ExactSeeds.Joined.Specified.Witness.Codes D.setting) (y : D.Order)
    {Q : D.setting.Program} (e : Q = K.reread (program (R.framed y))) {p b} (h : Q.bundle p = some b) (τ : D.setting.Replies) :
    R.lanes.value (program y) p b (Q.joined b (fun x => (D.setting.kind _).up (τ x)) (Q.maskSlot p)) = τ p := by
  subst e
  exact (R.framed_back p b h).1 τ
theorem session_fits : (session κ lever brief A msg).Fits ∅ 36 := by
  have all : (batches κ lever brief A).preparers (session κ lever brief A msg).y = univ := filter_true_of_mem fun _ _ => mem_univ _
  refine ⟨fun ν => ⟨_, rfl, fun _ _ => rfl, Batches.get_order κ A lever false 0 fun _ => rfl, rfl⟩,
    fun r m _ _ _ => Batches.read_write κ A lever _ r m,
    fun p b h τ => reread_back (Batches.room κ A) _ _ (Batches.program_order κ A lever false 0 0) h τ, fun c w t need => ?_,
    disjoint_empty_right _, ?_, ⟨rfl, le_rfl, le_rfl⟩, (by decide : 0 < 36), le_rfl, (by norm_num : 36 ≤ 2 ^ 16), le_rfl⟩
  · have held := (exists_plan κ lever brief A msg).choose_spec c w t need
    unfold Setup.Holds at held
    rcases e : Wire.batch c w with _ | b <;> rw [e] at held
    · exact (if_pos rfl).mpr held
    obtain ⟨B, hB, o, ho, z, hz, some⟩ := held
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hB)
    cases ho
    exact (if_neg nofun).mpr ⟨z, hz, fun n => some (congrArg (Option.map _) n)⟩
  · rw [all]
    exact ⟨Fintype.card_fin 25, Subset.rfl, Fintype.card_fin 25, subset_univ _,
      (by decide : #({j | j.val < 9} : Finset (Fin 25)) = 9)⟩
theorem calls_le : calls (session κ lever brief A msg) 4 ≤ 2 ^ 14 := by
  have := Batches.last_eq κ A lever false 0 0
  change ((program (Batches.order κ A lever false 0 0)).last + 16 + 36 * (4 + 7)) * (25 + 1) ≤ _
  omega
theorem node_eq : (program (Batches.order κ A lever false 0 0)).nodeChance = 0 :=
  sum_eq_zero fun c _ => by rw [show ((program (Batches.order κ A lever false 0 0)).blocks c).length = 0 from rfl]; simp
open Batch Prep Prep.Design in
theorem gives (b : Bool) : mean (openings (Batches.design κ A).batch (Full.request b))
    (fun o => ind (¬ ∀ P, ∀ i < made (Full.request b) P, o.Gives (Batches.design κ A).batch 0 (Full.request b) P i)) ≤ 90 / 2 ^ 70 := by
  have line (c l) : (Batches.pattern κ A).line (Full.request b) c l = SlotBatch.Witness.slot (l / block c) := slot_spot l
  have drops := Batches.drops κ A
  refine (Prep.Proof.stocked _ _ (Batches.pattern κ A) (Full.request b) (Prep.Proof.batch_sound (Batches.design_ok κ A))
    ⟨drops.nonces, drops.digits, drops.rounds, drops.masks⟩ (fun p hp => ?_)
    (fun s => ?_) fun s s' => ?_).trans_eq (by rw [show Fintype.card (Batches.design κ A).base.σ = 9 from Fintype.card_fin 9]; norm_num)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have := List.mem_range.1 hi
    cases b <;> simp [Full.request, this]
  · have part (P : ExactSeeds.Part) (m n : ℕ) : (([P] ×ˢ List.range m ×ˢ List.range n).filter fun x => SlotBatch.Witness.slot x.2.1 = s).length =
        ((List.range m).filter fun i => SlotBatch.Witness.slot i = s).length * n := by
      rw [List.product_cons, List.nil_product, List.append_nil, List.filter_map, List.length_map]
      exact (length_filter_product _ _ fun i => SlotBatch.Witness.slot i = s).trans (by rw [List.length_range])
    have need : ((coefficients (Full.request b)).filter fun x => SlotBatch.Witness.slot x.2.1 = s).length = if b then 2048 else 5120 := by
      rw [coefficients, List.filter_append, List.length_append, part, part]
      cases b <;> simp [Full.request, Full.few_parts]
    have lines : #{l ∈ range ((Batches.design κ A).lines (Full.request b)) | SlotBatch.Witness.slot l = s} = if b then 2550 else 6175 := by
      cases b
      exacts [card_slot 6175 s, card_slot 2550 s]
    have : ExactSeeds.Batch.Covers [(1196, 92), (1162, 214), (1151, 456)] (if b then 2550 else 6175) (if b then 2048 else 5120) := by
      cases b <;> simp [ExactSeeds.Batch.Covers]
    simp only [line, block, Nat.div_one]
    rw [← need, ← lines] at this
    convert this
  · have need := Full.few_seats b s s'
    have lines := card_pair (if b then 74 else 95) s s'
    refine .inr ⟨(1315, 21), by simp, le_trans (b := 1000 * if b then 74 else 95)
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by convert need)) _) (by cases b <;> decide))
      (Nat.mul_le_mul_left _ (le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (.low, false)))))⟩
    have e : (Batches.design κ A).digits (Full.request b) (.low, false) = 81 * if b then 74 else 95 := by cases b <;> rfl
    simp only [line, block, Nat.div_one, e]
    convert lines <;> rfl
theorem short_le : Setup.short (session κ lever brief A msg).y 36 ≤ 90 / 2 ^ 70 :=
  Join.short_wide lever _ _ _ (Join.short_of (N := 25) _ _ rfl (gives κ A false)) rfl rfl

variable (again : Bool) (e : Rho → Mat)
include again e in
theorem loss_le : (session κ lever brief A msg).loss (flat (calls (session κ lever brief A msg) 4)) 36 (Engine.least brief) ≤ 1 / 2 ^ 30 := by
  have n := calls_le κ lever brief A msg
  have sized := (paging_sized κ lever brief again e true (even_within (n.trans (by norm_num)))).batches A
  have small : ∀ {m : ℕ}, m ≤ 2 ^ 14 → (flat m).runs.calls ≤ 2 ^ 128 ∧ (flat m).tests ≤ 2 ^ 80 ∧ (flat m).approvals ≤ 2 ^ 80 ∧
      (brief → (flat m).batch.tests ≤ 2 ^ 72 ∧ (flat m).tests ≤ 7 * 2 ^ 70) := fun k => by
    refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp only [flat, Counts.runs, Engine.Counts.calls] <;> omega
  replace small := small n
  have h₁ := Joined.Proof.size _ _ (batches κ lever brief A) 256 (flat (calls (session κ lever brief A msg) 4)) brief sized.1 sized.2.1
    (batches_fit κ lever brief A).rings.2.2.1 (engine_sized ..) ⟨by
      obtain ⟨a, b, c, d, f⟩ := sized.2.2.1
      exact ⟨le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) a, b, c, d, f⟩,
    small.1, small.2.1, small.2.2.1, small.2.2.2⟩
  have h₂ (m : ℕ) : 0 ≤ (engine κ lever brief).bound (flat m).runs (Engine.least brief) := by
    unfold Engine.bound Engine.perCall
    positivity
  have h₃ : (program (Batches.order κ A lever false 0 0)).nodeChance.toReal ≤ 0 := by rw [node_eq]; rfl
  have h₄ := mul_le_mul_of_nonneg_left (runs_node κ lever brief) (Nat.cast_nonneg (α := ℝ) 36)
  have h₅ : machinery brief + 0 + (36 : ℕ) * (1 / 2 ^ 240) ≤ 1 / 2 ^ 30 := by cases brief <;> norm_num [machinery]
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right (h₂ _)).trans h₁.le) h₃) h₄).trans h₅
/-- **A short key that is not odd signs often,** on all known streams and points. -/
theorem delivers (H : Bytes → Out) (rid rho) (s : Pair) (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Odd (S := calm lever brief again e) H (rid, rho, image (e rho) s) msg) :
    0.132 ≤ Setup.Session.delivers { session nobody lever brief (e rho) msg with table := t, streams := u, key := y } H ∅ (rho, e rho) s := by
  have Y := session_fits nobody lever brief (e rho) msg
  have rt := Joined.Proof.releases H _ _ _ ∅ (rho, e rho) s
    { session nobody lever brief (e rho) msg with table := t, streams := u, key := y } 36 _ _ _
    (batches_fit nobody lever brief _) (engine_fits nobody lever brief) { Y with } h₁ h₂
    (Join.sign_keeps H _ _ (levels_le nobody lever brief)) (ExactSeeds.Proof.digest_fixedHash ..)
  exact (Joined.Witness.Signing.rate (not_not.1 (not_or.1 even).1) h₁ h₂
    (not_lt.1 fun l => (not_or.1 even).2 ⟨_, ExactSeeds.Proof.digest_fixedHash .., l⟩) ((short_le _ _ _ _ msg).trans (by norm_num))
    (loss_le _ _ _ _ msg again e)).trans rt

/-- What a salt hashes beside its fresh bytes. -/
def beside (A : Mat) (j : Fin 25) : (((kit nobody lever brief again e).paging true).Y A).Beside := ((0 : Digest), (0 : Digest), j)
theorem same_read {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (K : Kit S) (A : Mat) (Q Q') :
    ((K.paging true).low A).read Q = ((K.paging true).low A).read Q' := rfl
theorem same_fill {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (K : Kit S) (A : Mat) (Q j r sent x m) (k : (S.J A).X.read Q r x = some m)
    (own : ∀ w, Q.when w = r → Q.owner w = some j → m w = sent w) : (K.paging true).fill A Q j r sent x = x :=
  ExactSeeds.Joined.Specified.Witness.ownFill_same _ _ k (funext fun w => ite_eq_right_iff.2 fun c => (own w c.1 c.2).symm)
open SeedEngine.Setup.Witness in
theorem signs_of (hT : ToTyped) (hA : AsSession) (hC : ToCell) (hM : Makes) (hS : Splits) : Signs := fun lever brief again => by
  refine ⟨profile lever, Join.wide lever, fun e => ?_⟩
  have good := kit_good nobody lever brief again e
  have fits := paging_fits nobody lever brief again e true
  have sizes : (calm lever brief again e).K.c = 6308 ∧ (calm lever brief again e).K.g = 630 := ⟨by simp only [both], by simp only [both]⟩
  have wraps := filled_wraps good (p := plan lever brief again e) (fun _ => rfl) (plan_target lever brief again e)
  obtain ⟨t, r⟩ := exists_ready (p := plan lever brief again e) fits.keys.1 rfl (fun _ _ h => by cases h; rfl) (plan_fits lever brief again e)
    (fun _ _ => rfl) sizes wraps fits.keys.2.1.2.2.1 (by decide : 0 < 9)
  refine ⟨_, _, _, _, _, _, instance_met nobody lever brief again e true, fun h₁ h₂ h₃ => ?_⟩
  have all : Fintype.card (calm lever brief again e).E.H = 25 := Fintype.card_fin 25
  let T := ((kit nobody lever brief again e).paging true).top.short
  have ok := Serving.under_ok (E := (calm lever brief again e).E) (K := T) (j₀ := (0 : Fin 25)) (K' := Key) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    ((by decide : 8 + 2 ≤ 25).trans_eq all.symm) fun B h => ((mem_covers B).1 h).1.ge.trans' (by decide)
  obtain ⟨F, steady⟩ := exists_steady good Unit (plan lever brief again e).prog t
  have most : (1 + 2 ^ 36) * 2 ^ 14 ≤ 2 ^ 64 := by norm_num
  exact signed_of (Serving.serves (E := (calm lever brief again e).E) (K := T) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (.refl _)) (F () (0 : Key))
    hT hA hC hM hS ok all all (τ := ()) trivial injective_id fits r (fun _ _ => steady () (0 : Key))
    ⟨.small, (_, (0 : Fin 9)), Keygen.out_ne nobody e again (Join.given lever) (s := .small) nofun ⟨.short, .key₁ 0, rfl, rfl, trivial⟩⟩
    (fun j => (0, 0, j)) (b := 2 ^ 36) (n := 2 ^ 14)
    (by norm_num : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36) ((Nat.mul_le_mul_left _ (plan_calls lever brief again e)).trans (by norm_num))
    (plan_small lever brief again e) (session nobody lever brief) (fun _ _ => rfl) (session_fits nobody lever brief)
    (beside lever brief again e) (same_read _) (same_fill _) (fun _ => (by norm_num : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36))
    (fun H A m pk => (Join.sign_calls H pk _ (levels_le nobody lever brief)).mono (calls_le nobody lever brief A m)) most
    (reading_small (paging_sized nobody lever brief again e true (even_within most)))
    fun H m rid rho s t u y => delivers lever brief m again e H rid rho s t u y
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
