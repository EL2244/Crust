import Pingo.Witness.Signs.Reached
import Pingo.Witness.Signs.Coded

/-! # Pingo: the signature in the game with the engine comes from responses that are tied to the key

The goal of `Signs/All` has no clause on the key behind the responses. Here the run also fits a deal, and for each deal that it fits the responses of each
answered block are those of the deal's key and the summed nonce (`Job.Ties`). The coordinator reaches this goal on the same families. In the control the
shares exceed the key by the constant 1 in the first polynomial.

**Limits.** The path is that of `Signs/All`, so the chances are only shown to be above zero, guessed responses meet such a goal too, and no rate of signing follows.
With the engine no claim says that all answered runs are tied. For the shares of the control the chance of the goal is shown to be zero on ideal coins alone. With the engine,
the control shows runs that sign and fail the clause. Its deal is in the design with no rotation and no public vector. -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest Pingo.Honest.Keyed Pingo.Honest.Toy Game.Engine
open Pingo.Coin (Row rows)
open JointTest (parts offsetVec)
variable {Γ : Family} (κ : Arith Γ) (J : Job Γ)

/-- Some deal gives the public values and the parts of the run, and for each such deal the responses of each answered block are tied to its key. -/
def Bound (p : Public Γ.X) (state : Party Γ → State Γ) (r : Report Γ) : Prop :=
  (∃ d ∈ Γ.deal.support, p.key.2 = image p.key.1.2 d.1 ∧ p.more = d.2.1 ∧ ∀ i, (state i).part = d.2.2 i) ∧ ¬ J.Astray p state r
/-- The goal `Job.needs` with one more clause, on ideal coins and with the engine. -/
def needsAnd (P : Public Γ.X → (Party Γ → State Γ) → Report Γ → Prop) : Goal (scheme Γ) (Report Γ × Honest.Kept Γ) := fun r c => do
  pure ((← J.needs r c) ∧ P c.log.pub (fun i => (r.2 i).getD (c.state i)) r.1)
def neededAnd (P : Public Γ.X → (Party Γ → State Γ) → Report Γ → Prop) : Goal (whole κ) (Report Γ) := fun r c => do
  pure ((← needed κ J r c) ∧ P c.log.pub (fun i => (c.state i).state) r)
/-- The chance of such a goal for the coordinator with the engine, with no corrupt party. -/
def chance (P : Public Γ.X → (Party Γ → State Γ) → Report Γ → Prop) : ℝ :=
  (Model.static fun _ => Γ.row.f : Model (whole κ)).adv κ.rom ∅ (neededAnd κ J P) (network κ J)
/-- For each field that fits, signer set and message, with one block of one attempt. `Served` shows that there are such fields and sets. -/
def Tied (Γ : Family) (off : Γ.X → Finset (Party Γ) → Vec 5 Fq) : Prop :=
  ∀ (κ : Arith Γ) S j (msg : Bytes × Bytes), κ.Fit → msg.1.length < 256 → let J := one S j msg off; 0 < chance κ J (Bound J)

/-- **The family of `RampSigns`.** -/
def RampTied : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime), ρ ∈ rows → ρ.key = .ramp →
  ∀ x ∈ Opened.dealers ρ, let deal := given ((rampOf ρ).deal ρ x.1) x.2
  Tied (design ρ h Scores.printed Pair (deal.map Prod.swap)) fun φ _ => (1024 : Fq)⁻¹ • modq (show Pair from φ).1
/-- **The family of `CodedSigns`.** -/
def CodedTied : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime), ρ ∈ rows → ρ.key = .ramp →
  ∀ x ∈ Opened.dealers ρ, let deal := given ((rampOf ρ).deal ρ x.1) x.2
  Tied (coded ρ h (1024 * Ramp.scale ρ) Pair (deal.map Prod.swap)) fun φ _ => (1024 : Fq)⁻¹ • modq φ.1
/-- **The family of `StockSigns`.** -/
def StockTied : Prop := ∀ (ρ : Row) (row : ρ ∈ rows),
  Tied (plain (few_signers row) ((given (allSets ρ.N ρ.f flat).deal (AllPass ρ)).map Prod.swap)) 0

/-- The constant 1 in the first polynomial. -/
def step : Vec 5 ℤ := Pi.single 0 1
/-- A deal of the key `unit` whose shares sum to `unit + step` in each team. -/
def missing (ρ : Row) : Pair × Unit × (Fin ρ.N → Finset (Fin ρ.N) → Part) :=
  ((unit, 0), (), fun _ _ => { empty with share := (ρ.active : Fq)⁻¹ • modq (unit + step) })
/-- **Control.** In each family, on ideal coins and with one block of one attempt, shares that pass the key by `step` more than the coordinator takes off never meet the goal
with the clause. On each row the deal `missing` is of this kind, and the goal without the clause is met on runs that fail it, on ideal coins and with the engine. -/
def Misses : Prop :=
  (∀ (Γ : Family) S j msg (off : Γ.X → Finset (Party Γ) → Vec 5 Fq) C, let J := one S j msg off
    J.Fit C → (one S j msg fun φ A => off φ A + modq step).Deals → (static Γ).adv (rom Γ) C (needsAnd J (Bound J)) J.network = 0) ∧
  ∀ (ρ : Row) (row : ρ ∈ rows) S j (msg : Bytes × Bytes), msg.1.length < 256 →
    let Γ := plain (few_signers row) (PMF.pure (missing ρ)); let J := one (Γ := Γ) S j msg 0
    J.Fit ∅ ∧ (one (Γ := Γ) S j msg fun _ _ => 0 + modq step).Deals ∧
    0 < (static Γ).adv (rom Γ) ∅ (needsAnd J fun p s r => ¬ Bound J p s r) J.network ∧
    ∀ κ : Arith Γ, κ.Fit → 0 < chance κ J fun p s r => ¬ Bound J p s r
variable {κ J}

theorem bound_of {C g r} (fit : J.Fit C) (deals : J.Deals) (m : r ∈ (fixed g (J.run C)).support) :
    Bound J r.2.log.pub (fun i => (r.1.2 i).getD (r.2.state i)) r.1.1 := by
  obtain ⟨⟨d, hd, dealt⟩, all⟩ := run_good fit m
  refine ⟨⟨d, hd, dealt.2⟩, fun ⟨d, hd, e₁, e₂, e₃, b, u, k, y, v, ht, e⟩ => ?_⟩
  have dealt : (End.of g r d.1).Dealt d := ⟨rfl, e₁, e₂, e₃⟩
  have good : (End.of g r d.1).Good J r.1.1 := all _ e₁ fun n => by
    simp only [End.part, dealt.2.2.2, dealt.2.2.1]
    exact ⟨(deals d hd n).1, (deals d hd n).2 _⟩
  obtain ⟨x, hx⟩ := good.2.1.resolve_left (List.ne_nil_of_mem ht)
  obtain ⟨-, a, p, q⟩ := (good.2.2 x hx).1 _ ht
  exact e (p.nonce ▸ q.toTies)
theorem needsAnd_pos {C P} (pos : 0 < (static Γ).adv (rom Γ) C J.needs J.network)
    (h : ∀ g r, r ∈ (fixed g (J.run C)).support → Can (fix g) (J.needs r.1 r.2) () True () → P r.2.log.pub (fun i => (r.1.2 i).getD (r.2.state i)) r.1.1) :
    0 < (static Γ).adv (rom Γ) C (needsAnd J P) J.network := by
  obtain ⟨g, m, c⟩ := pos_iff.1 pos
  obtain ⟨r, _, c₁, c₂⟩ := can_bind.1 c
  exact pos_iff.2 ⟨g, m, can_bind.2 ⟨r, (), c₁, can_bind.2 ⟨True, (), c₂, can_pure.2 ⟨(eq_true ⟨trivial, h g r (mem_fixed.2 c₁) c₂⟩).symm, rfl⟩⟩⟩⟩
theorem chance_pos (row : Γ.row ∈ rows) (fit : κ.Fit) (job : J.Fit ∅) {P} (pos : 0 < (static Γ).adv (rom Γ) ∅ (needsAnd J P) J.network) :
    0 < chance κ J P := by
  have h : κ.Runs J.L ∅ := ⟨row, fit, fun _ => notMem_empty _, job.2.2.2.1, job.2.2.2.2.1⟩
  have a := reaches h (fun r p s => needsAnd J P (r, fun _ => none) ⟨⟨p, []⟩, s, ⟨default, default, fun _ _ _ => False, fun _ _ _ => none⟩⟩) pos
  have e : neededAnd κ J P = fun r c => onOracles (needsAnd J P (r, fun _ => none) ⟨⟨c.log.pub, []⟩, fun i => (c.state i).state,
      ⟨default, default, fun _ _ _ => False, fun _ _ _ => none⟩⟩) := by
    funext r c; simp only [neededAnd, needsAnd, needed, Job.needs, onOracles, via_bind, via_pure]; rfl
  rwa [← e] at a
theorem tied_of (row : Γ.row ∈ rows) {off} (h : ∀ S j (msg : Bytes × Bytes), msg.1.length < 256 → let J := one (Γ := Γ) S j msg off
    J.Fit ∅ ∧ J.Deals ∧ 0 < (static Γ).adv (rom Γ) ∅ J.needs J.network) : Tied Γ off := fun _ S j msg fit len =>
  have k := h S j msg len
  chance_pos row fit k.1 (needsAnd_pos k.2.2 fun _ _ m _ => bound_of k.1 k.2.1 m)
theorem rampTied : RampTied := fun ρ _ row ramp x hx =>
  tied_of row (Aimed.shapedNeeds ρ row ramp x hx _ Scores.printedHolds.2.1 Coded.printed_live ∅ (Nat.zero_le _)).2
theorem codedTied : CodedTied := fun ρ h row ramp x hx => tied_of row (Coded.codedNeeds ρ h row ramp x hx ∅ (Nat.zero_le _)).2
theorem stockTied : StockTied := fun ρ row =>
  have k := (stockNeeds ρ row ∅ (Nat.zero_le _)).2.2
  tied_of row fun S j msg len => ⟨(k S j msg len).1, (k S j msg len).2.1, (k S j msg len).2.2.1⟩

theorem scale_step (c : Fin 256 → ℤ) (k : Fin 256) : scale c (modq step) (finProdFinEquiv (0, k)) = c k := by
  have a : (finProdFinEquiv ((0 : Fin 5), k)).divNat = 0 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (0, k))
  have b : (finProdFinEquiv ((0 : Fin 5), k)).modNat = k := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (0, k))
  rw [scale, a, b, ringMul, sum_eq_single 0 (fun e _ he => by
    rw [modq, step, Pi.single_eq_of_ne (fun z => he (Fin.ext (by have := congrArg Fin.val z; rw [finProdFinEquiv_apply_val] at this; simpa using this)))]
    simp) (by simp)]
  have : modq step (finProdFinEquiv ((0 : Fin 5), (0 : Fin 256))) = 1 := by decide +kernel
  rw [this]; simp
theorem not_bound {S j msg} {off : Γ.X → Finset (Party Γ) → Vec 5 Fq} {C g r} (fit : (one S j msg off).Fit C)
    (deals : (one S j msg fun φ A => off φ A + modq step).Deals) (m : r ∈ (fixed g ((one S j msg off).run C)).support)
    (c : Can (fix g) ((one S j msg off).needs r.1 r.2) () True ()) :
    ¬ Bound (one S j msg off) r.2.log.pub (fun i => (r.1.2 i).getD (r.2.state i)) r.1.1 := fun ⟨⟨d, hd, e⟩, t⟩ => by
  have t' := (bound_of (J := one S j msg fun φ A => off φ A + modq step) fit deals (run_one S j msg off _ C ▸ m)).2
  obtain ⟨w, _, -, c⟩ := can_bind.1 c
  obtain ⟨-, -, b, u, k, x, v, ht, yes, -, no⟩ : _ ∧ _ := (can_pure.1 c).1 ▸ trivial
  have s := (not_not.1 fun n => t ⟨d, hd, e.1, e.2.1, e.2.2, b, u, k, x, v, ht, n⟩).sum
  have s' := (not_not.1 fun n => t' ⟨d, hd, e.1, e.2.1, e.2.2, b, u, k, x, v, ht, n⟩).sum
  have z : scale x.2.c (modq step) = 0 := by
    have := s.symm.trans s'
    simp only [one, scale_add, ← add_assoc] at this
    exact (left_eq_add.1 this)
  have z' k : (x.2.c k : Fq) = 0 := by rw [← scale_step, z]; rfl
  have z'' (w : Vec 5 Fq) : scale x.2.c w = 0 := funext fun i => by simp [scale, ringMul, z']
  rw [z'', add_zero] at s
  rw [← s, yes] at no
  cases no
theorem signs_missing {T : ℕ} (hT : T ≤ 17) (o) :
    (combine key.pk 0 pick.2 (modq (offsetVec o) + (modq (T • parts nonce).1 + scale challenge (modq (unit + step))))).isSome := by
  have r : rounded key.pk challenge (modq (offsetVec o) + (modq (T • parts nonce).1 + scale challenge (modq (unit + step)))) = 0 := by
    have y : gate.app (modq (T • parts nonce).1) = 0 := gate_zero fun i h => by simp [nonce_off i h]
    have s : gate.app (modq step) = 0 := gate_zero fun i h => Pi.single_eq_of_ne (fun e => by subst e; exact absurd h (by decide)) _
    rw [rounded, scaled, show key.pk.A = gate from rfl, app_add, app_add, gate_zero (offset_off o), y, app_scale, modq_add, app_add, s,
      add_zero, zero_add, zero_add, sub_self]
  rw [combine_some ?_ ?_ ?_]
  · rfl
  · rw [← modq_scale, ← modq_add, ← modq_add]
    have a : size (offsetVec o) ≤ 1 := size_le_iff_abs.2 fun i => by simp only [offsetVec]; split_ifs <;> simp
    have b : size (T • parts nonce).1 ≤ 17000 := size_le_iff_abs.2 fun i => by
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul]
      simp only [parts, nonce, Pi.single_apply]
      split_ifs <;> rw [abs_le] <;> omega
    have c : size (unit + step) ≤ 2 := size_le_iff_abs.2 fun i => by
      simp only [unit, step, Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    have d := size_scale_le (c := challenge) (w := 49) (by decide +kernel) (unit + step)
    have e := size_add_le (T • parts nonce).1 (scale challenge (unit + step))
    exact ((size_centred_modq _).trans (size_add_le _ _)).trans_lt (by omega)
  · rw [show pick.2.c = challenge from rfl, r]
    refine lt_of_le_of_lt (size_le_iff_abs.2 fun i => ?_ : _ ≤ 0) (by norm_num)
    simp [centred]
  · have : useHint false 0 = 0 := by decide +kernel
    rw [show pick.2.c = challenge from rfl, r]
    simp [weight, Honest.hints, highBits_form, this]
theorem misses : Misses := by
  refine ⟨fun Γ S j msg off C => ?_, fun ρ row S j msg len => ?_⟩
  · intro J fit deals
    refine le_antisymm (not_lt.1 fun pos => ?_) ENNReal.toReal_nonneg
    obtain ⟨g, -, c⟩ := pos_iff.1 pos
    obtain ⟨r, _, c₁, c₂⟩ := can_bind.1 c
    obtain ⟨w, _, c₃, c₄⟩ := can_bind.1 c₂
    have k : _ ∧ _ := (can_pure.1 c₄).1 ▸ trivial
    exact not_bound fit deals (mem_fixed.2 c₁) (eq_true k.1 ▸ c₃) k.2
  intro Γ J
  have size := Coin.Proof.rowSizes.2 ρ row
  have lt : #(∅ : Finset (Fin ρ.N)) < ρ.T := by have := size.corrupt; rw [card_empty]; omega
  have T : ρ.active ≤ 17 := size.active.2.1.trans size.corrupt.2.2.2
  have pos : 0 < ρ.active := by have := size.active; omega
  have fit : J.Fit ∅ := ⟨roomy_of row, rfl, lt, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩
  have hd : missing ρ ∈ (PMF.pure (missing ρ)).support := (PMF.mem_support_pure_iff ..).2 rfl
  have pass i A : ((missing ρ).2.2 i A).Passes ρ := (other_share empty _).2 (empty_passes row)
  have sum n : ∑ i ∈ J.L.team n, ((missing ρ).2.2 i (J.L.team n)).share = modq (unit + step) := by
    have ne : ∀ a ≤ 17, 0 < a → ((a : ℕ) : Fq) ≠ 0 := by decide +kernel
    have card : #(J.L.team n) = ρ.active := card_team size.active.2.1 J n
    simp only [missing, sum_const]
    rw [card, ← Nat.cast_smul_eq_nsmul Fq, smul_smul, mul_inv_cancel₀ (ne _ T pos), one_smul]
  have deals : (one (Γ := Γ) S j msg fun _ _ => 0 + modq step).Deals := fun d h n => by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    refine ⟨((sum_team J.L n fun i => ((missing ρ).2.2 i (J.L.team n)).share).trans (sum n)).trans ?_,
      fun M _ _ => exactDraws _ M _ row rfl still_fit (pass _ _)⟩
    rw [modq_add]; exact congrArg _ (zero_add _).symm
  obtain ⟨r, m, pub, -, x, u, v, rep, s, y, e⟩ := Keyed.path (h := few_signers row) row hd (fun i A => full_of row (pass i A))
    (fun A _ i _ => ⟨pass i A, rfl⟩) lt S j len 0
  replace pub : r.2.log.pub = (⟨key, ()⟩ : Public Γ.X) := pub
  have yes : (J.signature ⟨key, ()⟩ 0 (.answered u 0 pick v)).isSome :=
    signature_eq T J () s (a := modq (unit + step)) (e.trans (by rw [sum 0]; exact congrArg _ (congrArg _ (add_zero _).symm))) ▸ signs_missing T _
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨out, ok⟩ := first_valid (J := J) len pub rep (by rw [s]; exact chooses ..) hσ
  have far : ∀ h, useHint h (((0 : Fq) - 1) * 2 ^ 22) ≠ 0 := by decide +kernel
  have met : 0 < (static Γ).adv (rom Γ) ∅ J.needs J.network := by
    refine positive m (ok.seq.2 (can_pure.2 ⟨(eq_true ⟨trivial, pub ▸ key_ne, 0, u, 0, pick, v, ?_, ?_, ?_, ?_⟩).symm, rfl⟩))
    · rw [rep]; exact List.mem_singleton_self _
    · rw [pub, out]; exact hσ
    · exact y.trans_ne (nonce_ne pos)
    · rw [pub]; exact signature_none T J () s (m := 0) (by rw [neg_zero, zero_smul]; rfl) far (congrArg (modq ·.1) y)
  have loose := needsAnd_pos (P := fun p s r => ¬ Bound J p s r) met fun _ _ m c => not_bound (off := 0) fit deals m c
  exact ⟨fit, deals, loose, fun κ k => chance_pos row k fit loose⟩
end Pingo.Witness.Signs
