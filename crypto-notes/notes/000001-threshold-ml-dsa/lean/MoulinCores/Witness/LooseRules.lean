import MoulinCores.Witness.Reuse
import MoulinCores.Proof.Matrices

/-! # Controls: the bound on what the steps show fails under looser rules

`ShowsBy rule` is the claim `Shows` with another list of allowed calls, and it is `Shows` itself for the true list. The blind vault draws each
reply afresh, so a repeat that shows nothing would break the bound too. The looser rules here allow no direct repeat. The first clause of each
control carries the content: a caller reads no key and puts out a value of the key. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile}

/-- The true vault under the rule `rule`. -/
def ruledBy (rule : Seen p → Ask p → Prop) (key : Key) (x : Ask p) (s : Seen p × Vault p) : PMF (x.Reply × Seen p × Vault p) :=
  if rule s.1 x then (fun r => (r.1, s.1.note x r.1, r.2)) <$> Vault.answer key x s.2 else pure (x.refuse, s)
/-- The blind vault under the rule `rule`. -/
def blindBy (rule : Seen p → Ask p → Prop) (k : Public) (x : Ask p) (s : Seen p × (Name → High)) :
    PMF (x.Reply × Seen p × (Name → High)) :=
  if rule s.1 x then do
    let arc ← match x with | .round a .. => update s.2 a <$> unif High | _ => pure s.2
    let r ← s.1.reply k arc (fun a v => (modq ·.1) <$> given ((s.1.plan a).response (s.1.moves a)) (image k.1.2 · = s.1.coset k.2 a v)) x
    pure (r, s.1.note x r, arc)
  else pure (x.refuse, s)
/-- The claim `Shows` under another rule. -/
def ShowsBy (rule : (p : Profile) → Counts → Seen p → Ask p → Prop) : Prop :=
  ∀ (p : Profile) (N : Counts) (key : Key) (α : ℝ), p.Ok → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 →
  Good key.1.2 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 →
  Bounded (α := Prop) ⟨_, ruledBy (rule p N) key, ({}, {}), (·.1)⟩ ⟨_, blindBy (rule p N) key.pub, ({}, 0), (·.1)⟩ fun y =>
    2 * N.tests * bits 167 + smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k α) * y ^ (1 - 1 / α)
/-- Under the true rules it is `Shows`. -/
theorem showsBy_allows : ShowsBy (fun _ N s => s.Allows N) ↔ Shows := Iff.rfl

/-- The rules, where a block that one attempt has read may open in another attempt under another challenge. -/
def otherReader (p : Profile) (N : Counts) (s : Seen p) : Ask p → Prop
  | .low a slots c => s.Ready a ∧ Fit c ∧ ∀ b ∈ slots, s.reader ((s.plan a).born b, b) = none ∨
      ∃ a' c', s.reader ((s.plan a).born b, b) = some (some (a', c')) ∧ a' ≠ a ∧ c' ≠ c
  | x => s.Allows N x
/-- The rules, where a kit may mask again in another attempt under another challenge. -/
def otherMask (p : Profile) (N : Counts) (s : Seen p) : Ask p → Prop
  | .mask a v => s.Ready a ∧ Fit v.chal ∧ s.pools v.kit ≠ none ∧ s.masks a = none ∧ ∀ a' D, s.masks a' ≠ some (v.kit, v.chal, D)
  | x => s.Allows N x

/-! ## Steps of a run -/
section Steps
variable {rule : Seen p → Ask p → Prop} {α : Type} {x : Ask p} {f : x.Reply → Caller p α}
theorem ruled_all {key : Key} {s : Seen p × Vault p} {P : α × Seen p × Vault p → Prop} (h : rule s.1 x)
    (next : ∀ r ∈ (Vault.answer key x s.2).support, ∀ y ∈ (lawWith (ruledBy rule key) (f r.1) (s.1.note x r.1, r.2)).support, P y) :
    ∀ y ∈ (lawWith (ruledBy rule key) (put x >>= f) s).support, P y := by
  intro y hy
  rw [run_put, PMF.mem_support_bind_iff] at hy
  obtain ⟨r, hr, hy⟩ := hy
  rw [ruledBy, if_pos h] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact next r' hr' y hy
theorem blind_le {k : Public} {s : Seen p × (Name → High)} {φ : α × Seen p × (Name → High) → ℝ≥0∞} {c : ℝ≥0∞} (h : rule s.1 x)
    (next : ∀ r arc, mean (lawWith (blindBy rule k) (f r) (s.1.note x r, arc)) φ ≤ c) :
    mean (lawWith (blindBy rule k) (put x >>= f) s) φ ≤ c := by
  rw [run_put, mean_bind, blindBy, if_pos h]
  cases x <;> simp only [mean_bind', mean_pure', mean_map'] <;>
    first | exact mean_le _ fun r _ => next r _ | exact mean_le _ fun arc _ => mean_le _ fun r _ => next r _
end Steps

/-- The plan of an attempt of the one signer, on the nonce `(0, 0)` and the block born at `(1, 0)`. -/
def plan : Plan (tiny 0) := ⟨univ, (0, 0), ⟨1, 0⟩, fun _ => (1, 0)⟩
/-- One kit, one nonce, one block and three attempts on this nonce and this block, up to their roundings. -/
def prepare {α : Type} (next : Caller (tiny 0) α) : Caller (tiny 0) α := do
  put (.kit (0, 0) 0); let _ ← put (.nonce (0, 0) 0); put (.block ((1, 0), 0) ())
  put (.start (1, 0) plan); put (.start (2, 0) plan); put (.start (3, 0) plan)
  let _ ← put (.enter (1, 0) 0 0 0); let _ ← put (.enter (2, 0) 0 0 0); let _ ← put (.enter (3, 0) 0 0 0)
  put (.round (1, 0) 0 0 ()); put (.round (2, 0) 0 0 ()); put (.round (3, 0) 0 0 ())
  next

/-- What the record holds after `prepare`. -/
structure Prepared (s : Seen (tiny 0)) : Prop where
  (first : s.Ready (1, 0)) (second : s.Ready (2, 0)) (third : s.Ready (3, 0)) (pool : s.pools (0, 0) ≠ none) (masks : s.masks = fun _ => none)
  (kits : s.spentKits = ∅) (reader : s.reader = fun _ => none) (plan₁ : s.plan (1, 0) = plan) (plan₂ : s.plan (2, 0) = plan)

theorem prepare_blind {rule : Seen (tiny 0) → Ask (tiny 0) → Prop}
    (hr : ∀ s x, (∀ a t c, x ≠ .low a t c) → (∀ a v, x ≠ .mask a v) → s.Allows ⟨3, 0⟩ x → rule s x) {α : Type} {next : Caller (tiny 0) α}
    {k : Public} {φ : α × Seen (tiny 0) × (Name → High) → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ s arc, Prepared s → mean (lawWith (blindBy rule k) next (s, arc)) φ ≤ c) :
    mean (lawWith (blindBy rule k) (prepare next) ({}, 0)) φ ≤ c := by
  unfold prepare
  iterate 12
    refine blind_le (hr _ _ (by simp) (by simp) ?_) fun _ _ => ?_
    · simp [Seen.Allows, Seen.note, Seen.plan, plan, Profile.sure, tiny_grid, forall_slot, univ_slot]
  refine h _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Seen.Ready, Seen.note, Seen.plan]

theorem kit_keeps {key : Key} {V : Vault p} {κ known r} (h : r ∈ (Vault.answer key (.kit κ known) V).support) :
    r.2.tries = V.tries := by
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h; rfl
theorem nonce_keeps {key : Key} {V : Vault p} {n known r} (h : r ∈ (Vault.answer key (.nonce n known) V).support) :
    r.2.tries = V.tries := by
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h; rfl
theorem block_keeps {key : Key} {V : Vault p} {b v r} (h : r ∈ (Vault.answer key (.block b v) V).support) :
    r.2.tries = V.tries := by
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h; rfl
theorem start_plans {key : Key} {V : Vault p} {a π r} (h : r ∈ (Vault.answer key (.start a π) V).support) (a' : Name) :
    (r.2.tries a').plan = if a' = a then π else (V.tries a').plan := by
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  by_cases e : a' = a <;> simp [e]
theorem enter_plans {key : Key} {V : Vault p} {a j R u r} (h : r ∈ (Vault.answer key (.enter a j R u) V).support) (a' : Name) :
    (r.2.tries a').plan = (V.tries a').plan := by
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure] at h
  obtain ⟨_, -, h⟩ := h
  split_ifs at h <;> simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h <;> obtain ⟨_, -, rfl⟩ := h <;>
    by_cases e : a' = a <;> simp [e]

/-- What the vault holds after `prepare`: the first two attempts have one nonce and one point. -/
structure Shared (V : Vault (tiny 0)) : Prop where
  nonce : (V.tries (1, 0)).plan.nonce = (V.tries (2, 0)).plan.nonce
  point : (V.tries (1, 0)).point = (V.tries (2, 0)).point

theorem prepare_ruled {rule : Seen (tiny 0) → Ask (tiny 0) → Prop}
    (hr : ∀ s x, (∀ a t c, x ≠ .low a t c) → (∀ a v, x ≠ .mask a v) → s.Allows ⟨3, 0⟩ x → rule s x) {α : Type} {next : Caller (tiny 0) α}
    {key : Key} {P : α × Seen (tiny 0) × Vault (tiny 0) → Prop}
    (h : ∀ s V, Prepared s → Shared V → ∀ y ∈ (lawWith (ruledBy rule key) next (s, V)).support, P y) :
    ∀ y ∈ (lawWith (ruledBy rule key) (prepare next) ({}, {})).support, P y := by
  unfold prepare
  iterate 3
    refine ruled_all (hr _ _ (by simp) (by simp) ?_) fun _ _ => ?_
    · simp [Seen.Allows, Seen.note, Seen.plan, plan, Profile.sure, tiny_grid, forall_slot, univ_slot]
  refine ruled_all (hr _ _ (by simp) (by simp) ?_) fun r4 h4 => ruled_all (hr _ _ (by simp) (by simp) ?_) fun r5 h5 =>
    ruled_all (hr _ _ (by simp) (by simp) ?_) fun r6 h6 => ruled_all (hr _ _ (by simp) (by simp) ?_) fun r7 h7 =>
    ruled_all (hr _ _ (by simp) (by simp) ?_) fun r8 h8 => ruled_all (hr _ _ (by simp) (by simp) ?_) fun r9 h9 =>
    ruled_all (hr _ _ (by simp) (by simp) ?_) fun r10 h10 => ruled_all (hr _ _ (by simp) (by simp) ?_) fun r11 h11 =>
    ruled_all (hr _ _ (by simp) (by simp) ?_) fun r12 h12 => h _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  iterate 9 · simp [Seen.Allows, Seen.note, Seen.plan, plan, Profile.sure, tiny_grid, forall_slot, univ_slot]
  iterate 9 · simp [Seen.Ready, Seen.note, Seen.plan]
  have e1 : (r9.2.tries (1, 0)).plan = plan := by
    rw [enter_plans h9, enter_plans h8, enter_plans h7, start_plans h6, start_plans h5, start_plans h4]; simp
  have e2 : (r9.2.tries (2, 0)).plan = plan := by
    rw [enter_plans h9, enter_plans h8, enter_plans h7, start_plans h6, start_plans h5]; simp
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h10
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h11
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h12
  exact ⟨by simp [e1, e2], by simp [e1, e2]⟩

/-- A caller that wins for sure beside the true vault and with chance at most 1/16 beside the blind one refutes the bound. -/
theorem refutes {rule : (p : Profile) → Counts → Seen p → Ask p → Prop} (D : Key → Caller (tiny 0) Prop)
    (real : ∀ key, ∀ y ∈ (lawWith (ruledBy (rule _ ⟨3, 0⟩) key) (D key) ({}, {})).support, y.1)
    (blind : ∀ key : Key, mean (lawWith (blindBy (rule _ ⟨3, 0⟩) key.pub) (D key) ({}, 0)) (fun y => ind y.1) ≤ 16⁻¹) : ¬ ShowsBy rule := by
  intro H
  obtain ⟨A, hA⟩ : ∃ A, Good A := by
    by_contra n
    have g := goodMatrices
    rw [GoodMatrices, Smoothing.Mostly, mean_congr _ (g' := fun _ => 1) fun A _ =>
      ind_pos (show ¬ Smoothing.Even (1 / 2 ^ 111) (√32 * 1183) 1183 A from fun e => n ⟨A, e⟩), mean_const] at g
    exact absurd g (by simp only [one_div, not_le, ENNReal.inv_lt_one]; exact one_lt_pow₀ (by norm_num) (by norm_num))
  have b := H (tiny 0) ⟨3, 0⟩ ((0, A), 0) 2 (tiny_ok 0) (by norm_num) le_rfl (by norm_num) hA (by simp [size]) (by simp [size])
    (by simp [KeyTest, cross, sideSquares, Negacyclic.mul, Negacyclic.elt, Finset.sum_apply]) (D ((0, A), 0))
  simp only [Run.odds, ← mean_ind] at b
  have e1 : mean (lawWith (ruledBy (rule _ ⟨3, 0⟩) ((0, A), 0)) (D ((0, A), 0)) ({}, {})) (fun y => ind y.1) = 1 := by
    rw [mean_congr _ (g' := fun _ => 1) fun y hy => ind_pos (real _ y hy), mean_const]
  have e2 := ENNReal.toReal_mono (by norm_num) (blind ((0, A), 0))
  rw [e1] at b
  have y0 := ENNReal.toReal_nonneg (a := mean (lawWith (blindBy (rule _ ⟨3, 0⟩) (Key.pub ((0, A), 0))) (D ((0, A), 0)) ({}, 0)) fun y => ind y.1)
  generalize (mean (lawWith (blindBy (rule _ ⟨3, 0⟩) (Key.pub ((0, A), 0))) (D ((0, A), 0)) ({}, 0)) fun y => ind y.1).toReal = y at b e2 y0
  have h1 : y ^ (1 - 1 / 2 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow y0 e2 (by norm_num)).trans_eq ?_
    rw [show (16⁻¹ : ℝ≥0∞).toReal = (1 / 4) ^ 2 by norm_num, show (1 - 1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  have h2 : bits 110 ≤ 1 / 10 := by
    rw [bits, Real.rpow_neg (by norm_num), show (110 : ℝ) = ((110 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h3 : 0 < bits 110 := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : smoothFactor ≤ 5 / 4 := by rw [smoothFactor, div_le_iff₀ (by linarith)]; linarith
  have h5 : 0 ≤ smoothFactor := div_nonneg (by linarith) (by linarith)
  have h6 : smoothFactor ^ 6 ≤ (5 / 4) ^ 6 := pow_le_pow_left₀ h5 h4 6
  have h7 := mul_le_mul h6 h1 (Real.rpow_nonneg y0 _) (by norm_num)
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add, ENNReal.toReal_one] at b
  norm_num at h7 b
  linarith

theorem card_residues [Fintype (Vec 6 Fq)] : (Fintype.card (Vec 6 Fq) : ℝ≥0∞) = (q : ℝ≥0∞) ^ 1536 := by
  have n : Nat.card (Fin (6 * 256)) = 1536 := Nat.card_fin _
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, n, Nat.cast_pow]

theorem otherReader_of {N : Counts} (s : Seen p) (x : Ask p) (h : ∀ a t c, x ≠ .low a t c) (g : s.Allows N x) : otherReader p N s x := by
  cases x <;> first | exact g | exact absurd rfl (h _ _ _)
theorem otherMask_of {N : Counts} (s : Seen p) (x : Ask p) (h : ∀ a v, x ≠ .mask a v) (g : s.Allows N x) : otherMask p N s x := by
  cases x <;> first | exact g | exact absurd rfl (h _ _)
theorem onSlots_univ {β : Type} [Zero β] (v : Place → β) : onSlots (p := p) univ v = v := funext fun i => by simp [onSlots]
theorem one_ne_neg : one ≠ -one := fun e => by simpa [one] using congrFun e 0
theorem one_ne_zero' : one ≠ 0 := fun e => by simpa [one] using congrFun e 0
/-- An event on the output of a caller. -/
def Gives {τ α : Type} (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (s : τ) (D : Caller p α) (a : α) : ℝ≥0∞ :=
  mean (lawWith h D s) fun y => ind (y.1 = a)
theorem refutes' {rule : (p : Profile) → Counts → Seen p → Ask p → Prop} {α : Type} (D : Caller (tiny 0) α) (f : Key → α)
    (real : ∀ key, ∀ y ∈ (lawWith (ruledBy (rule _ ⟨3, 0⟩) key) D ({}, {})).support, y.1 = f key)
    (blind : ∀ k a, Gives (blindBy (rule _ ⟨3, 0⟩) k) ({}, 0) D a ≤ 16⁻¹) : ¬ ShowsBy rule := by
  refine refutes (fun key => (· = f key) <$> D) (fun key y hy => ?_) fun key => ?_
  · rw [lawWith_map] at hy
    obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact real key y' hy'
  · rw [lawWith_map, mean_map]; exact blind _ _

/-! ## Two attempts read one block -/
/-- Opens the block in two attempts, under `1` and `-1`, and gives the difference over 32. It reads no key. -/
def readTwice : Caller (tiny 0) (Vec 6 Fq) := prepare do
  let ψ ← put (.low (1, 0) univ one); let ψ' ← put (.low (2, 0) univ (-one))
  pure fun i => (ψ' i - ψ i) * 32⁻¹

theorem first_read {s : Seen (tiny 0)} (hs : Prepared s) : otherReader _ ⟨3, 0⟩ s (.low (1, 0) univ one) :=
  ⟨hs.first, fit_one, fun _ _ => .inl (by simp [hs.reader])⟩
theorem second_read {s : Seen (tiny 0)} (hs : Prepared s) (ψ) :
    otherReader _ ⟨3, 0⟩ (s.note (.low (1, 0) univ one) ψ) (.low (2, 0) univ (-one)) := by
  refine ⟨hs.second, Fit.neg fit_one, fun b _ => .inr ⟨(1, 0), one, ?_, by simp, one_ne_neg⟩⟩
  have : (s.note (.low (1, 0) univ one) ψ).plan (2, 0) = plan := hs.plan₂
  rw [this]; simp [Seen.note, hs.plan₁, plan, Subsingleton.elim b 0]

theorem readTwice_true (key : Key) :
    ∀ y ∈ (lawWith (ruledBy (otherReader _ ⟨3, 0⟩) key) readTwice ({}, {})).support, y.1 = modq key.2.2 := by
  refine prepare_ruled (fun s x h _ => otherReader_of s x h) fun s V hs hV => ?_
  refine ruled_all (first_read hs) fun r1 h1 => ruled_all (second_read hs _) fun r2 h2 y hy => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h1
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h2
  obtain rfl := mem_lawWith_pure.1 hy
  funext i
  simp only [onSlots_univ, Vault.low, hV.point, neg_scale, scale_one, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.ofNat_apply]
  linear_combination modq key.2.2 i * inv32

theorem readTwice_blind (k : Public) (a : Vec 6 Fq) :
    Gives (blindBy (otherReader _ ⟨3, 0⟩) k) ({}, 0) readTwice a ≤ ((q : ℝ≥0∞) ^ 1536)⁻¹ := by
  refine prepare_blind (fun s x h _ => otherReader_of s x h) fun s arc hs => ?_
  refine blind_le (first_read hs) fun ψ arc => ?_
  rw [run_put, mean_bind, blindBy, if_pos (second_read hs _)]
  simp only [Seen.reply, mean_bind', mean_pure', mean_map', mean_lawWith_pure, onSlots_univ]
  refine (mean_ind_mono _ (E' := fun x => x = fun i => ψ i + 32 * a i) fun x _ h => funext fun i => ?_).trans ?_
  · have := congrFun h i
    linear_combination 32 * this - (x i - ψ i) * inv32
  · rw [mean_ind_eq, unif_apply]
    exact (congrArg _ card_residues).le

/-- Control: let a block open in a second attempt under another challenge. Then a caller that reads no key and keeps all other rules puts out
`s₂` for sure beside the true vault, under each key. Beside the blind vault it puts out each value with chance at most `q^-1536`, so the bound of
`Shows` fails. -/
theorem reader_needed :
    (∀ key : Key, ∀ y ∈ (lawWith (ruledBy (otherReader _ ⟨3, 0⟩) key) readTwice ({}, {})).support, y.1 = modq key.2.2) ∧
    (∀ k a, Gives (blindBy (otherReader _ ⟨3, 0⟩) k) ({}, 0) readTwice a ≤ ((q : ℝ≥0∞) ^ 1536)⁻¹) ∧ ¬ ShowsBy otherReader :=
  ⟨readTwice_true, readTwice_blind, refutes' readTwice _ readTwice_true fun k a => (readTwice_blind k a).trans <|
    ENNReal.inv_le_inv.2 (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 1 ≤ 1536 by norm_num)))⟩

/-! ## Three attempts take one kit -/
/-- Masks with one kit in three attempts on one nonce, under `c`, `-c` and 0. It reads no key. -/
def maskAgain (c : Chal) : Caller (tiny 0) Fp := prepare (maskThrice (1, 0) (2, 0) (3, 0) (0, 0) c)

section
variable {c : Chal} (hc : Fit c) (h0 : c ≠ 0) {s : Seen (tiny 0)} (hs : Prepared s)
include hc h0 hs
omit h0 in
theorem first_mask : otherMask _ ⟨3, 0⟩ s (.mask (1, 0) { msg := [], chal := c, kit := (0, 0) }) :=
  ⟨hs.first, hc, hs.pool, by simp [hs.masks], by simp [hs.masks]⟩
theorem second_mask (D) : otherMask _ ⟨3, 0⟩ (s.note (.mask (1, 0) { msg := [], chal := c, kit := (0, 0) }) D)
    (.mask (2, 0) { msg := [], chal := -c, kit := (0, 0) }) := by
  have ne : c ≠ -c := fun e => h0 (funext fun i => by have := congrFun e i; simp at this ⊢; omega)
  refine ⟨hs.second, Fit.neg hc, hs.pool, by simp [Seen.note, hs.masks], fun a' D' => ?_⟩
  by_cases e : a' = (1, 0) <;> simp [Seen.note, hs.masks, e, ne]
omit hc in
theorem third_mask (D D') : otherMask _ ⟨3, 0⟩ ((s.note (.mask (1, 0) { msg := [], chal := c, kit := (0, 0) }) D).note
    (.mask (2, 0) { msg := [], chal := -c, kit := (0, 0) }) D') (.mask (3, 0) { msg := [], chal := 0, kit := (0, 0) }) := by
  refine ⟨hs.third, fit_zero, hs.pool, by simp [Seen.note, hs.masks], fun a' D' => ?_⟩
  by_cases e : a' = (1, 0) <;> by_cases e' : a' = (2, 0) <;> simp [Seen.note, hs.masks, e, e', h0]
end

theorem maskAgain_true {c : Chal} (hc : Fit c) (h0 : c ≠ 0) (key : Key) :
    ∀ y ∈ (lawWith (ruledBy (otherMask _ ⟨3, 0⟩) key) (maskAgain c) ({}, {})).support,
      y.1 = 2 * gain 320 * (∑ i, scale c key.2.1 i ^ 2 : ℤ) := by
  refine prepare_ruled (fun s x _ h => otherMask_of s x h) fun s V hs hV => ?_
  refine ruled_all (first_mask hc hs) fun r1 h1 => ruled_all (second_mask hc h0 hs _) fun r2 h2 =>
    ruled_all (third_mask h0 hs _ _) fun r3 h3 y hy => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h1
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h2
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h3
  obtain rfl := mem_lawWith_pure.1 hy
  simp only [Vault.masked, statistic_zero, hV.nonce, ← statistic_add_neg 320 key.2.1 (V.nonces (V.tries (2, 0)).plan.nonce) c]
  ring

theorem maskAgain_blind {c : Chal} (hc : Fit c) (h0 : c ≠ 0) (k : Public) (a : Fp) :
    Gives (blindBy (otherMask _ ⟨3, 0⟩) k) ({}, 0) (maskAgain c) a ≤ (prime : ℝ≥0∞)⁻¹ := by
  refine prepare_blind (fun s x _ h => otherMask_of s x h) fun s arc hs => ?_
  refine blind_le (first_mask hc hs) fun D arc => blind_le (second_mask hc h0 hs _) fun D' arc => ?_
  rw [run_put, mean_bind, blindBy, if_pos (third_mask h0 hs _ _)]
  simp only [Seen.reply, mean_bind', mean_pure', mean_lawWith_pure]
  have two : (2 : Fp) * 181242272808961 = 1 := by decide +kernel
  refine (mean_ind_mono _ (E' := fun x => x = (D + D' - a) * 181242272808961) fun x _ h => ?_).trans ?_
  · linear_combination (-181242272808961) * h - x * two
  · rw [mean_ind_eq, unif_apply]; simp

/-- Control: let a kit mask again in another attempt under another challenge. Then for each admitted `c` other than 0 a caller that reads no key and
keeps all other rules puts out `2 g ‖c s₁‖²` for sure beside the true vault, under each key. Beside the blind vault it puts out each value with
chance at most `1/P`, so the bound of `Shows` fails. -/
theorem kit_needed : (∀ c, Fit c → c ≠ 0 →
    (∀ key : Key, ∀ y ∈ (lawWith (ruledBy (otherMask _ ⟨3, 0⟩) key) (maskAgain c) ({}, {})).support,
      y.1 = 2 * gain 320 * (∑ i, scale c key.2.1 i ^ 2 : ℤ)) ∧
    ∀ k a, Gives (blindBy (otherMask _ ⟨3, 0⟩) k) ({}, 0) (maskAgain c) a ≤ (prime : ℝ≥0∞)⁻¹) ∧ ¬ ShowsBy otherMask :=
  ⟨fun _ hc h0 => ⟨maskAgain_true hc h0, maskAgain_blind hc h0⟩, refutes' (maskAgain one) _ (maskAgain_true fit_one one_ne_zero')
    fun k a => (maskAgain_blind fit_one one_ne_zero' k a).trans <| ENNReal.inv_le_inv.2 (by norm_num)⟩

end MoulinCores.Witness
