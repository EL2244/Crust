import Ml87.Glaze.Groups.Proof.Argument.HidesRel
import Ml87.Glaze.Groups.Proof.Argument.HidesTrials
import Ml87.Glaze.Groups.Proof.Argument.HidesWitness
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.HidesBlock` for keys on small groups.
/-! # Hidden values: the commitment to one block -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open Glaze.Game.Argument (Tied Tied.mono each_draws each_unif each_same calls_grow)
variable {Γ : Setting} {α : Type} {κ : Kind} (g : (z : Ora₃ Γ) → z.Ans)
attribute [local irreducible] each HashTree.grow lineOf through pointAt poly coeffs held puts

/-! ## Small chances -/
theorem half_le {n : ℕ} (h : 256 ≤ n) : (2⁻¹ : ℝ≥0∞) ^ n ≤ 2⁻¹ ^ 256 := pow_le_pow_right_of_le_one' (by simp) h
theorem three_le {a b c : ℝ≥0∞} (ha : a ≤ 2⁻¹ ^ 256) (hb : b ≤ 2⁻¹ ^ 256) (hc : c ≤ 2⁻¹ ^ 256) : a + b + c ≤ eps := by
  have : (2⁻¹ : ℝ≥0∞) ^ 256 ≤ eps * 4⁻¹ := by
    rw [eps, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ENNReal.inv_pow, ← pow_add]; exact pow_le_pow_right_of_le_one' (by simp) (by norm_num)
  calc _ ≤ eps * 4⁻¹ + eps * 4⁻¹ + eps * 4⁻¹ + eps * 4⁻¹ := le_add_right (by gcongr <;> exact le_trans ‹_› this)
    _ = eps * (4⁻¹ * 4) := by ring
    _ = eps := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
theorem one_le {a : ℝ≥0∞} (ha : a ≤ 2⁻¹ ^ 256) : a ≤ eps := by simpa using three_le ha zero_le zero_le
theorem unif_once (β : Type) [Fintype β] [Nonempty β] (big : 2 ^ 256 ≤ Fintype.card β) {P : β → Prop} (once : ∀ a a', P a → P a' → a = a') :
    mean (Common.unif β) (fun a => ind (P a)) ≤ 2⁻¹ ^ 256 := by
  by_cases h : ∃ a, P a
  · obtain ⟨a, ha⟩ := h
    refine (mean_ind_mono _ fun a' _ h => once a' a h ha).trans ?_
    rw [mean_ind_eq, unif_apply, ← ENNReal.inv_pow]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast big)
  · exact (mean_le _ fun a _ => (ind_neg fun c => h ⟨a, c⟩).le).trans zero_le
theorem big_degree (κ : Kind) : 2 ^ 256 ≤ Fintype.card (Degree κ) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  calc 2 ^ 256 ≤ (prime ^ 1) ^ 17 := by norm_num
    _ ≤ _ := by gcongr; unfold Kind.span; omega
theorem big_seed : 2 ^ 256 ≤ Fintype.card Seed := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem big_salt : 2 ^ 256 ≤ Fintype.card B32 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- A point is rarely a leaf of the block. -/
theorem leaf_rare {l : PMF α} {z : α → Sealed κ} {A : Fin 16384 → Prop} (h : ∀ p, A p → ∀ v, mean l (fun a => ind ((z a).at p = v)) ≤ 2⁻¹ ^ 700) (b : Name Γ) (y : Ora₃ Γ) :
    mean l (fun a => ind (∃ p, A p ∧ .leaf κ b p ((z a).at p) = y)) ≤ 2⁻¹ ^ 256 := by
  by_cases c : ∃ p v, A p ∧ Ora₃.leaf κ b p v = y
  · obtain ⟨p, v, m, rfl⟩ := c
    refine (mean_ind_mono _ fun a _ ⟨p', _, e⟩ => ?_).trans ((h p m v).trans (half_le (by norm_num)))
    simp only [Ora₃.leaf.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl, e⟩ := e; exact e
  · exact (mean_le _ fun a _ => (ind_neg fun ⟨p, m⟩ => c ⟨p, _, m⟩).le).trans zero_le
/-- The number of an attempt and the salt that a point reads. -/
def saltOf : Ora₃ Γ → Option (ℕ × B32) | .entries _ n s _ => some (n, s) | .matrix t => some (t.said.shown.n, t.said.salt) | _ => none
theorem salt_rare {K : ℕ} (n : ℕ) (y : Ora₃ Γ) : mean (Common.unif (Fin K → B32)) (fun s => ind (∃ k : Fin K, saltOf y = some (n + k, s k))) ≤ 2⁻¹ ^ 256 := by
  by_cases c : ∃ (k : Fin K) (s : B32), saltOf y = some (n + k, s)
  · obtain ⟨k, s, e⟩ := c
    refine (mean_ind_mono (E' := fun v => v k = s) _ fun v _ h => ?_).trans ?_
    · obtain ⟨k', e'⟩ := h
      obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
      obtain rfl : k = k' := Fin.ext (by omega)
      exact b.symm
    · rw [← each_unif, mean_each_update _ k]
      simp only [update_self, mean_const]
      exact unif_once _ big_salt fun _ _ a b => a.trans b.symm
  · exact (mean_le _ fun a _ => (ind_neg fun ⟨k, m⟩ => c ⟨k, _, m⟩).le).trans zero_le

variable (seals : Seals) {P : (Spot κ → Score) → Prop} (hP : ∃ w, P w) (b : Name Γ)
include seals hP in
theorem test_first (γ) (φ : Sealed κ → Degree κ → ℝ≥0∞) :
    mean (sealing P) (fun z => φ z (z.test γ)) = mean (Common.unif _) fun t => mean (sealing P) fun z => φ (remask z γ t) t := by
  simpa only [mean_map, mean_bind] using congrArg (mean · fun x => φ x.1 x.2) ((seals κ P hP).2.2 γ).1
include seals hP in
theorem sealed_rare (f : Front κ) (p v) : mean (sealedBy g P b f) (fun z => ind (z.at p = v)) ≤ 2⁻¹ ^ 700 := by
  rw [sealedBy, mean_map]; exact ((seals κ P hP).2.2 _).2 _ p v
include seals in
theorem key_small (k y) : Small (keyLaw g k b y) := fun w => by
  rw [keyLaw, mean_map]
  refine one_le (le_trans (mean_ind_mono _ fun z _ h => ?_) (leaf_rare (A := fun _ => True) (fun p _ => sealed_rare g seals (keyed_exists k) b y.front p) b w))
  obtain ⟨_, ⟨p, rfl⟩, e⟩ | h | h := h
  exacts [⟨p, trivial, e⟩, h.elim, h.elim]
include seals in
theorem block_small (y K d node) : Small (blockLaw g y K b d node) := fun w => by
  have := three_le (leaf_rare (A := fun _ => True) (fun p _ => sealed_rare g seals (masked_exists y.hat y.ν) b d.1.front p) b w) (salt_rare (K := K) (b.2.2 * K) w) zero_le
  refine le_trans ?_ ((add_zero _).ge.trans this)
  simp only [blockLaw, mean_bind, mean_map, ← mean_add_const]
  refine mean_mono _ fun z _ => ?_
  rw [add_comm, ← mean_add_const]
  refine mean_mono _ fun s _ => (ind_mono fun h => ?_).trans (ind_or_le ..)
  obtain ⟨_, ⟨p, rfl⟩ | ⟨k, rfl⟩, rfl⟩ | ⟨t, k, rfl, -, n, e⟩ | h := h
  exacts [.inr ⟨p, trivial, rfl⟩, .inl ⟨k, rfl⟩, .inl ⟨k, by rw [saltOf, n, e]⟩, h.elim]

/-! ## Secrets, leaves, tree and test -/
theorem mean_front (ds test T) (φ : Front κ × Table₃ Γ → ℝ≥0∞) : mean (run g (reading (front b ds test)) T) φ =
    mean (run g (reading (HashTree.grow (fun l r => ora₃ (.fork l r)) 14 fun p => ds (Fin.ofNat _ p))) T) fun r => φ (⟨r.1, test (g (.degree κ b r.1.top))⟩, r.2) := by
  rw [front, reading_seq, run_seq, mean_bind]
  refine mean_congr _ fun r _ => ?_
  rw [reading_seq, run_challenge g _ (z := .degree κ b r.1.top) trivial, reading_pure, run_pure, mean_pure]
variable (P) in
/-- The public part of a block, and then its secrets. -/
def unsealed : Pen Γ (Blank κ × Sealed κ) := do let y ← blank κ b; (y, ·) <$> sample (sealedBy g P b y.front)
include seals hP in
theorem unsealed_eq (T) : run g (unsealed g P b) T = (sealing P).bind fun z => (Common.unif _).bind fun ds =>
    (run g (reading (front b ds z.test)) T).map fun r => ((⟨ds, r.1⟩, z), r.2) := ext_mean fun φ => by
  simp only [unsealed, blank, bind_assoc, run_seq, run_map, run_bind, mean_bind, mean_map, mean_front, sealedBy]
  rw [mean_comm (sealing P)]
  refine mean_congr _ fun ds _ => (mean_comm ..).trans (Eq.trans (mean_congr _ fun r _ => ?_) (mean_comm ..))
  exact (test_first seals hP (g (.degree κ b r.1.top)) fun z t => φ ((⟨ds, r.1, t⟩, z), r.2)).symm
theorem calls_front (l) (t : _ → Degree κ) : (front b l t).Calls (fun z => (owner z).isSome) 0 :=
  Prog.Calls.bind_le (a := 0) (b := 0) (calls_grow (fun l r => .call_zero (x := Ora₃.fork l r) rfl _) _ _) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
variable {τ : Vault Γ} {T₀ T₂ : Table₃ Γ}
theorem Tabs.redo {c x x'} (t : Tabs (update τ c (some x)) T₀ T₂) (cells : x'.cells = x.cells) (void : x'.void = x.void) (loose : x'.loose = x.loose) :
    Tabs (update τ c (some x')) T₀ T₂ := by
  have shut : x'.shut = x.shut := by simp only [Hidden.shut, cells, void, loose]
  rw [← update_idem (a := c) (some x)]
  exact t.set c x' (fun _ _ => ⟨rfl, rfl⟩) (shut ▸ t.named c x (update_self ..)) (cells ▸ t.cells c x (update_self ..)) (void ▸ t.void c x (update_self ..))
    fun y o m => t.same o fun _ h => by rw [update_self] at h; cases h; rwa [← shut]
/-- A point under a label is open if the hidden value of this label does not shut it. -/
theorem Tabs.miss {c x y} (t : Tabs (update τ c (some x)) T₀ T₂) (o : owner y = some c) (h : y ∉ x.shut) : ∀ c' x', update τ c (some x) c' = some x' → y ∉ x'.shut :=
  fun c' x' a m => by
    obtain rfl : c = c' := Option.some.inj (o.symm.trans (t.named c' x' a y m))
    rw [update_self] at a; cases a; exact h m
def leavesHidden (z : Sealed κ) (ds : Fin 16384 → Seed) : Hidden Γ := ⟨leafCells b z ds, ∅, ∅, none, ⟨0, 0, 0⟩⟩
theorem leaves_shut {z : Sealed κ} {ds y} (h : y ∈ (leavesHidden b z ds).shut) : ∃ p, .leaf κ b p (z.at p) = y := by
  obtain ⟨_, ⟨p, rfl⟩, e⟩ | h | h := h
  exacts [⟨p, e⟩, h.elim, h.elim]
include seals hP in
theorem seal_near (t : Tabs τ T₀ T₂) (new : τ (κ, b) = none) :
    Near (fun r r' => (r.1 = (r'.1.2, r'.1.1.front) ∧ Tabs (update τ (κ, b) (some (leavesHidden b r'.1.2 r'.1.1.leaves))) r.2 r'.2 ∧ Kept (fun _ => False) T₂ r'.2) ∧
        ¬ ∃ y, (∃ root, .digest κ b root r'.1.1.front.test = y) ∧ T₂ y ≠ none) (count T₂ {(κ, b)} * eps + 0 + count T₂ {(κ, b)} * eps)
      (run g (reading (sample (sealing P) >>= fun z => (z, ·) <$> z.commit b)) T₀) (run g (unsealed g P b) T₂) := by
  refine Near.avoid ?_ ?_
  swap
  · refine le_trans (le_of_eq ?_) (count_bound T₂ (κ, b) (Common.unif (Degree κ)) (fun t y => ∃ root, .digest κ b root t = y) (fun _ _ ⟨_, e⟩ => e ▸ rfl) fun y =>
      one_le (unif_once _ (big_degree κ) fun _ _ ⟨_, e⟩ ⟨_, e'⟩ => by simpa using (Ora₃.digest.inj (e.trans e'.symm)).2.2.2))
    simp only [unsealed, blank, bind_assoc, run_seq, run_map, run_bind, mean_bind, mean_map, mean_front, mean_const]
  rw [unsealed_eq g seals hP, reading_seq, reading_sample, run_draw]
  refine Near.draw _ (count_bound T₂ (κ, b) _ (fun z y => ∃ p, True ∧ .leaf κ b p (z.at p) = y) (fun _ _ ⟨_, _, e⟩ => e ▸ rfl) fun y => one_le (leaf_rare (fun p _ v => ?_) b y))
    fun z _ good => ?_
  · exact (test_first seals hP 0 fun z _ => ind (z.at p = v)).le.trans (mean_le _ fun t _ => ((seals κ P hP).2.2 _).2 _ p v)
  have same {y} (o : owner y = some (κ, b)) : T₀ y = T₂ y := t.same o fun _ h => by rw [new] at h; cases h
  have apart (i j : Fin 16384) (h : Ora₃.leaf κ b i (z.at i) = .leaf κ b j (z.at j)) : i = j := (Ora₃.leaf.inj h).2.2.1
  rw [Sealed.commit, map_bind, reading_seq, run_seq, reading_each, run_fresh g (c := fun p d => ⟨.leaf κ b p (z.at p), d⟩) (a := fun _ d => d) (fun _ _ => rfl) apart
    (fun p T h => read_free g (z := .leaf κ b p (z.at p)) id h) fun p => (same rfl).trans (by_contra fun c => good ⟨_, ⟨p, trivial, rfl⟩, c⟩), each_unif, PMF.bind_map]
  refine Glaze.Game.Argument.Tied.bind (Coupled.refl _) fun ds _ e => ?_
  subst e
  rw [Function.comp, reading_map, run_map]
  have off {y} (h : ∀ p, Ora₃.leaf κ b p (z.at p) ≠ y) : puts (fun p => some (⟨.leaf κ b p (z.at p), ds p⟩ : Cell Γ)) T₀ y = T₀ y :=
    puts_off (fun p _ e => by cases e; exact h p) _
  refine Coupled.map (Tied.mono (Tabs.plain g (calls_front b ds z.test) (t.set (κ, b) (leavesHidden b z ds) (fun y o => ⟨off fun p e => o (e ▸ rfl), rfl⟩)
    (fun y m => (leaves_shut b m).elim fun _ e => e ▸ rfl) ?_ (fun _ h => h.elim) fun y o m => (off fun p e => m (.inl ⟨_, ⟨p, rfl⟩, e⟩)).trans (same o)))
    fun r r' c => ⟨by rw [c.1], c.2⟩)
  rintro _ ⟨p, rfl⟩
  exact puts_on (fun i j _ a _ a' h => by cases a; cases a'; exact apart i j h) _ p _ rfl

/-! ## A key block -/
def keyRaw : Pen Γ (Seed × Blank .key) := do
  let y ← blank .key b; let d ← sample (Common.unif Seed); writing (.digest .key b y.front.tree.top y.front.test) d; pure (d, y)
include seals in
theorem key_near (k) (t : Tabs τ T₀ T₂) (new : τ (.key, b) = none) :
    Near (fun r w => r.1 = (w.2.key, w.1.1.2.front, w.1.1.1) ∧ Tabs (update τ (.key, b) (some w.2)) r.2 w.1.2 ∧ Kept (owner · = some (.key, b)) T₂ w.1.2)
      (4 * (count T₂ {(.key, b)} * eps))
      (run g (reading do let z ← sample (sealing (Keyed k)); let f ← z.commit b; (z, f, ·) <$> ora₃ (.digest .key b f.tree.top f.test)) T₀)
      ((run g (keyRaw b) T₂).bind fun r => (keyLaw g k b r.1.2).map (r, ·)) := by
  have left : (do let z ← sample (sealing (Keyed k)); let f ← z.commit b; (z, f, ·) <$> ora₃ (.digest .key b f.tree.top f.test) : Code₃ Γ _) =
      (sample (sealing (Keyed k)) >>= fun z => (z, ·) <$> z.commit b) >>= fun x => (x.1, x.2, ·) <$> ora₃ (.digest .key b x.2.tree.top x.2.test) := by
    simp only [bind_assoc, bind_map_left]
  have right : ((run g (keyRaw b) T₂).bind fun r => (keyLaw g k b r.1.2).map (r, ·)) = (run g (unsealed g (Keyed k) b) T₂).bind fun r => (Common.unif Seed).map fun d =>
      (((d, r.1.1), update r.2 (.digest .key b r.1.1.front.tree.top r.1.1.front.test) (some d)), keyHidden b r.1.1 r.1.2) := ext_mean fun φ => by
    simp only [keyRaw, unsealed, keyLaw, run_seq, run_map, run_bind, run_writing, run_pure, mean_bind, mean_map, mean_pure]
    exact mean_congr _ fun r _ => mean_comm ..
  rw [left, right, reading_seq, run_seq]
  refine ((seal_near g seals (keyed_exists k) b t new).bind (e' := 0) ?_).mono (fun _ _ => id) (by rw [add_zero, add_zero, ← two_mul]; gcongr; norm_num)
  rintro ⟨_, T⟩ ⟨⟨y, z⟩, T'⟩ ⟨⟨rfl, t, kept⟩, good⟩
  have miss := t.miss (y := .digest .key b y.front.tree.top y.front.test) rfl fun m => (leaves_shut b m).elim fun _ e => nomatch e
  rw [reading_map, run_map]
  erw [read_free g (z := .digest .key b y.front.tree.top y.front.test) id
    ((t.rest _ miss).trans ((kept _ (by simp [owner]) id).trans (by_contra fun c => good ⟨_, ⟨_, rfl⟩, c⟩)))]
  rw [PMF.map_comp]
  exact Glaze.Game.Argument.Tied.maps _ fun d => ⟨rfl, (t.put miss _).redo rfl rfl rfl,
    fun w o n => (update_of_ne (fun e => n (by rw [e]; rfl)) ..).trans (kept w o id)⟩

/-! ## A block of attempts -/
def blockRaw (K : ℕ) (node : Seed) : Pen Γ Sketch := do
  let y ← blank .block b; let d ← reading (ora₃ (.digest .block b y.front.tree.top y.front.test))
  let leaves ← sample (Common.unif (Fin K → Seed)); let tree ← reading (growing b K leaves)
  writing (.node b d tree.top) node; pure (y, padWith 0 leaves, tree)
/-- The public part of a block with its node, and then its hidden value. -/
def blockBoth (K : ℕ) (y : Sheet) : Pen Γ ((Seed × Sketch) × Hidden Γ) := do
  let r ← sample (Common.unif Seed) >>= fun node => (node, ·) <$> blockRaw b K node
  (r, ·) <$> sample (blockLaw g y K b r.2 r.1)
include seals in
theorem block_near (K y) (t : Tabs τ T₀ T₂) (new : τ (.block, b) = none) :
    Near (fun r w => (some r.1 = w.1.2.page ∧ r.1.node = w.1.1.1) ∧ Tabs (update τ (.block, b) (some w.1.2)) r.2 w.2 ∧ Kept (owner · = some (.block, b)) T₂ w.2)
      (4 * (count T₂ {(.block, b)} * eps)) (run g (reading (commitBlock b K y)) T₀) (run g (blockBoth g b K y) T₂) := by
  let pt (n : ℕ) (z : Sealed .block) (s) := Ora₃.entries b n s (entriesOf y n (held z.col))
  have left : commitBlock b K y = (sample (sealing (Masked y.hat y.ν)) >>= fun z => (z, ·) <$> z.commit b) >>= fun x =>
      ora₃ (.digest .block b x.2.tree.top x.2.test) >>= fun d => (each K fun k => sample (Common.unif B32) >>= fun s =>
        ((entriesOf y (b.2.2 * K + k) (held x.1.col), s), ·) <$> ora₃ (pt (b.2.2 * K + k) x.1 s)) >>= fun l => growing b K (fun k => (l k).2) >>= fun tree =>
        (⟨x.1, x.2, padWith 0 fun k => (l k).1, tree, ·⟩) <$> ora₃ (.node b d tree.top) := by
    simp only [commitBlock, bind_assoc, bind_map_left, bind_pure_comp]; rfl
  have right : run g (blockBoth g b K y) T₂ = (run g (unsealed g (Masked y.hat y.ν) b) T₂).bind fun r =>
      (run g (reading (ora₃ (.digest .block b r.1.1.front.tree.top r.1.1.front.test))) r.2).bind fun d => (Common.unif (Fin K → B32)).bind fun s =>
        (Common.unif (Fin K → Seed)).bind fun l => (run g (reading (growing b K l)) d.2).bind fun tree => (Common.unif Seed).map fun node =>
          (((node, r.1.1, padWith 0 l, tree.1), blockHidden y K b (r.1.1, padWith 0 l, tree.1) node r.1.2 s), update tree.2 (.node b d.1 tree.1.top) (some node)) :=
    ext_mean fun φ => by
      simp only [blockBoth, blockRaw, unsealed, blockLaw, run_seq, run_map, run_bind, run_writing, run_pure, mean_bind, mean_map, mean_pure]
      simp only [mean_comm (Common.unif Seed)]
      simp only [mean_comm (Common.unif (Fin K → B32))]
      refine mean_congr _ fun r _ => ?_
      simp only [mean_comm (sealedBy g (Masked y.hat y.ν) b r.1.front)]
  rw [left, right, reading_seq, run_seq]
  refine ((seal_near g seals (masked_exists _ _) b t new).bind (e' := count T₂ {(.block, b)} * eps + (count T₂ {(.block, b)} * eps + 0)) ?_).mono (fun _ _ => id)
    (le_of_eq (by ring))
  rintro ⟨_, T⟩ ⟨⟨u, z⟩, T'⟩ ⟨⟨rfl, t, kept⟩, good⟩
  let dg := Ora₃.digest .block b u.front.tree.top u.front.test
  have miss {w T T'} (t : Tabs (update τ (.block, b) (some (leavesHidden b z u.leaves))) T T') (o : owner w = some (.block, b)) (h : ∀ p, .leaf .block b p (z.at p) ≠ w) :=
    t.miss o fun m => (leaves_shut b m).elim h
  have free : T' dg = none := (kept _ (by simp [dg, owner]) id).trans (by_contra fun c => good ⟨_, ⟨_, rfl⟩, c⟩)
  rw [reading_seq, run_seq, read_free g (z := dg) id free, read_free g (z := dg) id ((t.rest _ (miss t (w := dg) rfl fun _ => by simp [dg])).trans free), PMF.bind_map, PMF.bind_map]
  refine Near.draw _ (count_bound T₂ (.block, b) (Common.unif Seed) (fun d w => ∃ root, .node b d root = w) (fun _ _ ⟨_, e⟩ => e ▸ rfl) fun w =>
    one_le (unif_once _ big_seed fun _ _ ⟨_, e⟩ ⟨_, e'⟩ => (Ora₃.node.inj (e.trans e'.symm)).2.1)) fun d _ fresh => ?_
  replace t := t.put (miss t (w := dg) rfl fun _ => by simp [dg]) (some d)
  replace kept : Kept (· = dg) T₂ (update T' dg (some d)) := fun w o n => (update_of_ne n ..).trans (kept w o id)
  simp only [Function.comp]
  generalize update T dg (some d) = T, update T' dg (some d) = T' at t kept ⊢
  rw [reading_seq, reading_each]
  simp only [reading_seq _ fun _ => _ <$> _, reading_sample]
  rw [run_same g _ ((each_draws _ _).left _), each_unif, bind_assoc, run_draw]
  refine Near.draw _ (count_bound T₂ (.block, b) _ (fun s w => owner w = some (.block, b) ∧ ∃ k : Fin K, saltOf w = some (b.2.2 * K + k, s k)) (fun _ _ => And.left) fun w =>
    one_le ((mean_ind_mono _ fun _ _ => And.right).trans (salt_rare _ w))) fun s _ unmet => ?_
  have none' {w} (o : owner w = some (.block, b)) {k : Fin K} (e : saltOf w = some (b.2.2 * K + k, s k)) : T w = none ∧ T' w = none := by
    have : T' w = none := (kept w (by simp [o]) fun a => by rw [a] at e; cases e).trans (by_contra fun c => unmet ⟨w, ⟨o, k, e⟩, c⟩)
    exact ⟨(t.rest _ (miss t o fun _ a => by rw [← a] at e; cases e)).trans this, this⟩
  have apart (i j : Fin K) (h : pt (b.2.2 * K + i) z (s i) = pt (b.2.2 * K + j) z (s j)) : i = j := Fin.ext (Nat.add_left_cancel (Ora₃.entries.inj h).2.1)
  rw [run_seq, run_fresh g (c := fun k d => ⟨pt (b.2.2 * K + k) z (s k), d⟩) (a := fun k d => ((entriesOf y (b.2.2 * K + k) (held z.col), s k), d)) (fun _ _ => rfl) apart
    (fun k T h => by rw [reading_map, run_map]; erw [read_free g (z := pt (b.2.2 * K + k) z (s k)) id h]; rw [PMF.map_comp]; rfl) fun k => (none' rfl rfl).1, each_unif, PMF.bind_map]
  refine Glaze.Game.Argument.Tied.bind (Coupled.refl _) fun l _ e => ?_
  subst e
  have off {w} (h : ∀ k : Fin K, pt (b.2.2 * K + k) z (s k) ≠ w) : puts (fun k : Fin K => some (⟨pt (b.2.2 * K + k) z (s k), l k⟩ : Cell Γ)) T w = T w :=
    puts_off (fun p _ e => by cases e; exact h p) _
  have t' := t.set (T₀' := puts (fun k : Fin K => some (⟨pt (b.2.2 * K + k) z (s k), l k⟩ : Cell Γ)) T) (T₂' := T') (.block, b)
    (blockHidden y K b (u, padWith 0 l, .leaf 0) 0 z s) (fun w o => ⟨off fun p e => o (e ▸ rfl), rfl⟩) ?_ ?_ ?_ fun w o m =>
      (off fun k e => m (.inl ⟨_, .inr ⟨k, rfl⟩, e⟩)).trans (t.rest _ (miss t o fun p e => m (.inl ⟨_, .inl ⟨p, rfl⟩, e⟩)))
  rotate_left
  · rintro _ (⟨_, ⟨p, rfl⟩ | ⟨k, rfl⟩, rfl⟩ | ⟨_, k, rfl, rfl, -⟩ | h)
    exacts [rfl, rfl, rfl, h.elim]
  · rintro _ (⟨p, rfl⟩ | ⟨k, rfl⟩)
    · exact (off fun _ => by simp [pt]).trans (t.cells _ _ (update_self ..) _ ⟨p, rfl⟩)
    · have : padWith 0 l k = l k := dif_pos k.2
      exact (puts_on (fun i j _ a _ a' h => by cases a; cases a'; exact apart i j h) T k ⟨pt _ z (s k), l k⟩ rfl).trans (congrArg some this.symm)
  · rintro _ ⟨w, k, rfl, rfl, n, e⟩
    have := none' (w := .matrix w) rfl (k := k) (by rw [saltOf, n, e])
    exact ⟨(off fun _ => by simp [pt]).trans this.1, this.2⟩
  rw [update_idem] at t'
  rw [Function.comp, run_seq]
  refine Glaze.Game.Argument.Tied.bind (Tabs.plain g (p := growing b K l) (calls_grow (fun l r => .call_zero (x := Ora₃.tree b l r) rfl _) _ _) t') ?_
  rintro ⟨tree, U⟩ ⟨_, U'⟩ ⟨rfl, t, kept'⟩
  have miss := t.miss (y := .node b d tree.top) rfl (by rintro (⟨_, ⟨p, rfl⟩ | ⟨k, rfl⟩, e⟩ | ⟨_, k, e, -⟩ | h) <;> first | cases e | exact h)
  rw [reading_map, run_map]
  erw [read_free g (z := .node b d tree.top) id ((t.rest _ miss).trans ((kept' _ (by simp [owner]) id).trans ((kept _ (by simp [owner]) (by simp [dg])).trans
    (by_contra fun c => fresh ⟨_, ⟨_, rfl⟩, c⟩))))]
  rw [PMF.map_comp]
  exact Glaze.Game.Argument.Tied.maps _ fun node => ⟨⟨rfl, rfl⟩, (t.put miss _).redo rfl rfl rfl,
    fun w o n => (update_of_ne (fun e => n (by rw [e]; rfl)) ..).trans ((kept' w o id).trans (kept w o fun e => n (by rw [e]; rfl)))⟩

end Glaze.Game.Joined.Argument.Hiding
