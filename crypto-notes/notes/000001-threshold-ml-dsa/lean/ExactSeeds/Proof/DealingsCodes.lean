import ExactSeeds.Proof.DealingsDraw
/-! # Dealers on a code give the draws of the model -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Matrix ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N} {r : BatchReq N}

/-! ## Pools -/

theorem m_le (s : Pool) : s.m ≤ 2 ^ s.n := by cases s <;> norm_num [Pool.m, Pool.n, q]
theorem num_val (s : Pool) (x : ZMod s.m) : num s.n (bit x.val) = x.val := by
  rw [num_bit, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le (m_le s))]
theorem absorbs_family (s : Pool) (D : ℕ → Vec 6 Fq) : s.absorbs (if s.family = .round then D else 0) = s.absorbs D := by
  cases s <;> rfl
theorem place_lt {a n : ℕ} (h : a < n) (k : Fin (6 * 256)) : 1536 * a + k < 1536 * n := by have := k.2; omega
theorem at_place {α : Type} (x : ℕ → Vec 6 α) (a : ℕ) (k : Fin (6 * 256)) :
    x ((1536 * a + k) / 1536) (.ofNat _ (1536 * a + k)) = x a k := by
  have := k.2
  congr 1
  · omega
  · exact Fin.ext (by show (1536 * a + k.val) % (6 * 256) = _; omega)
/-- The ties of a family hold if they hold line by line in its pools. -/
theorem true_of {y : ℕ → G.nonce.In} {z : ℕ → G.round.In} {T : Pool → ℕ → ℕ} {ξ : Residues} {D : ℕ → Vec 6 Fq} {F : Family}
    (hy : F = .nonce → ∀ l < G.lines r, G.nonce.Tie (y l) (ξ.nonce l))
    (hz : F = .round → ∀ l < Pool.round.count G r, G.round.Tie (z l) (ξ.line G .round l + Pool.round.absorbs D l))
    (hT : ∀ s : Pool, s.family = F → s.n = 10 → ∀ l < s.count G r, (T s l + 1024) / 2 ^ 10 ≤ 19 ∧
      (T s l : ZMod s.m) = s.sign * ξ.line G s l + s.absorbs D l) : (Entries.of G y z T).True r ξ D F := by
  cases F with
  | nonce => exact hy rfl
  | round =>
    intro a ha k
    have := hz rfl _ (place_lt ha k)
    simp only [Residues.line, Pool.absorbs] at this
    rwa [at_place ξ.round, at_place D] at this
  | digit =>
    intro u l hl
    obtain ⟨a, b⟩ := hT (.digit u) rfl rfl l hl
    exact ⟨(Nat.div_le_div_right (Nat.le_add_right _ _)).trans a, b.trans (by simp [Pool.sign, Pool.family, Pool.absorbs, Residues.line])⟩
  | mask =>
    intro P i hi j hj
    obtain ⟨a, b⟩ := hT (.mask P) rfl rfl ((G.lay P).slots * i + j) (by show _ < _ * _; nlinarith)
    refine ⟨a, b.trans ?_⟩
    simp only [Pool.sign, Pool.family, Pool.absorbs, Residues.line, if_true]
    rw [Nat.mul_add_div (G.lay P).pos, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero, neg_one_mul,
      sub_eq_add_neg]
theorem mean_uniform (ι : Type) [Fintype ι] (n : Pool → ℕ) (g : Cells ι → ℝ≥0∞) : mean (uniform ι n) g =
    mean (unif ((s : Pool) → Fin (n s) → ι → ZMod s.m)) fun x => g fun s => spread 0 (x s) := mean_map ..
theorem uniform_support {ι : Type} [Fintype ι] {n : Pool → ℕ} {x : Cells ι} (h : x ∈ (uniform ι n).support) {s : Pool} {g : ℕ}
    (hg : n s ≤ g) : x s g = 0 := by
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact dif_neg (not_lt.2 hg)

/-! ## Codes -/

variable {K k : ℕ} [NeZero K] {P ι : Type} [Fintype ι] {c : Coded N K P ι} {S : Sets N G.f}
theorem group_lt {s : Pool} {l : ℕ} (h : l < s.count G r) : l / K < Coded.groups (K := K) G r s := by
  have := NeZero.pos K
  have a := Nat.div_mul_le_self l K
  rw [Coded.groups, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le this, add_mul]
  omega
omit [NeZero K] in
theorem row_at (l : ℕ) : K * (l / K) + (l : ZMod K).val = l := by rw [ZMod.val_natCast, Nat.div_add_mod]
theorem at_row (g : ℕ) (i : ZMod K) : (K * g + i.val) / K = g ∧ ((K * g + i.val : ℕ) : ZMod K) = i := by
  refine ⟨?_, by simp⟩
  rw [Nat.mul_add_div (NeZero.pos K), Nat.div_eq_of_lt (ZMod.val_lt i), add_zero]
/-- A move of the pieces along the right inverse moves the rows by the given vector. -/
theorem rows_add (hc : c.Valid S.H k) (p : Cells ι) {x x' : Cells ι} {s : Pool} {g : ℕ} {w : ZMod K → ZMod s.m}
    (h : x' s g = x s g + c.inverse r s g *ᵥ w) :
    c.code.mod s.m *ᵥ c.value G S r p x' s g = c.code.mod s.m *ᵥ c.value G S r p x s g + w := by
  obtain ⟨one, off⟩ := (hc.2.2 s).2 r g
  have : c.value G S r p x' s g = c.value G S r p x s g + c.inverse r s g *ᵥ w := funext fun d => by
    simp only [Coded.value, h, Pi.add_apply]
    split_ifs with e
    · simp [mulVec, off d e]
    · ring
  rw [this, mulVec_add, mulVec_mulVec, one, one_mulVec]
theorem rows_fit (hc : c.Valid S.H k) (p κ : Cells ι) (y : PerLine) {s : Pool} {l : ℕ} (h : l < s.count G r) :
    (c.code.mod s.m *ᵥ c.value G S r p (c.fit G S r p κ y) s (l / K)) l = y s l := by
  rw [rows_add hc p rfl, Pi.add_apply, row_at, if_pos h, add_sub_cancel]
theorem clear_add (hc : c.Valid S.H k) {x x' : Cells ι} {s : Pool} {g : ℕ} {w : ZMod K → ZMod s.m}
    (h : x' s g = x s g + c.inverse r s g *ᵥ w) (hw : ∀ i : ZMod K, ¬ K * g + i.val < s.count G r → w i = 0) :
    c.fit G S r 0 x' 0 s g = c.fit G S r 0 x 0 s g := by
  simp only [Coded.fit, rows_add hc 0 h, h, add_assoc, ← mulVec_add]
  congr 2
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs with e
  · ring
  · rw [hw i e, add_zero]

theorem coded_sound (hc : c.Valid S.H k) : (c.dealers G S k).Sound := by
  intro r p κ ξ e D F y he tie
  have line (s : Pool) (hs : s.family = F) (l : ℕ) (hl : l < s.count G r) : ∃ T ≤ (c.chain l).most s.n,
      (T : ZMod s.m) = s.sign * ξ.line G s l + s.absorbs D l ∧ num ((c.chain l).most s.n).size ((c.chain l).bits s.n fun d =>
        if c.party r s (l / K) (c.code.dealer d) ∈ S.H then (e s.family).elim 0 (· s (l / K) d) else
          bit (s.sign * c.value G S r p (c.fit G S r p κ (ξ.line G)) s (l / K) d + c.shift D s (l / K) d).val) = T := by
    subst hs
    generalize hv : (fun d => if c.party r s (l / K) (c.code.dealer d) ∈ S.H then (e s.family).elim 0 (· s (l / K) d) else
      bit (s.sign * c.value G S r p (c.fit G S r p κ (ξ.line G)) s (l / K) d + c.shift D s (l / K) d).val) = v
    choose T hb hT hE using fun i => rows s.n ι (c.chain i) v
    refine ⟨T l, hT l, ?_, by rw [hb, num_bit, Nat.mod_eq_of_lt ((hT l).trans_lt (Nat.lt_size_self _))]⟩
    have := absorb s.m P (ZMod K) ι c.code c.takes (fun i => (c.chain i).off s.n) (fun i => s.absorbs D (K * (l / K) + i.val))
      (s.sign • c.value G S r p (c.fit G S r p κ (ξ.line G)) s (l / K)) (fun d => num s.n (v d)) T (by convert (hc.2.2 s).1)
      (fun d => ?_) (fun i => by rw [hE, (hc.2.1 i).1]) l
    · rw [this, mulVec_smul, Pi.smul_apply, rows_fit hc p κ _ hl, row_at, smul_eq_mul]
    refine .trans (b := s.sign * c.value G S r p (c.fit G S r p κ (ξ.line G)) s (l / K) d + c.shift D s (l / K) d) ?_
      (by unfold Coded.shift; congr!)
    subst hv
    beta_reduce
    split_ifs with h
    · have := tie s rfl _ (group_lt hl) d h
      rw [he, Option.elim_some, this]
      simp only [Coded.value, if_pos h, add_zero, Coded.shift, absorbs_family]
    · rw [num_val, ZMod.natCast_zmod_val]
  dsimp only [Coded.dealers]
  refine true_of (G := G.onCodes k) (fun h l hl => ?_) (fun h l hl => ?_) fun s hs hn l hl => ?_
  · obtain ⟨T, a, b, e⟩ := line .nonce h.symm l hl
    have two : 2 ^ k ≤ 126 := (Nat.pow_le_pow_right (by norm_num) hc.1).trans (by norm_num)
    exact e ▸ ⟨(Nat.div_le_div_right a).trans ((hc.2.1 l).2.1.le.trans two), b.trans (by
      simp [Pool.sign, Pool.family, Pool.absorbs, Residues.line])⟩
  · obtain ⟨T, a, b, e⟩ := line .round h.symm l hl
    exact e ▸ ⟨(Nat.div_le_div_right a).trans_lt (hc.2.1 l).2.1, b.trans (by simp [Pool.sign, Pool.family]; rfl)⟩
  · obtain ⟨T, a, b, e⟩ := line s hs l hl
    exact e ▸ ⟨(Nat.div_le_div_right (Nat.add_le_add_right a _)).trans (hn ▸ (hc.2.1 l).2.2), b⟩

theorem coded_back (hc : c.Valid S.H k) (p x : Cells ι) :
    c.fit G S r p (c.fit G S r 0 x 0) ((c.dealers G S k).line r p x) = x := funext fun s => funext fun g => by
  rw [Coded.fit, rows_add hc p rfl, Coded.fit, add_assoc, ← mulVec_add, add_eq_left]
  refine (congrArg _ (funext fun i => ?_)).trans (mulVec_zero _)
  simp only [Coded.dealers, Pi.add_apply, Pi.zero_apply, (at_row g i).1, (at_row g i).2]
  split_ifs
  · ring
  · ring

theorem coded_split (hc : c.Valid S.H k) (p : Cells ι) (g : PerLine → Cells ι → ℝ≥0∞) :
    (mean (uniform ι (Coded.groups (K := K) G r)) fun x => g ((c.dealers G S k).line r p x) (c.fit G S r 0 x 0)) =
      mean (lines G r) fun y => mean (uniform ι (Coded.groups (K := K) G r)) fun x => g y (c.fit G S r 0 x 0) := by
  let A := (s : Pool) → Fin (Coded.groups (K := K) G r s) → ι → ZMod s.m
  let B := (s : Pool) → Fin (s.count G r) → ZMod s.m
  let e (a : A) : B := fun s l => (c.code.mod s.m *ᵥ c.value G S r p (fun s => spread 0 (a s)) s (l / K)) l
  let σ : B →+ A :=
    { toFun := fun b s g => c.inverse r s g *ᵥ fun i => spread 0 (b s) (K * g + i.val)
      map_zero' := funext fun s => funext fun g => (congrArg _ (funext fun _ => congrFun spread_zero _)).trans (mulVec_zero _)
      map_add' := fun _ _ => funext fun s => funext fun g => 
        (congrArg _ (funext fun _ => spread_add ..)).trans (mulVec_add _ _ _) }
  have moved (a : A) (b : B) (s : Pool) (g : ℕ) : spread 0 ((a + σ b) s) g =
      spread 0 (a s) g + c.inverse r s g *ᵥ fun i => spread 0 (b s) (K * g + i.val) := by
    rw [Pi.add_apply, spread_add]
    by_cases h : g < Coded.groups (K := K) G r s
    · rw [spread_of_lt _ (σ b s) h]; rfl
    · rw [spread_of_le _ (σ b s) (not_lt.1 h)]
      refine congrArg _ ((congrArg _ (funext fun i => spread_of_le _ _ (not_lt.1 fun c => h ?_))).trans (mulVec_zero _)).symm
      exact (at_row g i).1 ▸ group_lt c
  have he (a : A) (b : B) : e (a + σ b) = e a + b := funext fun s => funext fun l => by
    refine (congrFun (rows_add hc p (x := fun s => spread 0 (a s)) (moved a b s _)) _).trans ?_
    rw [Pi.add_apply, row_at, spread_of_lt _ _ l.2]
    rfl
  simp only [mean_uniform, lines, mean_map]
  conv_lhs => rw [unif_split e σ he]
  simp only [mean_bind, mean_pure']
  refine congrArg _ (funext fun b => congrArg _ (funext fun a => congrArg₂ g (funext fun s => funext fun l => ?_)
    (funext fun s => funext fun j => clear_add hc (x := fun s => spread 0 (a s)) (moved a _ s j) fun i hi => spread_of_le _ _ (not_lt.1 hi))))
  by_cases h : l < s.count G r
  · have := congrFun (congrFun (he a (b - e a)) s) ⟨l, h⟩
    rw [add_sub_cancel] at this
    rw [spread_of_lt _ _ h, ← this]
    exact if_pos h
  · rw [spread_of_le _ _ (not_lt.1 h)]
    exact if_neg h
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open ExactSeeds.Batch Batch
theorem codesDealt : CodesDealt := fun _ _ k _ _ _ _ G S c hS hc =>
  ⟨coded_sound hc, give_of (X := c.dealers G S k) S hS _ (fun _ p g => coded_split hc p g) fun _ p x _ => coded_back hc p x⟩
end ExactSeeds.Proof
