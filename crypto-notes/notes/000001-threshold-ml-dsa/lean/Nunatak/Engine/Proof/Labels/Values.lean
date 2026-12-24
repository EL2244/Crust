import Nunatak.Engine.Proof.Labels.Reject
/-! # The values that one stream gives

Each reading of `Statement.Labels` gives a uniform value on a stream whose start is uniform. A reading at fixed places does so
exactly, and each run of a rejection sampler costs the chance that it runs past the candidates that the solver reads. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit bit)
open scoped ENNReal

section Tools
variable {α β γ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] [Finite γ] [Nonempty γ]
theorem near_pull {R : α → β → Prop} {δ : ℝ≥0∞} (h : Near R δ) {g : γ → β} (hg : Push g) : Near (fun a c => R a (g c)) δ := by
  unfold Near at h
  rw [← hg, ← PMF.map_id (U α)] at h
  exact Coupled.of_map h
theorem near_from {R : α → β → Prop} {δ : ℝ≥0∞} (h : Near R δ) {g : γ → α} (hg : Push g) : Near (fun c b => R (g c) b) δ :=
  (near_trans hg.near h).mono (fun _ _ ⟨_, e, r⟩ => e ▸ r) le_rfl (by simp)
theorem push_snd : Push (Prod.snd : α × β → β) := (push_equiv (Equiv.prodComm α β)).comp push_fst
theorem push_eval {ι : Type} [Finite ι] (i : ι) : Push fun w : ι → α => w i :=
  (push_comp (V := α) (u := fun _ : Unit => i) fun _ _ _ => rfl).comp (push_equiv (Equiv.funUnique Unit α))
theorem push_id : Push (id : α → α) := PMF.map_id _
theorem near_each {ι : Type} [Fintype ι] {g : α → β} (h : Push g) : Near (fun (a : ι → α) (b : ι → β) => b = fun i => g (a i)) 0 :=
  (near_pi (A := fun _ => α) (B := fun _ => β) fun _ => h.near).mono (fun _ _ r => funext r) le_rfl (by simp)
theorem near_zip {ι : Type} [Fintype ι] {g : α × β → γ} (h : Push g) :
    Near (fun (u : (ι → α) × (ι → β)) (c : ι → γ) => c = fun i => g (u.1 i, u.2 i)) 0 :=
  near_from (near_each (ι := ι) h) (push_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => α) fun _ => β).symm)
end Tools

/-! ## Bits, elements and words at fixed places -/
/-- Bytes as bits. -/
def bitsOf {m : ℕ} (w : Fin m → Fin 256) : Fin (8 * m) → Bit := fun t => bit (w ⟨t.val / 8, by omega⟩).val (t.val % 8)
theorem byte_ext {a b : Fin 256} (h : ∀ t < 8, bit a.val t = bit b.val t) : a = b := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)
  by_cases c : t < 8
  · have := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 (h t c)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, this]
  · have p : 256 ≤ 2 ^ t := (by norm_num : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le p), Nat.testBit_lt_two_pow (b.isLt.trans_le p)]
theorem push_bitsOf (m : ℕ) : Push (bitsOf (m := m)) := by
  refine push_bij ((Nat.bijective_iff_injective_and_card _).2 ⟨fun w w' e => funext fun j => byte_ext fun t ht => ?_, ?_⟩)
  · have := congrFun e ⟨8 * j.val + t, by omega⟩
    simp only [bitsOf, show (8 * j.val + t) / 8 = j.val by omega, show (8 * j.val + t) % 8 = t by omega] at this
    exact this
  · rw [Nat.card_fun, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card, pow_mul]
    rfl
section Seg
variable {L : ℕ}
theorem seg_run {V : Type} [Finite V] [Zero V] (a n : ℕ) (h : a + n ≤ L) :
    Seg L (Set.Ico a (a + n)) (fun (f : ℕ → V) (v : Fin n → V) => v = fun j => f (a + j.val)) 0 :=
  (Seg.vec (a := a) (w := 1) (n := n) (t := fun j f => f (a + j)) fun j hj =>
    (seg_one (by omega)).mono (by simp) le_rfl).mono (by simp) le_rfl
theorem seg_bits (i : ℕ) {n : ℕ} (m : ℕ) (hn : n = 8 * m) (h : i + m ≤ L) :
    Seg L (Set.Ico i (i + m)) (fun f v => v = bitsAt f i n) 0 := by
  subst hn; exact (seg_run i m h).push (push_bitsOf m)
theorem seg_elem {E : Type} [Finite E] [Nonempty E] (e : B32 ≃ E) (i : ℕ) (h : i + 32 ≤ L) :
    Seg L (Set.Ico i (i + 32)) (fun f v => v = elemAt e f i) 0 := (seg_bits i 32 rfl h).push (push_equiv e)
theorem seg_elems {E : Type} [Finite E] [Nonempty E] (e : B32 ≃ E) (i n : ℕ) (h : i + 32 * n ≤ L) :
    Seg L (Set.Ico i (i + 32 * n)) (fun f (v : Fin n → E) => v = fun j => elemAt e f (i + 32 * j.val)) 0 :=
  Seg.vec (t := fun j f => elemAt e f (i + 32 * j)) fun j hj => seg_elem e _ (by omega)
theorem seg_words (i : ℕ) (h : i + 27 ≤ L) : Seg L (Set.Ico i (i + 27)) (fun f v => v = wordsAt f i) 0 :=
  Seg.vec (w := 3) (n := 9) (t := fun j f => bitsAt f (i + 3 * j) 24) fun j hj => seg_bits _ 3 rfl (by omega)
variable {F : Field₂} {M : EtaMac} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
theorem seg_tail (i : ℕ) (h : i + 12640 ≤ L) : Seg L (Set.Ico i (i + 12640)) (fun f v => v = tailAt e e' f i) 0 := by
  have att : ∀ a, a + 86 ≤ L → Seg L (Set.Ico a (a + 86))
      (fun f (v : AttemptWords M) => v = (wordsAt f (a + 32), wordsAt f (a + 59), elemAt e' f a)) 0 := fun a ha =>
    ((seg_elem e' a (by omega)).pair ((seg_words (a + 32) (by omega)).pair (seg_words (a + 59) (by omega)) (by omega) (by omega))
      (by omega) (by omega)).push (push_equiv (⟨fun u => (u.2.1, u.2.2, u.1), fun u => (u.2.2, u.1, u.2.1), fun _ => rfl,
        fun _ => rfl⟩ : M.F × TagWords × TagWords ≃ AttemptWords M))
  exact ((seg_elem e i (by omega)).pair (seg_elem e (i + 32) (by omega)) (by omega) (by omega)).pair
    ((seg_elems e (i + 64) 5 (by omega)).pair
      ((Seg.vec (a := i + 224) (w := 27) (n := 256) (t := fun k f => wordsAt f (i + 224 + 27 * k)) fun k hk =>
        seg_words _ (by omega)).pair
        (Seg.vec (a := i + 7136) (w := 86) (n := 64) (t := fun a f => ((wordsAt f (i + 7136 + 86 * a + 32),
          wordsAt f (i + 7136 + 86 * a + 59), elemAt e' f (i + 7136 + 86 * a)) : AttemptWords M)) fun a ha => att _ (by omega))
        (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
theorem seg_padOne (h : 13024 ≤ L) : Seg L (Set.Ico 0 13024) (fun f v => v = padOneOf e e' f) 0 := by
  have := (Seg.vec (L := L) (a := 0) (w := 64) (n := 6) (t := fun j f => bitsAt f (0 + 64 * j) 512) fun j hj =>
    seg_bits _ 64 rfl (by omega)).pair (seg_tail e e' 384 (by omega)) (by omega) (by omega)
  simp only [zero_add] at this
  exact this
end Seg

/-! ## The samplers -/
/-- The value of a candidate of BelowQ. -/
def keepQ (x : Fin 3 → Fin 256) : Option Fq :=
  let v : ℕ := x 0 + 256 * x 1 + 65536 * (x 2 % 128 : ℕ); if v < q then some (v : Fq) else none
theorem keepQ_win (f : Flow) (i : ℕ) : keepQ (Rd.win 3 f i) = if low23 f i < q then some (low23 f i : Fq) else none := rfl
theorem fair_keepQ : Rd.Fair keepQ := by
  refine fair_of (V := Fin (2 ^ 23)) (t := fun x => ⟨x 0 + 256 * x 1 + 65536 * (x 2 % 128 : ℕ), by omega⟩)
    (push_of_pair _ (fun x => (⟨(x 2).val / 128, by omega⟩ : Fin 2)) (fun x x' a b => ?_) (by simp))
    (ι := fun a : Fq => ⟨a.val, (ZMod.val_lt a).trans (by norm_num)⟩) (fun a b c => ZMod.val_injective _ (Fin.mk.inj c))
    (fun x a => ?_) (by simp [q])
  · simp only [Fin.mk.injEq] at a b
    funext j; fin_cases j <;> apply Fin.ext <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · simp only [keepQ, Fin.mk.injEq]
    split_ifs with c
    · rw [Option.some.injEq]
      exact ⟨fun h => by rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt c], fun h => by rw [h, ZMod.natCast_zmod_val]⟩
    · exact ⟨fun h => by simp at h, fun h => absurd (h ▸ ZMod.val_lt a) c⟩
/-- The value of a candidate of Below, for a mask of `k` bits. -/
def keepB (B k : ℕ) (x : Fin 2 → Fin 256) : Option (Fin B) :=
  let v : ℕ := (x 0 + 256 * x 1) &&& (2 ^ k - 1); if h : v < B then some ⟨v, h⟩ else none
theorem keepB_win (B k : ℕ) (f : Flow) (i : ℕ) :
    keepB B k (Rd.win 2 f i) = if h : masked (2 ^ k - 1) f i < B then some ⟨_, h⟩ else none := rfl
theorem fair_keepB (B k r : ℕ) [NeZero B] (hk : 2 ^ k * r = 65536) (hB : B ≤ 2 ^ k) (h : 8 * 2 ^ k ≤ 15 * B) :
    Rd.Fair (keepB B k) := by
  have pos : 0 < 2 ^ k := by positivity
  haveI : NeZero r := ⟨by rintro rfl; simp at hk⟩
  refine fair_of (V := Fin (2 ^ k)) (t := fun x => ⟨(x 0 + 256 * x 1) % 2 ^ k, Nat.mod_lt _ pos⟩)
    (push_of_pair _ (fun x => (⟨(x 0 + 256 * x 1) / 2 ^ k, by rw [Nat.div_lt_iff_lt_mul pos, mul_comm r, hk]; omega⟩ : Fin r))
      (fun x x' a b => ?_) (by simp [hk]))
    (ι := Fin.castLE hB) (Fin.castLE_injective hB) (fun x a => ?_) (by simpa using h)
  · simp only [Fin.mk.injEq] at a b
    have : (x 0 + 256 * x 1 : ℕ) = x' 0 + 256 * x' 1 := by
      rw [← Nat.div_add_mod (x 0 + 256 * x 1) (2 ^ k), a, b, Nat.div_add_mod]
    funext j; fin_cases j <;> apply Fin.ext <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  · simp only [keepB, Nat.and_two_pow_sub_one_eq_mod, Fin.ext_iff, Fin.val_castLE]
    split_ifs with c
    · rw [Option.some.injEq, Fin.ext_iff]
    · exact ⟨fun h => by simp at h, fun h => absurd (h ▸ a.isLt) c⟩
variable {F : Field₂} (e : B32 ≃ F.E)
/-- The value of a candidate of Coin. -/
def keepC (x : Fin 32 → Fin 256) : Option F.Point := if h : ∀ j, e (bitsOf x) ≠ F.nd j then some ⟨_, h⟩ else none
theorem keepC_win (f : Flow) (i : ℕ) : keepC e (Rd.win 32 f i) = if h : ∀ j, elemAt e f i ≠ F.nd j then some ⟨_, h⟩ else none := rfl
theorem fair_keepC : Rd.Fair (keepC e) := by
  refine fair_of (V := F.E) (t := fun x => e (bitsOf x)) ((push_bitsOf 32).comp (push_equiv e)) (ι := fun a => a.1)
    Subtype.val_injective (fun x a => ?_) ?_
  · unfold keepC
    split_ifs with c
    · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
    · exact ⟨fun h => by simp at h, fun h => absurd (h ▸ a.2) c⟩
  · have c1 : Nat.card F.E = 2 ^ 256 := by
      rw [← Nat.card_congr e, Nat.card_fun]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card]
    have c2 : Nat.card F.E ≤ Nat.card (F.Point ⊕ Fin (2 ^ 16)) := Nat.card_le_card_of_surjective
      (Sum.elim (fun a => a.1) F.nd) fun x => by
        by_cases c : ∀ i, x ≠ F.nd i
        · exact ⟨.inl ⟨x, c⟩, rfl⟩
        · push Not at c; obtain ⟨i, hi⟩ := c; exact ⟨.inr i, hi.symm⟩
    rw [Nat.card_sum, c1, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at c2
    rw [c1]; omega
theorem keeps_Q (f : Flow) (i : ℕ) : belowQ.keeps f i ↔ (keepQ (Rd.win 3 f i)).isSome := by
  rw [keepQ_win]; split_ifs with c <;> simpa [belowQ] using c
theorem keeps_B (B k : ℕ) (f : Flow) (i : ℕ) : (below B (2 ^ k - 1)).keeps f i ↔ (keepB B k (Rd.win 2 f i)).isSome := by
  rw [keepB_win]; split_ifs with c <;> simpa [below] using c
theorem keeps_C (f : Flow) (i : ℕ) : (coin e).keeps f i ↔ (keepC e (Rd.win 32 f i)).isSome := by
  rw [keepC_win]; split_ifs with c
  · exact iff_of_true c rfl
  · exact iff_of_false c (by simp)
theorem run_Q {n i j : ℕ} {f : Flow} {v : Fin n → Fq} (h : (Rd.take 3 keepQ (tries n) n).run f i = (some v, j)) :
    belowQ.Fits f i n ∧ j = belowQ.place f i n ∧ ∀ k : Fin n, low23 f (belowQ.spot f i k) = (v k).val := by
  obtain ⟨h1, h2, h3, h4⟩ := Rule.run_take (R := belowQ) keeps_Q _ _ h
  refine ⟨⟨h1, h2 ▸ h3⟩, h2, fun k => ?_⟩
  have := (keepQ_win _ _).symm.trans (h4 k)
  split_ifs at this with c
  rw [← Option.some.inj this, ZMod.val_natCast, Nat.mod_eq_of_lt c]
theorem run_B {B k n i j : ℕ} [NeZero B] {f : Flow} {v : Fin n → Fin B} (h : (Rd.take 2 (keepB B k) (tries n) n).run f i = (some v, j)) :
    (below B (2 ^ k - 1)).Fits f i n ∧ j = (below B (2 ^ k - 1)).place f i n ∧
      ∀ t : Fin n, Fin.ofNat B (masked (2 ^ k - 1) f ((below B (2 ^ k - 1)).spot f i t)) = v t := by
  obtain ⟨h1, h2, h3, h4⟩ := Rule.run_take (R := below B (2 ^ k - 1)) (keeps_B B k) _ _ h
  refine ⟨⟨h1, h2 ▸ h3⟩, h2, fun t => ?_⟩
  have := (keepB_win _ _ _ _).symm.trans (h4 t)
  split_ifs at this with c
  rw [← Option.some.inj this]; exact Fin.ext (Nat.mod_eq_of_lt c)
theorem run_C {n i j : ℕ} {f : Flow} {v : Fin n → F.Point} (h : (Rd.take 32 (keepC e) (tries n) n).run f i = (some v, j)) :
    (coin e).Fits f i n ∧ ∀ k : Fin n, pointAt e f ((coin e).spot f i k) = v k := by
  obtain ⟨h1, h2, h3, h4⟩ := Rule.run_take (R := coin e) (keeps_C e) _ _ h
  refine ⟨⟨h1, h2 ▸ h3⟩, fun k => ?_⟩
  have := (keepC_win e _ _).symm.trans (h4 k)
  split_ifs at this with c
  exact (dif_pos c).trans (Option.some.inj this)

/-! ## The streams with a sampler -/
/-- Values that BelowQ gives, read at fixed places among the first `n`. -/
theorem near_residues {β : Type} [Finite β] [Nonempty β] {n : ℕ} {R : (ℕ → Fq) → β → Prop} (h : Seg n (Set.Ico 0 n) R 0) :
    Near (fun (x : Fin (3 * tries n) → Fin 256) y => belowQ.Fits (ext x) 0 n ∧ R (residue (ext x)) y) Rd.eps := by
  have g := (Rd.gives_take fair_keepQ n).near (Rd.depth_take _ _)
    (R := fun f v => belowQ.Fits f 0 n ∧ ∀ k : Fin n, v k = residue f k) fun f v j r =>
      ⟨(run_Q r).1, fun k => by rw [residue, (run_Q r).2.2 k, ZMod.natCast_zmod_val]⟩
  refine (near_trans g h.near).mono (fun x y ⟨v, r, r'⟩ => ⟨r.1, h.loc _ _ y (fun i hi => ?_) r'⟩) le_rfl (by simp)
  rw [ext, dif_pos hi.2]; exact r.2 ⟨i, hi.2⟩
theorem push_mod (B r : ℕ) [NeZero B] (h : B * r = 256) : Push fun b : Fin 256 => Fin.ofNat B b.val := by
  have pos : 0 < B := Nat.pos_of_neZero B
  haveI : NeZero r := ⟨by rintro rfl; simp at h⟩
  refine push_of_pair _ (fun b => (⟨b.val / B, by rw [Nat.div_lt_iff_lt_mul pos, mul_comm r, h]; exact b.isLt⟩ : Fin r))
    (fun a b c d => Fin.ext ?_) (by simp [h])
  simp only [Fin.ext_iff, Fin.val_ofNat] at c d
  rw [← Nat.div_add_mod a.val B, c, d, Nat.div_add_mod]
theorem near_nonce : Near (fun (x : Fin (3 * tries 1280 + 1280) → Fin 256) y =>
    belowQ.Fits (ext x) 0 1280 ∧ nonceOf (ext x) = y) Rd.eps := by
  have g := ((Rd.gives_take fair_keepQ 1280).both (Rd.gives_sure 1280)).near (Rd.depth_both (Rd.depth_take _ _) (Rd.depth_sure _))
    (R := fun f u => belowQ.Fits f 0 1280 ∧ nonceOf f = fun j => ((8 * (u.1 j).val + (u.2 j).val % 8 : ℕ) : ZMod (8 * q)))
    fun f u j r => by
      obtain ⟨k, r1, r2⟩ := Rd.run_both r
      obtain ⟨a, b, c⟩ := run_Q r1
      refine ⟨a, funext fun t => ?_⟩
      rw [(Rd.run_sure r2).1, b, ← c t]; rfl
  have p : Push fun u : Fq × Fin 256 => ((8 * u.1.val + u.2.val % 8 : ℕ) : ZMod (8 * q)) := by
    refine push_of_pair _ (fun u => (⟨u.2.val / 8, by omega⟩ : Fin 32)) (fun u u' a b => ?_) (by simp [q])
    have h1 := ZMod.val_lt u.1; have h2 := ZMod.val_lt u'.1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a := 8 * u.1.val + _) (by omega),
      Nat.mod_eq_of_lt (a := 8 * u'.1.val + _) (by omega)] at a
    simp only [Fin.mk.injEq] at b
    exact Prod.ext (ZMod.val_injective _ (by omega)) (Fin.ext (by omega))
  exact (near_trans g (near_zip (ι := Fin 1280) p)).mono (fun x y ⟨u, r, r'⟩ => ⟨r.1, r.2.trans r'.symm⟩) le_rfl (by simp)
theorem near_attempt : Near (fun (x : Fin (2 * tries 1280 + 2 * tries 1536 + 1536) → Fin 256) y =>
    ((below 342 511).Fits (ext x) 0 1280 ∧ (below 18 31).Fits (ext x) ((below 342 511).place (ext x) 0 1280) 1536) ∧
      attemptOf (ext x) = y) (2 * Rd.eps) := by
  have g := (((Rd.gives_take (fair_keepB 342 9 128 (by norm_num) (by norm_num) (by norm_num)) 1280).both
    (Rd.gives_take (fair_keepB 18 5 2048 (by norm_num) (by norm_num) (by norm_num)) 1536)).both (Rd.gives_sure 1536)).near
    (Rd.depth_both (Rd.depth_both (Rd.depth_take _ _) (Rd.depth_take _ _)) (Rd.depth_sure _))
    (R := fun f u => ((below 342 511).Fits f 0 1280 ∧ (below 18 31).Fits f ((below 342 511).place f 0 1280) 1536) ∧
      attemptOf f = (u.1.1, u.1.2, fun k => Fin.ofNat 16 (u.2 k).val)) fun f u j r => by
      obtain ⟨k, r12, r3⟩ := Rd.run_both r
      obtain ⟨k', r1, r2⟩ := Rd.run_both r12
      obtain ⟨a, b, c⟩ := run_B r1
      rw [b] at r2
      obtain ⟨a', b', c'⟩ := run_B r2
      refine ⟨⟨a, a'⟩, Prod.ext (funext c) (Prod.ext (funext c') ?_)⟩
      rw [(Rd.run_sure r3).1, b']; rfl
  have p := near_pull (near_prod (push_id (α := (Fin 1280 → Fin 342) × (Fin 1536 → Fin 18))).near
    (near_each (ι := Fin 1536) (push_mod 16 16 rfl))) (push_equiv (Equiv.prodAssoc _ _ _).symm)
  refine (near_trans g p).mono (fun x y ⟨u, r, r'⟩ => ⟨r.1, r.2.trans ?_⟩) le_rfl (by simp [two_mul])
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨r1, r2⟩ := r'
  simp only [Equiv.prodAssoc_symm_apply, id] at r1 r2
  rw [← r1, r2]
theorem near_eta : Near (fun (x : Fin 1536 → Fin 256) (y : Eta) => (fun j => ((ext x j.val).val : ZMod 16)) = y) 0 := by
  have p : Push fun b : Fin 256 => (b.val : ZMod 16) := push_mod 16 16 rfl
  exact (near_each (ι := Fin 1536) p).mono (fun x y r => by rw [r]; funext j; rw [ext, dif_pos j.isLt]) le_rfl le_rfl
theorem near_coins : Near (fun (x : Fin (32 + 32 * tries 5) → Fin 256) y =>
    (coin e).Fits (ext x) 32 5 ∧ coinsOf e (ext x) = y) Rd.eps := by
  have g := ((Rd.gives_sure 32).both (Rd.gives_take (fair_keepC e) 5)).near (Rd.depth_both (Rd.depth_sure _) (Rd.depth_take _ _))
    (R := fun f u => (coin e).Fits f 32 5 ∧ coinsOf e f = (e (bitsOf u.1), u.2)) fun f u j r => by
      obtain ⟨k, r1, r2⟩ := Rd.run_both r
      obtain ⟨a, a'⟩ := Rd.run_sure r1
      rw [a', zero_add] at r2
      obtain ⟨b, c⟩ := run_C e r2
      refine ⟨b, ?_⟩
      unfold coinsOf
      rw [funext c, a]; rfl
  have p := near_prod ((push_bitsOf 32).comp (push_equiv e)).near (push_id (α := Fin 5 → F.Point)).near
  refine (near_trans g p).mono (fun x y ⟨u, r, r'⟩ => ⟨r.1, r.2.trans (Prod.ext r'.1.symm r'.2.symm)⟩) le_rfl (by simp)
end Nunatak.Engine.Labels
