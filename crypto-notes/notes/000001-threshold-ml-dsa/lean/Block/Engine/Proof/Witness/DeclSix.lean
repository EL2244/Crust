import Block.Engine.Proof.CoinSpread
import Block.Engine.Proof.Witness.DeclCube
import Block.Engine.Proof.Witness.DeclOwn
import MoulinUnaided.Proof.EngineWitness.DeclSix
open _root_.Common Moulin.Base MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (In.lenSq_le)
export MoulinUnaided.Engine (Witness.Decl.flat_pi Witness.Decl.proxy_add Witness.Decl.proxy_entry
  Witness.Decl.proxy_mono)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Decl
open Classical Finset Real
open scoped ENNReal
open MoulinBlock.Engine.Sound (Narrow)
open Moulin.Engine.Tail (Proxy Proxy1)
variable {G : Setup} (D : Scene G)
attribute [local irreducible] co Moulin.Engine.size len2

def slotLen (v : Slot G → O) (i : Fin 3) : ℤ := ∑ s with D.Has i s, lenSq (v s)
theorem mean_coin (S : Finset (Party G)) (j : Party G) (g : (Fin 256 → Slot G → Fin 16384 → Fin 4) → ℝ≥0∞)
    (hg : ∀ u u', (∀ r s, Among {j} s → u r s = u' r s) → g u = g u') :
    mean (PMF.uniformOfFintype (Coins G)) (fun c => g (spread S c.1)) =
    mean (Subgaussian.pi fun _ : Fin 256 × Slot G × Fin 16384 => PMF.uniformOfFintype (Fin 4)) fun f => g fun r s n => f (r, s, n) := by
  let e : (Fin 256 × Slot G × Fin 16384 → Fin 4) ≃ (Fin 256 → Slot G → Fin 16384 → Fin 4) :=
    ⟨fun f r s n => f (r, s, n), fun c k => c k.1 k.2.1 k.2.2, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype (Fin 256 → Slot G → Fin 16384 → Fin 4) := .ofFinite _
  let i : Fintype (Fin 256 × Slot G × Fin 16384 → Fin 4) := .ofFinite _
  rw [← flat_pi (ι := Fin 256 × Slot G × Fin 16384) (β := Fin 4) (x := i)]
  exact (mean_spread (fun _ a _ b _ => (mem_singleton.1 a).trans (mem_singleton.1 b).symm) g hg).trans (mean_flat_equiv e g).symm
def rowsOn (u : Fin 256 → Slot G → Fin 16384 → Fin 4) (v : Slot G → O) (i : Fin 3) (r : Fin 256) : ℤ :=
  ∑ s with D.Has i s, ∑ n ∈ range 16384, nth (fun n => ![0, 0, 1, -1] (u r s n)) n * co (v s) n
theorem proxy_rows {j : Party G} (v : Slot G → O) (hv : ∀ s, ¬ Among {j} s → v s = 0) (i : Fin 3) : Proxy (PMF.uniformOfFintype (Coins G))
    (fun c r => (({ D with c1 := c.1 } : Scene G).proj v i r : ℝ)) (slotLen D v i / 2) := fun a => by
  refine (mean_coin D.t.old j (fun u => .ofReal (exp (∑ r, a r * (rowsOn D u v i r : ℝ)))) fun u u' h => ?_).trans_le ?_
  · have (r : Fin 256) : rowsOn D u v i r = rowsOn D u' v i r := sum_congr rfl fun s _ => by
      by_cases hs : Among {j} s
      · rw [h r s hs]
      · simp only [hv s hs, co_zero, mul_zero]
    simp only [this]
  refine le_trans (le_of_eq (Moulin.Base.mean_congr _ fun f _ => congrArg _ (congrArg _ ?_))) ((proxy_entry.pi
    fun k : Fin 256 × Slot G × Fin 16384 => a k.1 * if D.Has i k.2.1 then (co (v k.2.1) k.2.2 : ℝ) else 0).trans
    (le_of_eq (congrArg _ (congrArg _ ?_))))
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [rowsOn, sum_filter, Fintype.sum_prod_type, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : D.Has i s
    · rw [if_pos (by exact h), ← Fin.sum_univ_eq_sum_range, Int.cast_sum, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [if_pos h, nth, dif_pos n.isLt]; push_cast; ring
    · rw [if_neg (by exact h)]; simp [h]
  · have : ∑ k : Slot G × Fin 16384, (if D.Has i k.1 then (co (v k.1) k.2 : ℝ) else 0) ^ 2 = slotLen D v i := by
      rw [slotLen, sum_filter, Fintype.sum_prod_type, Int.cast_sum]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · rw [lenSq, ← Fin.sum_univ_eq_sum_range (fun n => co (v s) n ^ 2)]; push_cast; rfl
      · simp
    rw [Fintype.sum_prod_type]
    simp only [mul_pow, ← mul_sum, this, ← sum_mul]
    ring
def most : Fin 3 → ℤ := ![2 ^ 120, 1120 ^ 2, 44 * (1024 * 48 ^ 2)]
theorem row_out {j : Party G} (blk : Bool) (v : Slot G → O) (h0 : ∀ s, ¬ Among {j} s → v s = 0) (i : Fin 3) (hv : slotLen D v i ≤ most i) :
    mean (lawD (G := G) true (yms blk)) (fun y => mean (PMF.uniformOfFintype (Coins G)) fun c => miss (∑ r,
      (y i r + ({ D with c1 := c.1 } : Scene G).proj v i r) ^ 2 ≤ ![projCap blk, 5 * 2 ^ 39, 3 * 2 ^ 42] i)) ≤
      .ofReal (1 / 2 ^ 23) := by
  have key {l : Moulin.Engine.Dist} {n : ℝ} {θ : ℤ} (h : Proxy1 (lawD true (draw (G := G) l)) (fun z => (z : ℝ)) n) (hp0 : 0 < θ)
      (hθ : n + (most i : ℝ) / 2 ≤ θ * (125 / 52512)) : mean (lawD true (family fun _ : Fin 256 => draw (G := G) l)) (fun y =>
      mean (PMF.uniformOfFintype (Coins G)) fun c =>
        miss (∑ r, (y r + ({ D with c1 := c.1 } : Scene G).proj v i r) ^ 2 ≤ θ)) ≤ .ofReal (1 / 2 ^ 23) := by
    have hv' : (slotLen D v i : ℝ) ≤ most i := by exact_mod_cast hv
    have hp := proxy_mono (proxy_add (proxy_family (ι := Fin 256) h) (proxy_rows D v h0 i)) (w := θ * (125 / 52512)) (by linarith)
    have : Countable (Coins G) := Finite.to_countable
    have := hp.len (by positivity) (y := 641 / 1000) (T := θ) (by norm_num) (by rw [Fintype.card_fin]; push_cast; linarith)
    rw [mean_pair, Fintype.card_fin] at this
    refine le_trans (le_of_eq (Moulin.Base.mean_congr _ fun y _ => Moulin.Base.mean_congr _ fun c _ => ?_)) (this.trans (ENNReal.ofReal_le_ofReal
      ((exp_le_exp.2 (by norm_num)).trans (exp_neg_le (n := 16) (by norm_num)))))
    rw [ite_miss]
    exact congrArg miss (propext (by exact_mod_cast Iff.rfl))
  rw [mean_eval true _ i fun y : Fin 256 → ℤ => mean (PMF.uniformOfFintype (Coins G)) fun c => miss (∑ r,
      (y r + ({ D with c1 := c.1 } : Scene G).proj v i r) ^ 2 ≤ ![projCap blk, 5 * 2 ^ 39, 3 * 2 ^ 42] i)]
  fin_cases i
  · cases blk
    · exact key (proxy_wide (i := 21) (last := 182778553957199204) (n := 35541412091700512495463058608061962)
        (by decide +kernel) (by norm_num)) (projCap_pos false) (by norm_num [most, projCap])
    · exact key (proxy_wide (i := 22) (last := 187917426909946968) (n := 135537925353846717850380041443136331)
        (by decide +kernel) (by norm_num)) (projCap_pos true) (by norm_num [most, projCap])
  · exact key (proxy_wide (i := 5) (last := 5778) (n := 37175439) (by decide) (by norm_num)) (by norm_num) (by norm_num [most])
  · exact key (proxy_wide (i := 6) (last := 0) (n := 178056556) (by decide) (by norm_num)) (by norm_num) (by norm_num [most])

theorem ua_zero {j : Party G} {blk : Bool} {x : FirstDraws G} (hx : x ∈ (lawD false (drawn j blk)).support) {i : Party G} (hi : i ≠ j) (n : Fin 6) :
    x.e (.ua i n) = 0 := by
  simp only [lawD_eq, drawn, secrets, lawOf_bind, lawOf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨_, ⟨w, -, e, he, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hx
  exact (Sound.small_elt (by simp [Relation.stride]) _ ((mem_support_family _).1 he (.ua i n))).2 hi
theorem slotLen_le {ι : Type} [Fintype ι] (v : Slot G → O) (i : Fin 3) (f : ι → Slot G)
    (h : ∀ s, D.Has i s → v s = 0 ∨ ∃ k, f k = s) : slotLen D v i ≤ ∑ k, lenSq (v (f k)) := by
  calc _ ≤ ∑ s, ∑ k with f k = s, lenSq (v (f k)) := by
        rw [slotLen, sum_filter]
        refine sum_le_sum fun s _ => ?_
        have h0 : 0 ≤ ∑ k with f k = s, lenSq (v (f k)) := sum_nonneg fun _ _ => lenSq_nonneg _
        split_ifs with hs
        · rcases h s hs with e | ⟨k, rfl⟩
          · rw [e]; simpa [lenSq, co_zero] using h0
          · exact single_le_sum (f := fun k => lenSq (v (f k))) (fun _ _ => lenSq_nonneg _) (by simp)
        · exact h0
    _ = _ := sum_fiberwise _ _ _
theorem lens {j : Party G} {blk : Bool} {τ : Tape G} (hx : τ.x ∈ (lawD false (drawn j blk)).support) (hn : Narrow D τ.x) (i : Fin 3) :
    slotLen D (τ.v D) i ≤ most i := by
  have hs := Sound.small_of_drawn j hx
  have one {y : O} (h : In 16 y ∧ Moulin.Engine.size y ≤ 48) : lenSq y ≤ 1024 * 48 ^ 2 :=
    (In.lenSq_le (by norm_num) h.1).trans (mul_le_mul (by norm_num)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.2) 2) (by positivity) (by positivity))
  fin_cases i
  · refine (slotLen_le D _ _ .ph fun s h => ?_).trans ((len2_eq (D.phase τ.x)).symm.trans_le (narrow_len hn))
    cases s <;> simp [Scene.Has] at h ⊢
  · refine (slotLen_le D _ _ (Sum.elim (Sum.elim ![.sk, .uk] .e0) .e1) fun s h => .inr ?_).trans (le_trans (le_of_eq ?_) hn.2)
    · cases s with
      | sk => exact ⟨.inl (.inl 0), rfl⟩
      | uk => exact ⟨.inl (.inl 1), rfl⟩
      | e0 r => exact ⟨.inl (.inr r), rfl⟩
      | e1 r => exact ⟨.inr r, rfl⟩
      | _ => simp [Scene.Has] at h
    · simp only [Fintype.sum_sum_type, len2_eq, Fin.sum_univ_two]; rfl
  · refine (slotLen_le D _ _ (Sum.elim (Sum.elim (.rk j) (.e2 j)) .e3) fun s h => ?_).trans
      ((sum_le_sum (g := fun _ => 1024 * 48 ^ 2) fun k _ => ?_).trans (by simp [most]))
    · cases s with
      | rk i n => exact (eq_or_ne i j).elim (fun e => .inr ⟨.inl (.inl n), e ▸ rfl⟩) fun e => .inl (hs.other i e n)
      | e2 i n => exact (eq_or_ne i j).elim (fun e => .inr ⟨.inl (.inr n), e ▸ rfl⟩) fun e => .inl (ua_zero hx e n)
      | e3 g => exact .inr ⟨.inr g, rfl⟩
      | _ => simp [Scene.Has] at h
    · rcases k with (n | n) | g
      exacts [one (hs.w (.rk j n)), one (hs.e (.ua j n)), one (hs.e (.ub g))]

def In16 (x : FirstDraws G) (y : Fin 3 → Fin 256 → ℤ) (c : Coins G) : Prop :=
  Narrow D x → E2 D.L.block 1 (y + ({ D with c1 := c.1 } : Scene G).proj ((⟨x, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Tape G).v D))
theorem in16_eq {D' : Scene G} {c : Coins G} (hs : D'.s = D.s) (ht : D'.t = D.t) (hL : D'.L = D.L) (hc : D'.c1 = c.1)
    (τ : Tape G) : (Narrow D' τ.x → E2 D'.L.block 1 (τ.pr D')) = In16 D τ.x τ.x.ym c := by
  obtain ⟨_, _, _, _, _, _, _⟩ := D
  obtain ⟨_, _, _, _, _, _, _⟩ := D'
  obtain rfl := hs; obtain rfl := hL; obtain rfl := ht; obtain rfl := hc
  rfl
theorem cost_yms (blk : Bool) : End.cost End.price (yms (G := G) blk) ≤ End.total End.price := by
  refine (End.cost_family_le fun _ => End.cost_family_le fun _ => (End.cost_draw _).le).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, End.total, Nat.cast_ofNat]
  refine le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right ?_)))))
  exact add_le_add (add_le_add ((mul_le_mul_right (le_iSup (fun b => End.price (projMask b)) blk) _).trans le_add_self) le_rfl) le_rfl
theorem in16_ym (x : FirstDraws G) (ym : Fin 3 → Fin 256 → ℤ) : In16 D { x with ym := ym } = In16 D x := rfl
theorem in16_out {j : Party G} {x : FirstDraws G} (hx : x ∈ (lawD false (drawn j D.L.block)).support) :
    mean (lawD (G := G) false (yms D.L.block)) (fun y => mean (PMF.uniformOfFintype (Coins G)) fun c => miss (In16 D x y c)) ≤
      nano 403 := by
  by_cases hn : Narrow D x
  swap
  · exact Moulin.Base.mean_le _ fun y _ => Moulin.Base.mean_le _ fun c _ => (miss_of fun h => (hn h).elim).trans_le zero_le
  have hl := lens D (τ := ⟨x, 0, 0, 0, 0, 0, 0, 0, 0⟩) hx hn
  have h0 (s) (hs : ¬ Among {j} s) : (⟨x, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Tape G).v D s = 0 := by
    cases s with
    | rk i n => exact (Sound.small_of_drawn j hx).other i (fun e => hs (mem_singleton.2 e)) n
    | e2 i n => exact ua_zero hx (fun e => hs (mem_singleton.2 e)) n
    | _ => exact absurd trivial hs
  unfold In16
  generalize (⟨x, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Tape G).v D = v at hl h0 ⊢
  refine (mean_le_fac (cost_yms _) _).trans ((mul_le_mul_right ((Moulin.Base.mean_mono _ fun y _ => mean_union univ _
    (fun i (c : Coins G) => ∑ r, (y i r + ({ D with c1 := c.1 } : Scene G).proj v i r) ^ 2 ≤
      ![projCap D.L.block, 5 * 2 ^ 39, 3 * 2 ^ 42] i) fun c _ h _ i => ?_).trans ((Moulin.Base.mean_sum _ _ _).trans_le
    (sum_le_sum fun i _ => row_out D _ v h0 i (hl i)))) _).trans ?_)
  · rw [Nat.cast_one, one_pow, one_mul]; exact h i (mem_univ _)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
attribute [local irreducible] In16 in
theorem t16_out {s : Crs G} {t : Task G} {L : Layout G} (j : Party G) {sc : Tape G → Coins G → Scene G}
    (hs : Scenes s t L sc) : mean (lawD false (taped j L.block)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
      miss (Narrow (sc τ c) τ.x → E2 (sc τ c).L.block 1 (τ.pr (sc τ c)))) ≤ nano 403 := by
  let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
  refine (Moulin.Base.mean_congr _ fun τ _ => Moulin.Base.mean_congr _ fun c _ => congrArg miss
    (in16_eq D (hs τ c).1 (hs τ c).2.1 (hs τ c).2.2.1 (hs τ c).2.2.2.1 τ)).trans_le ?_
  refine (mean_taped_x false j fun x => mean _ fun c => miss (In16 D x x.ym c)).trans_le ?_
  refine (mean_drawn_ym false j (fun x y => mean (PMF.uniformOfFintype (Coins G)) fun c => miss (In16 D x y c))
    fun x ym => by rw [in16_ym]).trans_le (Moulin.Base.mean_le _ fun x hx => in16_out D hx)
end MoulinBlock.Engine.Witness.Decl
