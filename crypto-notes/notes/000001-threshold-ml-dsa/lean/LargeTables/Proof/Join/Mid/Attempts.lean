import LargeTables.Proof.Join.Mid.AttemptsRaw

/-! # Attempts: the outputs of a first pass have ideal draws at the places in use -/
noncomputable section
namespace LargeTables.Run.Over.Attempts
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (bundle)
open MoulinTables (Row)
open scoped ENNReal
variable {p : Profile} {F : Frame p} (hκ : 0 < F.κz) {n : ℕ} {kid : Option F.Dg} {L : F.Layout}

def nonce (x : Bits F (5 * 256) F.wide.drawn × Bits F (6 * 256) F.narrow.drawn) : Pair :=
  (fun e => F.wide.value (bitEquiv F ∘ x.1 e), fun e => F.narrow.value (bitEquiv F ∘ x.2 e))
def dec (x : One F) : Pair × Vec 5 Fq × p.Toss × (Fin p.T → F.K) := (nonce x.1, x.2.1, F.enc.symm x.2.2.1, x.2.2.2)
theorem place_law {w : ℕ} (c : MoulinTables.Run.PlaceCircuit w) {law : PMF ℤ} (h : c.Draws law) :
    law = (unif (Option (Fin c.drawn) → F.setting.V .bit)).map fun b => c.value (bitEquiv F ∘ b) := by
  rw [← h.2, ← unif_map_equiv (Equiv.piCongrRight fun _ : Option (Fin c.drawn) => bitEquiv F), PMF.map_comp]; rfl
theorem table_law (ok : F.Ok) (φ : Pair → ℝ≥0∞) : mean Row.three.table φ = mean (unif _) fun x => φ (nonce (F := F) x) := by
  simp only [Row.table, indep₂, mean_bind', mean_pure', mean_unif_prod]
  rw [each_unif (fun _ b => F.wide.value (bitEquiv F ∘ b)) fun _ => place_law F.wide ok.circuits.1,
    each_unif (fun _ b => F.narrow.value (bitEquiv F ∘ b)) fun _ => place_law F.narrow ok.circuits.2.1]
  simp only [mean_map]; rfl
theorem items_law (ok : F.Ok) (φ : (F.Index → Pair × Vec 5 Fq × p.Toss × (Fin p.T → F.K)) → ℝ≥0∞) :
    mean (itemsLaw F) (fun d => φ fun a => (d a).1) = mean (unif (Raw F)) fun r => φ fun a => dec (r a) := by
  rw [← mean_map (itemsLaw F) (fun d a => (d a).1) φ, itemsLaw, ← Ladder.each_map _ _ fun _ => Prod.fst,
    each_unif (β := One F) (fun _ => dec) fun _ => ext_mean fun g => ?_, mean_map]
  simp only [mean_map, mean_bind', mean_pure', mean_const, table_law ok, mean_unif_prod, dec]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
  exact (mean_unif_congr F.enc.symm fun a => mean (unif (Fin p.T → F.K)) fun b => g (_, _, a, b)).symm

theorem has_of {a : F.Index} (h : a.val < n) : Has n (F.spot a).1 := ⟨a, h, rfl⟩
theorem wr_mem (ok : F.Ok) (r : Raw F) (ρ x) : (wr n r).1 ρ x ∈ (((F.attempts kid n).program L).shape ρ x).domain := by
  cases ρ <;> cases x <;> simp only [wr_fst, slotsOf] <;> try exact zero_mem _
  · refine ((ok.shapes .bit _).2 _).2 ?_
    simp only [attempts]; split_ifs <;> exact fun s => ⟨_, rfl⟩
  · refine ((ok.shapes .bit _).2 _).2 ?_
    simp only [attempts]; split_ifs <;> exact fun s => ⟨_, rfl⟩
  · split_ifs with h; swap; exact zero_mem _
    refine ((ok.shapes .bit _).2 _).2 ?_
    simp only [attempts, h, if_true]; exact ⟨_, rfl⟩
  · split_ifs with h; swap; exact zero_mem _
    refine ((ok.shapes .bit _).2 _).2 ?_
    simp only [attempts, h, if_true]; exact ⟨_, rfl⟩
  · split_ifs with h; swap; exact zero_mem _
    refine ((ok.shapes .res _).2 _).2 ?_
    simp only [attempts, h, and_self, if_true]
    intro s hs
    exact (congrArg F.toQ.symm (sum_eq_zero fun ς hς => absurd ⟨ς, (mem_filter.1 hς).2⟩ hs)).trans (map_zero _)
theorem wr_off (r : Raw F) (ρ x) (h : ¬ ((F.attempts kid n).program L).Hides ρ x) : (wr n r).1 ρ x = 0 := by
  cases ρ <;> cases x <;> simp only [wr_fst, slotsOf] <;>
    first
    | (funext s; rw [Pi.zero_apply, ← map_zero F.bits.inn]
       refine congrArg _ (funext fun b => placed_off _ fun a ha e => (h (.inl ?_)).elim)
       have := has_of ha; rw [e] at this
       simp [Sketch.program, attempts, this])
    | exact if_neg fun e => h (.inl (by simp [Sketch.program, attempts, e]))
theorem rd_only (δ : F.setting.Vals) (h : ∀ ρ x, ((F.attempts kid n).program L).Hides ρ x → δ.1 ρ x = 0) (h' : δ.2 = 0) : rd hκ n δ = 0 := funext fun a => by
  rw [rd_apply]; split_ifs with ha; swap; rfl
  have hs := has_of ha
  have w (x : Fin F.bits.d → F.BitWire) (hx : ∀ t, ((F.attempts kid n).program L).role .bit (x t) = .drawn) : whole δ x = 0 := by
    simp [whole, Kind.glue, fun t => h .bit (x t) (.inl (hx t))]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext (w _ fun t => ?_) (funext fun l => w _ fun t => ?_)))
  · funext e k; rcases k with _ | k
    · simp [readOne, h']
    · simp [readOne, h .bit (.wideIn (F.spot a).1 e k) (.inl (by simp [Sketch.program, attempts, hs]))]
  · funext e k; rcases k with _ | k
    · simp [readOne, h']
    · simp [readOne, h .bit (.narrowIn (F.spot a).1 e k) (.inl (by simp [Sketch.program, attempts, hs]))]
  · funext l; simp [readOne, h .res (.mu a (head (F := F) l)) (.inl (by simp [Sketch.program, attempts, ha, head_dvd]))]
  · simp [Sketch.program, attempts, ha]
  · simp [Sketch.program, attempts, ha]

theorem nonceAt_read (w : F.setting.Vals) (a : F.Index) : nonceAt w (F.spot a).1 (F.spot a).2 = nonce (readOne hκ w a).1 := by
  have e₁ (e) : wideBits w (F.spot a).1 e (F.spot a).2 = bitEquiv F ∘ (readOne hκ w a).1.1 e := funext fun k => by
    cases k <;> simp only [wideBits, liftAt, bitAt, comp, bitEquiv_apply, readOne, Option.elim]
  have e₂ (e) : narrowBits w (F.spot a).1 e (F.spot a).2 = bitEquiv F ∘ (readOne hκ w a).1.2 e := funext fun k => by
    cases k <;> simp only [narrowBits, liftAt, bitAt, comp, bitEquiv_apply, readOne, Option.elim]
  simp only [nonceAt, nonce, e₁, e₂]
theorem nonceAt_off (w : F.setting.Vals) (r : Raw F) {i z} (h : ∀ a : F.Index, a.val < n → F.spot a ≠ (i, z)) : nonceAt (w + wr n r) i z = nonceAt w i z := by
  have o (g : F.Index → F.setting.V .bit) : placed n g (i, z.1, z.2) = 0 := placed_off g fun a ha e => absurd e (h a ha)
  have e₁ (e) : wideBits (w + wr n r) i e z = wideBits w i e z := funext fun k => by
    cases k <;> simp only [wideBits, liftAt, bitAt, Prod.fst_add, Prod.snd_add, Pi.add_apply, wr_fst, wr_snd, slotsOf, signsOf, map_add, Ring.out_inn, o, add_zero]
  have e₂ (e) : narrowBits (w + wr n r) i e z = narrowBits w i e z := funext fun k => by
    cases k <;> simp only [narrowBits, liftAt, bitAt, Prod.fst_add, Prod.snd_add, Pi.add_apply, wr_fst, wr_snd, slotsOf, signsOf, map_add, Ring.out_inn, o, add_zero]
  simp only [nonceAt, e₁, e₂]
theorem whole_eq {w : F.setting.Vals} {x : Fin F.bits.d → F.BitWire} (t) :
    w.1 .bit (x t) F.base = F.bits.whole.repr (F.toK.symm (whole w x)) t := by
  simp only [whole, RingEquiv.symm_apply_apply, Kind.glue]
  exact (congrFun (F.bits.whole.repr_sum_self fun t => w.1 .bit (x t) F.base) t).symm
include hκ in
theorem low_eq (ok : F.Ok) {m : F.σ → F.res.P} (hm : F.Within .res m .low) {v : Vec 5 Fq} {i : Fin (5 * 256)} (hi : F.κz ∣ i.val)
    (hv : ∀ l, head (F := F) l = i → F.toQ (m (F.zslot (tail hκ l))) = v l) (z) : m z = F.toQ.symm (bundle (R := F.rings) v i z) := by
  by_cases hz : z ∈ Set.range F.zslot
  · obtain ⟨ς, rfl⟩ := hz
    have lt : i.val + ς.val < 5 * 256 := by
      obtain ⟨c, hc⟩ := hi; obtain ⟨d, hd⟩ : F.κz ∣ 5 * 256 := (ok.messages.bundles).mul_left 5
      have : c < d := Nat.lt_of_mul_lt_mul_left (a := F.κz) (by rw [← hc, ← hd]; exact i.isLt)
      have := Nat.mul_le_mul_left F.κz (Nat.succ_le_of_lt this)
      have := ς.isLt
      rw [hc, hd]; rw [Nat.mul_succ] at *; omega
    have md : (i.val + ς.val) % F.κz = ς.val := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hi, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ς.isLt]
    have e₁ : head (F := F) ⟨_, lt⟩ = i := Fin.ext (by simp only [head, md]; omega)
    have e₂ : tail hκ ⟨_, lt⟩ = ς := Fin.ext md
    have := bundle_at hκ v ⟨_, lt⟩
    rw [e₁, e₂] at this
    rw [this, ← hv _ e₁, e₂, RingEquiv.symm_apply_apply]
  · rw [hm z hz, bundle, sum_eq_zero fun ς hς => absurd ⟨ς, (mem_filter.1 hς).2⟩ hz, map_zero]

end LargeTables.Run.Over.Attempts
