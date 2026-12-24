import LargeTables.Proof.Join.Mid.Tools

/-! # Attempts: the hidden values of the items, read from a start and written into it -/
noncomputable section
namespace LargeTables.Run.Over.Attempts
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (bundle)
variable {p : Profile} (F : Frame p)

abbrev Bits (n d : ℕ) := Fin n → Option (Fin d) → F.setting.V .bit
/-- The bits of the places, μ, the coin and the blinds of one attempt. -/
abbrev One := (Bits F (5 * 256) F.wide.drawn × Bits F (6 * 256) F.narrow.drawn) × Vec 5 Fq × F.K × (Fin p.T → F.K)
abbrev Raw := F.Index → One F
variable {F} (hκ : 0 < F.κz) (n : ℕ)
def head (l : Fin (5 * 256)) : Fin (5 * 256) := ⟨l.val - l.val % F.κz, (Nat.sub_le _ _).trans_lt l.isLt⟩
def tail (l : Fin (5 * 256)) : Fin F.κz := ⟨l.val % F.κz, Nat.mod_lt _ hκ⟩
def whole (w : F.setting.Vals) (x : Fin F.bits.d → F.BitWire) : F.K := F.toK (F.bits.glue fun t => w.1 .bit (x t) F.base)
def readOne (w : F.setting.Vals) (a : F.Index) : One F := let i := (F.spot a).1; let s := (F.spot a).2.1; let b := (F.spot a).2.2
  ((fun e k => k.elim (w.2 .short (.sign i (.inl e)) s b) fun k => F.bits.out (w.1 .bit (.wideIn i e k) s) b,
    fun e k => k.elim (w.2 .short (.sign i (.inr e)) s b) fun k => F.bits.out (w.1 .bit (.narrowIn i e k) s) b),
   fun l => F.toQ (w.1 .res (.mu a (head (F := F) l)) (F.zslot (tail hκ l))), whole w (.toss a), fun l => whole w (.blind a l))
theorem whole_add (u v : F.setting.Vals) (x) : whole (u + v) x = whole u x + whole v x := by
  simp [whole, Kind.glue, add_smul, sum_add_distrib]
theorem readOne_add (u v : F.setting.Vals) (a) : readOne hκ (u + v) a = readOne hκ u a + readOne hκ v a := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext (whole_add ..) (funext fun l => whole_add ..)))
  · funext e k; cases k <;> simp [readOne]
  · funext e k; cases k <;> simp [readOne]
  · funext l; simp [readOne]
def rd : F.setting.Vals →+ Raw F := .mk' (fun w a => if a.val < n then readOne hκ w a else 0) fun u v => funext fun a => by
  simp only [Pi.add_apply]; split_ifs; exacts [readOne_add .., (add_zero _).symm]
/-- The value of the item at a place, or zero. -/
def placed (g : F.Index → F.setting.V .bit) (z : F.Set' × F.σ × F.bits.Lane) : F.setting.V .bit := ∑ a with a.val < n ∧ F.spot a = z, g a
def parts (y : F.K) (t : Fin F.bits.d) : F.σ → F.bits.P := Pi.single F.base (F.bits.whole.repr (F.toK.symm y) t)
def slotsOf (r : Raw F) : (ρ : Rg) → F.Wires ρ → F.σ → (F.kind ρ).P
  | .bit, .wideIn i e k => fun s => F.bits.inn fun b => placed n (fun a => (r a).1.1 e (some k)) (i, s, b)
  | .bit, .narrowIn i e k => fun s => F.bits.inn fun b => placed n (fun a => (r a).1.2 e (some k)) (i, s, b)
  | .bit, .toss a t => if a.val < n then parts (r a).2.2.1 t else 0
  | .bit, .blind a l t => if a.val < n then parts ((r a).2.2.2 l) t else 0
  | .res, .mu a i => if a.val < n ∧ F.κz ∣ i.val then fun z => F.toQ.symm (bundle (R := F.rings) (r a).2.1 i z) else 0
  | _, _ => 0
def signsOf (r : Raw F) : (ρ : Rg) → F.Lifts ρ → F.σ → F.bits.Lane → F.setting.V .bit
  | .short, .sign i e => fun s b => placed n (fun a => e.elim (fun e => (r a).1.1 e none) fun e => (r a).1.2 e none) (i, s, b)
  | _, _ => 0
theorem placed_add (g g' : F.Index → F.setting.V .bit) (z) : placed n (fun a => g a + g' a) z = placed n g z + placed n g' z := sum_add_distrib
theorem placed_at {n} (g : F.Index → F.setting.V .bit) {a : F.Index} (h : a.val < n) : placed n g (F.spot a) = g a :=
  sum_eq_single_of_mem a (by simp [h]) fun _ hb ne => absurd (F.spot.injective (mem_filter.1 hb).2.2) ne
theorem placed_off {n} (g : F.Index → F.setting.V .bit) {z} (h : ∀ a : F.Index, a.val < n → F.spot a = z → g a = 0) : placed n g z = 0 :=
  sum_eq_zero fun a ha => h a (mem_filter.1 ha).2.1 (mem_filter.1 ha).2.2
theorem parts_add (y y' : F.K) (t) : parts (y + y') t = parts y t + parts y' t := by simp [parts, Pi.single_add]
theorem bundle_add (v v' : Vec 5 Fq) (i z) : bundle (R := F.rings) (v + v') i z = bundle (R := F.rings) v i z + bundle (R := F.rings) v' i z := by
  simp [bundle, sum_add_distrib]
def wr : Raw F →+ F.setting.Vals := .mk' (fun r => (slotsOf n r, signsOf n r)) fun r r' => by
  refine Prod.ext (funext fun ρ => funext fun x => ?_) (funext fun ρ => funext fun l => ?_)
  · cases ρ <;> cases x <;> simp only [slotsOf, Prod.fst_add, Pi.add_apply, Prod.snd_add, add_zero] <;>
      first
      | (funext s; simp only [Pi.add_apply, ← map_add]; exact congrArg _ (funext fun b => placed_add ..))
      | (split_ifs; exacts [parts_add .., (add_zero _).symm])
      | (split_ifs; exacts [funext fun z => by simp [bundle_add], (add_zero _).symm])
  · cases ρ <;> cases l <;> simp only [signsOf, Prod.snd_add, Pi.add_apply, add_zero]
    rename_i i e
    funext s b; cases e <;> exact placed_add ..
theorem wr_fst (r : Raw F) : (wr n r).1 = slotsOf n r := rfl
theorem wr_snd (r : Raw F) : (wr n r).2 = signsOf n r := rfl
theorem glue_parts (y : F.K) : F.toK (F.bits.glue fun t => parts y t F.base) = y := by
  simp only [parts, Pi.single_eq_same, Kind.glue, Module.Basis.sum_repr, RingEquiv.apply_symm_apply]
theorem head_dvd (l : Fin (5 * 256)) : F.κz ∣ (head (F := F) l).val := Nat.dvd_sub_mod _
theorem bundle_at (v : Vec 5 Fq) (l) : bundle (R := F.rings) v (head (F := F) l) (F.zslot (tail hκ l)) = v l := by
  have e : l.val = (head (F := F) l).val + (tail hκ l).val := (Nat.sub_add_cancel (Nat.mod_le _ _)).symm
  rw [bundle, sum_eq_single_of_mem (tail hκ l) (by simp) fun _ hb ne => absurd (F.zslot.injective (mem_filter.1 hb).2) ne]
  exact sum_eq_single_of_mem l (mem_filter.2 ⟨mem_univ _, e⟩) fun _ hb ne => absurd (Fin.ext ((mem_filter.1 hb).2.trans e.symm)) ne
theorem read_wr (r : Raw F) {a : F.Index} (h : a.val < n) : readOne hκ (wr n r) a = r a := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ (funext fun l => ?_)))
  · funext e k; cases k
    · exact placed_at (fun a => (r a).1.1 e none) h
    · simp only [readOne, wr_fst, slotsOf, Option.elim, Ring.out_inn]; exact placed_at _ h
  · funext e k; cases k
    · exact placed_at (fun a => (r a).1.2 e none) h
    · simp only [readOne, wr_fst, slotsOf, Option.elim, Ring.out_inn]; exact placed_at _ h
  · funext l; simp only [readOne, wr_fst, slotsOf, h, head_dvd, and_self, if_true, RingEquiv.apply_symm_apply, bundle_at]
  · simp only [readOne, whole, wr_fst, slotsOf, h, if_true, glue_parts]
  · simp only [readOne, whole, wr_fst, slotsOf, h, if_true, glue_parts]
theorem rd_apply (w) (a : F.Index) : rd hκ n w a = if a.val < n then readOne hκ w a else 0 := rfl
theorem wr_zero {r : Raw F} (h : ∀ a : F.Index, a.val < n → r a = 0) : wr n r = 0 := by
  refine Prod.ext (funext fun ρ => funext fun x => ?_) (funext fun ρ => funext fun l => ?_)
  · cases ρ <;> cases x <;> simp only [wr_fst, slotsOf, Prod.fst_zero, Pi.zero_apply] <;>
      first
      | (funext s; rw [Pi.zero_apply, ← map_zero F.bits.inn]; exact congrArg _ (funext fun b => placed_off _ fun a ha _ => by rw [h a ha]; rfl))
      | (split_ifs with e; exacts [by rw [h _ e]; simp [parts], rfl])
      | (split_ifs with e; exacts [funext fun z => by rw [h _ e.1]; simp [bundle], rfl])
  · cases ρ <;> cases l <;> simp only [wr_snd, signsOf, Prod.snd_zero, Pi.zero_apply]
    rename_i i e
    funext s b; exact placed_off _ fun a ha _ => by rw [h a ha]; cases e <;> rfl
theorem rd_wr_rd (u) : rd hκ n (wr n (rd hκ n u)) = rd hκ n u := funext fun a => by
  rw [rd_apply]; split_ifs with h; exacts [read_wr hκ n _ h, by rw [rd_apply, if_neg h]]
theorem wr_rd_wr (r) : wr n (rd hκ n (wr n r)) = wr n r := by
  rw [← sub_eq_zero, ← map_sub]
  exact wr_zero n fun a h => by rw [Pi.sub_apply, rd_apply, if_pos h, read_wr hκ n _ h, sub_self]
/-- After the exchange the start holds the new values. -/
theorem read_new (w) (r : Raw F) {a : F.Index} (h : a.val < n) : readOne hκ (w + wr n (r - rd hκ n w)) a = r a := by
  rw [readOne_add, read_wr hκ n _ h, Pi.sub_apply, rd_apply, if_pos h, add_sub_cancel]

end LargeTables.Run.Over.Attempts
