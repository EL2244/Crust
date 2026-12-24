import Model.PP.ValMk
import Model.PP.ValInt
import Model.PP.Phi
set_option autoImplicit true
set_option linter.unusedSectionVars false
namespace E2E.PP.Val
open MM.Index hiding nA base
open Lean.Grind MM Fields MM.Packed MM.Packed.Lay MM.Packed.Layout Classical
open Sig (sumTo sumTo_congr iv)
open MM.Pg (lsum_range)
attribute [local instance] Semiring.natCast Ring.intCast

theorem half2 : (2⁻¹ : FP) * 2 = 1 := by decide +kernel
theorem quarter : (4⁻¹ : FP) * 4 = 1 := by decide +kernel
theorem popc_eq : ∀ n x, Packed.popc n x = Sig.Had.popcount n x
  | 0, _ => rfl
  | n + 1, x => by rw [Packed.popc, Sig.Had.popcount, popc_eq n]
theorem had_cast (l l' : Nat) : ((Sig.Had.H256 l l' : Int) : FP) = had 8 l l' := by
  rw [Sig.Had.H256, Ring.intCast_pow, Ring.intCast_neg, Ring.intCast_one, had, popc_eq]
theorem entry_val {P : Lighter.Part} {n : Nat} (ev : Even4 P n) (b : Nat → Bool) (s : Nat → FP) (hs : ∀ e, ((sgn (b e) : Int) : FP) = s e) :
    ((P.entry b : Int) : FP) = lsum (List.range n) (fun e => ((P.a.getD e 0 : Int) : FP) * (4 : FP)⁻¹ * s e)
      + lsum (List.range n) (fun e => (((P.rows.getD 0 []).getD e 0 : Int) : FP) * (4 : FP)⁻¹ * s e) * lsum (List.range 4) fun e => s (n + e) := by
  have c := congrArg (fun x : Int => (x : FP)) (entry_four ev b)
  have w : ∀ v : List Int, lsum (List.range n) (fun e => ((v.getD e 0 : Int) : FP) * (4 : FP)⁻¹ * s e)
      = (4 : FP)⁻¹ * ((sumTo n fun i => v.getD i 0 * sgn (b i) : Int) : FP) := fun v => by
    rw [lsum_range, Sig.intCast_sumTo, ← Sig.sumTo_mul_left]
    exact sumTo_congr fun i _ => by rw [Ring.intCast_mul, hs]; grind
  have z : lsum (List.range 4) (fun e => s (n + e)) = ((sumTo 4 fun e => sgn (b (n + e)) : Int) : FP) := by
    rw [lsum_range, Sig.intCast_sumTo]; exact sumTo_congr fun i _ => (hs _).symm
  have q := quarter
  simp only [Ring.intCast_add, Ring.intCast_mul, show ((4 : Int) : FP) = 4 from rfl] at c
  rw [w, w, z]
  generalize ((P.entry b : Int) : FP) = X at *
  generalize ((sumTo n fun i => P.a.getD i 0 * sgn (b i) : Int) : FP) = A at *
  generalize ((sumTo n fun i => (P.rows.getD 0 []).getD i 0 * sgn (b i) : Int) : FP) = B at *
  generalize ((sumTo 4 fun e => sgn (b (n + e)) : Int) : FP) = C at *
  generalize (4 : FP)⁻¹ = r at *
  grind
theorem part_val {P : Lighter.Part} {n N : Nat} (ev : Even4 P n) (lw : P.lw = 11 ∨ P.lw = 12) (hn : P.n = N * 256) (σ : Nat → Nat → Bool)
    (s : Nat → Nat → Nat → FP) (hs : ∀ u l e, u < N → l < 256 → ((sgn (σ (256 * u + l) e) : Int) : FP) = s e u l) {u0 l0 : Nat}
    (hu : u0 < N) (hl : l0 < 256) : ((partOf P σ (256 * u0 + l0) : Int) : FP) = s (n + 4) u0 l0 * lsum (List.range N) fun u =>
      ((P.mix (256 * u0) (256 * u) : Int) : FP) * lsum (List.range 256) fun l => had 8 l0 l *
        (lsum (List.range n) (fun e => ((P.a.getD e 0 : Int) : FP) * (4 : FP)⁻¹ * s e u l)
          + lsum (List.range n) (fun e => (((P.rows.getD 0 []).getD e 0 : Int) : FP) * (4 : FP)⁻¹ * s e u l) *
            lsum (List.range 4) fun e => s (n + e) u l) := by
  have sg : P.signs = n + 4 := by unfold Lighter.Part.signs; rw [ev.len, ev.rl]
  simp only [partOf, Lighter.Part.mixed]
  rw [if_pos (by omega), Ring.intCast_mul, hs _ _ _ hu hl, sg, hn, Sig.intCast_sumTo, Sig.sumTo_mul_index, lsum_range N]
  refine congrArg _ (sumTo_congr fun u hu' => ?_)
  rw [lsum_range 256, ← Sig.sumTo_mul_left]
  refine sumTo_congr fun l hl' => ?_
  rw [if_pos (by omega), Nat.mul_comm u 256, mix_split P lw u0 u hl hl', Ring.intCast_mul, Ring.intCast_mul, had_cast,
    entry_val ev _ (fun e => s e u l) fun e => hs u l e hu' hl', Semiring.mul_assoc]

def np (T : Task) (two : Bool) (j e : Nat) : Nat × Nat :=
  let u := j / 256
  (T.src e (T.c * (if two then 11 * (u / 6) + 5 + u % 6 else 11 * (u / 5) + u % 5) + j % 256 % T.c), j % 256 / T.c)
structure IsReal {ι : Type} [DecidableEq ι] {T : Task} (L : Layout FP EP ι T) : Prop where
  ok : ∃ H, L.Ok H
  rm : L.rm = Real.rm T
  msk : L.msk = fun i => Real.at' T (Real.rm T i) (Real.jOf T i)
  mxd : L.mxd = Real.at' T 5
  non : L.non = Real.at' T 6
  fin : L.fin = Real.at' T 11

variable {ι : Type} [DecidableEq ι] {T : Task} {L : Layout FP EP ι T} (h : IsReal L) {τ : Nat → Nat → FP}
  (hτ : ∀ z g, τ z g * τ z g = 1)
def sh (T : Task) (τ : Nat → Nat → FP) (n g : Nat) : FP := τ (n - T.wd * T.nmx) g
theorem sh_src (z : Nat) : sh T τ (isrc T z) = τ z := by funext g; simp only [sh, isrc, Nat.add_sub_cancel_left]
noncomputable def bts (T : Task) (τ : Nat → Nat → FP) (ι' g x : Nat) : Bool := decide (τ (4128 * T.c + (356 * ι' + x)) g = 1)
theorem bits_eq (ι' g : Nat) : Less.bits T (sh T τ) ι' g = bts T τ ι' g := by funext x; simp only [Less.bits, bts, sh_src]
theorem last_eq (j g : Nat) : L.last (sh T τ) j g = clear L τ 11 (L.fin j) g := by simp only [last, clear, I, sh_src]
theorem shape (h : L.Ok H) : Shape L := ⟨fun i => (h.rm i).2, h.msk, h.mxd, h.non, h.fin, h.inv, h.live, h.usp⟩

include h hτ
theorem sem_bit {ι' c : Nat} (hι : ι' < T.G) (hc : c < 2) (g : Nat) :
    clear L τ 11 (L.fin (2 * ι' + c)) g = iv (wordR (bts T τ ι' g) c < 16291530649) := by
  obtain ⟨H, ok⟩ := h.ok
  rw [← last_eq, Less.bit_is_less ok half2 h.msk h.fin h.rm hι (σ := sh T τ) (fun _ _ => hτ _ _) g hc, bits_eq]; rfl
theorem sem_er {ι' c : Nat} (hι : ι' < T.G) (hc : c < 2) (g : Nat) : clear L τ 11 (L.fin (2 * T.G + 123 * (2 * ι' + c))) g
    = (((kitOf (bts T τ ι' g) (wordR (bts T τ ι' g))).kept c : Int) : FP) := by
  obtain ⟨H, ok⟩ := h.ok
  rw [← last_eq, Less.keep_is_E_plus_r ok half2 h.msk h.fin h.rm hι (σ := sh T τ) (fun _ _ => hτ _ _) g hc, bits_eq]
  simp only [KitDraw.kept, kitOf, if_pos hc, rawE]; rfl
theorem sem_cell {ι' c j : Nat} (hι : ι' < T.G) (hc : c < 2) (hj : j < 122) (g : Nat) :
    clear L τ 11 (L.fin (2 * T.G + 123 * (2 * ι' + c) + (1 + j))) g = iv ((kitOf (bts T τ ι' g) (wordR (bts T τ ι' g))).cell c j) := by
  obtain ⟨H, ok⟩ := h.ok
  rw [← last_eq, Less.cell_is_onehot ok half2 h.msk h.fin h.rm hι (σ := sh T τ) (fun _ _ => hτ _ _) g hc hj, bits_eq]
  refine Eq.trans ?_ (Sig.Circ.iv_congr (p := Lighter.above Lighter.row65p.F (sideW (bts T τ ι' g) c) ≠ 0 ∧ wordR (bts T τ ι' g) c / 2 ^ 27 = j) ?_)
  · rfl
  · simp only [KitDraw.cell, kitOf, if_pos hc]; exact Iff.rfl

omit h in
theorem sgn_cast (z g : Nat) : ((sgn (decide (τ z g = 1)) : Int) : FP) = τ z g := by
  have := hτ z g
  by_cases c : τ z g = 1
  · simp only [c, sgn, decide_true, if_true, Ring.intCast_one]
  · simp only [c, sgn, decide_false, Bool.false_eq_true, if_false, Ring.intCast_neg, Ring.intCast_one]; grind

theorem sem_nonce {x m : Nat} (hx : x < T.K) (hm : m < 2816) : clear L τ 6 (L.non (T.crd x m).1) (T.crd x m).2
    = ((rowL.nonce (partOf rowL.p1 fun j e => decide (τ (np T false j e).1 (np T false j e).2 = 1),
        partOf rowL.p2 fun j e => decide (τ (np T true j e).1 (np T true j e).2 = 1)) x m : Int) : FP) := by
  have lay := T.crd_layout x m
  have hp : (T.crd x m).1 < T.b := T.crd_lt hx hm
  have nb := Less.nonce_is_block (L := L) h.msk h.mxd h.non (sh T τ) hp (g := (T.crd x m).2) (by omega)
  simp only [sh_src] at nb
  refine Eq.trans nb ?_
  have K := T.K_eq
  have d1 : rowL.d1 = 1280 := rfl
  have d2 : rowL.d2 = 1536 := rfl
  have d : rowL.d = 2816 := rfl
  rw [lay.2]
  unfold Lighter.Row.nonce
  by_cases c : m < 1280
  · have f : T.first (T.crd x m).1 := by unfold Task.first; rw [lay.1]; omega
    have e : Real.part T (T.crd x m).1 = rowL.p1 ∧ T.nrun (T.crd x m).1 = 9 ∧ T.nu (T.crd x m).1 = 160 ∧
        T.uOf (T.crd x m).1 = 5 * x + m / 256 := ⟨if_pos f, if_pos f, if_pos f, by unfold Task.uOf; rw [if_pos f, lay.1]; omega⟩
    rw [if_pos (by omega), d1, show 1280 * x + m = 256 * (5 * x + m / 256) + m % 256 by omega,
      part_val even1 (.inl rfl) (N := 160) rfl _ (fun e u l => Less.sgn T (sh T τ) e (11 * (u / 5) + u % 5) l) (fun u l e hu hl => by
        simp only [np, Less.sgn, sh_src, show (256 * u + l) / 256 = u by omega, show (256 * u + l) % 256 = l by omega,
          Bool.false_eq_true, if_false]
        exact sgn_cast hτ _ _) (by omega) (by omega), e.1, e.2.1, e.2.2.2, lay.1,
      show 11 * ((5 * x + m / 256) / 5) + (5 * x + m / 256) % 5 = 11 * x + m / 256 by omega]
    refine congrArg _ (e.2.2.1 ▸ lsum_congr fun u hu => ?_)
    rw [(T.mate_lt (List.mem_range.1 hu)).2.2, if_pos f]; rfl
  · have f : ¬ T.first (T.crd x m).1 := by unfold Task.first; rw [lay.1]; omega
    have e : Real.part T (T.crd x m).1 = rowL.p2 ∧ T.nrun (T.crd x m).1 = 14 ∧ T.nu (T.crd x m).1 = 192 ∧
        T.uOf (T.crd x m).1 = 6 * x + (m / 256 - 5) := ⟨if_neg f, if_neg f, if_neg f, by unfold Task.uOf; rw [if_neg f, lay.1]; omega⟩
    rw [if_neg (by omega), if_pos (by omega), d1, d2, show 1536 * x + (m - 1280) = 256 * (6 * x + (m / 256 - 5)) + m % 256 by omega,
      part_val even2 (.inr rfl) (N := 192) rfl _ (fun e u l => Less.sgn T (sh T τ) e (11 * (u / 6) + 5 + u % 6) l) (fun u l e hu hl => by
        simp only [np, Less.sgn, sh_src, show (256 * u + l) / 256 = u by omega, show (256 * u + l) % 256 = l by omega, if_true]
        exact sgn_cast hτ _ _) (by omega) (by omega), e.1, e.2.1, e.2.2.2, lay.1,
      show 11 * ((6 * x + (m / 256 - 5)) / 6) + 5 + (6 * x + (m / 256 - 5)) % 6 = 11 * x + m / 256 by omega]
    refine congrArg _ (e.2.2.1 ▸ lsum_congr fun u hu => ?_)
    rw [(T.mate_lt (List.mem_range.1 hu)).2.2, if_neg f]; rfl

omit h hτ in
theorem usp_sum (n m : Nat) (f1 f2 : Nat → Nat → FP × WAtom) (w : WAtom → FP) :
    lsum ((List.range n).map fun i => ((List.range m).map (f1 i), (List.range m).map (f2 i)))
      (fun p => lsum p.1 (fun x => x.1 * w x.2) * lsum p.2 fun x => x.1 * w x.2)
    = sumTo n fun i => sumTo m (fun j => (f1 i j).1 * w (f1 i j).2) * sumTo m fun j => (f2 i j).1 * w (f2 i j).2 := by
  simp only [lsum_map, lsum_range]

attribute [local irreducible] List.range sumTo in
omit h hτ in
theorem sem_u {b : Nat → FP} (e : L.usp = Less.uspReal T om) {x k : Nat} (hx : x < T.K) (hk : k < 648) (nonce : Nat → FP) (s : Nat → FP)
    (hn : ∀ m, m < 2816 → ncV L b (T.crd x m).1 (T.crd x m).2 = nonce m) (hs : ∀ j, j < 2816 → b (oS T + j) = s j) :
    uV L b (648 * x + k) = sumTo 11 fun i => slotL k (fun j => nonce (256 * i + j)) * slotL ((648 - k) % 648) fun j => s (256 * i + j) := by
  rw [uV_eq, e, Less.lsum_uspReal _ _ _ _ (by simp only [lsum_nil]; grind)]
  have e1 : (648 * x + k) % 648 = k := by omega
  have e2 : (648 * x + k) / 648 % T.K = x := by rw [show (648 * x + k) / 648 = x by omega, Nat.mod_eq_of_lt hx]
  unfold Less.uspCore
  rw [e1, e2, usp_sum 11 256 (fun i j => (om ^ (k * j), .nc (T.crd x (256 * i + j)).1 (T.crd x (256 * i + j)).2))
    (fun i j => (om ^ ((648 - k) % 648 * j), .sh (256 * i + j))) (wat L b)]
  refine sumTo_congr fun i hi => ?_
  have a1 : sumTo 256 (fun j => om ^ (k * j) * ncV L b (T.crd x (256 * i + j)).1 (T.crd x (256 * i + j)).2)
      = slotL k fun j => nonce (256 * i + j) := sumTo_congr fun j hj => by rw [hn _ (by omega)]
  have a2 : sumTo 256 (fun j => om ^ ((648 - k) % 648 * j) * b (oS T + (256 * i + j)))
      = slotL ((648 - k) % 648) fun j => s (256 * i + j) := sumTo_congr fun j hj => by rw [hs _ (by omega)]
  rw [← a1, ← a2]; rfl

end E2E.PP.Val
