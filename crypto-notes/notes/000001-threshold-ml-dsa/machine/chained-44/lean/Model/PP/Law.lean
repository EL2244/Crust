import Model.PP.Phi
import Model.PE.LawMain
set_option synthInstance.maxSize 512
namespace E2E.PP
open MM Skel Skel.Dist Classical E2E.PE
open Fields (FP)
open MM.Index (wordU fineW wordA wordV oA)
open Sig.Circ (numN drop)
attribute [local irreducible] unifT unifNat draws

/-- The mean over n fair bits. -/
noncomputable def bitsE (n : Nat) (H : (Nat → Bool) → Rat) : Rat := (unifT (Fin n → Bool)).E fun w => H (ofFin w false)
theorem bitsE_const (n : Nat) (c : Rat) : bitsE n (fun _ => c) = c := by unfold bitsE; rw [E_const, unifT_mass, Rat.one_mul]
theorem peel {N a b : Nat} (hN : N = a + b) (H : Nat → (Nat → Bool) → Rat) :
    bitsE N (fun β => H (numN β a) (drop a β)) = (unifNat (2 ^ a)).E fun x => bitsE b (H x) := by
  subst hN
  unfold bitsE
  rw [← unifT_num, ← unifT_prod (fun x : (Fin a → Bool) × (Fin b → Bool) => H (numN (ofFin x.1 false) a) (ofFin x.2 false)),
    ← unifT_bij (α := Fin (a + b) → Bool) (β := (Fin a → Bool) × (Fin b → Bool))
      (fun w => (fun i => w ⟨i, by omega⟩, fun i => w ⟨a + i, by omega⟩))
      (fun x i => if h : i.val < a then x.1 ⟨i, h⟩ else x.2 ⟨i - a, by omega⟩)
      (fun w => funext fun i => by
        split
        · rfl
        · exact congrArg w (Fin.ext (by simp only; omega)))
      (fun x => Prod.ext (funext fun i => dif_pos i.isLt) (funext fun i => by
        show (if h : a + i.val < a then _ else _) = _
        rw [dif_neg (by omega)]; exact congrArg x.2 (Fin.ext (by simp only; omega))))]
  refine E_congr _ fun w => congr (congrArg H ?_) ?_
  · refine Sig.Circ.numN_congr fun j hj => ?_
    unfold ofFin; rw [dif_pos (by omega), dif_pos hj]
  · funext j
    unfold drop ofFin
    by_cases c : j < b
    · rw [dif_pos (by omega), dif_pos c]
    · rw [dif_neg (by omega), dif_neg c]
theorem skip {N a b : Nat} (hN : N = a + b) (H : (Nat → Bool) → Rat) : bitsE N (fun β => H (drop a β)) = bitsE b H := by
  rw [peel hN fun _ => H, ← unifT_num, E_const, unifT_mass, Rat.one_mul]
theorem draws2 {γ : Type} (d : Dist γ) (a : γ) (G : (Nat → γ) → Rat) :
    (draws d a 2).E G = d.E fun x => d.E fun y => G (setAt (setAt (fun _ => a) 0 x) 1 y) := by
  unfold draws; rw [prodF_succ, prodF_succ]; simp only [List.range_zero, prodF, E_pure]
theorem draws3 {γ : Type} (d : Dist γ) (a : γ) (G : (Nat → γ) → Rat) :
    (draws d a 3).E G = d.E fun x => d.E fun y => d.E fun z => G (setAt (setAt (setAt (fun _ => a) 0 x) 1 y) 2 z) := by
  unfold draws; rw [prodF_succ, prodF_succ, prodF_succ]; simp only [List.range_zero, prodF, E_pure]
theorem drop_drop (a b : Nat) (β : Nat → Bool) : drop a (drop b β) = drop (b + a) β := by
  funext j; simp only [drop, Nat.add_assoc]

def fine0 (β : Nat → Bool) : Nat :=
  8388608 * (15 - Lighter.above rowL.A (numN β 50)) + (numN (drop 50 β) 23 + numN (drop 73 β) 23 + numN (drop 96 β) 23)
theorem law_fine {N b : Nat} (hN : N = 119 + b) (H : Nat → (Nat → Bool) → Rat) :
    bitsE N (fun β => H (fine0 β) (drop 119 β)) = rowL.fine.E fun e => bitsE b (H e) := by
  unfold Lighter.Row.fine
  simp only [E_bind, E_map, draws3]
  rw [show unifNat 1125899906842624 = unifNat (2 ^ 50) from congrArg unifNat (by decide),
    show unifNat 8388608 = unifNat (2 ^ 23) from congrArg unifNat (by decide)]
  let K := fun (u x y z : Nat) => H (8388608 * (15 - Lighter.above rowL.A u) + (x + y + z))
  have e := peel (N := N) (a := 50) (b := 69 + b) (by omega) fun u β =>
    K u (numN β 23) (numN (drop 23 β) 23) (numN (drop 23 (drop 23 β)) 23) (drop 23 (drop 23 (drop 23 β)))
  simp only [drop_drop, Nat.reduceAdd] at e
  refine Eq.trans e (E_congr _ fun u => ?_)
  have e1 := peel (N := 69 + b) (a := 23) (b := 46 + b) (by omega) fun x β =>
    K u x (numN β 23) (numN (drop 23 β) 23) (drop 23 (drop 23 β))
  simp only [drop_drop, Nat.reduceAdd] at e1
  refine Eq.trans e1 (E_congr _ fun x => ?_)
  have e2 := peel (N := 46 + b) (a := 23) (b := 23 + b) (by omega) fun y β => K u x y (numN β 23) (drop 23 β)
  simp only [drop_drop, Nat.reduceAdd] at e2
  refine Eq.trans e2 (E_congr _ fun y => ?_)
  refine Eq.trans (peel (N := 23 + b) (a := 23) (b := b) rfl fun z β => K u x y z β) (E_congr _ fun z => ?_)
  have s : Sig.sumTo 3 (setAt (setAt (setAt (fun _ : Nat => 0) 0 x) 1 y) 2 z) = x + y + z := by
    simp [Sig.sumTo, setAt]
  rw [s]
theorem fineW_eq (β : Nat → Bool) (s : Nat) : fineW β s = fine0 (drop (oA s) β) := by
  simp only [fineW, fine0, wordA, wordV, drop_drop, Sig.sumTo, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc,
    Nat.reduceAdd, Nat.reduceMul]
theorem law_words (K : Nat → Nat → Nat → Rat) : bitsE 356 (fun β => K (wordU β) (fineW β 0) (fineW β 1))
    = (unifNat (2 ^ 50)).E fun u => rowL.fine.E fun x => rowL.fine.E fun y => K u x y := by
  have e := peel (N := 356) (a := 50) (b := 306) rfl fun u β => K u (fine0 β) (fine0 (drop 34 (drop 119 β)))
  simp only [drop_drop, Nat.reduceAdd] at e
  simp only [fineW_eq, wordU, oA, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceAdd]
  refine Eq.trans e (E_congr _ fun u => ?_)
  have e1 := law_fine (N := 306) (b := 187) rfl fun x β => K u x (fine0 (drop 34 β))
  simp only [drop_drop, Nat.reduceAdd] at e1
  refine Eq.trans e1 (E_congr _ fun x => ?_)
  rw [skip (N := 187) (a := 34) (b := 153) rfl fun β => K u x (fine0 β), law_fine (N := 153) (b := 34) rfl fun y _ => K u x y]
  exact E_congr _ fun y => bitsE_const _ _
abbrev Kit1 := (Fin 356 → Bool) × (Fin 2 → Fin 16291530649)
def kit1 (x : Kit1) : KitDraw := kitOf (ofFin x.1 false) fun s => (ofFin x.2 0 s).val
theorem law_kit (G : KitDraw → Rat) : (unifT Kit1).E (fun x => G (kit1 x)) = kitDraw.E G := by
  unfold kitDraw
  simp only [E_bind, E_map]
  rw [unifT_prod]
  have := law_words fun u x y => (draws (unifNat 16291530649) 0 2).E fun r => G ⟨u, setAt (setAt (fun _ => 0) 0 x) 1 y, r⟩
  refine Eq.trans (E_congr _ fun b => ?_) (this.trans (E_congr _ fun u => (draws2 rowL.fine 0 fun e =>
    (draws (unifNat 16291530649) 0 2).E fun r => G ⟨u, e, r⟩).symm))
  refine Eq.trans (E_congr _ fun r => congrArg G ?_) (law_nats 16291530649 2 fun r =>
    G ⟨wordU (ofFin b false), setAt (setAt (fun _ => 0) 0 (fineW (ofFin b false) 0)) 1 (fineW (ofFin b false) 1), r⟩)
  unfold kit1 kitOf
  congr 1
  · funext s
    by_cases c0 : s = 0
    · subst c0; simp [setAt]
    · by_cases c1 : s = 1
      · subst c1; simp [setAt]
      · simp [setAt, c0, c1, show ¬ s < 2 by omega]
  · funext s
    split
    · rfl
    · unfold ofFin; rw [dif_neg ‹_›]; rfl

theorem dep_entry (p : Lighter.Part) : Dep p.signs p.entry := fun b b' h => by
  unfold Lighter.Part.entry
  unfold Lighter.Part.signs at h
  refine congrArg (· / (p.den : Int)) (Sig.sumTo_congr fun i hi => ?_)
  rw [h i (by omega), Sig.sumTo_congr (g := fun e => (p.rows.getD e []).getD i 0 * sgn (b' (p.a.length + e))) fun e he => by
    rw [h _ (by omega)]]
theorem law_part (p : Lighter.Part) {n m : Nat} (hn : n = p.n) (hm : m = p.signs + 1) (G : (Nat → Int) → Rat) :
    (unifT (Fin n → Fin m → Bool)).E (fun v => G (partOf p (tab2 v))) = p.law.E G := by
  subst hn hm
  unfold Lighter.Part.law draws
  simp only [E_bind, E_map]
  rw [← unifT_fun p.n (fun _ (w : Fin p.signs → Bool) => p.entry (ofFin w false)) _ _ fun _ _ G => by
    unfold Lighter.Part.entryLaw; rw [E_map]; exact law_bits _ fun b => G (p.entry b)]
  rw [← unifT_bij (α := (Fin p.n → Fin p.signs → Bool) × (Fin p.n → Bool)) (β := Fin p.n → Fin (p.signs + 1) → Bool)
      (fun x j => snocF (x.1 j, x.2 j)) (fun v => (fun j i => v j ⟨i, by omega⟩, fun j => v j ⟨p.signs, by omega⟩))
      (fun x => Prod.ext (funext fun j => funext fun i => dif_pos i.isLt) (funext fun j => dif_neg (Nat.lt_irrefl _)))
      (fun v => funext fun j => funext fun i => by
        unfold snocF; split
        · rfl
        · exact congrArg (v j) (Fin.ext (by have := i.isLt; simp only; omega))), unifT_prod]
  refine E_congr _ fun z => ?_
  rw [← unifT_fun p.n (fun _ (b : Bool) => sgn b) _ _ fun _ _ G => by rw [E_map]; exact unifT_bool fun b => G (sgn b)]
  refine E_congr _ fun o => congrArg G ?_
  unfold partOf
  congr 1 <;> funext j <;> by_cases c : j < p.n
  · rw [if_pos c, dif_pos c, tab2, dif_pos c, ofFin, dif_pos (Nat.lt_succ_self _), snocF, dif_neg (Nat.lt_irrefl _)]
  · rw [if_neg c, dif_neg c]
  · rw [if_pos c, dif_pos c]
    exact dep_entry p _ _ fun i hi => by rw [tab2, dif_pos c, ofFin, dif_pos (by omega), snocF, dif_pos hi, ofFin, dif_pos hi]
  · rw [if_neg c, dif_neg c]

theorem foldl_max_le (l : List Nat) (a : Nat) (h : ∀ x ∈ l, x ≤ 20) (ha : a ≤ 20) : l.foldl max a ≤ 20 := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.max_le.2 ⟨ha, h x List.mem_cons_self⟩)
theorem rule_le (sq : Nat) : (Lighter.rule sq).1 + 1 ≤ 21 :=
  Nat.succ_le_succ (foldl_max_le _ 0 (fun x hx => by have := List.mem_range.1 (List.mem_filter.1 hx).1; omega) (by omega))
abbrev Blk := Fin 21 → Fin (2 ^ 128)
def dth (f n : Nat) (w : Blk) : Int := ditherL f n fun k => Sig.gauss gaussM (ofFin w 0 k).val
theorem law_dither (f n : Nat) (G : Int → Rat) : (unifT Blk).E (fun w => G (dth f n w)) = (rowL.dither f n).E G := by
  unfold Lighter.Row.dither; rw [E_map]
  exact unifT_draws (rule_le _) (fun x : Fin (2 ^ 128) => Sig.gauss gaussM x.val) 0 0 law_gauss
    (fun v => G (ditherL f n v)) fun e e' h => congrArg G (dep_chain _ _ e e' h)
abbrev Co (f : Nat) := (Fin (f + 1) → Blk) × (Fin f → Fin 16291530649)
def coOf (f n : Nat) (x : Co f) : (Nat → Int) × (Nat → Nat) :=
  (fun i => if hi : i < f + 1 then dth f n (x.1 ⟨i, hi⟩) else 0, fun i => if hi : i < f then (x.2 ⟨i, hi⟩).val else 0)
theorem law_co (f n : Nat) (G : (Nat → Int) × (Nat → Nat) → Rat) : (unifT (Co f)).E (fun x => G (coOf f n x)) =
    ((draws (rowL.dither f n) 0 (f + 1)).bind fun e => (draws (unifNat 16291530649) 0 f).map fun u => (e, u)).E G := by
  unfold draws
  simp only [E_bind, E_map]
  rw [unifT_prod, ← unifT_fun (f + 1) (fun _ => dth f n) _ (fun _ => 0) fun _ _ => law_dither f n]
  refine E_congr _ fun e => ?_
  rw [← unifT_fun f (fun _ (x : Fin 16291530649) => x.val) _ (fun _ => 0) fun _ _ => unifT_fin _]
  rfl
def dtOf (f : Nat) (w : Fin 2048 → Co f) : Dt := fun n => if h : n < 2048 then coOf f n (w ⟨n, h⟩) else (fun _ => 0, fun _ => 0)
theorem law_dt (f : Nat) (G : Dt → Rat) : (unifT (Fin 2048 → Co f)).E (fun w => G (dtOf f w)) = (dtLaw f).E G :=
  unifT_fun 2048 (coOf f) _ (fun _ => (fun _ => 0, fun _ => 0)) (fun n _ => law_co f n) G

theorem lawB : StLawB := fun K f _ _ G => by
  unfold batchDraw Lighter.Row.blockLaw
  simp only [E_bind, E_map]
  rw [← unifT_bij (α := (Fin 2048 → Fin 16291530649) × (Fin 32768 → Fin 12 → Bool) × (Fin 32768 → Fin 14 → Bool) ×
        (Fin K → Fin 2048 → Co f) × (Fin 80 → Kit1) × (Fin 262144 → Fin 16291530649)) (β := ΦB K f)
      (fun x => ((x.2.1, x.2.2.1), fun a => (x.2.2.2.2.1 a).1, fun a => (x.2.2.2.2.1 a).2, (x.1, x.2.2.2.2.2),
        fun a i n => (x.2.2.2.1 a n).2 i, fun a i n => (x.2.2.2.1 a n).1 i))
      (fun φ => (φ.2.2.2.1.1, φ.1.1, φ.1.2, fun a n => (fun i => φ.2.2.2.2.2 a i n, fun i => φ.2.2.2.2.1 a i n),
        fun a => (φ.2.1 a, φ.2.2.1 a), φ.2.2.2.1.2)) (fun _ => rfl) (fun _ => rfl),
    unifT_prod, ← law_nats]
  refine E_congr _ fun sh => ?_
  rw [unifT_prod, ← law_part rowL.p1 (n := 32768) (m := 12) (by decide) (by decide)]
  refine E_congr _ fun s1 => ?_
  rw [unifT_prod, ← law_part rowL.p2 (n := 32768) (m := 14) (by decide) (by decide)]
  refine E_congr _ fun s2 => ?_
  rw [unifT_prod, draws, ← unifT_fun K (fun _ => dtOf f) _ _ fun _ _ => law_dt f]
  refine E_congr _ fun dt => ?_
  rw [unifT_prod, draws, nKit, ← unifT_fun 80 (fun _ => kit1) _ _ fun _ _ => law_kit]
  refine E_congr _ fun tp => ?_
  rw [← law_nats]
  refine E_congr _ fun ex => congrArg G ?_
  unfold drawB
  congr 1
  · funext a n
    by_cases c : a < K
    · by_cases c' : n < 2048
      · rw [dif_pos ⟨c, c'⟩, dif_pos c, dtOf, dif_pos c']; rfl
      · rw [dif_neg fun h => c' h.2, dif_pos c, dtOf, dif_neg c']
    · rw [dif_neg fun h => c h.1, dif_neg c]
  · funext a
    by_cases c : a < 80
    · rw [dif_pos c, dif_pos c, kit1]
      congr 1
      funext e; exact dif_pos c
    · rw [dif_neg c, dif_neg c]

theorem law_nwB {R : Par} (law : Dist.Eqv ((unifT (ΦB R.K R.f)).map (drawB R.K R.f)) (batchDraw R.f R.K)) (k : R.kind = .batch)
    (ω t cs a) : Dist.Eqv ((unifT (ΦB R.K R.f × (Ix → FP))).map (nwB R ω t cs a)) (R.fresh ω t cs a) := fun g => by
  have := law fun d => (unifT (Ix → FP)).E fun lt =>
    g (newB R.f R.K (fun x => (R.cand cs x).isSome) R.inX (R.xkn ω t cs a) (R.ykn ω t cs a) d, fun _ => 0, lt)
  unfold Par.fresh; rw [if_neg (by rw [k]; decide)]
  simp only [Dist.E_map, Dist.E_bind, unifT_prod] at this ⊢; exact this

end E2E.PP
