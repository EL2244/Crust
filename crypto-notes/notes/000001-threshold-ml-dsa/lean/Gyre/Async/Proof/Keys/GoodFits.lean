import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Statement.Game.Run
open Gyre.Async.Base Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical

variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (u : Public) (H : Bytes → Common.Out)
variable {s : Sd L} {η : Shape} {vals : List (Step × List (V L))}

theorem nsteps_sign (hk : s.hd.kind = .sign) : p.counts.nsteps s = 11 := by simp [Setup.counts, Setup.sizes, hk]
theorem nsteps_reshare (hk : s.hd.kind = .reshare) : p.counts.nsteps s = 1 := by simp [Setup.counts, Plan.mldsa, hk]
theorem nsteps_keygen (hk : s.hd.kind = .keygen) : p.counts.nsteps s = 2 := by simp [Setup.counts, Plan.mldsa, hk]
theorem len_sign (hk : s.hd.kind = .sign) : p.counts.len s = p.sizes.len s := by simp [Setup.counts, hk]

theorem need1_eq (hk : s.hd.kind = .sign) (n : ℕ) (pr : Bool) : p.counts.need1 s n pr = p.sizes.need1 s n pr := by
  have h1 : p.counts.size1 s n pr = p.sizes.size1 s n pr := by
    funext k
    simp only [Plan.Sizes.size1, Plan.Sizes.masksK, len_sign p hk]
    simp [Setup.counts, Plan.mldsa, Setup.sizes, Base.Setup.sizes, hk]
  have h2 : p.sizes.nsteps s = 11 := by simp [Setup.sizes, Base.Setup.sizes, hk]
  simp only [Plan.Sizes.need1, Plan.Sizes.own, hk, if_true, h1, h2, nsteps_sign p hk]
  rfl

theorem rows1_eq (hk : s.hd.kind = .sign) : p.counts.rows1 s = p.sizes.rows1 s := by
  simp only [Plan.Sizes.rows1, hk, if_true, need1_eq p hk]
  rfl

theorem tau_eq (s : Sd L) (η : Shape) : p.counts.tau s η = p.sizes.tau s η := by
  unfold Plan.Sizes.tau
  split_ifs with h
  · simp only [Plan.Sizes.most, need1_eq p h.1, rows1_eq p h.1]
  · rfl

theorem tau_zero (hk : s.hd.kind ≠ .sign) : p.sizes.tau s η = 0 := if_neg fun h => hk h.1

theorem coords_unit {n : ℕ} (hn : n ≤ 3584) : Plan.Coords Fq p.ways.unit n := by
  refine ⟨LinearMap.pi fun i' => if h : i' < 3584 then p.sc ∘ₗ LinearMap.proj (⟨i', h⟩ : Fin 3584) else 0,
    fun i hi i' hi' => ?_⟩
  simp only [LinearMap.pi_apply, dif_pos (show i' < 3584 by omega), LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, Setup.ways, Base.Setup.ways]
  by_cases e : i = i'
  · subst e
    simpa using sc_alg p.toSetup 1
  · simp [e, Ne.symm e]

def within (η : Shape) (a n : ℕ) : Submodule Fq Sv where
  carrier := {φ | ∀ x y : Wire → Fin 3584 → Fq,
    (∀ i < n, x (Plan.wireAt (Plan.placeIn 1 η.eta (a + i))) = y (Plan.wireAt (Plan.placeIn 1 η.eta (a + i)))) → φ.1 x = φ.1 y}
  add_mem' h h' x y e := congrArg₂ (· + ·) (h x y e) (h' x y e)
  zero_mem' _ _ _ := rfl
  smul_mem' c _ h x y e := congrArg (c • ·) (h x y e)

theorem one_within (a n : ℕ) : (1 : Sv) ∈ within η a n := fun _ _ _ => rfl

theorem own_within {a n i : ℕ} (h : a ≤ i) (h' : i < a + n) : own η 0 i ∈ within η a n := fun x y e => by
  have := e (i - a) (by omega)
  rw [show a + (i - a) = 0 * 137077 + i by omega] at this
  exact congrFun this 0

theorem nth_mem {n : ℕ} {W : Submodule Fq Sv} {v : Fin n → Sv} (h : ∀ i, v i ∈ W) (i : ℕ) : nth v i ∈ W := by
  unfold nth
  split_ifs
  · exact h _
  · exact W.zero_mem

theorem lin_of_within {a n : ℕ} {φ : Sv} (h : φ ∈ within η a n) {x y : Wire → V L}
    (e : ∀ q ∈ Plan.inTurn (Plan.placeIn 1 η.eta) a n, x (Plan.wireAt q) = y (Plan.wireAt q)) :
    (p.lift φ).lin x = (p.lift φ).lin y :=
  congrArg (algebraMap Fq (V L)) (h _ _ fun i hi => funext fun c =>
    congrArg (fun v : V L => p.sc (v c)) (e _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))

theorem reads_of_within {v : Plan.Use1} {φ : Sv}
    (h : φ ∈ within η (p.counts.start1 s (p.counts.tau s η) η.proved v) (p.counts.count1 s v)) :
    Plan.Reads p.counts s η (p.lift φ) v := fun _ _ _ e => lin_of_within p h e

theorem head_count (hk : s.hd.kind = .keygen) : p.counts.count1 s .head = 11292 := by
  simp [Plan.Sizes.count1, Plan.Sizes.h0, hk, Setup.counts, Plan.mldsa]

theorem slotA_within (i : Fin 5640) : slotA η i ∈ within η 0 11292 :=
  own_within (Nat.zero_le _) (by have := i.2; omega)
theorem slotL_within (i : Fin 5640) : own η 0 (2 * i + 1) ∈ within η 0 11292 :=
  own_within (Nat.zero_le _) (by have := i.2; omega)
theorem slotSq_within (i : Fin 5640) : p.slotSq η vals i ∈ within η 0 11292 :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (one_within _ _)) (slotL_within i)

theorem keyOf_mem {W : Submodule Fq Sv} {a a2 : Fin 5640 → Sv} (ha : ∀ i, a i ∈ W) (ha2 : ∀ i, a2 i ∈ W) {cube y}
    (h : keyOf a a2 cube = some y) : (∀ c, y.1 c ∈ W) ∧ ∀ c, y.2 c ∈ W := by
  obtain ⟨place, -, rfl⟩ := Option.map_eq_some_iff.1 h
  have trit (i : ℕ) (b c d : Fq) : b • (c • nth a i - d • nth a2 i) ∈ W :=
    W.smul_mem _ (W.sub_mem (W.smul_mem _ (nth_mem ha _)) (W.smul_mem _ (nth_mem ha2 _)))
  exact ⟨fun c => W.add_mem (W.smul_of_tower_mem _ (trit ..)) (trit ..),
    fun c => W.add_mem (W.smul_of_tower_mem _ (trit ..)) (trit ..)⟩

def blankForms (η : Shape) (y : Vec 5 Sv × Vec 6 Sv) : List Sv :=
  List.ofFn y.1 ++ List.ofFn y.2 ++ (List.range 12).map fun g => own η 0 (11280 + g)

theorem blankForms_length (y : Vec 5 Sv × Vec 6 Sv) : (blankForms η y).length = 2828 := by
  simp only [blankForms, List.length_append, List.length_ofFn, List.length_map, List.length_range]

theorem blankForms_within {y} (h : p.trits η vals = some y) (n : ℕ) : (blankForms η y).getD n 0 ∈ within η 0 11292 := by
  obtain ⟨h1, h2⟩ := keyOf_mem (slotA_within (η := η)) (slotSq_within p) h
  rw [List.getD_eq_getElem?_getD]
  rcases e : (blankForms η y)[n]? with _ | φ
  · exact Submodule.zero_mem _
  · have := List.mem_of_getElem? e
    simp only [blankForms, List.mem_append, List.mem_ofFn', List.mem_map, List.mem_range] at this
    rcases this with (⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨g, hg, rfl⟩
    · exact h1 c
    · exact h2 c
    · exact own_within (Nat.zero_le _) (by omega)

theorem spread_lin {n : ℕ} (v : Fin n → Sv) (x : Wire → V L) :
    (p.spread v).lin x = ∑ i : Fin n, p.sc ((p.lift (v i)).lin x 0) • p.ways.unit i := by
  simp only [Setup.spread, LinearMap.sum_apply]
  rfl

theorem vec_eq_sum {n : ℕ} (v : Fin n → Fq) : (vec v : V L) = ∑ i : Fin n, v i • p.ways.unit i := by
  funext c
  simp only [vec, nth, Setup.ways, Base.Setup.ways, Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨c, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e.symm)) (by simp), if_pos rfl,
      Algebra.algebraMap_eq_smul_one]
  · rw [map_zero]
    exact (Finset.sum_eq_zero fun b _ => if_neg fun (e : c.1 = b.1) => h (e ▸ b.2)).symm

theorem spread_mem {n m : ℕ} (v : Fin n → Sv) (hv : ∀ i : Fin n, m ≤ i.1 → v i = 0) (x : Wire → V L) :
    (p.spread v).ev x ∈ Plan.spanOf Fq p.ways.unit m := by
  have unit (i : Fin n) (a : Fq) (ha : v i = 0 → a = 0) : a • p.ways.unit i ∈ Plan.spanOf Fq p.ways.unit m := by
    by_cases h : m ≤ i.1
    · rw [ha (hv i h), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, not_le.1 h, rfl⟩)
  refine Submodule.add_mem _ ?_ ?_
  · rw [spread_lin]
    refine Submodule.sum_mem _ fun i _ => unit i _ fun e => ?_
    rw [e]
    exact (congrArg (fun w : V L => p.sc (w 0)) (map_zero (algebraMap Fq (V L)))).trans (map_zero _)
  · show (vec fun i => (v i).2 : V L) ∈ _
    rw [vec_eq_sum p]
    exact Submodule.sum_mem _ fun i _ => unit i _ fun e => by rw [e]; rfl

theorem secret_eq (k : ℕ) : (p.whole u H).secret s η vals k = (p.trits η vals).elim ⟨0, 0⟩ fun y =>
    p.spread fun i : Fin 1280 => (blankForms η y).getD (1280 * k + i) 0 := by
  dsimp only [Setup.whole, blankForms]

def bitProducts (s : Sd L) (η : Shape) : List (Sv × Sv × Sv) := (List.range (p.counts.nbits s)).map fun i =>
  let a := own η 0 (p.counts.start1 s 0 η.proved .bits + i); (a, a, 0)

theorem products_eq (k : ℕ) : p.products s η vals k = if s.hd.kind ≠ .keygen then bitProducts p s η
    else if k = 0 then List.ofFn (fun i => (slotA η i, slotA η i, own η 0 (2 * i + 1))) ++ bitProducts p s η
    else List.ofFn fun i => (slotA η i, p.slotSq η vals i, 0) := rfl

theorem products_len (hk : s.hd.kind ≠ .sign) (n k : ℕ) : (p.products s η vals k).length ≤ p.counts.len s n k := by
  have hb : (bitProducts p s η).length = s.n' * s.chunks' * 3584 + 8 := by
    simp only [bitProducts, List.length_map, List.length_range]
    rfl
  rw [products_eq]
  simp only [Setup.counts, if_neg hk, Plan.mldsa]
  cases hs : s.hd.kind
  · exact absurd hs hk
  · simp [hb, Sid.chunks', hs]
  · by_cases h0 : k = 0
    · simp only [ne_eq, not_true, if_false, h0, if_true, List.length_append, List.length_ofFn, hb, Sid.chunks', hs, le_refl]
    · simp only [ne_eq, not_true, if_false, h0, List.length_ofFn, le_refl]

theorem products_reads (hk : s.hd.kind ≠ .sign) {k : ℕ} {y : Sv × Sv × Sv} (hy : y ∈ p.products s η vals k) :
    ∃ v : Plan.Use1, v.Own ∧ p.counts.Live1 s (p.counts.tau s η) η.proved v ∧ Plan.Reads p.counts s η (p.lift y.1) v ∧
      Plan.Reads p.counts s η (p.lift y.2.1) v ∧ Plan.Reads p.counts s η (p.lift y.2.2) v := by
  have bits (hy : y ∈ bitProducts p s η) : ∃ v : Plan.Use1, v.Own ∧ p.counts.Live1 s (p.counts.tau s η) η.proved v ∧
      Plan.Reads p.counts s η (p.lift y.1) v ∧ Plan.Reads p.counts s η (p.lift y.2.1) v ∧
      Plan.Reads p.counts s η (p.lift y.2.2) v := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have h : own η 0 (p.counts.start1 s 0 η.proved .bits + i) ∈
        within η (p.counts.start1 s (p.counts.tau s η) η.proved .bits) (p.counts.count1 s .bits) :=
      own_within (Nat.le_add_right ..) (Nat.add_lt_add_left (List.mem_range.1 hi) _)
    exact ⟨.bits, trivial, hk, reads_of_within p h, reads_of_within p h, reads_of_within p (Submodule.zero_mem _)⟩
  have head (hg : s.hd.kind = .keygen) {φ : Sv} (h : φ ∈ within η 0 11292) : Plan.Reads p.counts s η (p.lift φ) .head :=
    reads_of_within p (by rw [head_count p hg]; exact h)
  rw [products_eq] at hy
  by_cases hg : s.hd.kind = .keygen
  swap
  · rw [if_pos hg] at hy
    exact bits hy
  rw [if_neg (not_not.2 hg)] at hy
  split_ifs at hy with h0
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      exact ⟨.head, trivial, hk, head hg (slotA_within i), head hg (slotA_within i), head hg (slotL_within i)⟩
    · exact bits hy
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact ⟨.head, trivial, hk, head hg (slotA_within i), head hg (slotSq_within p i), head hg (Submodule.zero_mem _)⟩

theorem products_square {q : ℕ} (hq : q < p.counts.nbits s) :
    (p.products s η vals 0)[(if s.hd.kind = .keygen then p.counts.slots else 0) + q]? =
      some (own η 0 (p.counts.start1 s 0 η.proved .bits + q), own η 0 (p.counts.start1 s 0 η.proved .bits + q), 0) := by
  have hb : (bitProducts p s η)[q]? = some (own η 0 (p.counts.start1 s 0 η.proved .bits + q),
      own η 0 (p.counts.start1 s 0 η.proved .bits + q), 0) := by
    simp only [bitProducts, List.getElem?_map, List.getElem?_range hq, Option.map_some]
  rw [products_eq]
  by_cases hg : s.hd.kind = .keygen
  · rw [if_neg (not_not.2 hg), if_pos rfl, if_pos hg, List.getElem?_append_right (by rw [List.length_ofFn]; exact Nat.le_add_right ..),
      List.length_ofFn, show p.counts.slots + q - 5640 = q from Nat.add_sub_cancel_left ..]
    exact hb
  · rw [if_pos hg, if_neg hg, Nat.zero_add]
    exact hb

theorem lift_own (n : ℕ) (x : Wire → V L) : (p.lift (own η 0 n)).ev x =
    algebraMap Fq (V L) (p.ways.sc (x (Plan.wireAt (Plan.placeIn 1 η.eta n)))) := by
  have : (p.lift (own η 0 n)).ev x = algebraMap Fq (V L)
      (p.ways.sc (x (Plan.wireAt (Plan.placeIn 1 η.eta (0 * 137077 + n))))) + algebraMap Fq (V L) 0 := rfl
  rw [this, map_zero, add_zero, Nat.zero_mul, Nat.zero_add]

theorem lift_zero (x : Wire → V L) : (p.lift 0).ev x = 0 := by
  have : (p.lift 0).ev x = algebraMap Fq (V L) 0 + algebraMap Fq (V L) 0 := rfl
  rw [this, map_zero, add_zero]

section Fields
variable (s η vals)
theorem npre_eq : (p.whole u H).npre s η =
    if s.hd.kind = .sign then (p.base H (p.keyAt u s)).npre s η else p.counts.nsteps s := rfl
theorem mode_eq (k : ℕ) : (p.whole u H).mode s η k =
    if s.hd.kind = .sign then (p.base H (p.keyAt u s)).mode s η k else .mul := rfl
theorem prods_eq (k : ℕ) : (p.whole u H).prods s η vals k = if s.hd.kind = .sign then (p.base H (p.keyAt u s)).prods s η vals k
    else (p.products s η vals k).map fun y => (p.lift y.1, p.lift y.2.1, p.lift y.2.2) := rfl
theorem forms_eq : (p.whole u H).forms s = (p.base H (p.keyAt u s)).forms s := rfl
end Fields

theorem fits (hD : p.Dims) {c : Ctx Fq (V L) ℕ} {τ : Place (V L) → V L} (hτ : Lies sidOf τ) (hc : c.circ = p.circuit u H)
    (hd : c.digestW = fun dg => Whole.bitProd 28 fun b => diag (nth (τ (.kings dg)) b)) (hw : c.weight = 0) :
    Plan.Fits c p.counts p.roots (p.whole u H) := by
  have old (s : Sd L) := Sg.fits (p := p) (H := H) (k := p.keyAt u s) hD hτ u.1 0 0
  exact {
    circ := hc
    sc_one := sc_one p.toSetup
    basis := fun _ => ⟨Nat.zero_lt_of_lt (degree_le _).1, coords_basis p (hD _)⟩
    units := fun k _ => by
      have : p.counts.clen k = if k < 2 then 5 * 256 else 256 + 12 := rfl
      rw [this]
      exact ⟨by split_ifs <;> omega, coords_unit p (by split_ifs <;> omega)⟩
    steps := fun s η k hk hm => by
      rw [npre_eq] at hk
      rw [mode_eq] at hm
      by_cases hs : s.hd.kind = .sign
      · rw [if_pos hs] at hk hm
        have := (old s).steps s η k hk hm
        simp only [Setup.sizes, Base.Setup.sizes, hs, if_true, decide_eq_true_eq] at this
        exact ⟨by rw [nsteps_sign p hs]; exact this.1, decide_eq_true fun _ => this.2⟩
      · rw [if_neg hs] at hk
        exact ⟨hk, decide_eq_true fun h => absurd h hs⟩
    len := fun s η vals k _ => by
      rw [prods_eq]
      split_ifs with hs
      · rw [len_sign p hs, tau_eq]
        exact Sg.prods_len k
      · rw [List.length_map]
        exact products_len p hs _ k
    scalars := fun s η vals k hm y hy x => by
      rw [prods_eq] at hy
      rw [mode_eq] at hm
      split_ifs at hy hm with hs
      · exact (old s).scalars s η vals k hm y hy x
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
        exact ⟨lift_scalar _ _ x, lift_scalar _ _ x, lift_scalar _ _ x⟩
    digestW := fun dg q => by
      rw [hd]
      exact (old dg.sid).digestW dg q
    weight := fun _ _ _ _ _ _ => by
      rw [hw]
      exact Submodule.zero_mem _
    chunk := fun s η vals k x _ => by
      rw [secret_eq]
      rcases p.trits η vals with _ | y
      · show (0 : V L) + 0 ∈ _
        rw [add_zero]
        exact Submodule.zero_mem _
      · refine spread_mem p _ (fun i hi => List.getD_eq_default _ _ ?_) x
        have e : p.counts.clen k = if k < 2 then 5 * 256 else 256 + 12 := rfl
        have := i.2
        rw [blankForms_length]
        rw [e] at hi
        split_ifs at hi <;> omega
    prods := fun s η vals k ha hk hm y hy => by
      rw [prods_eq] at hy
      rw [npre_eq] at hk
      rw [mode_eq] at hm
      split_ifs at hy hk hm with hs
      · obtain ⟨v, h1, h2, h3⟩ := (old s).prods s η vals k ha hk hm y hy
        cases v with
        | attemptNo r => exact ⟨.attemptNo r, trivial, by rw [tau_eq]; exact h2, h3⟩
        | head => exact absurd hs h2
        | bits => exact absurd hs h2
        | _ => exact h1.elim
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact products_reads p hs hz
    forms := fun s η vals k ha hk hm φ hφ => by
      rw [npre_eq] at hk
      rw [mode_eq] at hm
      split_ifs at hk hm with hs
      · obtain ⟨v, h1, h2, h3⟩ := (old s).forms s η vals k ha hk hm φ hφ
        cases v with
        | attemptNo r => exact ⟨.attemptNo r, trivial, by rw [tau_eq]; exact h2, h3⟩
        | head => exact absurd hs h2
        | bits => exact absurd hs h2
        | _ => exact h1.elim
      · exact absurd rfl hm
    secret := fun s η vals k hg x y _ e => by
      rw [secret_eq]
      rcases ht : p.trits η vals with _ | z
      · rfl
      · simp only [Option.elim, spread_lin]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lin_of_within p (blankForms_within p ht _) (x := x) (y := y) (by rw [← head_count p hg]; exact e)]
    attempts := fun s η m vals st r hr φ hφ => (old s).attempts s η m vals st r hr φ hφ
    half := mul_inv_cancel₀ (show (2 : Fq) ≠ 0 by decide)
    apart := fun y _ y' _ => by
      funext c
      show (if c.1 = y then (1 : L) else 0) * (if c.1 = y' then 1 else 0) = _
      by_cases e : y = y'
      · subst e
        rw [if_pos rfl]
        show _ = if c.1 = y then (1 : L) else 0
        split_ifs <;> simp
      · rw [if_neg e]
        split_ifs with h h'
        · exact absurd (h.symm.trans h') e
        all_goals simp
    squares := fun s η vals hs _ => ⟨by rw [mode_eq, if_neg hs], fun q hq => by
      rw [prods_eq, if_neg hs, List.getElem?_map, products_square p hq]
      refine ⟨_, rfl, fun x => ?_⟩
      simp only [lift_own, lift_zero, sub_zero, sq, map_mul]
      rfl⟩ }
end Gyre.Async.Game
