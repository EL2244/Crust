import Refine.GraupelReshare.Statement.Kmac
import Refine.GraupelReshare.Main
import Refine.Graupel.Raw
import Refine.Graupel.Kmac
/-! # The crates graupel and graupel-reshare: the terms on the PRF at KMACXOF256 -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.GraupelReshare.Kmac
open Classical Function Common Common.Hop Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.GraupelFhe
open Refine.Graupel.Hash (Stream start below parts prfAnswer)
open Refine.Graupel.Kmac (ext ext_zero ext_add close_of_eq start_law below_close size_eq sampler_close reads start_congr below_congr)
open Refine.Graupel.Raw (through each_known flows close_map close_le close_bind close_one close_unif)
open Refine.Graupel (ascii row row_inj row_length)
open Graupel.Turns.Whole (Close)
open Graupel.Turns.Whole.OnStreams (lazy_close)
open Hash (prfInput StandardPrf input_separates stream)
open Fips204.Keccak (kmacXof256)
variable {L : Line} {n : ℕ}

/-! ## Strings -/
abbrev Spot (L : Line) := (c : PrfAsk L Capsule) × Fin (width c.2)
def names : List String := ["graupel/pad-w", "graupel/pad-v", "graupel/pad-lock", "graupel/pad-z", "graupel/view-key", "graupel/draw",
  "graupel/pair", "graupel/echo", "graupel/reshare-point", "graupel/reshare-draw", "graupel/coin-key", "graupel/stored"]
theorem named (i x) : (prfInput i x).1 ∈ names := by
  cases x with
  | base x => exact List.mem_append_left [_, _, _, _, _, _] (Graupel.Kmac.named x)
  | _ => simp only [prfInput]; decide
theorem names_inj : ∀ a ∈ names, ∀ b ∈ names, ascii a = ascii b → a = b := by decide
theorem width_le (x) : width x ≤ 6 := by cases x <;> simp [width]
theorem strings_inj : Injective fun y : Spot L => strings y.1 y.2 := by
  rintro ⟨⟨a, x⟩, i⟩ ⟨⟨a', x'⟩, i'⟩ e
  obtain ⟨rfl, e1, e2⟩ : a = a' ∧ _ ∧ _ := by simpa only [strings, Prod.mk.injEq] using e
  obtain ⟨rfl, same⟩ := input_separates i (i.2.trans_le (width_le _)) i' (i'.2.trans_le (width_le _)) x x'
    (names_inj _ (named ..) _ (named ..) e1) e2
  refine congrArg _ (Fin.ext ?_)
  have := i.2; have := i'.2
  cases x <;> first | exact same _ _ _ _ rfl | (simp only [width] at *; omega)

/-! ## Points and their residues -/
instance (i : ℕ) : NeZero (prime i) := ⟨(prime_pos i).ne'⟩
theorem point_inj {p p' : Point} (h : ∀ i < 6, ∀ k : Fin 15400, (flat p k).val % prime i = (flat p' k).val % prime i) : p = p' := by
  have e (k : ℕ) (hk : k < 15400) : flat p k = flat p' k := eq_of_residues fun i hi => h i hi ⟨k, hk⟩
  refine Prod.ext (coefficients.injective (funext fun k => ?_)) (funext fun l => ?_)
  · have := e k (by omega)
    simpa only [flat, if_pos k.2, coefficient, dif_pos k.2] using this
  · have := e (15360 + l) (by omega)
    simpa only [flat, if_neg (show ¬ 15360 + l.val < 15360 by omega), Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self] using this
abbrev Limbs := (i : Fin 6) → Fin 15400 → ZMod (prime i)
theorem point_exists (r : (i : ℕ) → Fin 15400 → ZMod (prime i)) :
    ∃ p : Point, ∀ i < 6, ∀ k : Fin 15400, (flat p k).val % prime i = (r i k).val :=
  (Hash.exists_point (fun i k => (r i (.ofNat _ k)).val) fun _ _ _ => ZMod.val_lt _).imp fun p h i hi k => by simpa using h i hi k k.2
def limbs : Point ≃ Limbs := .ofBijective (fun p i k => ((flat p k).val : ZMod (prime i))) ⟨fun p p' e => point_inj fun i hi k => by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val (congrFun (congrFun e ⟨i, hi⟩) k), fun r =>
  (point_exists fun i => if h : i < 6 then r ⟨i, h⟩ else 0).imp fun p h => funext fun i => funext fun k =>
    ZMod.val_injective _ (by rw [ZMod.val_natCast, h i i.2, dif_pos i.2])⟩
theorem point_eq (rid lo hi pad) (f : ℕ → Stream) :
    answer (.point rid lo hi pad) f = limbs.symm fun i => below (prime i) 15400 (f i) :=
  limbs.eq_symm_apply.2 (funext fun i => funext fun k => ZMod.val_injective _ ((ZMod.val_natCast ..).trans
    (epsilon_spec (point_exists fun i => below (prime i) 15400 (f i)) i i.2 k)))

/-! ## The readers -/
theorem close_pi {α : Type} [Fintype α] [Nonempty α] {δ : ℝ} (pos : 0 ≤ δ) : ∀ (m : ℕ) (β : Fin m → Type) [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (g : ∀ i, α → β i), (∀ i, Close ((unif α).map (g i)) (unif (β i)) δ) →
    Close ((unif (Fin m → α)).map fun v i => g i (v i)) (unif (∀ i, β i)) (m * δ)
  | 0, β, _, _, g, _ => fun f => by
    have : Unique (∀ i, β i) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    rw [← unif_map_equiv (Equiv.ofUnique (Fin 0 → α) (∀ i, β i)), show (fun (v : Fin 0 → α) i => g i (v i)) = Equiv.ofUnique _ _ from funext fun _ => Subsingleton.elim ..]
    simp
  | m + 1, β, _, _, g, h => by
    have step := close_bind (h 0) (fun b => close_map (close_pi pos m (fun i => β i.succ) (fun i => g i.succ) fun i => h i.succ)
      (Fin.cons (α := β) b)) (by positivity)
    rw [← unif_map_equiv (Fin.consEquiv β), ← unif_map_equiv (Fin.consEquiv fun _ => α), unif_prod, unif_prod]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at step ⊢
    refine close_le (Eq.subst (motive := fun p => Close p _ _) ?_ step) (by push_cast; linarith)
    refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun v => funext fun i => ?_))
    cases i using Fin.cases <;> rfl
theorem blinds_law (le : 40 * 432 ≤ n) {_ : Fintype (Fin 40 → BlindBytes)} : (unif (Fin n → Fin 256)).map
    (fun v (a : Fin 40) (b : Fin 27) (c : Fin 16) => ext v (432 * a.val + (16 * b.val + c.val))) = unif (Fin 40 → BlindBytes) := by
  convert Graupel.map_unif_onto (A := Fin n → Fin 256) (B := Fin 40 → BlindBytes)
    ⟨⟨fun v a b c => ext v (432 * a.val + (16 * b.val + c.val)), funext fun _ => funext fun _ => funext fun _ => ext_zero _⟩,
      fun u v => funext fun _ => funext fun _ => funext fun _ => ext_add ..⟩ fun y =>
      ⟨fun p => if h : p.val / 432 < 40 then y ⟨p.val / 432, h⟩ ⟨p.val % 432 / 16, by omega⟩ ⟨p.val % 16, by omega⟩ else 0,
        funext fun a => funext fun b => funext fun c => by
          have := a.2; have := b.2; have := c.2
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ext, dif_pos (show 432 * a.val + (16 * b.val + c.val) < n by omega),
            show (432 * a.val + (16 * b.val + c.val)) / 432 = a.val by omega, show (432 * a.val + (16 * b.val + c.val)) % 432 / 16 = b.val by omega,
            show (432 * a.val + (16 * b.val + c.val)) % 16 = c.val by omega, dif_pos a.2]⟩
theorem sizes : ∀ i < 6, 2 ^ 27 ≤ prime i - 1 ∧ prime i - 1 < 2 ^ 28 ∧
    15400 * (2 ^ 28 - prime i) ^ 256 * 2 ^ 373 ≤ (2 ^ 28) ^ 256 := by decide +kernel
set_option maxRecDepth 100000 in
/-- On uniform blocks each answer lies within 2 ^ (-370) of the model's law. -/
theorem even (hn : 2 ^ 24 ≤ n) (x : PrfIn Capsule) :
    Close ((unif (Fin (width x) → Fin n → Fin 256)).map fun B => answer x (flows B)) x.dist (1 / 2 ^ 370) := by
  have small : (1 : ℝ) / 2 ^ 373 ≤ 1 / 2 ^ 370 := by norm_num
  have first (m : ℕ) (le : m ≤ 64) : Close ((unif (Fin 1 → Fin n → Fin 256)).map fun B => start (flows B 0) m)
      (unif (Fin m → Fin 256)) (1 / 2 ^ 373) := close_one (g := (start · m)) (close_of_eq (start_law m (by omega)))
  cases x with
  | base x =>
    have h := sampler_close (L := n) (by omega) x
    rw [← unif_map_equiv (Equiv.funUnique (Fin 1) (Fin n → Fin 256)), PMF.map_comp] at h
    exact close_le h small
  | pair | tag | capsule | coinKey | stored => exact close_unif (first 32 (by omega)) small
  | draw _ _ d =>
    cases d
    exacts [close_unif (first 64 le_rfl) small, close_unif (close_one (g := fun s (a : Fin 40) (b : Fin 27) (c : Fin 16) =>
      s (432 * a.val + (16 * b.val + c.val))) (close_of_eq (blinds_law (by omega)))) small, close_unif (first 64 le_rfl) small]
  | point rid lo hi pad =>
    have h := close_map (close_pi (by positivity) 6 _ (fun (i : Fin 6) (v : Fin n → Fin 256) => below (prime i) 15400 (ext v)) fun i =>
      below_close (prime i) 15400 28 (size_eq (sizes i i.2).1 (sizes i i.2).2.1) (by omega) (sizes i i.2).2.2) limbs.symm
    rw [unif_map_equiv, PMF.map_comp] at h
    refine close_unif (Eq.subst (motive := fun g => Close (PMF.map g _) _ _) (funext fun B => ?_) h) (by norm_num)
    rw [point_eq]
    exact congrArg limbs.symm (funext fun i => congrArg (below (prime i) 15400) (by rw [flows, dif_pos (show i.val < width (.point rid lo hi pad) from i.2)]; rfl))
/-- On the first bytes of KMACXOF256 the answer is that of the standard PRF. -/
theorem standard {f} (std : StandardPrf f) (hn : 2 ^ 24 ≤ n) (k : Key) (x : PrfIn Capsule) :
    answer x (flows fun i : Fin (width x) => start (stream k x i) n) = f k x := by
  have same (i) (hi : i < width x) (j) (hj : j < n) : flows (fun i : Fin (width x) => start (stream k x i) n) i j = stream k x i j := by
    rw [flows, dif_pos hi, ext, dif_pos hj]; rfl
  have e := std k x
  cases x with
  | base x => exact (reads (by omega) x (same 0 Nat.one_pos)).trans e.symm
  | pair | tag | capsule | coinKey | stored => exact (start_congr 32 (same 0 Nat.one_pos) (by omega)).trans e.symm
  | draw me fresh d view =>
    have flat (d : Draw) {y y' : d.Ans} (h : drawBytes d y = drawBytes d y') : y = y' := by
      cases d
      exacts [List.ofFn_injective h, List.ofFn_injective (Graupel.Hash.flatMap_inj' _ 432 (by decide) (fun _ => by simp [row_length])
        (fun _ _ u => List.ofFn_injective (row_inj (by decide) u)) h), List.ofFn_injective h]
    have long (d : Draw) (y y' : d.Ans) : (drawBytes d y).length = (drawBytes d y').length := by
      cases d <;> simp [drawBytes, row_length]
    have e' : drawBytes d (f k (.draw me fresh d view)) = _ := e
    refine flat d (Eq.trans ?_ e'.symm)
    generalize flows _ = t at same ⊢
    have zero := same 0 Nat.one_pos
    rw [long d _ (answer (.draw me fresh d view) t)]
    cases d
    case blinds =>
      have : drawBytes .blinds (answer (.draw me fresh .blinds view) t) = List.ofFn fun j : Fin (40 * 432) => t 0 j := by
        rw [drawBytes, List.flatMap_def, List.map_ofFn, ← Graupel.Hash.ofFn_flat 40 432 (t 0)]
        exact congrArg (fun f => (List.ofFn f).flatten) (funext fun a =>
          (Hash.row_stream 27 16 16 432 rfl rfl fun j => t 0 (432 * a.val + j)).symm)
      rw [this, List.length_ofFn, Refine.Mldsa.read]
      exact congrArg List.ofFn (funext fun j => (zero j (by omega)).trans (by rw [Nat.zero_add]))
    all_goals
      rw [drawBytes, List.length_ofFn, ← Graupel.Hash.start_read]
      exact congrArg List.ofFn (start_congr 64 zero (by omega))
  | point rid lo hi pad =>
    refine point_inj fun i hi j => ((epsilon_spec (point_exists fun i => below (prime i) 15400 _) i hi j).trans ?_).trans (e i hi j).symm
    rw [below_congr (prime i) 15400 4 (same i hi) ((sizes i hi).2.1.trans (by norm_num)) (by omega)]

/-! ## The step -/
/-- The table on strings, from a table of blocks for each call. -/
def spread (T : Tab fun c : PrfAsk L Capsule => Fin (width c.2) → Fin n → Fin 256) : Tab fun _ : Strings L => Fin n → Fin 256 :=
  fun s => if h : ∃ y : Spot L, strings y.1 y.2 = s then (T h.choose.1).map (· h.choose.2) else none
theorem spread_at (T) (c : PrfAsk L Capsule) (i : Fin (width c.2)) : spread (n := n) T (strings c i) = (T c).map (· i) := by
  have h : ∃ y : Spot L, strings y.1 y.2 = strings c i := ⟨⟨c, i⟩, rfl⟩
  rw [spread, dif_pos h]
  have : h.choose = ⟨c, i⟩ := strings_inj h.choose_spec
  generalize h.choose = y at this
  subst this; rfl
theorem on_strings (B : Prog (PrfAsk L Capsule) PrfAsk.Ans Bool) : lazy (fun _ => unif _) (teller n B) (fun _ => none) =
    lazy (fun c => (unif (Fin (width c.2) → Fin n → Fin 256)).map fun v => answer c.2 (flows v)) B fun _ => none := by
  refine Eq.trans ?_ (Moment.tables.1 _ _ _ _ (fun c : PrfAsk L Capsule => Fin (width c.2) → Fin n → Fin 256) _ (fun _ => unif _) id
    (fun c v => answer c.2 (flows v)) B injective_id fun _ => rfl)
  rw [show (fun _ => none) = spread (L := L) (n := n) fun _ => none from funext fun s => by rw [spread]; split <;> rfl]
  refine through _ _ spread _ _ (fun T c t p => ?_) (fun c => ⟨c, _, rfl, fun T y k t => ?_⟩) B _
  · refine (Moment.fill_all (V := fun _ : Strings L => Fin n → Fin 256) (e := fun i : Fin (width c.2) => strings c i)
      (fun i i' e => by simpa using strings_inj (a₁ := ⟨c, i⟩) (a₂ := ⟨c, i'⟩) e) (fun _ => rfl)
      (fun i => by rw [spread_at, t]; rfl) _ (fun v i => ?_) (fun v s ne => ?_) p).symm
    · rw [spread_at, Moment.upd_self]; rfl
    · rw [spread, spread]
      split
      · rename_i h
        rw [Moment.upd_ne]
        intro d
        have e := h.choose_spec
        generalize h.choose = y at e d
        obtain ⟨y, i⟩ := y
        cases d
        exact ne i e
      · rfl
  · show lazy _ ((each _ _ >>= fun v => pure (answer c.2 (flows v))) >>= k) _ = _
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine each_known _ _ _ _ y (fun i k => ?_) _
    show lazy _ (Prog.ask (R := fun _ => Fin n → Fin 256) (strings c i) k) _ = _
    rw [lazy, spread_at, t]; rfl
theorem on_keys {f} (std : StandardPrf f) (hn : 2 ^ 24 ≤ n) (B : Prog (PrfAsk L Capsule) PrfAsk.Ans Bool) :
    lazy (V := fun _ : Name L Capsule => Key) (fun _ => unif Key) ((teller n B).via fun s =>
      (fun k => start (kmacXof256 (List.ofFn k) s.2.2 s.2.1) n) <$> call s.1) (fun _ => none) =
    lazy (V := fun _ => Key) (fun _ => unif Key) (B.via fun c => (fun k => f k c.2) <$> call c.1) fun _ => none := by
  rw [teller, via_via]
  refine through _ _ id _ _ (fun T c t p => Ladder.lazy_early _ p T c t) (fun c => ⟨c.1, _, rfl, fun T y k t => ?_⟩) B _
  rw [Hop.via_map, via_each, ← standard std hn y c.2]
  show lazy _ ((each _ _ >>= fun v => pure (answer c.2 (flows v))) >>= k) _ = _
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine each_known _ _ _ _ (fun i => start (stream y c.2 i) n) (fun i k => ?_) _
  show lazy _ (Prog.ask (R := fun _ => Key) c.1 fun y => k _) T = _
  rw [lazy, t]; rfl
theorem asks_teller (B : Prog (PrfAsk L Capsule) PrfAsk.Ans Bool) {m} (h : Asks B m) : Asks (teller n B) (6 * m) :=
  Proof.Whole.Costs.calls (w := fun _ => 1) (Proof.Whole.costs_via (w := fun _ => 6) (fun c => Proof.Whole.costs_map
    (Proof.Whole.Costs.mono (n := width c.2 * 1) (Proof.Whole.costs_each fun _ => Proof.Whole.costs_call _ le_rfl) (by have := width_le c.2; omega)))
    (Proof.Whole.costs_of_calls h fun _ => le_rfl)) fun _ => le_rfl
theorem step : Step := fun E L M F B m n std hn asks => by
  refine ⟨?_, asks_teller B asks⟩
  let ν (c : PrfAsk L Capsule) : PMF c.Ans := (unif (Fin (width c.2) → Fin n → Fin 256)).map fun v => answer c.2 (flows v)
  have real : (prfs (kem := M.kem) F true).chance (fun _ => B) = (kmacs L n true).chance fun _ => teller n B := by
    rw [prfs, kmacs, chance_on, chance_on, play, play, Proof.Text.pure_then, Proof.Text.pure_then,
      Proof.Text.serve_kept (r := fun c => (fun k => F.prf k c.2) <$> call c.1) fun _ => rfl,
      Proof.Text.serve_kept (r := fun s => (fun k => start (kmacXof256 (List.ofFn k) s.2.2 s.2.1) n) <$> call s.1) fun _ => rfl,
      Proof.Text.map_then, Proof.Text.map_then, bind_pure, bind_pure, on_keys std hn]
  have ideal : (prfs (kem := M.kem) F false).chance (fun _ => B) = (lazy (fun c : PrfAsk L Capsule => c.2.dist) B (fun _ => none) true).toReal := by
    rw [prfs, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then, bind_pure]
  have ideal' : (kmacs L n false).chance (fun _ => teller n B) = (lazy ν B (fun _ => none) true).toReal := by
    rw [kmacs, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then, bind_pure,
      on_strings]
  have near (c : PrfAsk L Capsule) : Close (ν c) c.2.dist (1 / 2 ^ 370) := even hn c.2
  have real' {p q : PMF Bool} (h : p true ≤ q true + m * .ofReal (1 / 2 ^ 370)) : (p true).toReal ≤ (q true).toReal + m * (1 / 2 ^ 370) := by
    have top : (m : ENNReal) * .ofReal (1 / 2 ^ 370) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) h).trans_eq ?_
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
  have a := real' (lazy_close near B m (fun _ => none) true asks)
  have b := real' (lazy_close (fun c => Graupel.Turns.Whole.OnStreams.Close.symm (near c)) B m (fun _ => none) true asks)
  unfold advantage
  rw [real, ideal, ideal']
  refine (abs_sub_le _ (lazy ν B (fun _ => none) true).toReal _).trans (add_le_add le_rfl (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩))
attribute [local irreducible] Layer.run Layer.comp in
/-- The model's bound, with the five terms moved and a larger term x on the hash. -/
theorem moved {E : Evaluator} (M : Mlkem) (F : Prims E L Capsule) (C moment B ε) {qH m : ℕ} {x} (std : StandardPrf F.prf) (hn : 2 ^ 24 ≤ n)
    (hB : ∀ v, Law.Calls Move.isOracle (B v) qH ∧ Law.Calls (!Move.isOracle ·) (B v) m)
    (hx : collision (kem := M.kem) F ((toCollision (kem := M.kem) F C).run B ()) ≤ x) :
    boundAt (kem := M.kem) F C ε qH m B moment ≤ boundWith M F C B ε qH m (outer M F C moment B n m x) moment := by
  have asks (level) : Asks ((toPrf (kem := M.kem) F C level).run (caller (kem := M.kem) F C moment B) ()) (2 ^ 14 * (m + 2)) := by
    have := (Reshare.costs E L M.kem F C moment B qH m hB).2.1 level
    rwa [Solver.prf, Hop.run_comp] at this
  have le : Reshare.outer (kem := M.kem) F C moment B ≤ outer M F C moment B n m x := by
    unfold Reshare.outer outer
    generalize caller (kem := M.kem) F C moment B = B' at asks ⊢
    exact add_le_add (add_le_add hx le_rfl) (Finset.sum_le_sum fun level _ => (step E L M F _ _ n std hn (asks level)).1)
  have mono {q o o' a b} (h : o ≤ o') : bound q ε o a b ≤ bound q ε o' a b := by unfold bound; linarith
  cases moment <;> rw [boundAt, boundWith] <;> exact mono le
theorem joined : Joined := fun D moment C ε A qH m _ std hn hC hε hE hA =>
  have ⟨_, _, _, a, b⟩ := Main.carried D moment C A
  (Main.unforgeable D moment C ε A qH m hC hε hE hA).imp fun _ u => ⟨u.1, u.2.1, u.2.2.trans (moved D.M D.F C moment _ ε std hn
    (fun v => ⟨(a qH (fun v => (hA v).1) v).law, (b m (fun v => (hA v).2) v).law⟩) le_rfl)⟩
end Refine.GraupelReshare.Kmac
