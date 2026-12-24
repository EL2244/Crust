import Refine.Graupel.Proof.RawHop
import Refine.Graupel.Proof.Kmac
/-! # The crate graupel: the oracles on the bytes of cSHAKE256 and SHAKE128 -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.Graupel.Raw
open Classical Finset Common Common.Hop Rust _root_.Graupel
open Graupel.Turns.Whole (Close)
open Graupel.Turns.Whole.OnStreams (bind_add bind_unif lazy_close)
open Refine.Graupel.Hash Refine.Graupel.Kmac
variable {α β : Type}

theorem close_map {p p' : PMF α} {δ} (h : Close p p' δ) (g : α → β) : Close (p.map g) (p'.map g) δ := fun f => by
  rw [PMF.bind_map, PMF.bind_map]; exact h _
theorem close_le {p p' : PMF α} {δ δ'} (h : Close p p' δ) (le : δ ≤ δ') : Close p p' δ' := fun f => (h f).trans le
theorem close_bind {p p' : PMF α} {k k' : α → PMF β} {δ δ'} (h : Close p p' δ) (h' : ∀ a, Close (k a) (k' a) δ') (pos : 0 ≤ δ') :
    Close (p.bind k) (p'.bind k') (δ + δ') := fun f => by
  have side {k k' : α → PMF β} (h' : ∀ a, Close (k a) (k' a) δ') :
      ((p.bind fun a => (k a).bind f) true).toReal ≤ ((p.bind fun a => (k' a).bind f) true).toReal + δ' := by
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      (bind_add p fun a _ => Turns.Whole.OnStreams.Close.le (h' a) f true)).trans_eq ?_
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pos]
  have a := side h'
  have b := side fun a => Turns.Whole.OnStreams.Close.symm (h' a)
  have c := abs_le.1 (h fun a => (k' a).bind f)
  rw [PMF.bind_bind, PMF.bind_bind]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem close_each {p : PMF α} {q : PMF β} {δ} (pos : 0 ≤ δ) : ∀ (n : ℕ) (g : Fin n → α → β), (∀ i, Close (p.map (g i)) q δ) →
    Close ((each n fun _ => p).map fun v i => g i (v i)) (each n fun _ => q) (n * δ)
  | 0, g, _ => fun f => by
    have : ((each 0 fun _ => p).map fun v i => g i (v i)) = each 0 fun _ => q :=
      (PMF.pure_map ..).trans (congrArg PMF.pure (Subsingleton.elim ..))
    rw [this, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  | n + 1, g, h => by
    have step := close_bind (h 0) (fun b => close_map (close_each pos n (fun i => g i.succ) fun i => h i.succ) (Fin.cons (α := fun _ => β) b))
      (by positivity)
    have e : ((each (n + 1) fun _ => p).map fun v i => g i (v i)) = (p.map (g 0)).bind fun b =>
        ((each n fun _ => p).map fun v i => g i.succ (v i)).map (Fin.cons (α := fun _ => β) b) := by
      have cons : each (n + 1) (fun _ => p) = p.bind fun a => (each n fun _ => p).bind fun v => PMF.pure (Fin.cons (α := fun _ => α) a v) := rfl
      rw [cons, PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun a => ?_)
      rw [Function.comp_apply, PMF.map_comp, PMF.map_bind]
      refine congrArg _ (funext fun v => (PMF.pure_map ..).trans (congrArg PMF.pure (funext fun i => ?_)))
      cases i using Fin.cases <;> rfl
    rw [e]
    exact close_le step (by push_cast; linarith)
variable {L : ℕ}
/-- The streams of a family of blocks. -/
def flows {n : ℕ} (B : Fin n → Block L) (k : ℕ) : Stream := if h : k < n then ext (B ⟨k, h⟩) else 0
theorem close_one [Fintype α] [Nonempty α] {g : Stream → α} {δ} (h : Close ((unif (Block L)).map fun v => g (ext v)) (unif α) δ) :
    Close ((unif (Fin 1 → Block L)).map fun B => g (flows B 0)) (unif α) δ := by
  rwa [← unif_map_equiv (Equiv.funUnique (Fin 1) (Block L)), PMF.map_comp] at h
theorem close_two [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {g : Stream → α} {g' : Stream → β} {δ} (pos : 0 ≤ δ)
    (h : Close ((unif (Block L)).map fun v => g (ext v)) (unif α) δ) (h' : Close ((unif (Block L)).map fun v => g' (ext v)) (unif β) δ) :
    Close ((unif (Fin 2 → Block L)).map fun B => (g (flows B 0), g' (flows B 1))) (unif (α × β)) (δ + δ) := by
  have := close_bind h (fun a => close_map h' (a, ·)) pos
  rw [← unif_prod, PMF.bind_map] at this
  have e : (unif (Fin 2 → Block L)).map (fun B => (g (flows B 0), g' (flows B 1))) =
      (unif (Block L × Block L)).map fun y => (g (ext y.1), g' (ext y.2)) := by
    rw [← unif_map_equiv (piFinTwoEquiv fun _ => Block L), PMF.map_comp]; rfl
  rw [e, unif_prod, PMF.map_bind]
  simpa only [PMF.map_comp, Function.comp_def] using this
theorem close_unif {p : PMF α} {i i' : Fintype α} {n : Nonempty α} {δ δ'} (h : Close p (@unif α i n) δ) (le : δ ≤ δ') :
    Close p (@unif α i' n) δ' := by
  rw [Subsingleton.elim i' i]; exact close_le h le
theorem fair_residue : Fair 2 769 (171 / 65536) fun x => if x < 85 * 769 then some (x % 769) else none := fun ψ => by
  rw [sum_number 2 fun x => ψ (if x < 85 * 769 then some (x % 769) else none), show 256 ^ 2 = 769 * 85 + 171 from rfl, sum_range_add,
    sum_congr rfl fun y u => by rw [if_pos (by have := mem_range.1 u; omega)], sum_mod 769 (fun y => ψ (some y)) 85,
    sum_congr (s₁ := range 171) rfl fun y u => by rw [if_neg (by omega)]]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast; ring
theorem residues_close (hL : 2 ^ 25 ≤ L) : Close ((unif (Block L)).map fun v (i : Fin 512) =>
    (((draws 2 (fun x => if x < 85 * 769 then some (x % 769) else none) (ext v) 512 0).getD i 0 : ℕ) : ZP)) (unif (Fin 512 → ZP))
    (1 / 2 ^ 373) := fun f => by
  have one (y) : 0 ≤ (f y true).toReal ∧ (f y true).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
  have h := Kmac.law (L := L) fair_residue (by decide) (by norm_num) (by norm_num) 512 0
    (fun l => (f (fun i => (l.getD i 0 : ℕ)) true).toReal) (fun _ => one _) (by omega)
  rw [U_eq (m := 769) 512 fun y => (f y true).toReal] at h
  rw [PMF.bind_map, bind_unif, bind_unif, ← Nat.card_eq_fintype_card (α := Fin 512 → ZP), Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fun]
  simp only [Fintype.card_fin, Function.comp_apply]
  push_cast
  refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
  unfold Kmac.mean; congr
set_option maxRecDepth 100000 in
/-- On uniform blocks, one for each label or place, each answer lies within 2 ^ (-360) of the model's law. -/
theorem even (σ : Reading) (hL : 2 ^ 25 ≤ L) (z : Oracle) : Close (law σ (L := L) z) (Oracle.dist z) (1 / 2 ^ 360) := by
  have small : (1 : ℝ) / 2 ^ 373 + 1 / 2 ^ 373 ≤ 1 / 2 ^ 360 := by norm_num
  have small' : (1 : ℝ) / 2 ^ 373 ≤ 1 / 2 ^ 360 := by norm_num
  by_cases w : width z = 0
  · refine close_le (close_of_eq ?_) small'
    simp only [law, both, read, if_pos w, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg _ (funext fun a => PMF.map_const ..)).trans (PMF.bind_pure _)
  suffices ∀ a, Close ((unif (Blocks L z)).map fun B => out σ z a (flows B)) (Oracle.dist z) (1 / 2 ^ 360) by
    have e : law σ (L := L) z = (Oracle.dist z).bind fun a => (unif (Blocks L z)).map fun B => out σ z a (flows B) := by
      simp only [law, both, read, if_neg w, PMF.map_bind, PMF.map_comp, Function.comp_def]; rfl
    intro f
    have c := close_bind (p := Oracle.dist z) (p' := Oracle.dist z) (δ := 0) (fun _ => by rw [sub_self, abs_zero]) this (by positivity) f
    rwa [PMF.bind_const, zero_add, ← e] at c
  intro a
  have fit (n : ℕ) (e : width z = n) (h : Close ((unif (Fin n → Block L)).map fun B => out σ z a (flows B)) (Oracle.dist z) (1 / 2 ^ 360)) :
      Close ((unif (Blocks L z)).map fun B => out σ z a (flows B)) (Oracle.dist z) (1 / 2 ^ 360) := by subst e; exact h
  have first (n : ℕ) (le : n ≤ 64) : Close ((unif (Block L)).map fun v => start (Kmac.ext v) n) (unif (Fin n → Fin 256)) (1 / 2 ^ 373) :=
    close_of_eq (start_law n (by omega))
  cases z with
  | H | expandA | halvesSk | halvesOk => exact (w (wide w fun _ => nofun)).elim
  | coinCommit => exact fit 2 (wide w fun _ => nofun) (close_unif (close_two (g := (start · 64)) (g' := (start · 64)) (by positivity)
      (first 64 le_rfl) (first 64 le_rfl)) small)
  | coin => exact fit 1 (wide w fun _ => nofun) (close_unif (close_one (g := (start · 64)) (first 64 le_rfl)) small')
  | blockId | gate => exact fit 1 (wide w fun _ => nofun) (close_unif (close_one (g := (start · 48)) (first 48 (by omega))) small')
  | wCommit => exact fit 2 (wide w fun _ => nofun) (close_unif (close_two (g := (start · 64)) (g' := below (2 ^ 14) (6 * 256))
      (by positivity) (first 64 le_rfl)
      (below_close (2 ^ 14) (6 * 256) 14 (size_eq (by decide) (by decide)) (by omega) (by decide +kernel))) small)
  | zMask => exact fit 1 (wide w fun _ => nofun) (close_unif (close_one (g := below (2 ^ 8 * q) (5 * 256))
      (below_close (2 ^ 8 * q) (5 * 256) 31 (size_eq (by decide) (by decide)) (by omega) (by decide +kernel))) small')
  | lockMatrix =>
    let shape : (Fin (64 * 4 * 256) → ZP) →+ LockMatrix :=
      ⟨⟨fun v r k i => v (.ofNat _ (1024 * r + 256 * k + i)), rfl⟩, fun _ _ => rfl⟩
    have onto : Function.Surjective shape := fun y =>
      ⟨fun n => y ⟨n / 1024, by omega⟩ ⟨n / 256 % 4, by omega⟩ ⟨n % 256, by omega⟩, funext fun r => funext fun k => funext fun i => by
        have := r.2; have := k.2; have := i.2
        show y ⟨(1024 * r.val + 256 * k.val + i.val) % (64 * 4 * 256) / 1024, _⟩ ⟨_ % (64 * 4 * 256) / 256 % 4, _⟩ ⟨_ % (64 * 4 * 256) % 256, _⟩ = _
        exact congr (congr (congrArg y (Fin.ext (by dsimp only; omega))) (Fin.ext (by dsimp only; omega))) (Fin.ext (by dsimp only; omega))⟩
    have h := close_map (close_map (close_one (g := below P (64 * 4 * 256)) (below_close (L := L) P (64 * 4 * 256) 10 (size_eq (by decide) (by decide)) (by omega)
      (by decide +kernel))) shape) (Equiv.subRight fun _ _ _ => 384)
    rw [map_unif_onto shape onto, unif_map_equiv, PMF.map_comp, PMF.map_comp] at h
    exact fit 1 (wide w fun _ => nofun) (close_unif h small')
  | streams =>
    let shape : (Fin (8 * 8 * 48) → Fin 512 → ZP) →+ (Fin (8 * 8 * 48 * 512) → ZP) :=
      ⟨⟨fun v n => v ⟨n / 512, by omega⟩ ⟨n % 512, by omega⟩, rfl⟩, fun _ _ => rfl⟩
    have onto : Function.Surjective shape := fun y =>
      ⟨fun k i => y ⟨512 * k + i, by omega⟩, funext fun n => congrArg y (Fin.ext (by dsimp only; omega))⟩
    have h := close_map (close_map (close_each (by positivity) (8 * 8 * 48) _ fun _ => residues_close hL) shape) σ
    rw [← unif_pi, ← unif_pi, map_unif_onto shape onto, unif_map_equiv, PMF.map_comp, PMF.map_comp] at h
    refine fit (8 * 8 * 48) rfl (close_unif (Eq.subst (motive := fun g => Close (PMF.map g _) _ _) (funext fun B => ?_) h) (by norm_num))
    refine congrArg σ (funext fun n => Eq.symm ?_)
    exact congrArg (fun s => (((draws 2 _ s 512 0).getD (n.val % 512) 0 : ℕ) : ZP)) (dif_pos (show n.val / 512 < 8 * 8 * 48 by omega))
theorem step : Step := fun σ L A n hL asks => by
  refine ⟨?_, plain_calls _ 1 (fun _ _ => by simp) n n asks (by omega)⟩
  have two : Asks (A.via (plain L)) (2 * n) := plain_calls _ 2 (fun _ _ => by simp) n _ asks le_rfl
  have near (c) : Close (laws (law σ (L := L)) (held σ L) c) (laws Oracle.dist (held σ L) c) (1 / 2 ^ 360) := by
    cases c; exacts [even σ hL _, close_le (close_of_eq rfl) (by norm_num)]
  have real' {p q : PMF Bool} (h : p true ≤ q true + (2 * n : ℕ) * .ofReal (1 / 2 ^ 360)) : (p true).toReal ≤ (q true).toReal + n * (1 / 2 ^ 359) := by
    have top : ((2 * n : ℕ) : ENNReal) * .ofReal (1 / 2 ^ 360) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) h).trans_eq ?_
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
    push_cast; ring
  have a := real' (lazy_close near _ _ (fun _ => none) true two)
  have b := real' (lazy_close (fun c => Turns.Whole.OnStreams.Close.symm (near c)) _ _ (fun _ => none) true two)
  rw [exact, ExpandA.Swap.lazy_aside]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem labelled {z : Oracle} (k : ℕ) (h : ∀ id, z ≠ .streams id) :
    stream (spot z k) = xof ((oracleLabels z).getD k "") (Hash.fields z) := by
  cases z <;> first | exact (h _ rfl).elim | (rw [spot, stream, xof]; exact nofun)
theorem real : Real := fun σ L O hL std z a w => by
  have same (k : ℕ) (hk : k < width z) (j) (hj : j < L) :
      (if h : k < width z then Kmac.ext (start (stream (spot z k)) L) else 0 : Stream) j = stream (spot z k) j := by
    rw [dif_pos hk, Kmac.ext, dif_pos hj]; rfl
  have e := std z
  rw [read, if_neg w]
  have zero := same 0 (Nat.pos_of_ne_zero w)
  cases z with
  | H | expandA | halvesSk | halvesOk => exact (w (wide w fun _ => nofun)).elim
  | coinCommit =>
    have one := same 1 (by rw [wide w fun _ => nofun]; exact Nat.one_lt_two)
    refine (congrArg₂ Prod.mk (start_congr 64 zero (by omega)) (start_congr 64 one (by omega))).trans ?_
    rw [labelled, labelled]; exacts [e.symm, nofun, nofun]
  | coin => exact (start_congr 64 zero (by omega)).trans (by rw [labelled]; exacts [e.symm, nofun])
  | blockId | gate => exact (start_congr 48 zero (by omega)).trans (by rw [labelled]; exacts [e.symm, nofun])
  | wCommit =>
    have one := same 1 (by rw [wide w fun _ => nofun]; exact Nat.one_lt_two)
    refine (congrArg₂ Prod.mk (start_congr 64 zero (by omega)) (below_congr (2 ^ 14) (6 * 256) 2 one (by decide) (by omega))).trans ?_
    rw [labelled, labelled]; exacts [e.symm, nofun, nofun]
  | zMask =>
    refine (below_congr (2 ^ 8 * q) (5 * 256) 4 zero (by decide) (by omega)).trans ?_
    rw [labelled]; exacts [e.symm, nofun]
  | lockMatrix =>
    refine Eq.trans ?_ e.symm
    simp only [out, below_congr P (64 * 4 * 256) 2 zero (by decide) (by omega)]
    rw [labelled]; exacts [rfl, nofun]
  | streams id =>
    refine Eq.trans (congrArg σ (funext fun n => ?_)) e.symm
    rw [draws_congr _ _ _ _ 512 0 fun j hj => same (n / 512) (show _ < 8 * 8 * 48 by omega) j (by omega), spot, stream, Hash.residues]
end Refine.Graupel.Raw
