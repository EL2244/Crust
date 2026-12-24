import Refine.NunatakCores.Proof.Model
import NunatakCores.Lift.Main
import NunatakCores.Plain.Lift.Main
/-! # The rows are profiles of the games

For each row, engines that add along its chain give a profile of `NunatakCores.Statement.Attempt` that is in bounds, with the ranges
that the code tests on each line. -/
noncomputable section
namespace Refine.NunatakCores.Modelled
open Aeneas Aeneas.Std Rust nunatak_cores Refine.NunatakCores.Proof
open _root_.MoulinCores (Engine)
open _root_.NunatakCores.Lift (onto place least)

/-- The engines for nonces and for blocks add along the chain of the row. -/
structure Reads (p : profile.Profile) (e e' : Engine) : Prop where
  nonce : ReadsAs e (chain p) ∧ e.f = p.f.val ∧ e.b = p.nonce_digits.val ∧ e.cuts.sum = 0
  block : ReadsAs e' (chain p) ∧ e'.f = p.f.val ∧ e'.b = p.block_digits.val ∧ e'.cuts.sum = p.middle.val
def Fits : Prop := ∀ p, Row p → p.form = .Coarse → ∀ e e', Reads p e e' → ∀ slot,
  let P := onto e e' p.cell_bits.val (p.middle.val + 4) p.stages.val slot
  e.Ok 4 4 ∧ e'.Ok P.r P.r₂ ∧ P.Ok ∧ (∀ i, ((P.below i, P.above i) : ℤ × ℤ) = (onLine p (e.seat (place i)).2).nonce) ∧
    ∀ i, ((P.below' i, P.above' i) : ℤ × ℤ) = (onLine p (e'.seat i).2).block

/-- The widths of a row of the exact form, with the centres of the lines of its places. -/
def widths (p : profile.Profile) (e e' : Engine) (admits : _root_.NunatakCores.Chal → Prop) : _root_.NunatakCores.Plain.Widths :=
  ⟨T p, width p 0, width p 1, width p 2, width p 3, fun i => (onLine p (e.seat (place i)).2).centres.1, fun i => (onLine p (e'.seat i).2).centres.2, admits⟩
def FitsExact : Prop := ∀ p, Row p → p.form = .Exact → ∀ e e', Reads p e e' → ∀ slot admits,
  let P := _root_.NunatakCores.Plain.Lift.onto e e' p.middle.val p.stages.val slot; let w := widths p e e' admits
  _root_.NunatakCores.Plain.Ok P w ∧ 9 ∣ w.W * w.I ∧ 9 ∣ w.W' * w.I' ∧ (∀ i, ((P.below i, P.above i) : ℤ × ℤ) = (onLine p (e.seat (place i)).2).nonce) ∧
    ∀ i, ((P.below' i, P.above' i) : ℤ × ℤ) = (onLine p (e'.seat i).2).block

theorem line_lt {p e} (re : ReadsAs e (chain p)) (l : Fin e.lines) : l.val < lines p := by
  have := congrArg List.length re.2.2
  have := l.2
  simp [lines] at *; omega
/-- The ranges of an engine on the chain of a row, at the digits of a nonce or of a block. -/
theorem ranges_eq {p e} (h : Row p) (re : ReadsAs e (chain p)) (f : e.f = p.f.val) (b : e.b = p.nonce_digits.val ∨ e.b = p.block_digits.val) (l : Fin e.lines) :
    let κ := (chain p).kappas l e.b
    (e.below l : ℤ) = κ.1 + 16 ∧ (least e l : ℤ) = κ.1 ∧ (e.above l : ℤ) = κ.2 ∧ κ.1 + κ.2 ≤ 8000 := by
  have a := ((modelled_holds p (.inl h) e re f).2 l).2.2 (b.imp_left fun b => ⟨h, b⟩)
  have n : 0 ≤ ((chain p).kappas l e.b).1 ∧ ((chain p).kappas l e.b).1 + ((chain p).kappas l e.b).2 ≤ 8000 := by
    have hl := line_lt re l
    obtain ⟨u, v, -⟩ := const_eq p
    rw [lines, h.chain_eq] at hl
    have := (by decide +kernel : ∀ x ∈ allRows, ∀ a : Bool, ∀ r < (chainOf x.2.2.1 (1 < x.2.1) a).lines.length, ∀ i < 2,
      let c := chainOf x.2.2.1 (1 < x.2.1) a; let y := kap (plusOf c r) (minusOf c r) (c.lost r) x.2.2.2[i]!; 0 ≤ y.1 ∧ y.1 + y.2 ≤ 8000) _ h.mem _ l hl
    rw [kappas_eq, h.chain_eq]
    rcases b with b | b <;> rw [b]
    exacts [u ▸ this 0 (by omega), v ▸ this 1 (by omega)]
  refine ⟨a.1, ?_, a.2, n.2⟩
  have := a.1
  unfold Engine.below at this; unfold least; omega
theorem fitsExact : FitsExact := by
  intro p h x e e' ⟨⟨re, f, b, cuts⟩, re', f', b', cuts'⟩ slot admits P w
  have eq := ranges_eq h re f (.inl b)
  have eq' := ranges_eq h re' f' (.inr b')
  have d := h.digits
  have ok {e : Engine} (re : ReadsAs e (chain p)) (f : e.f = p.f.val) (b : e.b = p.nonce_digits.val ∨ e.b = p.block_digits.val) :
      Engine.Ok { e with cuts := [] } 4 4 := ⟨by simp; omega, (modelled_holds p (.inl h) e re f).1, fun l => by
    have := ranges_eq h re f b l
    show e.below l ≤ _ ∧ e.above l ≤ _
    simp only [Common.q]; omega⟩
  have num := (by decide : ∀ x ∈ allRows, x.1 = false → let W (i : ℕ) := x.2.2.2[i + 4]!
    (1 ≤ W 0 ∧ 1 ≤ W 1 ∧ 1 ≤ W 2 ∧ 1 ≤ W 3) ∧ 9 ∣ W 0 * W 1 ∧ 9 ∣ W 2 * W 3 ∧
      188 ≤ 16 * (((x.2.2.1 + 1 : ℕ) : ℤ) * (W 2 - 1) + W 2 * (W 3 - 1)) + 15 * (x.2.2.1 + 1 : ℕ)) _ h.mem (isCoarse_false.2 x)
  simp only [(const_eq p).2.2.2.2] at num
  have nc : p.form ≠ .Coarse := by simp [x]
  refine ⟨(_root_.NunatakCores.Plain.Lift.Main.fits e e' _ _ slot w ⟨by omega, (ok re f (.inl b)).rank, (ok re f (.inl b)).short⟩
    ⟨ok re' f' (.inr b'), by omega, cuts'⟩ ⟨Nat.le_add_left .., num.1⟩ num.2.2.2).1, num.2.1, num.2.2.1, fun i => ?_, fun i => ?_⟩
  · rw [onLine, if_neg nc, ← b]; exact Prod.ext (eq _).2.1 (eq _).2.2.1
  · rw [onLine, if_neg nc, ← b']; exact Prod.ext (eq' _).2.1 (eq' _).2.2.1
theorem fits : Fits := by
  intro p h x e e' ⟨⟨re, f, b, cuts⟩, re', f', b', cuts'⟩ slot P
  obtain ⟨ok', eq'⟩ := coarseOk_holds p h x e' re' f' b' cuts'
  have eq := ranges_eq h re f (.inl b)
  have d := h.digits
  have ok : e.Ok 4 4 := ⟨by omega, (modelled_holds p (.inl h) e re f).1, fun l => by have := eq l; simp only [Common.q]; omega⟩
  refine ⟨ok, ok', (_root_.NunatakCores.Lift.Main.fits e e' _ _ _ slot ok ok').1 (fun l => by have := eq l; omega) fun l => ?_,
    fun i => by rw [onLine, if_pos x, ← b]; exact Prod.ext (eq _).2.1 (eq _).2.2.1, fun i => Prod.ext (eq' _).1 (eq' _).2⟩
  have := ranges_eq h re' f' (.inr b') l
  simp only [Common.q]; omega

/-- Nine of 17 in the coarse form, with three blocks. -/
def nine : profile.Profile := ⟨.Coarse, 17#usize, 8#usize, 3#usize, 20#usize, 18#usize, 5#usize, 11#usize,
  Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize], 1#usize, 0#usize, false⟩
def engine (b groups : ℕ) (seat : Fin (6 * 256) ↪ Fin groups × Fin 4) (cuts : List ℕ) : Engine :=
  ⟨8, b, 17, 4, groups, (chainOf 8 false false).inner.map (·.map term), fun l => ((chainOf 8 false false).lines[l.val]!).map term, seat, cuts⟩
/-- Place `l` of an item is line `l / n_g` of group `l mod n_g`. -/
def nonceSeat : Fin (6 * 256) ↪ Fin 576 × Fin 4 :=
  ⟨fun i => if h : i.val < 1280 then (⟨i % 320, by omega⟩, ⟨i / 320, by omega⟩) else (⟨i - 960, by omega⟩, 0), fun i j e => by
    dsimp only at e
    split_ifs at e <;> simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at e ⊢ <;> omega⟩
def blockSeat : Fin (6 * 256) ↪ Fin 384 × Fin 4 :=
  ⟨fun i => (⟨i / 512 * 128 + i % 128, by omega⟩, ⟨i % 512 / 128, by omega⟩), fun i j e => by simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢; omega⟩
/-- **The premises can be met** at nine of 17, with the places in the groups and lines of the specification. -/
theorem met : Row nine ∧ nine.form = .Coarse ∧ ∃ e e', Reads nine e e' ∧ (∀ i, onLine nine (e.seat (place i)).2 = atNonce nine i) ∧
    (∀ i, onLine nine (e'.seat i).2 = atCore nine i) ∧ ∀ i j, (e'.seat i).1 = (e'.seat j).1 → i.val / 512 = j.val / 512 := by
  have c : chain nine = chainOf 8 false false := by simp [chain, nine]
  have l : lines nine = 4 := by rw [lines, c]; rfl
  have k : block nine = 512 := by simp [block, nine]
  refine ⟨⟨by simp [nine, table, constants, nats], by simp [nine]; decide, by simp [nine], by simp [nine], by simp [nine]⟩, rfl,
    engine 20 576 nonceSeat [], engine 18 384 blockSeat [2, 2, 1], ⟨⟨by rw [c]; exact ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      by rw [c]; exact ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun i => ?_, fun i => ?_, fun i j e => ?_⟩
  · have : (nonceSeat (place i)).2.val = i / 320 := by
      have one (j : Fin (6 * 256)) (h : j.val < 1280) : (nonceSeat j).2.val = j / 320 := by
        show (nonceSeat.toFun j).2.val = _
        simp only [nonceSeat, dif_pos h]
      exact one _ i.2
    rw [atNonce, groups, l]; exact congrArg (onLine nine) this
  · rw [atCore, groups, l, k]; exact congrArg (onLine nine) (show (blockSeat i).2.val = _ from rfl)
  · have : i.val / 512 * 128 + i % 128 = j / 512 * 128 + j % 128 := congrArg Fin.val e
    omega
/-- The same row in the exact form. -/
def nineExact : profile.Profile := { nine with
  form := .Exact, block_digits := 16#usize, middle := 14#usize, cell_bits := 0#usize, masks := Array.make 4#usize [72#usize, 4#usize, 9#usize, 2#usize] }
theorem met_exact : Row nineExact ∧ nineExact.form = .Exact ∧ ∃ e e', Reads nineExact e e' := by
  have c : chain nineExact = chainOf 8 false false := by simp [chain, nineExact, nine]
  exact ⟨⟨by simp [nineExact, nine, table, constants, nats], by simp [nineExact, nine]; decide, by simp [nineExact, nine], by simp [nineExact, nine],
    by simp [nineExact, nine]⟩, rfl, engine 20 576 nonceSeat [], engine 16 384 blockSeat [2, 2, 2, 2, 2, 2, 2],
    ⟨by rw [c]; exact ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, by rw [c]; exact ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
end Refine.NunatakCores.Modelled
