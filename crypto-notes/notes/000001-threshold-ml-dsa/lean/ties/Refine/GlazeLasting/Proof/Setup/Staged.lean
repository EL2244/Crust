import Refine.GlazeLasting.Proof.Setup.Keep
import Refine.GlazeLasting.Proof.Setup.HandOver
import Refine.GlazeLasting.Proof.Setup.Boxed
import Refine.MoulinUnaided.Proof.Program.Follow
/-! # The program of a set-up follows its plan -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Refine.MoulinUnaided.Prog.Pl
open Refine.MoulinUnaided.Wire (Box Holding Seat Wide)
variable {a : Ask} {o y : List Fp} {R : Prog.Run} {p : program.Program} {s : glaze_lasting.setup.shape.Shape}

theorem bang (l : List Fp) (i : ℕ) : l.getD i 0 = l[i]! := by rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
theorem flat_len {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) fun x _ => h x]; simp
theorem triangle_length : triangle.length = 528 := upto_all ▸ (upto_length ..).trans place_end
theorem opens_length : (a.opens o).length = 143360 + 3 * 8203 := by
  rw [Ask.opens, List.length_append, List.length_append, flat_len (n := 256) fun x => by simp only [List.length_map, List.length_range], triangle_length]
  simp only [List.length_map, List.length_range]
theorem of_triangle {x : ℕ × ℕ} (h : x ∈ triangle) : x.1 ≤ x.2 ∧ x.2 < 32 := by have := mem_upto (upto_all ▸ h); omega
theorem Opened.mono {m p'} (h : Opened a o R p m) (l : Later R p p') (e : Prog.opens R p' = Prog.opens R p) : Opened a o R p' m :=
  ⟨l.layout ▸ h.layout, e.trans h.opens, h.sk.mono l, h.len, fun x hx => (h.squares x hx).mono l, h.row⟩

variable [glaze_lasting.Ext]
theorem keep_call (hs : ShapeIs s a) {m} (g : Good R p) (h : Opened a o R p m) (idle : p.waiting.val = []) (all : p.values.val.length = 16384 + (143360 + 3 * 8203))
    (hy : ∀ i < 143360 + 3 * 8203, R.vals (16384 + i) = y[i]!) {least : Bool} (one : R.σ (oneOf a) = least.toNat) :
    m.keep s p ⦃ k => KeptIs a least k (a.kept o (fun f => val a f R.σ) y) ⦄ := by
  have fit := hs.2.2.2; obtain ⟨c1, c2, c3, c4, c5⟩ := sizes fit
  have big := usize_big; have few := fit.2.2.2
  have slot {w} (hw : w < oneOf a) : val a (a.slot w) R.σ = R.σ w := by rw [val_slot fit hw]; rfl
  have sq {x : ℕ × ℕ} (hx : x.1 ≤ x.2 ∧ x.2 < 32) {i} (hi : i < 256) : squared a R.vals x i R.σ = val a (a.square y x.1 x.2 i) R.σ := by
    have := place_le x.1 (by omega) x.2 hx.2 hx.1
    have lt : 4 ≤ cover x.1 x.2 i / 16384 ∧ cover x.1 x.2 i / 16384 < 14 := by unfold cover source; omega
    rw [squared, Ask.square, hy _ (by omega), map_add, map_add, map_smul, map_smul, val_unit, val_slot fit (by omega), val_slot fit (joins fit rfl (mem_square lt.1 lt.2)).2]
  unfold glaze_lasting.setup.program.Made.keep
  rw [hs.1]
  refine spec_bind (rank_spec _) fun k hk => spec_bind dealt_spec fun _ _ => ?_
  replace hk : k.val = 32 := by rw [hk, late_eq]; rfl
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (shares_of_spec g h.sk fun _ _ => rdy_of_none idle _) fun x hx => ?_
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by rw [Rust.deref_val, hx.1]; show 0 + _ ≤ _; omega)) fun v hv => ?_
  refine spec_bind (diagonal_spec g idle h.len h.squares hk rfl) fun d hd => ?_
  refine spec_bind (triangle_parts g idle h.len h.squares hk hd (v0 := v) (by rw [hv, Rust.deref_val]; exact holding_of hx) (by rw [List.length_map, List.length_range])) fun v' hv' => ?_
  unfold glaze_lasting.setup.program.Made.keep_loop2
  refine spec_bind (range_loop _ a.N (fun j (z : alloc.vec.Vec (alloc.vec.Vec U64)) => List.Forall₂ (Holding ·.val ·) z.val ((List.range j).map fun h => (a.handOver h).map R.σ))
    (fun z => List.Forall₂ (Holding ·.val ·) z.val ((List.range a.N).map fun h => (a.handOver h).map R.σ)) _ _ hs.2.2.1 (by simp) .nil ?_ ?_) fun z hz => ?_
  · rintro j it it' z hj e hz
    have len : z.val.length = j.val := by simpa using hz.length_eq
    simp only [glaze_lasting.setup.program.Made.keep_loop2.body, e, bind_tc_ok]
    refine spec_bind (handed_call (s := ⟨_, _, _⟩) ⟨rfl, hs.2⟩ g h.layout j hj) fun w hw => spec_bind (push_is _ _ (by omega)) fun z' hz' => spec.ret ⟨_, rfl, ?_⟩
    rw [hz', List.range_succ, List.map_append]
    exact List.rel_append hz (.cons hw .nil)
  · rintro it z e hz
    simp only [glaze_lasting.setup.program.Made.keep_loop2.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hz⟩
  obtain ⟨S, e, row, carried, ll, links⟩ := h.row
  refine spec_bind (vec_at _ (by simp [e])) fun S' hS => ?_
  obtain rfl : S = S' := by rw [hS, e]; rfl
  refine spec_bind (row_keep row g h.layout three carried ll links (by omega) (least := least) (by rw [oneAt, h.layout.cts_eq, h.layout.pairs_len]; exact one)
    (X := (a.kept o (fun f => val a f R.σ) y).row) (fun r l => ?_) (fun r k => slot (by omega)) (fun r k => ?_) fun r k l => ?_) fun r hr => spec.ret ⟨?_, ?_, hr, ?_, ?_⟩
  · simp only [Ask.kept, LinearEquiv.apply_symm_apply]; exact slot (by omega)
  · simp only [Ask.kept]
    split_ifs with c
    · exact (hy _ (by omega)).symm
    · rfl
  · simp only [Ask.kept, LinearEquiv.apply_symm_apply]
    rw [row_product l.2 (by omega), slot (by omega), slot (by omega)]
    split_ifs with c
    · rfl
    · rw [← hy _ (by omega)]; simp only [add_assoc]
  · simp only [Ask.kept]
    refine (congrArg (fun z => Holding v'.val ((List.range 8192).map (fun i => val a (a.sk o i) R.σ) ++ z)) ?_).mp hv'
    refine List.flatMap_congr fun x hx => congrArg Ring.unslot (List.map_congr_left fun i hi => ?_)
    have hx := of_triangle hx; have hi := List.mem_range.1 hi
    simp only [sq hx hi, sq (x := (x.1, x.1)) ⟨le_rfl, by omega⟩ hi, sq (x := (x.2, x.2)) ⟨le_rfl, hx.2⟩ hi]
  · rw [Ask.kept, List.length_append, flat_len (n := 256) fun x => by simp only [Ring.unslot, Ring.each, List.length_map, List.length_range], triangle_length]
    simp only [List.length_map, List.length_range]
  · refine cast (congrArg _ (List.map_congr_left fun j hj => List.map_congr_left fun w hw => (slot (handOver_lt fit (List.mem_range.1 hj) w hw)).symm)) hz
  · rw [Ask.kept, List.map_map]
    exact List.map_congr_left fun j _ => by rw [Function.comp, List.length_map, handOver_length]

variable {E ε ω : Type} {I : engine.Engine E} {En : Wire.Engine ε ω} {σ : Seat} {L : layout.Layout} (B : Box I L En σ) (fit : a.Fits)
  (hL : LayoutIs L a.ciphertexts a.pairs a.shown)
include hL
theorem small : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728 := by rw [hL.cts_eq, hL.pairs_len]; exact hL.small
theorem box_sizes : B.nf = 16384 * a.ciphertexts ∧ B.np = 16384 * a.pairs.length := by
  obtain ⟨x, ⟨a, b⟩, c, d⟩ := Runs.same B.products (products_spec (small hL))
  rw [hL.cts_eq, hL.pairs_len] at *
  omega
theorem started (ha : L.attempts.val = 8) (V) {v : alloc.vec.Vec U64} {x : List Fp} (hv : Holding v.val x) (len : x.length = B.nf) (least : Bool) :
    program.Program.new L v least ⦃ p => Prog.Fresh ⟨V, fun w => if w < 16384 * a.ciphertexts then x.getD w 0 else if w = oneOf a then least.toNat else 0⟩ p ∧
      p.layout = L ∧ p.holds_shares = true ∧ size p = oneOf a + 1 ⦄ := by
  have f := words_iff.1 hv
  rw [len, (box_sizes B hL).1, ← hL.cts_eq] at f
  refine spec_mono (MoulinUnaided.Prog.new_spec (small hL) (by omega) V f least) fun p ⟨b, l, o, z⟩ => ?_
  have one : oneAt p = oneOf a := by rw [oneAt, l, hL.cts_eq, hL.pairs_len]; rfl
  exact ⟨by rwa [one, hL.cts_eq] at b, l, o, one ▸ z⟩
include fit B in
theorem shown_length : En.shown.length = 16384 := by
  obtain ⟨nf, np⟩ := box_sizes B hL
  obtain ⟨c1, c2, c3, c4, c5⟩ := sizes fit
  obtain ⟨-, -, -, chain, lt, -⟩ := B.places
  have both {x : ℕ} (hi : x < B.np) : x ∈ En.shown ↔ x ∈ List.range' (16384 * 3) 16384 := by
    let i : Usize := .ofNatCore (B.nf + x) (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)
    obtain ⟨b, h1, h2⟩ := Runs.same (B.shown i (show B.nf ≤ B.nf + x by omega) (show B.nf + x < B.nf + B.np by omega))
      (shown_spec hL (a := i) ⟨show _ ≤ B.nf + x by omega, show B.nf + x < _ by omega⟩)
    have := h1.symm.trans h2
    rw [show i.val = B.nf + x from rfl, Nat.add_sub_cancel_left, Ask.shown, List.mem_range'_1] at this
    rw [this, List.mem_range'_1]; omega
  refine ((List.perm_ext_iff_of_nodup (List.isChain_iff_pairwise.1 chain).nodup (List.nodup_range' ..)).2
    fun x => ⟨fun h => (both (lt x h)).1 h, fun h => (both (by have := List.mem_range'_1.1 h; omega)).2 h⟩).length_eq.trans List.length_range'
attribute [local irreducible] Ask.opens Ask.kept Ask.shown val
omit [glaze_lasting.Ext] hL in
theorem staged : Staged := by
  intro _ w s a L hs e E ε ω I En σ read B W
  obtain ⟨hL, tosses, ha⟩ := layout_is hs e
  have fit := hs.2.2.2; obtain ⟨c1, c2, c3, c4, c5⟩ := sizes fit
  obtain ⟨nf, np⟩ := box_sizes B hL
  have ls : a.shown.length = 16384 := by rw [Ask.shown, List.length_range']
  refine ⟨⟨(spec_imp_exists (public_spec (small hL) 0)).imp fun _ a => a.1, fun v x least hv len =>
    (spec_imp_exists (started B hL ha 0 hv len least)).imp fun _ a => a.1⟩, tosses, fun p x x' least y z o ⟨v, hv, b⟩ ⟨hz, len, l1, l2, hy⟩ => ?_⟩
  rw [shown_length B fit hL] at len
  let Fit (l : List Fp) (V : ℕ → Fp) : Prop := ∀ i < l.length, V i = l[i]!
  have own (l : List Fp) : Fit l (l[·]!) := fun _ _ => rfl
  refine spec_mono (spec_all (Q := fun V q => Begun a ⟨V, shares a x x' least⟩ q) (own o) fun V hV => ?_) fun q hq => ?_
  · obtain ⟨f, l, hh, sz⟩ := (spec_ok _).1 (b ▸ started B hL ha V hv l1 least)
    have one : oneAt p = oneOf a := by rw [oneAt, l, hL.cts_eq, hL.pairs_len]; rfl
    refine spec_mono (take_products_spec f (l ▸ hL) (σ' := shares a x x' least) (fun u hu => ?_) ?_
      ((len.trans ls.symm) ▸ (words_iff.1 hz).congr fun i hi => (bang ..).trans (hV i hi).symm) (by unfold Prog.Room; omega))
      fun q ⟨g, lt, op, vl, _, u, sz'⟩ => ⟨g, (lt.layout.trans l) ▸ hL, op, vl.trans ls, u, by omega⟩
    · rcases hu with hu | rfl
      · simp only [shares]; rw [if_pos (by omega), if_pos hu, List.getD_append _ _ _ _ (by omega)]
      · simp only [shares, one]; rw [if_neg (lt_irrefl _), if_neg (show ¬ oneOf a < 16384 * a.ciphertexts by omega)]
    · rw [if_pos hh, ← np, ← l2]
      refine (words_iff.1 hy).congr fun i hi => ?_
      rw [shares, if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), l1, nf, Nat.add_sub_cancel_left]
  refine spec_mono (spec_all (own o) fun V hV => open_call hs (hq V hV) fun i hi => hV i (by omega)) fun r hr => ?_
  have q0 := hq _ (own o)
  unfold Ask.plan
  by_cases sq : ∀ i < 16384, Sq o[i]!
  swap
  · rw [(hr _ (own o)).2 sq, need, if_neg (show ¬ ∀ i < 16384, IsSquare o[i]! ∧ o[i]! ≠ 0 from sq)]; rfl
  obtain ⟨m, e0, g0, v0, o0⟩ := (hr _ (own o)).1 sq
  have at' (V) (hV : Fit o V) : Good ⟨V, shares a x x' least⟩ r.2 ∧ Opened a o ⟨V, shares a x x' least⟩ r.2 m := by
    obtain ⟨m', e1, g1, -, o1⟩ := (hr V hV).1 sq
    obtain rfl : m = m' := by rw [e0] at e1; cases e1; rfl
    exact ⟨g1, o1⟩
  have vl : r.2.values.val.length = 16384 := by rw [v0, q0.values]
  have count : r.2.count.val = 16384 + (143360 + 3 * 8203) := by
    rw [← g0.toFormed.opens_length, o0.opens, List.length_append, List.length_map, List.length_map, ls, opens_length]
  rw [e0, need, if_pos (show ∀ i < 16384, IsSquare o[i]! ∧ o[i]! ≠ 0 from sq), show (Holder.party (fun v => if a.Inside v then (x ++ x').getD (a.placeOf v) 0 else 0) least).share =
    fun f => val a f (shares a x x' least) from funext (share_eq x x' least)]
  refine ⟨by rw [List.length_map, opens_length], spec_mono (pending_spec g0) fun u hu => ?_, fun u t hu lt => ?_⟩
  · rw [o0.opens, vl, List.drop_left' (by rw [List.length_map, ls]), List.map_map, Function.comp_def] at hu; exact hu
  have split : Fit o ((o ++ t)[·]!) ∧ ∀ i, (o ++ t)[16384 + i]! = t[i]! :=
    ⟨fun i hi => List.getElem!_append_left _ _ _ hi, fun i => by rw [List.getElem!_append_right _ _ _ (by omega), len, Nat.add_sub_cancel_left]⟩
  obtain ⟨g1, o1⟩ := at' _ split.1
  refine spec_mono (receive_spec g1 (n := 143360 + 3 * 8203) (by omega) (lt ▸ (words_iff.1 hu).congr fun i _ => by rw [vl, bang]; exact (split.2 i).symm))
    fun p' ⟨g2, l2, op, c2, v2, idle, _⟩ => ?_
  have o2 := o1.mono l2 op
  have both : (a.shown.map a.slot ++ a.opens o).length = (o ++ t).length := by simp only [List.length_append, List.length_map, ls, opens_length, len, lt]
  refine ⟨W _ _ (weighs w g2.toFormed (by rw [oneAt, o2.layout.cts_eq, o2.layout.pairs_len]; rfl) (v2.trans (congrArg _ c2.symm)) ?_ fun i => ?_),
    keep_call hs g2 o2 idle (v2.trans count) (fun i _ => split.2 i) (by simp [shares])⟩
  · rw [o2.opens, show (fun f : Moulin.Engine.Form × Fp => val a f.1) = val a ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip both.le, List.map_append, List.map_map]
    exact congrArg (· ++ _) (List.map_congr_left fun u hu => (val_slot fit (by rw [Ask.shown, List.mem_range'_1] at hu; omega)).symm)
  · have lt : i.val < (o ++ t).length := i.2.trans_le (List.length_zip.trans_le (min_le_right _ _))
    exact (getElem!_pos (o ++ t) i.val lt).trans (by simp only [Fin.getElem_fin, List.getElem_zip])
end Refine.GlazeLasting.Setup.Prg
