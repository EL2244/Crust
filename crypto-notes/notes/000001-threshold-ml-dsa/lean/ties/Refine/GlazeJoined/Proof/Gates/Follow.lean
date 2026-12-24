import Refine.GlazeJoined.Proof.Gates.Heard
/-! # The code follows the model's program

Replies come one round at a time, while a run fixes them all. So the state of the code is followed under every run that begins with the
replies so far. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh
open Refine.MoulinUnaided.Wire (Walks Box Seat Holding)
variable {r : Request} {s : ℕ}
attribute [local irreducible] shownSlots

variable [X : glaze_joined.Ext] {q : Fin 192 → Moulin.Engine.Cell → Fp}
variable {ω : Type} {read : List (Form × Fp) → ω} {mine : Mine} {L : layout.Layout} {K : gates.Gates → program.Program → Left ω → Prop}
theorem follows (fit : Fits r) (hn : r.n ≤ 23) (hK : ∀ g p (y : List Fp) q t seen, p.layout = L → y.length = (shownSlots r).length + (order r).length →
      (∀ V, Fit y V → St r ⟨V, shares r mine⟩ p (order r) (order r).length (cost r.R + 2 ^ 18) ∧ Core r g ∧
        Lanes r ⟨V, shares r mine⟩ p g.e (·.E r.n r.far r.w) ∧ Rdys p g.e ∧ squares r V = q ∧ told r V = t ∧
        seen = (ones r ++ (order r).map (masked r V)).zip y) → ∀ x, walk r read (holder r mine) q [] t seen = .done (.ok x) → K g p x) :
    ∀ m s (y : List Fp) t seen g p, s + m = r.R → y.length = (shownSlots r).length + (before r s).length →
      (∀ V, Fit y V → St r ⟨V, shares r mine⟩ p (before r s) (before r s).length (cost s) ∧ Inv r ⟨V, shares r mine⟩ p s g ∧
        Heard r s y q t seen V ∧ (s = 0 → Rooted r V)) → p.waiting.val = [] → p.layout = L →
      Walks gates.Gates.impl.stage K (walk r read (holder r mine) q ((List.range' s m).map (round r)) t seen) g p
  | 0, s, y, t, seen, g, p, hm, len, inv, idle, lay => by
    obtain rfl : s = r.R := hm
    have all := spec_all (Fit.own y) fun V hV => stage_last (R := ⟨V, shares r mine⟩) (inv V hV).1 idle (inv V hV).2.1
    rw [List.range'_zero, List.map_nil, walk, Walks]
    refine spec_mono all fun z hz => ⟨(hz _ (Fit.own y)).1, hK _ _ y q t seen ((hz _ (Fit.own y)).2.1.layout.trans lay) len (fun V hV => ?_) _ (by rw [walk])⟩
    obtain ⟨st, -, h, -⟩ := inv V hV
    obtain ⟨-, qt, c, e, rd⟩ := hz V hV
    exact ⟨st.after qt, c, e, rd, h.squares, funext fun z => ((h.told z).trans (by unfold Prog.told order; split_ifs <;> rfl)).symm, h.seen⟩
  | m + 1, s, y, t, seen, g, p, hm, len, inv, idle, lay => by
    have hs : s < r.R := by omega
    have all := spec_all (Fit.own y) fun V hV => stage_spec (R := ⟨V, shares r mine⟩) hs (inv V hV).1 idle (inv V hV).2.1
    rw [List.range'_succ, List.map_cons, walk, Walks]
    refine spec_mono all fun z hz => ?_
    have now {V} (hV : Fit y V) := (if_neg fun c : s = 0 ∧ ¬ Rooted r V => c.2 ((inv V hV).2.2.2 c.1)).mp (hz V hV)
    have few : (round r s).length ≤ 2 ^ 24 := by
      have := (before_prefix (r := r) (s := s + 1) (by omega)).length_le
      have := order_few fit
      rw [before_succ, List.length_append] at *
      omega
    obtain ⟨ok, go, -⟩ := now (Fit.own y)
    refine ⟨ok, by simpa using few, spec_mono (pending_spec go.st.good) fun u hu => ?_, fun sums x hx hl => ?_⟩
    · rw [(inv _ (Fit.own y)).2.2.1.forms fit hs]
      exact go.st.pending hu
    rw [List.length_map, List.length_map] at hl
    have recv := spec_all (Fit.own (y ++ x)) fun V hV => by
      obtain ⟨f1, f2⟩ := hV.split
      have st := (now f1).2.1.st
      exact receive_spec st.good (n := x.length) (sums := sums) (by rw [st.count, st.heard, List.length_append, hl, Nat.add_assoc])
        ⟨(words_iff.1 hx).1, fun i hi => ((words_iff.1 hx).2 i hi).congr (by rw [st.heard, ← len]; exact (f2 i hi).symm)⟩
    refine spec_mono recv fun p' hp' => ?_
    refine follows fit hn hK m (s + 1) (y ++ x) _ _ z.2.1 p' (by omega) (by rw [List.length_append, len, hl, before_succ, List.length_append, Nat.add_assoc])
      (fun V hV => ?_) (hp' _ (Fit.own _)).2.2.2.2.2.1 ((hp' _ (Fit.own _)).2.1.layout.trans (go.later.layout.trans lay))
    obtain ⟨a, l, o, -, v, -, u, sz⟩ := hp' V hV
    obtain ⟨-, go, iv⟩ := now hV.split.1
    have st := go.st
    have h := (inv V hV.split.1).2.2.1
    rw [← before_succ] at st
    refine ⟨⟨a, l.layout ▸ st.layout, o.trans st.opens, fun b hb => st.used b ?_, v.trans st.count, ?_⟩, iv.mono l, ?_, nofun⟩
    · rwa [Prog.Used, u] at hb
    · have := st.size; unfold cost at *; omega
    · rw [h.forms fit hs]
      exact h.next fit hs len hl hV

/-! ## The start -/
variable {E ε : Type} {I : engine.Engine E} {En : Wire.Engine ε ω} {seat : Seat} (B : Box I L En seat) (fit : Fits r)
  (hL : LayoutIs L (cts r) r.pairs (shownAt r))
omit X in
include fit in
theorem shown_in {a : ℕ} (h : a ∈ shownAt r) : 16384 * cts r ≤ a ∧ a < oneOf r := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨by simp only [placeOf]; omega, place_lt (shown_inside fit hx)⟩
include hL
omit X in
theorem small : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728 := by rw [hL.cts_eq, hL.pairs_len]; exact hL.small
omit X in
theorem one_of {p : program.Program} (e : p.layout = L) : oneAt p = oneOf r := by rw [oneAt, e, hL.cts_eq, hL.pairs_len]; rfl
theorem box_sizes : B.nf = 16384 * cts r ∧ B.np = 16384 * r.pairs.length := by
  obtain ⟨x, ⟨a, b⟩, c, d⟩ := Runs.same B.products (products_spec (small hL))
  rw [hL.cts_eq, hL.pairs_len] at *
  omega
theorem started_spec (ha : L.attempts.val = 0) (V) {v : alloc.vec.Vec U64} {x : List Fp} (hv : Holding v.val x)
    (len : x.length = B.nf) (least : Bool) : program.Program.new L v least ⦃ p =>
      Prog.Fresh ⟨V, fun w => if w < 16384 * cts r then x.getD w 0 else if w = oneOf r then least.toNat else 0⟩ p ∧ p.layout = L ∧
        p.holds_shares = true ∧ size p = oneOf r + 1 ⦄ := by
  have f := words_iff.1 hv
  rw [len, (box_sizes B hL).1, ← hL.cts_eq] at f
  refine spec_mono (MoulinUnaided.Prog.new_spec (small hL) (by omega) V f least) fun p ⟨a, l, o, z⟩ => ⟨?_, l, o, one_of hL l ▸ z⟩
  rwa [one_of hL l, hL.cts_eq] at a
include fit B in
theorem shown_length : En.shown.length = (shownSlots r).length := by
  obtain ⟨nf, np⟩ := box_sizes B hL
  obtain ⟨-, -, -, chain, lt, -⟩ := B.places
  have top : oneOf r = B.nf + B.np ∧ oneOf r < 2 ^ 30 := by have := hL.small; unfold oneOf; omega
  have both {a : ℕ} (lo : 16384 * cts r ≤ a) (hi : a < oneOf r) : a - B.nf ∈ En.shown ↔ a ∈ shownAt r := by
    let i : Usize := .ofNatCore a (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)
    obtain ⟨b, h1, h2⟩ := Runs.same (B.shown i (show B.nf ≤ a by omega) (show a < B.nf + B.np by omega)) (shown_spec hL (a := i) ⟨lo, hi⟩)
    exact h1.symm.trans h2
  refine Eq.trans ?_ ((List.length_map fun a => a - B.nf).trans (show (shownAt r).length = _ from List.length_map _))
  refine ((List.perm_ext_iff_of_nodup (List.isChain_iff_pairwise.1 chain).nodup (hL.rising.nodup.map_on fun x hx y hy e => ?_)).2
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩).length_eq
  · have := shown_in fit hx; have := shown_in fit hy; omega
  · have := lt a ha
    exact List.mem_map.2 ⟨B.nf + a, (both (by omega) (by omega)).1 (by rwa [Nat.add_sub_cancel_left]), Nat.add_sub_cancel_left ..⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact (both (shown_in fit hx).1 (shown_in fit hx).2).2 hx
include fit in
/-- After the engine's products, under any values that begin with the opened ones. -/
theorem products_at (ha : L.attempts.val = 0) {mine p y z o} (b : Wire.Began L p (Wire.started mine))
    (h : Wire.Holds B.nf B.np En.shown.length mine y z o) {V} (hV : Fit o V) :
    program.Program.take_products p y z ⦃ q => St r ⟨V, shares r mine⟩ q [] 0 (cost 0) ∧ q.layout = L ∧ q.waiting.val = [] ⦄ := by
  obtain ⟨nf, np⟩ := box_sizes B hL
  obtain ⟨hz, len, m⟩ := h
  rw [shown_length B fit hL] at len
  have few := shown_few fit
  have ls : (shownAt r).length = (shownSlots r).length := List.length_map _
  have e1 : oneOf r = 16384 * cts r + 16384 * r.pairs.length ∧ oneOf r < 2 ^ 24 := by have := fit.2.2; unfold oneOf; omega
  have ho : Fps z.val (shownAt r).length V := (len.trans ls.symm) ▸ (words_iff.1 hz).congr fun i hi => (hV i hi).symm
  have go {σ₀} (f : Prog.Fresh ⟨V, σ₀⟩ p) (l : p.layout = L) (sz : size p = oneOf r + 1)
      (same : ∀ w, w < 16384 * cts r ∨ w = oneOf r → shares r mine w = σ₀ w)
      (hs : if p.holds_shares then Fps y.val (16384 * r.pairs.length) fun i => shares r mine (16384 * cts r + i) else shares r mine = 0) :
      program.Program.take_products p y z ⦃ q => St r ⟨V, shares r mine⟩ q [] 0 (cost 0) ∧ q.layout = L ∧ q.waiting.val = [] ⦄ :=
    spec_mono (take_products_spec f (l ▸ hL) (one_of hL l ▸ same) hs ho (by unfold Prog.Room; omega))
      fun q ⟨g, lt, o, v, w, u, s⟩ => ⟨⟨g, (lt.layout.trans l) ▸ hL, o.trans (List.append_nil _).symm,
        fun a ha => absurd ha (u a), v.trans ls, by unfold cost; omega⟩, lt.layout.trans l, w⟩
  rcases mine with _ | ⟨a, c, least⟩
  · obtain ⟨f, l, o, s⟩ := (spec_ok _).1 ((show program.Program.public L = ok p from b) ▸ public_spec (small hL) V)
    exact go f l (one_of hL l ▸ s) (fun _ _ => rfl) (by rw [o]; rfl)
  obtain ⟨v, hv, e⟩ := b
  obtain ⟨l1, l2, hy⟩ := m
  obtain ⟨f, l, o, s⟩ := (spec_ok _).1 (e ▸ started_spec B hL ha V hv l1 least)
  refine go f l s (fun w hw => ?_) ?_
  · rcases hw with hw | rfl
    · simp only [shares]
      rw [if_pos (by omega), if_pos hw, List.getD_append _ _ _ _ (by omega)]
    · simp only [shares]
      rw [if_neg (lt_irrefl _), if_neg (show ¬ oneOf r < 16384 * cts r by omega)]
  · rw [o, if_pos rfl, ← np, ← l2]
    refine (words_iff.1 hy).congr fun i hi => ?_
    simp only [shares]
    rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), l1, nf, Nat.add_sub_cancel_left]
omit hL in
/-- After the last stage. -/
theorem leaves (w : Wide) (W : ∀ p seen, p.layout = L → Weighs r p seen → B.Weighed p (read seen)) (fit : Fits r) {g p y q t seen} (lay : p.layout = L)
    (len : y.length = (shownSlots r).length + (order r).length)
    (inv : ∀ V, Fit y V → St r ⟨V, shares r mine⟩ p (order r) (order r).length (cost r.R + 2 ^ 18) ∧ Core r g ∧
      Lanes r ⟨V, shares r mine⟩ p g.e (·.E r.n r.far r.w) ∧ Rdys p g.e ∧ squares r V = q ∧ told r V = t ∧ seen = (ones r ++ (order r).map (masked r V)).zip y)
    {x} (hx : walk r read (holder r mine) q [] t seen = .done (.ok x)) : Leaves B r.G mine.isSome g p x := by
  have A : r.A = 4 * r.G := rfl
  rw [walk] at hx
  obtain rfl := Except.ok.inj (Wire.Steps.done.inj hx)
  obtain ⟨st, C, E, rdy, rfl, rfl, -⟩ := id (inv _ (Fit.own y))
  have top := rounds_le C
  have held (i : ℕ) (hi : i < 2 * r.A) : ((r.held (squares r (y.getD · 0)) (told r (y.getD · 0))).map (holder r mine).share).getD i 0 = val r
      (if i % 2 = 0 then (wires r (y.getD · 0) (i / 2)).E r.n r.far r.w else -(wires r (y.getD · 0) (i / 2)).x mask) (shares r mine) := by
    rw [Request.held, List.map_map, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range, Function.comp, share_eq]; rfl
  refine ⟨by simp [A], by simp, fun _ => spec_mono (keep_spec C st E rdy) fun u ⟨a, b, c⟩ => ⟨a.trans ?_, b.trans ?_, c⟩, fun lam hl => ?_⟩
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [held _ (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ two_pos]
  · refine List.map_congr_left fun k hk => funext fun j => ?_
    have := List.mem_range.1 hk; have := j.2
    rw [held _ (by omega), if_neg (by omega), show (2 * (4 * k + j.val) + 1) / 2 = 4 * k + j by omega, map_neg, val_x fit (by omega) (x := mask) trivial, addr_mask]
    rfl
  refine spec_mono (spec_all (Fit.own y) fun V hV => links_spec (R := ⟨V, shares r mine⟩) (inv V hV).2.1 (inv V hV).1 (inv V hV).2.2.1 (inv V hV).2.2.2.1
    (by unfold cost; omega) lam hl) fun p1 h1 sums v hv lv => ?_
  obtain ⟨f1, f2⟩ := (Fit.own (y ++ v)).split
  obtain ⟨d, m, s1⟩ := h1 _ f1
  obtain ⟨st, -, -, -, eq, et, es⟩ := inv _ f1
  rw [eq, et] at s1
  generalize hk : r.links _ _ (columnsOf lam) = ls at s1 ⊢
  have ll : ls.length = v.length := by rw [← hk, Request.links, List.length_map, List.length_range, lv, A]
  have heard : p1.values.val.length = y.length := by rw [s1.same, st.heard, len]
  refine spec_mono (receive_spec s1.good (n := v.length) (sums := sums) (by rw [s1.count_eq st.good, st.count, heard, len, List.length_map, ll])
    ⟨(words_iff.1 hv).1, fun i hi => ((words_iff.1 hv).2 i hi).congr (by rw [heard]; exact (f2 i hi).symm)⟩) fun p2 ⟨a, l, o, c, n, _⟩ => ?_
  have e : (ones r ++ (order r).map (masked r ((y ++ v).getD · 0))).length = y.length := by simp [ones, len]
  dsimp only
  rw [hk, es, ← List.zip_append e]
  refine W _ _ (l.layout.trans (s1.layout.trans lay)) (weighs w a.toFormed ((oneAt_eq (s1.toLater.trans l)).trans st.one) (n.trans (congrArg _ c.symm))
    (o.trans (s1.opens.trans ?_)) fun i => ?_)
  · rw [st.opens, ones_val fit, ← List.map_map, ← List.map_append, ← List.map_append]
    exact (congrArg _ (List.map_fst_zip (by rw [List.length_append, e, ll, List.length_append])).symm).trans (List.map_map ..)
  · have lt : i.val < (y ++ v).length := i.2.trans_le (List.length_zip.trans_le (min_le_right _ _))
    exact (List.getD_eq_getElem _ _ lt).trans (by simp)
omit hL in
theorem meet : Meet := by
  intro w G n comb far pl e hn hf r E ε ω I En seat read B W
  have h : PlacementIs r pl := ((spec_ok _).1 (e ▸ Prog.new_spec w G n comb far.val)).2 pl rfl
  have fit := h.fits
  refine ⟨⟨(spec_imp_exists (public_spec (small h.layout) 0)).imp fun _ a => a.1, fun v x least hv len =>
    (spec_imp_exists (started_spec B h.layout h.room 0 hv len least)).imp fun _ a => a.1⟩, h.tosses,
    spec_mono (new_inv h hn ⟨hf, rfl⟩) fun g iv mine p y z o b x => ?_⟩
  have len : o.length = (shownSlots r).length := x.2.1.trans (shown_length B fit h.layout)
  refine spec_mono (spec_all (Fit.own o) fun V hV => products_at B fit h.layout h.room b x hV) fun q hq => ?_
  obtain ⟨st, lay, idle⟩ := hq _ (Fit.own o)
  have rooted {V} (hV : Fit o V) : Rooted r V ↔ ∀ k < r.A, ∀ s ∈ signs r.n r.w, root (Function.uncurry (cells r o) (r.square k s)) ≠ 0 := by
    rw [Rooted, squares_eq len hV]
  unfold GlazeJoined.Pooled.run
  split_ifs with sq
  · rw [Request.plan, List.range_eq_range' (n := r.R)]
    refine follows fit hn (L := pl.layout) (read := read) (fun g p y q t seen lay len inv x hx => leaves B w W fit lay len inv hx) _ 0 o 0 _ g q (Nat.zero_add _) len
      (fun V hV => ⟨(hq V hV).1, iv _ _, ⟨squares_eq len hV, fun _ => rfl, ?_⟩, fun _ => (rooted hV).2 sq⟩) idle lay
    refine List.ext_getElem (by simp [first, ones, before, len]) fun i a b => ?_
    have lt : i < (shownSlots r).length := by simpa [first] using a
    simp [first, ones, before, cells, shown_nodup.idxOf_getElem, List.getElem?_eq_getElem (len ▸ lt : i < o.length)]
  · rw [Walks]
    exact spec_mono (stage_spec (s := 0) (by unfold Request.R; omega) st idle (iv _ _)) fun y hy => by
      rwa [if_pos ⟨rfl, mt (rooted (Fit.own o)).1 sq⟩] at hy
end Refine.JoinedGates.Prog
