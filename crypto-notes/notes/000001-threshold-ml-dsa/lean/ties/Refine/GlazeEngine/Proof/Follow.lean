import Refine.GlazeEngine.Proof.Stages
import Refine.GlazeEngine.Proof.Keep
import Refine.MoulinUnaided.Proof.Program.Runs
/-! # The code follows the model's program

Replies come one round at a time, while a run fixes them all. So the state of the code is followed under every run that begins with the
replies so far. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh
open Refine.MoulinUnaided.Wire (Walks Box Seat Holding)
variable {r : Request} {s : ℕ}
attribute [local irreducible] shownSlots

/-! ## Forms at single places -/
theorem place_inj {u v} (hu : Inside r u) (hv : Inside r v) (e : placeOf r u = placeOf r v) : u = v := by
  rcases u with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases v with ⟨c, d⟩ | ⟨c, d⟩ <;> have := b.2 <;> have := d.2 <;> simp only [Inside, placeOf] at hu hv e
  · rw [show a = c from Fin.ext (by omega), show b = d from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show a = c from Fin.ext (by omega), show b = d from Fin.ext (by omega)]
theorem val_single (f : Form) {v} (hv : Inside r v) : val r f (Pi.single (placeOf r v) 1) = f.1 v := by
  show ∑ u, f.1 u * (if Inside r u then (Pi.single (placeOf r v) 1 : ℕ → Fp) (placeOf r u) else 0) + f.2 * (Pi.single (placeOf r v) 1 : ℕ → Fp) (oneOf r) = _
  rw [Pi.single_eq_of_ne (place_lt hv).ne', mul_zero, add_zero, Fintype.sum_eq_single v fun u ne => ?_, if_pos hv, Pi.single_eq_same, mul_one]
  split_ifs with hu
  · rw [Pi.single_eq_of_ne fun e => ne (place_inj hu hv e), mul_zero]
  · exact mul_zero _
theorem val_constant (f : Form) : val r f (Pi.single (oneOf r) 1) = f.2 := by
  show ∑ u, f.1 u * (if Inside r u then (Pi.single (oneOf r) 1 : ℕ → Fp) (placeOf r u) else 0) + f.2 * (Pi.single (oneOf r) 1 : ℕ → Fp) (oneOf r) = _
  rw [Pi.single_eq_same, mul_one, sum_eq_zero fun u _ => ?_, zero_add]
  split_ifs with hu
  · rw [Pi.single_eq_of_ne (place_lt hu).ne, mul_zero]
  · exact mul_zero _
/-- The opened squares as forms. -/
def ones (r : Request) : List Form := (shownSlots r).map fun x => Moulin.Engine.one (.inr x)
theorem shown_inside (h : Fits r) {x} (hx : x ∈ shownSlots r) : Inside r (.inr x) := by
  obtain ⟨k, hk, a, ha, rfl⟩ := mem_shown.1 hx
  exact (product_at h hk (paired_self ha)).1
theorem ones_val (h : Fits r) : (shownAt r).map cell = (ones r).map (val r) := by
  rw [shownAt, ones, List.map_map, List.map_map]
  exact List.map_congr_left fun x hx => (val_one (shown_inside h hx)).symm
theorem shown_nodup : (shownSlots r).Nodup := by
  unfold shownSlots; exact ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _

/-! ## What the model reads of the replies -/
/-- The values V begin with y. -/
def Fit (y : List Fp) (V : ℕ → Fp) : Prop := ∀ i < y.length, V i = y.getD i 0
theorem Fit.own (y : List Fp) : Fit y (y.getD · 0) := fun _ _ => rfl
theorem Fit.split {y z : List Fp} {V} (h : Fit (y ++ z) V) : Fit y V ∧ ∀ i < z.length, V (y.length + i) = z.getD i 0 :=
  ⟨fun i hi => (h i (by rw [List.length_append]; omega)).trans (List.getD_append _ _ _ _ hi), fun i hi =>
    (h _ (by rw [List.length_append]; omega)).trans (by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left])⟩
theorem squares_eq {o V} (len : o.length = (shownSlots r).length) (h : Fit o V) : squares r V = cells r o := by
  funext a c
  unfold squares cells
  split_ifs with m
  · exact h _ (len ▸ List.idxOf_lt_length_of_mem m)
  · rw [List.idxOf_eq_length m, List.getD_eq_default _ _ len.le]
/-- Under V, the model has these squares, has heard t and has seen this before round s. -/
structure Heard (r : Request) (s : ℕ) (y : List Fp) (q : Fin 192 → Moulin.Engine.Cell → Fp) (t : Fresh × ℕ → Fp) (seen : List (Form × Fp)) (V : ℕ → Fp) : Prop where
  squares : squares r V = q
  told : ∀ z, t z = if z ∈ before r s then told r V z else 0
  seen : seen = (ones r ++ (before r s).map (masked r V)).zip y
variable {y x : List Fp} {q t seen V}
theorem Heard.forms (fit : Fits r) (hs : s ≤ last r) (h : Heard r s y q t seen V) :
    (round r s).map (fun z => let w := r.wires q t z.2; w.carried r.n r.far z.1 - w.x z.1) = (round r s).map (masked r V) := by
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨m, hk⟩ := mem_round.1 hz
  have := (reading r.n r.far (wires r V z.2) s z.1 fit.2.1 ⟨by rw [← last_succ fit]; omega, m⟩).2 (fun a => t (a, z.2)) fun s' lt a ha =>
    (h.told _).trans (if_pos ((mem_before (z := (a, z.2))).2 ⟨s', lt, ha.2, hk⟩))
  rw [← h.squares]
  exact congrArg (· - _) this
theorem Heard.next (fit : Fits r) (hs : s ≤ last r) (len : y.length = (shownSlots r).length + (before r s).length) (lx : x.length = (round r s).length)
    (hV : Fit (y ++ x) V) (h : Heard r s y q t seen V) :
    Heard r (s + 1) (y ++ x) q (fun z => if z ∈ round r s then x.getD ((round r s).idxOf z) 0 else t z) (seen ++ ((round r s).map (masked r V)).zip x) V := by
  obtain ⟨rest, e⟩ : before r s ++ round r s <+: order r := before_succ ▸ before_prefix (by omega)
  refine ⟨h.squares, fun z => ?_, ?_⟩
  · rw [before_succ]
    split_ifs with a b b
    · have nd := (e ▸ order_nodup fit).of_append_left
      have out : z ∉ before r s := fun c => List.disjoint_of_nodup_append nd c a
      rw [Prog.told, if_pos (e ▸ List.mem_append_left _ b), number, ← e, List.idxOf_append_of_mem b, List.idxOf_append_of_notMem out, ← Nat.add_assoc, ← len]
      exact (hV.split.2 _ (lx ▸ List.idxOf_lt_length_of_mem a)).symm
    · exact absurd (List.mem_append_right _ a) b
    · exact (h.told z).trans (if_pos ((List.mem_append.1 b).resolve_right a))
    · exact (h.told z).trans (if_neg fun c => b (List.mem_append_left _ c))
  · rw [h.seen, before_succ, List.map_append, ← List.append_assoc, List.zip_append (by simp [ones, len])]
theorem St.pending {mine p ls ms c u} (st : St r ⟨V, shares r mine⟩ p (ls ++ ms) ls.length c)
    (h : Words u (((Prog.opens ⟨V, shares r mine⟩ p).drop p.values.val.length).map fun f => f (shares r mine))) :
    Holding u ((ms.map (masked r V)).map (holder r mine).share) := by
  rw [st.opens, st.heard, List.map_append, ← List.append_assoc,
    List.drop_left' (by rw [List.length_append, List.length_map, List.length_map, shownAt, List.length_map])] at h
  simp only [List.map_map, Function.comp_def, share_eq] at h ⊢
  exact h

variable [X : glaze_engine.Ext]
theorem weighs (w : Wide) {R : Prog.Run} {p : program.Program} {seen : List (Form × Fp)} (g : Formed R p) (hone : oneAt p = oneOf r)
    (all : p.values.val.length = p.count.val) (ho : Prog.opens R p = seen.map (val r ·.1))
    (hv : ∀ i : Fin seen.length, R.vals i = seen[i].2) : Weighs r p seen := by
  intro f p' shed
  have keep : Formed R p' ∧ Prog.opens R p' = Prog.opens R p ∧ p'.layout = p.layout ∧ p'.count = p.count ∧ p'.values = p.values := by
    induction shed with
    | refl => exact ⟨g, rfl, rfl, rfl, rfl⟩
    | tail _ e ih =>
      obtain ⟨a, b, c, d, f⟩ := (spec_ok _).1 (e ▸ shed_spec ih.1)
      exact ⟨a, b.trans ih.2.1, c.trans ih.2.2.1, d.trans ih.2.2.2.1, f.trans ih.2.2.2.2⟩
  obtain ⟨g', o', l', c', v'⟩ := keep
  have len : p'.count.val = seen.length := by rw [← g'.opens_length, o', ho, List.length_map]
  have one' : oneAt p' = oneOf r := by rw [oneAt, l']; exact hone
  let c (i : ℕ) : Fp := if h : i < seen.length then Wire.filled P seen.length f ⟨i, h⟩ else 0
  refine spec_mono (weigh_spec g' (by rw [v', c', all]) w f (c := c) fun i => ?_) fun y ⟨u, κ, hw, ht, e⟩ => ?_
  · simp only [c, dif_pos (i.2.trans_eq len), Wire.filled, len]
  rw [one', len, o', ho] at *
  rw [show ∑ i, Wire.filled P seen.length f i • seen[i] = ∑ i : Fin seen.length, c i • seen[i] from
    sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]]
  clear_value c
  set sum := ∑ i : Fin seen.length, c i • seen[i] with hsum
  have s1 : sum.1 = ∑ i : Fin seen.length, c i • seen[i].1 := by rw [hsum, Prod.fst_sum]; rfl
  have s2 : sum.2 = ∑ i ∈ range seen.length, c i * R.vals i := by
    rw [hsum, Prod.snd_sum, sum_range]; exact sum_congr rfl fun i _ => by rw [hv]; rfl
  have at' (σ) : val r sum.1 σ = ∑ j ∈ range (oneOf r), u j * σ j + κ * σ (oneOf r) := by
    rw [← e, s1, map_sum, Finset.sum_apply, sum_range]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨hw.1, fun v hv => (hw.2 _ (place_lt hv)).congr ?_, ht.congr ?_⟩
  · have lt := place_lt hv
    rw [← val_single _ hv, at', Pi.single_eq_of_ne lt.ne', mul_zero, add_zero,
      sum_eq_single (s := range (oneOf r)) (placeOf r v) (fun j _ e => by rw [Pi.single_eq_of_ne e, mul_zero])
        (fun h => absurd (mem_range.2 lt) h), Pi.single_eq_same, mul_one]
  · rw [s2, ← val_constant (r := r), at', Pi.single_eq_same, mul_one,
      sum_eq_zero (s := range (oneOf r)) fun j hj => by rw [Pi.single_eq_of_ne (mem_range.1 hj).ne, mul_zero], zero_add]

variable {G : Moulin.Engine.Setup} {ω : Type} {read : List (Form × Fp) → ω} {mine : Mine} {L : layout.Layout}
  {K : gates.Gates → program.Program → Kept × ω → Prop}
theorem follows (fit : Fits r) (hn : r.n ≤ 23) (hK : ∀ g p (y : List Fp) c, let V := (y.getD · 0); p.layout = L →
      y.length = (shownSlots r).length + (order r).length → St r ⟨V, shares r mine⟩ p (order r) (order r).length c → p.waiting.val = [] →
      Inv r ⟨V, shares r mine⟩ p (last r + 2) g → K g p (coinAt (((List.range (23 * r.A)).map fun i =>
        (wires r V (i / 23)).output r.n r.far (i % 23)).map (holder r mine).share), read ((ones r ++ (order r).map (masked r V)).zip y))) :
    ∀ m s (y : List Fp) t seen g p, s + m = last r + 1 → y.length = (shownSlots r).length + (before r s).length →
      (∀ V, Fit y V → St r ⟨V, shares r mine⟩ p (before r s) (before r s).length (cost s) ∧ Inv r ⟨V, shares r mine⟩ p s g ∧
        Heard r s y q t (List.flatten seen) V ∧ (s = 0 → Rooted r V)) → p.waiting.val = [] → p.layout = L →
      Walks gates.Gates.impl.stage K (Runs.walk read (holder r mine) (fun _ => .OpenedValue) (fun out => coinAt (out.held.map (holder r mine).share))
        (r.rounds (G := G) q ((List.range' s m).map (round r)) t) seen) g p
  | 0, s, y, t, seen, g, p, hm, len, inv, idle, lay => by
    obtain rfl : s = last r + 1 := hm
    obtain ⟨st, iv, h, -⟩ := inv _ (Fit.own y)
    have e : t = told r (y.getD · 0) := funext fun z => (h.told z).trans (by unfold Prog.told order; split_ifs <;> rfl)
    rw [List.range'_zero, List.map_nil, Request.rounds, Runs.walk, Walks, h.seen, e, ← h.squares]
    refine spec_mono (stage_last iv) fun z ⟨e, ep, es⟩ => ⟨e, ?_⟩
    rw [ep]
    exact hK _ _ _ _ lay len st idle es
  | m + 1, s, y, t, seen, g, p, hm, len, inv, idle, lay => by
    have hs : s ≤ last r := by omega
    have all := spec_all (Fit.own y) fun V hV => stage_spec (R := ⟨V, shares r mine⟩) hs (inv V hV).1 idle (inv V hV).2.1
    rw [List.range'_succ, List.map_cons, Request.rounds, Runs.walk, Walks]
    refine spec_mono all fun z hz => ?_
    have now {V} (hV : Fit y V) := (if_neg fun c : s = 0 ∧ ¬ Rooted r V => c.2 ((inv V hV).2.2.2 c.1)).mp (hz V hV)
    have few : (round r s).length ≤ 2 ^ 24 := by
      have := (before_prefix (r := r) (s := s + 1) (by omega)).length_le
      have := order_few fit hn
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
    · rw [List.flatten_append, List.flatten_singleton, h.forms fit hs]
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
theorem meet : Meet := by
  intro w A n far pl e hn hf r G E ε ω I En seat read B W
  have h : PlacementIs r pl := ((spec_ok _).1 (e ▸ Prog.new_spec w A n far.val)).2 pl rfl
  have fit := h.fits
  refine ⟨⟨(spec_imp_exists (public_spec (small h.layout) 0)).imp fun _ a => a.1, fun v x least hv len =>
    (spec_imp_exists (started_spec B h.layout h.room 0 hv len least)).imp fun _ a => a.1⟩, h.tosses,
    spec_mono (new_inv w h hn ⟨hf, rfl⟩) fun g iv mine p y z o b x => ?_⟩
  have len : o.length = (shownSlots r).length := x.2.1.trans (shown_length B fit h.layout)
  refine spec_mono (spec_all (Fit.own o) fun V hV => products_at B fit h.layout h.room b x hV) fun q hq => ?_
  obtain ⟨st, lay, idle⟩ := hq _ (Fit.own o)
  have rooted {V} (hV : Fit o V) : Rooted r V ↔ ∀ k < r.A, ∀ s ∈ signs r.n, root (Function.uncurry (cells r o) (r.square k s)) ≠ 0 := by
    rw [Rooted, squares_eq len hV]
  unfold GlazeEngine.run Request.program
  dsimp only
  split_ifs with sq
  · rw [← last_succ fit, List.range_eq_range' (n := last r + 1)]
    refine follows fit hn (L := pl.layout) (read := read) (K := fun s p x => B.Weighed p x.2 ∧
      (mine.isSome → gates.Gates.keep s p ⦃ y => CoinsAre y.val pl.attempts.val x.1 ⦄)) (fun g p y c lay len st idle iv => ⟨W _ _ lay ?_, fun _ => ?_⟩) _ 0 o 0 _ g q (Nat.zero_add _) len
      (fun V hV => ⟨(hq V hV).1, iv _ _, ⟨squares_eq len hV, fun _ => rfl, ?_⟩, fun _ => (rooted hV).2 sq⟩) idle lay
    · have e : (ones r ++ (order r).map (masked r (y.getD · 0))).length = y.length := by simp [ones, len]
      refine weighs w st.good.toFormed st.one (st.heard.trans st.count.symm) (st.opens.trans ?_) fun i => ?_
      · rw [ones_val fit, ← List.map_map, ← List.map_append]
        exact (congrArg _ (List.map_fst_zip e.le).symm).trans (List.map_map ..)
      · have lt : i.val < y.length := i.2.trans_le (List.length_zip.trans_le (min_le_right _ _))
        exact (List.getD_eq_getElem _ _ lt).trans (by simp)
    · rw [h.attempts, List.map_map]
      exact spec_mono (keep_spec (by omega) st idle iv) fun _ k => (List.map_congr_left fun _ _ => share_eq mine _) ▸ k
    · refine List.ext_getElem (by simp [first, ones, before, len]) fun i a b => ?_
      have lt : i < (shownSlots r).length := by simpa [first] using a
      simp [first, ones, before, cells, shown_nodup.idxOf_getElem, List.getElem?_eq_getElem (len ▸ lt : i < o.length)]
  · rw [Runs.walk, Walks]
    exact spec_mono (stage_spec (s := 0) (by omega) st idle (iv _ _)) fun y hy => by
      rwa [if_pos ⟨rfl, mt (rooted (Fit.own o)).1 sq⟩] at hy
end Refine.GlazeEngine.Prog
