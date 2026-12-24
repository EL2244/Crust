import Refine.GraupelKeygen.Proof.Program.Start
import Refine.GraupelKeygen.Proof.Program.Early
import Refine.GraupelKeygen.Proof.Program.Middle
import Refine.GraupelKeygen.Proof.Program.Late
import Refine.MoulinUnaided.Proof.Program.Runs
/-! # The code follows the run

Replies come one round at a time, while a run fixes them all. So the state of the code is followed under every run that
begins with the replies so far. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort Walks Box Seat Holding)

/-! ## Lists of lines -/
theorem total_append (ls ms : List Line) : total (ls ++ ms) = total ls + total ms := by simp [total]
theorem total_le {ls ms : List Line} (h : ls <+: ms) : total ls ≤ total ms := by
  obtain ⟨t, rfl⟩ := h; rw [total_append]; omega
theorem all_few : shown.length + total order ≤ 2 ^ 21 := counts.2.2.2.2.2
theorem before_four : before 4 = [] := rfl
theorem test_other (V) {n : ℕ} (h5 : n ≠ 5) (h10 : n ≠ 10) : test V n = .ok () := by
  rw [test, if_neg h5, if_neg h10]; rfl
theorem mem_shown {a : ℕ} (h : a ∈ shown) : 16384 * 95 ≤ a ∧ a < 16384 * 95 + 16384 * 108 :=
  List.mem_range'_1.1 (List.mem_of_mem_filter h)

/-! ## Some replies reach the end -/
theorem ones_told {l : Line} {n i : ℕ} (hn : n ≤ 18) (hl : l ∈ before n) (hi : i < l.len) :
    told ((List.replicate (shown.length + total (before n)) (1 : Fp)).getD · 0) l i = 1 := by
  have := start_le (before_prefix hn) hl
  simp only [told]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
theorem ones_pass {n : ℕ} (hn : n ≤ 17) :
    test ((List.replicate (shown.length + total (before (n + 1))) (1 : Fp)).getD · 0) n = .ok () := by
  by_cases h5 : n = 5
  · subst h5
    have m : Line.cubes ∈ before (5 + 1) := by rw [before_succ (by omega)]; exact List.mem_append_right _ (by simp [rounds])
    rw [test, if_pos rfl, Wire.check, if_pos fun i hi => ?_]
    rw [ones_told (by omega) m hi]
    exact ⟨⟨1, one_pow 3⟩, one_ne_zero⟩
  by_cases h10 : n = 10
  · subst h10
    have m : Line.good ∈ before (10 + 1) := by rw [before_succ (by omega)]; exact List.mem_append_right _ (by simp [rounds])
    have e : goods ((List.replicate (shown.length + total (before (10 + 1))) (1 : Fp)).getD · 0) = List.range 6 :=
      List.filter_eq_self.2 fun c hc => decide_eq_true (ones_told (by omega) m (List.mem_range.1 hc))
    rw [test, if_neg (by omega), if_pos rfl, e, Wire.check, Wire.check, if_pos fun c hc => .inr (ones_told (by omega) m hc),
      if_pos (by simp)]
    rfl
  · exact test_other _ h5 h10
theorem ends_walk {ω : Type} (read : List (Val × Fp) → ω) (σ) : ∀ f n, n + f = 18 → 4 ≤ n →
    Ends (walk read σ f n (List.replicate (shown.length + total (before n)) 1))
  | 0, _, _, _ => rfl
  | f + 1, n, hf, h4 => by
    refine ⟨List.replicate (total (rounds n)) 1, by rw [List.length_map, forms_length, List.length_replicate], ?_⟩
    have e : List.replicate (shown.length + total (before n)) (1 : Fp) ++ List.replicate (total (rounds n)) 1 =
        List.replicate (shown.length + total (before (n + 1))) 1 := by
      rw [before_succ h4, total_append, ← Nat.add_assoc, List.replicate_add _ (total (rounds n))]
    dsimp only
    rw [e, ones_pass (by omega)]
    exact ends_walk read σ f (n + 1) (by omega) (by omega)
theorem reaches : Reaches := fun ω read mine => by
  suffices sq : Squares ((List.replicate shown.length (1 : Fp)).getD · 0) by
    rw [run, if_pos sq]
    exact ends_walk read _ 14 4 rfl le_rfl
  intro a ha
  have lt := (List.getElem?_eq_some_iff.1 (source_shown ha)).1
  have e : sq ((List.replicate shown.length (1 : Fp)).getD · 0) a = 1 := by
    simp only [sq]
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
  rw [e]
  exact ⟨IsSquare.one, one_ne_zero⟩

/-! ## The rounds -/
/-- The values V begin with y. -/
def Fit (y : List Fp) (V : ℕ → Fp) : Prop := ∀ i < y.length, V i = y.getD i 0
theorem Fit.own (y : List Fp) : Fit y (y.getD · 0) := fun _ _ => rfl
theorem Fit.split {y z : List Fp} {V} (h : Fit (y ++ z) V) : Fit y V ∧ ∀ i < z.length, V (y.length + i) = z.getD i 0 :=
  ⟨fun i hi => (h i (by rw [List.length_append]; omega)).trans (List.getD_append _ _ _ _ hi), fun i hi =>
    (h _ (by rw [List.length_append]; omega)).trans (by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left])⟩

variable [graupel_keygen.Ext]
theorem stage_all (R : Prog.Run) {n : ℕ} (h4 : 4 ≤ n) (h17 : n ≤ 17) : Stage R n := by
  by_cases h9 : 9 ≤ n
  · exact stage_late R h9 h17
  obtain rfl | rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  exacts [stage4 R, stage5 R, stage6 R, stage7 R, stage8 R]
theorem weighs {R : Prog.Run} {p : program.Program} {seen : List (Val × Fp)} (g : Formed R p) (hone : oneAt p = one)
    (all : p.values.val.length = p.count.val) (ho : opens R p = seen.map (·.1))
    (hv : ∀ i : Fin seen.length, R.vals i = seen[i].2) : Weighs p seen := by
  intro wide f p' shed
  have keep : Formed R p' ∧ opens R p' = opens R p ∧ p'.layout = p.layout ∧ p'.count = p.count ∧ p'.values = p.values := by
    induction shed with
    | refl => exact ⟨g, rfl, rfl, rfl, rfl⟩
    | tail _ e ih =>
      obtain ⟨a, b, c, d, f⟩ := (spec_ok _).1 (e ▸ shed_spec ih.1)
      exact ⟨a, b.trans ih.2.1, c.trans ih.2.2.1, d.trans ih.2.2.2.1, f.trans ih.2.2.2.2⟩
  obtain ⟨g', o', l', c', v'⟩ := keep
  have len : p'.count.val = seen.length := by rw [← g'.opens_length, o', ho, List.length_map]
  have one' : oneAt p' = one := by rw [oneAt, l']; exact hone
  let c (i : ℕ) : Fp := if h : i < seen.length then Wire.filled P seen.length f ⟨i, h⟩ else 0
  refine spec_mono (weigh_spec g' (by rw [v', c', all]) wide f (c := c) fun i => ?_) fun y ⟨w, κ, hw, ht, e⟩ => ?_
  · simp only [c, dif_pos (i.2.trans_eq len), Wire.filled, len]
  rw [one', len, o', ho] at *
  rw [show ∑ i, Wire.filled P seen.length f i • seen[i] = ∑ i : Fin seen.length, c i • seen[i] from
    sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]]
  clear_value c
  set sum := ∑ i : Fin seen.length, c i • seen[i] with hsum
  have s1 : sum.1 = ∑ i : Fin seen.length, c i • seen[i].1 := by rw [hsum, Prod.fst_sum]; rfl
  have s2 : sum.2 = ∑ i ∈ range seen.length, c i * R.vals i := by
    rw [hsum, Prod.snd_sum, sum_range]; exact sum_congr rfl fun i _ => by rw [hv]; rfl
  have val (σ) : sum.1 σ = ∑ j ∈ range one, w j * σ j + κ * σ one := by
    rw [← e, s1, Finset.sum_apply, sum_range]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨words_iff.2 ?_, ht.congr ?_⟩
  · rw [List.length_map, List.length_range]
    refine hw.congr fun a lt => ?_
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range, val,
      Pi.single_eq_of_ne lt.ne', mul_zero, add_zero,
      sum_eq_single (s := range one) a (fun j _ e => by rw [Pi.single_eq_of_ne e, mul_zero])
        (fun h => absurd (mem_range.2 lt) h), Pi.single_eq_same, mul_one]
  · rw [s2, val, Pi.single_eq_same, mul_one,
      sum_eq_zero (s := range one) fun j hj => by rw [Pi.single_eq_of_ne (mem_range.1 hj).ne, mul_zero], zero_add]

variable {ω : Type} {read : List (Val × Fp) → ω} {σ : ℕ → Fp} {L : layout.Layout}
  {K : graupel_keygen.program.Secrets → program.Program → Kept × ω → Prop}
theorem follows (hK : ∀ s p (y : List Fp) c, p.layout = L → y.length = shown.length + total order → St ⟨(y.getD · 0), σ⟩ p order (total order) c → SetsAre s.sets.val order →
      K s p (kept (y.getD · 0) σ, read ((shown.map cell ++ forms (y.getD · 0) order).zip y))) :
    ∀ f n (y : List Fp) t p, n + f = 18 → 4 ≤ n → y.length = shown.length + total (before n) →
      (∀ V, Fit y V → St ⟨V, σ⟩ p (before n) (total (before n)) (2 ^ 26 * n) ∧ Inv ⟨V, σ⟩ p n t) →
      (4 < n → p.waiting.val = []) → p.layout = L →
      Walks graupel_keygen.program.Secrets.stage K
        (match test (y.getD · 0) (n - 1) with | .ok _ => walk read σ f n y | .error e => .done (.error e)) t p
  | 0, n, y, t, p, hf, _, len, inv, _, lay => by
    obtain rfl : n = 18 := hf
    obtain ⟨st, iv⟩ := inv _ (Fit.own y)
    rw [test_other _ (by omega) (by omega), walk, Walks]
    refine spec_mono (stage_last _ iv) fun r ⟨e, ep, es⟩ => ⟨e, ?_⟩
    rw [ep]
    exact hK _ _ _ _ lay (before_last ▸ len) (before_last ▸ st) (es ▸ before_last ▸ iv.sets)
  | f + 1, n, y, t, p, hf, h4, len, inv, wait, lay => by
    have all := spec_all (Fit.own y) fun V hV => stage_all ⟨V, σ⟩ h4 (by omega) t p (inv V hV).1 wait (inv V hV).2
    rcases e : test (y.getD · 0) (n - 1) with a | u
    · rw [Walks]
      refine spec_mono all fun r hr => ?_
      have := hr _ (Fit.own y)
      rwa [e] at this
    dsimp only
    rw [walk, Walks]
    refine spec_mono all fun r hr => ?_
    have ok : r.1 = .Ok true := by
      have := hr _ (Fit.own y)
      rw [e] at this
      exact this.1
    have now {V} (hV : Fit y V) : Go ⟨V, σ⟩ p r.2.2 (before n) (rounds n) (total (before n)) (2 ^ 26 * n) (2 ^ 26) ∧
        Inv ⟨V, σ⟩ r.2.2 (n + 1) r.2.1 := by
      have := hr V hV
      rcases e' : test V (n - 1) with a | u <;> rw [e'] at this
      · rw [ok] at this; cases this
      · exact this.2
    have few : total (rounds n) ≤ 2 ^ 24 := by
      have := total_le (before_prefix (n := n + 1) (by omega))
      have := all_few
      rw [before_succ h4, total_append] at *
      omega
    obtain ⟨go, -⟩ := now (Fit.own y)
    refine ⟨ok, by rwa [List.length_map, forms_length], spec_mono (pending_spec go.st.good) fun z hz => ?_, fun sums x hs hl => ?_⟩
    · rwa [go.st.opens, go.st.heard, forms_append, ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, List.length_map, forms_length])] at hz
    rw [List.length_map, forms_length] at hl
    have recv := spec_all (Fit.own (y ++ x)) fun V hV => by
      obtain ⟨f1, f2⟩ := hV.split
      have st := (now f1).1.st
      exact receive_spec st.good (n := x.length) (sums := sums) (by rw [st.count, st.heard, total_append, hl, Nat.add_assoc])
        ⟨(words_iff.1 hs).1, fun i hi => ((words_iff.1 hs).2 i hi).congr (by
          rw [st.heard, ← len]; exact (f2 i hi).symm)⟩
    refine spec_mono recv fun p' hp' => ?_
    refine follows hK f (n + 1) (y ++ x) r.2.1 p' (by omega) (by omega)
      (by rw [List.length_append, len, hl, before_succ h4, total_append, Nat.add_assoc]) (fun V hV => ?_)
      (fun _ => (hp' _ (Fit.own _)).2.2.2.2.2.1) ((hp' _ (Fit.own _)).2.1.layout.trans (go.later.layout.trans lay))
    obtain ⟨g, l, o, -, v, -, u, z⟩ := hp' V hV
    obtain ⟨go, iv⟩ := now hV.split.1
    have st := go.st
    rw [← before_succ h4] at st
    refine ⟨⟨g, l.layout ▸ st.layout, o.trans st.opens, fun b hb => st.used b ?_, v.trans st.count, ?_⟩, iv.mono l⟩
    · rwa [Used, u] at hb
    · have := st.size; omega

/-! ## The start -/
variable {E ε : Type} {I : engine.Engine E} {En : Wire.Engine ε ω} {seat : Seat} (B : Box I L En seat)
  (hL : LayoutIs L 95 pairs shown)
include hL
theorem small : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728 := by
  rw [hL.cts_eq, hL.pairs_len, pairs_len]; omega
theorem one_of {p : program.Program} (e : p.layout = L) : oneAt p = one := by
  rw [oneAt, e, hL.cts_eq, hL.pairs_len, pairs_len]; rfl
theorem box_sizes : B.nf = 16384 * 95 ∧ B.np = 16384 * 108 := by
  obtain ⟨r, ⟨a, b⟩, c, d⟩ := Runs.same B.products (products_spec (small hL))
  rw [hL.cts_eq, hL.pairs_len, pairs_len] at *
  omega
include B in
theorem shown_length : En.shown.length = shown.length := by
  obtain ⟨nf, np⟩ := box_sizes B hL
  obtain ⟨-, -, -, chain, lt, -⟩ := B.places
  have both {a : ℕ} (lo : 16384 * 95 ≤ a) (hi : a < 16384 * 95 + 16384 * 108) : a - B.nf ∈ En.shown ↔ a ∈ shown := by
    let i : Usize := .ofNatCore a (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)
    obtain ⟨b, h1, h2⟩ := Runs.same (B.shown i (show B.nf ≤ a by omega) (show a < B.nf + B.np by omega))
      (shown_spec hL (a := i) ⟨lo, show a < _ by rw [pairs_len]; omega⟩)
    exact h1.symm.trans h2
  refine Eq.trans ?_ (List.length_map fun a => a - B.nf)
  refine ((List.perm_ext_iff_of_nodup (List.isChain_iff_pairwise.1 chain).nodup (hL.rising.nodup.map_on fun x hx y hy e => ?_)).2
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩).length_eq
  · have := mem_shown hx; have := mem_shown hy; omega
  · have := lt a ha
    exact List.mem_map.2 ⟨B.nf + a, (both (by omega) (by omega)).1 (by rwa [Nat.add_sub_cancel_left]), Nat.add_sub_cancel_left ..⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact (both (mem_shown hx).1 (mem_shown hx).2).2 hx
theorem started_spec (ha : L.attempts.val = 0) (V) {v : alloc.vec.Vec U64} {x : List Fp} (hv : Holding v.val x)
    (len : x.length = B.nf) (least : Bool) : program.Program.new L v least ⦃ p =>
      Fresh ⟨V, fun w => if w < 16384 * 95 then x.getD w 0 else if w = one then least.toNat else 0⟩ p ∧ p.layout = L ∧
        p.holds_shares = true ∧ size p = one + 1 ⦄ := by
  have f := words_iff.1 hv
  rw [len, (box_sizes B hL).1, ← hL.cts_eq] at f
  refine spec_mono (Prog.new_spec (small hL) (by omega) V f least) fun p ⟨a, l, o, z⟩ => ⟨?_, l, o, one_of hL l ▸ z⟩
  rwa [one_of hL l, hL.cts_eq] at a
/-- After the engine's products, under any values that begin with the opened ones. -/
theorem products_at (ha : L.attempts.val = 0) {mine p y z o} (b : Wire.Began L p (Wire.started mine))
    (h : Wire.Holds B.nf B.np En.shown.length mine y z o) {V} (hV : Fit o V) :
    program.Program.take_products p y z ⦃ q => St ⟨V, shares mine⟩ q [] 0 (2 ^ 24) ∧ q.layout = L ⦄ := by
  obtain ⟨nf, np⟩ := box_sizes B hL
  obtain ⟨hz, len, m⟩ := h
  rw [shown_length B hL] at len
  have few := all_few
  have ho : Fps z.val shown.length V := len ▸ (words_iff.1 hz).congr fun i hi => (hV i hi).symm
  have go {σ₀} (f : Fresh ⟨V, σ₀⟩ p) (l : p.layout = L) (sz : size p = one + 1)
      (same : ∀ w, w < 16384 * 95 ∨ w = one → shares mine w = σ₀ w)
      (hs : if p.holds_shares then Fps y.val (16384 * pairs.length) fun i => shares mine (16384 * 95 + i) else shares mine = 0) :
      program.Program.take_products p y z ⦃ q => St ⟨V, shares mine⟩ q [] 0 (2 ^ 24) ∧ q.layout = L ⦄ := by
    have e : one = 16384 * 203 := rfl
    refine spec_mono (take_products_spec f (l ▸ hL) (one_of hL l ▸ same) hs ho (by unfold Room; omega))
      fun q ⟨g, lt, o, v, _, u, s⟩ => ⟨⟨g, (lt.layout.trans l) ▸ hL, o.trans (List.append_nil _).symm,
        fun a ha => absurd ha (u a), v, by omega⟩, lt.layout.trans l⟩
  rcases mine with _ | ⟨a, c, least⟩
  · obtain ⟨f, l, o, s⟩ := (spec_ok _).1 ((show program.Program.public L = ok p from b) ▸ public_spec (small hL) V)
    exact go f l (one_of hL l ▸ s) (fun _ _ => rfl) (by rw [o]; rfl)
  obtain ⟨v, hv, e⟩ := b
  obtain ⟨l1, l2, hy⟩ := m
  obtain ⟨f, l, o, s⟩ := (spec_ok _).1 (e ▸ started_spec B hL ha V hv l1 least)
  have e1 : one = 16384 * 203 := rfl
  refine go f l s (fun w hw => ?_) ?_
  · rcases hw with hw | rfl
    · simp only [shares]
      rw [if_pos (by omega), if_pos hw, List.getD_append _ _ _ _ (by omega)]
    · simp only [shares]
      rw [if_neg (lt_irrefl _), if_neg (show ¬ one < 16384 * 95 by omega)]
  · rw [o, if_pos rfl, pairs_len, ← np, ← l2]
    refine (words_iff.1 hy).congr fun i hi => ?_
    simp only [shares]
    rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), l1, nf, Nat.add_sub_cancel_left]
omit hL in
theorem meet : Meet := spec_mono placement_spec fun pl h => ⟨h.laid, fun E ε ω I En seat read B W => by
  refine ⟨⟨(spec_imp_exists (public_spec (small h.layout) 0)).imp fun _ a => a.1, fun v x least hv len =>
    (spec_imp_exists (started_spec B h.layout h.attempts 0 hv len least)).imp fun _ a => a.1⟩, h.tosses, fun mine p y z o b x => ?_⟩
  have len : o.length = shown.length := x.2.1.trans (shown_length B h.layout)
  refine spec_mono (spec_all (Fit.own o) fun V hV => products_at B h.layout h.attempts b x hV) fun q hq => ?_
  refine spec_mono (spec_all (Fit.own o) fun V hV => new_spec h (hq V hV).1) fun ⟨r, q'⟩ hr => ?_
  have own := hr _ (Fit.own o)
  by_cases sq : Squares (o.getD · 0)
  swap
  · rw [if_neg sq] at own
    obtain rfl : r = _ := own
    exact if_neg sq
  rw [if_pos sq] at own
  obtain ⟨s, rfl, go, -⟩ : ∃ s, r = _ ∧ _ := own
  have := follows (read := read) (σ := shares mine) (L := pl.layout)
    (K := fun s p x => B.Weighed p x.2 ∧
      (mine.isSome → graupel_keygen.program.Secrets.keep s p ⦃ y => Keeps (Wire.role mine).2 y x.1 ⦄))
    (fun s p y c lay len st sets => ⟨W _ _ lay ?_, fun some => keep_spec st sets ?_⟩) 14 4 o s q' rfl le_rfl
    (by rw [len]; rfl) (fun V hV => ?_) (fun h => absurd h (lt_irrefl _)) (go.later.layout.trans (hq _ (Fit.own o)).2)
  · rw [test_other _ (by omega) (by omega)] at this
    show Walks _ _ (run read mine o) s q'
    rw [run, if_pos sq]
    exact this
  · have e : (shown.map cell ++ forms (y.getD · 0) order).length = y.length := by
      rw [List.length_append, List.length_map, forms_length, len]
    refine weighs st.good.toFormed st.one (st.heard.trans st.count.symm) (st.opens.trans (List.map_fst_zip e.le).symm) fun i => ?_
    have lt : i.val < y.length := i.2.trans_le (List.length_zip.trans_le (min_le_right _ _))
    exact (List.getD_eq_getElem _ _ lt).trans (by simp)
  · rcases mine with _ | ⟨a, c, least⟩
    · cases some
    · simp [shares, Wire.role]
  · have := hr V hV
    by_cases sq' : Squares V
    · rw [if_pos sq'] at this
      obtain ⟨s', e, go, iv⟩ := this
      cases e
      exact ⟨go.st0.weaken (by norm_num), iv⟩
    · rw [if_neg sq'] at this
      cases this⟩
end Refine.GraupelKeygen.Program
