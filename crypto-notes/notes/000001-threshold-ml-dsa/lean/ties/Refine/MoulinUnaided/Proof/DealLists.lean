import Refine.MoulinUnaided.Proof.ToolsCode
import Refine.MoulinUnaided.Proof.StoredCode
import Refine.MoulinUnaided.Proof.Uniform
import Refine.MoulinUnaided.Proof.Sharing
import Refine.MoulinUnaided.Proof.SignSteps
/-! # src/deal.rs: lists of values, and the test on dealt shares -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

theorem readMod_length (m : ℕ) (y : Bytes) : (readMod m y).length = 8 * y.length / bitsOf m := by simp [readMod, unpack]
theorem packed_length {m : ℕ} (v : List (ZMod m)) : (packMod v).length = (v.length * bitsOf m + 7) / 8 := by simp [packMod, pack]
theorem Holding.below {ty m n} {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) (hn : v.length = n) :
    Below m l fun i : Fin n => v.getD i 0 := by
  subst hn
  exact h.trans (List.ext_getElem (by simp) fun i _ b => by simp [List.getD_eq_getElem _ _ (show i < v.length by simpa using b)])
theorem one_entry_length {l : Landed} {i j f s} (hf : l.fields[i]? = some (plain .listed [f] s .all))
    (hc : (l.common.getD i []).length = (l.parties.places s).length * f.len) (hj : j ∈ l.parties.places s) :
    (l.entry i j).length = f.len := by
  have lt := List.idxOf_lt_length_of_mem hj
  have e : ((l.parties.places s).map fun k => len ((plain .listed [f] s .all).entryOf l.parties k)) =
      List.replicate (l.parties.places s).length f.len := by
    rw [← List.map_const']; exact List.map_congr_left fun k _ => by simp [Field.entryOf, plain, len]
  rw [Landed.entry, hf]
  show ((cut (List.map _ (l.parties.places s)) _).getD ((l.parties.places s).idxOf j) []).length = _
  rw [e, cut_getD, List.take_replicate, List.sum_replicate, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_replicate,
    List.length_take, List.length_drop, hc, min_eq_left lt.le, smul_eq_mul, ← Nat.sub_mul]
  exact min_eq_left (Nat.le_mul_of_pos_left _ (by omega))
theorem listed_length {ch : Chan} {l : Landed} {i f s} (h : l.Formed ch) (hf : l.fields[i]? = some (plain .listed [f] s .all)) :
    (l.common.getD i []).length = len ((plain .listed [f] s .all).common l.parties) ∧
      (l.common.getD i []).length = (l.parties.places s).length * f.len := by
  have a := ((h.2 i _ hf).1 fun _ => .inr (by simp [plain])).1
  rw [← h.1] at a
  refine ⟨a, a.trans ?_⟩
  show len ((l.parties.places s).flatMap _) = _
  induction l.parties.places s with
  | nil => simp [len]
  | cons k t ih => simp only [len, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons] at ih ⊢
                   rw [ih]; simp [Field.entryOf, plain]; ring
theorem summed_length {ch : Chan} {l : Landed} {i n d} (h : l.Formed ch) (hf : l.fields[i]? = some ⟨.summed, [.mod P n], [.mod P n], .signers, d⟩)
    (read : ch.party → ¬ ch.parties.IsNew ch.place ∨ d ≠ .signers) :
    (l.common.getD i []).length = (n * 44 + 7) / 8 ∧ (l.values P i).length = n := by
  have a := ((h.2 i _ hf).1 read).1
  have e : (l.common.getD i []).length = (n * 44 + 7) / 8 := by
    rw [a]; simp [Field.common, Form.summed, Form.mod, len, Form.len, bitsOf_P]
  exact ⟨e, by rw [Landed.values, readMod_length, e, bitsOf_P]; omega⟩

variable [X : Ext] (w : Wide) {ch : Chan} {L : channel.Landed} {l : Landed} {fs : List Field}
include w
theorem listed_of {ty} {I : moulin_core.field.Scalar (UScalar ty)} {m c : ℕ}
    (read : ∀ (y : Slice U8) (out : alloc.vec.Vec _) v, Holding out.val v → 8 * y.val.length + 64 ≤ Usize.max →
      out.val.length + y.val.length ≤ Usize.max → moulin_core.pack.read_into I y out ⦃ r => Holding r.val (v ++ readMod m (bytes y.val)) ⦄)
    (small : (Form.mod m c).len ≤ 64 ∧ c ≤ 64) (count : 8 * (Form.mod m c).len / bitsOf m = c) {i : Usize} {s}
    (hl : Heard ch fs L l) (hf : fs[i.val]? = some (plain .listed [.mod m c] s .all)) :
    channel.Landed.listed I L i ⦃ v => Holding v.val (l.listed m i) ∧ v.val.length = c * (ch.parties.places s).length ⦄ := by
  obtain ⟨h, formed, rfl⟩ := hl
  obtain ⟨c1, c2⟩ := listed_length formed hf
  obtain ⟨hi, ef⟩ := List.getElem?_eq_some_iff.1 hf
  have hi' : i.val < L.fields.val.length := h.fields.size ▸ hi
  unfold Wide at w
  unfold channel.Landed.listed channel.Landed.listed_loop
  step as ⟨f, e⟩
  have src : sideOf f.from = s := congrArg Field.src ((e ▸ h.fields.get hi' : fieldOf f = _).trans ef)
  refine spec_bind (places_spec ⟨h.parties, h.fine⟩ f.from) fun ⟨a, b⟩ ⟨r1, r2, r3⟩ => ?_
  dsimp only at r1 r2 r3
  rw [src] at r3
  rw [Landed.listed, hf, ← formed.1]
  simp only [Option.map_some, Option.getD_some, plain, r3]
  refine index_loop _ (fun k (v : alloc.vec.Vec _) => a.val ≤ k ∧ v.val.length = c * (k - a.val) ∧
    Holding v.val ((List.range' a.val (k - a.val)).flatMap fun j => readMod m (l.entry i j))) _ _ _ _ r1
    ⟨le_rfl, by simp, by simp [Holding, nats]⟩ ?_ ?_
  · rintro j it it' v hj e ⟨lo, n, hv⟩
    simp only [channel.Landed.listed_loop.body, e, bind_tc_ok]
    have mem : j.val ∈ l.parties.places s := by rw [r3, List.mem_range'_1]; omega
    refine spec_bind (entry_spec (by unfold Wide; exact w) h hf trivial c1 mem) fun y hy => ?_
    have ly : y.val.length = (Form.mod m c).len := by rw [← one_entry_length hf c2 mem, ← hy, bytes_length]
    have : c * (j.val - a.val) ≤ 64 * 256 := Nat.mul_le_mul small.2 (by omega)
    refine spec_bind (read y v _ hv (by omega) (by omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [hv'.length, List.length_append, ← hv.length, n, readMod_length, bytes_length, ly, count,
        show j.val + 1 - a.val = j.val - a.val + 1 by omega, Nat.mul_succ]
    · rw [show j.val + 1 - a.val = j.val - a.val + 1 by omega, List.range'_concat, List.flatMap_append,
        show a.val + 1 * (j.val - a.val) = j.val by omega, List.flatMap_singleton, ← hy]
      exact hv'
  · rintro it it' v e ⟨-, n, hv⟩
    simp only [channel.Landed.listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv, by rw [n, List.length_range']⟩
theorem tests_p : rounds.TESTS_P.val = 6 := by unfold rounds.TESTS_P placement.DEAL_SUMS; rfl
theorem test_degree_of {s k} (hl : Heard ch (dealFields s k) L l) {t : Usize} (ht : t.val ≤ (ch.parties.places s).length)
    (few : (ch.parties.places s).length ≤ 128) : deal.test_degree L t ⦃ r => Ends (fun _ _ => True) r (testDegree l t.val) ⦄ := by
  have big := usize_big
  obtain ⟨a1, a2⟩ := summed_length (i := 0) (n := 6) hl.2.1 (by rw [hl.2.2]; rfl) fun _ => .inr (by simp)
  unfold deal.test_degree
  refine spec_bind (values_p w hl.1 (i := 0#usize) (by rw [hl.2.2]; simp [dealFields]) (a1.trans_lt (by norm_num)))
    fun p hp => ?_
  refine spec_bind (listed_of w (c := 6) (fun y o v a b c => read_into_p y a b c) (by simp [Form.mod, Form.len, bitsOf_P])
    (by simp [Form.mod, Form.len, bitsOf_P]) hl (i := 1#usize) rfl) fun v ⟨hv, lv⟩ => ?_
  have lp : p.val.length = 6 := hp.length.trans a2
  refine spec_bind (extend_spec' _ (fun _ => rfl) p _ (by simp; omega)) fun u hu => ?_
  have hy : Holding u.val (l.values P 0 ++ l.listed P 1) := by rw [hu, deref_val]; exact hp.append hv
  set y := l.values P 0 ++ l.listed P 1
  set n := (ch.parties.places s).length
  have ly : y.length = (n + 1) * 6 := by rw [← hy.length, hu]; simp; omega
  have hb : Below P u.val (flat fun (i : Fin (n + 1)) (k : Fin 6) => y.getD (6 * i + k) 0) := by
    have := hy.below ly
    rwa [show (fun i : Fin ((n + 1) * 6) => y.getD i 0) = flat fun (i : Fin (n + 1)) (k : Fin 6) => y.getD (6 * i + k) 0 from
      funext fun i => congrArg (y.getD · 0) (Nat.div_add_mod i.val 6).symm] at this
  refine spec_bind (low_degree_spec laws_p hb (tests_p w) (by omega) (by norm_num; omega)) fun b hb => ?_
  have iff : b = true ↔ ∀ k < 6, ∃ f : Polynomial Fp, f.degree < t.val ∧ ∀ i < y.length / 6, f.eval (i : Fp) = y.getD (6 * i + k) 0 := by
    rw [hb, show y.length / 6 = n + 1 by omega]
    exact ⟨fun h k hk => let ⟨f, a, c⟩ := h ⟨k, hk⟩; ⟨f, a, fun i hi => c ⟨i, hi⟩⟩,
      fun h k => let ⟨f, a, c⟩ := h k k.2; ⟨f, a, fun i => c i i.2⟩⟩
  rw [check_eq, testDegree, check]
  cases b
  · rw [if_neg fun c => Bool.false_ne_true (iff.2 c)]; exact (spec_ok _).2 rfl
  · rw [if_pos (iff.1 rfl)]; exact (spec_ok _).2 trivial
theorem receive_test_of {s k p} {Q : List Fp → program.Program → Prop} (hl : Heard ch (dealFields s k) L l) (old : ch.party → ¬ ch.parties.IsNew ch.place)
    (h : ∀ (y : Slice U64) v, Holding y.val v → v.length = 6 + k → program.Program.receive p y ⦃ Q v ⦄) :
    deal.receive_test p L ⦃ Q (l.values P 0 ++ l.values P 2) ⦄ := by
  obtain ⟨a1, a2⟩ := summed_length (i := 0) (n := 6) hl.2.1 (by rw [hl.2.2]; rfl) fun _ => .inr (by simp)
  obtain ⟨b1, b2⟩ := summed_length (i := 2) (n := k) hl.2.1 (by rw [hl.2.2]; rfl) fun c => .inl (old c)
  have sane : k ≤ 2 ^ 28 := ((hl.1.fields.fine (.values k) (by rw [hl.2.2]; simp [dealFields])).2.2.1 (.mod P k) (by simp [Field.values])).1
  have big := usize_big
  unfold deal.receive_test
  refine spec_bind (values_p w hl.1 (i := 0#usize) (by rw [hl.2.2]; simp [dealFields]) (a1.trans_lt (by norm_num)))
    fun u hu => ?_
  refine spec_bind (values_p w hl.1 (i := 2#usize) (by rw [hl.2.2]; simp [dealFields]) (b1.trans_lt (by omega))) fun v hv => ?_
  have lu : u.val.length = 6 := hu.length.trans a2
  have lv : v.val.length = k := hv.length.trans b2
  refine spec_bind (extend_spec' _ (fun _ => rfl) u _ (by simp; omega)) fun z hz => h _ _ ?_ (by simp [a2, b2])
  rw [deref_val, hz, deref_val]; exact hu.append hv
theorem test_round_of (hf : ch.parties.Fine) {x : Slice U64} {v} (hx : Holding x.val v) (hv : 6 ≤ v.length ∧ v.length ≤ 2 ^ 24) (s)
    {y : alloc.vec.Vec U8} (hy : ch.party → ch.place ∈ ch.parties.places (sideOf s) → y.val.length = 33) :
    deal.test_round x s y ⦃ r => RoundIs r ch (testRound v (sideOf s) (bytes y.val)) ⦄ := by
  have big := usize_big
  have t3 := tests_p w
  have lx := hx.length
  unfold deal.test_round channel.Round.new
  step as ⟨a, ha⟩
  have ha' : Holding a.val (v.take 6) := by rw [ha, t3]; simpa [Holding, nats, List.map_take, List.slice] using congrArg (List.take 6) hx
  refine spec_bind (write_values_p ha' (by simp; omega)) fun u hu => ?_
  step as ⟨b, hb⟩
  have hb' : Holding b.val (v.drop 6) := by rw [hb, t3]; simpa [Holding, nats, List.map_drop] using congrArg (List.drop 6) hx
  refine spec_bind (write_values_p hb' (by simp; omega)) fun u' hu' => ?_
  simp only [Std.lift, bind_tc_ok]
  step as ⟨k, hk⟩
  have ek : k.val = v.length - 6 := by rw [hk, t3, ← lx]; simp
  refine spec_bind (deal_test_spec w hf s (by omega)) fun f hfs => (spec_ok _).2 ⟨by rw [ek] at hfs; exact hfs, ?_, ?_⟩
  · simp [testRound, owned, alloc.slice.Slice.into_vec, hu, hu']
  · refine .cons (fun _ m => ?_) (.cons (fun p m => ?_) (.cons (fun _ m => ?_) .nil))
    · simp only [toAll, plain] at m ⊢; simp [Field.sent, m, Field.entryOf, len, Form.len, Form.mod, packed_length, hv.1]
    · simp only [plain] at m ⊢; simp [Field.sent, m, Field.entryOf, len, Form.len, Form.mod, hy p m, bitsOf_P]
    · simp only [Field.values] at m ⊢; simp [Field.sent, m, Field.entryOf, len, Form.len, Form.mod, packed_length]
end Refine.MoulinUnaided.Wire
