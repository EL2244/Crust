import Refine.GyreHelpedBatch.Proof.RelayKeys
import Refine.GyreHelpedBatch.Main.Levels
import Refine.GyreHelpedBatch.Main.Hash
import Refine.GyreHelpedBatch.Proof.KeygenRead
/-! # The coordinator of key generation: dealings, sealed lists and last messages -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] {replies : Slice (alloc.vec.Vec U8)} (hs : ∀ r ∈ replies.val, r.val.length < 2 ^ 40) {c : keygen.Committee} {w : Member}
  (hc : Committee.of c = w.c)
def dealOk (d : Committee) (p : ℕ) : ℕ → Cell → Prop := fun b x => x.1.length = d.due p b ∧ x.2 = []
omit [Wide] in
theorem due_le (d : Committee) (p b : ℕ) : d.due p b ≤ 6280 := by
  have := count_le d p
  unfold Committee.due
  cases d.helper b <;> simp
  split <;> omega
omit [Wide] in
theorem dealOk_fixed (d p) : Fixed (dealOk d p) := fun i _ _ hx hy =>
  ⟨by have := due_le d p i; unfold GyreHelped.Small; rw [hx.1]; omega, by rw [hx.2, hy.2]⟩
def IsRow (v : alloc.vec.Vec U32) (x : Cell) : Prop := Holds v.val x.1
include hc in
theorem due_spec (p b : Usize) (hp : p.val < w.c.parties) :
    (if b < c.helpers then c.sent p b else ok 0#usize) ⦃ r => r.val = w.c.due p.val b.val ⦄ := by
  obtain ⟨-, -, a3, -⟩ := Committee.fields hc
  obtain ⟨X, hX, -⟩ := (streamed ‹_›).2 ⟨0, 0, 0⟩ 0 ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  unfold Committee.due
  split
  · have lt : b.val < w.c.M := by scalar_tac
    refine spec_mono (party_sent_spec hc hX levels (w.start ⟨0, 0, 0⟩ 0) p b ⟨b, lt⟩ hp rfl) fun r h => ?_
    rw [h.1, (helper_iff w.c b.val ⟨b, lt⟩).2 rfl, Option.map_some, Option.getD_some, Party.sent, Deal.formSent]
    simp only [helper_iff, or_comm]
    split
    · rfl
    · rw [List.length_mapIdx]; exact Forms.inTurn_length ..
  · rw [Committee.helper, dif_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
include hc in
theorem read_dealing_spec (b : Slice U8) (p : Usize) (hb : b.val.length < 2 ^ 40) (hp : p.val < w.c.parties) : keygen.read_dealing c b p ⦃ z =>
    Gives (fun v x => List.Forall₂ IsRow v.val x) z
      (orMalformed (readAs (le 4 w.c.parties ++ cells ·) (Laid w.c.parties (dealOk w.c p.val)) (bytes b.val))) ⦄ := by
  have := Wide.max
  have bd := w.bounds
  unfold keygen.read_dealing
  step with parties_spec hc as ⟨n, hn⟩
  rw [← hn]
  step with new_long b hb as ⟨r0, h0⟩
  step with counted (dealOk_fixed w.c p.val) r0 n h0 (by omega) as ⟨x, r, hx⟩
  cases x with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [hx.2]; exact (spec_ok _).2 hx.1
  | Ok k =>
  simp only [branch_Ok, bind_tc_ok]
  split
  · rw [hx.1 (by scalar_tac)]; exact (spec_ok _).2 rfl
  obtain ⟨l, hr, el⟩ := hx.2 (by scalar_tac)
  rw [el]
  unfold keygen.read_dealing_loop
  refine WP.spec_bind (cells_loop (dealOk_fixed w.c p.val) _ (·.1) (·.2.2) (fun s x => List.Forall₂ IsRow s.2.1.val x) (·.2.1.val.length)
    (fun s => (s.1.bytes, s.1.at, s.2.1, s.2.2)) n _ hr rfl .nil rfl ?_ ?_) ?_
  · rintro i it it' ⟨r, row, k⟩ hi e hin hz
    simp only [keygen.read_dealing_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair] at hin hz ⊢
    refine WP.spec_bind (due_spec hc p i hp) fun j hj => ?_
    have := due_le w.c p.val i.val
    step with spec_pair (values_spec r j hin.at (by omega)) (values_inside r j hin (by omega)) as ⟨x, r2, hx, h2⟩
    cases x with
    | Err _ =>
      refine (spec_ok _).2 ⟨_, rfl, h2, by simp; omega, by simp, fun _ rest xs a _ => ?_⟩
      rw [if_neg (by simp)]
      exact fun x rest' c e => hx.2 x.1 _ (hj ▸ c.1) (a.2.2.trans (e.trans (List.append_assoc ..)))
    | Ok v =>
      obtain ⟨u, l2, u1, u2, u3, u4⟩ := hx
      simp only
      step as ⟨row1, h1⟩
      refine ⟨_, rfl, h2, by simp [h1]; omega, id, fun c rest xs a acc => ?_⟩
      rw [if_pos c]
      exact ⟨(u, []), l2, ⟨hj ▸ u2, rfl⟩, by rw [← a.2.2, u3]; simp, u4, h1 ▸ List.rel_append acc (.cons u1 .nil)⟩
  · rintro it it' ⟨r, row, k⟩ e
    simp [keygen.read_dealing_loop.body, e]
  · rintro _ ⟨⟨r', row, k⟩, rfl, g⟩
    simp only [Std.uncurry_apply_pair] at g ⊢
    split_ifs at g ⊢
    · step with whole ((dealOk_fixed _ _).apart _) g as ⟨z, hz⟩
      cases z with
      | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [hz.2]; exact (spec_ok _).2 hz.1
      | Ok _ =>
        obtain ⟨x, e1, e2⟩ := hz
        simp only [branch_Ok, bind_tc_ok]; rw [e1]; exact (spec_ok _).2 e2
    · rw [(refused g).2]; exact (spec_ok _).2 rfl
def sealOk (m : ℕ) (x : Cell) : Prop := x.1.length ∈ [0, 32, 1536] ∧ x.2.length = 32 * m
omit [Wide] in
theorem sealOk.cases {m x} (h : sealOk m x) : x.1.length = 0 ∨ x.1.length = 32 ∨ x.1.length = 1536 := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h.1
/-- The MACs of a row are the parts of 32 bytes of a string. -/
def IsMacs (m : ℕ) (v : alloc.vec.Vec (Array U8 32#usize)) (t : Bytes) : Prop := Strings v.val ((List.range m).map fun a => cut t (32 * a) 32)
omit [Wide] in
theorem IsMacs.get {m v t} (h : IsMacs m v t) {b} (hb : b < m) : b < v.val.length ∧ bytes v.val[b]!.val = cut t (32 * b) 32 := by
  have l : v.val.length = m := by simpa using congrArg List.length h
  have := congrArg (·[b]?) h
  simp only [List.getElem?_map, List.getElem?_range hb, List.getElem?_eq_getElem (l ▸ hb), Option.map_some, Option.some.injEq] at this
  exact ⟨l ▸ hb, by rw [getElem!_pos _ b (l ▸ hb)]; exact this⟩
theorem read_seal_spec [Streams] (b : Slice U8) (m : Usize) (hb : b.val.length < 2 ^ 40) (hm : m.val ≤ 128) : keygen.read_seal b m ⦃ z =>
    Gives (fun v x => Holds v.1.val x.1 ∧ IsMacs m.val v.2 x.2) z
      (orMalformed (readAs (fun x : Cell => wire x.1 ++ x.2) (sealOk m.val) (bytes b.val))) ⦄ := by
  have fx : Fixed fun _ => sealOk m.val := fun _ x y hx hy =>
    ⟨by have := hx.cases; unfold GyreHelped.Small; omega, hx.2.trans hy.2.symm⟩
  have n2 : key.N2.val = 1536 := by unfold key.N2; rfl
  unfold keygen.read_seal
  step with new_long b hb as ⟨r, hr⟩
  step with list_spec r key.N2 hr (by omega) as ⟨x, r2, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [readAs_none fun y hy e => hx.2 y.1 y.2 (by have := hy.cases; omega) e]; exact (spec_ok _).2 hx.1
  | Ok v =>
  obtain ⟨u, l, u1, u2, u3, u4⟩ := hx
  have su : Small u := by unfold GyreHelped.Small; omega
  have split_ {y : Cell} (hy : sealOk m.val y) (e : bytes b.val = wire y.1 ++ y.2) : u = y.1 ∧ l = y.2 :=
    wire_append_inj su (fx 0 y y hy hy).1 (u3.symm.trans e)
  have tail (hu : u.length ∈ [0, 32, 1536]) : (do
      let (r3, r4) ← keygen.read_macs r2 m
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | .Continue val1 => do
        let r5 ← wire.Reader.end r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | .Continue _ => ok (core.result.Result.Ok (v, val1))
        | .Break res => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res
      | .Break res => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res) ⦃ z =>
      Gives (fun v x => Holds v.1.val x.1 ∧ IsMacs m.val v.2 x.2) z
        (orMalformed (readAs (fun x : Cell => wire x.1 ++ x.2) (sealOk m.val) (bytes b.val))) ⦄ := by
    step with macs_read r2 m u4 hm as ⟨x, r4, hx⟩
    cases x with
    | Err e =>
      simp only [branch_Err, bind_tc_ok, residual_Err]
      rw [readAs_none fun y hy e => by have := hx.2; rw [(split_ hy e).2, hy.2] at this; omega]; exact (spec_ok _).2 hx.1
    | Ok t =>
      simp only [branch_Ok, bind_tc_ok]
      step with end_spec r4 hx.2.2 as ⟨z, hz⟩
      rw [hz]
      split_ifs with e
      · have ll : l.length = 32 * m.val := by have := hx.1; rw [List.drop_eq_nil_iff] at e; omega
        have := readAs_rest (fx.one 0) (x := (u, l)) ⟨hu, ll⟩ []
        rw [List.append_nil, if_pos rfl, ← u3] at this
        simp only [branch_Ok, bind_tc_ok]
        rw [this]; exact (spec_ok _).2 ⟨u1, hx.2.1⟩
      · simp only [branch_Err, bind_tc_ok, residual_Err]
        rw [readAs_none fun y hy e' => e (by rw [(split_ hy e').2, List.drop_eq_nil_iff, hy.2])]; exact (spec_ok _).2 rfl
  have lu := u1.length
  simp only [branch_Ok, bind_tc_ok, alloc.vec.Vec.is_empty]
  split
  · exact tail (by have : v.val = [] := List.isEmpty_iff.1 ‹_›; simp [← lu, this])
  have ne : v.val.length ≠ 0 := fun t => ‹¬ _› (List.isEmpty_iff.2 (List.eq_nil_of_length_eq_zero t))
  split
  · split
    · rw [readAs_none fun y hy e => by have := hy.cases; rw [← (split_ hy e).1] at this; scalar_tac]; exact (spec_ok _).2 rfl
    · exact tail (by simp only [List.mem_cons, List.not_mem_nil, or_false]; scalar_tac)
  · exact tail (by simp only [List.mem_cons, List.not_mem_nil, or_false]; scalar_tac)
include hs hc
theorem route_deals_spec (hn : replies.val.length = w.c.parties) (h : (replyOf replies.val 0).head?.map (·.val) = some 18) :
    keygen.route_deals c replies ⦃ r => Gives NextIs r (orMalformed (toHelpers w.c (replyOf replies.val) w.c.parties
      ((every w.c.parties fun p => readAs (le 4 w.c.parties ++ cells ·) (Laid w.c.parties (dealOk w.c p)) (replyOf replies.val p).tail).map
        (crossed w.c.parties w.c.M)))) ⦄ := by
  have := Wide.max
  have b := w.bounds
  obtain ⟨-, -, a3, -⟩ := Committee.fields hc
  obtain ⟨f, hf⟩ : ∃ f, f = fun p => readAs (le 4 w.c.parties ++ cells ·) (Laid w.c.parties (dealOk w.c p)) (replyOf replies.val p).tail := ⟨_, rfl⟩
  unfold keygen.route_deals toHelpers
  rw [← hf]
  step with parties_spec hc as ⟨n, en⟩
  step with same_tag_spec n keygen.DEAL (by rw [h]; unfold keygen.DEAL; rfl) as ⟨r, hr⟩
  rw [hr, hn, en]
  split
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
  have ne := Tagged.ne ‹_› h le_rfl
  simp only [branch_Ok, bind_tc_ok]
  unfold keygen.route_deals_loop0
  refine WP.spec_bind (flag_loop _ (·.2) (fun i => (f i).isSome)
    (fun k s => Got (fun v x => List.Forall₂ IsRow v.val x) (fun i => (f i).getD default) k s.1.val) (fun k s => s.1.val.length ≤ k) id _ _ rfl
    ⟨rfl, by simp⟩ (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨all, k⟩ hi e g1 g2
    simp only [keygen.route_deals_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at g1 g2 ⊢
    step with reply_at replies i (by omega) as ⟨v, v1, v2⟩
    step with after_tag v (v2 ▸ ne _ (by omega)) as ⟨s, s1, s2⟩
    refine WP.spec_bind (read_dealing_spec hc s i (small_tail (hs v v1) s2) (by omega)) fun x hx => ?_
    rw [s1, v2, show readAs _ _ (replyOf replies.val i.val).tail = f i.val by rw [hf]] at hx
    cases q : f i.val <;> rw [q] at hx <;> cases x <;> try exact hx.elim
    · exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp, by simp⟩
    · simp only
      step as ⟨a1, h1⟩
      exact ⟨_, rfl, by simp [h1]; omega, by simp, fun t => h1 ▸ (g2 t).snoc (by rw [q]; exact hx)⟩
  · rintro it it' ⟨all, k⟩ e
    simp [keygen.route_deals_loop0.body, e]
  rintro _ ⟨⟨all, k⟩, rfl, g1, g2⟩
  simp only [id, Std.uncurry_apply_pair, en] at g1 g2 ⊢
  split
  swap
  · rw [every_none fun t => ‹¬ _› (g1.2 t)]; exact (spec_ok _).2 rfl
  have P := g1.1 ‹_›
  have G := g2 ‹_›
  have laid (i) (hi : i < w.c.parties) : Laid w.c.parties (dealOk w.c i) ((f i).getD default) :=
    (readAs_some (enc := (le 4 w.c.parties ++ cells ·)) ((congrFun hf i).symm.trans (every_at P hi))).1
  rw [every_some P]
  unfold keygen.route_deals_loop1
  refine WP.spec_bind (map_loop _ (bytes ·.val) (fun j => cells ((List.range w.c.parties).map fun i => ((f i).getD default).getD j default)) 0#usize _ _
    (by simp) (by omega) (by simp) ?_ ?_) fun o ho => ?_
  · intro j it it' o hj e ho
    simp only [keygen.route_deals_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have cell (i) (hi : i < w.c.parties) := forall_get (G.2 i hi) (j := j.val) (by rw [(laid i hi).1]; omega)
    have good (i) (hi : i < w.c.parties) : dealOk w.c i j.val (((f i).getD default).getD j.val default) := by
      rw [List.getD_eq_getElem _ _ (by rw [(laid i hi).1]; omega)]; exact (laid i hi).2 _ _
    step as ⟨w0, hw⟩
    unfold keygen.route_deals_loop1_loop0
    refine WP.spec_bind (write_loop _ (fun w : wire.Writer => w.out.val) (fun i => wire (((f i).getD default).getD j.val default).1)
      n w0 (by omega) (by simp [hw]) (fun i hi => (wire_le (dealOk_fixed _ _ _ _ _ (good i (en ▸ hi)) (good i (en ▸ hi))).1).trans (by norm_num)) ?_ ?_)
      fun w1 h1 => ?_
    · intro i it it' w2 hi e hw
      simp only [keygen.route_deals_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [en] at hi
      step with vec_get all i (G.1 ▸ hi) as ⟨v, hv⟩
      step with vec_get v j (hv ▸ (cell _ hi).1) as ⟨p1, hp⟩
      have q := (cell _ hi).2
      rw [← hv, ← hp] at q
      step with put_values_spec w2 p1.deref (by omega) (by rw [deref_val]; exact q) (dealOk_fixed _ _ _ _ _ (good _ hi) (good _ hi)).1 as ⟨w1, g1⟩
      exact ⟨_, rfl, g1⟩
    · intro it it' w e
      simp [keygen.route_deals_loop1_loop0.body, e]
    · step as ⟨v, hv⟩
      step as ⟨o1, ho1⟩
      refine ⟨v, o1, rfl, ho1, ?_⟩
      rw [hv, h1, hw, cells_map, en]
      exact List.flatMap_congr fun i hi => by rw [(good i (List.mem_range.1 hi)).2, List.append_nil]
  · intro it it' o e
    simp [keygen.route_deals_loop1.body, e]
  · step with to_helpers_spec hc o (l := crossed w.c.parties w.c.M fun i => (f i).getD default)
      (by simpa [owned, crossed, List.range_eq_range', a3] using ho) (by simp [crossed]) as ⟨u, hu⟩
    exact hu
theorem route_seals_spec [Streams] (hn : replies.val.length = w.c.parties) (h : (replyOf replies.val 0).head?.map (·.val) = some 20) :
    keygen.route_seals c replies ⦃ r => Gives NextIs r (orMalformed (toHelpers w.c (replyOf replies.val) w.c.M
      (((every w.c.M fun a => readAs (fun x : Cell => wire x.1 ++ x.2) (sealOk w.c.M) (replyOf replies.val a).tail).filter
        fun x => ∀ a < w.c.M, (x a).1.length = (x 0).1.length).map
        fun x => (List.range w.c.M).map fun b => cells ((List.range w.c.M).map fun a => ((x a).1, cut (x a).2 (32 * b) 32))))) ⦄ := by
  have := Wide.max
  have b := w.bounds
  obtain ⟨-, -, a3, -⟩ := Committee.fields hc
  obtain ⟨f, hf⟩ : ∃ f, f = fun a => readAs (fun x : Cell => wire x.1 ++ x.2) (sealOk w.c.M) (replyOf replies.val a).tail := ⟨_, rfl⟩
  unfold keygen.route_seals toHelpers
  rw [← hf]
  step with same_tag_spec c.helpers keygen.SEAL (by rw [h]; unfold keygen.SEAL; rfl) as ⟨r, hr⟩
  rw [hr, hn, a3]
  split
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
  have ne := Tagged.ne ‹_› h (by omega)
  simp only [branch_Ok, bind_tc_ok]
  unfold keygen.route_seals_loop0
  refine WP.spec_bind (flag_loop _ (·.2.2) (fun i => (f i).isSome)
    (fun k s => Got IsRow (fun i => (f i).getD default) k s.1.val ∧ Got (fun v x => IsMacs w.c.M v x.2) (fun i => (f i).getD default) k s.2.1.val)
    (fun k s => s.1.val.length + s.2.1.val.length ≤ 2 * k) id _ _ rfl ⟨⟨rfl, by simp⟩, rfl, by simp⟩ (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨ls, ms, k⟩ hi e g1 g2
    simp only [keygen.route_seals_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at g1 g2 ⊢
    step with reply_at replies i (by omega) as ⟨v, v1, v2⟩
    step with after_tag v (v2 ▸ ne _ (by omega)) as ⟨s, s1, s2⟩
    refine WP.spec_bind (read_seal_spec s c.helpers (small_tail (hs v v1) s2) (by omega)) fun x hx => ?_
    rw [s1, v2, a3, show readAs _ _ (replyOf replies.val i.val).tail = f i.val by rw [hf]] at hx
    cases q : f i.val <;> rw [q] at hx <;> cases x <;> try exact hx.elim
    · exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp, by simp⟩
    · rename_i y p
      obtain ⟨p1, p2⟩ := p
      simp only
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      exact ⟨_, rfl, by simp [h1, h2]; omega, by simp, fun t => ⟨h1 ▸ (g2 t).1.snoc (by rw [q]; exact hx.1), h2 ▸ (g2 t).2.snoc (by rw [q]; exact hx.2)⟩⟩
  · rintro it it' ⟨ls, ms, k⟩ e
    simp [keygen.route_seals_loop0.body, e]
  rintro _ ⟨⟨ls, ms, k⟩, rfl, g1, g2⟩
  simp only [id, Std.uncurry_apply_pair, a3] at g1 g2 ⊢
  split
  swap
  · rw [every_none fun t => ‹¬ _› (g1.2 t)]; exact (spec_ok _).2 rfl
  have P := g1.1 ‹_›
  obtain ⟨G, G'⟩ := g2 ‹_›
  have sm (i) (hi : i < w.c.M) : Small ((f i).getD default).1 := by
    have := (readAs_some (enc := fun x : Cell => wire x.1 ++ x.2) ((congrFun hf i).symm.trans (every_at P hi))).1.cases
    unfold GyreHelped.Small; omega
  rw [every_some P, Option.filter_some]
  unfold keygen.route_seals_loop1
  refine WP.spec_bind (test_loop _ (fun a => ((f a).getD default).1.length = ((f 0).getD default).1.length) _ ?_ ?_) fun k2 g3 => ?_
  · intro i it it' k hi e
    simp only [keygen.route_seals_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step with vec_get ls i (by rw [G.1]; omega) as ⟨v, hv⟩
      step with vec_get ls 0#usize (by rw [G.1]; simp; omega) as ⟨u, hu⟩
      have l1 : v.val.length = _ := hv ▸ Holds.length (G.2 i.val (by omega))
      have l0 : u.val.length = _ := hu ▸ Holds.length (G.2 0 (by omega))
      exact ⟨_, rfl, by rw [← l1, ← l0, decide_eq_true_eq, UScalar.eq_equiv]; simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' k e
    simp [keygen.route_seals_loop1.body, e]
  rw [a3] at g3
  split
  swap
  · rw [if_neg fun t => ‹¬ _› (g3.2 (of_decide_eq_true t))]; exact (spec_ok _).2 rfl
  rw [if_pos (decide_eq_true (g3.1 ‹_›))]
  unfold keygen.route_seals_loop2
  refine WP.spec_bind (map_loop _ (bytes ·.val) (fun j => cells ((List.range w.c.M).map fun a => (((f a).getD default).1,
    cut ((f a).getD default).2 (32 * j) 32))) 0#usize _ _ (by simp) (by omega) (by simp) ?_ ?_) fun o ho => ?_
  · intro j it it' o hj e ho
    simp only [keygen.route_seals_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w0, hw⟩
    unfold keygen.route_seals_loop2_loop0
    refine WP.spec_bind (write_loop _ (fun w : wire.Writer => w.out.val) (fun a => wire ((f a).getD default).1 ++ cut ((f a).getD default).2 (32 * j.val) 32)
      c.helpers w0 (by omega) (by simp [hw]) (fun i hi => ?_) ?_ ?_) fun w1 h1 => ?_
    · rw [List.length_append]; exact (Nat.add_le_add (wire_le (sm i (a3 ▸ hi))) (cut_le ..)).trans (by norm_num)
    · intro i it it' w2 hi e hw
      simp only [keygen.route_seals_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [a3] at hi hj
      step with vec_get ls i (G.1 ▸ hi) as ⟨v, hv⟩
      step with put_values_spec w2 v.deref (by omega) (by rw [deref_val, hv]; exact G.2 _ hi) (sm _ hi) as ⟨w3, q1⟩
      have l1 : w3.out.val.length ≤ w2.out.val.length + 2 ^ 35 := by
        rw [← bytes_length, q1, List.length_append, bytes_length]; exact Nat.add_le_add_left (wire_le (sm _ hi)) _
      step with vec_get ms i (G'.1 ▸ hi) as ⟨u, hu⟩
      obtain ⟨c1, c2⟩ := IsMacs.get (hu ▸ G'.2 _ hi) hj
      step with vec_get u j c1 as ⟨d, hd⟩
      simp only [Std.lift, bind_tc_ok]
      step with put_bytes_spec w3 d.to_slice (by omega) (by simp) as ⟨w4, q2⟩
      exact ⟨_, rfl, by rw [q2, q1, to_slice_val, hd, c2, List.append_assoc]⟩
    · intro it it' w e
      simp [keygen.route_seals_loop2_loop0.body, e]
    · step as ⟨v, hv⟩
      step as ⟨o1, ho1⟩
      exact ⟨v, o1, rfl, ho1, by rw [hv, h1, hw, cells_map, a3]; rfl⟩
  · intro it it' o e
    simp [keygen.route_seals_loop2.body, e]
  · step with to_helpers_spec hc o (l := (List.range w.c.M).map fun b => cells ((List.range w.c.M).map fun a => (((f a).getD default).1,
      cut ((f a).getD default).2 (32 * b) 32))) (by simpa [owned, List.range_eq_range', a3] using ho) (by simp) as ⟨u, hu⟩
    exact hu
end Refine.GyreHelpedBatch.Relay
