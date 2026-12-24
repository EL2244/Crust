import Refine.GyreHelpedBatch.Proof.RelayLong
/-! # The coordinator of key generation: last messages, and the claims -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] [X : Streams] {replies : Slice (alloc.vec.Vec U8)} (hs : ∀ r ∈ replies.val, r.val.length < 2 ^ 40) {c : keygen.Committee} {w : Member}
  (hc : Committee.of c = w.c)
omit [Wide] X in
theorem handed_le (w : Member) : w.c.handed < 2 ^ 23 := by have := w.bounds; unfold Committee.handed; omega
omit [Wide] X in
theorem last_fixed (w : Member) (a : ℕ) : Fixed (w.c.Last a) := fun i x y hx hy => by
  have := handed_le w
  unfold GyreHelped.Small
  match i with
  | 0 => exact ⟨by rw [hx.1]; norm_num, hx.2.trans hy.2.symm⟩
  | 1 => exact ⟨by rw [hx.1]; omega, by rw [hx.2, hy.2]⟩
  | j + 2 => exact ⟨by rw [hx.1]; split <;> omega, hx.2.trans hy.2.symm⟩
instance : Inhabited keygen.HandOff := ⟨⟨.new _, .new _, .new _⟩⟩
/-- The lists and MACs for the holders. -/
def IsHand (l : alloc.vec.Vec (alloc.vec.Vec U32)) (t : alloc.vec.Vec (Array U8 32#usize)) (x : List Cell) : Prop :=
  List.Forall₂ IsRow l.val x ∧ List.Forall₂ (fun (d : Array U8 32#usize) (y : Cell) => bytes d.val = y.2) t.val x
omit X in
include hc in
theorem read_hand_spec (a : Usize) (ha : a.val < 2 ^ 32) (r : wire.Reader) {b} (hr : At r b) : keygen.read_hand c a r ⦃ z r' =>
    GyreHelped.Reads (fun h x => Holds h.points.val (x.getD 0 default).1 ∧ IsHand h.lists h.tags x.tail)
      (Laid (w.c.N + 1) fun i => w.c.Last a.val (i + 1)) cells b z r' ⦄ := by
  have := Wide.max
  have bd := w.bounds
  have hh := handed_le w
  obtain ⟨a1, a2, -⟩ := Committee.fields hc
  have fx : Fixed fun j => w.c.Last a.val (j + 2) := fun j => last_fixed w a.val (j + 2)
  unfold keygen.read_hand
  step with handed_spec hc as ⟨len, hl⟩
  step with Forms.mask_seeds_spec c.holders c.threshold a (by omega) (by omega) (by omega) ha as ⟨seeds, hsd⟩
  step with values_spec r len hr (by omega) as ⟨x, r2, hx⟩
  have parts {y : List Cell} (hy : Laid (w.c.N + 1) (fun i => w.c.Last a.val (i + 1)) y) : ∃ y0 ys, y = (y0, []) :: ys ∧ y0.length = len.val ∧
      Laid w.c.N (fun j => w.c.Last a.val (j + 2)) ys := by
    obtain ⟨⟨y0, t⟩, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hy.1
    obtain ⟨e1, e2⟩ := hy.2 0 (by simp)
    obtain rfl : t = [] := e2
    exact ⟨y0, ys, rfl, e1.trans hl.symm, by simpa using hy.1, fun i hi => hy.2 (i + 1) (by simpa using hi)⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    refine ⟨hx.1, fun y rest hy e => ?_⟩
    obtain ⟨y0, ys, rfl, l, -⟩ := parts hy
    exact hx.2 y0 _ l (by rw [e, cells_cons]; simp; rfl)
  | Ok v =>
  obtain ⟨u, l, u1, u2, u3, u4⟩ := hx
  simp only [branch_Ok, bind_tc_ok]
  unfold keygen.read_hand_loop
  refine WP.spec_bind (cells_loop fx _ (·.1) (·.2.2.2) (fun s x => IsHand s.2.1 s.2.2.1 x) (fun s => max s.2.1.val.length s.2.2.1.val.length)
    (fun s => (s.1.bytes, s.1.at, s.2.1, s.2.2.1, s.2.2.2)) c.holders _ u4 rfl ⟨.nil, .nil⟩ rfl ?_ ?_) ?_
  · rintro i it it' ⟨r, ls, ts, k⟩ hi e hin hz
    simp only [keygen.read_hand_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, max_le_iff] at hin hz ⊢
    have lt : i.val < w.c.N := a1 ▸ hi
    refine WP.spec_bind (Forms.is_seeded_spec (M := w.c.N) (c := cycle w.c.N a w.c.T) seeds.deref (by rw [deref_val, hsd, a1, a2]) ⟨i, lt⟩ i rfl)
      fun s hs => ?_
    have mem : s = true ↔ ∃ j ∈ Deal.maskSeeds w.c.N w.c.T a.val, j.val = i.val :=
      (hs.trans (Forms.mem_cycle (by omega) _)).trans ⟨fun h => ⟨_, h, rfl⟩, fun ⟨j, h, e⟩ => by rwa [show (⟨i, lt⟩ : Fin w.c.N) = j from Fin.ext e.symm]⟩
    have both (n : Usize) (hn : n.val = if ∃ j ∈ Deal.maskSeeds w.c.N w.c.T a.val, j.val = i.val then 0 else w.c.handed) : (do
        let (r1, r2) ← r.values n
        let (r3, r4) ← r2.short
        match r1 with
        | .Ok list => match r3 with
          | .Ok tag => do
            let lists1 ← ls.push list
            let tags1 ← ts.push tag
            ok (ControlFlow.cont (it', r4, lists1, tags1, k))
          | .Err _ => ok (ControlFlow.cont (it', r4, ls, ts, false))
        | .Err _ => ok (ControlFlow.cont (it', r4, ls, ts, false)) : Result (ControlFlow _ (Slice U8 × Usize × alloc.vec.Vec (alloc.vec.Vec U32) ×
          alloc.vec.Vec (Array U8 32#usize) × Bool))) ⦃ z => ∃ s' : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool,
        z = .cont (it', s') ∧ Inside s'.1 ∧ (s'.2.1.val.length ≤ i.val + 1 ∧ s'.2.2.1.val.length ≤ i.val + 1) ∧ (k = false → s'.2.2.2 = false) ∧
        (k = true → ∀ rest xs, At r rest → IsHand ls ts xs → if s'.2.2.2 = true then ∃ x rest', w.c.Last a.val (i.val + 2) x ∧
          rest = wire x.1 ++ x.2 ++ rest' ∧ At s'.1 rest' ∧ IsHand s'.2.1 s'.2.2.1 (xs ++ [x])
          else ∀ x rest', w.c.Last a.val (i.val + 2) x → rest ≠ wire x.1 ++ x.2 ++ rest') ⦄ := by
      have sn : n.val < 2 ^ 32 := by rw [hn]; split <;> omega
      refine WP.spec_bind (spec_pair (values_spec r n hin.at sn) (values_inside r n hin sn)) ?_
      rintro ⟨x, r2⟩ ⟨hx, h2⟩
      refine WP.spec_bind (spec_pair (short_spec r2 h2.at) (short_inside r2 h2)) ?_
      rintro ⟨y, r4⟩ ⟨hy, h4⟩
      cases x with
      | Err _ =>
        refine (spec_ok _).2 ⟨_, rfl, h4, ⟨by simp; omega, by simp; omega⟩, by simp, fun _ rest xs g _ => ?_⟩
        rw [if_neg (by simp)]
        exact fun x rest' c e => hx.2 x.1 _ (c.1.trans hn.symm) (g.2.2.trans (e.trans (List.append_assoc ..)))
      | Ok v =>
        obtain ⟨u, l2, u1, u2, u3, u4⟩ := hx
        rw [u4.2.2] at hy
        cases y with
        | Err _ =>
          refine (spec_ok _).2 ⟨_, rfl, h4, ⟨by simp; omega, by simp; omega⟩, by simp, fun _ rest xs g _ => ?_⟩
          rw [if_neg (by simp)]
          intro x rest' c e
          exact hy.2 x.2 _ c.2 (wire_append_inj (by unfold GyreHelped.Small; omega) (fx i x x c c).1
            (u3.symm.trans (g.2.2.trans (e.trans (List.append_assoc ..))))).2
        | Ok d =>
          obtain ⟨t, l4, t1, t2, t3, t4⟩ := hy
          simp only [Std.uncurry_apply_pair]
          refine WP.spec_bind (alloc.vec.Vec.push_spec ls v (by omega)) fun l1 h1 => ?_
          refine WP.spec_bind (alloc.vec.Vec.push_spec ts d (by omega)) fun l2 h2 => ?_
          refine (spec_ok _).2 ⟨_, rfl, h4, ⟨by simp [h1]; omega, by simp [h2]; omega⟩, id, fun c rest xs g acc => ?_⟩
          rw [if_pos c]
          exact ⟨(u, t), l4, ⟨u2.trans hn, t2⟩, by rw [← g.2.2, u3, t3]; simp, t4,
            h1 ▸ List.rel_append acc.1 (.cons u1 .nil), h2 ▸ List.rel_append acc.2 (.cons t1 .nil)⟩
    split
    · exact both 0#usize (by rw [if_pos (mem.1 ‹_›)]; rfl)
    · exact both len (by rw [if_neg fun t => ‹¬ _› (mem.2 t), hl])
  · rintro it it' ⟨r, ls, ts, k⟩ e
    simp [keygen.read_hand_loop.body, e]
  · rintro _ ⟨⟨r', ls, ts, k⟩, rfl, g⟩
    simp only [Std.uncurry_apply_pair, a1] at g ⊢
    split_ifs at g ⊢
    · obtain ⟨xs, rest, g1, g2, g3, g4⟩ := g
      refine (spec_ok _).2 ⟨(u, []) :: xs, rest, ⟨u1, g1⟩, ⟨by simp [g2.1], fun i hi => ?_⟩, by rw [u3, g3, cells_cons]; simp, g4⟩
      cases i with
      | zero => exact ⟨u2.trans hl, rfl⟩
      | succ i => exact g2.2 i (by simpa using hi)
    · refine (spec_ok _).2 ⟨rfl, fun y rest hy e => ?_⟩
      obtain ⟨y0, ys, rfl, ly, hys⟩ := parts hy
      rw [cells_cons, List.append_nil, List.append_assoc, u3] at e
      exact g.2 ys rest hys (wire_append_inj (by unfold GyreHelped.Small; omega) (show y0.length < _ by omega) e).2
/-- What a helper's last reply holds. -/
def lastOf (d : Committee) (a : ℕ) (b : Bytes) : Option (List Cell) :=
  if d.shared then (if b.length = 32 * d.M then some [] else none)
  else if 32 * d.M + 32 ≤ b.length then readAs cells (Laid (d.N + 2) (d.Last a)) (b.drop (32 * d.M + 32)) else none
include hc in
theorem read_final_spec (a : Usize) (ha : a.val < 2 ^ 32) (b : Slice U8) (hb : b.val.length < 2 ^ 40) : keygen.read_final c a b ⦃ z =>
    Gives (fun v x => IsMacs w.c.M v.1 (bytes b.val) ∧ (w.c.shared = false → Holds v.2.points.val (x.getD 1 default).1 ∧
      IsHand v.2.lists v.2.tags (x.drop 2))) z (orMalformed (lastOf w.c a.val (bytes b.val))) ⦄ := by
  have bd := w.bounds
  obtain ⟨-, -, a3, -, -, -, a7⟩ := Committee.fields hc
  have n2 : key.N2.val = 1536 := by unfold key.N2; rfl
  unfold keygen.read_final lastOf
  step with new_long b hb as ⟨r, hr⟩
  step with macs_read r c.helpers hr (by omega) as ⟨x, r2, hx⟩
  rw [a3] at hx
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    have := hx.2
    rw [if_neg (show ¬ _ = 32 * w.c.M by omega), if_neg (show ¬ 32 * w.c.M + 32 ≤ _ by omega), ite_self]
    exact (spec_ok _).2 hx.1
  | Ok ms =>
  obtain ⟨m1, m2, m3⟩ := hx
  simp only [branch_Ok, bind_tc_ok, a7]
  split
  · step with end_spec r2 m3 as ⟨z, hz⟩
    rw [hz]
    simp only [List.drop_eq_nil_iff]
    by_cases e : (bytes b.val).length = 32 * w.c.M
    · rw [if_pos e.le, if_pos e]
      simp only [branch_Ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨m2, fun t => by simp [*] at t⟩
    · rw [if_neg (by omega), if_neg e]
      simp only [branch_Err, bind_tc_ok, residual_Err]
      exact (spec_ok _).2 rfl
  step with short_spec r2 m3 as ⟨x, r4, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [if_neg fun t => hx.2 (((bytes b.val).drop (32 * w.c.M)).take 32) _ (by beta_reduce; rw [List.length_take, List.length_drop]; omega)
      (List.take_append_drop 32 _).symm]
    exact (spec_ok _).2 hx.1
  | Ok _ =>
  obtain ⟨rho, l1, -, e2, e3, e4⟩ := hx
  have ll := congrArg List.length e3
  rw [List.length_drop, List.length_append, id, e2] at ll
  have d1 : (bytes b.val).drop (32 * w.c.M + 32) = l1 := by rw [← List.drop_drop, e3]; exact List.drop_left' e2
  rw [if_pos (by omega), d1]
  have parts {y : List Cell} (hy : Laid (w.c.N + 2) (w.c.Last a.val) y) : ∃ y0 ys, y = y0 :: ys ∧ w.c.Last a.val 0 y0 ∧
      Laid (w.c.N + 1) (fun j => w.c.Last a.val (j + 1)) ys := by
    obtain ⟨y0, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hy.1
    exact ⟨y0, ys, rfl, hy.2 0 (by simp), by simpa using hy.1, fun i hi => hy.2 (i + 1) (by simpa using hi)⟩
  simp only [branch_Ok, bind_tc_ok]
  step with values_spec r4 key.N2 e4 (by omega) as ⟨x, r6, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [readAs_none fun y hy e => by
      obtain ⟨y0, ys, rfl, l, -⟩ := parts hy
      exact hx.2 y0.1 _ (l.1.trans n2.symm) (by rw [e, cells_cons, List.append_assoc])]
    exact (spec_ok _).2 hx.1
  | Ok _ =>
  obtain ⟨t, l2, -, t2, t3, t4⟩ := hx
  have st : Small t := by unfold GyreHelped.Small; omega
  simp only [branch_Ok, bind_tc_ok]
  step with digest_spec r6 t4 as ⟨x, r8, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [readAs_none fun y hy e => by
      obtain ⟨y0, ys, rfl, l, -⟩ := parts hy
      rw [t3, cells_cons, List.append_assoc] at e
      exact hx.2 y0.2 _ l.2 (wire_append_inj st (last_fixed w _ _ _ _ l l).1 e).2]
    exact (spec_ok _).2 hx.1
  | Ok _ =>
  obtain ⟨kid, l3, -, k2, k3, k4⟩ := hx
  have first : w.c.Last a.val 0 (t, kid) := ⟨t2.trans n2, k2⟩
  have e1 : l1 = wire t ++ kid ++ l3 := by rw [t3, k3]; simp
  simp only [branch_Ok, bind_tc_ok]
  step with read_hand_spec hc a ha r8 k4 as ⟨x, r10, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [readAs_none fun y hy e => by
      obtain ⟨y0, ys, rfl, l, hys⟩ := parts hy
      rw [e1, cells_cons] at e
      exact hx.2 ys [] hys (by rw [List.append_nil]; exact ((last_fixed w a.val).one 0 (t, kid) y0 _ _ first l e).2)]
    exact (spec_ok _).2 hx.1
  | Ok hand =>
  obtain ⟨xs, rest, g1, g2, g3, g4⟩ := hx
  have all : GyreHelped.Reads (fun (h : keygen.HandOff) x => Holds h.points.val (x.getD 1 default).1 ∧ IsHand h.lists h.tags (x.drop 2))
      (Laid (w.c.N + 2) (w.c.Last a.val)) cells l1 (.Ok hand) r10 := by
    refine ⟨(t, kid) :: xs, rest, ⟨g1.1, by simpa using g1.2⟩, ⟨by simp [g2.1], fun i hi => ?_⟩, by rw [e1, g3, cells_cons]; simp, g4⟩
    cases i with
    | zero => exact first
    | succ i => exact g2.2 i (by simpa using hi)
  simp only [branch_Ok, bind_tc_ok]
  step with whole ((last_fixed w a.val).apart _) all as ⟨z, hz⟩
  cases z with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [hz.2]; exact (spec_ok _).2 hz.1
  | Ok _ =>
    obtain ⟨x, q1, q2⟩ := hz
    simp only [branch_Ok, bind_tc_ok]; rw [q1]; exact (spec_ok _).2 ⟨m2, fun _ => q2⟩
include hs hc
theorem route_final_spec (hn : replies.val.length = w.c.parties) (h : (replyOf replies.val 0).head?.map (·.val) = some 21) :
    keygen.route_final c replies ⦃ r => Gives NextIs r (orMalformed (toHelpers w.c (replyOf replies.val) w.c.M
      ((every w.c.M fun a => lastOf w.c a (replyOf replies.val a).tail).map fun x =>
        (List.range w.c.M).map (fun b => (List.range w.c.M).flatMap fun a => cut (replyOf replies.val a).tail (32 * b) 32) ++
        (List.range (w.c.parties - w.c.M)).map fun j => cut (replyOf replies.val 0).tail (32 * w.c.M) 4516 ++
          (List.range w.c.M).flatMap fun a => cells [(x a).getD 1 default, (x a).getD (j + 2) default]))) ⦄ := by
  have := Wide.max
  have b := w.bounds
  obtain ⟨-, -, a3, -, -, -, a7⟩ := Committee.fields hc
  obtain ⟨f, hf⟩ : ∃ f, f = fun a => lastOf w.c a (replyOf replies.val a).tail := ⟨_, rfl⟩
  unfold keygen.route_final toHelpers
  rw [← hf]
  step with parties_spec hc as ⟨n, en⟩
  step with same_tag_spec c.helpers keygen.FINAL (by rw [h]; unfold keygen.FINAL; rfl) as ⟨r, hr⟩
  rw [hr, hn, a3]
  split
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
  have ne := Tagged.ne ‹_› h (by omega)
  simp only [branch_Ok, bind_tc_ok]
  unfold keygen.route_final_loop0
  refine WP.spec_bind (flag_loop _ (·.2.2) (fun i => (f i).isSome)
    (fun k s => Got (IsMacs w.c.M) (fun i => (replyOf replies.val i).tail) k s.1.val ∧ Got (fun (v : keygen.HandOff) (x : List Cell) =>
      w.c.shared = false → Holds v.points.val (x.getD 1 default).1 ∧ IsHand v.lists v.tags (x.drop 2)) (fun i => (f i).getD default) k s.2.1.val)
    (fun k s => s.1.val.length + s.2.1.val.length ≤ 2 * k) id _ _ rfl ⟨⟨rfl, by simp⟩, rfl, by simp⟩ (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨ls, ms, k⟩ hi e g1 g2
    simp only [keygen.route_final_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at g1 g2 ⊢
    step with reply_at replies i (by omega) as ⟨v, v1, v2⟩
    step with after_tag v (v2 ▸ ne _ (by omega)) as ⟨s, s1, s2⟩
    refine WP.spec_bind (read_final_spec hc i (by omega) s (small_tail (hs v v1) s2)) fun x hx => ?_
    rw [s1, v2, show lastOf w.c i.val (replyOf replies.val i.val).tail = f i.val by rw [hf]] at hx
    cases q : f i.val <;> rw [q] at hx <;> cases x <;> try exact hx.elim
    · exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp, by simp⟩
    · rename_i y p
      obtain ⟨p1, p2⟩ := p
      simp only
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      exact ⟨_, rfl, by simp [h1, h2]; omega, by simp, fun t => ⟨h1 ▸ (g2 t).1.snoc hx.1, h2 ▸ (g2 t).2.snoc (by rw [q]; exact hx.2)⟩⟩
  · rintro it it' ⟨ls, ms, k⟩ e
    simp [keygen.route_final_loop0.body, e]
  rintro _ ⟨⟨ms, hands, k⟩, rfl, g1, g2⟩
  simp only [id, Std.uncurry_apply_pair, a3] at g1 g2 ⊢
  split
  swap
  · rw [every_none fun t => ‹¬ _› (g1.2 t)]; exact (spec_ok _).2 rfl
  have P := g1.1 ‹_›
  obtain ⟨G, G'⟩ := g2 ‹_›
  rw [every_some P]
  have laid (sh : w.c.shared = false) (i) (hi : i < w.c.M) : Laid (w.c.N + 2) (w.c.Last i) ((f i).getD default) ∧
      32 * w.c.M + 32 ≤ (replyOf replies.val i).tail.length ∧ (replyOf replies.val i).tail.drop (32 * w.c.M + 32) = cells ((f i).getD default) := by
    have := (congrFun hf i).symm.trans (every_at P hi)
    simp only [lastOf, sh, Bool.false_eq_true, if_false] at this
    split_ifs at this with t
    exact ⟨(readAs_some this).1, t, (readAs_some this).2⟩
  refine WP.spec_bind (?_ : _ ⦃ (v : alloc.vec.Vec U8) => v.val.length ≤ 4516 ∧
    (w.c.shared = false → bytes v.val = cut (replyOf replies.val 0).tail (32 * w.c.M) 4516) ⦄) fun head ⟨hd1, hd2⟩ => ?_
  · split
    · exact (spec_ok _).2 ⟨by simp, fun t => absurd (a7.trans t) (by rw [‹c.shared = true›]; simp)⟩
    have sh : w.c.shared = false := by rw [← a7]; simpa using ‹¬ c.shared = true›
    have n2 : key.N2.val = 1536 := by unfold key.N2; rfl
    obtain ⟨l1, l2, l3⟩ := laid sh 0 (by omega)
    obtain ⟨y0, ys, ey⟩ := List.exists_cons_of_length_eq_add_one l1.1
    have f0 : w.c.Last 0 0 y0 := by have := l1.2 0 (by rw [l1.1]; omega); simpa only [ey, List.getElem_cons_zero] using this
    have ln := congrArg List.length l3
    rw [ey, cells_cons, List.length_drop, List.length_append, List.length_append, wire_length, f0.1, f0.2, List.length_tail] at ln
    rw [List.length_tail] at l2
    step as ⟨i0, q0⟩
    step as ⟨st, q1⟩
    step with reply_at replies 0#usize (by simp; omega) as ⟨v, _, v2⟩
    replace v2 : bytes v.val = replyOf replies.val 0 := v2
    have lv : v.val.length = (replyOf replies.val 0).length := by rw [← v2, bytes_length]
    step as ⟨i1, q2⟩
    step as ⟨i2, q3⟩
    step as ⟨i3, q4⟩
    step as ⟨i4, q5⟩
    have q5 : i4.val = 4416 := by scalar_tac
    step as ⟨i5, q6⟩
    step as ⟨i6, q7⟩
    refine WP.spec_bind (cut_spec v st i6 4516 (by omega) (by omega)) fun s ⟨s1, s2⟩ => ?_
    step as ⟨u, hu⟩
    refine ⟨by rw [hu, s2], fun _ => ?_⟩
    rw [hu, s1, v2, cut, cut, ← List.drop_one, List.drop_drop, show st.val = 1 + 32 * w.c.M by omega]
  unfold keygen.route_final_loop1
  refine WP.spec_bind (map_loop _ (Option.map (bytes ·.val)) (fun b => some ((List.range w.c.M).flatMap fun a =>
    cut (replyOf replies.val a).tail (32 * b) 32)) 0#usize _ _ (by simp) (by omega) (by simp) ?_ ?_) fun o ho => ?_
  · intro j it it' o hj e ho
    simp only [keygen.route_final_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i0, _⟩
    unfold keygen.route_final_loop1_loop0
    refine WP.spec_bind (write_loop _ (fun v : alloc.vec.Vec U8 => v.val) (fun a => cut (replyOf replies.val a).tail (32 * j.val) 32)
      c.helpers _ (by omega) (by simp) (fun i _ => (cut_le ..).trans (by norm_num)) ?_ ?_) fun v hv => ?_
    · intro i it it' v hi e hv
      simp only [keygen.route_final_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [a3] at hi hj
      step with vec_get ms i (G.1 ▸ hi) as ⟨u, hu⟩
      obtain ⟨c1, c2⟩ := IsMacs.get (hu ▸ G.2 _ hi) hj
      step with vec_get u j c1 as ⟨d, hd⟩
      simp only [Std.lift, bind_tc_ok]
      step with Rust.extend_spec v d.to_slice (by simp; omega) as ⟨v1, q⟩
      exact ⟨_, rfl, by rw [q, bytes_append, to_slice_val, hd, c2]⟩
    · intro it it' v e
      simp [keygen.route_final_loop1_loop0.body, e]
    · step as ⟨o1, ho1⟩
      exact ⟨_, o1, rfl, ho1, by rw [Option.map_some, hv, a3]; rfl⟩
  · intro it it' o e
    simp [keygen.route_final_loop1.body, e]
  have lo : o.val.length = w.c.M := by simpa [a3] using congrArg List.length ho
  step as ⟨i, hi⟩
  unfold keygen.route_final_loop2
  refine WP.spec_bind (map_loop _ (Option.map (bytes ·.val)) (fun j => some (cut (replyOf replies.val 0).tail (32 * w.c.M) 4516 ++
    (List.range w.c.M).flatMap fun a => cells [((f a).getD default).getD 1 default, ((f a).getD default).getD (j + 2) default])) 0#usize i o
    (by simp) (by omega) (by omega) ?_ ?_) fun o2 ho2 => (spec_ok _).2 ?_
  · intro j it it' o hj e ho
    have sh : w.c.shared = false ∧ j.val < w.c.N := by
      unfold Committee.parties at en
      split at en
      · have := b.2.2.2.2.2.2.2.2.2.2.2.2 ‹_›; omega
      · exact ⟨by simpa using ‹¬ w.c.shared = true›, by omega⟩
    have c1 (a) (ha : a < w.c.M) : w.c.Last a 1 (((f a).getD default).getD 1 default) := by
      have l := (laid sh.1 a ha).1
      rw [List.getD_eq_getElem _ _ (by rw [l.1]; omega)]; exact l.2 _ _
    have c2 (a) (ha : a < w.c.M) : w.c.Last a (j.val + 2) (((f a).getD default).getD (j.val + 2) default) := by
      have l := (laid sh.1 a ha).1
      rw [List.getD_eq_getElem _ _ (by rw [l.1]; omega)]; exact l.2 _ _
    have wl {v : List Fq} (hv : v.length ≤ w.c.handed) : Small v ∧ (wire v).length ≤ 2 ^ 26 := by
      have := handed_le w
      exact ⟨by unfold GyreHelped.Small; omega, by rw [wire_length]; omega⟩
    have w2 (a) (ha : a < w.c.M) := wl (v := (((f a).getD default).getD (j.val + 2) default).1) (by rw [(c2 a ha).1]; split <;> omega)
    simp only [keygen.route_final_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w0, hw⟩
    step with put_bytes_spec w0 head.deref (by simp [hw]) (by rw [deref_val]; omega) as ⟨w1, h1⟩
    have lw : w1.out.val.length ≤ 4516 := by rw [← bytes_length, h1, hw, List.length_append, bytes_length, bytes_length, deref_val]; simpa using hd1
    unfold keygen.route_final_loop2_loop0
    refine WP.spec_bind (write_loop _ (fun w : wire.Writer => w.out.val)
      (fun a => cells [((f a).getD default).getD 1 default, ((f a).getD default).getD (j.val + 2) default]) c.helpers w1 (by omega) (by omega)
      (fun a ha => ?_) ?_ ?_) fun w3 h3 => ?_
    · rw [a3] at ha
      have := (wl (c1 a ha).1.le).2
      have := (w2 a ha).2
      simp only [cells_cons, List.length_append, (c1 a ha).2, (c2 a ha).2, List.length_nil, show cells [] = [] from rfl]
      omega
    · intro a it it' x ha e hx
      simp only [keygen.route_final_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [a3] at ha
      obtain ⟨p1, p2, p3⟩ := G'.2 _ ha sh.1
      have lj : j.val < (((f a.val).getD default).drop 2).length := by rw [List.length_drop, (laid sh.1 _ ha).1.1]; omega
      have dj : (((f a.val).getD default).drop 2).getD j.val default = ((f a.val).getD default).getD (j.val + 2) default := by
        simp [List.getD_eq_getElem?_getD, add_comm]
      obtain ⟨r1, r2⟩ := forall_get p2 lj
      obtain ⟨r3, r4⟩ := forall_get p3 lj
      rw [dj] at r2 r4
      step with vec_get hands a (G'.1 ▸ ha) as ⟨u, hu⟩
      step with put_values_spec x u.points.deref (by omega) (by rw [deref_val, hu]; exact p1) (wl (c1 _ ha).1.le).1 as ⟨x1, q1⟩
      have l1 : x1.out.val.length ≤ x.out.val.length + 2 ^ 26 := by
        rw [← bytes_length, q1, List.length_append, bytes_length]; exact Nat.add_le_add_left (wl (c1 _ ha).1.le).2 _
      step with vec_get hands a (G'.1 ▸ ha) as ⟨u1, hu1⟩
      step with vec_get u1.lists j (hu1 ▸ r1) as ⟨v, hv⟩
      step with put_values_spec x1 v.deref (by omega) (by rw [deref_val, hv, hu1]; exact r2) (w2 _ ha).1 as ⟨x2, q2⟩
      have l2 : x2.out.val.length ≤ x1.out.val.length + 2 ^ 26 := by
        rw [← bytes_length, q2, List.length_append, bytes_length]; exact Nat.add_le_add_left (w2 _ ha).2 _
      step with vec_get hands a (G'.1 ▸ ha) as ⟨u2, hu2⟩
      step with vec_get u2.tags j (hu2 ▸ r3) as ⟨d, hd⟩
      simp only [Std.lift, bind_tc_ok]
      step with put_bytes_spec x2 d.to_slice (by omega) (by simp) as ⟨x3, q3⟩
      refine ⟨_, rfl, ?_⟩
      rw [q3, q2, q1, to_slice_val, hd, hu2, r4, cells_cons, cells_cons, (c1 _ ha).2]
      simp [cells]
    · intro it it' x e
      simp [keygen.route_final_loop2_loop0.body, e]
    · step as ⟨v, hv⟩
      step as ⟨o1, ho1⟩
      exact ⟨_, o1, rfl, ho1, by rw [Option.map_some, hv, h3, h1, hw, deref_val, hd2 sh.1, a3]; rfl⟩
  · intro it it' o e
    simp [keygen.route_final_loop2.body, e]
  · show NextIs _ _
    rw [NextIs, ho2, ho, show i.val - (0#usize).val = w.c.parties - w.c.M by simp; omega]
    simp only [List.range_eq_range', a3, with_capacity_val, List.map_nil, List.nil_append, List.map_append, List.map_map, List.length_append,
      List.length_map, List.length_range', show w.c.parties - (w.c.M + (w.c.parties - w.c.M)) = 0 by omega, List.replicate_zero, List.append_nil]
    rfl
omit hs hc [Wide] X in
theorem last_eq (w : Member) (B : ℕ → Bytes) (macs : ℕ → Bytes) (g : (ℕ → List Cell) → ℕ → Bytes) :
    (if w.c.shared then (if ∀ a < w.c.M, (B a).length = 32 * w.c.M then some ((List.range w.c.M).map macs) else none)
      else (every w.c.M fun a => if 32 * w.c.M + 32 ≤ (B a).length then
        readAs cells (Laid (w.c.N + 2) (w.c.Last a)) ((B a).drop (32 * w.c.M + 32)) else none).map fun x =>
          (List.range w.c.M).map macs ++ (List.range w.c.N).map (g x)) =
    (every w.c.M fun a => lastOf w.c a (B a)).map fun x => (List.range w.c.M).map macs ++ (List.range (w.c.parties - w.c.M)).map (g x) := by
  have b := w.bounds
  unfold lastOf Committee.parties
  cases sh : w.c.shared
  · simp
  · have := b.2.2.2.2.2.2.2.2.2.2.2.2 sh
    simp only [if_true]
    split
    · rw [every_some fun a ha => by simp [‹∀ a < w.c.M, _› a ha]]; simp [← this]
    · rw [every_none fun t => ‹¬ _› fun a ha => by simpa using t a ha]; rfl
theorem keys_spec (hP : Packs) : keygen.relay c replies ⦃ r => Gives NextIs r
    (orMalformed (if replies.val.length = w.c.parties then relayKeys (replyOf replies.val) w.c else none)) ⦄ := by
  have b := w.bounds
  unfold keygen.relay
  step with valid_spec c as ⟨v, hv⟩
  rw [if_pos (hv.1 (hc ▸ w.valid))]
  step with parties_spec hc as ⟨n, en⟩
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hn : replies.val.length = w.c.parties := by scalar_tac
  rw [if_pos hn]
  step with reply_at replies 0#usize (by simp; omega) as ⟨u, _, u2⟩
  replace u2 : bytes u.val = replyOf replies.val 0 := u2
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · have : u.val = [] := List.isEmpty_iff.1 ‹_›
    unfold relayKeys
    rw [← u2, this]; exact (spec_ok _).2 rfl
  have ne : u.val ≠ [] := fun t => ‹¬ _› (List.isEmpty_iff.2 t)
  step with reply_at replies 0#usize (by simp; omega) as ⟨u', _, u3⟩
  replace u3 : bytes u'.val = replyOf replies.val 0 := u3
  have l : 0 < u'.val.length := by rw [← bytes_length, u3, ← u2, bytes_length]; exact List.length_pos_iff.2 ne
  step with vec_get u' 0#usize l as ⟨tag, ht⟩
  have h : (replyOf replies.val 0).head?.map (·.val) = some tag.val := by rw [← u3, head_val l, ht]
  have link (t : U8) (ht : tag.val = t.val) (route : Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort)) (x : Option (List Bytes))
      (hx : ∀ l, x = some l → l.length = w.c.parties) (hr : route ⦃ r => Gives (owned ·.val = ·) r (orMalformed x) ⦄) : (do
      let r ← keygen.same_tag replies replies.len t
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← route
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue val => do
          let v2 ← keygen.to_all val
          ok (core.result.Result.Ok v2)
        | .Break res => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res
      | .Break res => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res) ⦃ r =>
      Gives NextIs r (orMalformed (toHelpers w.c (replyOf replies.val) w.c.parties x)) ⦄ := by
    step with same_tag_spec replies.len t (ht ▸ h) as ⟨r, hr'⟩
    rw [hr', toHelpers, show replies.len.val = w.c.parties by simpa using hn, hn]
    split
    swap
    · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
    simp only [branch_Ok, bind_tc_ok]
    refine WP.spec_bind hr fun r hr2 => ?_
    clear hr
    rename' hr2 => hr
    rcases x with _ | l <;> rcases r with o | _ <;> try exact hr.elim
    · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 hr
    replace hr : owned o.val = l := hr
    have ll := hx l rfl
    simp only [branch_Ok, bind_tc_ok]
    step with to_all_spec o (by rw [← hr, owned, List.length_map] at ll; omega) as ⟨v2, h2⟩
    show NextIs v2 (l.map some ++ List.replicate (w.c.parties - l.length) none)
    rw [ll, Nat.sub_self, List.replicate_zero, List.append_nil, ← hr]; exact h2
  have len {n k piece} (l) (e : relayLinks (replyOf replies.val) n k piece = some l) : l.length = n := by
    unfold relayLinks at e; split_ifs at e; cases e; simp
  by_cases big : 1 ≤ tag.val ∧ tag.val ≤ 4
  · rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
    have := engine_relay_spec hs hc hP hn h
    have t : tag.val = 1 ∨ tag.val = 2 ∨ tag.val = 3 ∨ tag.val = 4 := by omega
    unfold relayKeys
    rcases t with t | t | t | t <;> rw [h, t] <;> exact this
  · have e {α : Type} (x y : α) : (if tag >= 1#u8 then (if tag <= 4#u8 then x else y) else y) = y := by
      split_ifs
      · exact absurd (by scalar_tac) big
      all_goals rfl
    rw [e]
    unfold relayKeys
    rw [h]
    split
    · exact link keygen.LINK_FIRST (by unfold keygen.LINK_FIRST; rfl) _ _ len (hn ▸ route_first_spec replies 1#usize (by omega) (by simp))
    · exact link keygen.LINK_SECOND (by unfold keygen.LINK_SECOND; rfl) _ _ len (hn ▸ route_second_spec replies 1#usize (by omega) (by simp))
    · exact route_deals_spec hs hc hn h
    · exact open_lists_spec hs hc hn h
    · exact route_seals_spec hs hc hn h
    · have := route_final_spec hs hc hn h
      rw [← last_eq w (fun a => (replyOf replies.val a).tail)] at this
      exact this
    · rename_i h1 h2 h3 h4 h5 h6
      dsimp only
      have n (k : U8) (hk : tag = k → False) : tag.val ≠ k.val := fun e => hk (UScalar.eq_of_val_eq e)
      have n1 : tag.val ≠ 16 := n _ h1
      have n2 : tag.val ≠ 17 := n _ h2
      have n3 : tag.val ≠ 18 := n _ h3
      have n4 : tag.val ≠ 19 := n _ h4
      have n5 : tag.val ≠ 20 := n _ h5
      have n6 : tag.val ≠ 21 := n _ h6
      split
      all_goals first | exact (spec_ok _).2 rfl | (rename_i e; have e := Option.some.inj e; omega)
omit hs hc [Wide] X in
theorem relays_of (hP : Packs) : Relays := by
  intro _ replies hs
  obtain ⟨X, -⟩ := (streamed ‹_›).2 ⟨0, 0, 0⟩ 0 ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  refine ⟨fun geo g hg => relay_spec hs (hP ‹_›).2.1 hg, fun a hn ha => ⟨route_first_spec replies a hn ha, route_second_spec replies a hn ha⟩,
    fun x => ⟨fun v => ?_, fun v => ?_⟩⟩
  · let w : Member := ⟨Committee.of x, v, 0, by have := v.1; unfold Committee.parties; split <;> omega, [], fun _ => [], [], []⟩
    exact ⟨keys_spec (w := w) hs rfl hP, first_message_spec (w := w) rfl⟩
  · unfold keygen.relay keygen.first_message
    refine ⟨WP.spec_bind (valid_spec x) fun b hb => ?_, fun _ => WP.spec_bind (valid_spec x) fun b hb => ?_⟩ <;>
      rw [if_neg fun t => v (hb.2 t)] <;> exact (spec_ok _).2 rfl
end Refine.GyreHelpedBatch.Relay
