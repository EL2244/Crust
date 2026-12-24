import Refine.GyreHelped.Proof.HandLoops
/-! # Requests -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem residual_eq (T : Type) (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- The operator `?` on a result that is known. -/
theorem branch_ok {α : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α Abort) = ok (.Continue a) := rfl
theorem branch_err {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) = ok (.Break (.Err e)) := rfl
/-- The operator `?` after a read. -/
theorem try_reads {α β γ : Type} {R : α → β → Prop} {ok' enc rest} {x : core.result.Result α Abort} {r : wire.Reader}
    (h : Reads R ok' enc rest x r) {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result γ}
    {post : γ → Prop} (hok : ∀ a y rest', R a y → ok' y → rest = enc y ++ rest' → At r rest' → f (.Continue a) ⦃ post ⦄)
    (herr : (∀ y rest', ok' y → rest ≠ enc y ++ rest') → f (.Break (.Err .Malformed)) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch x >>= f) ⦃ post ⦄ := by
  cases x with
  | Ok a => obtain ⟨y, rest', h1, h2, h3, h4⟩ := h; rw [branch_ok, bind_tc_ok]; exact hok a y rest' h1 h2 h3 h4
  | Err e => obtain ⟨rfl, h2⟩ := h; rw [branch_err, bind_tc_ok]; exact herr h2

/-- A string of `n` pieces of `w` bytes. -/
def chunks (w n : ℕ) (y : Bytes) : List Bytes := (List.range n).map fun j => (y.drop (w * j)).take w
theorem chunks_flatten (w : ℕ) : ∀ (n : ℕ) (y : Bytes), y.length = w * n → (chunks w n y).flatten = y
  | 0, y, h => by simp [chunks, List.eq_nil_of_length_eq_zero (by simpa using h : y.length = 0)]
  | n + 1, y, h => by
    have ih := chunks_flatten w n (y.drop w) (by simp [h, Nat.mul_succ])
    rw [chunks, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    conv_rhs => rw [← List.take_append_drop w y, ← ih]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]
theorem chunks_length (w n : ℕ) (y : Bytes) (h : y.length = w * n) : ∀ x ∈ chunks w n y, x.length = w := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have : w * j + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (List.mem_range.1 hj)
  simp; omega
theorem flatten_length {α : Type} {w : ℕ} : ∀ {l : List (List α)}, (∀ x ∈ l, x.length = w) → l.flatten.length = w * l.length
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatten_cons, List.length_append, flatten_length fun y hy => h y (List.mem_cons_of_mem _ hy), h x List.mem_cons_self,
      List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem flatten_append_inj {α : Type} {w : ℕ} : ∀ {l l' : List (List α)} {a b : List α}, (∀ x ∈ l, x.length = w) →
    (∀ x ∈ l', x.length = w) → l.length = l'.length → l.flatten ++ a = l'.flatten ++ b → l = l' ∧ a = b
  | [], [], _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | x :: l, y :: l', a, b, h1, h2, h3, h => by
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨rfl, k⟩ := List.append_inj h ((h1 x List.mem_cons_self).trans (h2 y List.mem_cons_self).symm)
    obtain ⟨rfl, k'⟩ := flatten_append_inj (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
      (by simpa using h3) k
    exact ⟨rfl, k'⟩

theorem small_of_le {α : Type} {l : List α} (h : l.length ≤ 1024) : Small l := by unfold Small; omega
theorem _root_.Refine.GyreHelped.Request.bytes_inj {r r' : Request} {a b : Bytes} (h : r.Fits) (h' : r'.Fits) (e : r.bytes ++ a = r'.bytes ++ b) :
    r = r' ∧ a = b := by
  obtain ⟨g, s, n, l, d⟩ := r
  obtain ⟨g', s', n', l', d'⟩ := r'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
  simp only [Request.bytes, List.append_assoc] at *
  obtain ⟨rfl, e1⟩ := wire_append_inj (small_of_le h1) (small_of_le h1') e
  obtain ⟨rfl, e2⟩ := wire_append_inj (small_of_le h2) (small_of_le h2') e1
  obtain ⟨rfl, e3⟩ := flatten_append_inj h6 h6' (h5.trans h5'.symm) e2
  obtain ⟨rfl, e4⟩ := le4_append_inj (by omega) (by omega) e3
  obtain ⟨rfl, e5⟩ := wire_append_inj (small_of_le h3) (small_of_le h3') e4
  exact ⟨rfl, e5⟩
theorem _root_.Refine.GyreHelped.Request.bytes_length {r : Request} (h : r.Fits) : r.bytes.length < 2 ^ 17 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Request.bytes, List.length_append, wire_length, flatten_length h6, le_length]
  omega
theorem readRequest_bytes {r : Request} (h : r.Fits) : readRequest r.bytes = some r := by
  have := read_enc (enc := fun r : {r : Request // r.Fits} => r.1.bytes) (x := ⟨r, h⟩) fun y e =>
    Subtype.ext (Request.bytes_inj (a := []) (b := []) y.2 h (by simpa using e)).1
  simp only at this
  rw [readRequest, this]; rfl
theorem readRequest_some {b r} (h : readRequest b = some r) : r.Fits ∧ r.bytes = b := by
  unfold readRequest at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨x.2, read_some (enc := fun r : {r : Request // r.Fits} => r.1.bytes) hx⟩

variable [Wide]
theorem usize_max : Usize.max = 2 ^ 64 - 1 := Wide.max

theorem encode_spec {x r} (hx : IsRequest x r) (h : r.Fits) : x.encode ⦃ b => bytes b.val = r.bytes ⦄ := by
  unfold hand_off.Request.encode hand_off.Request.encode_loop
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hn : x.nonces.val.length = r.nonces.length := by rw [← hx.nonces]; simp
  step as ⟨w, hw⟩
  step with put_values_spec w _ (by simp [hw]) hx.groups.deref (small_of_le h1) as ⟨w1, e1⟩
  have l1 := congrArg List.length e1
  simp only [bytes_length, List.length_append, wire_length, hw, List.length_nil] at l1
  step with put_values_spec w1 _ (by omega) hx.signers.deref (small_of_le h2) as ⟨w2, e2⟩
  have l2 := congrArg List.length e2
  simp only [bytes_length, List.length_append, wire_length] at l2
  refine spec_bind (index_loop _ (fun k w => bytes w.out.val = bytes w2.out.val ++ (r.nonces.take k).flatten) (fun w =>
    bytes w.out.val = bytes w2.out.val ++ r.nonces.flatten) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y hi e hy
    have hi : i.val < x.nonces.val.length := by simpa using hi
    have l3 := congrArg List.length hy
    rw [bytes_length, List.length_append, bytes_length, flatten_length fun z hz => h6 z (List.mem_of_mem_take hz), List.length_take] at l3
    simp only [hand_off.Request.encode_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with put_bytes_spec y s (by omega) (by simp [hs]) as ⟨y', hy'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy', hy, List.take_add_one, List.flatten_append, List.append_assoc, hs, ha, ← hx.nonces]
    simp [hi]
  · intro it it' y e hy
    simp only [hand_off.Request.encode_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hy, List.take_of_length_le (by simp [hn])]⟩
  intro w3 e3
  have l3 := congrArg List.length e3
  rw [bytes_length, List.length_append, bytes_length, flatten_length h6] at l3
  step as ⟨i1, hi1⟩
  step with put_number_spec w3 i1 (by omega) as ⟨w4, e4⟩
  have l4 := congrArg List.length e4
  simp only [bytes_length, List.length_append, le_length] at l4
  step with put_values_spec w4 _ (by omega) hx.senders.deref (small_of_le h3) as ⟨w5, e5⟩
  step as ⟨b, hb⟩
  rw [hb, e5, e4, e3, e2, e1, hw, hi1, Request.bytes, ← hx.level]
  simp

omit [Wide] in
/-- A turn of a loop that cuts a string into pieces of one width. -/
theorem strings_push {N : Usize} {v : List (Array U8 N)} (z : Array U8 N) {n : List U8} {w i a b : ℕ} {u : Slice U8} (hv : Strings v (chunks w i (bytes n)))
    (hu : u.val = List.slice a b n) (ha : a = w * i) (hb : b = w * i + w) (hl : u.val.length = N.val) :
    Strings (v ++ [z.from_slice u]) (chunks w (i + 1) (bytes n)) := by
  unfold Strings at *
  rw [List.map_append, hv, chunks, chunks, List.range_succ, List.map_append]
  congr 1
  simp only [List.map_cons, List.map_nil]
  rw [Array.from_slice_val _ _ hl, hu, ha, hb, ← bytes_drop, ← bytes_take]
  simp [List.slice]

theorem read_spec {rest} (r : wire.Reader) (h : At r rest) : hand_off.Request.read r ⦃ x r' =>
    Reads IsRequest Request.Fits Request.bytes rest x r' ⦄ := by
  unfold hand_off.Request.read
  have hM := MOST_val
  have hU := usize_max
  step with list_spec r key.MOST h (by omega) as ⟨x1, r2, h1⟩
  refine try_reads h1 (fun g gs rest1 hg og e1 a1 => ?_) fun no => ?_
  swap
  · simp only [residual_eq, bind_tc_ok, spec_ok]
    exact ⟨rfl, fun y rest' oy e => no y.groups _ (by have := oy.1; omega) (by rw [e, Request.bytes]; simp only [List.append_assoc]; rfl)⟩
  simp only
  step with list_spec r2 key.MOST a1 (by omega) as ⟨x2, r4, h2⟩
  refine try_reads h2 (fun s ss rest2 hs os e2 a2 => ?_) fun no => ?_
  swap
  · simp only [residual_eq, bind_tc_ok, spec_ok]
    refine ⟨rfl, fun y rest' oy e => ?_⟩
    rw [e1, Request.bytes] at e
    simp only [List.append_assoc] at e
    obtain ⟨-, e⟩ := wire_append_inj (small_of_le (by omega)) (small_of_le oy.1) e
    exact no y.signers _ (by have := oy.2.1; omega) e
  simp only
  have ls := hs.length
  step as ⟨i1, hi1⟩
  step with bytes_spec r4 i1 a2 (by scalar_tac) as ⟨x3, r6, h3⟩
  have pre (y : Request) (rest' : Bytes) (oy : y.Fits) (e : rest = y.bytes ++ rest') :
      y.signers = ss ∧ rest2 = y.nonces.flatten ++ (le 4 y.level ++ (wire y.senders ++ rest')) := by
    rw [e1, e2, Request.bytes] at e
    simp only [List.append_assoc] at e
    obtain ⟨-, e⟩ := wire_append_inj (small_of_le (by omega)) (small_of_le oy.1) e
    obtain ⟨e', e⟩ := wire_append_inj (small_of_le (by omega)) (small_of_le oy.2.1) e
    exact ⟨e'.symm, e⟩
  have hi1' : i1.val = 64 * ss.length := by scalar_tac
  refine try_reads h3 (fun n ns rest3 hn on e3 a3 => ?_) fun no => ?_
  swap
  · simp only [residual_eq, bind_tc_ok, spec_ok]
    refine ⟨rfl, fun y rest' oy e => ?_⟩
    obtain ⟨e', e⟩ := pre y rest' oy e
    exact no y.nonces.flatten _ (by rw [flatten_length oy.2.2.2.2.2, oy.2.2.2.2.1, e', hi1']) e
  simp only [id] at e3 ⊢
  have ln : n.val.length = 64 * ss.length := by rw [← hi1', ← on, ← hn, bytes_length]
  have pre3 (y : Request) (rest' : Bytes) (oy : y.Fits) (e : rest = y.bytes ++ rest') :
      rest3 = le 4 y.level ++ (wire y.senders ++ rest') := by
    obtain ⟨e', e⟩ := pre y rest' oy e
    rw [e3] at e
    exact (List.append_inj e (by rw [flatten_length oy.2.2.2.2.2, oy.2.2.2.2.1, e', on, hi1'])).2
  refine spec_bind (Pₘ := fun z => z.1 = r6.bytes ∧ z.2.1 = r6.at ∧ Strings z.2.2.val (chunks 64 ss.length ns)) ?_ ?_
  · unfold hand_off.Request.read_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec (Array U8 64#usize)) => Strings v.val (chunks 64 k ns)) _ _ _ _ (by simp) (by simp [Strings, chunks]) ?_ ?_
    · intro i it it' v hi e hv
      have hi : i.val < ss.length := by simpa [ls] using hi
      have lv : v.val.length = i.val := by simpa [chunks] using congrArg List.length hv
      simp only [hand_off.Request.read_loop.body, e, bind_tc_ok]
      step as ⟨t, back, ht, hback⟩
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨b, hb⟩
      step as ⟨u, hu, hu'⟩
      step as ⟨u', hu2⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hv', hback, hu2, ← hn]
      exact strings_push _ (hn ▸ hv) hu ha (by omega) (by scalar_tac)
    · intro it it' v e hv
      simp only [hand_off.Request.read_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, rfl, by simpa [ls] using hv⟩
  rintro ⟨z1, z2, nv⟩ ⟨rfl, rfl, hnv⟩
  simp only at hnv ⊢
  step with number_spec r6 key.MOST a3 as ⟨x4, r8, h4⟩
  refine try_reads h4 (fun l lv rest4 hl ol e4 a4 => ?_) fun no => ?_
  swap
  · simp only [residual_eq, bind_tc_ok, spec_ok]
    exact ⟨rfl, fun y rest' oy e => no y.level _ (by have := oy.2.2.2.1; omega) (pre3 y rest' oy e)⟩
  simp only
  step as ⟨l', hl'⟩
  step with list_spec r8 key.MOST a4 (by omega) as ⟨x5, r10, h5⟩
  refine try_reads h5 (fun d ds rest5 hd od e5 a5 => ?_) fun no => ?_
  swap
  · simp only [residual_eq, bind_tc_ok, spec_ok]
    refine ⟨rfl, fun y rest' oy e => ?_⟩
    have := pre3 y rest' oy e
    rw [e4] at this
    exact no y.senders _ (by have := oy.2.2.1; omega) (le4_append_inj ol.2 (by have := oy.2.2.2.1; omega) this).2
  simp only [spec_ok]
  have on' : ns.length = 64 * ss.length := by omega
  refine ⟨⟨gs, ss, chunks 64 ss.length ns, lv, ds⟩, rest5, ⟨hg, hs, hnv, by rw [hl', ← hl]; scalar_tac, hd⟩,
    ⟨hM ▸ og, hM ▸ os, hM ▸ od, hM ▸ ol.1, by simp [chunks], chunks_length _ _ _ on'⟩, ?_, a5⟩
  rw [e1, e2, e3, e4, e5, Request.bytes, chunks_flatten _ _ _ on']
  simp only [List.append_assoc]

theorem decode_spec (b : Slice U8) (h : Small b.val) : hand_off.Request.decode b ⦃ x =>
    Gives IsRequest x ((readRequest (bytes b.val)).elim (.error .Malformed) .ok) ⦄ := by
  unfold hand_off.Request.decode
  step as ⟨r, hr⟩
  step with read_spec r hr as ⟨x, r2, hx⟩
  have none_of (no : ∀ y : Request, y.Fits → y.bytes ≠ bytes b.val) : readRequest (bytes b.val) = none := by
    rcases e : readRequest (bytes b.val) with _ | y
    · rfl
    · exact absurd (readRequest_some e).2 (no y (readRequest_some e).1)
  refine try_reads hx (fun a y rest ha oy e at' => ?_) fun no => ?_
  · simp only
    step with end_spec r2 at' as ⟨z, hz⟩
    split_ifs at hz with h0
    · subst h0
      rw [hz, branch_ok, e, List.append_nil, readRequest_bytes oy]
      simp only [bind_tc_ok, spec_ok]; exact ha
    · rw [hz, branch_err, none_of fun y' oy' e' => h0 (Request.bytes_inj (b := []) oy oy' (by rw [← e, e']; simp)).2]
      simp only [bind_tc_ok, residual_eq, spec_ok]; rfl
  · rw [none_of fun y oy e => no y [] oy (by simp [e])]
    simp only [residual_eq, spec_ok]; rfl

omit [Wide] in
theorem _root_.Refine.GyreHelped.Holds.mem {l x} (h : Holds l x) {p : ℕ → Prop} : (∀ a ∈ l, p a.val) ↔ ∀ y ∈ x, p y.val := by
  have : ∀ n, n ∈ nats l ↔ n ∈ x.map ZMod.val := fun n => by rw [h]
  simp only [nats, List.mem_map] at this
  exact ⟨fun k y hy => by obtain ⟨a, ha, e⟩ := (this _).2 ⟨y, hy, rfl⟩; exact e ▸ k a ha,
    fun k a ha => by obtain ⟨y, hy, e⟩ := (this _).1 ⟨a, ha, rfl⟩; exact e ▸ k y hy⟩
omit [Wide] in
theorem _root_.Refine.GyreHelped.Holds.nodup {l x} (h : Holds l x) : l.Nodup ↔ x.Nodup := by
  rw [← List.nodup_map_iff (f := fun a : U32 => a.val) fun a b e => by scalar_tac,
    ← List.nodup_map_iff (l := x) (ZMod.val_injective q)]
  exact (congrArg List.Nodup h).to_iff

theorem rules_spec {P : Setting} {p x r} (hp : IsPublic p P) (hx : IsRequest x r) (h : Small r.senders) :
    hand_off.rules p x ⦃ y => y = if r.Rules P then .Ok () else .Err .Rule ⦄ := by
  unfold hand_off.rules
  have hU := usize_max
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.sizes
  obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := P.helpers
  have k7 : P.h ≤ 1024 ∧ P.k ≤ 1024 := by omega
  have lg := hx.groups.length
  have ls := hx.signers.length
  have la := hx.senders.length
  have ln : x.nonces.val.length = r.nonces.length := by rw [← hx.nonces]; simp
  unfold Small at h
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun y => y = true ↔ r.groups ≠ [] ∧ r.groups.Nodup) ?_ ?_
  · have e : b = true ↔ r.groups = [] := by rw [hb, List.isEmpty_iff, ← List.length_eq_zero_iff, lg, List.length_eq_zero_iff]
    split
    · simp_all
    · step as ⟨y, hy⟩
      rw [hy, deref_val, hx.groups.nodup]
      refine ⟨fun k => ⟨by simp_all, k.1⟩, fun k => ⟨k.2, fun a _ => ?_⟩⟩
      scalar_tac
  intro y1 e1
  refine spec_bind (Pₘ := fun y => y.1 = p ∧ (y.2 = true ↔ y1 = true ∧ r.signers.length = P.T ∧ r.signers.Nodup ∧
    ∀ j ∈ r.signers, j.val < P.N)) ?_ ?_
  · split
    · split
      · step as ⟨y, hy⟩
        rw [hy, deref_val, hx.signers.nodup, s1, hx.signers.mem (p := (· < P.N))]
        have : r.signers.length = P.T := by scalar_tac
        simp [*]
      · have : r.signers.length ≠ P.T := by scalar_tac
        simp [*]
    · simp [*]
  rintro ⟨p1, y2⟩ ⟨e0, e2⟩
  simp only at e0 e2
  subst p1
  refine spec_bind (Pₘ := fun y => y.1 = p ∧ (y.2 = true ↔ y2 = true ∧ r.nonces.length = r.signers.length ∧ r.level = P.level)) ?_ ?_
  · split
    · split
      · step as ⟨y, hy⟩
        have : y.val = r.level := by rw [hy, ← hx.level]; simp
        simp only [decide_eq_true_eq]
        exact ⟨fun k => ⟨‹_›, by scalar_tac, by rw [← this, k, s6]⟩, fun k => by scalar_tac⟩
      · have : r.nonces.length ≠ r.signers.length := by scalar_tac
        simp [this]
    · simp [*]
  rintro ⟨p2, y3⟩ ⟨e0, e3⟩
  simp only at e0 e3
  subst p2
  refine spec_bind (Pₘ := fun y => y.1 = p ∧ (y.2 = true ↔ y3 = true ∧ r.senders.Nodup ∧ ∀ j ∈ r.senders, j.val < P.m)) ?_ ?_
  · split
    · step as ⟨y, hy⟩
      rw [hy, deref_val, hx.senders.nodup, s3, hx.senders.mem (p := (· < P.m))]
      simp [*]
    · simp [*]
  rintro ⟨p3, y4⟩ ⟨e0, e4⟩
  simp only at e0 e4
  subst p3
  refine spec_bind (Pₘ := fun y => y = true ↔ y4 = true ∧ (P.h + P.k - 1) + P.h + P.level - 1 < r.senders.length ∧
    P.m + P.h < 2 * r.senders.length) ?_ ?_
  · split
    · step with degree_spec hp as ⟨d, hd⟩
      have : d.val ≤ 2048 := by omega
      step as ⟨i1, hi1⟩
      step with Usize.add_spec as ⟨i2, hi2⟩
      step with Usize.sub_spec as ⟨i3, hi3⟩
      split
      · step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        simp only [decide_eq_true_eq, *, true_and]
        scalar_tac
      · simp only [spec_ok, *, true_and]
        exact ⟨fun k => by simp at k, fun k => by scalar_tac⟩
    · simp [*]
  intro y5 e5
  have : y5 = true ↔ r.Rules P := by
    rw [e5, e4, e3, e2, e1, Request.Rules]
    simp only [and_assoc]
  split
  · rw [spec_ok, if_pos (this.1 ‹_›)]
  · rw [spec_ok, if_neg fun k => ‹¬ _› (this.2 k)]

/-! ## Signers and senders as lists of parties -/
omit [Wide] in
theorem parties_map {n : ℕ} {l : List Fq} (h : ∀ j ∈ l, j.val < n) :
    (l.filterMap fun j => if h : j.val < n then some (⟨j.val, h⟩ : Fin n) else none).map Fin.val = l.map ZMod.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, dif_pos (h a List.mem_cons_self)]
    simp only [List.map_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
omit [Wide] in
theorem _root_.Refine.GyreHelped.Request.Rules.facts {P : Setting} {r : Request} (h : r.Rules P) :
    (r.S P).map Fin.val = r.signers.map ZMod.val ∧ (r.A P).map Fin.val = r.senders.map ZMod.val ∧ (r.S P).length = P.T ∧
      (r.A P).length = r.senders.length ∧ (r.S P).Nodup ∧ (r.A P).Nodup := by
  obtain ⟨-, -, h3, h4, h5, -, -, h8, h9, -⟩ := h
  have e1 : (r.S P).map Fin.val = _ := parties_map h5
  have e2 : (r.A P).map Fin.val = _ := parties_map h9
  refine ⟨e1, e2, by simpa [h3] using congrArg List.length e1, by simpa using congrArg List.length e2, ?_, ?_⟩
  · exact List.Nodup.of_map Fin.val (e1 ▸ h4.map (ZMod.val_injective q))
  · exact List.Nodup.of_map Fin.val (e2 ▸ h8.map (ZMod.val_injective q))
end Refine.GyreHelped.Hand
