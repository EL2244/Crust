import Refine.MoulinUnaided.Proof.StoredCom
/-! # src/task.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
theorem encode_same : ∀ {ps ps' : List Bytes}, (∀ p ∈ ps, p.length < 2 ^ 61) → (∀ p ∈ ps', p.length < 2 ^ 61) →
    encode ps = encode ps' → ps = ps'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [encode, leftEncode] at h
  | p :: ps, p' :: ps', hl, hl', h => by
    have := hl p List.mem_cons_self; have := hl' p' List.mem_cons_self
    rw [encode_cons, encode_cons] at h
    obtain ⟨e, h⟩ := leftEncode_inj (by omega) (by omega) h
    obtain ⟨rfl, h2⟩ := List.append_inj h (by omega)
    rw [encode_same (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) h2]
theorem decode_some {n y ps} (h : decode n y = some ps) : ps.length = n ∧ encode ps = y ∧ ∀ p ∈ ps, p.length < 2 ^ 61 := by
  unfold decode at h
  split at h
  · exact Option.some.inj h ▸ (‹∃ _, _›).choose_spec
  · cases h
theorem le_low {x : ℕ} (h : x < 256) : le 2 x = [.ofNat 256 x, 0] := by
  rw [le_eq, le_succ, le_succ, Nat.div_eq_of_lt h]; rfl
theorem wide_length (S : List ℕ) : (S.flatMap (le 2)).length = 2 * S.length := by
  induction S <;> simp_all [List.flatMap_cons]; omega
theorem wide_zero : ∀ {S : List ℕ}, (∀ x ∈ S, x < 256) → ∀ i, (S.flatMap (le 2)).getD (2 * i + 1) 0 = 0
  | [], _, _ => rfl
  | x :: S, h, i => by
    rw [List.flatMap_cons, le_low (h x List.mem_cons_self)]
    cases i with
    | zero => rfl
    | succ i => exact wide_zero (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
theorem wide_inj : ∀ {S T : List ℕ}, (∀ x ∈ S, x < 256) → (∀ x ∈ T, x < 256) → S.flatMap (le 2) = T.flatMap (le 2) → S = T
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by have := congrArg List.length h; simp only [wide_length] at this; simp at this
  | x :: S, y :: T, hS, hT, h => by
    have := hS x List.mem_cons_self; have := hT y List.mem_cons_self
    obtain ⟨a, b⟩ := List.append_inj h (by simp)
    rw [le_inj (w := 2) (by omega) (by omega) a,
      wide_inj (fun x hx => hS x (List.mem_cons_of_mem _ hx)) (fun x hx => hT x (List.mem_cons_of_mem _ hx)) b]
theorem Job.Formed.kind {j : Job} (h : j.Formed) : j.kind < 256 ^ 1 := by obtain ⟨-, -, -, -, -, h | ⟨-, h | h⟩⟩ := h <;> omega
theorem Job.Formed.inj {j k : Job} (hj : j.Formed) (hk : k.Formed) (h : j.parts = k.parts) : j = k := by
  simp only [Job.parts, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨a, b, c, d, e, f⟩ := h
  have := le_inj hj.kind hk.kind a
  have := le_inj (w := 1) hj.1 hk.1 b
  have := wide_inj hj.2.2.2.2.1 hk.2.2.2.2.1 (List.append_inj d (by simp)).2
  cases j; cases k; simp_all
theorem Job.Formed.short {j : Job} (h : j.Formed) : j.parts.length ≤ 8 ∧ ∀ p ∈ j.parts, p.length < 2 ^ 61 := by
  obtain ⟨-, a, b, -, -, c⟩ := h
  have t : j.title.length ≤ 64 := by obtain ⟨-, e, -⟩ | ⟨e, -⟩ := c <;> simp [e]
  have m : j.more.length ≤ 2 ∧ ∀ p ∈ j.more, p.length = 64 := by
    obtain ⟨-, -, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := c
    · simp [e]
    · simp [e]
    · refine ⟨by simpa using (congrArg List.length e).le, fun p hp => ?_⟩
      have := List.mem_map_of_mem (f := List.length) hp; simpa [e] using this
  refine ⟨by simp [Job.parts]; omega, fun p hp => ?_⟩
  simp only [Job.parts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | hp
  · decide
  all_goals first | (rw [m.2 p hp]; norm_num) | (simp only [List.length_append, length_le, wide_length]; omega) | omega
theorem digest_part (s : Slice U8) : moulin_core.hash.digest s ⦃ r => r.elim (s.val.length ≠ 64) fun a => a.val = s.val ⦄ := by
  unfold moulin_core.hash.digest core.array.TryFromArrayCopySlice.try_from
  split <;> simp_all [core.result.Result.ok]
theorem options : (∀ {T} (a : T), core.option.Option.Insts.CoreOpsTry_traitTry.branch (some a) = ok (.Continue a)) ∧
    (∀ {T}, core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none)) ∧
    ∀ {T}, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual T none = ok none :=
  ⟨fun _ => rfl, rfl, rfl⟩
/-- The digest in a part, with the operator ? on its absence. -/
theorem digest_then {β : Type} (s : Slice U8) {f : Array U8 64#usize → Result (Option β)} {post}
    (no : s.val.length ≠ 64 → post none) (k : ∀ a : Array U8 64#usize, a.val = s.val → f a ⦃ post ⦄) :
    (do let o ← moulin_core.hash.digest s
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | .Continue a => f a
        | .Break r => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual β r) ⦃ post ⦄ := by
  refine spec_bind (digest_part s) fun o ho => ?_
  cases o <;> simp only [options, bind_tc_ok]
  · exact (spec_ok _).2 (no ho)
  · exact k _ ho
theorem part_then {β : Type} {y : Slice U8} {l : alloc.vec.Vec moulin_core.hash.Span} {ps} (h : Spans (bytes y.val) l.val ps) (i : Usize)
    (hi : i.val < ps.length) {f : Slice U8 → Result β} {post} (k : ∀ p : Slice U8, bytes p.val = ps.getD i.val [] → f p ⦃ post ⦄) :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) l i
        let p ← moulin_core.hash.Span.of s y
        f p) ⦃ post ⦄ := by
  have := h.length_eq
  step as ⟨s, hs⟩
  have e := (List.forall₂_iff_get.1 h).2 i (by omega) hi
  simp only [List.get_eq_getElem, ← hs, bytes_length] at e
  refine spec_bind (span_of ⟨e.1, e.2.1⟩) fun p hp => k p ?_
  rw [hp, bytes_drop, bytes_take, ← e.2.2, List.getD_eq_getElem _ _ hi]
theorem narrowed_spec (z : Slice U8) : task.narrowed z ⦃ o => match o with
    | some u => ∃ n l, u.val = n :: l ∧ bytes z.val = byte n :: (nats l).flatMap (le 2)
    | none => ∀ n (S : List ℕ), (∀ x ∈ S, x < 256) → bytes z.val ≠ n :: S.flatMap (le 2) ⦄ := by
  unfold task.narrowed
  step as ⟨r, hr⟩
  split
  · refine (spec_ok _).2 fun n S _ e => ?_
    have := congrArg List.length e
    simp only [bytes_length, List.length_cons, wide_length] at this; scalar_tac
  have odd : z.val.length % 2 = 1 := by scalar_tac
  step as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨m, hm⟩
  have := z.property
  have two : 2 * m.val + 1 ≤ z.val.length ∧ z.val.length ≤ 2 * m.val + 1 := by scalar_tac
  refine spec_bind (Pₘ := fun r => ∃ l, r.1.val = a :: l ∧ (r.2 = 0#u8 → bytes z.val = byte a :: (nats l).flatMap (le 2)) ∧
    ((∀ i < m.val, z.val[2 * i + 2]! = 0#u8) → r.2 = 0#u8)) ?_ fun ⟨u, h⟩ ⟨l, h1, h2, h3⟩ => ?_
  · unfold task.narrowed_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8 × U8) => ∃ l, r.1.val = a :: l ∧ l.length = k ∧
      (r.2 = 0#u8 → bytes (z.val.take (2 * k + 1)) = byte a :: (nats l).flatMap (le 2)) ∧ ((∀ i < k, z.val[2 * i + 2]! = 0#u8) → r.2 = 0#u8))
      _ _ _ _ (by simp) ⟨[], by simp [alloc.slice.Slice.into_vec], rfl, fun _ => ?_, fun _ => rfl⟩
      (fun i it it' ⟨u, h⟩ hi e ⟨l, h1, h0, h2, h3⟩ => ?_) fun it it' ⟨u, h⟩ e ⟨l, h1, _, h2, h3⟩ => ?_
    · rw [List.take_succ_eq_append_getElem (by scalar_tac), ha]; rfl
    · unfold task.narrowed_loop.body
      simp only [e, bind_tc_ok]
      dsimp only at *
      have : u.val.length = i.val + 1 := by simp [h1, h0]
      have : 2 * i.val + 2 < z.val.length := by omega
      step as ⟨i1, a1⟩
      step as ⟨i2, a2⟩
      step as ⟨x, hx⟩
      step as ⟨u', hu⟩
      step as ⟨i4, a4⟩
      step as ⟨i5, a5⟩
      step as ⟨v, hv⟩
      step as ⟨h', hh, _⟩
      have z0 : h' = 0#u8 ↔ h = 0#u8 ∧ v = 0#u8 := by simp only [UScalar.eq_equiv, hh, UScalar.val_or]; exact Nat.or_eq_zero_iff
      refine ⟨(u', h'), rfl, l ++ [x], by simp [hu, h1], by simp [h0], fun c => ?_, fun c => z0.2 ⟨h3 fun j hj => c j (by omega), ?_⟩⟩
      · rw [show 2 * (i.val + 1) + 1 = 2 * i.val + 1 + 1 + 1 by omega, List.take_succ_eq_append_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega), bytes_append, bytes_append, h2 (z0.1 c).1, nats, nats, List.map_append,
          List.flatMap_append]
        have e1 : z.val[2 * i.val + 1]'(by omega) = x := by rw [hx]; congr 1; omega
        have e2 : z.val[2 * i.val + 1 + 1]'(by omega) = 0#u8 := by rw [← (z0.1 c).2, hv]; congr 1; omega
        rw [e1, e2]; simp [le_two]; rfl
      · rw [← c i (by omega), ← Ring.get_of hv]; congr 1; omega
    · unfold task.narrowed_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, h1, fun c => by rw [← h2 c, List.take_of_length_le (by omega)], h3⟩
  change (if h = 0#u8 then _ else _) ⦃ _ ⦄
  split
  · exact (spec_ok _).2 ⟨a, l, h1, h2 ‹_›⟩
  · refine (spec_ok _).2 fun n S hS e => absurd (h3 fun i hi => ?_) ‹_›
    have := bytes_getD (l := z.val) (i := 2 * i + 2) (by omega)
    rw [e, List.getD_cons_succ, wide_zero hS] at this
    rw [getElem!_pos _ _ (by omega)]; exact UScalar.eq_of_val_eq this.symm
variable [X : Ext]
/-- The list of signers in a part, with the operator ? on a malformed one. -/
theorem signers_then {β : Type} (z : Slice U8) {f : alloc.vec.Vec U8 → Result (Option β)} {post}
    (no : (∀ S : List ℕ, S.length < 256 → S.IsChain (· < ·) → (∀ x ∈ S, x < 256) → bytes z.val ≠ le 1 S.length ++ S.flatMap (le 2)) → post none)
    (k : ∀ v : alloc.vec.Vec U8, v.val.length < 256 → (nats v.val).IsChain (· < ·) →
      bytes z.val = le 1 (nats v.val).length ++ (nats v.val).flatMap (le 2) → f v ⦃ post ⦄) :
    (do let o ← task.narrowed z
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | .Continue u => do
          let o ← task.rising u.deref
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
          match cf with
          | .Continue v => f v
          | .Break r => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual β r
        | .Break r => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual β r) ⦃ post ⦄ := by
  refine spec_bind (narrowed_spec z) fun o ho => ?_
  cases o with
  | none => simp only [options, bind_tc_ok]; exact (spec_ok _).2 (no fun S _ _ h => by rw [le_one]; exact ho _ S h)
  | some u =>
    obtain ⟨n, l, e1, e2⟩ := ho
    simp only [options, bind_tc_ok]
    refine spec_bind (rising_spec u.deref) fun o ho => ?_
    rw [deref_val, e1, bytes_cons, rising, vals_bytes] at ho
    have up : (bytes l).Pairwise (· < ·) ↔ (nats l).IsChain (· < ·) := by
      rw [List.isChain_iff_pairwise, ← vals_bytes, List.pairwise_map]; rfl
    have lt : ∀ x ∈ nats l, x < 256 := fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; scalar_tac
    cases o with
    | none =>
      simp only [options, bind_tc_ok]
      refine (spec_ok _).2 (no fun S a b c e => ?_)
      rw [e2, le_one, List.singleton_append, List.cons.injEq] at e
      obtain rfl := wide_inj lt c e.2
      rw [if_pos ⟨by rw [e.1]; simpa [nats] using a, up.2 b⟩] at ho; cases ho
    | some v =>
      simp only [options, bind_tc_ok]
      split at ho
      · rename_i c
        have e : nats v.val = nats l := Option.some.inj ho
        have n1 : (nats l).length = (byte n).val := by simpa [nats] using c.1.symm
        have := congrArg List.length e
        exact k v (by have := (byte n).isLt; simp only [nats, List.length_map] at *; omega) (e ▸ up.1 c.2)
          (by rw [e2, e, le_one, n1, Fin.ofNat_val_eq_self]; rfl)
      · cases ho
theorem task_parse {y : Slice U8} : task.Task.read labels.NAME y ⦃ o => match o with
    | some t => (jobOf t).Formed ∧ encode (jobOf t).parts = bytes y.val ∧ t.design = labels.NAME
    | none => ∀ j : Job, j.Formed → encode j.parts ≠ bytes y.val ⦄ := by
  unfold task.Task.read
  refine spec_bind (spans_most_spec y _) fun o ho => ?_
  cases o <;> simp only [options, bind_tc_ok]
  · exact (spec_ok _).2 fun j f e => by have := ho _ f.short.1; rw [← e, decode_encode f.short.2] at this; cases this
  rename_i l
  obtain ⟨-, ps, hd, sp⟩ := ho
  obtain ⟨len, enc, short⟩ := decode_some hd
  generalize hp : (fun o : Option task.Task => match o with
    | some t => (jobOf t).Formed ∧ encode (jobOf t).parts = bytes y.val ∧ t.design = labels.NAME
    | none => ∀ j : Job, j.Formed → encode j.parts ≠ bytes y.val) = post
  have no (h : ∀ j : Job, j.Formed → j.parts = ps → False) : post none :=
    hp ▸ fun j f e => h j f (encode_same f.short.2 short (e.trans enc.symm))
  have yes (t : task.Task) (f : (jobOf t).Formed) (e : (jobOf t).parts = ps) (d : t.design = labels.NAME := by rfl) :
      post (some t) := hp ▸ ⟨f, e ▸ enc, d⟩
  have ll : (alloc.vec.Vec.len l).val = ps.length := by simpa using len.symm
  clear hp hd len enc short
  have one {s : Slice U8} (h : ¬ (s.len != 1#usize) = true) : ∃ x, s.val = [x] := List.length_eq_one_iff.1 (by scalar_tac)
  refine either (fun _ => ?_) fun _ => ?_
  · exact (spec_ok _).2 (no fun j _ e => by have := congrArg List.length e; simp [Job.parts] at this; scalar_tac)
  have six : 6 ≤ ps.length := by scalar_tac
  have six' : ∀ i : Usize, i.val < 6 → i.val < ps.length := fun i h => h.trans_le six
  refine part_then sp _ (six' _ (by decide)) fun p0 h0 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have nm : bytes labels.NAME.val = ascii "moulin-u" := by unfold labels.NAME; decide
  rw [to_slice_val, ← bytes_inj, h0, nm] at hb
  refine either (fun _ => ?_) fun _ => ?_
  swap; · exact (spec_ok _).2 (no fun j _ e => absurd (hb.2 (by rw [← e]; rfl)) ‹_›)
  have g0 := hb.1 ‹_›
  refine part_then sp _ (six' _ (by decide)) fun p1 h1 => ?_
  refine either (fun _ => ?_) fun _ => ?_
  · exact (spec_ok _).2 (no fun j _ e => by have := congrArg List.length h1; rw [← e] at this; simp [Job.parts] at this; scalar_tac)
  obtain ⟨k, hk⟩ := one ‹_›
  refine part_then sp _ (six' _ (by decide)) fun p2 h2 => ?_
  refine either (fun _ => ?_) fun _ => ?_
  · exact (spec_ok _).2 (no fun j _ e => by have := congrArg List.length h2; rw [← e] at this; simp [Job.parts] at this; scalar_tac)
  obtain ⟨a, ha⟩ := one ‹_›
  refine part_then sp _ (six' _ (by decide)) fun q1 r1 => ?_
  have e1 : q1.val = [k] := by rw [← hk, ← bytes_inj, r1, h1]
  have := congrArg List.length e1
  step as ⟨k', hk'⟩
  obtain rfl : k' = k := by simp [hk', e1]
  refine part_then sp _ (six' _ (by decide)) fun q2 r2 => ?_
  have e2 : q2.val = [a] := by rw [← ha, ← bytes_inj, r2, h2]
  have := congrArg List.length e2
  step as ⟨a', ha'⟩
  obtain rfl : a' = a := by simp [ha', e2]
  refine part_then sp _ (six' _ (by decide)) fun nm h5 => part_then sp _ (six' _ (by decide)) fun p3 h3 => ?_
  refine digest_then p3 (fun c => no fun j f e => c (by rw [← bytes_length, h3, ← e]; exact f.2.1)) fun cm hcm => ?_
  refine part_then sp _ (six' _ (by decide)) fun p4 h4 => ?_
  refine signers_then p4 (fun c => no fun j f e => c _ f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 (by rw [h4, ← e]; rfl)) fun v v1 v2 v3 => ?_
  obtain ⟨z0, z1, z2, z3, z4, z5, more, rfl⟩ : ∃ a b c d e f g, ps = a :: b :: c :: d :: e :: f :: g := by
    match ps, six with
    | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  change z0 = _ at g0; change _ = z1 at h1; change _ = z2 at h2; change _ = z3 at h3; change _ = z4 at h4; change _ = z5 at h5
  rw [hk] at h1; rw [ha] at h2; rw [← hcm] at h3; rw [v3] at h4
  subst g0 h1 h2 h3 h4 h5
  have lt : ∀ x ∈ nats v.val, x < 256 := fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact a.bv.isLt
  have ones (x : U8) : bytes [x] = le 1 x.val := by rw [le_one, byte_ofNat]; rfl
  have shape (j : Job) (f : j.Formed) {u0 u2 u3 u4 : Bytes} (e : j.parts = u0 :: bytes [k'] :: u2 :: u3 :: u4 :: bytes nm.val :: more) :
      j.kind = k'.val ∧ j.title.length = nm.val.length ∧ j.more = more := by
    simp only [Job.parts, List.cons_append, List.nil_append, List.cons.injEq, ones] at e
    exact ⟨le_inj f.kind k'.bv.isLt e.2.1, by rw [e.2.2.2.2.2.1, bytes_length], e.2.2.2.2.2.2⟩
  have base : a'.val < 256 ∧ (bytes cm.val).length = 64 ∧ (nats v.val).length < 256 := ⟨a'.bv.isLt, by simp, by simpa [nats] using v1⟩
  simp only [List.length_cons] at ll
  have k1 : (k' = 1#u8) = (k'.val = 1) := by simp [UScalar.eq_equiv]
  have k2 : (k' = 2#u8) = (k'.val = 2) := by simp [UScalar.eq_equiv]
  have k3 : (k' = 3#u8) = (k'.val = 3) := by simp [UScalar.eq_equiv]
  have l6 : (l.len = 6#usize) = (more.length = 0) := by simp only [UScalar.eq_equiv, ll]; simp
  have l8 : (l.len = 8#usize) = (more.length = 2) := by simp only [UScalar.eq_equiv, ll]; simp
  simp only [k1, k2, k3, l6, l8]
  by_cases c1 : k'.val = 1
  · simp only [c1, if_true, Nat.reduceEqDiff, if_false]
    refine either (fun _ => ?_) fun _ => ?_
    · step as ⟨em, hem⟩
      refine either (fun _ => ?_) fun _ => ?_
      · have e : nm.val = [] := by simpa using hem.mp ‹_›
        obtain rfl := List.length_eq_zero_iff.1 ‹more.length = 0›
        exact (spec_ok _).2 (yes _ ⟨base.1, base.2.1, base.2.2, v2, lt, .inl ⟨rfl, rfl, rfl⟩⟩ (by simp [jobOf, Job.parts, ones, c1, e]))
      · refine (spec_ok _).2 (no fun j f e => ?_)
        have s := shape j f e
        obtain ⟨-, t, -⟩ | ⟨-, t | t⟩ := f.2.2.2.2.2 <;> [skip; omega; omega]
        rw [t] at s
        exact absurd (hem.mpr (by simpa using s.2.1.symm)) ‹_›
    · refine (spec_ok _).2 (no fun j f e => ?_)
      have s := shape j f e
      obtain ⟨-, -, t⟩ | ⟨-, t | t⟩ := f.2.2.2.2.2 <;> [skip; omega; omega]
      exact absurd (by rw [← s.2.2, t]; rfl) ‹¬ more.length = 0›
  have title (j : Job) (f : j.Formed) {u0 u2 u3 u4 : Bytes} (e : j.parts = u0 :: bytes [k'] :: u2 :: u3 :: u4 :: bytes nm.val :: more) : nm.val.length = 64 := by
    have s := shape j f e
    obtain ⟨t, -⟩ | ⟨t, -⟩ := f.2.2.2.2.2 <;> omega
  by_cases c2 : k'.val = 2
  · simp only [c2, if_true, Nat.reduceEqDiff, if_false]
    refine either (fun _ => ?_) fun _ => ?_
    · refine digest_then nm (fun c => no fun j f e => c (title j f e)) fun d hd => ?_
      obtain rfl := List.length_eq_zero_iff.1 ‹more.length = 0›
      exact (spec_ok _).2 (yes _ ⟨base.1, base.2.1, base.2.2, v2, lt, .inr ⟨by simp [jobOf], .inl ⟨rfl, rfl⟩⟩⟩
        (by simp [jobOf, Job.parts, ones, c2, hd]))
    · refine (spec_ok _).2 (no fun j f e => ?_)
      have s := shape j f e
      obtain ⟨t, -⟩ | ⟨-, ⟨-, t⟩ | t⟩ := f.2.2.2.2.2 <;> [omega; skip; omega]
      exact absurd (by rw [← s.2.2, t]; rfl) ‹¬ more.length = 0›
  have three (j : Job) (f : j.Formed) {u0 u2 u3 u4 : Bytes} (e : j.parts = u0 :: bytes [k'] :: u2 :: u3 :: u4 :: bytes nm.val :: more) : k'.val = 3 ∧ more.map List.length = [64, 64] := by
    have s := shape j f e
    obtain ⟨t, -⟩ | ⟨-, ⟨t, -⟩ | t⟩ := f.2.2.2.2.2 <;> [omega; omega; exact ⟨by omega, s.2.2 ▸ t.2⟩]
  simp only [c1, c2, if_false]
  refine either (fun _ => ?_) fun _ => ?_
  swap; · exact (spec_ok _).2 (no fun j f e => absurd (three j f e).1 ‹_›)
  refine either (fun _ => ?_) fun _ => ?_
  swap; · exact (spec_ok _).2 (no fun j f e => absurd (by simpa using congrArg List.length (three j f e).2) ‹_›)
  obtain ⟨z6, z7, rfl⟩ := List.length_eq_two.1 ‹more.length = 2›
  refine digest_then nm (fun c => no fun j f e => c (title j f e)) fun d hd => part_then sp _ (by simp) fun p6 h6 => ?_
  change _ = z6 at h6
  refine digest_then p6 (fun c => no fun j f e => c ?_) fun d6 hd6 => part_then sp _ (by simp) fun p7 h7 => ?_
  · have := (three j f e).2; rw [← bytes_length, h6]; simp at this; exact this.1
  change _ = z7 at h7
  refine digest_then p7 (fun c => no fun j f e => c ?_) fun d7 hd7 => ?_
  · have := (three j f e).2; rw [← bytes_length, h7]; simp at this; exact this.2
  exact (spec_ok _).2 (yes _ ⟨base.1, base.2.1, base.2.2, v2, lt, .inr ⟨by simp [jobOf], .inr ⟨rfl, by simp [jobOf]⟩⟩⟩
    (by simp [jobOf, Job.parts, ones, ‹k'.val = 3›, hd, hd6, hd7, h6, h7]))
theorem admit_of {y : Bytes} {j : Job} (f : j.Formed) (e : encode j.parts = y) : Job.admit y = .ok j := by
  have ex : ∃ j : Job, j.Formed ∧ encode j.parts = y := ⟨j, f, e⟩
  rw [Job.admit, dif_pos ex, ex.choose_spec.1.inj f (encode_same ex.choose_spec.1.short.2 f.short.2 (ex.choose_spec.2.trans e.symm))]
theorem task_read (y : Slice U8) : task.Task.read labels.NAME y ⦃ o => o.map jobOf = (Job.admit (bytes y.val)).toOption ⦄ := by
  refine spec_mono task_parse fun o ho => ?_
  cases o
  · rw [Job.admit, dif_neg fun ⟨j, f, e⟩ => ho j f e]; rfl
  · rw [admit_of ho.1 ho.2.1]; rfl
theorem partsOf_eq (t : task.Task) (dm : t.design = labels.NAME) : partsOf t = (jobOf t).parts := by
  have nm : bytes labels.NAME.val = ascii "moulin-u" := by unfold labels.NAME; decide
  simp [partsOf, jobOf, Job.parts, nats, dm, nm]; cases t.kind <;> rfl
variable (w : Wide)
include w
theorem admit_spec (y : Slice U8) : task.Task.admit labels.NAME y ⦃ r => Ends (fun t j => jobOf t = j ∧ j.Formed ∧ t.design = labels.NAME) r (Job.admit (bytes y.val)) ⦄ := by
  unfold task.Task.admit
  refine spec_bind task_parse fun o ho => ?_
  cases o
  · rw [Job.admit, dif_neg fun ⟨j, f, e⟩ => ho j f e]; exact (spec_ok _).2 rfl
  · rw [admit_of ho.1 ho.2.1]; exact (spec_ok _).2 (And.intro rfl ⟨ho.1, ho.2.2⟩)
variable {t : task.Task} (ht : t.signers.val.length < 256) (dm : t.design = labels.NAME)
include ht dm
theorem task_write : task.Task.write t ⦃ y => bytes y.val = encode (jobOf t).parts ⦄ := by
  unfold Wide at w
  have all : (jobOf t).parts.length ≤ 8 ∧ ∀ p ∈ (jobOf t).parts, p.length ≤ 1000 := by
    have n : ((t.name.map (bytes ·.val)).getD []).length ≤ 64 := by cases t.name <;> simp
    have m : ((t.resharing.map (·.val.map (bytes ·.val))).getD []).length ≤ 2 ∧
        ∀ p ∈ (t.resharing.map (·.val.map (bytes ·.val))).getD [], p.length = 64 := by cases t.resharing <;> simp
    refine ⟨by simp only [Job.parts, jobOf, List.length_append, List.length_cons, List.length_nil]; omega, fun p hp => ?_⟩
    simp only [Job.parts, jobOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | hp
    · decide
    all_goals first | (rw [m.2 p hp]; norm_num) | omega | (simp [wide_length, nats, -List.length_flatMap] <;> omega)
  unfold task.Task.write
  refine spec_bind (parts_spec (by omega)) fun v hv => ?_
  rw [partsOf_eq _ dm, ← deref_val] at hv
  refine spec_bind (encode_owned_spec _ (hv ▸ fun p hp => by have := all.2 p hp; omega) ?_) fun u hu => ?_
  · have := List.sum_le_card_nsmul ((jobOf t).parts.map (·.length + 10)) 1010 (by simpa using fun p hp => by have := all.2 p hp; omega)
    rw [hv]; simp only [List.length_map, smul_eq_mul] at this; omega
  simp only [secret_deref, bind_tc_ok]
  exact spec_mono (to_vec_spec _) fun r hr => by rw [hr, deref_val, hu, hv]
theorem task_is (y : Slice U8) : task.Task.is t y ⦃ r => Ends (fun _ _ => True) r (check .Task (encode (jobOf t).parts = bytes y.val)) ⦄ := by
  unfold task.Task.is
  refine spec_bind (task_write w ht dm) fun v hv => spec_bind (same_spec _ _) fun b hb => ?_
  rw [deref_val, ← bytes_inj, hv] at hb
  rw [check_eq, check]
  cases b
  · rw [if_neg (by simp), if_neg fun e => by simpa using hb.2 e]; exact (spec_ok _).2 rfl
  · rw [if_pos rfl, if_pos (hb.1 rfl)]; exact (spec_ok _).2 trivial
theorem task_hash : task.Task.hash t ⦃ d => bytes d.val = calls.digest "task" (jobOf t).parts ⦄ := by
  have lab : bytes labels.TASK.val = purpose "task" := by unfold labels.TASK; rw [toStr_bytes _ (by decide)]; decide
  unfold task.Task.hash
  refine spec_bind (parts_spec (by omega)) fun v hv => spec_mono (answers.owned _ _) fun d hd => ?_
  rw [hd, lab, deref_val, hv, partsOf_eq _ dm, Calls.digest]
omit dm in
theorem task_place (up : (jobOf t).signers.Nodup) (i : U8) :
    task.Task.place t i ⦃ r => Ends (fun x k => x.val = k ∧ k < t.signers.val.length) r ((jobOf t).place i.val) ⦄ := by
  change (nats t.signers.val).Nodup at up
  have len : (nats t.signers.val).length = t.signers.val.length := by simp [nats]
  have le := List.idxOf_le_length (a := i.val) (l := nats t.signers.val)
  unfold task.Task.place
  refine spec_bind (Pₘ := fun r : Usize => r.val = (nats t.signers.val).idxOf i.val) ?_ fun p hp => ?_
  · generalize hx : (nats t.signers.val).idxOf i.val = x at le ⊢
    unfold task.Task.place_loop
    refine index_loop _ (fun k (r : Usize) => r.val = if x < k then x else t.signers.val.length) _ _ _ _ (by simp) (by simp)
      (fun j it it' r hj e hr => ?_) fun it it' r e hr => ?_
    · unfold task.Task.place_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨u, hu⟩
      have at' : (nats t.signers.val)[j.val]'(by scalar_tac) = u.val := by simp [nats, hu]
      split
      · have := up.idxOf_getElem j (by scalar_tac)
        rw [at', ‹u = i›, hx] at this
        exact (spec_ok _).2 ⟨j, rfl, by rw [this, if_pos (by omega)]⟩
      · have : x ≠ j.val := fun c => by
          have := List.getElem_idxOf (x := i.val) (xs := nats t.signers.val) (by scalar_tac)
          simp only [hx, c, at'] at this; scalar_tac
        exact (spec_ok _).2 ⟨r, rfl, by rw [hr]; exact if_congr (by omega) rfl rfl⟩
    · unfold task.Task.place_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hr]; split <;> scalar_tac⟩
  simp only [check_eq, bind_tc_ok, Job.place, jobOf]
  by_cases c : i.val ∈ nats t.signers.val
  · have := List.idxOf_lt_length_of_mem c
    rw [if_pos (by scalar_tac)]
    simp only [branch_ok, bind_tc_ok, c, if_true]
    exact (spec_ok _).2 (And.intro hp (by omega))
  · have := List.idxOf_eq_length_iff.2 c
    rw [if_neg (by scalar_tac)]
    simp only [branch_err, residual_err, bind_tc_ok, c, if_false]
    exact (spec_ok _).2 rfl
end Refine.MoulinUnaided.Wire
