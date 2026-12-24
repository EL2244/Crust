import Refine.ChainBoard.Proof.StoredPlace

/-! # The reader of stored boards -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

theorem zip_concat {α β : Type} {l : List α} {m : List β} (h : l.length = m.length) (x : α) (y : β) :
    (l ++ [x]).zip (m ++ [y]) = l.zip m ++ [(x, y)] := List.zip_append h

theorem stored_parties (hw : Wide) (b : Slice U8) (a n : Usize) (h : a.val ≤ b.val.length) (small : a.val ≤ 2 ^ 38)
    (hn : n.val ≤ 128) : form.parties b a n ⦃ r =>
      (∀ x ∈ r, x.1.val.length = n.val ∧ x.2.val.length = n.val ∧ rest b a.val = (x.1.val.zip x.2.val).flatMap partyBytes) ∧
      ∀ l : List (U8 × Option board.Place), l.length = n.val → rest b a.val = l.flatMap partyBytes →
        ∃ x ∈ r, x.1.val.zip x.2.val = l ⦄ := by
  have big := usize_big
  unfold form.parties form.parties_loop
  refine cut (fun x : alloc.vec.Vec U8 × alloc.vec.Vec (Option board.Place) × Usize × Bool =>
    (x.2.2.2 = true → x.1.val.length = n.val ∧ x.2.1.val.length = n.val ∧
      (x.1.val.zip x.2.1.val).flatMap partyBytes <+: rest b a.val ∧
      x.2.2.1.val = a.val + ((x.1.val.zip x.2.1.val).flatMap partyBytes).length) ∧
    ∀ l : List (U8 × Option board.Place), l.length = n.val → l.flatMap partyBytes <+: rest b a.val →
      x.2.2.2 = true ∧ x.1.val.zip x.2.1.val = l) ?_ ?_
  · refine index_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec (Option board.Place) × Usize × Bool) =>
      (x.2.2.2 = true → x.1.val.length = k ∧ x.2.1.val.length = k ∧ x.2.2.1.val ≤ b.val.length ∧
        x.2.2.1.val ≤ a.val + 156 * k ∧ (x.1.val.zip x.2.1.val).flatMap partyBytes <+: rest b a.val ∧
        x.2.2.1.val = a.val + ((x.1.val.zip x.2.1.val).flatMap partyBytes).length) ∧
      ∀ l : List (U8 × Option board.Place), l.length = n.val → l.flatMap partyBytes <+: rest b a.val →
        x.2.2.2 = true ∧ x.1.val.zip x.2.1.val = l.take k) _ _ _ _ (by simp) (by simp [h]) ?_ ?_
    · rintro i it it' ⟨s, p, t, valid⟩ hi e ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold form.parties_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      cases valid
      · exact ret ⟨_, rfl, by simp, fun l k1 k2 => absurd (h2 l k1 k2).1 (by simp)⟩
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1 rfl
      simp only [if_true]
      refine spec_bind (stored_party hw b t g3 (by omega)) fun o ⟨r1, r2⟩ => ?_
      have next : ∀ l : List (U8 × Option board.Place), ∀ k1 : l.length = n.val, l.flatMap partyBytes <+: rest b a.val →
          partyBytes (l[i.val]'(by omega)) <+: rest b t.val := by
        intro l k1 k2
        have z := (h2 l k1 k2).2
        rw [← List.take_append_drop i.val l, List.flatMap_append, ← z, prefix_split, ← g6,
          List.drop_eq_getElem_cons (by omega), List.flatMap_cons, prefix_split] at k2
        exact k2.2.1
      rcases o with _ | ⟨u, v, w⟩
      · exact ret ⟨_, rfl, by simp, fun l k1 k2 => absurd (r2 _ trivial (next l k1 k2)) (by simp)⟩
      obtain ⟨-, q1, q2, q3⟩ := r1 _ rfl
      have := party_le (u, v)
      dsimp only at q1 q2 q3
      simp only [uncurry_apply_pair]
      step as ⟨s', hs⟩
      step as ⟨p', hp⟩
      have z : s'.val.zip p'.val = s.val.zip p.val ++ [(u, v)] := by rw [hs, hp, zip_concat (g1.trans g2.symm)]
      refine ⟨_, rfl, fun _ => ⟨by simp [hs, g1], by simp [hp, g2], q3, by dsimp only; omega, ?_, ?_⟩, fun l k1 k2 => ⟨rfl, ?_⟩⟩
      · dsimp only
        rw [z, List.flatMap_append, prefix_split, ← g6]
        exact ⟨g5, by simpa using q1⟩
      · dsimp only
        rw [z, List.flatMap_append, List.length_append, q2, g6]
        simp [Nat.add_assoc]
      · dsimp only
        have y := r2 _ trivial (next l k1 k2)
        simp only [Option.map_some, Option.some.injEq] at y
        rw [z, (h2 l k1 k2).2, y, List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
    · rintro it it' ⟨s, p, t, valid⟩ e ⟨h1, h2⟩
      unfold form.parties_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      refine ret ⟨_, rfl, fun k => ?_, fun l k1 k2 => ?_⟩
      · obtain ⟨g1, g2, -, -, g5, g6⟩ := h1 k
        exact ⟨g1, g2, g5, g6⟩
      · have := h2 l k1 k2
        rwa [List.take_of_length_le k1.le] at this
  · rintro ⟨s, p, t, valid⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [uncurry_apply_pair]
    cases valid
    · exact ret ⟨by simp, fun l k1 k2 => absurd (h2 l k1 (k2 ▸ List.prefix_rfl)).1 (by simp)⟩
    obtain ⟨g1, g2, g5, g6⟩ := h1 rfl
    simp only [if_true]
    split_ifs with k
    · refine ret ⟨?_, fun l k1 k2 => ⟨_, rfl, (h2 l k1 (k2 ▸ List.prefix_rfl)).2⟩⟩
      rintro _ ⟨⟩
      have : t.val = b.val.length := by scalar_tac
      exact ⟨g1, g2, (g5.eq_of_length (by rw [rest_length]; omega)).symm⟩
    · refine ret ⟨by simp, fun l k1 k2 => absurd ?_ k⟩
      have z := (h2 l k1 (k2 ▸ List.prefix_rfl)).2
      have := congrArg List.length k2
      rw [rest_length, ← z] at this
      scalar_tac

theorem stage_spec (x : U8) : form.stage x ⦃ o => ∀ g, o = some g ↔ rank (stage g) = x.val ⦄ := by
  unfold form.stage
  split
  iterate 4 exact ret fun g => by cases g <;> simp [stage, rank] <;> decide
  rename_i h0 h1 h2 h3
  refine ret fun g => ?_
  simp only [reduceCtorEq, false_iff]
  intro e
  cases g <;> simp only [stage, rank] at e
  exacts [h0 (UScalar.eq_of_val_eq e.symm), h1 (UScalar.eq_of_val_eq e.symm), h2 (UScalar.eq_of_val_eq e.symm),
    h3 (UScalar.eq_of_val_eq e.symm)]

theorem roots_le (r : Roots) : r.bytes.length ≤ 102 := by
  rcases r with ⟨_ | _, _, _ | _⟩ <;> simp [Roots.bytes, flagged]

theorem places_bytes {H : Calls} {c : board.Session} (hc : Formed c) :
    ((List.range' 1 (session H c).rules.n).flatMap fun j =>
      (session H c).steps j :: flagged Place.bytes ((session H c).posts j)) =
      (c.steps.val.zip c.posts.val).flatMap partyBytes := by
  have l1 : c.steps.val.length = c.setup.val.n.val := hc.2.1
  have l2 : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  simp only [List.flatMap]
  congr 1
  refine List.ext_getElem (by simp [session, rulesOf, l1, l2]) fun i h1 h2 => ?_
  have hi : i < c.setup.val.n.val := by simpa [session, rulesOf] using h1
  simp only [List.getElem_map, List.getElem_range', List.getElem_zip, partyBytes, session, one_mul, Nat.add_comm 1 i,
    places_at (show i < c.posts.val.length by omega)]
  simp [nats, show i < c.steps.val.length by omega]

theorem session_parts {H : Calls} {c : board.Session} (hc : Formed c) {b : Slice U8} {a : ℕ} :
    rest b a = (session H c).bytes ↔ be 2 c.round.val <+: rest b a ∧ be 2 c.named.val <+: rest b (a + 2) ∧
      [rank (stage c.stage)] <+: rest b (a + 4) ∧ be 8 c.since.val <+: rest b (a + 5) ∧
      setBytes' c.participants <+: rest b (a + 13) ∧ setBytes' c.readers <+: rest b (a + 29) ∧
      (roots c.roots).bytes <+: rest b (a + 45) ∧
      rest b (a + 45 + (roots c.roots).bytes.length) = (c.steps.val.zip c.posts.val).flatMap partyBytes := by
  have tail : ∀ x y : Bytes, rest b a = x ++ y ↔ x <+: rest b a ∧ rest b (a + x.length) = y := by
    intro x y
    have e : rest b (a + x.length) = (rest b a).drop x.length := by simp [rest]
    rw [e]
    exact ⟨fun k => by rw [k]; simp, fun ⟨⟨t, k1⟩, k2⟩ => by rw [← k1] at k2 ⊢; simpa using k2⟩
  unfold Session.bytes
  rw [places_bytes hc, tail]
  show (be 2 c.round.val ++ be 2 c.named.val ++ [rank (stage c.stage)] ++ be 8 c.since.val ++ setBytes' c.participants ++
    setBytes' c.readers ++ (roots c.roots).bytes <+: rest b a ∧ rest b (a + (be 2 c.round.val ++ be 2 c.named.val ++
      [rank (stage c.stage)] ++ be 8 c.since.val ++ setBytes' c.participants ++ setBytes' c.readers ++
      (roots c.roots).bytes).length) = _) ↔ _
  simp only [prefix_split, List.length_append, be_length, set_length, List.length_singleton, and_assoc, ← Nat.add_assoc]

theorem stored_session (hw : Wide) (H : Calls) (b : Slice U8) (a : Usize) (st : alloc.sync.Arc varve.setup.Setup)
    (hs : SetUp st.val) (h : a.val ≤ b.val.length) (small : a.val ≤ 2 ^ 30) : form.session b a st ⦃ o => ∀ c, o = some c ↔
      c.setup = st ∧ Formed c ∧ c.closed = none ∧ rest b a.val = (session H c).bytes ⦄ := by
  have n45 : (45#usize).val = 45 := rfl
  have none' : (∀ c, c.setup = st → Formed c → rest b a.val ≠ (session H c).bytes) → ∀ c : board.Session,
      none = some c ↔ c.setup = st ∧ Formed c ∧ c.closed = none ∧ rest b a.val = (session H c).bytes :=
    fun k c => ⟨by simp, fun g => absurd g.2.2.2 (k c g.1 g.2.1)⟩
  unfold form.session
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  split_ifs with k
  swap
  · refine ret (none' fun c _ hc e => k (hy.2 ?_))
    have := prefix_le ((session_parts hc).1 e).2.2.2.2.2.1
    rw [set_length] at this; omega
  have l := hy.1 k
  refine spec_bind (plus b a 4#usize (by simp; omega)) fun i hi => ?_
  have hi : i.val = a.val + 4 := hi
  rw [index_at b i (by omega)]
  simp only [bind_tc_ok]
  have first : [b.val[i.val].val] <+: rest b (a.val + 4) := hi ▸ one_prefix.2 ⟨by omega, rfl⟩
  refine spec_bind (stage_spec _) fun o ho => ?_
  rcases o with _ | g
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (none' fun c _ hc e => by cases (ho c.stage).2 (clash ((session_parts hc).1 e).2.2.1 first))
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (plus b a _ l) fun i2 h2 => spec_bind (roots_spec b i2 (by omega)) fun o1 ⟨r1, r2⟩ => ?_
  rw [show i2.val = a.val + 45 by omega] at r1 r2
  rcases o1 with _ | ⟨r, next⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (none' fun c _ hc e => by cases r2 _ trivial ((session_parts hc).1 e).2.2.2.2.2.2.1)
  obtain ⟨-, q1, q2, q3⟩ := r1 _ rfl
  have := roots_le (roots r)
  dsimp only at q1 q2 q3
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, deref]
  refine spec_bind (stored_parties hw b next st.val.n q3 (by omega) hs.1.2.1) fun o2 ⟨p1, p2⟩ => ?_
  have back : ∀ c, c.setup = st → Formed c → rest b a.val = (session H c).bytes →
      c.roots = r ∧ ∃ x ∈ o2, x.1.val.zip x.2.val = c.steps.val.zip c.posts.val := by
    intro c e hc g
    obtain ⟨-, -, -, -, -, -, g1, g2⟩ := (session_parts hc).1 g
    obtain rfl : r = c.roots := by simpa using r2 _ trivial g1
    have l1 : c.steps.val.length = c.setup.val.n.val := hc.2.1
    have l2 : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
    exact ⟨rfl, p2 _ (by simp [l1, l2, e]) (q2 ▸ g2)⟩
  rcases o2 with _ | ⟨steps, posts⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (none' fun c e hc g => by obtain ⟨-, _, ⟨⟩, -⟩ := back c e hc g)
  obtain ⟨l1, l2, p1⟩ := p1 _ rfl
  dsimp only at l1 l2 p1
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreCloneClone.clone, lift]
  refine spec_bind (fixed_spec 2#usize b a (by simp; omega)) fun a1 f1 => ?_
  refine spec_bind (plus b a 5#usize (by simp; omega)) fun i4 (h4 : i4.val = a.val + 5) => ?_
  refine spec_bind (fixed_spec 8#usize b i4 (by simp; omega)) fun a2 f2 => ?_
  refine spec_bind (plus b a 13#usize (by simp; omega)) fun i6 (h6 : i6.val = a.val + 13) => ?_
  refine spec_bind (wide_at b i6 (by omega)) fun w1 f3 => ?_
  refine spec_bind (plus b a 29#usize (by simp; omega)) fun i8 (h8 : i8.val = a.val + 29) => ?_
  refine spec_bind (wide_at b i8 (by omega)) fun w2 f4 => ?_
  refine spec_bind (plus b a 2#usize (by simp; omega)) fun i10 (h10 : i10.val = a.val + 2) => ?_
  refine spec_bind (fixed_spec 2#usize b i10 (by simp; omega)) fun a3 f5 => ret fun c => ?_
  rw [← from_be16] at f1 f5
  rw [← from_be64, h4] at f2
  rw [h6] at f3
  rw [h8] at f4
  rw [h10] at f5
  constructor
  · rintro ⟨⟩
    refine ⟨rfl, ⟨hs, l1, l2, by simp⟩, rfl, (session_parts ⟨hs, l1, l2, by simp⟩).2 ⟨f1, f5, ?_, f2, f3, f4, q1, q2 ▸ p1⟩⟩
    rw [(ho g).1 rfl]; exact first
  · rintro ⟨e, hc, cl, g'⟩
    obtain ⟨er, _, ⟨⟩, z⟩ := back c e hc g'
    dsimp only at z
    obtain ⟨g1, g2, g3, g4, g5, g6, -, -⟩ := (session_parts hc).1 g'
    have m1 : c.steps.val.length = c.setup.val.n.val := hc.2.1
    have m2 : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
    have es : steps = c.steps := vec_ext (by
      have := congrArg (List.map Prod.fst) z
      rwa [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at this)
    have ep : posts = c.posts := vec_ext (by
      have := congrArg (List.map Prod.snd) z
      rwa [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at this)
    have eg : g = c.stage := by simpa using (ho c.stage).2 (clash g3 first)
    rw [← be16_inj (same g1 f1 (by simp)), ← be16_inj (same g2 f5 (by simp)), ← be64_inj (same g4 f2 (by simp)),
      ← set_inj (same g5 f3 (by simp [setBytes'])), ← set_inj (same g6 f4 (by simp [setBytes'])), es, ep, eg, ← er, ← e, ← cl]

theorem board_from_bytes (hw : Wide) (H : Calls) (b : Slice U8) (setup : Option (alloc.sync.Arc varve.setup.Setup))
    (hs : ∀ st ∈ setup, SetUp st.val) : form.Board.from_bytes b setup ⦃ o => ∀ x, o = some x ↔
      match x.session with
      | some c => setup = some c.setup ∧ Formed c ∧ c.closed = none ∧ nats b.val = (boardOf H x).bytes
      | none => ∃ rest, nats b.val = (roots x.running).bytes ++ rest ∧ (setup = none ∨ rest = []) ⦄ := by
  have zero : (0#usize).val = 0 := rfl
  have some_bytes : ∀ r c, (boardOf H ⟨r, some c⟩).bytes = (roots r).bytes ++ (session H c).bytes := fun _ _ => rfl
  have long : ∀ c, 0 < (session H c).bytes.length := fun c => by simp [Session.bytes]
  unfold form.Board.from_bytes
  refine spec_bind (roots_spec b _ (by simp)) fun o ⟨r1, r2⟩ => ?_
  rw [zero, rest_zero] at r1 r2
  rcases o with _ | ⟨r, a⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret ?_
    rintro ⟨x, _ | c⟩ <;> simp only [reduceCtorEq, false_iff]
    · rintro ⟨t, e, -⟩
      cases r2 x trivial ⟨t, e.symm⟩
    · rintro ⟨-, -, -, e⟩
      cases r2 x trivial ⟨_, e.symm⟩
  obtain ⟨-, ⟨t, q1⟩, q2, q3⟩ := r1 _ rfl
  dsimp only at q1 q2 q3
  have one : ∀ x u, nats b.val = (roots x).bytes ++ u ↔ x = r ∧ u = t := fun x u =>
    ⟨fun e => by
      obtain rfl : r = x := by simpa using r2 x trivial ⟨u, e.symm⟩
      exact ⟨rfl, List.append_cancel_left (e.symm.trans q1.symm)⟩, fun ⟨e1, e2⟩ => by rw [e1, e2, q1]⟩
  have et : rest b a.val = t := by rw [rest, ← q1, q2, Nat.zero_add, List.drop_left]
  have lt : t.length = b.val.length - a.val := by rw [← et, rest_length]
  have := roots_le (roots r)
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  rcases setup with _ | st
  · refine ret ?_
    rintro ⟨x, _ | c⟩
    · simp [one, eq_comm]
    · simp
  dsimp only
  split_ifs with k
  · have k : a.val < b.val.length := by scalar_tac
    refine spec_bind (stored_session hw H b a st (hs _ rfl) q3 (by omega)) fun o ho => ?_
    rw [et] at ho
    have key : ∀ x : board.Board, o.map (fun c => (⟨r, some c⟩ : board.Board)) = some x ↔ match x.session with
        | some c => some st = some c.setup ∧ Formed c ∧ c.closed = none ∧ nats b.val = (boardOf H x).bytes
        | none => ∃ rest, nats b.val = (roots x.running).bytes ++ rest ∧ (False ∨ rest = []) := by
      rintro ⟨x, _ | c⟩
      · simp only [one, false_or]
        refine ⟨by cases o <;> simp, ?_⟩
        rintro ⟨_, ⟨-, rfl⟩, rfl⟩
        simp at lt; omega
      · simp only [some_bytes, one, Option.map_eq_some_iff, board.Board.mk.injEq, Option.some.injEq]
        constructor
        · rintro ⟨_, e, rfl, rfl⟩
          obtain ⟨g1, g2, g3, g4⟩ := (ho _).1 e
          exact ⟨g1.symm, g2, g3, rfl, g4.symm⟩
        · rintro ⟨g1, g2, g3, rfl, g4⟩
          exact ⟨c, (ho c).2 ⟨g1.symm, g2, g3, g4.symm⟩, rfl, rfl⟩
    cases o
    · simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact ret key
    · simp only [branch_some, bind_tc_ok]
      exact ret key
  · have k : t = [] := List.length_eq_zero_iff.1 (by scalar_tac)
    refine ret ?_
    rintro ⟨x, _ | c⟩
    · simp [one, k, eq_comm]
    · simp only [some_bytes, one, Option.some.injEq, board.Board.mk.injEq, reduceCtorEq, and_false, false_iff]
      rintro ⟨-, -, -, -, e⟩
      have := long c
      simp [e, k] at this

end Refine.ChainBoard.Proof
