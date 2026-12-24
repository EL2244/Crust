import Refine.GlazeJoined.Proof.Sign.Answer
/-! # Answer, as a whole -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem used_padded {n : ℕ} {d : Digest} {x : Bytes} (h : Padded d x) (l : x.length = n) : Glaze.Argument.used n d = x := by
  rw [Glaze.Argument.used, h, List.take_left' l]
theorem cut_take (n k : ℕ) (b : Bytes) : cut n k (b.take (n * k)) = cut n k b := List.map_congr_left fun j hj => by
  have := Nat.mul_le_mul_left n (List.mem_range.1 hj)
  rw [Nat.mul_succ] at this
  rw [List.drop_take, List.take_take, min_eq_left (by omega)]

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem holds_runs {p} (G : Good (setting g A Φ) K p) (P : Pool) (hP : P.ready = readyOf p.ready) (b : Usize) (hb : b.val < p.state.val.length)
    (c : sign.Called) (hc : BlockGood (setting g A Φ) (.Proved c)) (l : Usize)
    (hl : l.val ∈ verified p.place.val p.ready.set.val.length (setting g A Φ).T) (link : Fours) (hw : Words link.val) (x : Slice U8) :
    Runs (p.holds g b c l link x) (P.holds cshake (setting g A Φ) b.val ⟨c.y.val.val.map ip, bytes c.content.val, c.attempt.val, bytes c.c_tilde.val,
      c.scores.val.map fp, text c.seeds⟩ l.val (fourOf link) (bytes x.val)).run fun r y => y = if r then .ok () else .error .proof := by
  have w := E.max
  have hd := E.depth
  obtain ⟨p1, p2⟩ := E.sizes.per
  obtain ⟨b1, b2⟩ := G.lt hb
  obtain ⟨h1, h2⟩ := E.hash
  obtain ⟨c1, -, c2, c3⟩ := hc
  obtain ⟨k1, k2, k3⟩ := G.shaped.places
  have ls := (E.id G).2
  have pl := G.place
  have lt := verified_lt (Nat.zero_lt_of_lt pl.2) hl
  have nl := k3 _ (pl.1 ▸ hl)
  simp only [alloc.vec.Vec.length, signers_eq] at k1 k2 ls c2 lt nl
  unfold sign.Pool.holds Pool.holds
  simp only [gd, bind_tc_ok, lift, (late_off E.made).1, (late_off E.made).2.2.1, Bool.false_eq_true, if_false, per_eq, ← h1]
  generalize g.follows.numbers.layout.block.digest = n at h1 ⊢
  have hn : 1 ≤ n.val ∧ n.val ≤ 64 := by omega
  refine rb (depth_spec E.w64 _ (by omega)) fun d ed => ?_
  have m1 : n.val * d.val ≤ 64 * 9 := Nat.mul_le_mul hn.2 (by omega)
  refine rb (Usize.mul_spec (by scalar_tac)) fun ct ec => rb (Usize.add_spec (by scalar_tac)) fun st es => ?_
  have es : st.val = n.val * d.val := by scalar_tac
  rw [← ed]
  split
  · rw [need_neg (by simp; scalar_tac)]; exact Glaze.Runs.ok rfl
  have le : n.val * d.val ≤ x.val.length := by scalar_tac
  rw [need_pos (by simpa using le), lift_ok, run_option]
  refine rb (vec_at _ l lt) fun i e1 => rb (vec_at _ l (by omega)) fun o e2 => rb (vec_at _ l (by omega)) fun ti e3 => ?_
  rw [show P.ready.set[l.val]! = i.val by rw [hP, e1]; exact at_map _ _ lt, at_map fp _ (by omega), ← e2,
    show P.ready.ties[l.val]! = fourOf ti by rw [hP, e3]; exact at_map _ _ (by omega)]
  refine Glaze.Runs.bind (statement_runs E p.ready P hP b c.attempt ⟨b2, c1⟩ ⟨i, c.content, c.c_tilde, o, link, ti⟩
    ⟨c3 _ (e2 ▸ List.getElem_mem _), hw, G.words.2.2.2 ti (.inr (.inr (e3 ▸ List.getElem_mem _)))⟩) fun s y _ ⟨f1, f2, _⟩ => ?_
  subst f1
  refine rb (slice_from x st (by omega)) fun π eπ => ?_
  rw [run_option, show (bytes x.val).drop (n.val * d.val) = bytes π.val by rw [eπ, bytes_drop, es]]
  refine Glaze.Runs.bind (E.given.verifies E.w64 _ s f2 π) fun r y hy hr => ?_
  cases hr with
  | none => rw [need_neg (by simp)]; exact Glaze.Runs.ok rfl
  | @some r y hr =>
    obtain ⟨l1, l2⟩ := opened_length hy
    rw [← h1] at l1 l2
    have m2 : n.val * (b.val + 1) ≤ n.val * p.ready.blocks.val := Nat.mul_le_mul_left _ b1
    have m3 : n.val * (b.val + 1) ≤ 64 * 2 ^ 16 := Nat.mul_le_mul hn.2 b2
    rw [Nat.mul_succ] at m2 m3
    refine rb (slice_to x ct (by omega)) fun s1 e4 => rb (shorts_spec n hn s1) fun path e5 => ?_
    rw [show s1.length = n.val * d.val by simp [e4]; omega, Nat.mul_div_cancel_left _ hn.1, e4, bytes_take, ec, cut_take] at e5
    refine rb (climb_spec n hn _ (by simp) _ _ _) fun rt e6 => rb (node_spec n hn _ (by simp) _ _) fun nd e7 => rb (array_to nd n hn.2) fun s5 e8 =>
      rb (vec_at _ l (by omega)) fun v e9 => rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun j ej => ?_
    have ej : j.val = b.val + 1 := ej
    refine rb (Usize.mul_spec (by rw [ej, Nat.mul_succ]; scalar_tac)) fun a2 ea2 => ?_
    rw [ej, Nat.mul_succ] at ea2
    rw [getElem!_pos _ _ (by omega), ← e9, ← h1] at nl
    refine rb (vec_range v a a2 (by omega)) fun s6 e10 => ?_
    rw [e6, deref_val, used_cut e5 (by simp; rw [Nat.mul_comm]; exact le), used_padded hr.1 l1, used_padded hr.2 l2, to_slice_val] at e7
    have k5 : bytes s5.val = _ := (by rw [e8, bytes_take]; rfl : bytes s5.val = Glaze.Argument.used n.val nd).trans
      (used_padded e7 (Glaze.Argument.read_length ..))
    have k6 : (P.ready.nodes[l.val]!.drop (n.val * b.val)).take n.val = bytes s6.val := by
      rw [hP, show (readyOf p.ready).nodes[l.val]! = bytes v.val from e9 ▸ at_map _ _ (by omega), e10, bytes_take, bytes_drop, ea,
        show a2.val - n.val * b.val = n.val by omega]
    rw [slice_eq, k6]
    refine Glaze.Runs.ok ?_
    by_cases q : s5.val = s6.val
    · rw [need_pos ⟨_, rfl, k5.symm.trans (congrArg bytes q)⟩, decide_eq_true q]; rfl
    · rw [need_neg fun ⟨_, m, h⟩ => q (bytes_inj.1 (k5.trans (by cases m; exact h))), decide_eq_false q]; rfl

theorem answer_loop_runs {p} (G : Good (setting g A Φ) K p) (P : Pool) (hP : P.ready = readyOf p.ready) (msg : Slice U8) (b : Usize)
    (hb : b.val < p.state.val.length) (c : sign.Called) (hc : BlockGood (setting g A Φ) (.Proved c)) (e : Usize)
    (he : 12 ≤ e.val ∧ e.val ≤ msg.val.length ∧ e.val < 2 ^ 20) (links : Vec Fours)
    (hl : links.val.length = p.ready.set.val.length ∧ ∀ x ∈ links.val, Words x.val) (places : Vec Usize)
    (hp : nats places.val = verified p.place.val p.ready.set.val.length (setting g A Φ).T) (rs : Vec (Usize × Usize))
    (hr : rs.val.length = places.val.length ∧ ∀ s ∈ rs.val, s.1.val ≤ s.2.val ∧ s.2.val ≤ msg.val.length) {σ : Type} (s s' : σ) :
    let C : Called := ⟨c.y.val.val.map ip, bytes c.content.val, c.attempt.val, bytes c.c_tilde.val, c.scores.val.map fp, text c.seeds⟩
    Runs (sign.Pool.answer_loop1 ⟨0#usize, places.len⟩ p.ready.sid p.ready.last p.ready.toss p.ready.set p.ready.party p.ready.group p.ready.name
      p.ready.blocks p.ready.per_block p.ready.e p.ready.mu p.ready.own_links p.ready.links p.ready.nodes p.ready.ties p.ready.seeds p.ready.caps
      p.ready.leaves p.ready.nu p.ready.early p.ready.roots p.ready.halves p.place p.state g K msg b c.y c.content c.attempt c.c_tilde c.scores c.seeds
      e links places rs) (keep s (((nats places.val).zip (rs.val.map (piece (bytes msg.val)))).forM (fun (l, x) =>
        P.holds cshake (setting g A Φ) b.val C l (links.val.map fourOf)[l]! x) >>= fun _ => pure (Pool.respond cshake (setting g A Φ) (keyOf g A K)
          (digest cshake "glaze-joined/label" [C.content, two C.attempt, packF C.scores, ((bytes msg.val).drop 12).take (e.val - 12)])
          (Glaze.Steering.challenge (setting g A Φ).S C.ct) C.y, s'))) fun r y => outcome text r = y.1 ∧ y.2 = match y.1 with | .ok _ => s' | _ => s := by
  intro C
  have hH := HEAD_val
  have sg := E.sizes.signers
  unfold sign.Pool.answer_loop1
  generalize hz : (nats places.val).zip _ = z
  have lz : z.length = places.val.length := by simp [← hz, hr.1]
  suffices ∀ n (it : Span), it.end = places.len → it.start.val + n = places.val.length → Runs (loop _ it) (keep s ((z.drop it.start.val).forM _ >>= _)) _ from
    this _ _ rfl (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro it h1 h2
    obtain ⟨⟨o, it'⟩, nx, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
    rw [h1, if_neg (by simp; omega)] at e1
    obtain ⟨rfl, -⟩ := e1
    rw [Glaze.loop_turn, List.drop_of_length_le (by omega)]
    simp only [sign.Pool.answer_loop1.body, nx, bind_tc_ok, lift, zd, uncurry_apply_pair, bind_assoc]
    obtain ⟨-, c2, c3, c4⟩ := hc
    refine rb (put_fps_spec _ (c.scores.val.map fp) ⟨by rw [deref_val]; exact c4, by rw [deref_val]⟩ (by simp [c3, signers_eq]; omega)) fun v ⟨e1, l1⟩ =>
      rb (slice_range msg _ e (by omega)) fun s4 e2 => rb (digest_spec (named "glaze-joined/label" (by simp)) _
        (by simp [e2, c3, signers_eq] at l1 ⊢; omega)) fun lb e3 => rb (hash_bytes_spec E.made) fun n ⟨en, hn⟩ => rb (array_to _ n (by simp; omega)) fun ct e4 =>
      rb (challenge_spec E.made E.w64 ct (bytes c.c_tilde.val) ⟨by rw [e4, bytes_take, en], by simp [e4, ← en]; omega⟩) fun ch ⟨e5, sm⟩ =>
      rb (respond_spec E lb ch sm _ (by rw [deref_val]; exact c2)) fun out e6 => Glaze.Runs.ok ⟨congrArg Except.ok ?_, rfl⟩
    rw [e6, e3, e5, deref_val]
    simp only [parts, to_slice_val, Array.make, Array.from_val, List.map_cons, List.map_nil, deref_val, Glaze.two_bytes, e2, bytes_take, bytes_drop, hH,
      show bytes v.val = _ from e1]
    rfl
  | succ n ih =>
    intro it h1 h2
    obtain ⟨⟨o, it'⟩, nx, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
    rw [h1, if_pos (by simp; omega)] at e1
    obtain ⟨rfl, e1⟩ := e1
    have hi : it.start.val < places.val.length := by omega
    rw [Glaze.loop_turn, List.drop_eq_getElem_cons (by omega), List.forM, bind_assoc, keep_bind]
    simp only [sign.Pool.answer_loop1.body, nx, bind_tc_ok, uncurry_apply_pair, bind_assoc, alloc.vec.Vec.index_slice_index]
    refine rb (vec_at' _ _ hi) fun l el => ?_
    have ml : l.val ∈ verified p.place.val p.ready.set.val.length (setting g A Φ).T := hp ▸ List.mem_map_of_mem (el ▸ List.getElem_mem _)
    have lt := verified_lt (Nat.zero_lt_of_lt G.place.2) ml
    have lt' : l.val < links.val.length := lt.trans_eq hl.1.symm
    refine rb (vec_at' _ l lt') fun lk e3 => rb (vec_at' _ _ (hr.1 ▸ hi)) fun sp e4 => ?_
    obtain ⟨u, v⟩ := sp
    simp only [uncurry_apply_pair, bind_assoc]
    refine rb (vec_at' _ _ (hr.1 ▸ hi)) fun sp e5 => ?_
    rw [← e4] at e5; subst e5
    simp only [uncurry_apply_pair, bind_assoc]
    refine rb (slice_range msg u v (hr.2 _ (e4 ▸ List.getElem_mem _))) fun x ex => ?_
    have ez : z[it.start.val]'(by omega) = (l.val, bytes x.val) := by
      simp only [← hz, List.getElem_zip, List.getElem_map, ← e4, piece, ex, bytes_take, bytes_drop, nats, ← el]
    rw [ez]
    simp only [at_map fourOf _ lt', ← e3]
    have hh := holds_runs E G P hP b hb c hc l ml lk (hl.2 _ (e3 ▸ List.getElem_mem _)) x
    generalize ExceptT.run _ = res at hh ⊢
    refine Glaze.Runs.bind hh fun r y _ hy => ?_
    subst hy
    cases r with
    | false => simp only [Bool.false_eq_true, if_false, bind_tc_ok]; exact Glaze.Runs.ok ⟨rfl, rfl⟩
    | true =>
      simp only [if_true, bind_tc_ok, ← e1]
      exact ih it' (e2.trans h1) (by omega)

theorem answer_runs {p} (G : Good (setting g A Φ) K p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (p.answer g K msg) ((poolOf p).answer cshake (setting g A Φ) (keyOf g A K) (bytes msg.val)) (Gave (setting g A Φ) K) := by
  have w := E.max
  have hH := HEAD_val
  have hL := LINK_val
  have sg := E.sizes.signers
  have ls := (E.id G).2
  have pl := G.place.2
  obtain ⟨p1, p2⟩ := E.sizes.per
  simp only [alloc.vec.Vec.length] at ls pl
  unfold sign.Pool.answer Pool.answer
  refine on_block (fun e he => ?_) fun b he hb => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind, after_error]; exact refused G e
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  rw [state_at p hb]
  refine rb (vec_at _ b hb) fun y ey => ?_
  have gx := G.state _ (List.getElem_mem hb)
  rw [← ey] at gx ⊢
  obtain ⟨b1, b2⟩ := G.lt hb
  cases y with
  | Proved c =>
    simp only [bind_tc_ok, if_true, phaseOf]
    refine rb (vec_mut _ b hb) ?_
    rintro ⟨y, back⟩ ⟨e1, hv⟩
    rw [← ey] at e1; subst e1
    have G' := G.put _ _ .Spent (hv _) trivial
    have no (e) := refused G' e
    rw [put_eq p _ _ _ (hv _)] at no
    have lP : (poolOf p).ready.set.length = p.ready.set.len.val := by simp [poolOf, readyOf]
    show Runs _ (keep _ _) _
    simp only [uncurry_apply_pair, core.mem.replace, bind_tc_ok, gd, lP]
    refine rb (Usize.mul_spec (by rw [hL]; scalar_tac)) fun a ea => rb (Usize.add_spec (by rw [ea, hL]; scalar_tac)) fun e ee => ?_
    have ee : e.val = 12 + 22 * p.ready.set.len.val := by rw [ee, ea, hL, hH, Nat.mul_comm]
    have lt : p.ready.set.len.val = p.ready.set.val.length := by simp
    rw [← ee]
    split
    · rw [need_neg (by simp; scalar_tac)]; exact no .Malformed
    have le : e.val ≤ msg.val.length := by scalar_tac
    rw [need_pos (by simpa using le), lift_ok]
    refine rb (slice_range msg _ e (by omega)) fun s es => rb (read_links_spec E.w64 s _ ⟨by omega, by simp only [es, List.length_take, List.length_drop]; omega⟩)
      fun o ⟨e2, h2⟩ => ?_
    rw [show 22 * p.ready.set.len.val = e.val - 12 by omega, show ((bytes msg.val).drop 12).take (e.val - 12) = bytes s.val by
      rw [es, bytes_take, bytes_drop, hH], ← e2]
    cases o with
    | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact no .Malformed
    | some links =>
    obtain ⟨l2, w2⟩ := h2 _ rfl
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, orElse, Option.elim_some, lift_ok]
    refine rb (verified_spec _ _ _ (by omega)) fun places e3 => ?_
    have l3 : places.val.length ≤ 25 := by have := congrArg List.length e3; simp [verified] at this; omega
    rw [show verified (poolOf p).place _ (setting g A Φ).T = _ from e3.symm, nats_length]
    refine rb (spans_spec w msg hm e _ le (by simp; omega)) fun o ⟨e4, h4⟩ => ?_
    rw [show places.val.length = places.len.val by simp, ← e4]
    cases o with
    | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact no .Malformed
    | some rs =>
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, Option.elim_some, lift_ok]
    obtain ⟨q1, -, q3, q4⟩ := E.shares G hb
    have m1 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul b2.le p2
    have c1 := gx.1
    simp only [per_eq, Nat.succ_mul] at q1 c1 ⊢
    refine rb (Usize.mul_spec (by scalar_tac)) fun u eu => rb (Usize.add_spec (by scalar_tac)) fun t et => rb (Usize.div_spec t (by simp)) fun q eq => ?_
    have eq : q.val = (b.val * g.row.core.per_block.val + c.attempt.val) / 4 := by rw [← eu, ← et]; exact eq
    refine rb (vec_at _ p.place (by omega)) fun x ex => rb (vec_at _ q (by omega)) fun y ey => rb (fours_ne x y (w2 _ (ex ▸ List.getElem_mem _))
      (G.words.2.2.2 y (.inl (ey ▸ List.getElem_mem _)))) fun ne e5 => ?_
    rw [← eq, show (links.val.map fourOf)[(poolOf p).place]! = fourOf x from ex ▸ at_map _ _ (show p.place.val < _ by omega),
      show (poolOf p).ready.own[q.val]! = fourOf y from ey ▸ at_map _ _ (by omega)]
    split
    · rename_i c; rw [need_neg (e5.1 c)]; exact no .Coordinator
    rename_i c5
    rw [need_pos (not_not.1 (mt e5.2 c5)), lift_ok]
    refine rb (sum_links_spec links _ ⟨l2, w2⟩) fun sm ⟨w6, e6⟩ => rb (vec_at _ q (by omega)) fun z ez =>
      rb (fours_ne sm z w6 (G.words.2.2.2 z (.inr (.inl (ez ▸ List.getElem_mem _))))) fun ne e7 => ?_
    rw [← e6, show (poolOf p).ready.links[q.val]! = fourOf z from ez ▸ at_map _ _ (by omega)]
    split
    · rename_i c; rw [need_neg (e7.1 c)]; exact no .Nobody
    rename_i c7
    rw [need_pos (not_not.1 (mt e7.2 c7)), lift_ok]
    have al := answer_loop_runs E G' (poolOf p) rfl msg b (by simp [hv, hb]) c gx e (by omega) links ⟨l2.trans lt, w2⟩
        places (lt ▸ e3) rs ⟨by simpa using (h4 _ rfl).1, (h4 _ rfl).2⟩ ((poolOf p).put b.val .spent) ((poolOf p).put b.val .spent)
    rw [show ((bytes msg.val).drop 12).take (e.val - 12) = bytes s.val by rw [es, bytes_take, bytes_drop, hH]] at al
    refine Runs.then _ al ?_
    rintro r y ⟨h1, h2⟩
    refine (spec_ok _).2 ⟨h1, ?_, G'⟩
    rw [put_eq p _ _ _ (hv _), h2]; split <;> rfl
  | _ => simp only [bind_tc_ok]; exact refused G .Coordinator

end Refine.GlazeJoined.Sign
