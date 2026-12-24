import Refine.RimeOpen.Proof.JudgeBase
import Refine.RimeOpen.Proof.Model
import Refine.RimeOpen.Proof.Wraps
/-! # judge.rs: reveal and revealed -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Rime.Open Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
  {t : Record φ κ} {x : judge.OpenSession}

theorem content_eq (c : OpenForm.Blame.Asked ℓ) : t.content O g c = contentAt O g t.S c.pick c.cms c.sealed c.ctx c.M := by
  simp only [Record.content, OpenForm.Blame.content, digest, value_bind, value_pure]; rfl
theorem picks_eq (c : OpenForm.Blame.Asked ℓ) :
    t.picks O g c = fun m => steerAt (hashAt O) g.A g.key ℓ.hidden (t.content O g c).mu (t.opened O g c m) := by
  simp only [Record.picks, picks, value_each, value_steer, content_eq]; rfl
theorem sum_signers {M : Type} [AddCommMonoid M] (S : SignerSet (G φ κ)) (f : Fin ℓ.n → M) : ((listOf S.1).map f).sum = ∑ j ∈ S.1, f j := by
  rw [← List.sum_toFinset _ (listOf_nodup S.1)]; congr 1; ext j; simp
theorem listOf_erase' {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : listOf (S.erase i) = (listOf S).filter (· ≠ i) := by
  simp only [listOf, List.filter_filter]
  exact List.filter_congr fun j _ => by simp
/-- A loop that appends the bytes f of each entry of L. -/
theorem flat_loop {ι : Type} (L : List ι) (f : ι → Bytes) (B : ℕ) (hB : ∀ a, (f a).length ≤ B) (n : Usize) (hn : n.val = L.length)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (hs : ∀ (i : Usize) it it' s (hi : i.val < L.length), nextOf it = ok (some i, it') → s.val.length ≤ B * i.val →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ bytes s'.val = bytes s.val ++ f L[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new U8) ⦃ r => bytes r.val = L.flatMap f ⦄ := by
  refine spec_mono (same_loop body (fun k s => s.val.length ≤ B * k ∧ bytes s.val = (L.take k).flatMap f) n _ ⟨by simp, by simp⟩ ?_ hd)
    fun r h => by rw [h.2, hn, List.take_length]
  rintro i it it' s hi e ⟨h1, h2⟩
  refine spec_mono (hs i it it' s (hn ▸ hi) e h1) ?_
  rintro _ ⟨s', rfl, h⟩
  refine ⟨_, rfl, ?_, by rw [h, h2, List.take_succ_eq_append_getElem (hn ▸ hi), List.flatMap_append, List.flatMap_singleton]⟩
  have := hB L[i.val]
  rw [of_bytes h, List.length_append, Rust.bytes_length, Nat.mul_succ]; omega
theorem Highs.coef {b : ℕ} {v : List Poly} {w : Index ℓ → Wrap b} (h : Highs v w) (m : Index ℓ) (i : Fin (6 * 256)) :
    coef v (1536 * m.val + i.val) = (w m i).val := by
  have := i.isLt
  obtain ⟨a, e, ha⟩ := h.2 m ⟨i.val / 256, by omega⟩ ⟨i.val % 256, by omega⟩
  rw [Tie.coef, show (1536 * m.val + i.val) / 256 = 6 * m.val + i.val / 256 by omega, show (1536 * m.val + i.val) % 256 = i.val % 256 by omega,
    List.getElem!_eq_getElem?_getD, show v[6 * m.val + i.val / 256]? = some a from e, Option.getD_some, co1, ha]
  congr 3; exact Fin.ext (by rw [finProdFinEquiv_apply_val]; dsimp only; omega)
variable [X : rime.Ext] (hX : Computes φ O) (hy : Keyed O y g)
include hy
theorem live_sum_spec (rs : Slice judge.Record) {S : SignerSet (G φ κ)} {w : Fin ℓ.n → Index ℓ → Wrap ℓ.t} (hl : rs.val.length = (listOf S.1).length)
    (hw : ∀ m (hm : m < (listOf S.1).length), Highs (rs.val[m]!).highs.val (w (listOf S.1)[m])) {pick : Key} (hp : AreLive x.live.val ℓ.K pick) :
    judge.OpenSession.live_sum x y rs ⦃ r => bytes r.val = wraps fun m : Fin ℓ.K => ∑ j ∈ S.1, w j (live ℓ.K pick m) ⦄ := by
  obtain ⟨-, -, -, -, k125, -, -, b11, b13⟩ := line_sizes ℓ hy.row.mem
  have k6 := hy.row.level.k; have := big
  unfold judge.OpenSession.live_sum judge.OpenSession.live_sum_loop0 judge.OpenSession.live_sum_loop1
  refine spec_bind (bits_open hy.row) fun b hb => spec_bind (nonces_spec hy) fun n hn => ?_
  step as ⟨n6, h6⟩
  rw [k6, hn] at h6
  refine spec_bind (Coord.zeros_spec _) fun z ⟨z1, z2⟩ => spec_bind (same_loop _ (fun k (a : alloc.vec.Vec Poly) =>
    a.val.length = 6 * (ℓ.K + 4) ∧ ∀ (m : Index ℓ) (i : Fin (6 * 256)), coef a.val (1536 * m.val + i.val) =
      (((((listOf S.1).take k).map w).sum m i).val : ℤ)) _ _ ⟨z1.trans h6, fun m i => ?_⟩ ?_ fun it it' a e => ?_) fun a ⟨a1, a2⟩ => ?_
  · have := m.isLt; have := i.isLt
    rw [z2 _ (by omega)]; simp
  · rintro k it it' a hk e ⟨a1, a2⟩
    have hk : k.val < (listOf S.1).length := by simpa [hl] using hk
    unfold judge.OpenSession.live_sum_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index rs k (by omega)) fun c hc => ?_
    subst hc
    refine spec_bind (pack_add_wrapped_spec _ _ a.slice b (by omega) ((congrArg List.length (deref_val _)).trans ((hw _ hk).1.trans a1.symm)))
      fun s ⟨s1, s2⟩ => (spec_ok _).2 ⟨_, rfl, s1.trans a1, fun m i => ?_⟩
    have := m.isLt; have := i.isLt
    refine (s2 _ (by rw [show a.slice.length = _ from a1]; omega)).trans ?_
    rw [show coef a.slice.val _ = _ from a2 m i, deref_val, (hw _ hk).coef, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Pi.add_apply, Pi.add_apply, ZMod.val_add, hb]
    simp
  · unfold judge.OpenSession.live_sum_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rw [show (Slice.len rs).val = (listOf S.1).length by simpa using hl, List.take_length, sum_signers] at a2
  have ll : x.live.val.length = ℓ.K := by simpa [left_length] using congrArg List.length hp
  refine spec_mono (flat_loop (List.finRange ℓ.K) (fun m => wrapBytes (∑ j ∈ S.1, w j (live ℓ.K pick m))) (192 * 13)
    (fun _ => by rw [wrapBytes_len]; omega) _ (by simp [ll]) _ ?_ fun it it' a e => ?_) fun r hr => by
      rw [hr, wraps, List.ofFn_eq_map, List.flatMap_map]
  · intro m it it' s hm e hs
    have hm : m.val < ℓ.K := by simpa using hm
    have lv : (x.live.val[m.val]!).val = (live ℓ.K pick ⟨m.val, hm⟩).val := by
      rw [← nats_get, hp, live, getElem!_pos _ _ (by simpa [left_length] using hm), List.getD_eq_getElem _ _ (by simpa [left_length] using hm)]; simp
    have := (live ℓ.K pick ⟨m.val, hm⟩).isLt
    unfold judge.OpenSession.live_sum_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (vec_index _ m (by omega)) fun i hi => ?_
    step as ⟨i1, h1⟩
    refine spec_bind (vec_index _ m (by omega)) fun i' hi' => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    subst hi hi'
    rw [k6] at h1 h4
    refine spec_bind (Steer.vec_cut a i1 i4 6 (by omega) (by omega)) fun v ⟨v1, v2⟩ =>
      spec_bind (pack_put_spec s v b (by omega) (by simp [v1]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, wrapBytes, hb, List.getElem_finRange]
    refine congrArg (bytes s.val ++ ·) (bitPack_congr v1 fun i => ?_)
    have := i.isLt
    have e2 := a2 (live ℓ.K pick ⟨m.val, hm⟩) i
    rw [Finset.sum_apply] at e2
    have lt := wrap_lt_t ((∑ j ∈ S.1, w j (live ℓ.K pick ⟨m.val, hm⟩)) i)
    rw [Fin.val_cast, Tie.coef, v2 _ (by omega), h1, lv, show 6 * (live ℓ.K pick ⟨m.val, hm⟩).val + i.val / 256 =
      (1536 * (live ℓ.K pick ⟨m.val, hm⟩).val + i.val) / 256 by omega, show i.val % 256 = (1536 * (live ℓ.K pick ⟨m.val, hm⟩).val + i.val) % 256 by omega,
      ← Tie.coef, e2, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt), Int.toNat_natCast]
    rfl
  · unfold judge.OpenSession.live_sum_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
include hX
theorem asks_spec (h : IsJ O g x t) (ctx msg : Slice U8) (aud : Array U8 32#usize) (hm : Room msg.length) :
    judge.OpenSession.reveal x y ctx msg aud ⦃ r x' => if 255 < ctx.length ∨ t.step ≠ 1 then Refuses r .refused ∧ IsJ O g x' t else
      let c := t.ask (key aud) (bytes ctx.val) (bytes msg.val)
      Gives r (fun out => Each out.val (listOf t.S.1) fun j => revealRequestBytes (t.batch j).u c.pick t.S c.cms c.sealed c.ctx c.M) ∧
      IsJ O g x' { t with step := 2, batch := fun j => { t.batch j with asked := some c } } ⦄ := by
  obtain ⟨-, tn, n5, -, k125, -, -, b11, b13⟩ := line_sizes ℓ hy.row.mem
  have := big; have lS := signers t.S
  unfold judge.OpenSession.reveal
  dsimp only
  by_cases c : 255 < ctx.length
  · rw [if_pos (by scalar_tac), spec_ok]; exact (if_pos (.inl c)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by scalar_tac), turn_eq (h.knows.gid.trans hy.gid.symm), bind_tc_ok, h.step]
  by_cases s1 : t.step = 1
  swap
  · rw [if_pos (.inl (by exact s1))]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos (.inr s1)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by simp [s1])]
  simp only [if_neg (not_or.2 ⟨c, not_not.2 s1⟩)]
  obtain ⟨l1, l2⟩ := h.at s1 (by decide)
  have kp (m : ℕ) (hm : m < (listOf t.S.1).length) := (l2 m hm).1.kept le_rfl
  set q := t.ask (key aud) (bytes ctx.val) (bytes msg.val) with hq
  have l3 : ctx.val.length ≤ 255 := not_lt.1 c
  have l4 : msg.val.length + 2 ^ 22 ≤ Usize.max := hm
  refine try_ok _ _ ?_
  unfold judge.OpenSession.reveal_loop0 judge.OpenSession.reveal_loop1
  refine spec_bind (flat_loop (listOf t.S.1) (fun j => (q.cms j).bytes) 64 (by simp) _ (by simpa using l1) _ ?_ fun it it' a e => ?_) fun cms c1 => ?_
  · intro m it it' s hm e hs
    obtain ⟨k, k1, k2, -⟩ := kp _ hm
    unfold judge.OpenSession.reveal_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (vec_index _ m (by omega)) fun r hr => spec_bind (extend_spec _ _ (by rw [deref_val, hr, of_bytes k2, length_B]; omega))
      fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, bytes_append, deref_val, hr, k2, hq]
    simp only [Record.ask, if_pos (signer_mem hm), show (t.batch _).kept = some k from k1, Option.map_some, Option.getD_some]
  · unfold judge.OpenSession.reveal_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rw [← members_eq] at c1
  refine spec_bind (live_spec hy aud) fun lv hlv => spec_bind (live_sum_spec (x := { taken x with live := lv }) (S := t.S)
    (w := fun j => ((t.batch j).kept.map (·.2.1)).getD 0) hy _ (by simpa using l1) (fun m hm => ?_) hlv) fun sum c2 => ?_
  · obtain ⟨k, k1, -, -, k4, -⟩ := kp _ hm
    simpa only [deref_val, show (t.batch _).kept = some k from k1, Option.map_some, Option.getD_some] using k4 (by decide)
  replace c2 : bytes sum.val = wraps q.sealed := c2.trans (congrArg wraps (funext fun m => Finset.sum_congr rfl fun j _ => by
    cases (t.batch j).kept <;> rfl))
  have e1 : cms.val.length = 64 * ℓ.t := by rw [of_bytes c1, members_eq, row_length, lS]
  have e2 : sum.val.length ≤ 192 * 13 * 125 := by rw [of_bytes c2, wraps_len_t]; gcongr
  refine spec_bind (to_vec_spec ctx) fun v hv => spec_bind (to_vec_spec msg) fun v1 hv1 =>
    spec_bind (mu_open hX hy ctx msg (by omega) (by omega)) fun mu hmu =>
    spec_bind (session_id_spec hX hy mu h.knows.set aud _ _ (by rw [deref_val]; exact c1) (by rw [deref_val]; exact c2)) fun ss hss => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun t0 h0 => spec_bind (pack_join_spec _ _ (by simp [h0]; omega)) fun t1 h1 =>
    spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [h1, h0]; omega)) fun t2 h2 => spec_bind (pack_join_spec _ _ (by simp; omega)) fun t3 h3 =>
    spec_bind (extend_spec _ _ (by simp [h3, h2, h1, h0]; omega)) fun t4 h4 => spec_bind (Coord.push_loop _ _
      (fun m (o : alloc.vec.Vec U8) => o.val = (x.records.val[m]!).hd.val ++ t4.val) ?_ fun it it' a e => ?_) fun out ⟨o1, o2⟩ => ?_
  · intro m it it' s hm e hs
    unfold judge.OpenSession.reveal_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (vec_index _ m (by simpa using hm)) fun r hr => spec_bind (pack_join_spec _ _ (by simp [h4, h3, h2, h1, h0]; omega))
      fun o ho => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', by rw [ho, hr]; simp⟩
  · unfold judge.OpenSession.reveal_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  have b : byte (UScalar.cast .U8 (Slice.len ctx)) = .ofNat 256 (bytes ctx.val).length := Fin.ext (by simp [UScalar.cast_val_eq])
  refine (spec_ok _).2 ⟨⟨_, rfl, each_of (by simpa [l1] using o1) fun m hm => ?_⟩, ⟨h.knows.gid, h.knows.set, h.knows.quiet, h.knows.sets,
    fun _ => h.knows.none (by omega), fun _ _ => ⟨q, fun _ _ => rfl, by rw [hv]; rfl, by rw [hv1]; rfl, ?_, ?_, hlv, c2, nofun⟩⟩, rfl,
    fun _ => pairs_get.2 ⟨l1, fun m hm => ⟨?_, nofun⟩⟩, nofun⟩
  · rw [o2 m (by simpa [l1] using hm), revealRequestBytes, ← (l2 m hm).1.hd, dig_bytes, ← c1, ← c2]
    simp only [h4, h3, h2, h1, h0, deref_val, bytes_append, bytes_cons, to_slice_val, b, List.append_assoc, List.cons_append, List.nil_append,
      hq, Record.ask, key_bytes, bytes_nil]
  · rw [content_eq, contentAt, muAt, show q.ctx = bytes ctx.val from rfl, show q.M = bytes msg.val from rfl]; exact hmu
  · rw [content_eq]; exact hss.trans (by rw [hmu]; rfl)
  · obtain ⟨k, k1, k2, k3, k4, -⟩ := kp _ hm
    exact ⟨(l2 m hm).1.party, (l2 m hm).1.hd, (l2 m hm).1.tk, fun _ => ⟨k, k1, k2, k3, fun _ => k4 (by decide), nofun⟩, nofun,
      fun _ => (l2 m hm).1.fresh (by decide)⟩

omit hX hy in
theorem sign_request_spec {S : SignerSet (G φ κ)} (hS : ℓ.t ≤ 5) {sd : Fin ℓ.n → Seed} {sig : Fin ℓ.n → B 4627}
    (hl : x.records.val.length = (listOf S.1).length) (hr : ∀ m (hm : m < (listOf S.1).length),
      bytes (x.records.val[m]!).sd.val = (sd (listOf S.1)[m]).bytes ∧ bytes (x.records.val[m]!).sig.val = (sig (listOf S.1)[m]).bytes)
    (m : Usize) (hm : m.val < (listOf S.1).length) : judge.OpenSession.sign_request x m ⦃ r =>
      bytes r.val = signRequestBytes (dig (x.records.val[m.val]!).hd) S (listOf S.1)[m.val] sd sig ⦄ := by
  have := big; have lS := signers S
  unfold judge.OpenSession.sign_request judge.OpenSession.sign_request_loop
  refine spec_bind (vec_index _ m (by omega)) fun c hc => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun o ho => spec_bind (same_loop _ (fun k (z : alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    z.1.val.length = 64 + 48 * k ∧ z.2.val.length ≤ 4627 * k ∧
    bytes z.1.val = bytes o.val ++ ((listOf S.1).take k).flatMap (fun j => (sd j).bytes) ∧
    bytes z.2.val = (((listOf S.1).take k).filter (· ≠ (listOf S.1)[m.val])).flatMap fun j => (sig j).bytes) _ _
    ⟨by simp [ho], by simp, by simp, by simp⟩ ?_ fun it it' a e => ?_) ?_
  · rintro k it it' ⟨a, b⟩ hk e ⟨a1, a2, a3, a4⟩
    have hk : k.val < (listOf S.1).length := by simpa [hl] using hk
    obtain ⟨r1, r2⟩ := hr _ hk
    have n1 := of_bytes r1; have n2 := of_bytes r2
    rw [length_B] at n1 n2
    dsimp only at a1 a2 a3 a4
    unfold judge.OpenSession.sign_request_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (vec_index _ k (by omega)) fun r hr => spec_bind (extend_spec _ _ (by rw [deref_val, hr]; omega)) fun a' ha => ?_
    rw [deref_val, hr] at ha
    have g1 : a'.val.length = 64 + 48 * (k.val + 1) := by rw [ha, List.length_append]; omega
    have g3 : bytes a'.val = bytes o.val ++ ((listOf S.1).take (k.val + 1)).flatMap fun j => (sd j).bytes := by
      rw [ha, bytes_append, a3, r1, List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    have ne : (listOf S.1)[k.val] ≠ (listOf S.1)[m.val] ↔ k.val ≠ m.val := ((listOf_nodup S.1).getElem_inj_iff).not
    split_ifs with c
    · refine spec_bind (vec_index _ k (by omega)) fun r hr => spec_bind (extend_spec _ _ (by rw [deref_val, hr]; omega)) fun b' hb =>
        (spec_ok _).2 ⟨_, rfl, g1, ?_, g3, ?_⟩ <;> rw [deref_val, hr] at hb <;> dsimp only
      · rw [hb, List.length_append]; omega
      · rw [hb, bytes_append, a4, r2, List.take_succ_eq_append_getElem hk, List.filter_append, List.flatMap_append,
          List.filter_cons_of_pos (by simpa using ne.2 (by scalar_tac))]; simp
    · refine (spec_ok _).2 ⟨_, rfl, g1, by dsimp only; omega, g3, ?_⟩
      dsimp only
      rw [a4, List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_cons_of_neg (by simpa using not_not.1 (ne.not.2 (by scalar_tac)))]
      simp
  · unfold judge.OpenSession.sign_request_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rintro ⟨a, b⟩ ⟨a1, a2, a3, a4⟩
  rw [show (alloc.vec.Vec.len x.records).val = (listOf S.1).length by simpa using hl] at a1 a2 a3 a4
  rw [List.take_length] at a3 a4
  refine spec_mono (pack_join_spec _ _ (by rw [lS] at a1 a2; simp at a1 a2 ⊢; omega)) fun r h => ?_
  rw [h, bytes_append, deref_val, deref_val, a3, a4, ho, signRequestBytes, dig_bytes, hc, to_slice_val, listOf_erase']
omit hX hy in
theorem revealed_body (v) : judge.OpenSession.revealed_loop0.body x y v = judging x v (judge.Record.reveal · y x ·) := by
  funext it rs out f
  refine bind_congr fun ⟨o, _⟩ => ?_
  cases o
  · rfl
  · refine bind_congr fun ⟨_, _⟩ => bind_congr fun _ => bind_congr fun ⟨r, _⟩ => ?_
    cases r <;> rfl
omit hy hX X in
theorem Knows.taken (h : Knows O g t x) : Knows O g t (taken x) := ⟨h.gid, h.set, h.quiet, h.sets, h.none, h.asked⟩
omit hy hX X in
/-- Where no signer fails, each string encodes a value that the judge passes. -/
theorem took_some {β : Type} [d : Inhabited β] {v : Slice (alloc.vec.Vec U8)} {kind} (c : β → OpenForm.Blame.Value ℓ (φ.world κ))
    (hc : ∀ w, kind w → ∃ b, w = c b) (h : t.verdict (fun j => t.Fails O g kind j (entry v.val (listOf t.S.1) j)) = none) :
    ∃ z : Fin ℓ.n → β, t.Took O g v fun j => c (z j) := by
  have (j : Fin ℓ.n) : ∃ b, j ∈ t.S.1 → valueBytes (c b) = entry v.val (listOf t.S.1) j ∧ Judged O g t j (t.request j) (c b) := by
    by_cases hj : j ∈ t.S.1
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      obtain ⟨w, k, e⟩ := not_not.1 (verdict_good h hm)
      obtain ⟨b, rfl⟩ := hc w k
      exact ⟨b, fun _ => e⟩
    · exact ⟨default, fun c => absurd c hj⟩
  choose z hz using this
  exact ⟨z, hz⟩
theorem revealed_spec (h : IsJ O g x t) (v : Slice (alloc.vec.Vec U8)) : judge.OpenSession.revealed x y v ⦃ r x' =>
    AtStep O g t (IsJ O g) 2 v r x' (fun w => w matches .reveal _) (∀ z : Fin ℓ.n → Seed × List Seed × B 4627,
      t.Took O g v (fun j => .reveal (z j)) →
        let t' : Record φ κ := { t with step := 3, batch := fun j => { t.batch j with sd := some (z j).1 } }
        if ∀ c ∈ t.asked, ∀ m, t'.picks O g c m = none then Refuses r .nobody ∧ IsJ O g x' t.ended else
          Gives r (fun out => Each out.val (listOf t.S.1) fun j =>
            signRequestBytes (t.batch j).u t.S j (fun k => (z k).1) fun k => (z k).2.2) ∧ IsJ O g x' t') ⦄ := by
  obtain ⟨-, tn, n5, -⟩ := line_sizes ℓ hy.row.mem
  unfold judge.OpenSession.revealed
  refine at_step (by omega) h hy.gid 2#u8 (by decide) v (fun t (r : Res (alloc.vec.Vec (alloc.vec.Vec U8))) x' => ∀ z : Fin ℓ.n → Seed × List Seed × B 4627,
      t.Took O g v (fun j => .reveal (z j)) →
        let t' : Record φ κ := { t with step := 3, batch := fun j => { t.batch j with sd := some (z j).1 } }
        if ∀ c ∈ t.asked, ∀ m, t'.picks O g c m = none then Refuses r .nobody ∧ IsJ O g x' t.ended else
          Gives r (fun out => Each out.val (listOf t.S.1) fun j =>
            signRequestBytes (t.batch j).u t.S j (fun k => (z k).1) fun k => (z k).2.2) ∧ IsJ O g x' t') _ fun x t h e hv => ?_
  replace e : t.step = 2 := e
  obtain ⟨l1, l2⟩ := h.at e (by decide)
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7, -⟩ := h.knows.asked (by omega) (by omega)
  have en (m : ℕ) (hm : m < (listOf t.S.1).length) := entry_get (v := v.val) (by rw [hv, signers]) hm
  unfold judge.OpenSession.revealed_loop0
  rw [revealed_body]
  refine spec_bind (judging_loop (x := taken x) (F := fun j => t.Fails O g (· matches .reveal _) j (entry v.val (listOf t.S.1) j))
    (P := fun j (a : alloc.vec.Vec U8) c => ∀ w : Seed × List Seed × B 4627, revealBytes w = entry v.val (listOf t.S.1) j →
      Judged O g t j (t.request j) (.reveal w) → (∃ d : Dig,
        bytes a.val = d.bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm g.gid j t.S w.1)).2 (live ℓ.K q.pick m)) ∧
        IsRec O g t.S 3 j { t.batch j with sd := some w.1 } c ∧ bytes c.sig.val = w.2.2.bytes)
    h.knows.quiet v hv (judge.Record.reveal · y (taken x) ·) x.records l1 fun m hm => ?_) ?_
  · refine spec_mono (reveal_need hX hy (signer_mem hm) e h.knows.taken (l2 m hm).1 _) ?_
    rintro ⟨r, c⟩ ⟨p1, p2, p3⟩
    rw [deref_val, ← en m hm] at p2 p3
    refine ⟨p1 ▸ (l2 m hm).1.party, ?_⟩
    split_ifs with bad
    · obtain ⟨_, a, -⟩ := p2 bad; exact ⟨_, a⟩
    · obtain ⟨w, k, b, j⟩ := not_not.1 bad
      cases w <;> simp at k
      obtain ⟨⟨a, rfl, -⟩, -⟩ := p3 _ b j
      exact ⟨a, rfl, fun w b j => by obtain ⟨⟨_, ⟨⟩, c⟩, d⟩ := p3 w b j; exact ⟨c q (q1 _ (signer_mem hm)), d⟩⟩
  rintro ⟨rs, pads, f⟩ a
  refine spec_bind (judge_spec (x := taken x) h.knows.quiet a.failed) fun r hr => ?_
  rcases hw : t.verdict _ with _ | w <;> rw [hw] at hr
  swap
  · obtain ⟨e, rfl, he⟩ := hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, he⟩, h.over _ (h.marks hy.row.mem)⟩
  subst hr
  obtain ⟨g1, g2⟩ := a.good fun m hm _ => verdict_good hw hm
  have g3 (z : Fin ℓ.n → Seed × List Seed × B 4627) (hz : t.Took O g v fun j => .reveal (z j)) (m : ℕ) (hm : m < (listOf t.S.1).length) :=
    g2 m hm hm (z _) (hz _ (signer_mem hm)).1 (hz _ (signer_mem hm)).2
  have lr : rs.val.length = (listOf t.S.1).length := a.len.trans l1
  have sdAt (z : Fin ℓ.n → Seed × List Seed × B 4627) (hz : t.Took O g v fun j => .reveal (z j)) (m : ℕ) (hm : m < (listOf t.S.1).length) :
      bytes (rs.val[m]!).sd.val = (z (listOf t.S.1)[m]).1.bytes := by
    obtain ⟨_, -, -, -, -, k⟩ := (g3 z hz m hm).2.1.kept (by decide)
    obtain ⟨_, ⟨⟩, k, -⟩ := k le_rfl; exact k
  obtain ⟨z0, hz0⟩ := took_some (fun b => .reveal b) (fun w k => by cases w <;> simp at k; exact ⟨_, rfl⟩) hw
  have pk (z : Fin ℓ.n → Seed × List Seed × B 4627) (hz : t.Took O g v fun j => .reveal (z j)) :
      let t' : Record φ κ := { t with step := 3, batch := fun j => { t.batch j with sd := some (z j).1 } }
      t'.pad O g = ∑ j ∈ t.S.1, (hs O (.cm g.gid j t.S (z0 j).1)).2 := Finset.sum_congr rfl fun j hj => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    rw [inj_B.1 ((sdAt z0 hz0 m hm).symm.trans (sdAt z hz m hm))]; rfl
  refine try_ok _ _ (spec_bind (steer_all_open hX hy _ _ (sm := q.sealed) (by rw [deref_val]; exact q7) _ (S := t.S) (pick := q.pick)
    (sd := fun j => (z0 j).1) (by rw [deref_val]; exact pairs_get.2 ⟨g1, fun m hm => (g3 z0 hz0 m hm).1⟩)) fun p hp =>
    spec_bind (some_open (by rw [deref_val]; exact hp)) fun b hb => ?_)
  have hp' (z : Fin ℓ.n → Seed × List Seed × B 4627) (hz : t.Took O g v fun j => .reveal (z j)) :
      let t' : Record φ κ := { t with step := 3, batch := fun j => { t.batch j with sd := some (z j).1 } }
      ArePicks g p.val (t'.content O g q).mu (t'.opened O g q) (t'.picks O g q) ∧ (b = true ↔ ∃ k, (t'.picks O g q k).isSome) := by
    intro t'
    have e1 : (t'.content O g q).mu = bytes (taken x).mu.val := q4.symm
    have e2 : t'.opened O g q = fun m => dec ℓ.t (q.sealed m - (∑ j ∈ t.S.1, (hs O (.cm g.gid j t.S (z0 j).1)).2) (live ℓ.K q.pick m)) := by
      funext m; rw [Record.opened, pk z hz]
    rw [picks_eq, e1, e2]; exact ⟨hp, hb⟩
  have qa := asked_eq hy.row.mem q1
  cases b
  · refine (spec_ok _).2 fun z hz => (if_pos fun c hc m => ?_).mpr ⟨⟨_, rfl, rfl⟩, h.over _ ?_⟩
    · obtain rfl : q = c := Option.some.inj (qa.symm.trans hc)
      exact Option.not_isSome_iff_eq_none.1 fun a => nomatch (hp' z hz).2.2 ⟨m, a⟩
    · have := (hp' z hz).1.marks
      rw [Finset.filter_false_of_mem (fun m _ a => Bool.noConfusion ((hp' z hz).2.2 ⟨m, a⟩)), Finset.card_empty] at this
      rw [made_early hy.row.mem h (by omega)]; exact this
  rw [if_pos rfl]
  unfold judge.OpenSession.revealed_loop1
  have lo : (Slice.len v).val = (listOf t.S.1).length := by rw [signers]; simpa using hv
  refine spec_bind (Coord.push_loop _ _ (fun m (o : alloc.vec.Vec U8) => ∀ hm : m < (listOf t.S.1).length,
    bytes o.val = signRequestBytes (dig (rs.val[m]!).hd) t.S (listOf t.S.1)[m] (fun k => (z0 k).1) fun k => (z0 k).2.2) ?_ fun it it' a e => ?_)
    fun out ⟨o1, o2⟩ => (spec_ok _).2 fun z hz => ?_
  · intro m it it' s hm e hs
    unfold judge.OpenSession.revealed_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact spec_bind (sign_request_spec (sd := fun k => (z0 k).1) (sig := fun k => (z0 k).2.2) (by omega) lr
      (fun m hm => ⟨sdAt z0 hz0 m hm, (g3 z0 hz0 m hm).2.2⟩) m (lo ▸ hm)) fun o ho =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', fun _ => ho⟩
  · unfold judge.OpenSession.revealed_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  obtain ⟨p1, p2⟩ := hp' z hz
  refine (if_neg fun c => ?_).mpr ⟨⟨_, rfl, each_of (o1.trans lo) fun m hm => ?_⟩, ⟨h.knows.gid, h.knows.set, h.knows.quiet, h.knows.sets, nofun,
    fun _ _ => ⟨q, q1, q2, q3, q4, q5, q6, q7, fun _ => p1⟩⟩, rfl, fun _ => pairs_get.2 ⟨lr, fun m hm => ⟨(g3 z hz m hm).2.1, nofun⟩⟩, nofun⟩
  · obtain ⟨k, hk⟩ := p2.1 rfl
    rw [c q qa k] at hk; cases hk
  · rw [o2 m (lo ▸ hm) hm, (g3 z hz m hm).2.1.hd]
    have same (j) (hj : j ∈ t.S.1) : (z0 j).1.bytes = (z j).1.bytes ∧ (z0 j).2.2.bytes = (z j).2.2.bytes := by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      exact ⟨(sdAt z0 hz0 m hm).symm.trans (sdAt z hz m hm), (g3 z0 hz0 m hm).2.2.symm.trans (g3 z hz m hm).2.2⟩
    unfold signRequestBytes
    rw [List.flatMap_congr fun j hj => (same j ((mem_listOf ..).1 hj)).1,
      List.flatMap_congr fun j hj => (same j (Finset.mem_of_mem_erase ((mem_listOf ..).1 hj))).2]
end Rime.Tie.OpenTie
