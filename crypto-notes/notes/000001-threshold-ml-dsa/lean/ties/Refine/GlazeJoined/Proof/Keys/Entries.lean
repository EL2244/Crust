import Refine.GlazeJoined.Proof.Keys.Agree
/-! # entries -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff)
open glaze.dealer (Member)
open List (Forall₂)
variable {r : rows.Row} {f : rows.Follows}

theorem clone_pairs (v : Vec Pair) : alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 32#usize core.clone.CloneU8).clone)
    (s := v.slice) fun x _ => Glaze.Steer.clone_array _ (fun _ => rfl) x)
  unfold alloc.vec.CloneVec.clone
  rw [e, bind_tc_ok]
/-- The kappa of a member, or the refusal. -/
def judged (r : rows.Row) (d : glaze.params.Derived) (m : Member) : Except keys.Dealing R := match verdict d ⟨m.rest, m.scale⟩ with
  | .error e => .error (.Check e)
  | .ok y => if Thin r (m.rest.val.map ip) m.scale.val then .error .Unsupported else .ok y.1
theorem entry_spec [Ext] (hw : Words64) (hr : IsRow r) (hp : Plain r.form) (hf : Follows r f) (p) (g) (hg : bytes g.val = nameOf p) (M : List Member) (set : Slice Usize)
    (hs : nats set.val = ids M ∧ set.val.length ≤ 25) (m : Member) (h : Sized r (ids M) m.id.val m.share.val m.rest.val m.pairs.length m.scale.val)
    (hx : ∀ y ∈ m.share.val, ∀ v ∈ ip y, |v| ≤ 2 ^ 40 - 1) :
    keys.entry r f.check g set m ⦃ y => Told (fun e κ => IsEntry r p M e (m, κ)) y (judged r f.check m) ⦄ := by
  have hN := N_val
  have pl := polys_le r.core
  obtain ⟨-, -, s3, s4, s5, s6, -⟩ := h
  unfold keys.entry keys.completed judged
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize set fun _ _ => rfl)
  simp only [ev, Glaze.Dealer.clone_rows, clone_pairs, bind_tc_ok]
  subst hv
  step with centred_spec m.share.deref (by simpa using hx) as ⟨c, ec⟩
  rw [deref_val] at ec
  step with verdict_spec hr hp hf ⟨m.rest, m.scale⟩ as ⟨y, ey⟩
  obtain κ | e := y <;> rcases hv : verdict f.check ⟨m.rest, m.scale⟩ with e' | z <;> rw [hv] at ey <;> simp only [Told] at ey
  swap
  · simp [Told, ey, br_err, pass_err]
  obtain ⟨p1, p2, p3, p4⟩ := passes hr hf hv
  rw [← ey] at p4
  simp only [bind_assoc]
  step as ⟨n, en⟩
  have en : n.val = 128 := by rw [en, hN]
  unfold keys.completed_loop
  refine spec_bind (fill_loop _ (fun j (v : I32) => v.val = (κ.val[j]!).val) _ _ _ (by simp) (by simp [en]) ?_ ?_) fun a ha => ?_
  · intro t it it' y _ ht e _ _
    simp only [keys.completed_loop.body, e, bind_tc_ok, lift]
    step with read_spec κ t (show _ < 256 by omega) as ⟨v, ev⟩
    step as ⟨y', ey⟩
    exact ⟨IScalar.cast .I32 v, by rw [ev]; exact down32 p4 t (by omega), by rw [ey]⟩
  · intro it it' y e; simp [keys.completed_loop.body, e]
  obtain ⟨w, ew⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) κ
  rw [ew, bind_tc_ok]
  step with thin_spec hr ⟨m.rest, m.scale⟩ p1 p2 p3 as ⟨b, hb⟩
  split <;> rename_i t
  · simp [Told, hb.1 t, br_err, pass_err]
  simp only [bind_assoc]
  have lc : c.val.length = m.share.val.length := by simpa using congrArg List.length ec
  refine spec_bind (digest_spec hw g r hr _ (by dsimp only; omega) (by dsimp only; omega) hs.2 fun j hj => (s3 _ (hs.1 ▸ mem_nats.1 hj)).trans_eq s6.symm) fun d ed => ?_
  simp only [bind_tc_ok, uncurry_apply_pair, br_ok]
  rw [spec_ok, if_neg (mt hb.2 t)]
  exact ⟨rfl, rfl, rfl, hs.1, ec, ey ▸ narrow p4 en ha.1, hg ▸ ed⟩

/-- A loop that maps a list until the first refusal. -/
theorem told_loop {α β γ ε δ : Type} [Inhabited α] (l : List α) (g : α → Except ε γ) (S : β → α × γ → Prop) (n : Usize) (hn : n.val = l.length) (fin : Vec β → δ)
    (T : δ → List γ → Prop) (hT : ∀ v κ, Forall₂ S v.val (l.zip κ) → T (fin v) κ)
    (body : Span × Vec β → Result (ControlFlow (Span × Vec β) (core.result.Result δ ε))) (v : Vec β) (hv : v.val = [])
    (hs : ∀ (i : Usize) it it' (v : Vec β), i.val < l.length → v.val.length = i.val → nextOf it = ok (some i, it') → body (it, v) ⦃ y => match g l[i.val]! with
      | .ok κ => ∃ v' x, y = cont (it', v') ∧ v'.val = v.val ++ [x] ∧ S x (l[i.val]!, κ)
      | .error e => y = done (.Err e) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (done (.Ok (fin v)))) : loop body (⟨0#usize, n⟩, v) ⦃ y => Told T y (l.mapM g) ⦄ := by
  refine exit_loop body (fun k v => ∃ κ, (l.take k).mapM g = .ok κ ∧ κ.length = k ∧ Forall₂ S v.val ((l.take k).zip κ)) _ _ _ ⟨[], rfl, rfl, hv ▸ .nil⟩ ?_ ?_
  · rintro i it it' v hi e ⟨κ, h1, h2, h3⟩
    rw [hn] at hi
    have lt : (l.take i.val).length = i.val := by simp; omega
    have nx : l.take (i.val + 1) = l.take i.val ++ [l[i.val]!] := by rw [getElem!_pos l _ hi, List.take_succ_eq_append_getElem hi]
    refine spec_mono (hs i it it' v hi (by rw [h3.length_eq, List.length_zip, lt, h2, min_self]) e) fun y hy => ?_
    rcases c : g l[i.val]! with e | z <;> rw [c] at hy
    · refine .inr ⟨_, hy, ?_⟩
      rw [← List.take_append_drop (i.val + 1) l, nx, List.mapM_append, List.mapM_append, h1, List.mapM_cons, c]; rfl
    · obtain ⟨v', x, rfl, e1, e2⟩ := hy
      refine .inl ⟨_, rfl, κ ++ [z], by rw [nx, List.mapM_append, h1, List.mapM_cons, c]; rfl, by simp [h2], ?_⟩
      rw [e1, nx, List.zip_append (lt.trans h2.symm)]
      exact List.rel_append h3 (.cons e2 .nil)
  · rintro it it' v e ⟨κ, h1, -, h3⟩
    rw [hn, List.take_length] at h1 h3
    rw [hd it it' v e, h1]
    exact (spec_ok _).2 ⟨_, rfl, hT v κ h3⟩
theorem check_spec [Ext] (hw : Words64) (l : keys.List) (n p A) (u : Option (Slice Ints)) (M : Slice Member) (hk : KeyIs p.format p A) (er : l.row n = ok (some r))
    (hp : Plain r.form) (hf : Follows r f) : keys.entries l n p u M ⦃ y => Told (AreEntries r p M.val) y (entries r l f.check p A (u.map (·.val)) M.val) ⦄ := by
  have big := hw.max
  have hr := (row_at er).2.1
  have sz := (row_sizes hr).signers
  have lm : M.val.length ≤ Usize.max := M.property
  unfold keys.entries keys.check_members
  simp only [er, core.option.Option.ok_or, br_ok, bind_tc_ok]
  unfold keys.check_members_loop0
  refine spec_bind (index_loop _ (fun k (v : Vec Usize) => nats v.val = ids (M.val.take k)) (fun v => nats v.val = ids M.val) _ _ _ (by simp) rfl ?_ ?_) fun set hs => ?_
  · intro i it it' v hi e h
    have hi : i.val < M.val.length := by simpa using hi
    have : v.val.length = i.val := by rw [← nats_length, h]; simp [ids]; omega
    simp only [keys.check_members_loop0.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨v', ev⟩
    exact ⟨_, rfl, by rw [ev, List.take_succ_eq_append_getElem hi, ← em, nats, List.map_append, ← nats, h]; simp [ids]⟩
  · intro it it' v e h
    simp only [keys.check_members_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  step with serves_spec l r set.deref as ⟨b, hb⟩
  rw [deref_val, hs] at hb
  refine spec_bind (Pₘ := fun x : Option (Slice Ints) × Bool => x.1 = u ∧ (x.2 = true ↔ Serves l r (ids M.val) ∧ KeyFits r p ∧ CentreFits r (u.map (·.val)))) ?_ ?_
  · split <;> rename_i c
    · step with Steers.key_fits_spec r p as ⟨b1, h1⟩
      split <;> rename_i c1
      · exact spec_bind (centre_fits_spec hr hp u) fun b2 h2 => (spec_ok _).2 ⟨rfl, by rw [h2, and_iff_right (hb.1 c), and_iff_right (h1.1 c1)]⟩
      · rw [bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, nofun, fun z => absurd (h1.2 z.2.1) c1⟩
    · exact (spec_ok _).2 ⟨rfl, nofun, fun z => absurd (hb.2 z.1) c⟩
  rintro ⟨u', fits⟩ ⟨eu, hfit⟩
  obtain rfl : u = u' := eu.symm
  simp only [uncurry_apply_pair]
  step with group_read r as ⟨g, eg⟩
  step with grid_bits_spec hp as ⟨bits, b0⟩
  rw [if_neg (by scalar_tac), bind_assoc]
  step as ⟨t, et⟩
  have et : t.val = 2 ^ 40 := by rw [et]; simp only [I64.size, I64.numBits]; decide
  step as ⟨most, em⟩
  let Good (m : Member) : Prop := Sized r (ids M.val) m.id.val m.share.val m.rest.val m.pairs.length m.scale.val ∧
    Short r m.share.val m.rest.val (2 ^ 40 - 1)
  unfold keys.check_members_loop1
  refine spec_bind (all_loop _ (fun i => Good M.val[i]!) _ _ _ (by simp) ?_ ?_) fun ok1 h1 => ?_
  · intro i it it' x _ hi e
    simp only [keys.check_members_loop1.body, e, bind_tc_ok]
    step with slice_read M i (by simpa using hi) as ⟨m, em'⟩
    rw [← em']
    cases x
    · simp
    obtain ⟨b1, e1, g1⟩ := spec_imp_exists (sized_spec hr hp set.deref m.id m.share.len m.rest.len m.pairs.len m.scale (by simp) (share := m.share.val)
      (rest := m.rest.val) (n := m.pairs.length) (by simp) (by simp) (by simp))
    rw [deref_val, hs] at g1
    simp only [if_true, e1, bind_tc_ok, uncurry_apply_pair, true_and]
    cases b1
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, nofun, fun z => g1.2 z.1⟩
    have sd := g1.1 rfl
    obtain ⟨b2, e2, g2⟩ := spec_imp_exists (bad_share_spec r m.share.deref m.rest.deref most (by have := sd.2.2.2.1; have := sd.2.2.2.2.1; simp; omega) (by omega))
    rw [deref_val, deref_val, em, et] at g2
    simp only [if_true, e2, bind_tc_ok, uncurry_apply_pair, spec_ok]
    cases b2
    · exact ⟨_, rfl, fun _ => ⟨sd, g2.1 rfl⟩, fun _ => by simp⟩
    · exact ⟨_, rfl, fun z => by simp at z, fun z => by simpa using g2.2 z.2⟩
  · intro it it' x e; simp [keys.check_members_loop1.body, e]
  have h1 : ok1 = true ↔ (Serves l r (ids M.val) ∧ KeyFits r p ∧ CentreFits r (u.map (·.val))) ∧ groupSize r = 0 ∧ ∀ m ∈ M.val, Good m := by
    rw [h1, Bool.and_eq_true, hfit, decide_eq_true_iff, IScalar.eq_equiv, eg, and_assoc, List.forall_mem_iff_getElem]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun z i hi => getElem!_pos M.val i hi ▸ z i (Nat.zero_le _) (by simpa using hi),
      fun z i _ hi => by rw [getElem!_pos M.val i (by simpa using hi)]; exact z i _⟩
  unfold entries
  split <;> rename_i c1
  swap
  · rw [if_neg fun z => c1 (h1.2 ⟨⟨z.1, z.2.2.1, z.2.2.2.1⟩, z.2.1, z.2.2.2.2.1⟩)]; simp [Told]
  obtain ⟨⟨sv, kf, cf⟩, g0, good⟩ := h1.1 c1
  have lM : M.val.length = r.core.signers.val := by rw [← sv.2.2.1]; simp [ids]
  step with agree_spec hw M set.deref r.core.n (by rw [deref_val, hs]) (by omega) (by omega) (fun a ha => by have := (good a ha).1.2.2.2.2.2.1; simp at this; omega) (fun a ha b hb => ((good a ha).1.2.2.1 _ (List.mem_map_of_mem hb)).trans_eq (good a ha).1.2.2.2.2.2.1.symm) as ⟨b2, h2⟩
  split <;> rename_i c2
  swap
  · rw [if_neg fun z => c2 (h2.2 z.2.2.2.2.2.1)]; simp [Told]
  refine spec_bind (floor_spec hr) fun fl hfl => ?_
  step with adds_up_spec hw hr p A hk kf u cf M ⟨by omega, by omega⟩ (fun m hm => ⟨(good m hm).1.2.2.2.2.2.2, (good m hm).1.2.2.2.1, (good m hm).2.1⟩) bits b0 fl hfl as ⟨b3, h3⟩
  split <;> rename_i c3
  swap
  · rw [if_neg fun z => c3 (h3.2 z.2.2.2.2.2.2)]; simp [Told]
  rw [if_pos ⟨sv, g0, kf, cf, good, h2.1 c2, h3.1 c3⟩]
  obtain ⟨x, ex, -, ec, -⟩ := follows_eq hr hf
  rw [ex, bind_tc_ok, ec]
  step with key_name_spec p hk as ⟨nm, en⟩
  unfold keys.check_members_loop2
  refine told_loop M.val (judged r f.check) (IsEntry r p M.val) _ (by simp) id _ (fun _ _ h => h) _ _ rfl (fun i it it' v hi lv e => ?_)
    fun it it' v e => by simp [keys.check_members_loop2.body, e]
  simp only [keys.check_members_loop2.body, e, bind_tc_ok]
  step with slice_read M i hi as ⟨m, em⟩
  have mm : m ∈ M.val := by rw [em, getElem!_pos M.val _ hi]; exact List.getElem_mem _
  rw [← em]
  step with entry_spec hw hr hp hf p nm en M.val set.deref ⟨by rw [deref_val, hs], by rw [deref_val, ← nats_length, hs]; simp [ids]; omega⟩ m (good m mm).1 (good m mm).2.1 as ⟨y, hy⟩
  obtain y | y := y <;> rcases c : judged r f.check m with e | κ <;> rw [c] at hy <;> simp only [Told] at hy <;> simp only [br_ok, br_err, pass_err, bind_tc_ok]
  · step as ⟨v', ev⟩
    exact ⟨_, _, rfl, ev, hy⟩
  · rw [hy, spec_ok]
theorem entries' : Entries := by
  intro _ l n p A u M hw hk
  refine ⟨fun er => ?_, fun r f er hp hf => check_spec hw l n p A u M hk er hp hf⟩
  simp only [keys.entries, keys.check_members, er, core.option.Option.ok_or, br_err, pass_err, bind_tc_ok]

end Refine.GlazeJoined.Held
