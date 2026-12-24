import Refine.MoulinHelped.Proof.Channel.Send
import Refine.MoulinHelped.Proof.Engine.Fit
import Refine.MoulinHelped.Proof.Prepare.Program
import Refine.MoulinHelped.Proof.Tags.Test
import Refine.MoulinHelped.Proof.Wire.Back
open MoulinMajority MoulinMajority.Check MoulinHelped
/-! # The four lists of the tag test as rounds of a session -/
noncomputable section
namespace Refine.Helped.Tags
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority moulin_helped
open _root_.Rust (bytes)
variable {G : Setup} {α : Type}

section
variable (t : MoulinHelped.Task G) (i : Party G) (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Kp × Kq → OutputShares → Vals)
/-- List k, after the lists that opened z. -/
def listAt (k : ℕ) (z : List Vals) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.testers then entryOf n (x o) (o .tagTest) s (more · o) k z else 0 }
    echo := t.testers, lists := i ∈ t.testers, step := .tag (k + 1) of x s }
/-- The steps after a list, with j lists left, and then go. -/
def testRest (go : PostCommit G α) : ℕ → List Vals → Broadcast G → (Party G → Vals) → PostCommit G α
  | 0, _ => fun _ l => (fit G.point t.testers (t.degree true) l).elim .fail fun c => if wide (c 0) = 0 then go else .fail
  | j + 1, z => fun _ l => (fit G.point t.testers (t.degree true) l).elim .fail fun c =>
      .send (listAt t i of n x s more (4 - j) (z ++ [c 0])) (testRest go j (z ++ [c 0]))
theorem rest_eq (go : PostCommit G α) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) (z r l) : testRest t i of n x s more go (4 - k) z r l =
    (fit G.point t.testers (t.degree true) l).elim .fail fun c => if k < 4 then .send (listAt t i of n x s more (k + 1) (z ++ [c 0]))
      (testRest t i of n x s more go (4 - (k + 1)) (z ++ [c 0])) else if wide (c 0) = 0 then go else .fail := by
  obtain ⟨a, b⟩ := hk
  interval_cases k <;> rfl
theorem tagTest_eq (go : PostCommit G α) : (tagTest t i of n x s more >>= fun _ => go) =
    .send (listAt t i of n x s more 1 []) (testRest t i of n x s more go 3 []) := by
  have step {β} (l : Party G → Vals) (f : (ℕ → Vals) → PostCommit G β) (g : (ℕ → Vals) → PostCommit G β) (h : ∀ c, f c = g c) :
      (fitted t.testers (t.degree true) l >>= f) = (fit G.point t.testers (t.degree true) l).elim .fail g := by
    unfold fitted; cases fit G.point t.testers (t.degree true) l; exacts [rfl, h _]
  have assoc {β γ δ} (l : Party G → Vals) (f : (ℕ → Vals) → PostCommit G β) (g : β → PostCommit G γ) (_ : δ) :
      (fitted t.testers (t.degree true) l >>= f) >>= g = fitted t.testers (t.degree true) l >>= fun c => f c >>= g := by
    unfold fitted; cases fit G.point t.testers (t.degree true) l <;> rfl
  refine congrArg (PartySteps.send _) (funext₂ fun _ l => ?_)
  iterate 3
    refine ((congrArg (· >>= _) (assoc l _ _ ())).trans (assoc l _ _ ())).trans (step l _ _ fun c => congrArg (PartySteps.send _) (funext₂ fun _ l => ?_))
  refine ((congrArg (· >>= _) (assoc l _ _ ())).trans (assoc l _ _ ())).trans (step l _ _ fun c => ?_)
  show MoulinHelped.require _ >>= _ = _
  unfold MoulinHelped.require
  by_cases h : wide (c 0) = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl
end

/-- The state H lies in a session whose rounds first + 1 to first + 4 are the lists of the test. -/
structure InTest (role : Role) (first : ℕ) (H : Here G) : Prop where
  runs : role ≠ .replay
  attempts : H.l.attempts = 0
  late : 3 ≤ first
  lists : ∀ k, 1 ≤ k → k ≤ 4 → H.l.task.rounds.getD (first + k) [] =
    [.echo (nameOf k) (testersOf H.l.task) (testersOf H.l.task) (formOf (countOf H.l.task k))]
  party : H.l.party ∈ H.l.task.testers
  keyed : role = .live → H.Keyed
variable (X : Tables) (role : Role) (keep : OutputShares)
/-- The message m is that of S in H, and the channel can send it and take the reply. -/
def Listed (H : Here G) (S : Outgoing G OutputShares) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
  let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
  MessageIs X role H' (S.body keep) m ∧ Flies role H' ∧ H'.Sized X ∧ ¬ H'.IsLast ∧ (role = .live → H'.ReadsBack X) ∧ H'.l.fields ≠ []
variable {X role keep} {first k of n : ℕ} {H : Here G} {x : OutputShares → Vals} {s : Vals} {more : Kp × Kq → OutputShares → Vals} {z : List Vals}
  {e : Bool} {sk : ℕ} {c : channel.Channel} {tt : tags.TagTest}
/-- The further entry of the second list has one element in resharing and none in key generation. -/
def Short (t : MoulinHelped.Task G) (more : Kp × Kq → Vals) : Prop := ∀ r, more r = cut (8 * (countOf t 2 - 2), 16 * (countOf t 2 - 2)) (more r)

theorem mem_testers {t : MoulinHelped.Task G} {j} : j ∈ testersOf t ↔ j ∈ t.testers := by rw [← testers_toFinset, List.mem_toFinset]
theorem InTest.fields (I : InTest role first H) {l : Link G} (h1 : l.task = H.l.task) (h2 : l.attempts = H.l.attempts) (hn : l.n = first + k) (hk : 1 ≤ k ∧ k ≤ 4) :
    l.fields = [.echo (nameOf k) (testersOf l.task) (testersOf l.task) (formOf (countOf l.task k))] := by
  rw [Link.fields, if_pos (h2.trans I.attempts), hn, h1, I.lists k hk.1 hk.2]
theorem InTest.after (I : InTest role first H) (hn : H.l.n ≠ 0) (o y common) : InTest role first (H.afterAt X o y common) := by
  have T := took_afterAt X H o y common
  refine ⟨I.runs, ?_, I.late, T.t ▸ I.lists, T.t ▸ T.party ▸ I.party, fun r j => ?_⟩
  · rw [T.link]; exact I.attempts
  · rw [(T.kept hn).2.1, T.t, T.party]; exact I.keyed r j
theorem InTest.sending (I : InTest role first H) (b ec li sp st) : InTest role first (H.sending b ec li sp st) :=
  ⟨I.runs, I.attempts, I.late, I.lists, I.party, I.keyed⟩
theorem span_form (c : ℕ) : Form.span (formOf c) = (8 * c, 16 * c) := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [formOf, Form.span, List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append] at ih ⊢; rw [ih]; ext <;> simp [span] <;> omega
theorem narrow_cut (y : Kp × Kq) : narrow y = cut (8, 16) (narrow y) := by
  funext k; simp only [narrow, cut, Moulin.Engine.nth]; ext <;> dsimp only <;> split_ifs <;> rfl
theorem cat_cut {a b : Vals} {m : ℕ × ℕ} (hb : b = cut m b) : cat (8, 16) a b = cut (8 + m.1, 16 + m.2) (cat (8, 16) a b) := by
  funext k
  have := congrFun hb
  simp only [cat, cut] at this ⊢
  ext <;> dsimp only <;> split_ifs <;> first | rfl | omega | (rw [this]; exact if_neg (by omega))
theorem entry_cut {t : MoulinHelped.Task G} {y test : Vals} {more : Kp × Kq → Vals} (hm : Short t more) :
    entryOf n y test s more k z = cut (Form.span (formOf (countOf t k))) (entryOf n y test s more k z) := by
  rw [span_form]
  by_cases h : k = 2
  · subst h
    have : 2 ≤ countOf t 2 := by unfold countOf; split_ifs <;> omega
    have e := cat_cut (a := narrow (tagKey y - element test 0)) (cat_cut (a := narrow (combineBy (wide (z.getD 0 0)) (shareBlock y) - element test 1)) (hm (wide (z.getD 0 0))))
    rwa [show (8 + (8 + _), 16 + (16 + _)) = (8 * countOf t 2, 16 * countOf t 2) by ext <;> dsimp only <;> omega] at e
  · rw [countOf, if_neg h]; unfold entryOf; split <;> first | exact narrow_cut _ | omega
theorem listed_of (I : InTest role first H) (hs : Sound H.l.task) (hn : H.l.n = first + k) (hk : 1 ≤ k ∧ k ≤ 4) (hm : Short H.l.task (more · keep)) {m}
    (h : Sends (H.staged .other).l k (role ≠ .follower) (entryOf n (x keep) (keep .tagTest) s (more · keep) k z) m) :
    Listed X role keep H (listAt H.l.task H.l.party of n x s more k z) m := by
  obtain ⟨c, en, m1, m2, hc, he⟩ := h
  unfold Listed
  intro H'
  have hf := I.fields (l := H'.l) rfl rfl hn hk
  have ok : RoundOk H'.l := roundOk_session hs I.attempts (.inr (by show H.l.n ≠ 3; have := I.late; omega))
  have st : H'.l.party ∈ testersOf H'.l.task := mem_testers.2 I.party
  have me : H'.l.last.entry H'.l.party = entryOf n (x keep) (keep .tagTest) s (more · keep) k z := if_pos I.party
  refine ⟨⟨by rw [FieldsAre, m1, hf]; exact .cons (hc.congr rfl rfl (.inl rfl)) .nil, by
      rw [m2, hf]; exact .cons (fun r _ => (he r).trans (by show _ = MoulinHelped.pack (Field.entry _ _ _) _; rw [echo_entry]; exact congrArg _ me.symm)) .nil⟩,
    ⟨ok, fun r _ => ⟨by show H.l.n ≠ 0; omega, I.keyed r⟩, fun f m _ j hj => ?_, fun _ _ _ m => by simp [hf] at m⟩,
    sized_of_values (by simp [hf]), by simp [Here.IsLast, hf, st], fun _ => back_of_cut X ok rfl
      (f := .echo (nameOf k) (testersOf H'.l.task) (testersOf H'.l.task) (formOf (countOf H'.l.task k))) (hf ▸ List.mem_singleton_self _) rfl (by simp) st (by rw [echo_entry, me]; exact entry_cut hm), by simp [hf]⟩
  obtain rfl := List.mem_singleton.1 (hf ▸ m)
  exact mem_testers.1 (List.mem_filter.1 hj).1
/-- The first list, in the state H that has taken the reply before it. -/
theorem test_start (hc : ChannelIs role e sk c H) (I : InTest role first H) (hn : H.l.n = first + 1) (hm : Short H.l.task (more · keep))
    (h : TagIs H.l.task (role ≠ .follower) tt n (x keep) (keep .tagTest) s (more · keep) 0 []) :
    tt.start c ⦃ r => Listed X role keep H (listAt H.l.task H.l.party of n x s more 1 []) r.1 ∧
      TagIs H.l.task (role ≠ .follower) r.2 n (x keep) (keep .tagTest) s (more · keep) 1 [] ∧ r.2.p.held = tt.p.held ∧ r.2.q.held = tt.q.held ⦄ :=
  spec_mono (start_spec (l := (H.staged .other).l) hc.group rfl h (spec_mono hc.is_party fun _ u => by rw [u]; congr)) fun _ q =>
    ⟨listed_of I hc.group.sound hn (by omega) hm q.1, q.2⟩
theorem why_test (I : InTest role first H) (hn : H.l.n = first + k + 1) (hk : 1 ≤ k ∧ k ≤ 4) : H.why =
    if k = 4 ∧ (fit G.point H.l.task.testers (H.l.task.degree true) (H.past.headD {}).list).isSome then .falseRelation else .inconsistent := by
  unfold Here.why
  simp only [I.attempts, hn, ne_eq, not_true, if_false, Nat.add_sub_cancel, I.lists k hk.1 hk.2, List.head?_cons]
  obtain ⟨a, b⟩ := hk
  interval_cases k <;> simp [nameOf]
/-- The reply to list k. The steps end with a fault, pass to go, or send the next list. -/
theorem test_turn (go : PostCommit G α) (I : InTest role first H) (hn : H.l.n = first + k) (hk : 1 ≤ k ∧ k ≤ 4) (hm : Short H.l.task (more · keep))
    {d y common} (hd : LandedIs role H.l d y common) {o} (hc : ChannelIs role e sk c (H.afterAt X o y common))
    (h : TagIs H.l.task (role ≠ .follower) tt n (x keep) (keep .tagTest) s (more · keep) k z) :
    tags.TagTest.impl.step tt c d ⦃ r => let H1 := H.afterAt X o y common; let R := (H.landingAt X y common).r
      let f := testRest H.l.task H.l.party of n x s more go (4 - k) z R R.list
      r.2.p.held = tt.p.held ∧ r.2.q.held = tt.q.held ∧ ((f = .fail ∧ r.1 = .Err (faultOf H1.why)) ∨ (k = 4 ∧ f = go ∧ r.1 = .Ok none) ∨
        k < 4 ∧ ∃ m z', f = .send (listAt H.l.task H.l.party of n x s more (k + 1) z') (testRest H.l.task H.l.party of n x s more go (4 - (k + 1)) z') ∧
          r.1 = .Ok (some m) ∧ Listed X role keep H1 (listAt H.l.task H.l.party of n x s more (k + 1) z') m ∧
          TagIs H.l.task (role ≠ .follower) r.2 n (x keep) (keep .tagTest) s (more · keep) (k + 1) z') ⦄ := by
  have T := took_afterAt X H o y common
  have I1 := I.after (X := X) (by omega) o y common
  have hf := I.fields rfl rfl hn hk
  have wy := why_test I1 (T.n.trans (by omega)) hk
  rw [T.past, List.headD_cons, T.t] at wy
  have cn : countOf H.l.task k ≤ 3 := by unfold countOf; split_ifs <;> omega
  have ln : (testersOf H.l.task).length ≤ 256 := by
    have := hd.ok.sound.olds_le; have := hd.ok.sound.news_le; unfold testersOf; split <;> omega
  have rows {F : Type} {I' : field.Scalar F} {b : Bool} {L : Laws I' (modulus b)} (S : Side L b) (v : Usize) {cnt}
      (hv : (formOf (countOf H.l.task k))[v.val]? = some (b, cnt)) : RowsAre L d 0#usize v H.l.task (testersOf H.l.task) cnt fun j =>
        skip (Form.span ((formOf (countOf H.l.task k)).take v.val)) ((H.landingAt X y common).r.list j) := fun p hp => by
    have := hd.rows_spec S (n := 0#usize) (v := v)
      (f := .echo (nameOf k) (testersOf H.l.task) (testersOf H.l.task) (formOf (countOf H.l.task k))) (by rw [hf]; rfl) rfl (ls := testersOf H.l.task) (fun _ u => u) ln hp (cnt := cnt)
      (fun j _ => by rw [echo_entry]; exact hv) (l' := H.linkAt X y common) rfl { pk := fun _ => [] } (H.auditAt X y) common
    simp only [echo_entry] at this
    exact this
  refine spec_mono (step_spec (l := ((H.afterAt X o y common).staged .other).l) (w := (H.landingAt X y common).r.list) hc.group rfl (T.t ▸ h) hk
    (spec_mono hc.is_party fun _ u => by rw [u]; congr) ?_ ?_ ?_) fun r q => ⟨q.1, q.2.1, ?_⟩
  all_goals simp only [show ((H.afterAt X o y common).staged .other).l.task = H.l.task from T.t] at *
  · intro j hj
    obtain ⟨p, hp, -⟩ := hd.cut
    have := list_eq hd.ok hp (l' := H.linkAt X y common) rfl { pk := fun _ => [] } (H.auditAt X y) common (hf ▸ List.mem_singleton_self _) rfl (mem_testers.2 hj)
    rw [echo_entry] at this
    rw [show (H.landingAt X y common).r.list j = _ from this, ← span_form]; exact Check.unpack_cut ..
  · intro j hj v
    generalize countOf H.l.task k = cnt at *
    refine ⟨fun u => ?_, fun u => ?_⟩
    · have := rows (b := false) side_p v (cnt := 8) (by rw [u]; interval_cases cnt <;> interval_cases j <;> rfl)
      rwa [show Form.span _ = (8 * j, 16 * j) by rw [u]; interval_cases cnt <;> interval_cases j <;> rfl] at this
    · have := rows (b := true) side_q v (cnt := 16) (by rw [u]; interval_cases cnt <;> interval_cases j <;> rfl)
      rw [show Form.span _ = (8 * j + 8, 16 * j) by rw [u]; interval_cases cnt <;> interval_cases j <;> rfl] at this
      exact this
  · have a := hd.fields
    rw [FieldsAre, hf] at a
    obtain ⟨f, _, hf', -, ef⟩ := List.forall₂_cons_right_iff.1 a
    have b := hf'.entry
    obtain ⟨j, js, ej⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hc.member)
    rw [← T.t, ej] at b
    obtain ⟨v, _, hv, -, ev⟩ := List.forall₂_cons_right_iff.1 b
    refine ⟨f, by simp [ef], v, by simp [ev], ?_⟩
    rw [hv.length_eq, T.t]
    simp [entryShape, echo_entry, formOf, Nat.mul_comm]
  · obtain ⟨-, -, q⟩ := q
    have rest := rest_eq H.l.task H.l.party of n x s more go hk z
    cases hfit : fit G.point H.l.task.testers (H.l.task.degree true) (H.landingAt X y common).r.list with
    | none =>
      rw [hfit] at q wy
      exact .inl ⟨by rw [rest, hfit]; rfl, by rw [q, wy]; simp [faultOf]⟩
    | some cf =>
      rw [hfit] at q wy
      dsimp only at q
      split_ifs at q with u w
      · obtain ⟨m, q1, q2, q3⟩ := q
        refine .inr (.inr ⟨u, m, _, by rw [rest, hfit]; exact if_pos u, q1, ?_, q3⟩)
        have := listed_of (X := X) (of := of) I1 hc.group.sound (k := k + 1) (T.n.trans (by omega)) (by omega) (T.t ▸ hm) q2
        rwa [T.t, T.party] at this
      · obtain rfl : k = 4 := by omega
        exact .inr (.inl ⟨rfl, by rw [rest, hfit, Option.elim_some, if_neg u, if_pos w], q⟩)
      · obtain rfl : k = 4 := by omega
        exact .inl ⟨by rw [rest, hfit, Option.elim_some, if_neg u, if_neg w], by rw [q, wy]; simp [faultOf]⟩
end Refine.Helped.Tags
