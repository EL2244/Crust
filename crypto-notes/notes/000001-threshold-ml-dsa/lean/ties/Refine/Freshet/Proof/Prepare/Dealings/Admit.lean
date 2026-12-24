import Refine.Freshet.Proof.Prepare.Dealings.Hello
/-! # Round 3: the test of the request -/
noncomputable section
namespace Refine.Freshet.Prepare.Dealings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open ControlFlow
open Refine.Nilas (label branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves A32 A64 vidx sidx srange sto sfrom vrange vmut' vget vempty vpush
  get_last vfill zmut zref znew aext dext bytes_zeros' less times yes no party_loop upto_succ one_yes one_no mem_upto upto_get
  upto_ext owned_get small_cast8 bytes_cut bytes_get nats_get set_get! take_succ! idx_get not_mem_take get_mem byte_one)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen subVals)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem shown_le (hs : g.s.Ok) : g.shownJoinLen ≤ 13069 := by
  have := hs.2
  unfold Group.shownJoinLen; omega
/-- The test of the group, as the specification states it. -/
theorem session_on (h : GroupIs grp g) (fit : g.m.Fit g.s) (x : party.Session) : x.on grp ⦃ r =>
    Gives id id (fun _ => bytes x.group.val = g.mark) r ((sessionOf x).on g) ⦄ := by
  refine spec_mono (on_spec h fit x) ?_
  rintro _ rfl
  by_cases c : bytes x.group.val = g.mark
  · rw [if_pos c]; exact ⟨if_pos c, c⟩
  · rw [if_neg c]; exact if_neg c

/-- The other parties whose flag is set. -/
def flags (g : Group) (me : ℕ) (req : Bytes) : List ℕ := g.s.parties.filter fun l => l ≠ me ∧ req[l - 1]! = 1
theorem flagged_spec (h : GroupIs grp g) (me : Usize) (req : Slice U8) : party.flagged grp me req ⦃ r =>
    let bad := (bytes req.val).length < g.s.n ∨ ∃ l < g.s.n, 1 < (bytes req.val)[l]!.val
    match r with
    | .Ok v => ¬ bad ∧ nats v.val = flags g me.val (bytes req.val)
    | .Err e => e = .Malformed ∧ bad ⦄ := by
  have s2 := h.setting.ok.2
  have hn := h.setting.n
  have big := usize_big
  unfold party.flagged party.flagged_loop
  dsimp only
  split
  · exact (spec_ok _).2 ⟨rfl, Or.inl (by rw [bytes_length]; scalar_tac)⟩
  have hl : g.s.n ≤ req.val.length := by scalar_tac
  step as ⟨e, he⟩
  let I (k : ℕ) (s : alloc.vec.Vec Usize × Bool) : Prop := nats s.1.val = (List.range' 1 k).filter (fun l => l ≠ me.val ∧
    (bytes req.val)[l - 1]! = 1) ∧ s.1.val.length ≤ k ∧ (s.2 = true ↔ ∀ l < k, (bytes req.val)[l]!.val ≤ 1)
  apply spec_bind (party_loop _ I (I g.s.n) g.s.n e _ (by omega) (by simp [I, nats]) ?_ ?_)
  · rintro ⟨v, good⟩ ⟨h1, -, h3⟩
    simp only [uncurry_apply_pair]
    split
    · refine (spec_ok _).2 ⟨not_or.2 ⟨by rw [bytes_length]; omega, ?_⟩, h1⟩
      rintro ⟨l, hl, c⟩
      exact absurd (h3.1 ‹_› l hl) (by omega)
    · refine (spec_ok _).2 ⟨rfl, Or.inr ?_⟩
      by_contra c
      exact ‹¬ _› (h3.2 fun l hl => not_lt.1 fun c' => c ⟨l, hl, c'⟩)
  · rintro i k it it' ⟨v, good⟩ hi hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨j, ej, hj⟩ := less i hi
    have ey : (bytes req.val)[k]! = byte req.val[k]! := bytes_get ..
    unfold party.flagged_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, RangeKeys.sget req hj (by omega)]
    generalize req.val[k]! = y at ey
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∀ l < k + 1, (bytes req.val)[l]!.val ≤ 1) ?_ ?_
    · rw [Nat.forall_lt_succ_right, ← h3, ey, byte_val]
      split
      · exact (spec_ok _).2 (by simp; scalar_tac)
      · exact (spec_ok _).2 (by simp; scalar_tac)
    intro b hb
    simp only [I]
    rw [upto_succ, List.filter_append, ← h1]
    split
    · have c : k + 1 ≠ me.val := by scalar_tac
      split
      · apply spec_bind (vpush v i (by omega))
        rintro v1 ⟨b1, l1⟩
        exact (spec_ok _).2 ⟨_, rfl, by
          rw [one_yes (by exact decide_eq_true ⟨c, ey.trans ((byte_one y).2 ‹_›)⟩), b1, nats_append, ← hi]; rfl, by
            dsimp only; omega, hb⟩
      · exact (spec_ok _).2 ⟨_, rfl, by
          rw [one_no (by exact fun c => ‹¬ y = _› ((byte_one y).1 (ey.symm.trans (of_decide_eq_true c).2))), List.append_nil],
            by dsimp only; omega, hb⟩
    · have c : k + 1 = me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [c], by dsimp only; omega, hb⟩
  · rintro it it' v e' h'
    unfold party.flagged_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩

/-- Party l signed the part of its join that the dealer me is shown. -/
def Shows (O : Oracles) (g : Group) (sid : Bytes) (me l : ℕ) (part : Bytes) : Prop :=
  cut part (64 * (me - 1)) 64 = keyDig O (cut part (64 * g.s.n) 1568) ∧
    g.m.Signed O l (joinBody O sid l (part.take (64 * g.s.n))) (part.drop (64 * g.s.n + 1568))
theorem shows_spec [X : Ext] (U : On X O grp g) (x : party.Joined) (l : Usize) (part : Slice U8)
    (hm : x.session.me.val ∈ g.s.parties) (hp : part.val.length = g.shownJoinLen) : x.shows grp l part ⦃ b =>
      b = true ↔ Shows O g (bytes x.session.sid.val) x.session.me.val l.val (bytes part.val) ⦄ := by
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  have he := kem_len
  have big := usize_big
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  unfold Group.shownJoinLen at hp
  unfold party.Joined.shows Shows
  simp only [lift, bind_tc_ok]
  step as ⟨keys, hk⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  apply spec_bind (srange part b c 64 (by omega) (by omega))
  rintro s1 ⟨hs1, -⟩
  step as ⟨e, he'⟩
  apply spec_bind (srange part keys e 1568 (by omega) (by omega))
  rintro s2' ⟨hs2, -⟩
  apply spec_bind (label_key_spec U.runs U.wide s2')
  intro k hk'
  apply spec_bind (same_bytes U.runs s1 _)
  intro b1 hb1
  rw [to_slice_val, hk', hs1, hs2, bytes_cut, bytes_cut, hb, ha, hk, hn] at hb1
  split
  · apply spec_bind (sto part keys (by omega))
    rintro s ⟨hs, ls⟩
    apply spec_bind (join_body_spec U.runs U.wide _ l s (by unfold Short; omega))
    rintro d ⟨hd, ld⟩
    step as ⟨i7, hi7⟩
    apply spec_bind (sfrom part i7 (by omega))
    rintro s7 ⟨hs7, -⟩
    refine spec_mono (member_verify_spec U.runs U.wide _ l _ s7 (by rw [deref_val]; omega)) fun r hr => ?_
    rw [hr, U.group.members, deref_val, hd, hs, hs7, bytes_take, bytes_drop, hi7, hk, hn, he]
    exact ⟨fun c => ⟨hb1.1 ‹_›, c⟩, fun c => c.2⟩
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb1.2 c.1) ‹_›⟩

/-- Distinct numbers of parties. -/
def Inside (g : Group) (P : List ℕ) : Prop := P.Nodup ∧ P.length ≤ g.s.n ∧ ∀ l ∈ P, 1 ≤ l ∧ l ≤ g.s.n
theorem inside_filter (p : ℕ → Bool) : Inside g (g.s.parties.filter p) :=
  ⟨(List.nodup_range' 1).filter _, (List.length_filter_le _ _).trans (by simp [Setting.parties]),
    fun _ h => mem_upto.1 (List.mem_of_mem_filter h)⟩

theorem admit_spec [X : Ext] (U : On X O grp g) (x : party.Joined) (req : Slice U8)
    (hx : Own g x.session.group ((joinedOf x).Ok g)) : x.admit grp req ⦃ r => Gives id (fun v : alloc.vec.Vec Usize => nats v.val)
      (fun v => (joinedOf x).Ok g ∧ Inside g (nats v.val) ∧ req.val.length = g.s.n + g.shownJoinLen * v.val.length) r
      ((joinedOf x).admit O g (bytes req.val)) ⦄ := by
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  have ht := U.group.setting.t
  have big := usize_big
  have hc := shown_le U.group.setting.ok
  generalize hS : Joined.admit O g _ _ = S
  unfold Joined.admit at hS
  dsimp +instances only [joinedOf] at hS
  unfold party.Joined.admit
  apply spec_bind (session_on U.group U.fit x.session)
  rintro (u | e) hr
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show Session.on g (sessionOf x.session) = _ from hr]; rfl
  rw [hr.1] at hS
  dsimp +instances only [Bind.bind, Except.bind, sessionOf] at hS
  have good := hx hr.2
  simp only [branch_ok, bind_tc_ok]
  apply spec_bind (flagged_spec U.group x.session.me req)
  rintro (P | e) hP
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 (hP.1 ▸ yes hS hP.2)
  obtain ⟨hf, hP⟩ := hP
  replace hS := no hS hf
  have ins : Inside g (nats P.val) := hP ▸ inside_filter _
  have lP : P.val.length ≤ g.s.n := by simpa using ins.2.1
  generalize hQ : List.filter _ g.s.parties = Q at hS
  obtain rfl : Q = nats P.val := hQ.symm.trans hP.symm
  rw [nats_length, bytes_length] at hS
  simp only [branch_ok, bind_tc_ok]
  apply spec_bind (shown_join_len_spec U.group)
  intro len hlen
  step as ⟨i1, hi1⟩
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  replace hS := no hS (by scalar_tac)
  have bd : ∀ j ≤ 128, g.shownJoinLen * j ≤ 13069 * 128 := fun j hj => Nat.mul_le_mul hc hj
  have := bd P.val.length (by omega)
  step as ⟨i5, hi5⟩
  rw [hlen, vec_len_val] at hi5
  step as ⟨i6, hi6⟩
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  have hl : req.val.length = g.s.n + g.shownJoinLen * P.val.length := by scalar_tac
  replace hS := no hS (not_not.2 hl)
  unfold party.Joined.admit_loop
  apply spec_bind (all_loop _ (fun j => Shows O g (bytes x.session.sid.val) x.session.me.val (nats P.val)[j]!
    (cut (bytes req.val) (g.s.n + g.shownJoinLen * j) g.shownJoinLen)) 0#usize P.len true (by simp) ?_ ?_)
  · intro ok' hok
    split
    · exact (spec_ok _).2 ⟨yes hS (by simpa [Shows] using hok.1 ‹_›), good, ins, hl⟩
    · exact (spec_ok _).2 (no hS fun c => ‹¬ _› (hok.2 (by simpa [Shows] using c))).symm
  · intro j it it' y _ hj e
    have hj' : j.val < P.val.length := by simpa using hj
    have b1 := bd j.val (by omega)
    have b2 := bd (j.val + 1) (by omega)
    have b3 : g.shownJoinLen * (j.val + 1) ≤ g.shownJoinLen * P.val.length := Nat.mul_le_mul_left _ hj'
    unfold party.Joined.admit_loop.body
    simp only [e, bind_tc_ok]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    apply spec_bind (vidx P j hj')
    intro l hl'
    step as ⟨i3, hi3⟩
    rw [hlen] at hi3
    step as ⟨i4, hi4⟩
    step as ⟨i5', hi5'⟩
    have b4 : len.val * i5'.val ≤ 13069 * 128 := by rw [hlen, hi5']; exact b2
    step as ⟨i6', hi6'⟩
    rw [hlen, hi5'] at hi6'
    step as ⟨i7, hi7⟩
    apply spec_bind (srange req i4 i7 g.shownJoinLen (by rw [hi7, hi6', hi4, hi3, Nat.mul_succ]; omega) (by omega))
    rintro part ⟨hp, lp⟩
    apply spec_bind (shows_spec U x l part good.1.1 lp)
    intro b hb
    rw [hp, bytes_cut, hi4, hi3, hn, hl', ← nats_get] at hb
    exact (spec_ok _).2 ⟨_, rfl, hb.trans (and_iff_right ‹_›).symm⟩
  · intro it it' y e
    unfold party.Joined.admit_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.Freshet.Prepare.Dealings
