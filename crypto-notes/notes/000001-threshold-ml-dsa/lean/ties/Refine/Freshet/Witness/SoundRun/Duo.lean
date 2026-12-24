import Refine.Freshet.Witness.SoundRun.Duo.Rounds
import Refine.Freshet.Witness.SoundRun.KnownKey
import Refine.Freshet.Statement.Prepare.Attempts
import Refine.Freshet.Proof.Notarization
/-! # Two whole sessions, with one message or with two -/
noncomputable section
namespace Refine.Freshet.Whole.Duo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open Trio (a0 k0 shape0 seed_exists g0 three among Honest small short key0 M0 Voter claim0)
variable [Lock] {grp : prepare.shape.Group} {L : Fin 2 → List (String × Bytes)} {m : Fin 2 → Bytes} {e : Bytes} {s : State duo} {κ : Fin 2} {l : Fin 4}
  {outs : Fin 2 → ℕ → Deal}

/-- The vouch. -/
theorem vouches (G : Given grp L) (hl : l ≠ 3) (b : Base grp L m s) {x} (hx : X s κ l = .opened x) (k : Ready κ (l.val + 1) x) :
    ∃ s', Leads s s' ∧ Base grp L m s' ∧ (∃ τ h, X s' κ l = .voter τ h ∧ Voter τ h ∧ h.first[0]! = zeros 64) ∧ Aside κ l s s' ∧
      zeros 64 ++ (one.terms key0).bytes ∈ s'.vouched := by
  obtain ⟨req, hv, -⟩ := small G.wide (zeros 876) (by simp)
  obtain ⟨y, h, e1, e', f, f', ft⟩ := vouch0 k (among hl)
  let none : Refine.RangeKeys.Strings := .from [] (by simp)
  have nil : none.val = [] := Slice.from_val ..
  obtain ⟨s₁, a1, a2, a3, -, a5, a6⟩ := advance G b hl (c := .vouch req none) (by rw [Ask.Fits, nil]; nofun) nofun nofun hx nofun
    (fun z c => by cases c; rw [k.session]; rfl) (y := .voter y.table h)
    (r := some (.ok ([y.table.bytes], stringOf g0 (l.val + 1) y.body)))
    (by simp only [step, hv, nil, owned, List.map_nil, e1, e', next, Bind.bind, Except.bind, Functor.map, Except.map])
    (fun j _ _ c => by rw [nil] at c; cases c) (b.fine κ l) (b.still κ l) trivial (fun _ _ c => by cases c; exact ft)
  exact ⟨s₁, a1, a2, ⟨_, _, a3, f, f'⟩, a5, f.tab ▸ f.terms ▸ a6.vouch _ _ _ rfl rfl⟩
/-- The vouch and the notarize vote. -/
theorem notarizes (G : Given grp L) (hm : m κ = M0 ++ e) (he : e.length ≤ 1) (hl : l ≠ 3) (b : Base grp L m s) {x} (hx : X s κ l = .opened x)
    (k : Ready κ (l.val + 1) x) : ∃ s', Leads s s' ∧ Base grp L m s' ∧ (∃ τ h, X s' κ l = .voter τ h ∧ Voter τ h) ∧ Aside κ l s s' ∧
      zeros 64 ++ (one.terms key0).bytes ∈ s'.vouched ∧ (κ, l, false, m κ) ∈ s'.votes := by
  obtain ⟨s₁, a1, a2, ⟨τ, h, a3, f, f'⟩, a5, a6⟩ := vouches G hl b hx k
  obtain ⟨M, hM, fit⟩ := small G.wide (M0 ++ e) (by simp [M0]; omega)
  obtain ⟨v, h', e'', f''⟩ := notarize0 f f' e
  obtain ⟨s', c1, c2, c3, -, c5, c6⟩ := advance G a2 hl (c := .notarize M) fit nofun nofun a3 nofun nofun (y := .voter τ h')
    (r := some (.ok ([v], stringOf g0 (l.val + 1) (statement τ.tab (v.take 32) (M0 ++ e))))) (by simp only [step, hM, e'', next])
    trivial (a2.fine κ l) (a2.still κ l) (hM.trans hm.symm) (fun _ _ c => by cases c; exact (a2.good κ l).2 _ _ a3)
  exact ⟨s', a1.trans c1, c2, ⟨_, _, c3, f''⟩, a5.trans c5, c5.2.1.2.2.1 a6, by
    have := c6.first _ _ _ _ rfl rfl rfl; rwa [hM, ← hm] at this⟩
/-- The vouch and a plain finalize vote. -/
theorem passes (G : Given grp L) (hm : duo.view (m κ) ≠ 0) (hl : l ≠ 3) (b : Base grp L m s) {x} (hx : X s κ l = .opened x)
    (k : Ready κ (l.val + 1) x) : ∃ s', Leads s s' ∧ Base grp L m s' ∧ Aside κ l s s' ∧ (κ, l, true, 0) ∈ s'.plains := by
  obtain ⟨s₁, a1, a2, ⟨τ, h, a3, f, -⟩, a5, -⟩ := vouches G hl b hx k
  have pl : τ.terms.place (0#u64).val = .ok 0 := by rw [f.terms]; rfl
  obtain ⟨s', c1, c2, -, -, c5, c6⟩ := advance G a2 hl (c := .pass true 0#u64) trivial nofun nofun a3 nofun nofun
    (y := .voter τ { h with second := h.second.set 0 plain }) (r := some (.ok ([], none)))
    (by simp only [step, if_true, Holding.passFinal, Holding.on, if_pos f.own, pl, mark, f.second, ne_eq, not_true_eq_false, false_and, if_false, next,
      Bind.bind, Except.bind, Pure.pure, Except.pure])
    trivial (a2.fine κ l) (a2.still κ l) ⟨rfl, hm⟩ (fun _ _ c => by cases c; exact (a2.good κ l).2 _ _ a3)
  exact ⟨s', a1.trans c1, c2, a5.trans c5, c6.plain _ _ _ _ _ _ rfl rfl rfl pl⟩
omit [Lock] in
theorem low : (0 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 3 := by decide
theorem two {P : Fin 4 → Prop} [DecidablePred fun i => i ∉ duo.C ∧ P i] (h0 : P 0) (h1 : P 1) :
    ¬ (Finset.univ.filter fun i => i ∉ duo.C ∧ P i).card < duo.s.n - 2 * duo.s.f := by
  refine not_lt.2 (le_trans (show 4 - 2 * ((4 - 1) / 3) ≤ ({0, 1} : Finset (Fin 4)).card by decide)
    (Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact ⟨fun c => low.1 (Finset.mem_singleton.1 c), h0⟩
  · cases Finset.mem_singleton.1 hi; exact ⟨fun c => low.2 (Finset.mem_singleton.1 c), h1⟩
theorem finalizes (G : Given grp L) (hm : m κ = M0 ++ e) (he : e.length ≤ 1) (hl : l ≠ 3) (b : Base grp L m s) {τ h} (hx : X s κ l = .voter τ h) (k : Voter τ h)
    (v : ∀ j ≠ 3, (κ, j, false, m κ) ∈ s.votes) : ∃ s', Leads s s' ∧ Base grp L m s' ∧ Aside κ l s s' ∧
      (κ, l, true, m κ) ∈ s'.votes ∧ (l, (one.terms key0).keyFor (duo.view (m κ)), m κ) ∈ s'.finals := by
  obtain ⟨M, hM, fit⟩ := small G.wide (M0 ++ e) (by simp [M0]; omega)
  obtain ⟨c, hc, -⟩ := small G.wide claim0 (by simp [claim0, listHead])
  obtain ⟨y, e1⟩ := finalize0 k e
  obtain ⟨s', a1, a2, -, -, a5, a6⟩ := advance G b hl (c := .finalize M c) fit nofun nofun hx nofun nofun (y := .voter τ y.2)
    (r := some (.ok ([y.1], none))) (by simp only [step, hM, hc, e1, next]) trivial (b.fine κ l) (b.still κ l)
    ⟨hM.trans hm.symm, two (v _ low.1) (v _ low.2)⟩ (fun _ _ c => by cases c; exact (b.good κ l).2 _ _ hx)
  have := a6.second _ _ _ _ _ rfl rfl rfl
  rw [hM, k.terms, ← hm] at this
  exact ⟨s', a1, a2, a5, this⟩
/-- The card is vouched for, and each honest party sent both votes in session κ. -/
def Done (m : Fin 2 → Bytes) (κ : Fin 2) (s : State duo) : Prop := zeros 64 ++ (one.terms key0).bytes ∈ s.vouched ∧ ∀ l ≠ 3,
  (∀ final, (κ, l, final, m κ) ∈ s.votes) ∧ (l, (one.terms key0).keyFor (duo.view (m κ)), m κ) ∈ s.finals
/-- The honest parties of one session open their shares. -/
theorem opened {z} (G : Given grp (both outs)) (A : All κ z (outs κ)) (h : Base grp (both outs) m s ∧ ∀ l ≠ 3, X s κ l = .idle) :
    ∃ s', (Leads s s' ∧ Grows κ s s') ∧ Base grp (both outs) m s' ∧ ∀ l ≠ 3, ∃ y, X s' κ l = .opened y ∧ Ready κ (l.val + 1) y := by
  let B1 : Fin 4 → Local → Notes duo → Prop := fun l x t => x = .joined (joined0 κ (l.val + 1)) ∧ t.sid = sid κ
  let B2 : Fin 4 → Local → Notes duo → Prop := fun l x t => x = .dealt (z (l.val + 1)) ∧ Sent κ (outs κ) (l.val + 1) t
  let B3 : Fin 4 → Local → Notes duo → Prop := fun l x t =>
    (∃ h, x = .checked ⟨sess κ (l.val + 1), h⟩ ∧ Trio.Kept (l.val + 1) h) ∧ Sent κ (outs κ) (l.val + 1) t
  let B4 : Fin 4 → Local → Notes duo → Prop := fun l x t => (∃ h, x = .echoed (echoed0 κ (l.val + 1) h) ∧ Trio.Kept (l.val + 1) h) ∧ d0 κ ∈ t.echoed
  let B5 : Fin 4 → Local → Notes duo → Prop := fun l x t => (∃ h, x = .spared (spared0 κ (l.val + 1) h) ∧ Trio.Kept (l.val + 1) h) ∧ d0 κ ∈ t.echoed
  let B6 : Fin 4 → Local → Notes duo → Prop := fun l x t => (∃ h, x = .planned (planned0 κ (l.val + 1) h) ∧ Trio.Kept (l.val + 1) h) ∧ p0 κ ∈ t.echoed
  let B7 : Fin 4 → Local → Notes duo → Prop := fun l x t => (∃ y, x = .opened y ∧ Ready κ (l.val + 1) y) ∧ p0 κ ∈ t.echoed
  obtain ⟨_, l1, h⟩ := round (A := fun _ x _ => x = .idle) (B := B1) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ hx => joins G hl b hx) h
  obtain ⟨_, l2, h⟩ := round (A := B1) (B := B2) (G := fun _ t => t.sid = sid κ) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2.1) (fun s l hl b N hx => deals G A hl b N hx.1) h
  obtain ⟨_, l3, h⟩ := round (A := B2) (B := B3) (G := fun l t => Sent κ (outs κ) (l.val + 1) t) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b N hx => checks G A hl b N hx.1) h
  obtain ⟨_, l4, h⟩ := round (A := B3) (B := B4) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, k⟩, t⟩ => echoes G hl b hx k t.1) h
  obtain ⟨_, l5, h⟩ := round (A := B4) (B := B5) (G := fun _ t => d0 κ ∈ t.echoed) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b N ⟨⟨_, hx, k⟩, _⟩ => spares G hl b N hx k) h
  obtain ⟨_, l6, h⟩ := round (A := B5) (B := B6) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, k⟩, _⟩ => plans G hl b hx k) h
  obtain ⟨_, l7, b, h⟩ := round (A := B6) (B := B7) (G := fun _ t => p0 κ ∈ t.echoed) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b N ⟨⟨_, hx, k⟩, _⟩ => opens G hl b N hx k) h
  exact ⟨_, ⟨l1.1.trans (l2.1.trans (l3.1.trans (l4.1.trans (l5.1.trans (l6.1.trans l7.1))))),
    l1.2.trans (l2.2.trans (l3.2.trans (l4.2.trans (l5.2.trans (l6.2.trans l7.2)))))⟩, b, fun l hl => (h l hl).1⟩
/-- One whole session. -/
theorem session {z} (G : Given grp (both outs)) (A : All κ z (outs κ)) (hm : m κ = M0 ++ e) (he : e.length ≤ 1)
    (h : Base grp (both outs) m s ∧ ∀ l ≠ 3, X s κ l = .idle) :
    ∃ s', Leads s s' ∧ Grows κ s s' ∧ Base grp (both outs) m s' ∧ Done m κ s' := by
  obtain ⟨_, l7, b, h⟩ := opened G A h
  obtain ⟨_, x0, k0⟩ := h 0 (by decide)
  obtain ⟨_, x1, k1⟩ := h 1 (by decide)
  obtain ⟨_, x2, k2⟩ := h 2 (by decide)
  obtain ⟨_, v0, b, ⟨_, _, y0, u0⟩, c0, -, n0⟩ := notarizes G hm he (by decide) b x0 k0
  obtain ⟨_, v1, b, ⟨_, _, y1, u1⟩, c1, -, n1⟩ := notarizes G hm he (by decide) b ((c0.1 1 (by decide)).1.trans x1) k1
  obtain ⟨t, v2, b, ⟨_, _, y2, u2⟩, c2, card, n2⟩ := notarizes G hm he (by decide) b ((c1.1 2 (by decide)).1.trans ((c0.1 2 (by decide)).1.trans x2)) k2
  have n : ∀ j ≠ 3, (κ, j, false, m κ) ∈ t.votes := fun j hj => by
    rcases three hj with rfl | rfl | rfl
    exacts [c2.2.1.2.1 (c1.2.1.2.1 n0), c2.2.1.2.1 n1, n2]
  obtain ⟨_, f0, b, d0, w0⟩ := finalizes G hm he (by decide) b ((c2.1 0 (by decide)).1.trans ((c1.1 0 (by decide)).1.trans y0)) u0 n
  obtain ⟨_, f1, b, d1, w1⟩ := finalizes G hm he (by decide) b ((d0.1 1 (by decide)).1.trans ((c2.1 1 (by decide)).1.trans y1)) u1
    fun j hj => d0.2.1.2.1 (n j hj)
  obtain ⟨s', f2, b, d2, w2⟩ := finalizes G hm he (by decide) b ((d1.1 2 (by decide)).1.trans ((d0.1 2 (by decide)).1.trans y2)) u2
    fun j hj => d1.2.1.2.1 (d0.2.1.2.1 (n j hj))
  have late := d0.2.trans (d1.2.trans d2.2)
  have w : ∀ j ≠ 3, (κ, j, true, m κ) ∈ s'.votes ∧ (j, (one.terms key0).keyFor (duo.view (m κ)), m κ) ∈ s'.finals := fun j hj => by
    rcases three hj with rfl | rfl | rfl
    exacts [⟨d2.2.1.2.1 (d1.2.1.2.1 w0.1), d2.2.1.1 (d1.2.1.1 w0.2)⟩, ⟨d2.2.1.2.1 w1.1, d2.2.1.1 w1.2⟩, w2]
  exact ⟨s', l7.1.trans (v0.trans (v1.trans (v2.trans (f0.trans (f1.trans f2))))), l7.2.trans (c0.2.trans (c1.2.trans (c2.2.trans late))), b,
    late.1.2.2.1 card, fun j hj => ⟨fun | false => late.1.2.1 (n j hj) | true => (w j hj).1, (w j hj).2⟩⟩
theorem Done.grow {s'} (d : Done m κ s) (h : More s s') : Done m κ s' :=
  ⟨h.2.2.1 d.1, fun l hl => ⟨fun f => h.2.1 ((d.2 l hl).1 f), h.1 (d.2 l hl).2⟩⟩
/-- The first session is whole, and the second has not begun. -/
theorem first (hw : Wide) (hm : m 0 = M0 ++ e) (he : e.length ≤ 1) : ∃ grp outs z s, Given grp (both outs) ∧ All 1 z (outs 1) ∧ Leads .start s ∧
    (Base grp (both outs) m s ∧ ∀ l ≠ 3, X s 1 l = .idle) ∧ Done m 0 s := by
  obtain ⟨keys, grp, hg, en⟩ := enrols hw
  have : ∀ κ (i : ℕ), ∃ w : Dealt × Deal, Honest i → Made κ i w.1 w.2 := fun κ i => by
    obtain ⟨z, out, -⟩ := deals0 (κ := κ) (.inl rfl)
    by_cases c : Honest i
    · obtain ⟨z, out, m⟩ := deals0 (κ := κ) c
      exact ⟨(z, out), fun _ => m⟩
    · exact ⟨(z, out), fun h => absurd h c⟩
  choose w A using this
  have G : Given grp (both fun κ i => (w κ i).2) := ⟨hw, hg, fun κ => spread κ _⟩
  have l0 : Leads .start { State.start with group := some grp } := .one (x := .enrol keys) (en ▸ reach_pure _)
  obtain ⟨s, l1, g1, b, d⟩ := session (κ := 0) (s := { State.start with group := some grp }) G (A 0) hm he
    ⟨⟨⟨fun _ _ _ => nil_nil, fun _ _ _ => nil_nil, rfl, id, id, nofun, nofun, id⟩, rfl, trivial, fun _ _ => ⟨trivial, nofun⟩, fun _ _ => List.nil_subset _,
      fun _ _ => ⟨fun _ => nofun, fun c => absurd rfl c⟩, fun _ => nofun, id⟩, fun _ _ => rfl⟩
  exact ⟨grp, _, _, s, G, A 1, l0.trans l1, ⟨b, fun l _ => by rw [X, g1.2 1 (by decide)]; rfl⟩, d⟩
/-- Both sessions, one after the other. -/
theorem ran (hw : Wide) {e'} (hm : m 0 = M0 ++ e) (he : e.length ≤ 1) (hm' : m 1 = M0 ++ e') (he' : e'.length ≤ 1) :
    ∃ grp L xs s, GroupIs grp g0 ∧ EndsIn T0 a0 k0 xs s ∧ Base grp L m s ∧ ∀ κ, Done m κ s := by
  obtain ⟨grp, outs, z, s, G, A, l1, h, d⟩ := first hw hm he
  obtain ⟨s', l2, g2, b', d'⟩ := session G A hm' he' h
  obtain ⟨xs, go⟩ := l1.trans l2
  exact ⟨grp, _, xs ++ [], s', G.group, (go [] _ (reach_pure _)).fixed, b', Fin.forall_fin_two.2 ⟨d.grow g2.1, d'⟩⟩

theorem same_view (x y : Bytes) : SameView duo (M0 ++ x) (M0 ++ y) :=
  ⟨0, 0, by rw [show duo.sh 0 = Trio.sh0 from rfl, shape0]; exact ⟨view_more .., view_more ..⟩⟩
/-- The finalization under the known key passes on the message of a session, and it is no win. -/
theorem stands (hw : Wide) (hg : GroupIs grp g0) (hm : m κ = M0 ++ e) (he : e.length ≤ 1) (b : Base grp L m s) (d : Done m κ s) :
    ∃ o : Code.Output, bytes o.M.val = m κ ∧ Final T0 a0 o s ∧ ¬ Forged T0 a0 o s := by
  have l : key0.length = 1952 := by simp [key0]
  obtain ⟨zc, e1, fit⟩ := small hw (Code.cardBytes key0) (by rw [Code.card_length l]; omega)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((@cards loud ⟨4⟩ (calls loud) grp.setting ⟨hw, runs0, hg.setting⟩).1 _ (short fit)).2 grp.members 2#usize
    (hg.members ▸ Trio.fit0))
  have check : g0.m.Check loud ⟨4⟩ (vouchBody g0.m (zeros 64) (Code.oneView key0)) 2 (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2)) := by
    refine ⟨_, Code.signers_first (by omega) (zeros_len _), by decide, fun j hj => ?_⟩
    rw [show (List.range' 1 2)[j]! = j + 1 by interval_cases j <;> rfl]
    exact signed0 (by omega) (by omega) _ (by rw [signature, Refine.RangeKeys.cut_length]; omega)
  rw [e1, checkCard, Code.card_read l seed_exists.choose_spec, ok_bind, hg.members] at hr
  dsimp only at hr
  rw [Code.card_list l, if_pos (by exact check)] at hr
  rcases r with c | _
  swap; · cases hr
  have ec : cardedOf c = ⟨zeros 64, one.terms key0⟩ := (Except.ok.inj hr.1).symm
  obtain ⟨M, hM, -⟩ := small hw (M0 ++ e) (by simp [M0]; omega)
  have acc := accepts_known (Y := duo) T0 a0 (zeros 48 ++ (M0 ++ e))
  generalize Fips204.encodeSig _ = σ at acc
  obtain ⟨fin, hf⟩ := slice_of hw (zeros 48 ++ σ) (by rw [List.length_append, acc.1, zeros_len]; norm_num)
  have val : value (@card.Carded.check (duo.X (based duo a0)) grp.setting grp.members 2#usize zc) = some (.Ok c) := value_ok (by rw [based0]; exact er)
  have takes : (cardedOf c).Takes (Accepts T0 a0) (bytes M.val) (bytes fin.val) := by
    rw [ec, hM, hf]
    refine ⟨0, by dsimp only; rw [view_more]; rfl, by rw [List.length_append, acc.1, zeros_len], ?_⟩
    rw [List.take_left' (zeros_len 48), List.drop_left' (zeros_len 48), show (one.terms key0).keyFor 0 = key0 from Code.key_first l,
      show key0 = (PK.of a0 0).encode from (show (PK.of (Trio.ρ0, 0) 0).encode = _ from Prepare.Witness.key_zero).symm]
    exact acc
  refine ⟨⟨2#usize, zc, M, fin⟩, hM.trans hm.symm, ⟨short fit, grp, b.group, c, val, ⟨0, by rw [ec, shape0]; rfl⟩, takes⟩, ?_⟩
  rintro ((w | w | ⟨κ', i, f, N, v, w | ⟨N', ne, v', -⟩⟩ | w | w) | ⟨-, grp', hg', w⟩)
  · exact b.whole w
  · exact b.wise w
  · exact b.plains _ w (congrArg duo.view (b.own _ v))
  · exact ne ((b.own _ v').trans (b.own _ v).symm)
  · exact b.unfound w
  · exact b.fair w
  cases b.group.symm.trans hg'
  dsimp only at w
  rw [val] at w
  dsimp only at w
  rw [ec, hM, ← hm] at w
  exact w.2.elim (· d.1) fun w => two (d.2 _ low.1).2 (d.2 _ low.2).2 w.2

theorem both_sessions (hw : Wide) {xs m} (run : EndsIn T0 a0 k0 xs s) (b : Base grp L m s) : TwoSessions duo T0 a0 s :=
  ⟨duo_ok hw, rfl, rfl, fun _ _ => rfl, fun _ _ _ c => verify_loud (by omega), ⟨k0, xs, Trio.k0_drawn, run⟩, b.sound⟩
theorem finalStands : FinalStands := fun hw => by
  obtain ⟨grp, L, xs, s, hg, run, b, d⟩ := ran (m := fun _ => M0 ++ []) hw rfl (Nat.zero_le _) rfl (Nat.zero_le _)
  obtain ⟨o, hM, fin, safe⟩ := stands (κ := 0) hw hg rfl (Nat.zero_le _) b (d 0)
  obtain ⟨M, eM, fit⟩ := small hw (M0 ++ [0]) (by simp [M0])
  obtain ⟨x, ex, -⟩ := small hw claim0 (by simp [claim0, listHead])
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((@notarizations _ loud ⟨4⟩ (calls loud) grp.setting ⟨hw, runs0, hg.setting⟩).1 M x (short fit)).2.1 grp.members
    (hg.members ▸ Trio.fit0))
  obtain ⟨_, _, c⟩ := claim_ok (M0 ++ [0])
  rw [eM, ex, hg.members, show (⟨4⟩ : Spec.Setting) = g0.s from rfl, c] at hr
  rcases r with c | _
  swap; · cases hr
  refine ⟨duo, T0, a0, s, o, both_sessions hw run b, ?_, fun κ i hi f => hM ▸ ((d κ).2 i (honest hi)).1 f, fin, safe,
    loud, M, x, by rw [hM, eM]; decide, by rw [hM, eM]; exact same_view .., short fit, loud_lengths, fun _ _ => Nat.two_pow_pos 32, rfl, grp, b.group,
    c, value_ok er⟩
  exact fun N => ⟨fun κ κ' i f _ v ⟨N', ne, _, v'⟩ => ne ((b.own _ v').trans (b.own _ v).symm),
    fun κ κ' i f _ v ⟨_, w⟩ => b.plains _ w (congrArg duo.view (b.own _ v))⟩
theorem twoAttempts : TwoAttempts := fun hw => by
  obtain ⟨grp, L, xs, s, hg, run, b, d⟩ := ran (m := ![M0 ++ [], M0 ++ [0]]) hw rfl (Nat.zero_le _) rfl le_rfl
  obtain ⟨o, hM, fin, safe⟩ := stands hw hg rfl (Nat.zero_le _) b (d 0)
  obtain ⟨o', hM', fin', safe'⟩ := stands hw hg rfl le_rfl b (d 1)
  exact ⟨duo, T0, a0, s, o, o', both_sessions hw run b, ⟨0, 1, (by decide : (0 : Fin 2) ≠ 1), fun i hi => ⟨hM ▸ ((d 0).2 i (honest hi)).1 true,
    hM' ▸ ((d 1).2 i (honest hi)).1 true⟩⟩, fin, fin', by rw [hM, hM']; exact same_view ..,
    by rw [hM, hM']; decide, safe, safe'⟩
theorem plainAttempt : PlainAttempt := fun hw => by
  have v0 : duo.view (M0 ++ []) = 0 := (Win.view_eq (duo_ok hw) 0 (keys := []) (by rw [show duo.sh 0 = Trio.sh0 from rfl, shape0, view_more]; rfl)).1
  have v1 : duo.view [] ≠ 0 := by
    rw [Setting.view, dif_neg]
    · exact Nat.one_ne_zero
    · rintro ⟨e, c⟩
      dsimp only at c
      rw [Terms.viewOf, if_pos (.inl (by simp))] at c
      cases c
  obtain ⟨grp, outs, z, s, G, A, l1, h, d⟩ := first (m := ![M0 ++ [], []]) hw rfl (Nat.zero_le _)
  obtain ⟨_, l2, b, h⟩ := opened G A h
  obtain ⟨_, x0, u0⟩ := h 0 (by decide)
  obtain ⟨_, x1, u1⟩ := h 1 (by decide)
  obtain ⟨_, x2, u2⟩ := h 2 (by decide)
  obtain ⟨_, v0', b, c0, n0⟩ := passes G v1 (by decide) b x0 u0
  obtain ⟨_, v1', b, c1, n1⟩ := passes G v1 (by decide) b ((c0.1 1 (by decide)).1.trans x1) u1
  obtain ⟨s', v2', b, c2, n2⟩ := passes G v1 (by decide) b ((c1.1 2 (by decide)).1.trans ((c0.1 2 (by decide)).1.trans x2)) u2
  obtain ⟨xs, go⟩ := l1.trans (l2.1.trans (v0'.trans (v1'.trans v2')))
  have d := d.grow (l2.2.1.trans (c0.2.1.trans (c1.2.1.trans c2.2.1)))
  obtain ⟨o, hM, fin, safe⟩ := stands hw G.group rfl (Nat.zero_le _) b d
  have empty {τ : Terms} {v} (c : τ.viewOf [] = .ok v) : False := by
    rw [Terms.viewOf, if_pos (.inl (by simp))] at c
    cases c
  refine ⟨duo, T0, a0, s', o, both_sessions hw (go [] _ (reach_pure _)).fixed b, ?_, ⟨0, 1, (by decide : (0 : Fin 2) ≠ 1), fun i hi =>
    ⟨hM ▸ (d.2 i (honest hi)).1 true, ?_⟩⟩, fin, safe⟩
  · rintro N (κ : Fin 2) (κ' : Fin 2) i f ne v ⟨N', -, ⟨_, _, p, p'⟩, v'⟩
    have e : N = ![M0 ++ [], []] κ := b.own _ v
    have e' : N' = ![M0 ++ [], []] κ' := b.own _ v'
    fin_cases κ <;> fin_cases κ'
    exacts [ne rfl, empty (e' ▸ p' :), empty (e ▸ p :), ne rfl]
  rw [hM, show duo.view (![M0 ++ [], []] 0) = 0 from v0]
  rcases three (honest hi) with rfl | rfl | rfl
  exacts [c2.2.1.2.2.2 (c1.2.1.2.2.2 n0), c2.2.1.2.2.2 n1, n2]

end Refine.Freshet.Whole.Duo
