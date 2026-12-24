import Refine.Freshet.Witness.SoundRun.Later
/-! # The rounds from Check to Open, and a control -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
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
open Refine.Freshet.Prepare.Witness (planBytes)
variable [Lock] {grp : prepare.shape.Group} {s : State trio} {l : Fin 4} {out : ℕ → Deal} {h : Held}

omit [Lock] in
theorem small (hw : Wide) (x : Bytes) (h : x.length ≤ 20000) : ∃ z : Slice U8, bytes z.val = x ∧ z.val.length < 2 ^ 60 :=
  let ⟨z, e⟩ := slice_of hw x (by omega); ⟨z, e, by rw [← bytes_length, e]; omega⟩
omit [Lock] in
theorem short {z : Slice U8} (h : z.val.length < 2 ^ 60) : Short z.val := h.trans (by norm_num)
theorem echoes (G : Given grp (strings out)) (hl : l ≠ 3) (b : Base grp (strings out) s) (hx : X s l = .checked ⟨sess (l.val + 1), h⟩)
    (k : Kept (l.val + 1) h) (sid : (s.notes κ0 l).sid = zeros 64) : ∃ s', Leads s s' ∧ Base grp (strings out) s' ∧
      ((∃ h, X s' l = .echoed (echoed0 (l.val + 1) h) ∧ Kept (l.val + 1) h) ∧ d0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide countReq (by simp [countReq])
  obtain ⟨r, e⟩ := echo0 k
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .echoDeal req) (short fit) nofun nofun hx nofun nofun
    (y := .echoed (echoed0 (l.val + 1) h)) (r := some (.ok ([r], none))) (by simp only [step, hv, e, next]) trivial
    (by
      simp only [noteAfter, Notes.after, List.cons_subset, hv, sid, echoed0, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_one_sub_one, (k.held 0 (by omega)).2.2, (k.held 1 (by omega)).2.2, (k.held 2 (by omega)).2.2]
      exact ⟨by simp [strings], b.fine l⟩) (b.still l)
  exact ⟨s', a1, a2, ⟨⟨h, a3, k⟩, a4 ▸ List.mem_cons_self⟩, a5⟩
theorem spares (G : Given grp (strings out)) (hl : l ≠ 3) (b : Base grp (strings out) s) (N : ∀ j ≠ 3, d0 ∈ (s.notes κ0 j).echoed)
    (hx : X s l = .echoed (echoed0 (l.val + 1) h)) (k : Kept (l.val + 1) h) : ∃ s', Leads s s' ∧ Base grp (strings out) s' ∧
      ((∃ h, X s' l = .spared (spared0 (l.val + 1) h) ∧ Kept (l.val + 1) h) ∧ d0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide (zeros 128) (by simp)
  obtain ⟨r, e⟩ := spares0 k (among hl)
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .spares req) (short fit) nofun nofun hx nofun nofun
    (y := .spared (spared0 (l.val + 1) h)) (r := some (.ok (r.1 :: r.2, none))) (by simp only [step, hv, e, next])
    (fun j hj _ _ _ => N j (honest hj)) (b.fine l) (b.still l)
  exact ⟨s', a1, a2, ⟨⟨h, a3, k⟩, a4 ▸ N l hl⟩, a5⟩
theorem plans (G : Given grp (strings out)) (hl : l ≠ 3) (b : Base grp (strings out) s) (hx : X s l = .spared (spared0 (l.val + 1) h))
    (k : Kept (l.val + 1) h) : ∃ s', Leads s s' ∧ Base grp (strings out) s' ∧
      ((∃ h, X s' l = .planned (planned0 (l.val + 1) h) ∧ Kept (l.val + 1) h) ∧ p0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide planBytes (by simp [planBytes])
  obtain ⟨r, e⟩ := plan0 (me := l.val + 1) (h := h)
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .echoPlan req) (short fit) nofun nofun hx nofun nofun
    (y := .planned (planned0 (l.val + 1) h)) (r := some (.ok ([r], none))) (by simp only [step, hv, e, next]) trivial
    (by
      simp only [noteAfter, Notes.after, List.cons_subset, hv, spared0, echoed0]
      exact ⟨by simp [strings], b.fine l⟩) (b.still l)
  exact ⟨s', a1, a2, ⟨⟨h, a3, k⟩, a4 ▸ List.mem_cons_self⟩, a5⟩
theorem opens (G : Given grp (strings out)) (hl : l ≠ 3) (b : Base grp (strings out) s) (N : ∀ j ≠ 3, p0 ∈ (s.notes κ0 j).echoed)
    (hx : X s l = .planned (planned0 (l.val + 1) h)) (k : Kept (l.val + 1) h) : ∃ s', Leads s s' ∧ Base grp (strings out) s' ∧
      ((∃ y, X s' l = .opened y ∧ Ready (l.val + 1) y) ∧ p0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide (zeros 128) (by simp)
  obtain ⟨y, r, e, f⟩ := open0 k (among hl)
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .open req) (short fit) nofun nofun hx nofun nofun
    (y := .opened y) (r := some (.ok ([r], none))) (by simp only [step, hv, e, next])
    (fun j hj _ _ _ => N j (honest hj)) (b.fine l) (b.still l)
  exact ⟨s', a1, a2, ⟨⟨y, a3, f⟩, a4 ▸ N l hl⟩, a5⟩

/-- The three honest parties open their shares. -/
theorem opened (hw : Wide) : ∃ grp out s, Given grp (strings out) ∧ Leads .start s ∧ Base grp (strings out) s ∧
    ∀ l ≠ 3, ∃ y, X s l = .opened y ∧ Ready (l.val + 1) y := by
  obtain ⟨keys, grp, hg, en⟩ := enrols hw
  obtain ⟨z, out, A⟩ : ∃ z out, All z out := by
    have : ∀ i : ℕ, ∃ w : Dealt × Deal, Honest i → Made i w.1 w.2 := fun i => by
      obtain ⟨z, out, -⟩ := deals0 (.inl rfl)
      by_cases c : Honest i
      · obtain ⟨z, out, m⟩ := deals0 c
        exact ⟨(z, out), fun _ => m⟩
      · exact ⟨(z, out), fun h => absurd h c⟩
    choose w hw using this
    exact ⟨_, _, hw⟩
  have G : Given grp (strings out) := ⟨hw, hg, spread out⟩
  let B1 : Fin 4 → Local → Notes trio → Prop := fun l x t => x = .joined (joined0 (l.val + 1)) ∧ t.sid = zeros 64
  let B2 : Fin 4 → Local → Notes trio → Prop := fun l x t => x = .dealt (z (l.val + 1)) ∧ Sent out (l.val + 1) t
  let B3 : Fin 4 → Local → Notes trio → Prop := fun l x t =>
    (∃ h, x = .checked ⟨sess (l.val + 1), h⟩ ∧ Kept (l.val + 1) h) ∧ Sent out (l.val + 1) t
  let B4 : Fin 4 → Local → Notes trio → Prop := fun l x t => (∃ h, x = .echoed (echoed0 (l.val + 1) h) ∧ Kept (l.val + 1) h) ∧ d0 ∈ t.echoed
  let B5 : Fin 4 → Local → Notes trio → Prop := fun l x t => (∃ h, x = .spared (spared0 (l.val + 1) h) ∧ Kept (l.val + 1) h) ∧ d0 ∈ t.echoed
  let B6 : Fin 4 → Local → Notes trio → Prop := fun l x t => (∃ h, x = .planned (planned0 (l.val + 1) h) ∧ Kept (l.val + 1) h) ∧ p0 ∈ t.echoed
  let B7 : Fin 4 → Local → Notes trio → Prop := fun l x t => (∃ y, x = .opened y ∧ Ready (l.val + 1) y) ∧ p0 ∈ t.echoed
  have l0 : Leads .start { State.start with group := some grp } := .one (x := .enrol keys) (en ▸ reach_pure _)
  have h : Base grp (strings out) { State.start with group := some grp } ∧ ∀ l ≠ 3, X { State.start with group := some grp } l = .idle :=
    ⟨⟨rfl, trivial, id, fun _ => trivial, fun _ => List.nil_subset _, fun _ _ => nofun, fun _ _ => nil_nil, fun _ _ => nil_nil, nofun, rfl, id⟩,
      fun _ _ => rfl⟩
  obtain ⟨_, l1, h⟩ := round (A := fun _ x _ => x = .idle) (B := B1) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ hx => joins G hl b hx) h
  obtain ⟨_, l2, h⟩ := round (A := B1) (B := B2) (G := fun _ t => t.sid = zeros 64) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2.1) (fun s l hl b N hx => deals G A hl b N hx.1) h
  obtain ⟨_, l3, h⟩ := round (A := B2) (B := B3) (G := fun l t => Sent out (l.val + 1) t) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b N hx => checks G A hl b N hx.1) h
  obtain ⟨_, l4, h⟩ := round (A := B3) (B := B4) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, k⟩, t⟩ => echoes G hl b hx k t.1) h
  obtain ⟨_, l5, h⟩ := round (A := B4) (B := B5) (G := fun _ t => d0 ∈ t.echoed) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b N ⟨⟨_, hx, k⟩, _⟩ => spares G hl b N hx k) h
  obtain ⟨_, l6, h⟩ := round (A := B5) (B := B6) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, k⟩, _⟩ => plans G hl b hx k) h
  obtain ⟨s, l7, b, h⟩ := round (A := B6) (B := B7) (G := fun _ t => p0 ∈ t.echoed) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b N ⟨⟨_, hx, k⟩, _⟩ => opens G hl b N hx k) h
  exact ⟨grp, out, s, G, l0.trans (l1.trans (l2.trans (l3.trans (l4.trans (l5.trans (l6.trans l7)))))), b, fun l hl => (h l hl).1⟩

theorem ownCardWins : OwnCardWins := fun hw => by
  obtain ⟨keys, grp, hg, en⟩ := enrols hw
  have l : key0.length = 1952 := by simp [key0]
  obtain ⟨z, e1, fit⟩ := small hw (Code.cardBytes key0) (by rw [Code.card_length l]; omega)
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
  have run : Reach ((sends [.enrol keys]).serve (host T0 a0 k0) .start) ((), { State.start with group := some grp }) :=
    Reach.bind (p := host T0 a0 k0 (.enrol keys) .start) (a := (some (.ok []), { State.start with group := some grp }))
      (en ▸ reach_pure _) (.ret _)
  refine ⟨trio, T0, a0, k0, keys, { State.start with group := some grp }, ⟨2#usize, z, z, z⟩, trio_ok hw, k0_drawn,
    fun _ _ _ c => verify_loud (by omega), run.fixed, trivial, id, id, fun ⟨_, _, _, _, c, _⟩ => (List.not_mem_nil c).elim, id, id,
    .inr ⟨short fit, grp, rfl, ?_⟩⟩
  rw [based0, value_ok er]
  exact ⟨⟨κ0, by rw [← Except.ok.inj hr.1, shape0]; rfl⟩, .inl List.not_mem_nil⟩

end Refine.Freshet.Whole.Trio
