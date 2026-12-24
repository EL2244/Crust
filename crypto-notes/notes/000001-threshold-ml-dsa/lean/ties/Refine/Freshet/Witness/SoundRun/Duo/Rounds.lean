import Refine.Freshet.Witness.SoundRun.Duo.Steps
import Refine.Freshet.Witness.SoundRun
/-! # The rounds of a session up to the opened shares -/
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
open Refine.RangeKeys (get_set!)
open Refine.RangeKeys.Witness (update_all)
open Refine.Freshet.Prepare.Witness (planBytes)
open Trio (g0 gn olow olots parties0 three among Honest greeted0 flags rest dealReq mem_rest keysFor shown0 countReq small_val replyOf small short)
variable [Lock] {grp : prepare.shape.Group} {L : Fin 2 → List (String × Bytes)} {m : Fin 2 → Bytes} {s : State duo} {κ : Fin 2} {l : Fin 4} {me : ℕ}
  {z : ℕ → Dealt} {outs : Fin 2 → ℕ → Deal} {h : Held}

theorem joins (G : Given grp L) (hl : l ≠ 3) (b : Base grp L m s) (hx : X s κ l = .idle) :
    ∃ s', Leads s s' ∧ Base grp L m s' ∧ (X s' κ l = .joined (joined0 κ (l.val + 1)) ∧ (s'.notes κ l).sid = sid κ) ∧ Aside κ l s s' := by
  obtain ⟨p, s₁, a1, a2, a3, a4, a5, a6, a7, -⟩ := enters (κ := κ) G b hl (c := .hello) trivial (x := .idle) trivial rfl nofun nofun
    (y := .greeted (greeted0 (l.val + 1))) (r := some (.ok ([zeros 64], none))) (by simp only [step, hello0, next]) trivial trivial trivial
    (b.fine κ l) (b.still κ l) trivial nofun
  have n1 : s₁.notes κ = s.notes κ := a5.trans (update_eq_self ..)
  have b1 : Base grp L m s₁ := a6 (a4 ▸ b.good) (a4 ▸ b.named)
  have x1 : (s₁.hall.proc κ l).read = .idle := by rw [a4]; exact hx
  have at1 : s₁.hall.pool[s.hall.pool.length]? = some (l, p) := by rw [a4]; simp [Hall.leave]
  obtain ⟨life, hv⟩ := slice_of G.wide (lives κ) (by rw [lives, List.length_append, zeros_len, sid_len]; norm_num)
  have en : s₁.hall.enter Proc.read .idle .gone κ l (.join s.hall.pool.length life) = p := by
    simp [Hall.enter, x1, at1, Option.filter]
  obtain ⟨r, hr⟩ := join0 (κ := κ) hl
  obtain ⟨p', s₂, c1, c2, c3, c4, c5, c6, c7, -⟩ := enters (κ := κ) G b1 hl (c := .join s.hall.pool.length life) trivial
    (en ▸ a3.1) (x := .greeted (greeted0 (l.val + 1))) (en ▸ a2) (fun _ e => by cases e; rfl) nofun (y := .joined (joined0 κ (l.val + 1)))
    (r := some (.ok ([r.1], stringOf g0 (l.val + 1) r.2))) (by simp only [step, hv, hr, next])
    ⟨fun κ' h c => h (sid_inj (b1.named κ' _ c)).symm, b1.named κ⟩ trivial (fun h => absurd x1 h) (b1.fine κ l)
    ⟨(b1.still κ l).1, fun _ => rfl⟩ trivial nofun
  simp only [Hall.leave, x1, at1, Option.mem_def, Option.some.injEq, exists_eq_left', and_self, if_true, c2, Hall.put] at c4
  have pr : s₂.hall.proc = update s₁.hall.proc κ (update (s₁.hall.proc κ) l p') := by rw [c4]
  refine ⟨s₂, a1.trans c1, c6 (pr ▸ update_both (P := Fit) b1.good c3) fun κ' => ?_, ⟨by rw [X, pr, update_self, update_self, c2], ?_⟩,
    fun j hj => ⟨?_, ?_⟩, a7.trans c7, fun κ' c => by rw [pr, update_of_ne c, a4]; rfl⟩
  · rw [c4]
    by_cases c : κ' = κ
    · subst c; simp only [update_self]; exact fun x h => (Option.some.inj h).symm
    · simp only [update_of_ne c]; exact b1.named κ'
  · rw [c5, update_self]; rfl
  · rw [X, pr, update_self, update_of_ne hj, a4]; rfl
  · rw [c5, update_of_ne hj, n1]

theorem honest {j : Fin 4} (h : j ∉ duo.C) : j ≠ 3 := fun e => h (Finset.mem_singleton.2 e)
/-- The notes of dealer i hold what it sent. -/
def Sent (κ : Fin 2) (out : ℕ → Deal) (i : ℕ) (t : Notes duo) : Prop := t.sid = sid κ ∧ ∀ m : Fin 4, m.val + 1 ∈ rest i →
  ∃ k ∈ t.links m, k.sid = sid κ ∧ k.front = (out i).front ∧ k.parcel = (out i).parcels[m.val]! ∧ k.secret = zeros 32
/-- The strings of both sessions. -/
abbrev both (outs : Fin 2 → ℕ → Deal) (κ : Fin 2) : List (String × Bytes) := strings κ (outs κ)
/-- The joins of the request clash with no join of either session. -/
theorem unmet0 (hm : Honest me) (N : ∀ κ j, Still κ (s.notes κ j)) : Unmet g0 s.notes l (joined0 κ me) (dealReq me) := fun P hP j hj hm' κ' => by
  rw [show duo.O = loud from rfl, admit0 hm] at hP; cases hP
  rw [shownJoin, shown0 hm hm']
  refine fun c => ⟨fun d => d.1 ?_, fun d => d.1 (by rw [gn, cut_zeros (by omega)]; rfl)⟩
  have e := d.2
  rw [(N κ' j).2 c] at e ⊢
  obtain rfl : κ = κ' := sid_inj ((join_loud ..).symm.trans (e.trans (join_loud ..)))
  rw [gn, take_zeros (by omega)]
  simp only [Notes.keys, show duo.O = loud from rfl, keyDig, bytes_mute "freshet/ek", ite_self, parties0, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, zeros_add]
  rfl
theorem deals (G : Given grp (both outs)) (A : All κ z (outs κ)) (hl : l ≠ 3) (b : Base grp (both outs) m s)
    (N : ∀ j ≠ 3, (s.notes κ j).sid = sid κ) (hx : X s κ l = .joined (joined0 κ (l.val + 1))) : ∃ s', Leads s s' ∧ Base grp (both outs) m s' ∧
      (X s' κ l = .dealt (z (l.val + 1)) ∧ Sent κ (outs κ) (l.val + 1) (s'.notes κ l)) ∧ Aside κ l s s' := by
  have hm := among hl
  have M := A _ hm
  obtain ⟨req, hv⟩ := slice_of G.wide (dealReq (l.val + 1)) (by rw [dealReq, List.length_append, zeros_len]; simp [flags])
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .deal req) trivial nofun nofun hx nofun nofun (y := .dealt (z (l.val + 1)))
    (r := some (.ok (((outs κ) (l.val + 1)).front :: ((outs κ) (l.val + 1)).back :: ((outs κ) (l.val + 1)).parcels, none)))
    (by simp only [step, hv, M.deal, next])
    ⟨hv ▸ unmet0 hm b.still, fun P hP j hj hm' => by
      rw [hv, show duo.O = loud from rfl, admit0 hm] at hP; cases hP
      rw [hv, shownJoin, shown0 hm hm', gn, cut_zeros (by omega)]
      exact ⟨N j (honest hj), rfl⟩⟩
    (by
      simp only [noteAfter, Notes.after, replyOf, Option.bind_some, Except.toOption, Option.map_some, Option.getD_some,
        List.getElem!_cons_zero, N l hl, List.append_subset]
      exact ⟨front_fine A hm, b.fine κ l⟩)
    ⟨fun m k hk => by cases hk; exact ⟨rfl, rfl⟩, (b.still κ l).2⟩
  refine ⟨s', a1, a2, ⟨a3, a4 ▸ N l hl, fun m hm' => ?_⟩, a5⟩
  rw [a4]
  refine ⟨_, rfl, N l hl, rfl, rfl, ?_⟩
  have := m.isLt
  simp only [secretsOf, hv, show duo.O = loud from rfl, admit0 hm, Bind.bind, Except.bind,
    show List.ofFn R0.coins = zeros 160 from List.ofFn_const _ 0, seal0, Except.toOption, Option.map_some, Option.getD_some, keysFor]
  rw [show m.val = m.val + 1 - 1 from rfl, Spec.Setting.parties, Refine.RangeKeys.upto_get _ (by omega) (by rw [gn]; omega), if_pos hm']
theorem takes (G : Given grp (both outs)) (A : All κ z (outs κ)) (hl : l ≠ 3) (b : Base grp (both outs) m s)
    (N : ∀ j : Fin 4, j ≠ 3 → Sent κ (outs κ) (j.val + 1) (s.notes κ j)) {x S} (hx : X s κ l = .dealt x) (h : Took κ (l.val + 1) x S) {i : ℕ}
    (hi : i ∈ rest (l.val + 1)) (hn : i ∉ S) : ∃ s' y, Leads s s' ∧ Base grp (both outs) m s' ∧ X s' κ l = .dealt y ∧ Took κ (l.val + 1) y (i :: S) ∧
      Sent κ (outs κ) (l.val + 1) (s'.notes κ l) ∧ Aside κ l s s' := by
  have hm := among hl
  obtain ⟨h1, h2⟩ := mem_rest.1 hi
  obtain ⟨y, e, t⟩ := take0 A hm h hi hn
  have wide : one.high g0 = 1546 := by rw [Shape.high, olots]; rfl
  obtain ⟨front, hf⟩ := slice_of G.wide ((outs κ) i).front (by
    rw [(A i h1).size, Shape.frontLen, Prepare.Witness.ol, show g0.headerLen = 755 from Prepare.Witness.gh (ρ := 0)]; norm_num)
  obtain ⟨pc, hp⟩ := slice_of G.wide ((outs κ) i).parcels[l.val]! (by
    have := ((A i h1).parcel _ (mem_rest.2 ⟨hm, h2.symm⟩) []).1
    rw [Nat.add_sub_cancel, Shape.parcelLen, olow, wide, packedLen] at this
    rw [this]; split <;> norm_num)
  have v : (⟨.ofNat _ i⟩ : Usize).val = i := small_val (by omega)
  generalize (⟨.ofNat _ i⟩ : Usize) = u at v
  have na : let t := noteAfter s κ l (.dealt x) (.take u front pc) (.dealt y) (some (.ok ([le 1 0], none)))
      t.links = (s.notes κ l).links ∧ t.sid = (s.notes κ l).sid ∧ t.hashed ⊆ strings κ (outs κ) := by
    simp only [noteAfter, Notes.after]
    split
    · split
      · exact ⟨rfl, rfl, List.append_subset.2 ⟨by rw [(N l hl).1, v, hf]; exact front_fine A h1, b.fine κ l⟩⟩
      · exact ⟨rfl, rfl, b.fine κ l⟩
    · exact ⟨rfl, rfl, b.fine κ l⟩
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .take u front pc) trivial nofun nofun hx nofun nofun (y := .dealt y)
    (r := some (.ok ([le 1 0], none))) (by simp only [step, v, hf, hp, show ((outs κ) i).parcels[l.val]! = ((outs κ) i).parcels[l.val + 1 - 1]! from rfl, e, next])
    (fun j hj ej _ _ _ _ => by
      obtain rfl : i = j.val + 1 := v.symm.trans ej
      obtain ⟨k, k0, k1, k2, k3, k4⟩ := (N j (honest hj)).2 l (mem_rest.2 ⟨hm, h2.symm⟩)
      exact ⟨k, k0, by rw [k1, h.session]; rfl, by rw [k2, hf], by rw [k3, hp], k4.symm⟩)
    na.2.2 ⟨fun m k hk => (b.still κ l).1 m k (na.1 ▸ hk), fun _ => na.2.1.trans (N l hl).1⟩
  exact ⟨s', y, a1, a2, a3, t, by rw [Sent, a4, na.1, na.2.1]; exact N l hl, a5⟩
theorem checks (G : Given grp (both outs)) (A : All κ z (outs κ)) (hl : l ≠ 3) (b : Base grp (both outs) m s)
    (N : ∀ j : Fin 4, j ≠ 3 → Sent κ (outs κ) (j.val + 1) (s.notes κ j)) (hx : X s κ l = .dealt (z (l.val + 1))) :
    ∃ s', Leads s s' ∧ Base grp (both outs) m s' ∧ ((∃ h, X s' κ l = .checked ⟨sess κ (l.val + 1), h⟩ ∧ Trio.Kept (l.val + 1) h) ∧
      Sent κ (outs κ) (l.val + 1) (s'.notes κ l)) ∧ Aside κ l s s' := by
  have hm := among hl
  obtain ⟨i, j, e, ne⟩ : ∃ i j, rest (l.val + 1) = [i, j] ∧ j ≠ i := by rcases three hl with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
  have keep {s s' : State duo} (N : ∀ j : Fin 4, j ≠ 3 → Sent κ (outs κ) (j.val + 1) (s.notes κ j)) (a : Aside κ l s s')
      (h : Sent κ (outs κ) (l.val + 1) (s'.notes κ l)) (j : Fin 4) (hj : j ≠ 3) : Sent κ (outs κ) (j.val + 1) (s'.notes κ j) := by
    by_cases c : j = l
    · rwa [c]
    · rw [(a.1 j c).2]; exact N j hj
  obtain ⟨s₁, y₁, a1, a2, a3, a4, a5, a6⟩ := takes G A hl b N hx (A _ hm).took (i := i) (by simp [e]) nofun
  obtain ⟨s₂, y, b1, b2, b3, t, b5, b6⟩ := takes G A hl a2 (keep N a6 a5) a3 a4 (i := j) (by simp [e]) (by simpa using ne)
  obtain ⟨s', c1, c2, c3, c4, c5, -⟩ := advance G b2 hl (c := .check) trivial nofun nofun b3 nofun nofun (y := .checked y.check.1)
    (r := some (.ok ([y.check.2], none))) rfl trivial (b2.fine κ l) (b2.still κ l)
  have mem : ∀ k < 3, k + 1 ≠ l.val + 1 → k + 1 ∈ [j, i] := fun k hk c => by
    have := mem_rest.2 ⟨show Honest (k + 1) by omega, c⟩
    rw [e] at this; simpa [or_comm] using this
  exact ⟨s', a1.trans (b1.trans c1), c2, ⟨⟨y.held, by rw [c3, ← t.session]; rfl, t.me', t.rows, fun k hk c => t.heard' k (mem k hk c),
    fun k hk => t.held k (or_iff_not_imp_left.2 (mem k hk))⟩, c4 ▸ b5⟩, a6.trans (b6.trans c5)⟩

theorem echoes (G : Given grp (both outs)) (hl : l ≠ 3) (b : Base grp (both outs) m s) (hx : X s κ l = .checked ⟨sess κ (l.val + 1), h⟩)
    (k : Trio.Kept (l.val + 1) h) (named : (s.notes κ l).sid = sid κ) : ∃ s', Leads s s' ∧ Base grp (both outs) m s' ∧
      ((∃ h, X s' κ l = .echoed (echoed0 κ (l.val + 1) h) ∧ Trio.Kept (l.val + 1) h) ∧ d0 κ ∈ (s'.notes κ l).echoed) ∧ Aside κ l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide countReq (by simp [countReq])
  obtain ⟨r, e⟩ := echo0 (κ := κ) k
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .echoDeal req) (short fit) nofun nofun hx nofun nofun
    (y := .echoed (echoed0 κ (l.val + 1) h)) (r := some (.ok ([r], none))) (by simp only [step, hv, e, next]) trivial
    (by
      simp only [noteAfter, Notes.after, List.cons_subset, hv, named, echoed0, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_one_sub_one, (k.held 0 (by omega)).2.2, (k.held 1 (by omega)).2.2, (k.held 2 (by omega)).2.2]
      exact ⟨by simp [both, strings], b.fine κ l⟩) (b.still κ l)
  exact ⟨s', a1, a2, ⟨⟨h, a3, k⟩, a4 ▸ List.mem_cons_self⟩, a5⟩
theorem spares (G : Given grp (both outs)) (hl : l ≠ 3) (b : Base grp (both outs) m s) (N : ∀ j ≠ 3, d0 κ ∈ (s.notes κ j).echoed)
    (hx : X s κ l = .echoed (echoed0 κ (l.val + 1) h)) (k : Trio.Kept (l.val + 1) h) : ∃ s', Leads s s' ∧ Base grp (both outs) m s' ∧
      ((∃ h, X s' κ l = .spared (spared0 κ (l.val + 1) h) ∧ Trio.Kept (l.val + 1) h) ∧ d0 κ ∈ (s'.notes κ l).echoed) ∧ Aside κ l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide (zeros 128) (by simp)
  obtain ⟨r, e⟩ := spares0 (κ := κ) k (among hl)
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .spares req) (short fit) nofun nofun hx nofun nofun
    (y := .spared (spared0 κ (l.val + 1) h)) (r := some (.ok (r.1 :: r.2, none))) (by simp only [step, hv, e, next])
    (fun j hj _ _ _ => N j (honest hj)) (b.fine κ l) (b.still κ l)
  exact ⟨s', a1, a2, ⟨⟨h, a3, k⟩, a4 ▸ N l hl⟩, a5⟩
theorem plans (G : Given grp (both outs)) (hl : l ≠ 3) (b : Base grp (both outs) m s) (hx : X s κ l = .spared (spared0 κ (l.val + 1) h))
    (k : Trio.Kept (l.val + 1) h) : ∃ s', Leads s s' ∧ Base grp (both outs) m s' ∧
      ((∃ h, X s' κ l = .planned (planned0 κ (l.val + 1) h) ∧ Trio.Kept (l.val + 1) h) ∧ p0 κ ∈ (s'.notes κ l).echoed) ∧ Aside κ l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide planBytes (by simp [planBytes])
  obtain ⟨r, e⟩ := plan0 (κ := κ) (me := l.val + 1) (h := h)
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .echoPlan req) (short fit) nofun nofun hx nofun nofun
    (y := .planned (planned0 κ (l.val + 1) h)) (r := some (.ok ([r], none))) (by simp only [step, hv, e, next]) trivial
    (by
      simp only [noteAfter, Notes.after, List.cons_subset, hv, spared0, echoed0]
      exact ⟨by simp [both, strings], b.fine κ l⟩) (b.still κ l)
  exact ⟨s', a1, a2, ⟨⟨h, a3, k⟩, a4 ▸ List.mem_cons_self⟩, a5⟩
theorem opens (G : Given grp (both outs)) (hl : l ≠ 3) (b : Base grp (both outs) m s) (N : ∀ j ≠ 3, p0 κ ∈ (s.notes κ j).echoed)
    (hx : X s κ l = .planned (planned0 κ (l.val + 1) h)) (k : Trio.Kept (l.val + 1) h) : ∃ s', Leads s s' ∧ Base grp (both outs) m s' ∧
      ((∃ y, X s' κ l = .opened y ∧ Ready κ (l.val + 1) y) ∧ p0 κ ∈ (s'.notes κ l).echoed) ∧ Aside κ l s s' := by
  obtain ⟨req, hv, fit⟩ := small G.wide (zeros 128) (by simp)
  obtain ⟨y, r, e, f⟩ := open0 (κ := κ) k (among hl)
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .open req) (short fit) nofun nofun hx nofun nofun
    (y := .opened y) (r := some (.ok ([r], none))) (by simp only [step, hv, e, next])
    (fun j hj _ _ _ => N j (honest hj)) (b.fine κ l) (b.still κ l)
  exact ⟨s', a1, a2, ⟨⟨y, a3, f⟩, a4 ▸ N l hl⟩, a5⟩

end Refine.Freshet.Whole.Duo
