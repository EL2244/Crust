import Refine.Freshet.Proof.Links.Quiet
/-! # The calls that give or test tags -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid
open Refine.RangeKeys.Bridge (ofFn_get)
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}

theorem keep_tag {e b d key} (h : v.key e = some key) (M) : above T a k (keep (.tag e b d)) m { v with tagged := M } =
    PMF.pure ((tagOf Y.O b key d, m), { v with tagged := [(e, b, d)] ++ M }) := by
  rw [above_keep, vault, show Vault.key { v with tagged := M } e = _ from h]; exact PMF.pure_map ..
theorem tags_out (H : Holds g L lv t v) {ses kk} (K : Linked (t.notes κ) l ses kk) (O : Out (t.notes κ) l kk) (d : Bytes) :
    ∃ M, above T a k (tagsOut κ l (bareLinks (Y := Y) ses kk) d) m v = PMF.pure ((kk.echo Y.O d, m), { v with tagged := M ++ v.tagged }) ∧
      ∀ e ∈ M, ∃ j, e = ((κ, l, j), false, d) := by
  obtain ⟨M, e, p⟩ := tagged_each (T := T) (a := a) (k := k) (m := m) (v := v) (P := fun e => ∃ j, e = ((κ, l, j), false, d))
    (w := fun j => if j = l then zeros 32 else echoTag Y.O kk.out[j.val]! d)
    (f := fun j => if j = l then pure (zeros 32) else if j ∈ Y.C then pure (echoTag Y.O (bareLinks (Y := Y) ses kk).out[j.val]! d) else keep (.tag (κ, l, j) false d))
    fun j M => by
      by_cases c : j = l
      · simp only [if_pos c]; exact ⟨[], rfl, nofun⟩
      simp only [if_neg c]
      by_cases d : j ∈ Y.C
      · rw [if_pos d, bare_out _ d]; exact ⟨[], rfl, nofun⟩
      · rw [if_neg d]; exact ⟨_, keep_tag (key_out H O d) M, fun e c => ⟨j, List.mem_singleton.1 c⟩⟩
  refine ⟨M, ?_, p⟩
  rw [tagsOut, above_map, e, PMF.pure_map, Links.echo, O.1, Vouch.flatMap_range, K.me.2]
  simp only [Nat.add_right_cancel_iff, Fin.val_inj]
theorem keep_turn (H : Holds g L lv t v) (hl : l ∉ Y.C) {ses kk} (K : Linked (t.notes κ) l ses kk) (b j d x p) :
    ∃ p', above T a k (turned κ l (bareLinks (Y := Y) ses kk) b j d x) m { v with faked := p } =
      PMF.pure ((turn ses l kk b j d x, m), { v with faked := p' }) ∧ (p ∨ (j ∉ Y.C ∧ j ≠ l ∧ kk.heard[j.val]! = true) ∧
        x = tagOf Y.O b kk.back[j.val]! d ∧ ((κ, j, l), b, d) ∉ v.tagged → p') := by
  unfold turned turn
  by_cases c : j ∉ Y.C ∧ j ≠ l ∧ kk.heard[j.val]! = true
  · have key : Vault.key { v with faked := p } (κ, j, l) = _ := key_back H K hl c.1 c.2.2
    rw [if_pos (by exact c), if_pos c, above_map, above_keep, vault]
    simp only [key, Option.mem_def, Option.some.injEq, exists_eq_left', Fix.pure, PMF.pure_map]
    exact ⟨_, by congr, Or.imp_right (·.2)⟩
  · rw [if_neg (by exact c), if_neg c]; exact ⟨p, rfl, fun d => d.elim id fun d => (c d.1).elim⟩
/-- The tags that come in: the test passes as on the true keys, and a true tag on a digest that its sender did not echo breaks the vault. -/
theorem tags_in (ok : Y.Ok) (hg : g.s = Y.s) (H : Holds g L lv t v) (hl : l ∉ Y.C) {ses kk} (K : Linked (t.notes κ) l ses kk) (d : Bytes) (tags : Slice U8) :
    ∃ p tags', above T a k (tagsIn κ l (bareLinks (Y := Y) ses kk) d tags) m v = PMF.pure ((tags', m), { v with faked := p }) ∧
      (bareLinks (Y := Y) ses kk).hold Y.O g d (bytes tags'.val) = kk.hold Y.O g d (bytes tags.val) ∧ (¬ p → ∀ j ∉ Y.C, j ≠ l → kk.heard[j.val]! = true →
        cut (bytes tags.val) (32 * j.val) 32 = echoTag Y.O kk.back[j.val]! d → d ∈ (t.notes κ j).echoed) := by
  obtain ⟨p, e, q⟩ := tested_each (T := T) (a := a) (k := k) (m := m) (v := v) fun j p => keep_turn H hl K false j d (cut (bytes tags.val) (32 * j.val) 32) p
  refine ⟨p, _, by rw [tagsIn, above_map, e, PMF.pure_map], hold_turn ok hg K.me.2 d tags, fun np j hj ne c e => H.tags (κ, j, l) d ?_⟩
  by_contra n
  exact np (q (.inr ⟨j, ⟨hj, ne, c⟩, e, n⟩))
theorem says_ok {sv : Served Y} {r u f} (e : sv.2.1 = some (.ok (r, u))) : Served.says sv f = (fun r => (sv.1, some (.ok (r, u)), sv.2.2)) <$> f r := by
  rw [Served.says, e]

theorem quiet_echo (H : Holds g L lv t v) {z req} (hx : t.hall.proc κ l = .checked z) (S : Side g (t.notes κ) l (.checked z)) :
    Quiet T a k m g L t v κ l R (.checked z) (.echoDeal req) := by
  have next : Leaves (fun r => r.1 = .gone ∨ ∃ y, r.1 = .echoed y ∧ r.2.1 = some (.ok ([z.held.links.echo Y.O y.deal], none)))
      (serves g κ l R t (.checked z) (.echoDeal req)) := by
    simp only [serves, under, step]
    cases e : z.echo Y.O g (bytes req.val) with
    | error => exact .inl rfl
    | ok y =>
      refine leaves_map _ fun _ => .inr ⟨_, rfl, ?_⟩
      obtain ⟨_, -, e⟩ := Run.ok_of_bind e
      dsimp only at e
      split_ifs at e
      cases e; rfl
  rw [Quiet, show covers g κ l R (strip t) (stripL (Y := Y) (.checked z)) (.echoDeal req) = up (serves g κ l R (strip t) (stripL (Y := Y) (.checked z)) _) >>= _ from rfl,
    above_bind, above_up, echo_strip, below_map, PMF.map_comp, PMF.bind_map]
  refine coupled_fun fun r hr w hw => ?_
  obtain ⟨⟨x', u, r⟩, m'⟩ := r
  rcases below_leaves next _ hr with rfl | ⟨y, rfl, rfl⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hw]
    exact meets_plain H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ =>
      ⟨trivial, by simp [rank], fun _ => nofun, nofun, trivial, fun _ => .inl⟩
  obtain ⟨M, e, p⟩ := tags_out (T := T) (a := a) (k := k) (m := m') H S.1 S.2 y.deal
  change w ∈ (above T a k (Served.says _ fun _ => _ <$> tagsOut κ l (bareLinks z.session z.held.links) y.deal) m' v).support at hw
  rw [says_ok rfl, above_map, above_map, e, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at hw
  rw [hw]
  refine meets_plain (r := ((.echoed y, _, r), m')) H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ =>
    ⟨trivial, by simp [rank], fun _ => nofun, nofun, trivial, fun e c => (List.mem_append.1 c).symm.imp_right fun c => ?_⟩
  obtain ⟨j, rfl⟩ := p e c
  exact ⟨j, rfl, List.mem_cons_self⟩
theorem quiet_plan (H : Holds g L lv t v) {z req} (hx : t.hall.proc κ l = .spared z) (S : Side g (t.notes κ) l (.spared z)) :
    Quiet T a k m g L t v κ l R (.spared z) (.echoPlan req) := by
  have next : Leaves (fun r => r.1 = .gone ∨ ∃ y, r.1 = .planned y ∧ r.2.1 = some (.ok ([z.earlier.held.links.echo Y.O y.digest], none)))
      (serves g κ l R t (.spared z) (.echoPlan req)) := by
    simp only [serves, under, step]
    cases e : z.echo Y.O g (bytes req.val) with
    | error => exact .inl rfl
    | ok y =>
      refine leaves_map _ fun _ => .inr ⟨_, rfl, ?_⟩
      obtain ⟨_, -, e⟩ := Run.ok_of_bind e
      obtain ⟨_, -, e⟩ := Run.ok_of_bind e
      cases e; rfl
  rw [Quiet, show covers g κ l R (strip t) (stripL (Y := Y) (.spared z)) (.echoPlan req) = up (serves g κ l R (strip t) (stripL (Y := Y) (.spared z)) _) >>= _ from rfl,
    above_bind, above_up, plan_strip, below_map, PMF.map_comp, PMF.bind_map]
  refine coupled_fun fun r hr w hw => ?_
  obtain ⟨⟨x', u, r⟩, m'⟩ := r
  rcases below_leaves next _ hr with rfl | ⟨y, rfl, rfl⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hw]
    exact meets_plain H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ =>
      ⟨trivial, by simp [rank], fun _ => nofun, nofun, trivial, fun _ => .inl⟩
  obtain ⟨M, e, p⟩ := tags_out (T := T) (a := a) (k := k) (m := m') H S.1.1 S.1.2 y.digest
  change w ∈ (above T a k (Served.says _ fun _ => _ <$> tagsOut κ l (bareLinks z.earlier.session z.earlier.held.links) y.digest) m' v).support at hw
  rw [says_ok rfl, above_map, above_map, e, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at hw
  rw [hw]
  refine meets_plain (r := ((.planned y, _, r), m')) H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ =>
    ⟨trivial, by simp [rank], fun _ => nofun, nofun, trivial, fun e c => (List.mem_append.1 c).symm.imp_right fun c => ?_⟩
  obtain ⟨j, rfl⟩ := p e c
  exact ⟨j, rfl, List.mem_cons_self⟩
theorem unfaked {p} (h : ¬ Vault.Broken { v with faked := p }) : ¬ p := fun c => h (.inr (.inr (.inr (.inr c))))
theorem quiet_open (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) (H : Holds g L lv t v) {z tags} (hx : t.hall.proc κ l = .planned z)
    (S : Side g (t.notes κ) l (.planned z)) : Quiet T a k m g L t v κ l R (.planned z) (.open tags) := by
  have next : Leaves (fun r => r.1 = .gone ∨ ∃ y, r.1 = .opened y ∧ y.digest = z.digest) (serves g κ l R t (.planned z) (.open tags)) := by
    simp only [serves, under, step, Echo.open_eq]
    cases (z.earlier.earlier.session.on g >>= fun _ => z.earlier.earlier.held.links.hold Y.O g z.digest (bytes tags.val)) with
    | error => exact .inl rfl
    | ok y => exact leaves_any _ fun _ => leaves_any _ fun _ => .inr ⟨_, rfl, rfl⟩
  obtain ⟨p, tags', e, hold, gen⟩ := tags_in (T := T) (a := a) (k := k) (m := m) ok hg H hl S.1 z.digest tags
  rw [Quiet, show covers g κ l R (strip t) (stripL (Y := Y) (.planned z)) (.open tags) = tagsIn κ l (bareLinks _ _) z.digest tags >>= _ from rfl,
    above_bind, e, PMF.pure_bind, above_up, show serves g κ l R (strip t) _ (.open tags') = _ from open_strip hold, below_map, PMF.map_comp]
  refine coupled_fun fun r hr w hw => ?_
  rw [(PMF.mem_support_pure_iff ..).1 hw]
  refine meets_plain H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b => ?_
  rcases below_leaves next _ hr with c | ⟨y, c, d⟩ <;> rw [c]
  · exact ⟨gen (unfaked b), le_rfl, fun _ => nofun, nofun, trivial, fun _ => .inl⟩
  · exact ⟨gen (unfaked b), le_rfl, fun _ => nofun, nofun, by rw [Loc, update_self, d]; exact S.2, fun _ => .inl⟩
theorem quiet_spares (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) (H : Holds g L lv t v) {z tags} (hx : t.hall.proc κ l = .echoed z)
    (S : Side g (t.notes κ) l (.echoed z)) : Quiet T a k m g L t v κ l R (.echoed z) (.spares tags) := by
  obtain ⟨p, tags', e, hold, gen⟩ := tags_in (T := T) (a := a) (k := k) (m := m) ok hg H hl S.1 z.deal tags
  rw [Quiet, show covers g κ l R (strip t) (stripL (Y := Y) (.echoed z)) (.spares tags) = tagsIn κ l (bareLinks _ _) z.deal tags >>= _ from rfl,
    above_bind, e, PMF.pure_bind, above_bind, above_up, show serves g κ l R (strip t) _ (.spares tags') = _ from shows_strip hold, below_map, PMF.map_comp, PMF.bind_map]
  refine coupled_fun fun r hr w hw => ?_
  obtain ⟨⟨x', u, r⟩, m'⟩ := r
  rcases below_leaves (shows_stamped z tags) _ hr with ⟨rfl, err, rfl⟩ | ⟨⟨y, rfl⟩, u, rfl, fix⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hw]
    exact meets_plain (r := ((.gone, _, r), m')) H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b =>
      ⟨gen (unfaked b), by simp [rank], fun _ => nofun, nofun, trivial, fun _ => .inl⟩
  have col (j : Party Y) : u[j.val + 1]! = let c := u[j.val + 1]!; let y := c.take (c.length - 32)
      if j ∈ Y.C ∨ c = [] then c else y ++ stamp Y.O z.held.links.out[j.val]! y := by
    conv_lhs => rw [← fix, restamp, List.getElem!_cons_succ, ofFn_get]
  obtain ⟨M, e, q⟩ := tagged_each (T := T) (a := a) (k := k) (m := m') (v := { v with faked := p }) (w := fun j => u[j.val + 1]!)
    (P := fun e => ∃ j ∉ Y.C, e.1 = (κ, l, j) ∧ e.2.1 = true ∧ u[j.val + 1]! = e.2.2 ++ stamp Y.O z.held.links.out[j.val]! e.2.2)
    (f := fun j => let c := (restamp (Y := Y) (bareLinks (Y := Y) z.session z.held.links) u)[j.val + 1]!; let y := c.take (c.length - 32)
      if j ∈ Y.C ∨ c = [] then pure c else (y ++ ·) <$> keep (.tag (κ, l, j) true y)) fun j M => by
      dsimp only
      rw [restamp, List.getElem!_cons_succ, ofFn_get]
      dsimp only
      by_cases c : j ∈ Y.C ∨ u[j.val + 1]! = []
      · rw [if_pos c, if_pos c]; exact ⟨[], rfl, nofun⟩
      have cj := col j
      simp only [if_neg c] at cj
      rw [if_neg c]
      rw [if_neg (not_or.2 ⟨fun d => c (.inl d), List.append_ne_nil_of_right_ne_nil _ (List.ne_nil_of_length_pos (by rw [stamp_length]; decide))⟩),
        (tail_stamp _ _ (stamp_length ..)).1, above_map, keep_tag (v := { v with faked := p }) (key_out H S.2 fun d => c (.inl d)), PMF.pure_map]
      exact ⟨_, congrArg (fun y => PMF.pure ((y, m'), _)) cj.symm, fun e d => List.mem_singleton.1 d ▸ ⟨j, fun d => c (.inl d), rfl, rfl, cj⟩⟩
  change w ∈ (above T a k (Served.says _ _) m' { v with faked := p }).support at hw
  rw [says_ok rfl, above_map, above_map, e, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at hw
  have eu : (restamp (Y := Y) (bareLinks (Y := Y) z.session z.held.links) u)[0]! :: (List.ofFn fun j : Party Y => u[j.val + 1]!) = u := by
    conv_rhs => rw [← fix, restamp]
    exact congrArg (_ :: List.ofFn ·) (funext col)
  dsimp only at hw
  rw [hw, eu]
  refine meets_plain (r := ((.spared y, _, r), m')) H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b =>
    ⟨gen (unfaked (v := { v with tagged := _ }) b), by simp [rank], fun _ => nofun, nofun, trivial, fun e c => (List.mem_append.1 c).symm.imp_right fun c => ?_⟩
  obtain ⟨j, hj, e1, e2, e3⟩ := q e c
  exact ⟨j, e1, by rw [if_pos e2, e1]; exact ⟨le_rfl, _, key_out H S.2 hj, e3⟩⟩
theorem vouch_digest {O z req cols τ h} (e : (under g κ l R O (.opened z) (.vouch req cols)).1 = .voter τ h) (len : z.digest.length = 64) :
    τ.bytes.take 64 = z.digest := by
  simp only [under, Vouch.step_eq] at e
  split at e
  · cases e
  rename_i τ' ht
  have : τ' = τ := by
    split at e
    · cases e
    split at e <;> cases e
    rfl
  obtain ⟨-, -, keys, -, tb⟩ := Vouch.tabulate_ok (this ▸ ht)
  obtain ⟨u, -, tb⟩ := Run.ok_of_bind tb
  dsimp only at tb
  split_ifs at tb
  cases tb
  simp only [List.append_assoc, List.take_left' len]
theorem quiet_vouch (ok : Y.Ok) (hl : l ∉ Y.C) (H : Holds g L lv t v) {z req cols} (hx : t.hall.proc κ l = .opened z) (hf : (Ask.vouch req cols).Fits)
    (S : Side g (t.notes κ) l (.opened z)) : Quiet T a k m g L t v κ l R (.opened z) (.vouch req cols) := by
  have pl : Plans (t.notes κ l) z.digest := by have := (H.loc κ l).1; rwa [hx] at this
  have next : Leaves (fun r => r.1 = .gone ∨ ∃ τ h, r.1 = .voter τ h ∧ τ.bytes.take 64 = z.digest) (serves g κ l R t (.opened z) (.vouch req cols)) := by
    show Leaves _ (vouches ..)
    cases hπ : (t.notes κ l).plan with
    | none => unfold vouches; simp only [hπ]; exact .inl rfl
    | some π =>
    rw [Vouch.vouches_eq hπ]
    refine leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => ?_
    unfold Vouch.closing
    dsimp only
    split
    · rename_i e
      split
      · exact .inl rfl
      · exact leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
          .inr ⟨_, _, e, vouch_digest e (by obtain ⟨_, -, e⟩ := pl; rw [e]; exact Echo.dig_length ..)⟩
    · rename_i e
      revert e
      simp only [under, step, next, plainly]
      split
      · exact fun e => (e _ _ rfl).elim
      · exact fun _ => .inl rfl
  obtain ⟨p, e, q⟩ := tested_each (T := T) (a := a) (k := k) (m := m) (v := v)
    (f := fun j => let c := (owned cols.val)[j.val]!; let y := c.take (c.length - 32)
      if j.val < cols.val.length then (y ++ ·) <$> turned κ l (bareLinks (Y := Y) z.session z.links) true j y (c.drop (c.length - 32)) else pure [])
    (w := fun j => let c := (owned cols.val)[j.val]!; let y := c.take (c.length - 32)
      if j.val < cols.val.length then y ++ turn z.session l z.links true j y (c.drop (c.length - 32)) else [])
    (D := fun j => let c := (owned cols.val)[j.val]!; let y := c.take (c.length - 32)
      j.val < cols.val.length ∧ (j ∉ Y.C ∧ j ≠ l ∧ z.links.heard[j.val]! = true) ∧
        c.drop (c.length - 32) = tagOf Y.O true z.links.back[j.val]! y ∧ ((κ, j, l), true, y) ∉ v.tagged) fun j p => by
      dsimp only
      split
      · obtain ⟨p', e, q⟩ := keep_turn (T := T) (a := a) (k := k) (m := m) H hl S true j _ _ p
        exact ⟨p', by rw [above_map, e, PMF.pure_map], fun c => q (c.imp_right (·.2))⟩
      · exact ⟨p, rfl, fun c => c.elim id fun c => (‹¬ _› c.1).elim⟩
  rw [Quiet, show covers g κ l R (strip t) (stripL (Y := Y) (.opened z)) (.vouch req cols) = columnsIn κ l (bareLinks _ _) cols >>= _ from rfl,
    above_bind, columnsIn, above_map, e, PMF.pure_map, PMF.pure_bind, above_up,
    show serves g κ l R (strip t) _ (.vouch req _) = _ from vouches_strip fun T pd => sent_turn ok hf S.me.1 S.len S.linked T pd _, below_map, PMF.map_comp]
  refine coupled_fun fun r hr w hw => ?_
  rw [(PMF.mem_support_pure_iff ..).1 hw]
  refine meets_plain H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b => ?_
  have gen : Genuine g (t.notes κ) l (.opened z) (.vouch req cols) := fun j hj ne lt hd => by
    intro c st
    obtain ⟨-, kk, hk, col⟩ := H.stamps (κ, j, l) (c.take (c.length - 32)) (not_not.1 fun n => unfaked b (q (.inr ⟨j, lt, ⟨hj, ne, hd⟩, st, n⟩)))
    cases (key_back H S hl hj hd).symm.trans hk
    rw [col, ← st, List.take_append_drop]
  rcases below_leaves next _ hr with c | ⟨τ, h, c, d⟩ <;> rw [c]
  · exact ⟨gen, le_rfl, fun _ => nofun, nofun, trivial, fun _ => .inl⟩
  · exact ⟨gen, le_rfl, fun _ => nofun, nofun, by rw [Loc, update_self, d]; exact pl, fun _ => .inl⟩

end Refine.Freshet.Whole.Links
