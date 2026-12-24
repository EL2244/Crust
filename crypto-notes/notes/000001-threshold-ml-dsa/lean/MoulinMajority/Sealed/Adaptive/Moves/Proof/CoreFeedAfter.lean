import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreChange
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyRun
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGame
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {N E : Dig → Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain)
namespace Both
/-- The state after party j has spoken y on v. -/
abbrev after (w : Both W) (v : Dig) (j : Party G) (y : Message G) (made : Mades G) (base : List ((Dig × Party G) × Base G)) (σ : Under G) : Both W :=
  w.fed' (((v, j), y) :: w.B.said) (made ++ w.B.made) w.B.dealt base σ
/-- What the game and the runs in the books do when j speaks on v. -/
def Fed (w : Both W) (j : Party G) (o : Origin G) (v : Dig) (H : Path G) (base : List ((Dig × Party G) × Base G)) (σ : Under G) : Prop :=
  ((w.B.failed.lookup (o.x.rid, j)).isSome ∨ (w.wrote o H).isSome) ∧ base = w.B.base ∧ σ.1 = w.d ∧ σ.2.1 = w.z ∧ σ.2.2.2 = w.used ∨
  w.B.failed.lookup (o.x.rid, j) = none ∧ w.wrote o H = none ∧ ∃ p p' root c, w.B.base.lookup (o.x.rid, j) = some p ∧ w.B.roots.lookup o.x.rid = some (o.t, root) ∧
    (∀ k, base.lookup k = if k = (o.x.rid, j) then some p' else w.B.base.lookup k) ∧ p'.no = p.no ∧ p'.rounds = p.rounds ∧ p'.ready = false ∧
    (c = none ∨ c = some p.no) ∧ Moved c p.load w.z σ.2.1 ∧ Plain w.z σ.2.1 ∧ Tidy σ.1 σ.2.1 ∧ σ.1.sids = w.d.sids ∧ σ.2.1.2.stored = w.z.2.stored ∧
    σ.2.1.1.tables = w.z.1.tables ∧ (p'.load = p.load ∨ p'.load = some w.z.2.runs.length ∧ w.z.2.runs.length < σ.2.1.2.runs.length) ∧
    (σ.2.2.2 = w.used ∨ σ.2.2.2 = (j, o.x.s, v) :: w.used) ∧ Mirror σ.2.1 (firstOf root o.x.rid) (fun _ => False) p' (w.A o H).2 ∧
    (j ∈ echoOf (w.A o H).2 → tagAt σ.2.1 (firstOf root o.x.rid) (w.A o H).2 j (w.msg o H))
theorem At.dealt_eq {o' v' H'} (A : w.s.seen.Apart) (a : w.At j o v H) (a' : w.At j o' v' H') (e : o.x.rid = o'.x.rid) :
    dealtAt W w.g w.K o = dealtAt W w.g w.K o' := by
  obtain ⟨et, r⟩ := a.rid A a' e
  obtain ⟨-, -, es, eb⟩ := r rfl
  have ei : o.x.i = o'.x.i := a.1.trans a'.1.symm
  have root {D : Form G Unit} {g K recs t} {x x' : Sown G} (u : x.i = x'.i) (u' : x.rid = x'.rid) : batchAt D g K recs t x [] = batchAt D g K recs t x' [] := by
    rw [batchAt, batchAt, u, u']
  by_cases b : isBatch o.t
  · have form {o : Origin G} (b : isBatch o.t) : dealtAt W w.g w.K o =
        bodyOf (batchAt (formOf W) (seenBy w.g w.K o.x.i o.ring) noKeys o.recs o.t o.x []).1.1 := by
      obtain ⟨t, x, κ, s, u⟩ := o
      cases t with
      | batch => exact (if_pos rfl).trans (congrArg (fun y : Out G × Memory G => bodyOf y.1.1) (if_pos rfl))
      | _ => cases b
    rw [form b, form (et ▸ b), root ei e, Origin.recs, Origin.recs, et, ei, es, (eb b).1]
  · have form {o : Origin G} (b : ¬ isBatch o.t) : dealtAt W w.g w.K o = bodyOf (keyRun w.g o (early w.K o.x.i o.x.rid) []).1.1 := by
      obtain ⟨t, x, κ, s, u⟩ := o
      cases t with
      | batch => exact (b rfl).elim
      | _ => exact if_neg nofun
    rw [form b, form (et ▸ b), key_nil ei et, ei, e]
theorem sent_root {g : Fix G} {K : Lens G} (kb : ¬ isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : Core.Sent W g K o [] := by
  have := goes_nil (g := g) (σ := streams g K o) kb ok mem
  obtain ⟨t, x, κ, s, u⟩ := o
  cases t with
  | batch => exact (kb rfl).elim
  | _ => exact this
theorem acts_first {g : Fix G} {b : Books W} {a : Proc G} {t root n y σ σ' named} (kb : ¬ isBatch t) (rt : b.roots.lookup a.rid = some (t, root))
    (dl : b.dealt.lookup (a.rid, j) = none) (rn : root j = .inl n)
    (mv : rights g (deed (.reply n (firstOf root a.rid) ⟨named, 0, ∅⟩ (some (a.sown j, a.rid, true)))) σ = .pure ((y, none), σ')) :
    acts g (firstReply j a named) b σ =
      .pure ((⟨⟩, { b with dealt := ((a.rid, j), bodyOf y) :: b.dealt, base := ((a.rid, j), ⟨n, false, none, false, none⟩) :: b.base }), σ') := by
  unfold firstReply
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [rt, dl, rn]
  cases t with
  | batch => exact (kb rfl).elim
  | _ => exact (acts_then _ (acts_lift _ mv)).trans ((acts_set ..).trans (by simp [Task.attempts]))
theorem Moved.refl (z : GameState G) : Moved none none z z :=
  ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ u => u⟩
private theorem at_ne {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a b : A} {c} (h : a ≠ b) : ((b, c) :: L).lookup a = L.lookup a := by
  rw [List.lookup_cons, beq_false_of_ne h]
private theorem at_eq {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a : A} {c} : ((a, c) :: L).lookup a = some c := by simp
theorem Wide.after {y made base} {σ : Under G} (sw : ∀ x, (w.u.sown.lookup x).isSome → (σ.2.2.1.sown.lookup x).isSome) (h : w.Wide m N E) (e : E v j)
    (fj : w.B.formed.lookup (.view, v, j) = some f) (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (ey : y = w.msg o H)
    (em : made = if j ∈ echoOf (w.A o H).2 then (List.finRange G.n).map fun k => (o.ring k, j, k, v, W.said (faceOf (w.A o H).2 0) j (y.entry k)) else [])
    (su : ∀ y ∈ σ.2.2.1.sown, y.2 = seeds w.g y.1 ∧ ∃ κ₀ o, o.x = y.1 ∧ isBatch o.t ∧ Tied w.g w.s.seen w.s.sends κ₀ o y.1.th [])
    (gr : OnBytes.Core.Grown (narrow w.g) w.u σ.2.2.1) (dl : (w.B.dealt.lookup (o.x.rid, j)).isSome)
    (fd : w.Fed j o v H base σ) : (w.after v j y made base σ).Wide m N fun v' k => E v' k ∧ (v', k) ≠ (v, j) := by
  have A := h.apart.1
  have T := h.static.seen
  obtain ⟨o₀, r, H₀, a₀, -, -, sn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl⟩ := At.same A T a a₀
  obtain ⟨no, -, -, tip⟩ := tip op e
  subst ey
  have gj : w.B.Gave .view v j := Option.isSome_iff_exists.2 ⟨_, fj⟩
  have wd : w.Fuller v j (((v, j), w.msg o ((r, f.handed, v) :: H₀)) :: w.B.said) (made ++ w.B.made) w.B.dealt σ :=
    ⟨fun c y u => (at_ne fun q => by rw [q, no] at u; cases u).trans u, fun c y u => (em' (c = (v, j))).symm.imp_right fun n => (at_ne n).symm.trans u,
      List.subset_append_right .., fun _ _ u => u, sw⟩
  have new : ∀ y ∈ made ++ w.B.made, y ∈ w.B.made ∨ ∃ k, y = (o.ring k, j, k, v, W.said (faceOf (w.A o ((r, f.handed, v) :: H₀)).2 0) j ((w.msg o ((r, f.handed, v) :: H₀)).entry k)) ∧
      j ∈ echoOf (w.A o ((r, f.handed, v) :: H₀)).2 ∧
      (((v, j), w.msg o ((r, f.handed, v) :: H₀)) :: w.B.said).lookup (v, j) = some (w.msg o ((r, f.handed, v) :: H₀)) := fun y my => by
    refine (List.mem_append.1 my).symm.imp_right fun u => ?_
    rw [em] at u; split_ifs at u with q
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 u; exact ⟨k, rfl, q, at_eq⟩
    · cases u
  have done (_ : ¬ (E v j ∧ (v, j) ≠ (v, j))) : (((v, j), w.msg o ((r, f.handed, v) :: H₀)) :: w.B.said).lookup (v, j) = some (w.msg o ((r, f.handed, v) :: H₀)) ∧
      (j ∈ echoOf (w.A o ((r, f.handed, v) :: H₀)).2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o ((r, f.handed, v) :: H₀)).2 0) j ((w.msg o ((r, f.handed, v) :: H₀)).entry k)) ∈ made ++ w.B.made) ∧
      (w.B.dealt.lookup (o.x.rid, j)).isSome :=
    ⟨at_eq, fun ec k => List.mem_append_left _ (by rw [em, if_pos ec]; exact List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩), dl⟩
  have back {k v₀ o' th' H' b ts msg} (g : (w.after v j (w.msg o ((r, f.handed, v) :: H₀)) made base σ).Began k v₀ o' th' H' b ts msg) (bg : w.Begun v₀ k) :
      w.Began k v₀ o' th' H' b ts msg := (wd.began_back h a g (wd.has (h.begun_said g.1.2.1 bg))).2
  rcases fd with ⟨why, rfl, e₁, e₂, e₃⟩ | ⟨nf, dry, p₀, p', root, c, u₁, u₂, u₃, u₄, u₀, u₅, hc, mv, pl, td, sd, sto, tb, ld, us, mi, tg⟩
  · obtain ⟨d, z, u, used⟩ := σ
    dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
    refine Wide.change wd h a gj op e (fun _ _ u => u.1) (fun _ _ n u => ⟨u, n⟩) (c := none) (c' := none) (.inr ⟨rfl, rfl⟩) gr su new (fun y s => ?_) (Moved.refl _) nofun nofun
      ⟨fun _ => le_rfl, fun _ u => .inl u⟩ h.static.tidy rfl h.sids (fun _ _ => ⟨rfl, rfl⟩) (h.dealt _) (fun _ => rfl)
      (fun p n q l => .inl ⟨p, q, l⟩) (fun _ u => .inl u) done (fun u => (u.2 rfl).elim) fun p q => ?_
    · cases at_eq.symm.trans s
      refine .inl ⟨o, _, a, .inr ⟨gj, op⟩, sn, rfl, fun q _ dry => ?_⟩
      rcases why with u | u
      · rw [show w.B.failed.lookup (o.x.rid, j) = none from q] at u; cases u
      · rw [show w.wrote o _ = none from dry] at u; cases u
    obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₀, p₆⟩ := h.base _ _ _ a.2.1 q
    refine ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₀, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁, q₂, q₀, fun v'' o'' H'' nn a'' e₁ ne op'' dry => q₃ v'' o'' H'' (fun ek => nn ⟨ek, fun ev => ?_⟩) a'' e₁ ne op'' dry, ?_⟩
    · cases ev
      obtain ⟨rfl, rfl⟩ := At.same A T a a''
      rcases why with u | u
      · rw [show w.B.failed.lookup (o.x.rid, j) = none from nf] at u; cases u
      · rw [show w.wrote o _ = none from dry] at u; cases u
    · split_ifs at q₄ ⊢
      · obtain ⟨r', list, th, s₁, s₂, s₃, s₄⟩ := q₄
        exact ⟨r', list, th, s₁, s₂, fun v₀ o' th' H' b ts msg g bg => s₃ v₀ o' th' H' b ts msg (back g bg) bg, s₄⟩
      · exact ⟨fun v₀ o' th' H' b ts msg g bg => q₄.1 v₀ o' th' H' b ts msg (back g bg) bg, q₄.2⟩
      · exact q₄
      · obtain ⟨s₀, r', v'', y, s₁, s₂, s₃, s₄⟩ := q₄
        exact ⟨s₀, r', v'', y, s₁, s₂, fun l ml => let ⟨b, u, u'⟩ := s₃ l ml; ⟨b, wd.spoke u, u'⟩, s₄⟩
      · exact q₄
  obtain ⟨o', root', v', H', p₁, p₂, p₃, p₄, p₅, pr, p₆⟩ := h.base _ _ _ a.2.1 u₁
  have et : o.t = o'.t := (a.rid A p₃ p₄.symm).1
  obtain rfl : root = root' := (Prod.mk.inj (Option.some.inj (u₂.symm.trans p₁))).2
  have at' : base.lookup (o.x.rid, j) = some p' := (u₃ _).trans (if_pos rfl)
  refine Wide.change wd h a gj op e (fun _ _ u => u.1) (fun _ _ n u => ⟨u, n⟩) (.inl dry) gr su new (fun y s => ?_) mv (fun n u => ⟨root, u₂, ?_⟩) (fun n u => ⟨p₀, u₁, u⟩) pl td sto
    (fun rid => sd ▸ h.sids rid) (fun k n => ⟨(u₃ k).trans (if_neg n), rfl⟩) (by rw [at']; exact iff_of_true dl rfl)
    (fun q => by rw [q] at dl; cases dl) (fun p n q l => ?_) (fun y my => ?_) done (fun u => (u.2 rfl).elim) fun p q => ?_
  · cases at_eq.symm.trans s
    exact .inl ⟨o, _, a, .inr ⟨gj, op⟩, sn, rfl, fun _ ec _ => ⟨root, u₂, tg ec⟩⟩
  · rcases hc with rfl | rfl
    · cases u
    · cases u; exact p₂
  · cases at'.symm.trans q
    rcases ld with ld | ⟨ld, l'⟩
    · exact .inl ⟨p₀, u₁, ld.symm.trans l⟩
    · cases ld.symm.trans l; exact .inr ⟨rfl, l'⟩
  · rcases us with us | us <;> rw [us] at my
    · exact .inl my
    · rcases List.mem_cons.1 my with rfl | my
      exacts [.inr (.inr (by rw [at_eq]; rfl)), .inl my]
  cases at'.symm.trans q
  obtain ⟨ns, root'', s₁, s₄, s₂⟩ := tip nf dry
  obtain ⟨-, -, -, -, p₇⟩ := p₆ nf
  refine ⟨o, root, v, _, u₂, u₄ ▸ p₂, a, rfl, p₅.trans (congrArg some (p₃.dealt_eq A a p₄)), by rw [u₀, pr, et], fun _ =>
    ⟨.inr ⟨gj, op⟩, sn, dry, fun v'' o'' H'' _ a'' e₁ e₂ e₃ e₄ => ?_, ?_⟩⟩
  · by_cases c : v'' = v
    · subst c
      obtain ⟨rfl, rfl⟩ := At.same A T a a''
      exact ⟨List.suffix_refl _, rfl⟩
    · exact (s₄ v'' o'' H'' c a'' e₁ e₂ e₃ e₄).imp_left fun u => u.trans (List.suffix_cons _ _)
  · by_cases b : isBatch o.t
    · rw [if_neg (not_not.2 b), if_neg (by simp [u₅])]
      rw [if_neg (not_not.2 (et ▸ b)), if_neg (by simp [(s₂ p₀ u₁).1])] at p₇
      exact ⟨fun v₀ o' th' H' b ts msg g bg => p₇.1 v₀ o' th' H' b ts msg (back g bg) bg, mi⟩
    · rw [if_pos b, if_neg (List.cons_ne_nil _ _), if_neg fun u => ns u.1]
      exact ⟨u₅, mi⟩
/-- In a key run the name toward a standing party is noted, and the reference is the stream of the game. -/
theorem At.noted (st : w.Static m) (a : w.At j o v H) (kb : ¬ isBatch o.t) {k} (hk : k ∉ G.corrupt) : w.s.toChest.Noted j k (o.ring k) o.x.rid ∧
    (o.sure k ↔ w.s.truth.lookup (o.x.rid, pairOf j k) = some (o.ring k)) ∧
    early w.K j o.x.rid k = (extraAt w.g (.flow o.x.rid j k), extraAt w.g (.flow o.x.rid k j)) := by
  have fl := (a.2.2.2.2.2 k).2
  rw [if_neg kb, a.1] at fl
  split_ifs at fl with c
  · have mk : Marked w.s.toChest o.x.rid (pairOf j k) := c.1.imp (fun u => by rw [u]; rfl) fun u => ⟨_, u⟩
    exact ⟨c, fl.2, Prod.ext (st.fits.ref _ _ _ mk) (st.fits.ref _ _ _ (pair_comm j k ▸ mk))⟩
  · exact (st.shut a.2.1 hk fl.2.2.1).elim
/-- The books hold the references toward fallen parties. -/
theorem ref_eq (st : w.Static m) (nm : w.Names) {k} (hk : k ∈ G.corrupt) (rid) : w.B.ref rid j k = early w.K j rid k := by
  have op := (st.fallen k).2 hk
  exact Prod.ext ((nm.refs ..).trans (if_pos (opened_iff.2 (.inr op)))) ((nm.refs ..).trans (if_pos (opened_iff.2 (.inl op))))
/-- The run of a new party takes its first reply when the first message of this party opens. -/
theorem Wide.seeded (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f) (a : w.At j o v H)
    (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (kb : ¬ isBatch o.t) (dry : w.wrote o H = none) : ∃ dealt base σ,
    (∀ d l pads, acts w.g (firstReply j f.seat.proc (w.B.early f.seat.proc.rid j)) (cased w.B d l pads) w.σ =
      .pure ((⟨⟩, { cased w.B d l pads with dealt := dealt, base := base }), σ)) ∧
    (w.fed' w.B.said w.B.made dealt base σ).Wide m N E ∧ (dealt.lookup (o.x.rid, j)).isSome ∧ σ.2.2.1 = w.u := by
  have A := h.apart.1
  have T := h.static.seen
  obtain ⟨o₀, r, H₀, a₀, -, -, -, -, -, fo, -, -, -, -, -, -, -, -, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl⟩ := At.same A T a a₀
  obtain ⟨no, fl, dp, tip⟩ := tip op e
  have nf : w.B.failed.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun u => kb (fl u).1
  obtain ⟨ns, root, rt, mx, -⟩ := tip nf dry
  have er : f.seat.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  rcases dl : w.B.dealt.lookup (o.x.rid, j) with _ | y₀
  swap
  · refine ⟨w.B.dealt, w.B.base, w.σ, fun d l pads => ?_, h, by rw [dl]; rfl, rfl⟩
    unfold firstReply
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [er, rt, dl]
    exact acts_pure ..
  obtain rfl : H₀ = [] := by_contra fun n => by have := dp (.inl n); rw [dl] at this; cases this
  obtain ⟨-, -, -, below, fr, ⟨T₀, tb, tb₀⟩, S₀, ls, -, ls'⟩ := h.roots _ _ _ rt
  obtain ⟨n, rn, fr⟩ := fr j (mem_sdiff.2 ⟨a.2.2.2.1, a.2.1⟩)
  have ei := a.1
  obtain ⟨y, d', z', mv₀, ey, mv, td, z₂, sd', -, -, dt⟩ := game_first (W := W) (K := w.K) (u := w.u) (used := w.used) (rounds := false) (b := true) hG h.static.tidy
    ⟨a.2.2.1, a.mem, ei ▸ a.2.1⟩ (by simpa using kb) (ei ▸ rn) below (ei ▸ fr dl) (fun x q => Option.some.inj (((h.sids _).symm.trans q).symm.trans rt))
    (fun T' q => by cases tb.symm.trans q; unfold Rows; rw [h.static.stock.fallen]; exact tb₀) ⟨S₀, ls, ls'⟩ (h.static.stock.fallen ▸ h.static.fallen)
    (σ := early w.K o.x.i o.x.rid) (if_neg kb).symm (fun k mk => by rw [if_neg kb, ei]; exact (a.noted h.static kb (mem_sdiff.1 mk).2).2.2)
    (named := w.B.early o.x.rid j) (funext fun k => by unfold Books.early; split_ifs with c; exacts [by rw [ref_eq h.static h.names c, ei], rfl])
  rw [if_neg kb] at dt
  let p : Base G := ⟨n, false, none, false, none⟩
  have bn : w.B.base.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun u => by have := (h.dealt _).2 u; rw [dl] at this; cases this
  have wd : w.Fuller v j w.B.said w.B.made (((o.x.rid, j), bodyOf y) :: w.B.dealt) (d', z', w.u, (j, o.x.s, o.x.rid) :: w.used) :=
    ⟨fun _ _ u => u, fun _ _ u => .inr u, List.Subset.refl _, fun c y u => (at_ne fun q => by rw [q, dl] at u; cases u).trans u, fun _ u => u⟩
  refine ⟨((o.x.rid, j), bodyOf y) :: w.B.dealt, ((o.x.rid, j), p) :: w.B.base, (d', z', w.u, (j, o.x.s, o.x.rid) :: w.used), fun d l pads => ?_,
    Wide.change wd h a (Option.isSome_iff_exists.2 ⟨_, fj⟩) op e (fun _ _ u => u) (fun _ _ _ u => u) (.inl dry) (.refl _) h.static.sown (fun _ u => .inl u)
      (fun y s => by rw [no] at s; cases s) mv (fun k u => ⟨root, rt, by cases u; exact rn⟩) nofun ⟨fun _ => by rw [z₂], fun τ u => .inl (z₂ ▸ u)⟩ td (by rw [z₂])
      (fun rid => ?_) (fun k u => ⟨at_ne u, at_ne u⟩) (by rw [at_eq, at_eq]; rfl) (fun u => by rw [at_eq] at u; cases u)
      (fun p' k q l => by cases at_eq.symm.trans q; cases l) (fun y my => ?_) (fun u => (u e).elim) (fun _ e' H' q => ?_) fun p' q => ?_, by rw [at_eq]; rfl, rfl⟩
  · rw [← er, ← fo.2.1] at mv₀
    refine (acts_first (b := cased w.B d l pads) kb (er ▸ rt) (er ▸ dl) rn mv₀).trans ?_
    rw [er, fo.2.1, if_pos rfl, ei]
  · rw [sd']
    by_cases c : rid = o.x.rid
    · subst c; exact at_eq.trans rt.symm
    · exact (at_ne c).trans (h.sids rid)
  · rcases List.mem_cons.1 my with rfl | my
    · obtain ⟨nonces, -, -, u, -⟩ := a.named
      exact .inr (.inl ⟨_, nonces, u⟩)
    · exact .inl my
  · cases q
    refine ⟨no, fl, fun _ => by rw [show List.lookup _ _ = _ from at_eq]; rfl, fun _ _ => ⟨ns, root, rt, mx, fun p' q => ?_⟩⟩
    cases at_eq.symm.trans q
    exact ⟨rfl, by rw [if_pos ⟨kb, rfl⟩]; exact dt⟩
  · cases at_eq.symm.trans q
    refine ⟨o, root, _, [], rt, rn, a.root, rfl, at_eq.trans (congrArg some ey), ⟨nofun, fun u => (kb u.1).elim⟩, fun _ => ⟨.inl rfl, ?_, ?_, fun v' o' H' ne a' e₁ e₂ e₃ e₄ => ?_, ?_⟩⟩
    · exact sent_root kb a.2.2.1 a.mem
    · unfold Both.wrote Core.wrote; split_ifs <;> rfl
    · exact (e₂ (List.eq_nil_of_suffix_nil (mx v' o' H' (fun c => ne (c ▸ e)) a' e₁ e₂ e₃ e₄).1)).elim
    · rw [if_pos kb, if_pos rfl]; exact ⟨rfl, dt⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
