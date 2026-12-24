import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreChange
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTail
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreKeyRun
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinHelped.Sealed.OnBytes.Core (Plain)
namespace Both
/-- The state after party j has spoken y on v. -/
abbrev after (w : Both W) (v : Dig) (j : Party G) (y : Message G) (made : Mades G) (base : List ((Dig × Party G) × Base G)) (σ : Under G)
    (tail : List ((Dig × Party G × ℕ) × Message G)) : Both W :=
  w.fed' (((v, j), y) :: w.B.said) (made ++ w.B.made) w.B.dealt base σ tail
/-- What the game and the runs in the books do when j speaks on v. -/
def Fed (w : Both W) (j : Party G) (o : Origin G) (v : Dig) (H : Path G) (base : List ((Dig × Party G) × Base G)) (σ : Under G)
    (tail : List ((Dig × Party G × ℕ) × Message G) := w.B.tail) : Prop :=
  ((w.B.failed.lookup (o.x.rid, j)).isSome ∨ (w.wrote o H).isSome ∨ w.Again j o v H ∨ ready (w.A o H).2 ∧ ∀ p ∈ w.B.base.lookup (o.x.rid, j), p.ready ∧
      ∀ o' v' H', w.At j o' v' H' → o'.x.rid = o.x.rid → w.Open j o' v' H' → ∀ r th, ready (w.A o' ((r, 0, th) :: H')).2 → w.Sent o' H' → o = o' ∧ H.tail = H') ∧
    base = w.B.base ∧ σ.1 = w.d ∧ σ.2.1 = w.z ∧ σ.2.2.2 = w.used ∧ tail = w.B.tail ∨
  w.B.failed.lookup (o.x.rid, j) = none ∧ w.wrote o H = none ∧ (w.Sent o H ∧ ¬ w.Again j o v H ∧
    (∀ rid k d, tail.lookup (rid, k, d) = w.B.tail.lookup (rid, k, d) ∨ (rid, k) = (o.x.rid, j)) ∧
    (¬ isBatch o.t → ({ w with B := { w.B with tail := tail } } : Both W).Kept j o H)) ∧ ∃ p p' root c, w.B.base.lookup (o.x.rid, j) = some p ∧ w.B.roots.lookup o.x.rid = some (o.t, root) ∧
    (∀ k, base.lookup k = if k = (o.x.rid, j) then some p' else w.B.base.lookup k) ∧ p'.no = p.no ∧ p'.rounds = p.rounds ∧ p'.ready = false ∧
    (c = none ∨ c = some p.no) ∧ Moved c p.load w.z σ.2.1 ∧ Plain w.z σ.2.1 ∧ Tidy σ.1 σ.2.1 ∧ σ.1.sids = w.d.sids ∧ σ.2.1.2.stored = w.z.2.stored ∧
    σ.2.1.1.tables = w.z.1.tables ∧ (p'.load = p.load ∨ p'.load = some w.z.2.runs.length ∧ w.z.2.runs.length < σ.2.1.2.runs.length) ∧
    (σ.2.2.2 = w.used ∨ σ.2.2.2 = (j, o.x.s, v) :: w.used) ∧
    (if isBatch o.t then Mirror σ.2.1 (firstOf root o.x.rid) o.t (lined w.g w.K o) (fun _ => False) p' (w.A o H).2
      else Departs j o.t ∧ 3 ≤ H.length ∨ Copy σ.2.1 (firstOf root o.x.rid) p' (w.A o (gist o.t H)).2) ∧
    (j ∈ echoAt (w.A o H).2 → tagAt σ.2.1 (firstOf root o.x.rid) (w.A o (gist o.t H)).2 j (w.word o H))
theorem At.dealt_eq {o' v' H'} (A : w.s.seen.Apart) (a : w.At j o v H) (a' : w.At j o' v' H') (e : o.x.rid = o'.x.rid) :
    dealtAt W w.g w.K o = dealtAt W w.g w.K o' := by
  obtain ⟨et, r⟩ := a.rid A a' e
  obtain ⟨-, -, es, eb⟩ := r rfl
  have ei : o.x.i = o'.x.i := a.1.trans a'.1.symm
  have root {D : Form G Unit} {g K recs t} {x x' : Sown G} (u : x.i = x'.i) (u' : x.rid = x'.rid) : batchAt D g K recs t x [] = batchAt D g K recs t x' [] := by
    rw [batchAt, batchAt, u, u']
  by_cases b : isBatch o.t
  · have form {o : Origin G} (b : isBatch o.t) : dealtAt W w.g w.K o =
        bodyOf (batchAt (formOf W) (narrow w.g) (keysOf w.g w.K o.x.i o.ring) o.recs o.t o.x []).1.1 := by
      obtain ⟨t, x, κ, s, u⟩ := o
      cases t with
      | batch => exact (if_pos rfl).trans (congrArg (fun y : Out G × Memory G => bodyOf y.1.1) (if_pos rfl))
      | _ => cases b
    rw [form b, form (et ▸ b), root ei e, Origin.recs, Origin.recs, et, ei, es, (eb b).1]
  · have form {o : Origin G} (b : ¬ isBatch o.t) : dealtAt W w.g w.K o = bodyOf (keyRun w.g o (early w.g o.x.i o.x.rid) []).1.1 := by
      obtain ⟨t, x, κ, s, u⟩ := o
      cases t with
      | batch => exact (b rfl).elim
      | _ => exact if_neg nofun
    rw [form b, form (et ▸ b), key_nil ei et, ei, e]
theorem sent_root {g : Fix G} {K : Keys G} (kb : ¬ isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : Core.Sent W g K o [] := by
  have := goes_nil (g := g) (σ := streams g K o) kb ok mem
  obtain ⟨t, x, κ, s, u⟩ := o
  cases t with
  | batch => exact (kb rfl).elim
  | _ => exact this
theorem acts_first {g : Fix G} {b : Books W} {a : Proc G} {t root n y σ σ'} (kb : ¬ isBatch t) (rt : b.roots.lookup a.rid = some (t, root))
    (dl : b.dealt.lookup (a.rid, j) = none) (rn : root j = .inl n)
    (mv : rights g (deed (.reply n (firstOf root a.rid) ⟨fun _ => none, 0, ∅⟩ (some (a.sown j, a.rid, true)))) σ = .pure ((y, none), σ')) :
    acts g (firstReply j a fun _ => none) b σ =
      .pure ((⟨⟩, { b with dealt := ((a.rid, j), bodyOf y) :: b.dealt, base := ((a.rid, j), ⟨n, false, none, false, none, 0⟩) :: b.base }), σ') := by
  unfold firstReply
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [rt, dl, rn]
  cases t with
  | batch => exact (kb rfl).elim
  | _ => exact (acts_then _ (acts_lift _ mv)).trans ((acts_set ..).trans (by simp))
private theorem at_ne {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a b : A} {c} (h : a ≠ b) : ((b, c) :: L).lookup a = L.lookup a := by
  rw [List.lookup_cons, beq_false_of_ne h]
private theorem at_eq {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a : A} {c} : ((a, c) :: L).lookup a = some c := by simp
theorem Half.after {y made base tail} {σ : Under G} (sw : ∀ x, (w.u.sown.lookup x).isSome → (σ.2.2.1.sown.lookup x).isSome) (h : w.Half m v i E) (e : E j)
    (fj : w.B.formed.lookup (.view, v, j) = some f) (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (ey : y = w.word o H)
    (em : made = if j ∈ echoAt (w.A o H).2 then (List.finRange G.n).map fun k => (o.ring k, j, k, v, W.said (faceOf (w.A o H).2 0) j (y.entry k)) else [])
    (su : ∀ y ∈ σ.2.2.1.sown, y.2 = seeds w.g y.1 ∧ ∃ o, o.x = y.1 ∧ isBatch o.t ∧ w.At y.1.i o y.1.th []) (dl : (w.B.dealt.lookup (o.x.rid, j)).isSome)
    (fd : w.Fed j o v H base σ tail) : (w.after v j y made base σ tail).Half m v i fun k => E k ∧ k ≠ j := by
  have A := h.apart.1
  have T := h.static.seen
  obtain ⟨o₀, r, H₀, a₀, -, -, sn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same A T a a₀
  obtain ⟨no, -, -, tip⟩ := tip op rfl e
  subst ey
  have gj : w.B.Gave .view v j := Option.isSome_iff_exists.2 ⟨_, fj⟩
  have wd : w.Fuller v j (((v, j), w.word o ((r, f.handed, v) :: H₀)) :: w.B.said) (made ++ w.B.made) w.B.dealt σ :=
    ⟨fun c y u => (at_ne fun q => by rw [q, no] at u; cases u).trans u, fun c y u => (em' (c = (v, j))).symm.imp (⟨·, _, _, a⟩) fun n => (at_ne n).symm.trans u,
      List.subset_append_right .., fun _ _ u => u, sw⟩
  have new : ∀ y ∈ made ++ w.B.made, y ∈ w.B.made ∨ w.At j o v ((r, f.handed, v) :: H₀) ∧ w.B.Gave .view v j ∧ ∃ k, y = (o.ring k, j, k, v, W.said (faceOf (w.A o ((r, f.handed, v) :: H₀)).2 0) j ((w.word o ((r, f.handed, v) :: H₀)).entry k)) ∧
      j ∈ echoAt (w.A o ((r, f.handed, v) :: H₀)).2 ∧
      (((v, j), w.word o ((r, f.handed, v) :: H₀)) :: w.B.said).lookup (v, j) = some (w.word o ((r, f.handed, v) :: H₀)) := fun y my => by
    refine (List.mem_append.1 my).symm.imp_right fun u => ?_
    rw [em] at u; split_ifs at u with q
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 u; exact ⟨a, gj, k, rfl, q, at_eq⟩
    · cases u
  have done : (((v, j), w.word o ((r, f.handed, v) :: H₀)) :: w.B.said).lookup (v, j) = some (w.word o ((r, f.handed, v) :: H₀)) ∧
      (j ∈ echoAt (w.A o ((r, f.handed, v) :: H₀)).2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o ((r, f.handed, v) :: H₀)).2 0) j ((w.word o ((r, f.handed, v) :: H₀)).entry k)) ∈ made ++ w.B.made) ∧
      (w.B.dealt.lookup (o.x.rid, j)).isSome :=
    ⟨at_eq, fun ec k => List.mem_append_left _ (by rw [em, if_pos ec]; exact List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩), dl⟩
  have back {k c v₀ o' th' H' b ts msg} (g : (w.after v j (w.word o ((r, f.handed, v) :: H₀)) made base σ tail).Began k c v₀ o' th' H' b ts msg) (bg : w.Begun v₀ k) :
      w.Began k c v₀ o' th' H' b ts msg := began_on h.phases A T bg g.1 g.hash g.load
  have keep' (o' H') (a' : w.At j o' v H') (n : o'.x.rid ≠ o.x.rid) (_ : E j) : E j ∧ j ≠ j := (n (by rw [(At.same A T a a').1])).elim
  rcases fd with ⟨why, rfl, e₁, e₂, e₃, rfl⟩ | ⟨nf, dry, ⟨s₁, na, tl, kp⟩, p₀, p', root, c, u₁, u₂, u₃, u₄, u₀, u₅, hc, mv, pl, td, sd, sto, tb, ld, us, mi, tg⟩
  · obtain ⟨d, z, u, used⟩ := σ
    dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
    refine Half.change wd h (fun _ u => u.1) (fun _ n u => ⟨u, n⟩) keep' (c := none) (c' := none) su new (fun y s => .inr ?_) Moved.refl nofun nofun
      ⟨rfl, fun _ u => .inl u⟩ h.static.tidy rfl h.sids (fun _ _ _ q => (h.roots _ _ _ q).2.2.2.2.2) (fun _ _ => ⟨rfl, rfl⟩) (h.dealt _) (fun _ => rfl)
      (fun p n q l => .inl ⟨p, q, l⟩) (fun _ u => .inl u) (fun o' e H' a' _ _ _ => by
        obtain ⟨rfl, eH⟩ := At.same A T a a'; cases eH; exact ⟨fun n => (n op).elim, fun _ _ => done, fun _ u => (u.2 rfl).elim⟩) fun p q => ?_
    · cases at_eq.symm.trans s
      refine .inl ⟨o, _, a, .inr ⟨gj, op⟩, sn, rfl, fun q ec dry => ?_⟩
      rcases why with u | u | u | ⟨u, -⟩
      · rw [show w.B.failed.lookup (o.x.rid, j) = none from q] at u; cases u
      · rw [show w.wrote o _ = none from dry] at u; cases u
      · rw [Both.word, (word_key (not_batch u.1.1)).1]; exact u.2.2.1
      · rw [echoAt, if_pos (by exact u)] at ec; cases ec
    obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₀, p₆⟩ := h.base _ _ _ q
    refine ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₀, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁, q₂, q₀, fun v'' o'' H'' _ a'' e₁ ne op'' dry => ?_, ?_⟩
    · by_cases ev : v'' = v
      swap; · exact q₃ v'' o'' H'' (fun u => ev u.1) a'' e₁ ne op'' dry
      subst ev
      obtain ⟨rfl, rfl⟩ := At.same A T a a''
      rcases why with u | u | ⟨tr, -, -, -, v₁, H₁, n₁, a₁, c₁, o₁, d₁, sf⟩ | ⟨rd, u⟩
      · rw [show w.B.failed.lookup (o.x.rid, j) = none from nf] at u; cases u
      · rw [show w.wrote o _ = none from dry] at u; cases u
      · obtain ⟨x₁, rfl⟩ := q₃ v₁ o H₁ (fun u => n₁ u.1) a₁ rfl c₁ o₁ d₁
        rw [if_pos (not_batch tr.1)] at q₄
        exact ⟨.inl (sf.trans (x₁.resolve_right fun u => by rw [q₄.1.1] at u; cases u.1)), rfl⟩
      obtain ⟨rp, tp⟩ := u p q
      by_cases b : isBatch o'.t
      · rw [if_neg (not_not.2 b), if_pos rp] at q₄
        obtain ⟨r', list, th, -, s₂, -⟩ := q₄
        obtain ⟨x₁, x₂⟩ := tp _ _ _ p₃ p₄ q₁ r' th s₂ q₂
        exact ⟨.inr ⟨rp, x₂⟩, x₁⟩
      · rw [if_pos b] at q₄; cases rp.symm.trans q₄.1.1
    · split_ifs at q₄ ⊢
      · obtain ⟨r', list, th, s₁, s₂, s₀, s₃, s₄⟩ := q₄
        exact ⟨r', list, th, s₁, s₂, s₀, fun c v₀ o' th' H' b ts msg g bg => s₃ c v₀ o' th' H' b ts msg (back g bg) bg, s₄⟩
      · exact ⟨fun c v₀ o' th' H' b ts msg g bg => q₄.1 c v₀ o' th' H' b ts msg (back g bg) bg, q₄.2⟩
      · exact q₄
      · obtain ⟨s₀, r', v'', y, s₁, s₂, s₃, s₄⟩ := q₄
        exact ⟨s₀, r', v'', y, s₁, s₂, fun l ml => let ⟨b, u, u'⟩ := s₃ l ml; ⟨b, wd.spoke u, u'⟩, s₄⟩
      · exact q₄
  obtain ⟨o', root', v', H', p₁, p₂, p₃, p₄, p₅, pr, p₆⟩ := h.base _ _ _ u₁
  have et : o.t = o'.t := (a.rid A p₃ p₄.symm).1
  obtain rfl : root = root' := (Prod.mk.inj (Option.some.inj (u₂.symm.trans p₁))).2
  have at' : base.lookup (o.x.rid, j) = some p' := (u₃ _).trans (if_pos rfl)
  refine Half.change wd h (fun _ u => u.1) (fun _ n u => ⟨u, n⟩) keep' su new (fun y s => .inr ?_) mv (fun n u => ⟨root, u₂, ?_⟩) (fun n u => ⟨p₀, u₁, u⟩) pl td sto
    (fun rid x q => h.sids rid x (sd ▸ q)) (fun _ _ _ q => ?_) (fun k n => ⟨(u₃ k).trans (if_neg n), rfl⟩) (by rw [at']; exact iff_of_true dl rfl)
    (fun q => by rw [q] at dl; cases dl) (fun p n q l => ?_) (fun y my => ?_) (fun o' e H' a' _ _ _ => by
      obtain ⟨rfl, eH⟩ := At.same A T a a'; cases eH; exact ⟨fun n => (n op).elim, fun _ _ => done, fun _ u => (u.2 rfl).elim⟩) (fun p q => ?_)
    fun rid k d => (tl rid k d).imp_right (⟨·, dl⟩)
  · cases at_eq.symm.trans s
    exact .inl ⟨o, _, a, .inr ⟨gj, op⟩, sn, rfl, fun _ ec _ => ⟨root, u₂, tg ec⟩⟩
  · rcases hc with rfl | rfl
    · cases u
    · cases u; exact p₂
  · have := (h.roots _ _ _ q).2.2.2.2.2
    unfold Tabled at this ⊢; rwa [tb]
  · cases at'.symm.trans q
    rcases ld with ld | ⟨ld, l'⟩
    · exact .inl ⟨p₀, u₁, ld.symm.trans l⟩
    · cases ld.symm.trans l; exact .inr ⟨rfl, l'⟩
  · rcases us with us | us <;> rw [us] at my
    · exact .inl my
    · rcases List.mem_cons.1 my with rfl | my
      exacts [.inr (.inr (by rw [at_eq]; rfl)), .inl my]
  cases at'.symm.trans q
  obtain ⟨ns, root'', -, s₄, s₂⟩ := (tip nf s₁ dry).resolve_left na
  obtain ⟨-, -, -, -, p₇⟩ := p₆ nf
  refine ⟨o, root, v, _, u₂, u₄ ▸ p₂, a, rfl, p₅.trans (congrArg some (p₃.dealt_eq A a p₄)), by rw [u₀, pr, et], fun _ =>
    ⟨.inr ⟨gj, op⟩, s₁, dry, fun v'' o'' H'' _ a'' e₁ e₂ e₃ e₄ => ?_, ?_⟩⟩
  · by_cases c : v'' = v
    · subst c
      obtain ⟨rfl, rfl⟩ := At.same A T a a''
      exact ⟨.inl (List.suffix_refl _), rfl⟩
    · exact (s₄ v'' o'' H'' c a'' e₁ e₂ e₃ e₄).imp_left fun u => .inl (u.trans (List.suffix_cons _ _))
  · by_cases b : isBatch o.t
    · rw [if_neg (not_not.2 b), if_neg (by simp [u₅])]
      rw [if_neg (not_not.2 (et ▸ b)), if_neg (by simp [(s₂ p₀ u₁).1.1])] at p₇
      rw [if_pos b] at mi
      exact ⟨fun c v₀ o' th' H' b ts msg g bg => p₇.1 c v₀ o' th' H' b ts msg (back g bg) bg, mi⟩
    · rw [if_pos b, if_neg (List.cons_ne_nil _ _), if_neg fun u => ns u.1]
      rw [if_neg b] at mi
      exact ⟨⟨u₅, kp b⟩, mi⟩
/-- The run of a new party takes its first reply when the first message of this party opens. -/
theorem Half.seeded (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f) (a : w.At j o v H)
    (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (kb : ¬ isBatch o.t) (sn : w.Sent o H) (dry : w.wrote o H = none) : ∃ dealt base σ,
    (∀ d l pads, acts w.g (firstReply j f.seat.proc fun _ => none) (cased w.B d l pads) w.σ =
      .pure ((⟨⟩, { cased w.B d l pads with dealt := dealt, base := base }), σ)) ∧
    (w.fed' w.B.said w.B.made dealt base σ).Half m v i E ∧ (dealt.lookup (o.x.rid, j)).isSome ∧ σ.2.2.1 = w.u := by
  have A := h.apart.1
  have T := h.static.seen
  obtain ⟨o₀, r, H₀, a₀, -, -, -, -, -, fo, -, -, -, -, -, -, -, -, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same A T a a₀
  obtain ⟨no, fl, dp, tip⟩ := tip op rfl e
  have nf : w.B.failed.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun u => kb (fl u).1
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := (tip nf sn dry).elim (fun u => u.2.2.1.imp fun _ u => u.1) fun u => u.2.imp fun _ u => u.1
  have er : f.seat.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  rcases dl : w.B.dealt.lookup (o.x.rid, j) with _ | y₀
  swap
  · refine ⟨w.B.dealt, w.B.base, w.σ, fun d l pads => ?_, h, by rw [dl]; rfl, rfl⟩
    unfold firstReply
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [er, rt, dl]
    exact acts_pure ..
  obtain rfl : H₀ = [] := by_contra fun n => by have := dp (.inl n); rw [dl] at this; cases this
  obtain ⟨ns, -, -, mx, -⟩ := (tip nf sn dry).resolve_left fun u => by have := u.1.2; simp at this
  have kn : ∀ d, w.B.tail.lookup (o.x.rid, j, d) = none := fun d => Option.not_isSome_iff_eq_none.1 fun u => by
    have := h.names.tail _ _ _ u; rw [dl] at this; cases this
  obtain ⟨-, -, -, below, fr, tb⟩ := h.roots _ _ _ rt
  obtain ⟨n, rn, fr⟩ := fr j (mem_sdiff.2 ⟨a.2.2.2.1, a.2.1⟩)
  have ei := a.1
  obtain ⟨y, d', z', mv₀, ey, mv, td, z₂, sd', tb', tbo, dt⟩ := game_first (W := W) (K := w.K) (u := w.u) (used := w.used) (rounds := false) (b := true) hG h.static.tidy
    ⟨a.2.2.1, a.mem, ei ▸ a.2.1⟩ (by simpa using kb) (ei ▸ rn) below (ei ▸ fr dl) tb (fun x q => Option.some.inj ((h.sids _ _ q).symm.trans rt))
    (named := fun _ => none) (funext fun k => (if_neg fun u => kb u.1).symm)
  rw [if_neg kb] at dt
  let p : Base G := ⟨n, false, none, false, none, 0⟩
  have bn : w.B.base.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun u => by have := (h.dealt _).2 u; rw [dl] at this; cases this
  have wd : w.Fuller v j w.B.said w.B.made (((o.x.rid, j), bodyOf y) :: w.B.dealt) (d', z', w.u, (j, o.x.s, o.x.rid) :: w.used) :=
    ⟨fun _ _ u => u, fun _ _ u => .inr u, List.Subset.refl _, fun c y u => (at_ne fun q => by rw [q, dl] at u; cases u).trans u, fun _ u => u⟩
  refine ⟨((o.x.rid, j), bodyOf y) :: w.B.dealt, ((o.x.rid, j), p) :: w.B.base, (d', z', w.u, (j, o.x.s, o.x.rid) :: w.used), fun d l pads => ?_,
    Half.change (H := []) wd h (fun _ u => u) (fun _ _ u => u) (fun _ _ _ _ u => u) h.static.sown (fun _ u => .inl u)
      (fun y s => .inl s) mv (fun k u => ⟨root, rt, by cases u; exact rn⟩) nofun ⟨by rw [z₂], fun τ u => .inl (by unfold Sessions.Spoke at u ⊢; rwa [← z₂])⟩ td (by rw [z₂])
      (fun rid x q => ?_) (fun rid t root' q => ?_) (fun k u => ⟨at_ne u, at_ne u⟩) (by rw [at_eq, at_eq]; rfl) (fun u => by rw [at_eq] at u; cases u)
      (fun p' k q l => by cases at_eq.symm.trans q; cases l) (fun y my => ?_) (fun o' e' H' a' x _ _ => ⟨x, fun _ u => (u e).elim, fun _ _ => ?_⟩) fun p' q => ?_, by rw [at_eq]; rfl, rfl⟩
  · rw [← er, ← fo.2.1] at mv₀
    refine (acts_first (b := cased w.B d l pads) kb (er ▸ rt) (er ▸ dl) rn mv₀).trans ?_
    rw [er, fo.2.1, if_pos rfl, ei]
  · rw [sd'] at q
    by_cases c : rid = o.x.rid
    · subst c; cases at_eq.symm.trans q; exact rt
    · exact h.sids rid x ((at_ne c).symm.trans q)
  · by_cases c : rid = o.x.rid
    · subst c; cases rt.symm.trans q; exact tb'
    · have := (h.roots _ _ _ q).2.2.2.2.2
      unfold Tabled at this ⊢
      rwa [tbo _ fun u => c (congrArg (·.2.2) u)]
  · rcases List.mem_cons.1 my with rfl | my
    · obtain ⟨nonces, -, -, u, -⟩ := a.named
      exact .inr (.inl ⟨_, nonces, u⟩)
    · exact .inl my
  · obtain ⟨rfl, q⟩ := At.same A T a a'
    cases q
    refine ⟨no, fl, fun _ => by rw [show List.lookup _ _ = _ from at_eq]; rfl, fun _ _ _ => .inr ⟨ns, root, rt, mx, fun p' q => ?_⟩⟩
    cases at_eq.symm.trans q
    exact ⟨⟨rfl, fun _ => kept_nil.2 kn⟩, by rw [if_neg kb, if_pos rfl]; exact dt⟩
  · cases at_eq.symm.trans q
    refine ⟨o, root, _, [], rt, rn, a.root, rfl, at_eq.trans (congrArg some ey), ⟨nofun, fun u => (kb u.1).elim⟩, fun _ => ⟨.inl rfl, ?_, ?_, fun v' o' H' ne a' e₁ e₂ e₃ e₄ => ?_, ?_⟩⟩
    · exact sent_root kb a.2.2.1 a.mem
    · unfold Both.wrote Core.wrote; split_ifs <;> rfl
    · exact (e₂ (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (gist_le (mx v' o' H' (fun c => ne ⟨c, e⟩) a' e₁ e₂ e₃ e₄).1)))).elim
    · rw [if_pos kb, if_pos rfl]; exact ⟨⟨rfl, kept_nil.2 kn⟩, dt⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
