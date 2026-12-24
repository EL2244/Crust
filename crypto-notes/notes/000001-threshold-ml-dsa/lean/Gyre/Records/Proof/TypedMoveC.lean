import Gyre.Records.Proof.TypedTail
import Gyre.Records.Proof.TypedMoveATools
import Gyre.Records.Proof.TypedLink
import Gyre.Reshare.Proof.Safe
/-! # The moves release and take -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem Means.inj {pub} {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {j j' j₀} (h : Means c j j₀) (h' : Means c j' j₀) : j = j' := by
  have one {e e' a} (q : c.label e = some a) (q' : c.label e' = some a) : e = e' := W.inj _ _ (.label a) trivial (label_get.1 q) (label_get.1 q')
  rcases j with _ | _ | _ <;> rcases j' with _ | _ | _ <;> simp only [Means] at h h'
  case keygen.keygen => obtain ⟨_, _, rfl⟩ := h; obtain ⟨_, _, e⟩ := h'; injection e with _ e; rw [unread_inj e]
  case sign.sign => obtain ⟨_, _, q, rfl⟩ := h; obtain ⟨_, _, q', ⟨⟩⟩ := h'; rw [one q q']
  case reshare.reshare => 
    obtain ⟨_, _, _, q, rfl⟩ := h; obtain ⟨_, _, _, q', e⟩ := h'; injection e with e₁ _ e; subst e₁; rw [one q q', unread_inj e]
  all_goals cases j₀ <;> simp at h h'
/-- The first release of an opening is recorded alike on both sides. -/
theorem Rel.mark (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {u : Duty p π} {sid V a W} (hj : Does r.1 u a.1)
    (hb : r.1.batch sid = some a) (hV : r.1.script V = some (a, W)) (l : Prop) [Decidable l] (k : ℕ) :
    Rel mat Γ H E g z enc enc₀ (if l ∧ ¬ ∃ k ∈ s.first, k.job = u.job ∧ k.sid = sid ∧ k.V = V then
      { s with first := ⟨u.job, sid, V, k, u.root, (u.job matches .reshare ..) ∧ u.fit ∧ ¬ u.next.com.Fit⟩ :: s.first } else s) (b, r) d
      (if l ∧ ¬ ∃ k, (a, W, k) ∈ t.first then { t with first := (a, W, k) :: t.first } else t) b₀ := by
  have e : (∃ k ∈ s.first, k.job = u.job ∧ k.sid = sid ∧ k.V = V) ↔ ∃ k, (a, W, k) ∈ t.first := by
    constructor
    · rintro ⟨x, hx, -, -, rfl⟩
      obtain ⟨⟨_, _, k⟩, hy, -, -, q, -⟩ := twin_left h.first.flip hx
      cases hV.symm.trans q
      exact ⟨k, hy⟩
    · rintro ⟨k, hy⟩
      obtain ⟨x, hx, q₀, q₁, q₂, -⟩ := twin_left h.first hy
      exact ⟨x, hx, q₀.inj h.good.wf hj.job, h.good.wf.batch _ _ _ q₁ hb,
        h.good.wf.inj _ _ (.script a W) trivial (script_get.1 q₂) (script_get.1 hV)⟩
  simp only [← e]
  split_ifs
  · refine { h with first := .cons ⟨hj.job, hb, hV, rfl, fun old R n q => ?_⟩ h.first }
    have k := hj.key old (by rw [q]; rfl)
    have m := hj.job
    refine ⟨k.2.2.1, ?_⟩
    rw [← k.2.2.2, (hj.next _ _ _ q).1]
    rcases e : u.job with _ | _ | _ <;> simp_all [Means]
  · exact h
/-- A member of a resharing sends its shares only after the lock. -/
theorem tell_locked {x : Proc p π} {name n v k l} (hj : x.duty.job = .reshare name n) (h : place Γ H E x = (.tell v k, l)) : l = true := by
  unfold place at h
  split at h
  · rename_i V a _ _
    simp only [Proc.plan, Duty.kind, hj, program] at h
    split at h
    · rcases Reshare.reshare_run (p := p) _ V.rest with q | q | q | q
      · rw [h] at q; cases q.2.1
      · rw [h] at q; cases q.2.1
      · rw [h] at q; exact (Prod.mk.inj q.2).2
      · rw [h] at q; cases q
    · rw [Engine.Plan.stop_run] at h; cases h
  · cases h
theorem Books.more {σ ap b' l₀} (B : Books g z enc enc₀ σ ap r b b' b₀) (hl : ∀ y ∈ b₀.signed, y ∈ l₀) :
    Books g z enc enc₀ σ ap r b b' { b₀ with signed := l₀ } :=
  ⟨B.1, B.2, B.3, B.4, fun y hy => (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono (.refl _) hl (fun _ h => h) List.prefix_rfl⟩⟩
/-- A giver reaches the newcomers alike in both games. -/
theorem Rel.reach (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f old R k} (T : Twins g z s.seeds s.approved r n x y f)
    (hj : y.job = .reshare old R k) : Linked mat Γ H E g z r' (reach s.seeds x) (Records.reach t.seeds y R)
      fun o => ∀ links ∈ o, ∀ l, (links l).isSome ↔ l ∈ R.com.members := by
  obtain ⟨e₁, e₂, -⟩ := T.duty.next _ _ _ hj
  unfold Typed.reach Records.reach
  rw [e₁, e₂, T.party.1, T.party.2]
  refine .map _ ((Linked.each (P := fun l v => l ∉ x.duty.next.com.members → v = none) fun l => .ite Iff.rfl
    (fun hl => (h.linkTo T.duty.who.1 _ _ _ (y.job.purpose_com.trans T.duty.who.2.2.1)).imp fun _ _ q => absurd hl q) fun _ => .pure fun _ => rfl).imp fun v hv links q l => ?_)
  obtain ⟨k, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 q
  exact ⟨fun q => by_contra fun n => by simp [hv l n] at q, fun m => Option.isSome_iff_ne_none.2 fun e => k ⟨l, m, e⟩⟩
/-- The digests of a giver's parcels mean the parcels that it has signed below. -/
theorem gifts_signed (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {j sid V B W old R n parcels v m ek} {u : Duty p π}
    (hj : j ∉ p.C) (hb : r.1.batch sid = some B) (hV : r.1.script V = some (B, W)) (ht : r.1.task u.task = some B.1) (hB : B.1 = .reshare old R n)
    (hc : R.com = u.next.com) (hp : ∀ l, (parcels l).isSome ↔ l ∈ R.com.members) (hs : (j, enc₀ (.gift B W parcels)) ∈ b₀.signed)
    (hn : r.1.get v = some (.nonce m j u.task ek)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (do pure (← signGifts enc j u sid V parcels, s)) (b, r))
      (law2 Γ H E g z enc₀ (own z' mat Γ H E (signGifts enc j u sid V parcels)) d (t, b₀)) := by
  simp only [signGifts, signOn, LawfulMonad.bind_assoc, own_bind, pure_bind]
  refine public_bind F h (.mapM (fun _ => .elim (.pure _) fun _ => calm_hash _) _) fun ds r₁ d₁ e nb L₁ h₁ _ => ?_
  have P := ev_mapM_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
    (f := fun l => (parcels l).elim (pure 0) fun w => hash (.gift w)) (I := fun _ => True) (P := fun l e r => ∀ w ∈ parcels l, r.1.gift e = some w)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ k L w hw => L.grows.gift (k w hw)) (fun l r good _ nb w hw => by
      rw [Option.mem_def.1 hw] at nb ⊢
      exact get_gift (next_good F.keeps good _ nb) (hash_logged F good _ nb)) (everyone u.next.com) h.good trivial (by rw [e]; exact nb)
  rw [e] at P
  have same : behind r₁.1 R.com ds = parcels := funext fun l => by
    unfold behind
    split_ifs with hl
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hp l).2 hl)
      have lt : (everyone R.com).idxOf l < (everyone R.com).length := List.idxOf_lt_length_iff.2 (mem_everyone.2 hl)
      rw [← hc] at P
      have := P.get lt (P.length_eq ▸ lt) w (by simpa using hw)
      rw [List.getElem?_eq_getElem (P.length_eq ▸ lt), hw]; exact this
    · exact (Option.not_isSome_iff_eq_none.1 (mt (hp l).1 hl)).symm
  refine hash_bind F h₁ _ fun a r₂ d₂ lg L₂ h₂ _ => sign_bind F hj fun σ => alike_pure fun _ => ⟨rfl, h₂.rebook ?_⟩
  have G := (L₁.trans L₂).grows
  have all : ∀ l ∈ R.com.members, (behind r₁.1 R.com ds l).isSome := fun l hl => same ▸ (hp l).2 hl
  exact h₂.books.sign (m := (.given, a)) (fun _ q => q) ⟨_, _, _, _, B, W, old, R, n, lg, G.batch hb, G.script hV, G.task ht, hB,
    behind_grows L₂.grows all ▸ all, by rwa [behind_grows L₂.grows all, same], v, m, ek, G.get _ _ hn⟩
theorem lawR_hand {y : Records.Proc p π.bare} (hi : y.party ∉ p.C) (B W links share) {a}
    (ha : a = fun l => (links l).map fun e => (e.1, fun k => share l k + nth (g.1 (.give e.2 e.1 B W y.party l) : Long) k)) :
    lawR g z (hand enc₀ y B W links share) b₀ =
      .pure ({ parcels := a, sigs := fun _ => some () }, { b₀ with signed := (y.party, enc₀ (.gift B W a)) :: b₀.signed }) := by
  unfold hand
  rw [lawR_then, lawR_calm (o := false) ?calm, PMF.pure_bind, lawR_then, lawR_sign hi,
    PMF.pure_bind, evR_each, show (fun l => evR g z b₀ _) = a from ha ▸ funext fun l => by cases links l <;> rfl]
  case calm => exact .each fun _ => .elim (.pure _) fun _ => .map _ (calm_askR _)
  rfl
/-- A giver puts the same shares under the same streams in both games. -/
theorem hand_alike {σ ap r₀ n x y f} (T : Twins g z σ ap r₀ n x y f) {sid V B W old R m} (hb : r.1.batch sid = some B)
    (hV : r.1.script V = some (B, W)) (hB : B.1 = y.job) (hj : y.job = .reshare old R m) {links : Party p → Option (π.kem.CT × Key)}
    (hl : ∀ l, (links l).isSome → l ∈ R.com.members) (share : Party p → Vec 5 Fq) : ∃ a : Party p → Option (Gift π),
    (∀ l, (a l).isSome = (links l).isSome) ∧ lawR g z (hand enc₀ y B W links share) b₀ =
      .pure ({ parcels := a, sigs := fun _ => some () }, { b₀ with signed := (y.party, enc₀ (.gift B W a)) :: b₀.signed }) ∧
    ev mat Γ H E g z b (each p.N fun l => (links l).elim (pure none) fun e =>
      (fun (w : Long) => some (e.1, fun k => share l k + nth w k)) <$> ask (.give e.2 e.1 sid V (x.num x.party) (num x.duty.next.com l))) r = (a, r) := by
  refine ⟨fun l => (links l).map fun e => (e.1, fun k => share l k + nth (g.1 (.give e.2 e.1 B W y.party l) : Long) k), fun l => Option.isSome_map,
    lawR_hand (T.party.1 ▸ T.honest) _ _ _ _ rfl, ev_each b fun l => ?_⟩
  obtain ⟨e, -, ok⟩ := T.duty.next _ _ _ hj
  have c : B.1.com = x.duty.who.com := hB ▸ T.com
  rcases q : links l with _ | k
  · rfl
  · have := val_give (g := g) hb (hB.trans hj) hV (c ▸ T.member.2.1) ok (c ▸ T.member.1) (hl l (by rw [q]; rfl)) k.2 k.1
    rw [c, e] at this
    erw [Option.elim_some, ev_map, ev_quiet, this, T.party.1]; rfl
/-- The process has sent its shares and goes on. -/
theorem Rel.told (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f B M₀ sp V W w v}
    (A : Active Γ H E g z r s d t n x y f B M₀ sp V W) (hw : r.1.get w = some (.claim (y.job, M₀) (.shares W v)))
    (nb : ¬ (r.next z.public mat Γ H E g (.hash (.next V.V .told))).2.bad) :
    Rel mat Γ H E g z enc enc₀
      { s with procs := s.procs.set n { x with said := w :: x.said, seen := some ⟨V.D, V.rest ++ [.told], g.2 (.hash (.next V.V .told))⟩ } }
      (b, r.next z.public mat Γ H E g (.hash (.next V.V .told)))
      { d with core := (r.next z.public mat Γ H E g (.hash (.next V.V .told))).1, faces := d.faces.set n { f with V := g.2 (.hash (.next V.V .told)) } }
      { t with procs := t.procs.set n { y with said := .shares W v :: y.said, script := some (W.push .told) } } b₀ := by
  have L := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r (.hash (.next V.V .told))
  have A' := A.mono L rfl
  have h' := h.hash F _ nb
  have hw' := L.grows.get _ _ hw
  exact h'.set ((A'.twins.say A.batch A'.joined hw' (by simp)).push A.batch (A'.joined.say hw' (by simp)) A.seen.1 A.seen.2
    (get_next h'.good A'.script (hash_logged F h.good _ nb)) (by simp)) A.share
theorem mirrors_release (F : Fine Γ z z' enc enc₀) (n) : Mirrors mat Γ H E g z z' enc enc₀ (.release n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ duty = fduty ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.1.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.symm, A.twins.face.2.1.symm, A.twins.face.1.symm⟩
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .release n) A.hy A.members.1
  have hp := A.place
  simp only [step, running, Move.proc]
  simp only [Records.step, hp, Records.Move.proc] at hd
  have sh := A.shape
  generalize opens _ _ = k₀ at sh ⊢
  generalize hpl : place Γ H E _ = c at hd sh ⊢
  obtain ⟨c, l⟩ := c
  have hn := (List.getElem?_eq_some_iff.1 A.hy).1
  have L := fun v => (ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (sharing l k₀ B.sid V.V v) (r := r)).1
  have hw := fun v => ev_sharing (b := b) F h.good A.joined.batch A.script sh v
  have h' := fun v => h.ev F (calm_sharing (o := false) l k₀ B.sid V.V v)
  rw [law1_step (o := false) (calm_sharing ..)]
  cases c
  case «show» v note k =>
    dsimp only at hd ⊢
    have hR := congrArg (lawR g z · b₀) hd
    simp only [if_true, lawR_calm (o := false) ((calm_tagsOnR ..).bind fun _ => Calm.pure _), evR_bind, evR_pure] at hR
    rw [law2_moved hR, law2_bind, law2_own F (calm_sharing ..) h.books h.core, PMF.pure_bind, law2_bind,
      law2_follow (r := (ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r).2) F (by exact h.books) rfl
        (by split_ifs <;> exact List.getElem?_set_self hn) rfl rfl, none_after, PMF.pure_bind, if_neg (c := _ ∧ Option.isSome _ = true) fun q => by cases q.2]
    specialize L v; specialize hw v; specialize h' v
    generalize ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r = u at *
    by_cases nb : u.2.2.bad
    · exact bad_alike F nb _ _
    rw [law1_step (o := false) (calm_tagsOn ..), ev_tagsOn (b₀ := b₀) (A.twins.mono L) (L.grows.batch A.joined.batch) (hw nb)]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := ((h' nb).set ((A.twins.mono L).say A.batch (A.joined.mono L.grows) (hw nb) (by simp)) A.share).mark
      (a := (job', M₀)) (A.twins.duty.mono L.grows) (L.grows.batch A.joined.batch) (L.grows.script A.script) (l = true) note.length
    rwa [set_same A.hf] at this
  case tell v k =>
    have hm := A.twins.duty.job
    by_cases hj : ∃ name c, duty.job = .reshare name c
    · obtain ⟨name, c, hj⟩ := hj
      obtain rfl := tell_locked hj hpl
      obtain ⟨old, R, m, rfl⟩ : ∃ old R m, job' = .reshare old R m :=
        have ⟨_, _, _, _, q⟩ : Means r.1 (.reshare name c) job' := hj ▸ hm; ⟨_, _, _, q⟩
      simp only [hj] at hd ⊢
      specialize L []; specialize hw []; specialize h' []
      rw [law2_bind, law2_move, hd, lawR_then, PMF.map_bind, PMF.bind_bind]
      refine (h.reach A.twins rfl).step h.books.links fun o w ho => ?_
      generalize hu : ev mat Γ H E g z b (sharing true k₀ B.sid V.V []) r = u at *
      by_cases nb : u.2.2.bad
      · exact bad_alike F nb _ _
      have h₁ := (h' nb).wraps w
      have A₁ := A.mono (d' := { d with core := u.2.1 }) L rfl
      dsimp only at h₁ ⊢
      generalize ({ b with wraps := w } : Book p.N π) = b₁, ({ b₀ with wraps := w } : Book p.N π.bare) = b₂ at h₁ ⊢
      rcases o with _ | links <;> dsimp only
      · rw [lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind, law2_bind, law2_own F (calm_sharing ..) h.books h.core, hu, PMF.pure_bind, law2_bind]
        erw [follow_stays F h₁ A₁]
        rw [PMF.pure_bind, if_neg fun q => by cases q.2]
        exact alike_pure fun _ => ⟨rfl, h₁⟩
      obtain ⟨a, ha, hR, hv⟩ := hand_alike (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) (enc₀ := enc₀) (b := b₁) (b₀ := b₂) A.twins
        A₁.joined.batch A₁.script rfl rfl (fun l => (ho links rfl l).1) fun l k => (slice v l).getD k 0
      have h₂ := h₁.rebook (h₁.books.more (l₀ := (j, enc₀ (.gift (.reshare old R m, M₀) W a)) :: b₂.signed) fun _ => List.mem_cons_of_mem _)
      erw [lawR_then, hR]
      rw [PMF.pure_bind, lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind, law2_bind,
        law2_own F (calm_sharing ..) h.books h.core, hu, PMF.pure_bind, law2_bind,
        law2_follow (r := u.2) F (by exact h₂.books) rfl (List.getElem?_set_self hn) rfl rfl, PMF.pure_bind, if_pos ⟨trivial, rfl⟩,
        law1_step (o := false) ?calm, hv, bind_map_left, law1_step (o := false) (calm_hash _)]
      case calm => exact .each fun _ => .elim (.pure _) fun _ => .map _ calm_ask
      simp only [ev_hash, tail, Script.push, List.getElem?_concat_length, none_after, Option.elim_none]
      by_cases nb₂ : (u.2.next z.public mat Γ H E g (.hash (.next V.V .told))).2.bad
      · exact bad_alike F nb₂ _ _
      have A₂ := A₁.mono (next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps u.2 (.hash (.next V.V .told))) rfl
      have h₃ := (h₂.told F A₁ (hw nb) nb₂).mark (a := (.reshare old R m, M₀)) A₂.twins.duty A₂.joined.batch A₂.script True 0
      refine gifts_signed F ?_ A.twins.honest A₂.joined.batch A₂.script A₂.twins.duty.task rfl (A.twins.duty.next _ _ _ rfl).1
        (fun l => ha l ▸ ho links rfl l) List.mem_cons_self A₂.twins.nonce
      simp only [hj, true_and, ite_not] at h₃ ⊢
      split_ifs at h₃ ⊢ <;> exact h₃
    have hm' : (∃ c R m, duty.job = .keygen c ∧ job' = .keygen R m) ∨ ∃ name w k a m, duty.job = .sign name w k ∧ job' = .sign a w k m := by
      rcases e : duty.job with _ | _ | _ <;> rw [show Proc.duty _ = duty from rfl, e] at hm
      exacts [.inl (hm.elim fun _ ⟨_, q⟩ => ⟨_, _, _, rfl, q⟩), .inr (hm.elim fun _ ⟨_, _, q⟩ => ⟨_, _, _, _, _, rfl, q⟩), absurd ⟨_, _, e⟩ hj]
    have hR := congrArg (lawR g z · b₀) hd
    specialize L v; specialize hw v; specialize h' v
    have L₂ := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps (ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r).2
      (.hash (.next V.V .told))
    have A₂ := A.mono (L.trans L₂) rfl
    have last := fun nb => ((h' fun q => nb (L₂.bad q)).told F (A.mono L rfl) (hw fun q => nb (L₂.bad q)) nb).mark (a := (job', M₀))
      A₂.twins.duty A₂.joined.batch A₂.script (l = true) 0
    obtain ⟨_, _, _, e, rfl⟩ | ⟨_, _, _, _, _, e, rfl⟩ := hm'
    all_goals
      simp only [e] at hR last ⊢
      simp only [Bool.false_eq_true, if_false, pure_bind] at hR
      rw [law2_moved hR, law2_bind, law2_own F (calm_sharing ..) h.books h.core, PMF.pure_bind, law2_bind,
        law2_follow (r := (ev mat Γ H E g z b (sharing l k₀ B.sid V.V v) r).2) F (by exact h.books) rfl
          (by split_ifs <;> exact List.getElem?_set_self hn) rfl rfl, PMF.pure_bind, apply_ite Records.State.disk, ite_self,
        law1_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => .pure _)]
      simp only [ev_bind, ev_map, ev_hash, ev_pure, tail, Script.push, List.getElem?_concat_length, none_after, Option.elim_none]
      rw [if_neg (c := _ ∧ Option.isSome _ = true) fun q => by cases q.2]
      exact alike_pure fun nb => ⟨rfl, last nb⟩
  all_goals
    dsimp only at hd ⊢
    rw [law2_moved (o := {}) (t' := t) (b₁ := b₀) (by rw [hd]; rfl), law2_bind, law2_own F (calm_sharing ..) h.books h.core, PMF.pure_bind,
      law2_bind, law2_follow (n := n) (r := (ev mat Γ H E g z b (sharing l k₀ B.sid V.V []) r).2) F (by exact h.books) rfl A.hy rfl rfl, none_after,
      PMF.pure_bind, if_neg (c := _ ∧ Option.isSome _ = true) fun q => by cases q.2]
    exact alike_pure fun nb => ⟨rfl, h' [] nb⟩
theorem mirrors_take (F : Fine Γ z z' enc enc₀) (n P τ) : Mirrors mat Γ H E g z z' enc enc₀ (.take n P τ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ duty = fduty ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.1.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.symm, A.twins.face.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Records.Move.proc mv = n) h₁ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁
  have hp := A.place
  have hc : job'.com = duty.who.com := A.twins.com
  simp only [step, running, Move.proc]
  have sh := A.shape
  generalize opens _ _ = k₀ at sh ⊢
  refine public_bind F h (.each fun _ => calm_sharing ..) fun e r' d' ee nb L h' hf => ?_
  have A' := A.mono L hf
  have hw := ev_each_post (mat := mat) (g := g) (z := z) b F.keeps
    (f := fun i : Party p => sharing _ k₀ B.sid V.V (P.map fun c : Poly p => duty.who.com.at c i))
    (I := fun r => r.1.batch B.sid = some (job', M₀) ∧ r.1.script V.V = some ((job', M₀), W))
    (P := fun i e r => r.1.get e = some (.claim (job', M₀) (.shares W (P.map fun c : Poly p => duty.who.com.at c i))))
    (fun _ _ q L => ⟨L.grows.batch q.1, L.grows.script q.2⟩) (fun _ _ _ _ q L => L.grows.get _ _ q)
    (fun i r hr q nb => ev_sharing F hr q.1 q.2 sh _ nb) h.good ⟨A.joined.batch, A.script⟩ (by rw [ee]; exact nb)
  rw [ee] at hw
  dsimp only at hw
  clear ee h A L nb sh
  replace hd := hd (.take n P (passed z enc b duty.who e τ)) rfl trivial
  simp only [Records.step, hp, hc, Records.Move.proc] at hd
  rw [law2_bind, law2_own F (calm_proofs ..) h'.books h'.core, ev_proofs, PMF.pure_bind, h'.same]
  generalize hpl : place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case «show» v note k =>
    dsimp only at hd ⊢
    rw [law1_step (o := false) (calm_valid ..), ev_valid F h'.books A'.twins A'.joined hw]
    have hR := congrArg (lawR g z · b₀) hd
    have hs : e j ∈ said ↔ Claim.shares W (P.map (duty.who.com.at · j)) ∈ said' := said_iff h'.good.wf A'.joined (hw j)
    simp only [lawR_calm (o := false) ((calm_validR ..).bind fun _ => Calm.pure _), evR_bind, evR_pure, ← hs] at hR
    dsimp only
    split_ifs at hR ⊢
    swap
    · exact stays F h' A' _ hR
    rcases hk : k (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho, tt, s1'⟩ | _ <;> simp only [hk] at hR ⊢
    case store =>
      obtain ⟨cs, hj⟩ : ∃ c, duty.job = .keygen c := store_keygen (congrArg Prod.fst hpl) hk
      obtain ⟨R, m, rfl⟩ : ∃ R m, job' = .keygen R m := by have := A'.twins.duty.job; rw [hj] at this; exact this.elim fun _ ⟨_, q⟩ => ⟨_, _, q⟩
      rw [law1_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => (calm_hash _).bind fun _ => (calm_hash _).bind fun _ => .pure _),
        law2_moved hR, law2_bind,
        law2_follow F h'.books h'.core (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A'.hy).1) rfl rfl, PMF.pure_bind]
      simp only [ev_bind, ev_map, ev_hash, ev_pure, tail, Script.push, List.getElem?_concat_length, List.filter_append, List.map_append,
        List.filter_cons, decide_true, if_true, List.filter_nil, List.map_cons, List.map_nil, Option.elim_some, Records.Job.rows, Nat.unpair_pair]
      refine alike_pure fun nb₃ => ⟨rfl, ?_⟩
      generalize he : Event.shown (p := p) (P.map (· 0)) = ε at *
      have nx := fun r x => next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r x
      have L₁ := nx r' (.hash (.next V.V ε))
      have L₂ := nx (r'.next z.public mat Γ H E g (.hash (.next V.V ε))) (.hash (.key rho tt))
      have L₃ := nx ((r'.next z.public mat Γ H E g (.hash (.next V.V ε))).next z.public mat Γ H E g (.hash (.key rho tt)))
        (.hash (.name B.sid (g.2 (.hash (.next V.V ε))) (g.2 (.hash (.key rho tt)))))
      have nb₂ := fun q => nb₃ (L₃.bad q)
      have nb₁ := fun q => nb₂ (L₂.bad q)
      have h₁ := h'.hash F _ nb₁
      have h₂ := h₁.hash F _ nb₂
      have h₃ := h₂.hash F _ nb₃
      have L' := L₁.trans (L₂.trans L₃)
      have e₁ := get_next h₃.good (L'.grows.script A'.script) ((hash_logged F h'.good _ nb₁).mono (L₂.trans L₃))
      have e₂ := get_name h₃.good (L'.grows.batch A'.joined.batch) rfl e₁ (get_key h₃.good ((hash_logged F h₁.good _ nb₂).mono L₃))
        (hash_logged F h₂.good _ nb₃)
      have h₄ := h₃.set ((A'.twins.mono L').push A'.batch (A'.joined.mono L'.grows) rfl rfl e₁ (by subst he; simp)) A'.share
      obtain ⟨-, m₂, m₃, m₄, -, m₆⟩ := A'.twins.member
      exact h₄.store (a := (⟨_, _, _, _, _, _, _, _, _⟩, _)) (a₀ := (_, _, _)) ⟨rfl, e₂, rfl, rfl, A'.twins.duty.who.mono L'.grows, e₂,
        by rw [← hc]; rfl, A'.twins.honest, m₂, m₃, m₆, m₄, A'.twins.seated⟩
    all_goals
      rw [bind_map_left, law1_step (o := false) (calm_hash _)]
      exact goes F h' A' _ (.inl rfl) (by simp) hR
  all_goals exact stays F h' A' _ (by rw [hd]; rfl)
end Gyre.Records.Typed
