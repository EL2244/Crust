import MoulinCores.Witness.Engine.Honest.Start
import MoulinCores.Witness.Engine.Honest.Plan

/-! # After the message, signers on their own points sign as on the ideal steps -/
noncomputable section
namespace MoulinCores.Run.Honest.Late
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Witness.Run Wire.Outer Wire.Relay SeedEngine
open MoulinCores.Honest (second hon)

/-- On points that fit named points and values, a signer sends the message of `Wire/Game`. -/
theorem ownSend_eq {p : Profile} {R : Rings p} (C C' : Finset p.Party) (σ : Wire.Setting R) (o : R.Values) (y j l) :
    ownSend C C' σ (σ.holds.zip o (R.pointOf C' j)) y j l = send C C' σ o y j l := by
  have : ∀ sχ O, ownTerm C' σ (σ.holds.zip o (R.pointOf C' j)) y sχ j l O = term C' σ o y sχ j l O := fun _ _ => by cases l <;> rfl
  simp only [ownSend, send, this]

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew) (N : Counts) (H : Bytes → Out)
  (T : (z : Wire.Table F.rings) → z.Val) (hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z) (key : Key)
/-- The memory of the signers and the state of the functionality. -/
abbrev Both (F : Frame p) (C' : Sets p.Party p.f) := F.Home ∅ C' × (F.setting ∅ C').Func
/-- A move after the message in the game on runs. -/
def onHome (x : Bytes ⊕ Move F.rings) (s : Both F C') : PMF (Two (fun _ => Out) Move.Reply x × Both F C') := lawWith (step X N H T hash key) (late x) s
/-- The hash, and refusals. -/
def refusing : (z : Bytes ⊕ Ask p) → Two (fun _ => Out) Ask.Reply z | .inl z => H z | .inr z => z.refuse

theorem law_plain {Z α σ : Type} {Y : Z → Type} (h : (z : (F.setting ∅ C').Both) → σ → PMF (Setting.Both.Ans _ z × σ))
    (k : (z : Z) → F.Code (F.setting ∅ C').Both (Setting.Both.Ans _) (Y z)) (G : (z : Z) → Y z) (e : ∀ z, plain H T (k z) = pure (G z))
    (m : Prog Z Y α) (f : σ) : lawWith h (plain H T (m.via k)) f = (fixed G m).map (·, f) := by
  induction m with
  | ret a => exact (PMF.pure_map (·, f) a).symm
  | draw l m ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z m ih =>
    have : plain H T ((Prog.ask z m).via k) = plain H T (k z) >>= fun r => plain H T ((m r).via k) := via_bind ..
    rw [this, e]; exact ih _
theorem onHome_hash (z s) : onHome X N H T hash key (.inl z) s = .pure (H z, s) := by
  rw [onHome, late, Honest.ask, lawWith_call]; exact PMF.pure_map ..
theorem onHome_look (z s) (hz : s.1.desk.Answers z) : onHome X N H T hash key (.inr (.hash z)) s = .pure (some (T (.hash z)), s) := by
  rw [onHome, late, Honest.ask, lawWith_call]
  simp only [step, under, Frame.turn, if_pos hz]
  exact PMF.pure_map ..
/-- The message of a step. -/
def reply (s : F.Home ∅ C') (W : Desk F.rings) : Option ((p.Party × Label) × MoulinCores.Request p) → PMF (Option (Message F.rings))
  | some ((j, l), r) => (fixed (oracles H T) (ownSend ∅ C'.1 { W.setting r l with holds := s.slots r l.attempt l.kit, lead := s.lead j l.attempt }
      (s.points key j l.attempt (r.nonce l.attempt.2) l.kit) (s.noise l.attempt j) j l)).map fun m => some ⟨l, m⟩
  | none => .pure none
theorem onHome_call {x : MoulinCores.Call p} (named marks) (s : F.Home ∅ C') (f) (hx : Frame.Late x ∧ s.desk.Admits N x) {r B}
    (e : fixed (refusing H) (Book.step ∅ N x s.desk.book) = .pure (r, B)) :
    onHome X N H T hash key (.inr (.call x named marks)) (s, f) = let W := s.desk.note (fun _ => default) marks B x r
      (reply H T key s W.1 (target B W.2)).map fun m => ((r, m), { s with desk := W.1 }, f) := by
  rw [onHome, late, Honest.ask, lawWith_call]
  simp only [step, under, Frame.turn, if_pos hx]
  rw [show ∀ {α β} (m : F.Code _ _ α) (g : α → F.Code _ _ β), plain H T (m >>= g) = plain H T m >>= fun a => plain H T (g a) from fun _ _ => via_bind ..,
    lawWith_seq, law_plain H T _ _ (refusing H) (fun z => by cases z <;> rfl), e, PMF.pure_map, PMF.pure_bind]
  change PMF.map _ (lawWith _ (plain H T (match target B (s.desk.note (fun _ => default) marks B x r).2 with
    | some ((j, l), req) => _ | none => _)) f) = _
  rcases target B (s.desk.note (fun _ => default) marks B x r).2 with _ | ⟨⟨j, l⟩, req⟩
  · rw [reply, PMF.pure_map]; exact PMF.pure_map ..
  · simp only [reply]
    rw [show ∀ {α β} (m : F.Code _ _ α) (g : α → F.Code _ _ β), plain H T (m >>= g) = plain H T m >>= fun a => plain H T (g a) from fun _ _ => via_bind ..,
      lawWith_seq, law_plain H T _ _ (oracles H T) (fun z => by cases z <;> rfl), PMF.bind_map, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun _ => PMF.pure_map ..)

/-- What ties the memory of the signers to a state of the game on messages. -/
structure Twin (V : Vault p) (lead : High) (s : F.Home ∅ C') (t : State (R := F.rings)) : Prop where
  vault : t.2.1 = V
  near : Near c key.pub s.desk.book t.1.book
  marks : s.desk.marks = t.1.marks ∧ s.desk.tested = t.1.tested
  named : t.1.named = (fun _ => some fun _ => places F) ∧ t.1.lead = update (0 : Name → High) (2, 0) lead
  own : s.named = default
  points : ∀ j ∈ p.signers c, s.lead j (2, 0) = lead ∧ s.points key j (2, 0) (1, 0) (0, 0) =
    (places F).zip (values key ({ lead := update 0 (2, 0) lead } : Desk F.rings) V (2, 0) (0, 0))
      (F.rings.pointOf C'.1 j) ∧ t.2.2 (2, 0) j = s.noise (2, 0) j

variable {X c N H T hash key} {V : Vault p} {lead : High}
theorem Gives.fixed {x B r B₁} (h : Gives (p := p) H N x B r B₁) : fixed (refusing H) (Book.step ∅ N (.act 2 x) B) = .pure (r, B₁) := by
  exact (fixed_eq_lawWith ..).trans ((congrArg _ (h _ _ () ⟨fun _ => rfl, fun _ _ => rfl⟩)).trans (PMF.pure_map ..))
theorem Gives.half {x B r B₁} (h : Gives (p := p) H N x B r B₁) (V) :
    lawWith (withG H (half key)) (Book.step ∅ N (.act 2 x) B) V = .pure ((r, B₁), V) :=
  h _ _ V ⟨fun _ => rfl, fun z hz => if_neg (by simp [hz])⟩
theorem Twin.step {s : F.Home ∅ C'} {f t j} (h : Twin c key V lead s t) (hj : j ∈ p.signers c) (x : Five p) (named marks) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin c key V lead r.2.1 r'.2) (onHome X N H T hash key (.inr (.call (.act 2 (x.act j)) named marks)) (s, f))
      (onWire H T C'.1 N key (.inr (.call (.act 2 (x.act j)) named marks)) t) := by
  obtain ⟨W, V', y⟩ := t
  obtain rfl : V' = V := h.vault
  have ad : s.desk.Admits N (.act 2 (x.act j)) ↔ W.Admits N (.act 2 (x.act j)) := by
    cases x <;> simp only [Five.act, Desk.Admits, h.marks.2]
  have late : Frame.Late (.act 2 (x.act j)) := by cases x <;> trivial
  by_cases a : W.Admits N (.act 2 (x.act j))
  swap
  · have e₁ : onHome X N H T hash key (.inr (.call (.act 2 (x.act j)) named marks)) (s, f) = .pure ((none, none), s, f) := by
      rw [onHome, Honest.late, Honest.ask, lawWith_call]
      simp only [Honest.step, under, Frame.turn, if_neg (mt (fun x => ad.1 (And.right x)) a)]
      exact PMF.pure_map ..
    rw [e₁, onWire, moves, move_call, if_neg a]
    exact .pure ⟨rfl, h⟩
  obtain ⟨r, B, B', g, g', near⟩ := h.near.step (H := H) (N := N) hj x
  rw [onHome_call X N H T hash key named marks s f ⟨late, ad.2 a⟩ g.fixed, onWire_call _ _ _ _ _ _ _ a, g'.half, PMF.pure_map]
  obtain ⟨pl, pp, py⟩ := h.points j hj
  have n₁ : W.named = fun _ => some fun _ => places F := h.named.1
  have n₂ : W.lead = update (0 : Name → High) (2, 0) lead := h.named.2
  obtain ⟨⟨q, q₁, q₂, q₃, q₄⟩, -⟩ := near.shaped.1
  obtain ⟨⟨q', q₁', q₂', q₃', -⟩, -⟩ := near.shaped.2
  let W₁ := s.desk.note (fun _ => default) marks B (.act 2 (x.act j)) r
  let W₂ := W.note named marks B' (.act 2 (x.act j)) r
  have both : W₁.1.book = B ∧ W₂.1.book = B' ∧ W₁.1.marks = W₂.1.marks ∧ W₁.1.tested = W₂.1.tested ∧ W₂.1.named = W.named ∧ W₂.1.lead = W.lead ∧
      W₁.2 = W₂.2 ∧ ∀ i l, W₁.2 = some (i, l) → i = j ∧ l.attempt = (2, 0) ∧ l.kit = (0, 0) := by
    obtain ⟨m₁, m₂⟩ := h.marks
    cases x <;> rcases r with _ | r <;> simp only [W₁, W₂, Five.act, Desk.note]
    case top.some => exact ⟨trivial, trivial, m₁, m₂, trivial, trivial, trivial, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
    case opens.some =>
      refine ⟨trivial, trivial, m₁, m₂, trivial, trivial, by rw [(near.phase j hj).1], fun i l e => ?_⟩
      split at e
      · next n v ph => cases e; exact ⟨rfl, rfl, (near.phase j hj).2 _ _ ph⟩
      · cases e
    case release.some =>
      refine ⟨trivial, trivial, by rw [m₁, near.releases.1], by rw [m₂], trivial, trivial, by rw [near.releases.1], ?_⟩
      rintro _ _ ⟨⟩
      refine ⟨rfl, rfl, ?_⟩
      cases e : B.releases (2, 0) j with
      | none => rfl
      | some v => exact near.releases.2 j v e
    all_goals exact ⟨trivial, trivial, m₁, m₂, trivial, trivial, trivial, nofun⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := both
  have ny : noiseAfter V' V' y (.act 2 (x.act j)) = y := by cases x <;> rfl
  have tw : Twin c key V' lead { s with desk := W₁.1 } (W₂.1, V', y) :=
    ⟨rfl, by rw [show _ = B from b₁, show _ = B' from b₂]; exact near, ⟨b₃, b₄⟩, ⟨b₅.trans h.named.1, b₆.trans h.named.2⟩, h.own, h.points⟩
  have msg : reply H T key s W₁.1 (target B W₁.2) = .pure (outcome T C'.1 key (W₂.1, V', y) (target B' W₂.2)) := by
    rw [← b₇]
    rcases e : W₁.2 with _ | ⟨i, l⟩
    · rfl
    obtain ⟨rfl, at', kt⟩ := b₈ i l e
    have t₁ : target B (some (i, l)) = some ((i, l), q) := by simp [target, at', q₁]
    have t₂ : target B' (some (i, l)) = some ((i, l), q') := by simp [target, at', q₁']
    have sl : s.slots q l.attempt l.kit = places F := by
      simp only [Frame.Home.slots, at', kt, h.own, Request.blockAt, q₄]; rfl
    have σ : ({ W₁.1.setting q l with holds := s.slots q l.attempt l.kit, lead := s.lead i l.attempt } : Wire.Setting F.rings) =
        W₂.1.setting q' l := by
      rw [sl]
      simp only [Desk.setting, Desk.holds, b₃, b₅, b₆, n₁, n₂, at', pl, q₂, q₂', update_self]; rfl
    have hd : (W₂.1.setting q' l).holds = places F := (congrArg Wire.Setting.holds σ.symm).trans sl
    have va : values key W₂.1 V' l.attempt l.kit = values key ({ lead := update 0 (2, 0) lead } : Desk F.rings) V' (2, 0) (0, 0) := by
      simp only [values, b₆, n₂, at', kt]
    have pt : s.points key i l.attempt (q.nonce l.attempt.2) l.kit =
        (W₂.1.setting q' l).holds.zip (values key W₂.1 V' l.attempt l.kit) (F.rings.pointOf C'.1 i) := by
      rw [hd, va, at', kt, show q.nonce (2, 0).2 = (1, 0) from q₃]; exact pp
    have := fixed_send T ∅ C'.1 (jobOf key W₂.1 V' y q' l) H i l
    rw [send_job] at this
    rw [t₁, t₂, reply, outcome, σ, pt,
      ownSend_eq, show s.noise l.attempt i = y l.attempt i from by rw [at']; exact py.symm]
    exact (congrArg _ this).trans (PMF.pure_map ..)
  simp only [ny]
  rw [show reply H T key s _ _ = _ from msg, PMF.pure_map]
  exact .pure ⟨rfl, tw⟩

/-- The clerk beside any host of the moves. -/
theorem clerk_call {τ : Type} (h : (x : Bytes ⊕ Move F.rings) → τ → PMF (Two (fun _ => Out) Move.Reply x × τ)) (named marks) {x : MoulinCores.Call p}
    (hx : ¬ Asks x) (L : Tally F.rings) (t) : under h (clerk c named marks) (.inr x) (L, t) =
      (h (.inr (.call x named marks)) t).map fun o => ((L.read c x o.1).1, (L.read c x o.1).2, o.2) := by
  have : clerk c named marks (.inr x) L = L.read c x <$> play (.inr (.call x named marks)) := by
    cases x with
    | act n y => cases y <;> first | rfl | exact (hx trivial).elim
    | _ => rfl
  simp only [under, this, lawWith_map, play, lawWith_call, PMF.map_comp]; rfl
theorem clerk_ask (named marks n i) (L : Tally F.rings) (s) : under (onHome X N H T hash key) (clerk c named marks) (.inr (.act n (.ask i))) (L, s) =
    .pure (some (some (unlocked (fun z => T (.hash z)) c univ (n, i) (L.last (n, i)) (L.sum (.release (n, i) (L.last (n, i)))))), L, s) := by
  have look (z : Wire.Hash F.rings) (hz : s.1.desk.Answers z) :
      lawWith (onHome X N H T hash key) (play (.inr (.hash z))) s = .pure (some (T (.hash z)), s) := by
    rw [play, lawWith_call, onHome_look X N H T hash key z s hz]
  have wrap (a v j k) : lawWith (onHome X N H T hash key) ((fun o : Option (Fin (p.f + 1) → F.rings.Λ .pass) => o.getD 0) <$>
      play (.inr (.hash (wrapAt a v j k)))) s = .pure (T (.hash (wrapAt a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (wrapAt a v j k) trivial)).trans (PMF.pure_map ..))
  have lock (a v j k) : lawWith (onHome X N H T hash key) ((fun o : Option (Vec 5 Fq) => o.getD 0) <$>
      play (.inr (.hash (.lock a v j k)))) s = .pure (T (.hash (.lock a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (.lock a v j k) trivial)).trans (PMF.pure_map ..))
  simp only [under, clerk, takeOff, lawWith_map, lawWith_seq]
  rw [lawWith_each_pure _ _ _ _ fun _ => wrap .., PMF.pure_bind, lawWith_each_pure _ _ _ _ fun _ => lock .., PMF.pure_bind, lawWith_pure,
    PMF.pure_map, PMF.pure_map]
  rfl
theorem twin_runs {α : Type} {A : Adversary p α} (hA : Only c A) (named marks) (L : Tally F.rings) {s : Both F C'} {t} (h : Twin c key V lead s.1 t) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin c key V lead r.2.2.1 r'.2.2) (lawWith (under (onHome X N H T hash key) (clerk c named marks)) A (L, s))
      (lawWith (onClerk H T C'.1 N key c named marks) A (L, t)) := by
  refine (mirror_only (H := H) (Rel := fun s t => s.1 = t.1 ∧ Twin c key V lead s.2.1 t.2) (fun z s => ?_) (onClerk_hash H T C'.1 N key c named marks)
    (fun x ⟨L, s, f⟩ ⟨L', t⟩ hx ⟨e, h⟩ => ?_) hA ⟨rfl, h⟩).mono fun _ _ ⟨a, _, b⟩ => ⟨a, b⟩
  · simp only [under, clerk, lawWith_map, play, lawWith_call]
    rw [onHome_hash, PMF.pure_map, PMF.pure_map]
  · obtain rfl : L = L' := e
    rcases hx with ⟨j, hj, y, rfl⟩ | hx
    · have no : ¬ Asks (.act 2 (y.act j)) := by cases y <;> exact not_false
      rw [clerk_call _ _ _ no, onClerk_call _ _ _ _ _ _ _ _ no]
      exact .map _ _ ((h.step hj y named marks).mono fun _ _ ⟨a, b⟩ => ⟨by rw [a], by rw [a], b⟩)
    · cases x with
      | act n x =>
        cases x with
        | ask i => rw [clerk_ask, onClerk_ask]; exact .pure ⟨rfl, rfl, h⟩
        | _ => exact hx.elim
      | _ => exact hx.elim
end Late
open Common Common.KeyOnly Classical Late MoulinCores.Honest Wire.Witness.Run Wire.Outer

theorem signsAfter : SignsAfter := by
  intro p F C' X c N H T hash key msg ε s f V lead ok hR t t' _ _ ht h r hr
  obtain ⟨j₀, hj₀⟩ := signers_nonempty ok c
  let v : Choices p := ⟨c, 0, 0, ⟨Pi.single j₀ 1, 0⟩, default⟩
  have S : hon v ∅ = p.signers c := Finset.sdiff_empty
  obtain ⟨B, pr, sg, tied⟩ := exists_start (key := key) (places F) H T v ok hR C'.2 t t' (by rw [S]; exact (Finset.sum_pi_single' ..).trans (if_pos hj₀)) ht
  let V' : Vault p := { V with tries := Function.update V.tries (2, 0) { V.tries (2, 0) with
    plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } }
  have e' : V'.tries (2, 0) = { V.tries (2, 0) with plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } := by
    simp only [V', Function.update_self]
  let y : Name → p.Party → Vec 5 Fq := fun a j => if a = (2, 0) ∧ j ∈ hon v ∅ then s.noise (2, 0) j else 0
  have tie := tied V' y lead (by rw [e']) (by rw [e']; exact h.noise.1) (by rw [e'])
    (by rw [e', S]; exact h.noise.2.trans (Finset.sum_congr rfl fun j hj => (if_pos ⟨rfl, S ▸ hj⟩).symm)) fun _ _ n => if_neg n
  have va : Wire.values key ({ lead := Function.update 0 (2, 0) lead } : Wire.Desk F.rings) V' (2, 0) (0, 0) =
      Wire.values key { lead := Function.update 0 (2, 0) lead } V (2, 0) (0, 0) := by simp only [Wire.values, e']; rfl
  obtain ⟨⟨q₁, -, q₃, q₄, q₅, -⟩, rq, lc⟩ := id pr
  obtain ⟨⟨r₂, a₁, -, a₂, -, a₃, a₄⟩, a₅⟩ := h.requests
  have twin : Twin c key V' lead s (deskOf (places F) B lead, V', y) :=
    ⟨rfl, ⟨⟨h.key', q₁⟩, ⟨⟨⟨r₂, a₁, a₂, a₃, a₄⟩, a₅⟩, ⟨_, by rw [deskOf, rq]; rfl, rfl, rfl, fun _ => rfl⟩, _, by rw [deskOf, rq]; rfl, rfl⟩,
      fun j hj => ⟨(h.held j hj).2.2.2.trans (lc j (S ▸ hj)).2.2.2.symm, fun _ _ e => by rw [(h.held j hj).2.2.2] at e; cases e; rfl⟩,
      fun j hj z hz => by
        rcases hz with rfl | rfl | ⟨b, rfl⟩
        exacts [(h.held j hj).1.trans (lc j (S ▸ hj)).1.symm, (h.held j hj).2.1.trans (lc j (S ▸ hj)).2.1.symm,
          ((h.held j hj).2.2.1 b).trans ((lc j (S ▸ hj)).2.2.1 b).symm],
      by rw [h.quiet.1, deskOf, q₃], by rw [h.quiet.2.1, deskOf, q₄], ⟨by rw [h.quiet.2.2.1, deskOf, q₅], by simp [h.quiet.2.2.1]⟩,
      by rw [deskOf, sg]; exact List.nil_subset _⟩, ⟨h.quiet.2.2.2.1, h.quiet.2.2.2.2.1⟩, ⟨rfl, rfl⟩, h.named,
      fun j hj => ⟨(h.points j hj).1, va ▸ (h.points j hj).2, if_pos ⟨rfl, S ▸ hj⟩⟩⟩
  rw [after, lawWith_via] at hr
  change r ∈ (lawWith (onHome X N H T hash key) _ _).support at hr
  rw [lawWith_map, lawWith_serve, PMF.map_comp] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨μ, m₁, m₂, rel⟩ := twin_runs (X := X) (N := N) (H := H) (T := T) (hash := hash) (only_second key.pub msg) (fun _ => default)
    (Frame.unmarked _) { lead := Function.update 0 (2, 0) lead } (s := (s, f)) twin
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (m₁ ▸ hu :)
  obtain ⟨e₁, tw⟩ := rel x hx
  obtain ⟨w, hw, good, -, sg'⟩ := (mirror (Rel := Rel T C'.1 N key c (2, 0)) (Last := fun s t => t.2.2.1 = s.2 ∧ t.2.1.book.signed = s.1.signed)
    (onSteps_hash H N key) (onClerk_hash H T C'.1 N key c (fun _ => default) (Frame.unmarked _)) (fun _ _ h => ⟨h.1, by rw [h.2.book]⟩)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.step ok hR C'.2 t' hx)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.ask ok hR C'.2 hx) (fine_second (p.signers c) key.pub msg)
    (s := (B, V')) (t := (_, deskOf (places F) B lead, V', y)) ⟨rfl, tie⟩).right (m₂ ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩ :)
  have same : onSteps H N key = MoulinCores.Honest.host (p := p) H key N ∅ := by
    unfold onSteps MoulinCores.Honest.host
    congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
  obtain ⟨-, sig, -, out⟩ := second_ends (v := v) ok (Nat.zero_le _) t' pr.ready V' w (by rw [S, ← same]; exact hw)
  have ch : chal H key msg V' = chal H key msg V := by simp only [chal, e']
  have so : sigOf H key msg V' = sigOf H key msg V := by simp only [sigOf, ch, e']
  refine ⟨tw.near.signed (sg' ▸ sig), fun pass => ?_⟩
  have := out (by simpa only [Pass, ch, so, Vault.low, Vault.masked, e'] using pass)
  exact e₁.trans ((good (this ▸ nofun)).trans (this.trans (congrArg some so)))

end MoulinCores.Run.Honest
