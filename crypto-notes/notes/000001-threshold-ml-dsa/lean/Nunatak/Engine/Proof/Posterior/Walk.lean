import Nunatak.Engine.Proof.Posterior.Exchange
import Nunatak.Engine.Proof.Posterior.Pieces
/-! # The book follows the engine along each step

Each step of the engine over the box, from a good state whose book follows it, ends on live results in a state whose book
follows it. So on live runs every question to the box is in order. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Engine.Laws Nunatak.Engine.Toward Inputs
open Nunatak.Protocol hiding leaves_bind leaves_pure leaves_map leaves_mono
open Nunatak.Engine.Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}
attribute [local instance] sidEq

theorem store_self {inst : DecidableEq Sid} (G : Store F M) (sd : Sid) (v) : @update _ _ inst G sd v sd = v := update_self ..
theorem store_ne {inst : DecidableEq Sid} (G : Store F M) {s sd : Sid} (h : s ≠ sd) (v) : @update _ _ inst G sd v s = G s :=
  update_of_ne h ..

theorem both_of_none {c : Corruption} {roles : Roles} (h : (if c.active then signerOf c roles else none) = none) :
    BothHonest c roles := by
  constructor <;> rintro ⟨ha, e⟩ <;> simp [ha, signerOf, e] at h

section Close
variable {Q : Type} {R : Q → Type} {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey}
  {piece : Party → ModPair} {A : Mat} (Θ : SeedTable F M) {z : RState F M} {G : Store F M} {b : Book F M}
theorem Link.keepAt {pst} (L : Link c Fpr keys piece A z pst G b) (r : Run F M) (hb : BothHonest c r.plan.roles) (sd g) :
    Link c Fpr keys piece A (z.keepAt r sd g) pst G b := by
  refine ⟨L.live, L.views, L.stored, L.runs, L.sent, L.outs, L.settled, L.index, fun e he hb' => ?_, L.gOld, L.olds⟩
  rcases List.mem_append.1 he with he | he
  · exact L.kept e he hb'
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    exact absurd hb hb'
theorem closeWith_track {i r rq sd P body out} {st : RunState F M} (hin : TakeIn c z i r rq sd P body out st) (s : EagerState F M)
    (L : Link c Fpr keys piece A (z.setRun i (r.took st)) s.proto G b) (hns : ¬ BothHonest c r.plan.roles → sd ∉ z.settled)
    (hrel : ¬ BothHonest c r.plan.roles → z.Live → st.delivered → ∀ S, G sd = some S →
      ¬ FalseRel ((known Fpr keys piece rq sd (1 - r.me)).firstTables A S.dealt)
        ((known Fpr keys piece rq sd (1 - r.me)).secondTables A r.gOld (halvesOf st true) (halvesOf st false)))
    (g : ℕ → Vec 5 (ZMod 8)) (hg : ¬ BothHonest c r.plan.roles → ∀ V : View F M, V.D.rq = rq → V.m = halvesOf st true →
      ∀ k, g k = View.opened A { V with t := halvesOf st false } (toCap k)) (seen) :
    Track (R := R) A (fun q b' => q.2.1.Live → Link c Fpr keys piece A q.2.1 q.2.2.proto G b')
      (closeWith (settleBox c Fpr keys piece A Θ rq sd) c i r rq sd seen g out st z s) b := by
  have hplan : rq.plan = r.plan := (Run.request_some hin.hrq).1
  have hr : r ∈ z.runs := List.mem_of_getElem? hin.hi
  unfold closeWith
  rcases out with _ | o
  · refine track_pure fun _ => ?_
    dsimp only
    split
    · exact L
    · exact L.congr rfl (fun _ x => x) rfl rfl rfl rfl
  dsimp only
  by_cases hdel : st.delivered
  swap
  · rw [if_neg hdel]; exact track_pure fun _ => L
  rw [if_pos hdel]
  obtain ⟨hdone, hparts⟩ := hin.delivered_ready rfl hdel
  split
  swap
  · next hready =>
    refine track_pure fun _ => L.keepAt _ (by_contra fun hb => hready ⟨hns hb, ⟨r.took st, ?_, hin.hsd, hdone⟩, hparts⟩) ..
    exact List.mem_set (List.getElem?_eq_some_iff.1 hin.hi).1 _
  next hready =>
  unfold settleBox askFields
  rw [bind_assoc]
  split
  · next e =>
    have hb := both_of_none e
    have ok : InOrder A b (.free sd) :=
      L.free_inOrder hin.good rfl (named_run hin.good hin.hi hin.hrq hin.hsd) hb hready.1
    refine track_bind (track_askBox (x := .free sd) (P := fun (ω : Fields M) b' => b' = b.note A (.free sd) ω) fun _ => rfl) ?_
    rintro ω _ rfl
    refine track_pure fun _ => L.joined (b' := b.note A (.free sd) ω) hin.good hin.hi hin.hrq hin.hsd hdone hready.1 g ω ?_ rfl (fun _ _ => rfl) ?_
      (fun h => absurd (hplan ▸ hb) h) _ _
    · rw [note_spoiled]; exact fun h => h.elim L.live fun h => h ok
    · show b.view sd = _
      rw [ok.1]; rfl
  · next j e =>
    have ha : c.active = true := by by_contra h; rw [if_neg h] at e; cases e
    rw [if_pos ha] at e
    have hc := at_of_signerOf c ha e
    have hb : ¬ BothHonest c r.plan.roles := hplan ▸ not_bothHonest hc
    obtain rfl : j = 1 - r.me := at_unique hc (hplan ▸ at_other hb (hin.good.honest r hr).2.1)
    unfold joinOf
    rw [runAt_took hin.good hin.hi hin.hsd hb rfl]
    refine track_bind (track_askBox (x := .join ..) (P := fun (ω : Fields M) b' => b' = b.note A (.join ..) ω) fun _ => rfl) ?_
    rintro ω _ rfl
    refine track_pure fun hl => ?_
    have ok := L.join_inOrder hin.good hin.hi hin.hrq hin.hsd hb (by rw [show st.part = _ from hin.facts.1, hin.hP]; simp) hdel
      hready.1 (hrel hb hl hdel) (z' := (z.setRun i (r.took st)).keepAt (r.took st) sd g) rfl
    refine L.joined hin.good hin.hi hin.hrq hin.hsd hdone hready.1 g ω ?_ rfl
      (fun s hs => ?_) ?_ (fun _ => ?_) _ _
    · rw [note_spoiled]; exact fun h => h.elim L.live fun h => h ok
    · simp only [Book.note, known_sid, update_of_ne hs]
    · simp only [Book.note, known_sid, update_self]; rfl
    · obtain ⟨V, a₁, a₂, a₃, -⟩ := ok
      exact ⟨V, a₁, by rw [a₂]; rfl, a₃, hg hb V (by rw [a₂]; rfl) a₃⟩
end Close

section Quiet
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W (Q ⊕ Question F M) (Two R Question.Reply) σ)
  (ho : ∀ y s, Quiet (h.ora y s))
include ho
theorem quiet_hookRun {α : Type} (p : Ask F M α) (s : σ) : Quiet (h.run p s) :=
  quiet_serve (k := fun y s => h.ora (Sum.inr y) s) (fun y s => ho (Sum.inr y) s) p s
theorem quiet_partAfter (π : Play F M) (A c seed i r rq sd x mac z s) : Quiet (π.partAfter h A c seed i r rq sd x mac z s) := by
  unfold Play.partAfter
  refine quiet_bind (quiet_hookRun h ho _ _) fun q => ?_
  dsimp only
  split
  · refine quiet_bind (quiet_hookRun h ho _ _) fun q => ?_
    split
    · exact quiet_bind (quiet_hookRun h ho _ _) fun _ => quiet_pure _
    · exact quiet_pure _
  · exact quiet_pure _
omit ho
theorem partAfter_still (hs : ∀ {α : Type} (p : Ask F M α) s, Leaves (fun q => q.2 = s) (h.run p s)) (π : Play F M)
    (A c seed i r rq sd x mac z s) : Leaves (fun q => q.2.2 = s) (π.partAfter h A c seed i r rq sd x mac z s) := by
  unfold Play.partAfter
  refine leaves_bind_of (hs _ _) fun q hq => ?_
  dsimp only
  split
  · refine leaves_bind_of (hs _ _) fun q' hq' => ?_
    split
    · exact leaves_bind_of (hs _ _) fun _ hq'' => leaves_pure (hq''.trans (hq'.trans hq))
    · exact leaves_pure (hq'.trans hq)
  · exact leaves_pure hq
end Quiet

section Walk
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s₀ : Pair) (named : Party → ModPair) (keys : Party → PairKey) (Θ : SeedTable F M) (pc : Party → ModPair)
/-- The base of the engine over the box. -/
abbrev baseBox := Ops.honest (hookBox H E Fpr c a s₀ named keys Θ) a.2 c pc
theorem hookBox_ora (y) (s : EagerState F M) : (hookBox H E Fpr c a s₀ named keys Θ).ora y s = (·, s) <$> beyond y := by
  simp only [hookBox, Hook.via, hookStay, Hook.eager, via_map, via_call]
theorem quiet_hookOra (y) (s : EagerState F M) : Quiet ((hookBox H E Fpr c a s₀ named keys Θ).ora y s) := quiet_beyond _
theorem hookBox_still {α : Type} (p : Ask F M α) (s : EagerState F M) :
    Leaves (fun q => q.2 = s) ((hookBox H E Fpr c a s₀ named keys Θ).run p s) := by
  rw [Hook.run_still _ (fun y => beyond (Sum.inr y)) fun y s => hookBox_ora H E Fpr c a s₀ named keys Θ _ s]
  exact leaves_map _ (leaves_true (fun _ => rfl) _)
omit [EarlyRule] in
theorem fetch_proto (rq : Request) (sd : Sid) (s : EagerState F M) : (s.fetch c Θ rq sd).proto = s.proto := by
  have e (p o sd) (s : EagerState F M) : (s.noteAt c Θ p o sd).proto = s.proto := by
    unfold EagerState.noteAt EagerState.note
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  simp only [EagerState.fetch, e]
theorem track_seeds {β : Type} {P : β → Book F M → Prop} {b : Book F M} (rq : Request) (sd : Sid) (z : RState F M)
    (s : EagerState F M) {f : _ → Prog (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) β}
    (hf : ∀ z' s', z.Frame z' → s'.proto = s.proto →
      Track a.2 P (f (fetched c Fpr keys (fun n => (Θ n).stay) rq sd, z', s')) b) :
    Track a.2 P ((hookBox H E Fpr c a s₀ named keys Θ).seedsZ c rq sd z s >>= f) b := by
  have e := Hook.seedsZ_table (hookBox H E Fpr c a s₀ named keys Θ) (Θ := fun n => (Θ n).stay) (fun _ _ _ _ => rfl)
    (fun _ => rfl) rq sd z s
  have fr := seedsZ_frame (hookBox H E Fpr c a s₀ named keys Θ) c rq sd z s
  rw [e] at fr ⊢
  exact hf _ _ fr (fetch_proto ..)
theorem track_sid {β : Type} {P : β → Book F M → Prop} {b : Book F M} (y) (s : EagerState F M)
    {f : _ → Prog (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) β} (hf : ∀ r, Track a.2 P (f (r, s)) b) :
    Track a.2 P ((hookBox H E Fpr c a s₀ named keys Θ).ora y s >>= f) b := by
  refine track_bind_quiet (G := fun q => q.2 = s) (quiet_hookOra H E Fpr c a s₀ named keys Θ y s) ?_ ?_
  · rw [hookBox_ora]; exact leaves_map _ (leaves_true (fun _ => rfl) _)
  · rintro ⟨r, _⟩ rfl; exact hf r
theorem asks_plugBox {r : Run F M} {rq : Request} {sd : Sid} (seed) (hc : c.At rq.plan.roles (roleOf (1 - r.me))) :
    Asks (plugBox H E Fpr c a s₀ named keys Θ) (Run.inputs F M a.2 r rq sd seed)
      (known Fpr keys (truePiece c s₀ named) rq sd (1 - r.me)) :=
  ⟨fun _ _ _ => if_pos hc, rfl, fun _ => quiet_beyond _, fun _ _ _ _ => quiet_beyond _⟩

theorem dealFirst_track (hpc : ∀ p, p ≠ c.party → pc p = truePiece c s₀ named p) (rq : Request) (sd : Sid) (seed) (b : Book F M) :
    Track a.2 (fun S b' => (BothHonest c rq.plan.roles ∧ b' = b) ∨ ∃ i y, c.At rq.plan.roles (roleOf i) ∧
      b' = b.note a.2 (.first (known Fpr keys (truePiece c s₀ named) rq sd i)) y ∧ S.dealt = y.2)
      ((plugBox H E Fpr c a s₀ named keys Θ).dealFirst a.2 c pc rq sd seed) b := by
  have qr {α : Type} (p : Ask F M α) : Quiet ((plugBox H E Fpr c a s₀ named keys Θ).run p) := quiet_via (fun _ => quiet_beyond _) p
  have view (i : Signer) (hc : c.At rq.plan.roles (roleOf i)) : Track a.2 (fun vw b' => ∃ y,
      b' = b.note a.2 (.first (known Fpr keys (truePiece c s₀ named) rq sd i)) y ∧ vw.1 = y.2)
      ((plugBox H E Fpr c a s₀ named keys Θ).view rq sd i (keyPieceAt pc rq.plan.roles (pieceOf i))) b := by
    have e : keyPieceAt pc rq.plan.roles (pieceOf i) = keyPieceAt (truePiece c s₀ named) rq.plan.roles (pieceOf i) :=
      hpc _ (lacking_ne (by rw [hidden_of_at hc]; exact pieceOf_ne i))
    show Track _ _ (viewBox ..) _
    unfold viewBox
    rw [if_pos ⟨hc, e⟩]
    exact track_map _ (track_askBox fun y => ⟨y, rfl, rfl⟩)
  unfold Plug.dealFirst
  split
  · next hc =>
    refine track_bind (view 0 hc) ?_
    rintro vw _ ⟨y, rfl, e⟩
    refine track_bind_all (qr _) fun _ => track_bind_all (qr _) fun _ => track_bind_all (qr _) fun _ =>
      track_bind_all (quiet_beyond _) fun _ => track_bind_all (quiet_sample _) fun _ => track_bind_all (quiet_beyond _) fun _ =>
      track_bind_all (quiet_beyond _) fun _ => track_pure (.inr ⟨0, y, hc, rfl, e⟩)
  · split
    · next hc =>
      refine track_bind (view 1 hc) ?_
      rintro vw _ ⟨y, rfl, e⟩
      refine track_bind_all (qr _) fun _ => track_bind_all (qr _) fun _ => track_bind_all (qr _) fun _ =>
        track_bind_all (quiet_beyond _) fun _ => track_bind_all (quiet_sample _) fun _ => track_bind_all (quiet_beyond _) fun _ =>
        track_bind_all (quiet_beyond _) fun _ => track_pure (.inr ⟨1, y, hc, rfl, e⟩)
    · next h₁ h₂ =>
      exact track_bind_all (quiet_sample _) fun _ => track_bind_all (qr _) fun _ => track_bind_all (qr _) fun _ =>
        track_bind_all (qr _) fun _ => track_bind_all (quiet_sample _) fun _ => track_bind_all (quiet_sample _) fun _ =>
        track_bind_all (quiet_beyond _) fun _ => track_bind_all (quiet_beyond _) fun _ => track_pure (.inl ⟨⟨h₁, h₂⟩, rfl⟩)

/-- The view of a run that faces a corrupt signer and whose name is stored. -/
theorem Link.moved {z : RState F M} {pst G b} {piece A} (L : Link c Fpr keys piece A z pst G b) (hz : z.Good c) {i : ℕ}
    {r : Run F M} {rq : Request} {sd : Sid} {S : Stored F M}
    (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd) (hb : ¬ BothHonest c r.plan.roles)
    (hG : G sd = some S) : c.At rq.plan.roles (roleOf (1 - r.me)) ∧ Ordered (openings r.plan) r.st ∧
      Moved b b (known Fpr keys piece rq sd (1 - r.me)) S.dealt r.gOld (halvesOf r.st true) (halvesOf r.st false) := by
  have hr := List.mem_of_getElem? hi
  have hn := named_run hz hi hrq hsd
  have hplan : rq.plan = r.plan := (Run.request_some hrq).1
  have hc : c.At rq.plan.roles (roleOf (1 - r.me)) := hplan ▸ at_other hb (hz.honest r hr).2.1
  obtain ⟨a₁, a₂, -, a₃⟩ := L.runs r hr sd hsd hb
  obtain ⟨rq₁, n₁, hv⟩ := L.stored sd (by simp [hG])
  have := hz.names.one _ n₁ _ hn rfl
  simp only at this; subst this
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 (hv (hplan ▸ hb))
  obtain ⟨rq₂, j, S', n₂, -, hc₂, hD, hS, hh⟩ := L.views sd V hV
  have := hz.names.one _ n₂ _ hn rfl
  simp only at this; subst this
  obtain rfl := at_unique hc₂ hc
  rw [hG] at hS; cases hS
  obtain ⟨b₁, b₂⟩ := a₃ V hV
  exact ⟨hc, ⟨a₁, a₂⟩, L.live, rfl, fun _ _ => rfl, V, hV, hD, hh.symm, b₁, b₁ ▸ b₂⟩
/-- A run that faces a corrupt signer and is not done has not joined. -/
theorem Link.not_settled {z : RState F M} {pst G b} {piece A} (L : Link c Fpr keys piece A z pst G b) (hz : z.Good c)
    {r : Run F M} {sd : Sid}
    (hr : r ∈ z.runs) (hsd : r.sid = some sd) (hb : ¬ BothHonest c r.plan.roles) (hd : r.done = false) : sd ∉ z.settled := by
  intro h
  obtain ⟨y, hy, hs, hd'⟩ := L.settled sd h
  rw [run_unique hz hr hy hsd hs hb, hd] at hd'
  cases hd'
/-- The run changed as its exchange and the view of its name did. -/
theorem Link.exchanged {z : RState F M} {pst G b b'} {piece A} (L : Link c Fpr keys piece A z pst G b) (hz : z.Good c)
    {i : ℕ} {r r' : Run F M} {rq : Request} {sd : Sid} {S : Stored F M} (hi : z.runs[i]? = some r) (hsd : r.sid = some sd) (hb : ¬ BothHonest c r.plan.roles) (hG : G sd = some S)
    (hd : r.done = false) (e₁ : r'.sid = r.sid) (e₂ : r'.plan = r.plan) (e₃ : r'.gOld = r.gOld)
    (h₀ : Moved b b (known Fpr keys piece rq sd (1 - r.me)) S.dealt r.gOld (halvesOf r.st true) (halvesOf r.st false))
    (hm : Moved b b' (known Fpr keys piece rq sd (1 - r.me)) S.dealt r.gOld (halvesOf r'.st true) (halvesOf r'.st false))
    (ho : Ordered (openings r.plan) r'.st) : Link c Fpr keys piece A (z.setRun i r') pst G b' := by
  obtain ⟨-, -, -, V₀, c₁, c₂, c₃, -⟩ := h₀
  obtain ⟨a₁, a₂, a₃, V, a₄, a₅, a₆, a₇, a₈⟩ := hm
  rw [known_sid] at a₃ a₄ c₁
  refine L.setRun hz hi hsd e₁ e₂ e₃ (by simp [hd]) a₁ a₂ a₃
    (fun h => absurd ((L.outs sd).1 h) (L.not_settled Fpr c keys hz (List.mem_of_getElem? hi) hsd hb hd)) (fun h => absurd h hb)
    (fun V' h => ?_) (fun _ => by simp [a₄]) fun _ => ⟨e₂ ▸ ho.1, ho.2, fun _ => by simp [hG], fun V' h => ?_⟩
  · rw [a₄] at h; cases h
    exact ⟨V₀, c₁, a₅.trans c₂.symm, a₆.trans c₃.symm⟩
  · rw [a₄] at h; cases h
    exact ⟨a₇, a₇ ▸ e₃ ▸ a₈⟩

variable {H E Fpr c a s₀ named keys Θ pc} {z : RState F M} {s : EagerState F M} {G : Store F M} {b : Book F M}
  (hz : z.Good c) (L : Link c Fpr keys (truePiece c s₀ named) a.2 z s.proto G b)
include hz L
theorem part_track {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} (x mac) (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd)
    (hp : r.st.part = none) : Track a.2 (fun q b' => Link c Fpr keys (truePiece c s₀ named) a.2 q.2.1 q.2.2.1.proto q.2.2.2 b')
      ((opsBox H E Fpr c a s₀ named keys Θ pc).part i r rq sd x mac (z, s, G)) b := by
  refine track_map _ ?_
  split
  · next hb =>
    refine track_seeds H E Fpr c a s₀ named keys Θ rq sd z s fun z₁ s₁ hq hs => ?_
    dsimp only
    refine track_of_quiet (quiet_partAfter _ (quiet_hookOra H E Fpr c a s₀ named keys Θ) _ _ _ _ i r rq sd x mac z₁ s₁)
      (leaves_and (Play.partAfter_leaves _ _ _ _ ((honest_decodes c).pick c r) _ i r rq sd x mac z₁ s₁)
        (partAfter_still _ (hookBox_still H E Fpr c a s₀ named keys Θ) _ _ _ _ i r rq sd x mac z₁ s₁)) ?_
    rintro q ⟨⟨k, r', hf, e⟩, e'⟩
    show Link _ _ _ _ _ q.2.1 q.2.2.proto G b
    rw [e, e', hs]
    have h₁ : r'.sid = r.sid ∧ r'.plan = r.plan ∧ r'.gOld = r.gOld ∧ r'.done = r.done := by
      rcases hf with rfl | ⟨P, gs, l, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
    exact ((L.frame hq).slip _ _).setRun_same ((hq.good hz).slip _ _) (by rw [RState.slip_runs, hq.1]; exact hi) hsd h₁.1 h₁.2.1
      h₁.2.2.1 (h₁.2.2.2 ▸ id) fun h => absurd hb h
  · next hb =>
    unfold stagePart
    refine track_seeds H E Fpr c a s₀ named keys Θ rq sd z s fun z₁ s₁ hq hs => ?_
    refine track_bind_all (quiet_beyond _) fun mac' => ?_
    have hz₁ (k) : (z₁.slip .part k).Good c := (hq.good hz).slip _ _
    have L₁ (k) : Link c Fpr keys (truePiece c s₀ named) a.2 (z₁.slip .part k) s₁.proto G b := hs ▸ (L.frame hq).slip _ _
    have hi₁ (k) : (z₁.slip .part k).runs[i]? = some r := by rw [RState.slip_runs, hq.1]; exact hi
    have fail (k) : Link c Fpr keys (truePiece c s₀ named) a.2
        ((z₁.slip .part k).setRun i { r with st := { r.st with failed := true } }) s₁.proto G b :=
      (L₁ k).setRun_same (hz₁ k) (hi₁ k) hsd rfl rfl rfl id fun hb => by
        obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, rest⟩ := L.runs r (List.mem_of_getElem? hi) sd hsd hb
        exact ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, rest⟩
    have hd := (hz.noPart r (List.mem_of_getElem? hi) hp).2.2
    dsimp only
    split
    · next S hG =>
      obtain ⟨hc, ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, a₇⟩, hm⟩ := L.moved Fpr c keys hz hi hrq hsd hb hG
      have ht (seed) : (Run.inputs F M a.2 r rq sd seed).total = openings r.plan := by rw [← (Run.request_some hrq).1]; rfl
      have ho : Ordered (openings r.plan) { r.st with part := some (S.part r.me) } := ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, a₇⟩
      split_ifs
      · refine track_bind (send_track (asks_plugBox H E Fpr c a s₀ named keys Θ _ hc) S _
          (st := { r.st with part := some (S.part r.me) }) hm (by rw [ht]; exact ho)) fun out b' hb' => track_pure ?_
        refine (L₁ _).exchanged Fpr c keys (hz₁ _) (hi₁ _) hsd hb hG hd rfl rfl rfl hm ?_ (ht _ ▸ hb'.2)
        rw [halves_mine_mine (st := { r.st with part := some (S.part r.me) })]
        exact hb'.1
      · exact track_pure ((L₁ _).exchanged Fpr c keys (hz₁ _) (hi₁ _) hsd hb hG hd rfl rfl rfl hm hm ho)
      · exact track_pure (fail _)
    · exact track_pure (fail _)

theorem take_link {i : ℕ} {r : Run F M} (body : Body F) (hi : z.runs[i]? = some r) (hroute : z.Route c r body) :
    Track a.2 (fun q b' => q.2.1.Live → Link c Fpr keys (truePiece c s₀ named) a.2 q.2.1 q.2.2.1.proto q.2.2.2 b')
      ((opsBox H E Fpr c a s₀ named keys Θ pc).take i r body (z, s, G)) b := by
  refine track_map _ ?_
  split
  · next hb =>
    simp only [Ops.honest, Ops.play]
    split
    · rename_i rq sd P hrq hsd hP
      by_cases hg : ¬ r.st.failed ∧ ¬ r.done
      swap
      · rw [if_neg hg]; exact track_pure fun _ => L
      · rw [if_pos hg]
        refine track_seeds H E Fpr c a s₀ named keys Θ rq sd z s fun z₁ s₁ hq hs => ?_
        dsimp only
        generalize Play.pick _ c r = π
        obtain ⟨k₁, k₂, k₃, seen, g, e⟩ := Play.takeAfter_eq π (hookBox H E Fpr c a s₀ named keys Θ) a.2 c
          (π.view (fetched c Fpr keys (fun n => (Θ n).stay) rq sd)) (fetched c Fpr keys (fun n => (Θ n).stay) rq sd) i r rq sd P
          body z₁ s₁
        rw [e]
        refine track_bind_quiet (quiet_hookRun _ (quiet_hookOra H E Fpr c a s₀ named keys Θ) _ _)
          (leaves_and (leaves_hookRun _ (Play.take_leaves _ _ _ _ _ _ _) s₁) (hookBox_still H E Fpr c a s₀ named keys Θ _ _)) ?_
        rintro ⟨⟨out, st⟩, s₂⟩ ⟨hT, rfl⟩
        have hin := TakeIn.of_frame c hz hq hi hrq hsd hP hg hT hroute (k₁ (out, st)) (k₂ (out, st)) (k₃ (out, st))
        refine closeWith_track Θ hin _ ?_ (fun h => absurd hb h) (fun h => absurd hb h) _ (fun h => absurd hb h) _
        rw [hs]
        exact ((((L.frame hq).slip _ _).slip _ _).slip _ _).setRun_same hin.good hin.hi hsd rfl rfl rfl (by simp [hin.hd])
          fun h => absurd hb h
    · exact track_pure fun _ => L
  · next hb =>
    unfold stageTake
    split
    · rename_i rq sd P hrq hsd hP
      split_ifs with hg
      · refine track_seeds H E Fpr c a s₀ named keys Θ rq sd z s fun z₁ s₁ hq hs => ?_
        dsimp only
        split
        · next S hG =>
          obtain ⟨hc, ho, hm⟩ := L.moved Fpr c keys hz hi hrq hsd hb hG
          have ht (seed) : (Run.inputs F M a.2 r rq sd seed).total = openings r.plan := by rw [← (Run.request_some hrq).1]; rfl
          refine track_bind (track_and_leaves (take_track (asks_plugBox H E Fpr c a s₀ named keys Θ _ hc) S _ hm
            (by rw [ht]; exact ho) body) (Plug.take_leaves _ _ _ _ _ _)) ?_
          rintro ⟨out, st⟩ b' ⟨⟨hm', ho'⟩, hT⟩
          obtain ⟨k, e⟩ := stageClose_eq (plugBox H E Fpr c a s₀ named keys Θ) a.2 c i r body rq sd
            (fetched c Fpr keys (fun n => (Θ n).stay) rq sd) S out st z₁ s₁
          dsimp only
          rw [e]
          have hr₁ : z₁.runs = z.runs := hq.1
          have hd : r.done = false := by simpa using hg.2
          have hin (k') : TakeIn c ((z₁.slip .coin k).slip .signerRel k') i r rq sd P body out st :=
            ⟨((hq.good hz).slip _ _).slip _ _, by simp [hr₁, hi], hrq, hsd, hP, by simpa using hg.1, hd, hT,
              RState.Route.of_runs hroute (by simp [hr₁])⟩
          have hk (K) (hK : K ≠ pieceOf (1 - (1 - r.me))) : fetched c Fpr keys (fun n => (Θ n).stay) rq sd K =
              namedSeeds Fpr keys rq sd K := fetched_named hc.1 (by rw [hidden_of_at hc]; exact hK)
          refine closeWith_track Θ (hin _) _ ?_ (fun _ => ?_) (fun _ hl hdel S' hS' => ?_) _ (fun _ V hV hm k => ?_) _
          · rw [hs]
            exact (((L.frame hq).slip _ _).slip _ _).exchanged Fpr c keys (hin _).good (hin _).hi hsd hb hG hd rfl rfl rfl hm hm'
              (ht _ ▸ ho')
          · simp only [RState.slip_settled, hq.2.2.2.2.1]
            exact L.not_settled Fpr c keys hz (List.mem_of_getElem? hi) hsd hb hd
          · rw [hG] at hS'; cases hS'
            rw [firstTables_known (hk _ (pieceOf_ne _)), secondTables_known (hk _ (two_ne _))]
            exact fun h => (RState.live_of_slip hl).1 ⟨hdel, h⟩
          · rw [opened_known (V := { V with t := halvesOf st false }) hV hm rfl]
        · exact track_pure fun _ => hs ▸ L.frame hq
      · exact track_pure fun _ => L
    · exact track_pure fun _ => L

theorem deal_link (hpc : ∀ p, p ≠ c.party → pc p = truePiece c s₀ named p) (rq : Request) (t₁ t₂) (hok : rq.plan.Ok) :
    Track a.2 (fun q b' => q.2.1.Live → Link c Fpr keys (truePiece c s₀ named) a.2 q.2.1 q.2.2.1.proto q.2.2.2 b')
      ((opsBox H E Fpr c a s₀ named keys Θ pc).deal rq t₁ t₂ (z, s, G)) b := by
  show Track _ _ (stageDeal ..) _
  unfold stageDeal
  refine track_sid H E Fpr c a s₀ named keys Θ _ s fun sd => ?_
  refine track_seeds H E Fpr c a s₀ named keys Θ rq sd _ s fun z₁ s₁ hq hs => ?_
  have L₁ : Link c Fpr keys (truePiece c s₀ named) a.2 z₁ s₁.proto G b := hs ▸ (L.named rq sd).frame hq
  dsimp only
  split_ifs
  · split
    · exact track_pure fun _ => L₁.congr rfl (fun _ x => x) rfl rfl rfl rfl
    · next hG =>
      refine track_bind (dealFirst_track H E Fpr c a s₀ named keys Θ pc hpc ..) fun S b' hb => track_pure fun hl => ?_
      have hl₁ : z₁.Live := hl
      refine (L₁.store (hq.good (hz.named _ _ (hq.live hl₁))) (hq.2.1 ▸ RState.named_names z rq sd) hok hG S ?_ (fun s hs => ?_)
        hb).congr rfl (fun _ x => x) rfl rfl rfl rfl
      · dsimp only; exact store_self ..
      · dsimp only; exact store_ne _ hs _
  · exact track_pure fun _ => L₁

theorem ora_link (y) : Track a.2 (fun q b' => Link c Fpr keys (truePiece c s₀ named) a.2 q.2.1 q.2.2.1.proto q.2.2.2 b')
    ((opsBox H E Fpr c a s₀ named keys Θ pc).ora y (z, s, G)) b := by
  refine track_map _ (track_sid H E Fpr c a s₀ named keys Θ y s fun r => track_pure ?_)
  rcases y with y | q
  · exact L.slip _ _
  · cases q with
    | sid rq => exact (L.named rq r).slip _ _
    | digest salt sd x =>
      exact (L.congr (z' := { z with forgerKeys := z.forgerKeys ++ [salt] }) rfl (fun _ x => x) rfl rfl rfl rfl).slip _ _
    | mac k x => exact (L.congr (z' := { z with forgerKeys := z.forgerKeys ++ [k] }) rfl (fun _ x => x) rfl rfl rfl rfl).slip _ _
    | coin => exact L.slip _ _
    | weights => exact L.slip _ _

/-- **The book follows the engine along each step.** -/
theorem step_link (hpc : ∀ p, p ≠ c.party → pc p = truePiece c s₀ named p) (x : FCall (EW H E) F M) :
    Track a.2 (fun q b' => q.2.1.Live → q.2.1.Good c → Link c Fpr keys (truePiece c s₀ named) a.2 q.2.1 q.2.2.1.proto q.2.2.2 b')
      (engineWith c (opsBox H E Fpr c a s₀ named keys Θ pc) x (z, s, G)) b := by
  have sids {β : Type} {P : β → Book F M → Prop} (rq z') {f : _ → Prog (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) β}
      (hf : ∀ sd, Track a.2 P (f (sd, s, G)) b) : Track a.2 P ((opsBox H E Fpr c a s₀ named keys Θ pc).sid rq (z', s, G) >>= f) b := by
    refine Eq.mpr (congrArg (Track a.2 P · b) (bind_map_left ..)) ?_
    exact track_sid H E Fpr c a s₀ named keys Θ _ s hf
  have seeds {β : Type} {P : β → Book F M → Prop} (rq sd z') {f : _ → Prog (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) β}
      (hf : ∀ seed z₁ s₁, RState.Frame z' z₁ → s₁.proto = s.proto → Track a.2 P (f (seed, z₁, s₁, G)) b) :
      Track a.2 P ((opsBox H E Fpr c a s₀ named keys Θ pc).seeds rq sd (z', s, G) >>= f) b := by
    show Track _ _ ((beside G <$> (hookBox H E Fpr c a s₀ named keys Θ).seedsZ c rq sd z' s) >>= f) b
    rw [bind_map_left]
    refine track_seeds H E Fpr c a s₀ named keys Θ rq sd z' s fun z₁ s₁ h₁ h₂ => ?_
    simp only [beside]
    exact hf _ z₁ s₁ h₁ h₂
  have added {z₁ : RState F M} {pst} (L₁ : Link c Fpr keys (truePiece c s₀ named) a.2 z₁ pst G b) (hr : z₁.runs = z.runs)
      {nr : Run F M} (hg : ({ z₁ with runs := z₁.runs ++ [nr] } : RState F M).Good c) (hp : nr.st.part = none)
      (ht : z.takes nr.party nr.plan) (he : nr.gOld = z₁.gOf nr.party nr.plan) (hk : z₁.kept = z.kept) :
      Link c Fpr keys (truePiece c s₀ named) a.2 { z₁ with runs := z₁.runs ++ [nr] } pst G b := by
    refine L₁.newRun hg (nr := nr) (fun y hy => by simpa using hy) (fun y hy _ => ⟨List.mem_append_left _ hy, fun e => ?_⟩)
      (by simp) rfl rfl rfl rfl hp fun hb => ?_
    · have := hg.own
      simp only [List.map_append, List.map_cons, List.map_nil] at this
      exact (List.nodup_append.1 this).2.2 _ (List.mem_map_of_mem hy) _ (List.mem_singleton_self _) (e ▸ rfl)
    · have e : z₁.gOf nr.party nr.plan = z.gOf nr.party nr.plan := by funext j; unfold RState.gOf; rw [hk]
      rw [he, e]; exact L.takes hz ht hb
  rcases x with y | x
  · exact track_mono (ora_link hz L y) fun _ _ h _ _ => h
  cases x with
  | start plan =>
    show Track _ _ (if _ then _ else _) _
    split_ifs with hg
    · refine track_bind_all (quiet_sample _) fun n => track_pure fun _ hg' => ?_
      exact added ((L.slip .fresh _).congr (z' := (z.slip .fresh _).reads plan) rfl (fun _ x => x) rfl rfl rfl rfl)
        (by simp [RState.reads]) hg' rfl hg.2 rfl (by simp [RState.reads])
    · exact track_pure fun _ _ => L
  | join plan n₁ =>
    show Track _ _ (if _ then _ else _) _
    split_ifs with hg
    · refine track_bind_all (quiet_sample _) fun n => sids _ _ fun sd => seeds _ _ _ fun seed z₁ s₁ hq hs =>
        track_pure fun _ hg' => ?_
      exact added (hs ▸ ((L.slip .fresh _).named _ _).frame hq) (by simp [hq.1]) hg' rfl hg.2 rfl (by simp [hq.2.2.2.1])
    · exact track_pure fun _ _ => L
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs with hg
      · refine sids _ _ fun sd => seeds _ _ _ fun seed z₁ s₁ hq hs => track_pure fun _ hg' => ?_
        have hr₁ : z₁.runs = z.runs := by simp [hq.1]
        have hm := List.mem_of_getElem? hr
        have hsd := hz.otherName r hm hg.2
        have L₁ : Link c Fpr keys (truePiece c s₀ named) a.2 z₁ s₁.proto G b := hs ▸ (L.named _ _).frame hq
        refine L₁.newRun hg' (nr := { r with other := some n₂, sid := some sd }) (fun y hy => List.mem_or_eq_of_mem_set hy)
          (fun y hy hs => ⟨List.mem_set_of_ne' hy (hr₁ ▸ hr) fun e => hs (e ▸ hsd), fun e => ?_⟩)
          (List.mem_set (hr₁ ▸ (List.getElem?_eq_some_iff.1 hr).1) _) rfl rfl rfl rfl (hz.noName r hm hsd).1
          fun hb => ⟨L.gOld r hm hb, L.olds r hm hb⟩
        have : y = r := List.inj_on_of_nodup_map hz.own (hr₁ ▸ hy) hm (e ▸ rfl)
        exact hs (this ▸ hsd)
      · exact track_pure fun _ _ => L
    · exact track_pure fun _ _ => L
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs with hg
    · exact track_mono (deal_link hz L hpc rq t₁ t₂ hg.2) fun _ _ h hl _ => h hl
    · exact track_pure fun _ _ => L
  | part i x mac =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hg
        · exact track_mono (part_track hz L x mac hr hrq hsd hg.1) fun _ _ h _ _ => h
        · exact track_pure fun _ _ => L
      · exact track_pure fun _ _ => L
    · exact track_pure fun _ _ => L
  | body i y =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq hrq
        split_ifs with hc
        · refine track_mono (take_link hz L y hr fun rq' hrq' hn => ?_) fun _ _ h hl _ => h hl
          rw [hrq] at hrq'; cases hrq'; exact absurd hc hn
        · exact track_pure fun _ _ => L
      · exact track_pure fun _ _ => L
    · exact track_pure fun _ _ => L
  | relay i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hc
        · exact track_pure fun _ _ => L
        · split
          · rename_i r' hr'
            split
            · rename_i y hy
              split_ifs with hgs
              · have hp := List.find?_some hr'
                simp only [decide_eq_true_eq] at hp
                exact track_mono (take_link hz L y hr fun _ _ _ =>
                  ⟨r', List.mem_of_find?_eq_some hr', hp.1, hp.2.trans hsd.symm, hy⟩) fun _ _ h hl _ => h hl
              · exact track_pure fun _ _ => L.failRun hz hr (by simp [hsd])
            · exact track_pure fun _ _ => L
          · exact track_pure fun _ _ => L
      · exact track_pure fun _ _ => L
    · exact track_pure fun _ _ => L
  | sign x =>
    have key (x : Protocol.Ask M) (hx : ∀ b X, x ≠ .nonce b X) : Track a.2 (fun q b' =>
        Link c Fpr keys (truePiece c s₀ named) a.2 z q.2.1.proto q.2.2 b') ((opsBox H E Fpr c a s₀ named keys Θ pc).sign x (z, s, G)) b := by
      have e : Leaves (fun q => Protocol.SamePieces s.proto q.2.proto)
          ((hookStay H E Fpr c a s₀ named keys (keepFields c) Θ).sign x s) :=
        leaves_map (fun r : _ × Protocol.State M => (r.1, { s with proto := r.2 }))
          (leaves_via (parties_samePieces (EW H E) c a s₀ _ x hx s.proto) _)
      exact track_map _ (track_of_quiet (quiet_beyond _) (leaves_via e _) fun q hq => L.congr rfl (fun _ x => x) rfl rfl rfl hq)
    cases x
    all_goals first
      | exact track_pure fun _ _ => L
      | exact track_map _ (track_mono (key _ fun _ _ h => by cases h) fun _ _ h _ _ => h)
  | spoil i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs with hg
      · refine track_pure fun _ _ => L.failRun hz hr fun e => ?_
        simp [(hz.noName r (List.mem_of_getElem? hr) e).1] at hg
      · exact track_pure fun _ _ => L
    · exact track_pure fun _ _ => L
  | view i => exact track_pure fun _ _ => L
  | onlineKey i =>
    simp only [engineWith]
    split
    · split
      · exact seeds _ _ _ fun seed z₁ s₁ hq hs => track_pure fun _ _ => hs ▸ L.frame hq
      · exact track_pure fun _ _ => L
    · exact track_pure fun _ _ => L
end Walk
end Nunatak.Engine.Posterior
