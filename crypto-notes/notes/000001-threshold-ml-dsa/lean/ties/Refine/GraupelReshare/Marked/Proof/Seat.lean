import Refine.GraupelReshare.Marked.Proof.Dress
import Refine.GraupelReshare.Marked.Proof.Group
/-! # A machine against the same machine with no mark -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
namespace Deployment
open Refine.GraupelReshare.Field GameSign
variable {D : Deployment} {W : Tables} {s : Seat D.L} {r : ℕ} {x : Command D.τ ⊕ Sent} {seed : Seed} {m : D.Machine} {form : Option Bytes}
def unmark (k : graupel.key.KeyShare) : graupel.key.KeyShare := { k with mark := false }
/-- At a later committee, the machine with no mark and no key file. -/
def bare (s : Seat D.L) (m : D.Machine) : D.Machine :=
  if s.1 = 0 then m else { m with sign := dress (alloc.vec.Vec.new U8) (m.sign.share.map unmark) m.sign }
/-- No run of signing, no batch and no mark. -/
def Plain (m : D.Machine) : Prop := (∀ r, m.sign.run r = .idle) ∧ (∀ d, m.sign.batch d = none) ∧ ∀ k ∈ m.sign.share, k.mark = false
/-- The share is marked exactly if the relay has its key file, and each value holds the file that the relay has for it. -/
def Filed (m : D.Machine) (form : Option Bytes) (fr : ℕ → Bytes) (fb : Digest → Bytes) : Prop :=
  (∀ k ∈ m.sign.share, form = if k.mark then some (255 :: List.ofFn (D.R (reportBytes k))) else none) ∧ Files m.sign fr fb
theorem Plain.filed (h : Plain m) (fr fb) : Filed m none fr fb :=
  ⟨fun k a => by rw [h.2.2 k a]; rfl, fun r => by rw [h.1]; trivial, fun d b e => nomatch (h.2.1 d).symm.trans e⟩
theorem dress_empty {E B A : Type} {g : Refine.Graupel.Machine E B A} (a : ∀ r, g.run r = .idle) (b : ∀ d, g.batch d = none) (v sh) :
    dress v sh g = { g with share := sh } := by
  unfold dress
  congr 1
  · funext r; simp only [comp, a]; rfl
  · funext d; simp only [comp, b]; rfl
theorem Plain.bare (h : Plain m) : bare s m = m := by
  unfold Deployment.bare
  split; · rfl
  have : m.sign.share.map unmark = m.sign.share := by
    cases e : m.sign.share with
    | none => rfl
    | some k => exact congrArg some (by rw [unmark, ← h.2.2 k e])
  rw [dress_empty h.1 h.2.1, this]
/-- The command asks for a signature on an M' that starts with 255. -/
def KeyFile (pk : PK) (s : Seat D.L) (x : Command D.τ ⊕ Sent) (msg : Bytes) : Prop :=
  ∃ c h S y, x = .inl c ∧ D.signed pk s c = some (.sign ⟨h, S, msg, y⟩) ∧ msg.head? = some 255
theorem after_map {α ε : Type} {c : Result (core.result.Result α ε)} {ok ok' : α → D.Outcome} {err err' : D.Outcome}
    (P : D.Outcome → D.Outcome → Prop) (h : ∀ a, c = .ok (.Ok a) → P (ok a) (ok' a)) (e : (∀ a, c ≠ .ok (.Ok a)) → P err err') :
    P (after c ok err) (after c ok' err') := by
  by_cases u : ∃ a, c = .ok (.Ok a)
  · obtain ⟨a, u⟩ := u
    rw [after_ok u, after_ok u]; exact h a u
  · rw [after, after, some'_none.2 fun a e => u ⟨a, e⟩]; exact e fun a e => u ⟨a, e⟩
/-- A step goes to the machine of signing, or leaves this machine alone and reads neither mark nor key file. -/
theorem step_split (st : D.storing W r x m = none) :
    (∃ z, z.isLeft = x.isLeft ∧ (∀ c', z = .inl c' → ∃ c, x = .inl c ∧ D.signed m.sign.table.pk s c = some c') ∧
      ∀ g : Refine.Graupel.Machine D.Eng D.Blk D.Att, g.table = m.sign.table →
        D.step W s r x seed { m with sign := g } = D.signOut W s r z seed { m with sign := g }) ∨
    (D.step W s r x seed m).2.sign = m.sign ∧ ∀ v, let g := dress v (m.sign.share.map unmark) m.sign
      D.step W s r x seed { m with sign := g } = Prod.map id (fun y => { y with sign := g }) (D.step W s r x seed m) := by
  let P (o o' : D.Outcome) (g : Refine.Graupel.Machine D.Eng D.Blk D.Att) := o.2.sign = m.sign ∧ o' = Prod.map id (fun y => { y with sign := g }) o
  have both (h : ∀ v, let g := dress v (m.sign.share.map unmark) m.sign
      P (D.step W s r x seed m) (D.step W s r x seed { m with sign := g }) g) : (D.step W s r x seed m).2.sign = m.sign ∧ ∀ v,
      let g := dress v (m.sign.share.map unmark) m.sign
      D.step W s r x seed { m with sign := g } = Prod.map id (fun y => { y with sign := g }) (D.step W s r x seed m) :=
    ⟨(h (alloc.vec.Vec.new U8)).1, fun v => (h v).2⟩
  have standing (v) : Machine.standing { m with sign := dress v (m.sign.share.map unmark) m.sign } = m.standing := by
    unfold Machine.standing
    congr 1
    show (Option.map _ (m.sign.share.map unmark)).toList = _
    cases m.sign.share <;> rfl
  rcases x with c | y | _ | d
  · cases hq : D.request m.sign.table.pk c with
    | none =>
      cases hc : D.signed m.sign.table.pk s c with
      | none => exact .inr (both fun v => by simp only [step, dress, hq, hc, Option.elim]; exact ⟨rfl, rfl⟩)
      | some c' => exact .inl ⟨.inl c', rfl, fun _ e => ⟨c, rfl, Sum.inl.inj e ▸ hc⟩, fun g e => by simp only [step, e, hq, hc, Option.elim]; rfl⟩
    | some q =>
      refine .inr (both fun v => ?_)
      have e (g : Refine.Graupel.Machine D.Eng D.Blk D.Att) (e : g.table = m.sign.table) :
          D.step W s r (.inl c) seed { m with sign := g } = D.start W s r q seed { m with sign := g } := by simp only [step, e, hq, Option.elim]
      intro g
      rw [e g rfl, e m.sign rfl]
      unfold start
      simp only [g, standing]
      simp only [dress]
      cases some' (Seats m.ek · q.old) <;> cases some' (Seats m.ek · q.new) <;> cases vector (taskOf (D.names m.ek) q) <;>
        cases m.sign.share <;> try exact ⟨rfl, rfl⟩
      all_goals
        simp only [Option.map]
        repeat' first | exact ⟨rfl, rfl⟩ | exact after_map (P · · _) (fun _ _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩ | split
  · cases hr : m.runs r
    case idle => exact .inl ⟨.inr (some y), rfl, nofun, fun g _ => by simp only [step, hr]; rfl⟩
    all_goals
      refine .inr (both fun v => ?_)
      simp only [storing, hr] at st
      simp only [step, hr]
      cases hv : vector y; · exact ⟨rfl, rfl⟩
      simp only [Option.elim, advance, hr, standing]
    case inr.bytes.listed.some =>
      refine after_map (P · · _) (fun z e => ?_) fun _ => ⟨rfl, rfl⟩
      simp only [hv, Option.bind_some, Option.map_eq_none_iff] at st
      exact (some'_none.1 st z e).elim
    all_goals exact after_map (P · · _) (fun _ _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  · cases hr : m.runs r
    case idle => exact .inl ⟨.inr none, rfl, nofun, fun g _ => by simp only [step, hr]; rfl⟩
    all_goals exact .inr (both fun v => by simp only [step, hr]; exact ⟨rfl, rfl⟩)
  · exact .inr (both fun v => ⟨rfl, rfl⟩)
theorem filing_self {E B A : Type} (f fb) (y : Refine.Graupel.Held E B A) : filing f fb y y = fb := by cases y <;> rfl
/-- Each step that stores no share keeps the share and the files. -/
theorem step_filed {fr fb} (filed : Filed m form fr fb) (fresh : x.isLeft → m.sign.run r = .idle) (st : D.storing W r x m = none) :
    let y := D.step W s r x seed m
    Filed y.2 form (if x.isLeft then update fr r (form.getD []) else fr) (filing (fr r) fb (m.sign.run r) (y.2.sign.run r)) := by
  rcases step_split (s := s) (seed := seed) st with ⟨z, left, -, e⟩ | ⟨e, -⟩
  · rw [show D.step W s r x seed m = _ from e m.sign rfl, ← left]
    refine ⟨fun k a => filed.1 k ((step_share ..).symm.trans a), files_step (D.signer W m.ek s.1) (D.X W).toExt r seed m.sign filed.2 z _
      (fun l => fresh (left ▸ l)) fun k a => ?_⟩
    rw [filed.1 k a]
    split
    exacts [spec_imp_exists (form_ok _ (D.reports W) k), ⟨_, rfl, rfl⟩]
  · simp only [Filed, e, filing_self]
    refine ⟨filed.1, ?_⟩
    split; swap; · exact filed.2
    have := filed.2.put (fr' := update fr r (form.getD [])) .idle _ (fun _ e => update_of_ne e ..) (fun _ e => ⟨rfl, e⟩) trivial fun _ _ => .inl
    rwa [← fresh ‹_›, update_eq_self] at this
/-- Each step that stores no share and asks for no key file. -/
theorem step_bare (hs : s.1 ≠ 0) (plain : ∀ msg, ¬ KeyFile m.sign.table.pk s x msg) (st : D.storing W r x m = none) :
    D.step W s r x seed (bare s m) = Prod.map id (bare s) (D.step W s r x seed m) := by
  rcases step_split (s := s) (seed := seed) st with ⟨z, -, hz, e⟩ | ⟨e₁, e₂⟩
  swap
  · simp only [bare, if_neg hs]
    rw [e₂]
    exact Prod.ext rfl (by simp only [Prod.map, bare, if_neg hs, e₁])
  have own : D.step W s r x seed m = D.signOut W s r z seed m := e m.sign rfl
  have share : (D.raw W m.ek s r z seed m.sign).2.share = m.sign.share := step_share ..
  suffices h : D.raw W m.ek s r z seed (dress (alloc.vec.Vec.new U8) (m.sign.share.map unmark) m.sign) =
      Prod.map id (dress (alloc.vec.Vec.new U8) (m.sign.share.map unmark)) (D.raw W m.ek s r z seed m.sign) by
    simp only [bare, if_neg hs]
    rw [own, e (dress _ _ m.sign) rfl]
    simp only [signOut, h, Prod.map, bare, if_neg hs, share, id]
  by_cases b : ∃ t, z = .inl (.other (.inl t))
  · obtain ⟨t, rfl⟩ := b
    cases hk : m.sign.share with
    | none =>
      unfold raw Refine.Graupel.Deployment.step
      simp only [dress, hk, comp]
      cases m.sign.run r <;> simp only [held, Option.map, Prod.map, id] <;> rfl
    | some k =>
      obtain ⟨f, e⟩ : ∃ f, (if k.mark then k.report >>= fun r => @graupel.session.key_file_form (D.X W).toExt r.deref
          else .ok (alloc.vec.Vec.new U8)) = .ok f := by
        split
        exacts [(spec_imp_exists (form_ok _ (D.reports W) k)).imp fun _ => And.left, ⟨_, rfl⟩]
      exact start_dress (D.signer W m.ek s.1) _ r seed m.sign t hk e
  refine step_dress _ _ (D.signer W m.ek s.1) (D.X W).toExt r seed m.sign z (fun t e => b ⟨t, e⟩) ?_
  rintro _ hq h S msg y rfl u hu a s'
  obtain ⟨c, hc, hc'⟩ := hz _ (Sum.getLeft?_eq_some_iff.1 hq)
  obtain ⟨u', e₁, e₂⟩ := GameStepW1.vector_bytes msg (GameStepW1.vector_le hu)
  obtain rfl : u' = u := Option.some.inj (e₁.symm.trans hu)
  obtain ⟨_ | _, e₃, e₄⟩ := spec_imp_exists (key_file_iff ⟨a, s', u'⟩)
  exacts [e₃, (plain msg ⟨c, h, S, y, hc, hc', e₂ ▸ e₄.1 rfl⟩).elim]

/-! ## The handle on which a run started -/
def Kept.group : Kept → Option graupel.key.GroupKey
  | .newGreeted x => some x.group | .newJoined x => some x.group | .added x => some x.group | .weighed x => some x.group
  | .listed x => some x.group | _ => none
def Origins (m : D.Machine) (o : ℕ → Digest) : Prop := ∀ r, ∀ g ∈ (m.runs r).group, dig g.handle = o r
theorem origins_step {o} (h : Origins m o) (fresh : x.isLeft → m.runs r = .idle) :
    Origins (D.step W s r x seed m).2 (if x.isLeft then update o r m.offered else o) := by
  have put {o'} (k : Kept) (g) (a : ∀ q ≠ r, o' q = o q) (b : ∀ u ∈ k.group, dig u.handle = o' r) :
      Origins { m with sign := g, runs := update m.runs r k } o' := fun q => by
    by_cases e : q = r
    · subst e; simpa only [update_self] using b
    · simpa only [update_of_ne e, a q e] using h q
  let P (o' : ℕ → Digest) (y _y' : D.Outcome) := Origins y.2 o'
  rcases x with c | y | _ | d
  · have same (g) : Origins { m with sign := g } (update o r m.offered) := fun q => by
      by_cases e : q = r
      · subst e; rw [fresh rfl]; nofun
      · simpa only [update_of_ne e] using h q
    simp only [step, Sum.isLeft, if_true]
    cases D.request m.sign.table.pk c with
    | none => cases D.signed m.sign.table.pk s c <;> exact same _
    | some q =>
      simp only [Option.elim, start]
      obtain ⟨k₀, e4, g1, -⟩ := some'_eq (GameStart.grouped D m.offered m.sign.table q.old)
      rw [e4]
      repeat' first
        | exact same _
        | (refine after_map (ok' := fun _ => ((none, []), m)) (err' := ((none, []), m)) (P _)
            (fun _ e => put _ _ (fun _ e => update_of_ne e ..) fun _ u => ?_) fun _ => same _
           cases u <;> (rw [@group_start (D.X W) _ _ _ _ _ _ _ _ _ _ _ _ e, update_self]; simp_all))
        | split
  · have here := h r
    have stop := put (o' := o) .idle m.sign (fun _ _ => rfl) nofun
    simp only [step, Sum.isLeft, Bool.false_eq_true, if_false]
    cases hr : m.runs r <;> rw [hr] at here
    case idle => exact h
    all_goals
      dsimp only
      cases vector y; · exact h
      simp only [Option.elim, advance, hr]
      refine after_map (ok' := fun _ => ((none, []), m)) (err' := ((none, []), m)) (P _) (fun z e => ?_) fun _ => stop
    · exact put _ _ (fun _ _ => rfl) nofun
    · exact stop
    · exact put _ _ (fun _ _ => rfl) fun _ u => by cases u; exact @group_join (D.X W) _ _ _ e ▸ here _ rfl
    · exact put _ _ (fun _ _ => rfl) fun _ u => by cases u; exact @group_add (D.X W) _ _ _ _ e ▸ here _ rfl
    · exact put _ _ (fun _ _ => rfl) fun _ u => by cases u; exact @group_weigh (D.X W) _ _ _ e ▸ here _ rfl
    · exact put _ _ (fun _ _ => rfl) fun _ u => by cases u; exact @group_list (D.X W) _ _ _ _ _ e ▸ here _ rfl
    · exact after_map (ok' := fun _ => ((none, []), m)) (err' := ((none, []), m)) (P _) (fun _ _ => put _ _ (fun _ _ => rfl) nofun) fun _ => stop
  · simp only [step, Sum.isLeft, Bool.false_eq_true, if_false]
    cases m.runs r
    case idle => exact h
    all_goals exact put .idle m.sign (fun _ _ => rfl) nofun
  · exact h
end Deployment
end Refine.GraupelReshare
