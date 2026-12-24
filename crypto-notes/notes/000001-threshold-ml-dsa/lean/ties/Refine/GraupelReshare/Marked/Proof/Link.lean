import Refine.GraupelReshare.Marked.Proof.KeyFile
import Refine.GraupelReshare.Marked.Proof.Record
/-! # The game with the last call against the model's game, move by move -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
namespace Deployment
open Refine.GraupelReshare.Field GameSign
open Refine.Graupel.Deployment (fixed_map')
variable (D : Deployment) (W : Tables)
abbrev Model' := Config D.model × Last.Dues D.L
def strip (g : Config (D.schemeWith (D.step W))) : Config (D.schemeWith (D.step W)) := { g with state := fun s => bare s (g.state s) }
structure Tied (g : D.Marking W) (u : D.Notes) (h : D.Model') : Prop where
  link : D.Link W (D.strip W g.1) u.w h.1
  filed : ∀ s, ¬ u.w.corrupt s → s.1 ≠ 0 → Filed (g.1.state s) (u.form s) (u.began s) (u.bound s)
  origins : ∀ s, ¬ u.w.corrupt s → Origins (g.1.state s) (u.origin s)
  bad : ∀ s, u.w.corrupt s → g.2 s = none
  records : ∀ s, Recorded u.w.pub s (g.1.state s) (h.1.state s) (fun r => ∃ c, g.1.log.Started s r c) (u.came s) (u.form s) (g.2 s) (h.2 s)
def codeHost (x : D.Acts) (g : D.Marking W) := Common.fixed W (D.respond W x g)
def modelHost (x : D.Acts) (u : D.Notes × D.Model') : PMF (Acts.Reply D x × D.Notes × D.Model') :=
  Common.fixed W ((fun r => (r.1.1, r.1.2, r.2)) <$> (D.hosting x u.1).serve (Last.reply (kem := D.M.kem) D.F) u.2)
variable {D W} {g : D.Marking W} {u : D.Notes} {h : D.Model'} {i : Seat D.L} {r : ℕ} {x : Command D.τ ⊕ Sent} {w : D.Record}

/-! ## The seat's own key file in the relay's record -/
def Act.refile (s : Seat D.L) (f : Bytes) : D.Act → D.Act
  | .refuse => .refuse | .silent w => .silent (w.filed s f) | .forward y next => .forward y fun z => (next z).filed s f
theorem filed_back (f) : (w.filed i f).filed i (w.sign i.1).file = w := by simp [Record.filed, Record.signing]
theorem next_filed (v : Refine.Graupel.Deployment.Record) (f j r a b) :
    Refine.Graupel.Deployment.Record.next { v with file := f } j r a b = { v.next j r a b with file := f } := by
  unfold Refine.Graupel.Deployment.Record.next
  dsimp only
  split <;> first | rfl | (cases v.ready _ _ <;> rfl)
theorem signing_filed (f cs) (e : Refine.Graupel.Deployment.Record → Refine.Graupel.Deployment.Record)
    (he : ∀ v f, e { v with file := f } = { e v with file := f }) : Record.filed (Record.signing { w.filed i f with commands := cs } i e) i
      (w.sign i.1).file = Record.signing { w with commands := cs } i e := by
  simp only [Record.filed, Record.signing, update_self, update_idem]
  rw [he _ f, ← he (w.sign i.1) (w.sign i.1).file]
theorem act_filed (f) (pass : ∀ c, x = .inl c → (D.Passes (w.filed i f) i c ↔ D.Passes w i c)) :
    act w i r x = (act (w.filed i f) i r x).refile i (w.sign i.1).file := by
  have back (cs) : Record.filed { w.filed i f with commands := cs } i (w.sign i.1).file = { w with commands := cs } := by
    simp [Record.filed, Record.signing]
  have put (cs y) : (Record.put { w.filed i f with commands := cs } i r y).filed i (w.sign i.1).file = Record.put { w with commands := cs } i r y := by
    simp [Record.filed, Record.signing, Record.put]
  have own : (w.filed i f).sign i.1 = { w.sign i.1 with file := f } := update_self ..
  unfold act
  rcases x with c | x
  · simp only [pass c rfl, show (w.filed i f).commands = w.commands from rfl, show (w.filed i f).pub = w.pub from rfl]
    split_ifs
    swap; · exact congrArg _ (funext fun _ => (back _).symm)
    swap; · rfl
    refine congrArg _ (funext fun z => ?_)
    rcases z with z | z
    · cases D.signed w.pub.1.pk i c
      exacts [(back _).symm, (signing_filed f _ (·.next i.2 r _ z) fun _ _ => next_filed ..).symm]
    · cases z <;> first | exact (back _).symm | exact (put ..).symm
  · simp only [own, show (w.filed i f).runs = w.runs from rfl]
    split_ifs; · rfl
    rcases x with y | _ | d <;> rcases w.runs i r with _ | ⟨q, me, round⟩ <;> dsimp only
    · split_ifs
      · exact congrArg _ (filed_back f).symm
      · refine congrArg _ (funext fun z => ?_)
        rcases z with z | z
        exacts [(signing_filed f _ (·.next i.2 r _ z) fun _ _ => next_filed ..).symm, (filed_back f).symm]
    · split_ifs
      · exact congrArg _ (filed_back f).symm
      · cases some' (D.Due q me y round)
        · exact congrArg _ (put ..).symm
        · refine congrArg (Act.forward _) (funext fun z => ?_)
          dsimp only
          split <;> exact (put ..).symm
    · refine congrArg _ (signing_filed f _ _ fun v _ => ?_).symm
      split <;> first | rfl | exact next_filed .. | exact next_filed { v with run := _ } ..
    · exact congrArg _ (put ..).symm
    all_goals exact congrArg _ (by simp [Record.filed, Record.signing])

/-! ## After a step of an honest machine -/
theorem strip_step (e) (m : D.Machine) : D.strip W ⟨g.1.log.add e, update g.1.state i m, g.1.shared⟩ =
    ⟨(D.strip W g.1).log.add e, update (D.strip W g.1).state i (bare i m), (D.strip W g.1).shared⟩ := by
  unfold strip
  congr 1
  funext s
  by_cases c : s = i
  · subst c; simp
  · simp [c]
theorem Tied.next (t : D.Tied W g u h) (hi : ¬ u.w.corrupt i) {log m k w' o c f fr fb h'} (link : D.Link W (D.strip W ⟨log, update g.1.state i m, g.1.shared⟩) w' h'.1)
    (pub : w'.pub = u.w.pub) (bad : ∀ s, w'.corrupt s ↔ u.w.corrupt s) (grow : ∀ s q c, g.1.log.Started s q c → log.Started s q c)
    (others : ∀ s ≠ i, h'.1.state s = h.1.state s ∧ h'.2 s = h.2 s) (filed : i.1 ≠ 0 → Filed m f fr fb) (origins : Origins m o)
    (record : Recorded u.w.pub i m (h'.1.state i) (fun r => ∃ c, log.Started i r c) c f k (h'.2 i)) :
    D.Tied W (⟨log, update g.1.state i m, g.1.shared⟩, update g.2 i k)
      ⟨w', update u.origin i o, update u.came i c, update u.form i f, update u.began i fr, update u.bound i fb⟩ h' := by
  refine ⟨link, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩ <;> by_cases e : s = i
  · subst e; simpa only [update_self] using filed
  · simpa only [update_of_ne e] using t.filed s (mt (bad s).2 hs)
  · subst e; simpa only [update_self] using origins
  · simpa only [update_of_ne e] using t.origins s (mt (bad s).2 hs)
  · exact (hi (e ▸ (bad s).1 hs)).elim
  · simpa only [update_of_ne e] using t.bad s ((bad s).1 hs)
  · subst e; simpa only [update_self, pub] using record
  · simp only [update_of_ne e, pub, (others s e).1, (others s e).2]
    exact (t.records s).next rfl (fun q ⟨c, a⟩ => ⟨c, grow _ _ _ a⟩) fun _ _ a => ⟨rfl, a⟩
theorem Tied.unstored (t : D.Tied W g u h) (z : (g.1.state i).sign.share = none) : u.form i = none := by
  have := t.records i
  rcases e : g.2 i with _ | _ <;> rcases e' : h.2 i with _ | _ <;> rw [e, e'] at this
  exacts [this, this.elim, this.elim, let ⟨_, _, a, _⟩ := this; nomatch z.symm.trans a]

/-! ## The last call -/
theorem finish_coupled (hR : Participants) (t : D.Tied W g u h) (y : Bytes) :
    Coupled (fun a b => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2) 1 0 (D.codeHost W (.inr (i, y)) g) (D.modelHost W (.inr (i, y)) (u, h)) := by
  have record := t.records i
  have model (τ : Number → Option Key) (f : Option Digest → Bool × D.Notes) : Common.fixed W ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (f <$> call (Sum.inr (i, τ)) : D.Below _).serve (Last.reply (kem := D.M.kem) D.F) h) =
      let a := (h.2 i).bind fun d => if τ = owed D d (Reshare.Ring.made (h.1.state i).2.1 d.run) then some d.handle else none
      .pure ((f a).1, (f a).2, h) := by
    rw [serve_map, serve_call]
    cases e : h.2 i with
    | none => simp only [Last.reply, e]; rfl
    | some d => erw [Last.reads _ _ _ _ h i d τ e]; rfl
  have no (v : D.codeHost W (.inr (i, y)) g = .pure (false, g)) (v' : ∀ τ, On (fun k : Number => 128 ≤ k.val ∧ k.party.val < D.L.n i.1 ∧ k ≠ newNo i.2) τ →
      y = row (entries τ) → ¬ (∀ b ∈ y.drop (y.length - 16), b = 0) → ∀ d ∈ h.2 i, τ ≠ owed D d (Reshare.Ring.made (h.1.state i).2.1 d.run)) :
      Coupled (fun a b => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2) 1 0 (D.codeHost W (.inr (i, y)) g) (D.modelHost W (.inr (i, y)) (u, h)) := by
    rw [v]
    unfold modelHost hosting
    dsimp only
    split_ifs with zero; · exact .pure ⟨rfl, t⟩
    by_cases e : ∃ τ : Number → Option Key, On (fun k : Number => 128 ≤ k.val ∧ k.party.val < D.L.n i.1 ∧ k ≠ newNo i.2) τ ∧ y = row (entries τ)
    swap; · rw [some'_none.2 fun a b => e ⟨a, b⟩]; exact .pure ⟨rfl, t⟩
    obtain ⟨τ, e, a, b⟩ := some'_eq e
    rw [e, Option.elim_some, model, show (h.2 i).bind _ = none from Option.bind_eq_none_iff.2 fun d m => if_neg (v' τ a b zero d m)]
    exact .pure ⟨rfl, t⟩
  rcases ek : g.2 i with _ | kept <;> rcases ed : h.2 i with _ | d <;> rw [ek, ed] at record <;> try exact record.elim
  · exact no (by simp only [codeHost, respond, ek]; rfl) fun _ _ _ _ _ m => nomatch ed.symm.trans m
  obtain ⟨later, k, hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := record
  have hi : ¬ u.w.corrupt i := fun c => nomatch ek.symm.trans (t.bad i c)
  have due : On (fun k : Number => 128 ≤ k.val ∧ k.party.val < D.L.n i.1 ∧ k ≠ newNo i.2) (owed D d (Reshare.Ring.made (h.1.state i).2.1 d.run)) :=
    fun j => by
      unfold owed; rw [← h6, ← h7]
      split_ifs with c
      exacts [iff_of_true rfl ⟨c.1.1, c.1.2, c.2⟩, iff_of_false nofun fun a => c ⟨⟨a.1, a.2.1⟩, a.2.2⟩]
  have zero (l : List U8) : AllZero l ↔ ∀ b ∈ bytes l, b = 0 := by
    simp only [AllZero, bytes, List.forall_mem_map, Fin.ext_iff]; rfl
  cases hv : vector y with
  | none =>
    refine no (by simp only [codeHost, respond, ek, Option.mem_def.1 hk, hv]; rfl) fun τ _ b _ _ m e => ?_
    cases ed.symm.trans m
    have := usize_big; have := h3.2.2
    have l : y.length = 32 * (k.group.parties.val - 1) := by rw [b, e, ← h5, bytes_length]; exact h4
    simp only [vector, dite_eq_right_iff, reduceCtorEq, imp_false] at hv
    omega
  | some v =>
  obtain ⟨v', e₁, e₂⟩ := GameStepW1.vector_bytes y (GameStepW1.vector_le hv)
  obtain rfl : v' = v := Option.some.inj (e₁.symm.trans hv)
  obtain ⟨out, eo, ho⟩ := spec_imp_exists (hR.2.2.1.2.2.2 kept k v'.deref h3)
  have code : D.codeHost W (.inr (i, y)) g = .pure (decide (out.1 = .Ok ()), { g.1 with
      state := update g.1.state i { g.1.state i with sign := { (g.1.state i).sign with share := some out.2 } } }, g.2) := by
    obtain ⟨z, e, ez⟩ := some'_eq (P := fun z => graupel_reshare.NewStored.finish kept k v'.deref = .ok z) ⟨out, eo⟩
    simp only [codeHost, respond, ek, Option.mem_def.1 hk, hv, e, Result.ok_injective (ez.symm.trans eo)]
    rfl
  rw [if_neg (by simp [h1, h2, h4])] at ho
  by_cases pass : y = bytes kept.expected.val.val ∧ ¬ ∀ b ∈ y.drop (y.length - 16), b = 0
  swap
  · have err : out.1 ≠ .Ok () ∧ out.2 = k := by
      rw [ho]
      split_ifs with a b
      exacts [⟨nofun, rfl⟩, ⟨nofun, rfl⟩, (pass (by
        have e : y = bytes kept.expected.val.val := by rw [← e₂, ← not_not.1 b, Rust.deref_val]
        exact ⟨e, fun z => a (.inr ((zero _).2 (by rwa [bytes_drop, ← e, show kept.expected.val.length = y.length by rw [e, bytes_length]])))⟩)).elim]
    refine no ?_ fun τ _ b z _ m e => pass ⟨by cases ed.symm.trans m; rw [b, e, h5], z⟩
    rw [code, decide_eq_false err.1, err.2, ← Option.mem_def.1 hk, update_eq_self]
  have same : v'.deref.val = kept.expected.val.val := by rw [Rust.deref_val]; exact bytes_inj.1 (e₂.trans pass.1)
  rw [if_neg (by
    rintro (a | a)
    · exact a (congrArg List.length same)
    · exact pass.2 (by have := (zero _).1 a; rwa [bytes_drop, ← pass.1, show kept.expected.val.length = y.length by rw [pass.1, bytes_length]] at this)),
    if_neg (not_not.2 same)] at ho
  rw [code, ho]
  unfold modelHost hosting
  dsimp only
  obtain ⟨τ, e, a, b⟩ := some'_eq (P := fun τ : Number → Option Key => On (fun k : Number => 128 ≤ k.val ∧ k.party.val < D.L.n i.1 ∧ k ≠ newNo i.2) τ ∧
    y = row (entries τ)) ⟨_, due, pass.1.trans h5⟩
  obtain rfl : τ = _ := entries_inj (S := {k : Number | 128 ≤ k.val ∧ k.party.val < D.L.n i.1 ∧ k ≠ newNo i.2}) 
    (fun j => (a j).trans (by simp only [mem_filter, mem_univ, true_and])) (fun j => (due j).trans (by simp only [mem_filter, mem_univ, true_and]))
    (row_inj (by decide) (b.symm.trans (pass.1.trans h5)))
  rw [if_neg pass.2, e, Option.elim_some, model, ed, Option.bind_some, if_pos rfl]
  refine .pure ⟨decide_eq_true rfl, ?_⟩
  have filed := t.filed i hi later
  have bared : bare i { g.1.state i with sign := { (g.1.state i).sign with share := some { k with mark := true } } } = bare i (g.1.state i) := by
    simp only [bare, if_neg later, Option.mem_def.1 hk]; rfl
  have := t.next hi (log := g.1.log) (m := { g.1.state i with sign := { (g.1.state i).sign with share := some { k with mark := true } } })
    (k := some kept) (w' := u.w) (o := u.origin i) (c := u.came i) (f := some (D.formed u.w.pub i d.handle (u.came i))) (h' := h)
    (fr := u.began i) (fb := u.bound i)
    (by have := t.link; unfold strip at this ⊢; convert this using 3 with s; dsimp only; by_cases c : s = i
        · subst c; rw [update_self, bared]
        · rw [update_of_ne c])
    rfl (fun _ => .rfl) (fun _ _ _ => id) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨by rintro _ ⟨⟩; exact congrArg some h8.symm, filed.2⟩) (t.origins i hi)
    (by rw [ed]; exact ⟨later, _, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
  simpa only [update_eq_self, ← ek, Option.elim_some] using this
end Deployment
end Refine.GraupelReshare
