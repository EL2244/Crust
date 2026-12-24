import Ml87.Glaze.Centred.Game.Proof.Honest.Tools
import Ml87.Glaze.Centred.Game.Statement.Extract
-- A copy of `Glaze.Centred.Proof.Runs.SignsZero` at the constants of ML-DSA-87.
/-! # Where the oracle for contents answers zero, each view names the content zero -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run
variable {Γ : Setting} {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- While the answers are `good`, each call meets `ok` and the result meets `P`. -/
def Given (ok : Q → Prop) (good : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Given ok good P (k b)
  | .ask x k => ok x ∧ ∀ r, good x r → Given ok good P (k r)
namespace Given
variable {ok : Q → Prop} {good : (x : Q) → R x → Prop} {ok' : Q' → Prop} {good' : (x : Q') → R' x → Prop} {P : α → Prop} {T : β → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Given ok good P p) (h' : ∀ a, P a → Given ok good T (f a)) : Given ok good T (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r g => ih r (h.2 r g)⟩
theorem map {f : α → β} (h : Given ok good (fun a => T (f a)) p) : Given ok good T (f <$> p) := h.bind fun _ => id
theorem only (h : Only ok p) : Given ok good (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r _ => ih r (h.2 r)⟩
theorem any (p : Prog Q R α) : Given (fun _ => True) good (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem all (h : ∀ a, P a) : Given (fun _ => True) good P p := id_map p ▸ (any p).bind fun a _ => h a
theorem seq {f : α → Prog Q R β} (h : ∀ a, Given (fun _ => True) good T (f a)) : Given (fun _ => True) good T (p >>= f) := (any p).bind fun a _ => h a
theorem serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (h : Given ok good P p)
    (hk : ∀ x s, ok x → I s → Given ok' good' (fun r => good x r.1 ∧ I r.2) (k x s)) {s} (hs : I s) :
    Given ok' good' (fun r => P r.1 ∧ I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw l f ih => exact fun b hb => ih b (h b hb) hs
  | ask x f ih => exact (hk x s h.1 hs).bind fun r hr => ih r.1 (h.2 r.1 hr.1) hr.2
theorem served {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Given ok good P p) (hk : ∀ x s, Given ok' good' (good x ·.1) (k x s)) (s) :
    Given ok' good' (P ·.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b hb => ih b (h b hb) s
  | ask x f ih => exact (hk x s).bind fun r hr => ih r.1 (h.2 r.1 hr) r.2
theorem support {h : (x : Q) → σ → PMF (R x × σ)} (hp : Given ok good P p) (step : ∀ x s, ∀ r ∈ (h x s).support, good x r.1) (s) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => exact fun r hr => mem_lawWith_pure.1 hr ▸ hp
  | draw l f ih => exact fun r hr => let ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih b (hp b hb) s r hr
  | ask x f ih => exact fun r hr => let ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih b.1 (hp.2 b.1 (step x s b hb)) b.2 r hr
/-- One program under two hosts whose answers are good. -/
theorem cpl {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} (hp : Given ok good P p)
    (step : ∀ x s t, ok x → Rel s t → Cpl (fun r r' => r.1 = r'.1 ∧ good x r.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) {s t} (hs : Rel s t) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact Cpl.draw l fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    refine (step x s t hp.1 hs).bind fun r r' e => ?_
    have := ih r.1 (hp.2 r.1 e.2.1) e.2.2
    rwa [e.1] at this ⊢
end Given

def opZero : (x : Op Γ) → x.Ans → Prop | .ora (.content ..), v => v = 0 | _, _ => True
def askZero : (y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Two (Hashes Γ) Ask.Ans y → Prop | .inl (.inr (.content ..)), v => v = 0 | _, _ => True
def lowZero : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Two (Hashes₂ Γ) Ask₂.Ans y → Prop
  | .inl (.inr (.inl (.content ..))), v => v = 0 | _, _ => True
def topZero : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ) → Two (Hashes₃ Γ) (fun x : Ask₃ Γ => x.1.Ans) y → Prop
  | .inl (.inr (.inl (.inl (.content ..)))), v => v = 0 | _, _ => True
def Stage.Zero : Stage Γ → Prop | .bound _ ct | .scored ct .. => ct = 0 | _ => True
/-- Each block that is bound or scored has the content zero. -/
def Zeroed (l : Ledger Γ) : Prop := ∀ id p, l.pools id = some p → ∀ b, Stage.Zero (p.stage b)
def Plain (y : Said Γ) : Prop := ∀ ct k c o, y = .proved ct k c o → ct = 0
def Plain₂ (y : Said₂ Γ) : Prop := ∀ z ℓ, y = .proved z ℓ → Plain z
variable {l : Ledger Γ}
theorem Zeroed.put (t : Zeroed l) {id p} (h : ∀ b, Stage.Zero (p.stage b)) : Zeroed { l with pools := update l.pools id (some p) } := fun j q e => by
  by_cases c : j = id
  · subst c; cases (update_self ..).symm.trans e; exact h
  · exact t j q ((update_of_ne c ..).symm.trans e)
theorem Zeroed.staged (t : Zeroed l) {id p b a} (e : l.pools id = some p) (h : Stage.Zero a) : Zeroed (l.staged id p b a) := t.put fun j => by
  dsimp only
  by_cases i : j = b
  · subst i; rwa [update_self]
  · rw [update_of_ne i]; exact t _ _ e j
theorem Zeroed.tagged (t : Zeroed l) {id p a} (e : l.pools id = some p) : Zeroed { l with pools := update l.pools id (some { p with tag := a }) } :=
  t.put (t id p e)
theorem Zeroed.scored (t : Zeroed l) {id p b ct c o} (e : l.pools id = some p) (h : p.stage b = .scored ct c o) : ct = 0 := (h ▸ t _ _ e b : Stage.Zero (.scored ct c o))
theorem Zeroed.bound (t : Zeroed l) {id p b ct v} (e : l.pools id = some p) (h : p.stage b = .bound v ct) : ct = 0 := (h ▸ t _ _ e b : Stage.Zero (.bound v ct))
theorem zero_control (k i run x) (t : Zeroed l) : Given (fun _ => True) opZero (fun r => Plain r.1 ∧ Zeroed r.2) (control k i run x l) := by
  rcases x with x | x <;> cases x <;> simp only [control]
  case reveal =>
    repeat' first | exact ⟨nofun, t⟩ | split
    exact .seq fun _ => ⟨trivial, fun _ z => ⟨trivial, fun _ _ => ⟨nofun, t.staged (by assumption) z⟩⟩⟩
  all_goals repeat' first
    | split | refine .seq fun _ => ?_ | refine And.intro (fun _ _ _ _ e => ?_) ?_ | exact t | exact t.put fun _ => trivial
    | exact t.tagged (by assumption) | exact t.staged (by assumption) trivial | exact t.staged (by assumption) (t.bound (by assumption) (by assumption))
    | cases e | exact t.scored (by assumption) (by assumption)
theorem zero_operate (k i x v) : Given (fun _ => True) askZero (opZero x ·.1) (operate (Γ := Γ) k i x v) := by
  cases x
  case ora z => cases z <;> exact ⟨trivial, fun _ => id⟩
  all_goals exact .all fun _ => trivial
theorem zero_adapt (i pair sent x s) : Given (fun _ => True) lowZero (askZero x ·.1) (adapt (Γ := Γ) i pair sent x s) := by
  rcases x with (_ | z) | _
  case inl.inr => cases z <;> exact ⟨trivial, fun _ => id⟩
  all_goals exact .all fun _ => trivial
theorem zero_argue (i os x s) : Given (fun _ => True) topZero (lowZero x ·.1) (argue (Γ := Γ) i os x s) := by
  rcases x with (_ | z | _) | _
  case inl.inr.inl => cases z <;> exact ⟨trivial, fun _ => id⟩
  all_goals exact .all fun _ => trivial
theorem zero_inner (i run sent x) {s : State₂ Γ} (t : Zeroed s.1.2.1) :
    Given (fun _ => True) lowZero (fun r => Plain r.1 ∧ Zeroed r.2.1.2.1) (inner i run sent x s) :=
  .map (Given.served (P := fun r : (Said Γ × List (Note (types Γ))) × (scheme Γ).State => Plain r.1.1 ∧ Zeroed r.2.2.1)
    (.map ((zero_control _ i run x t).served (zero_operate _ i) _)) (zero_adapt i _ sent) _)
theorem zero_step₂ (i run x) {s : State₂ Γ} (t : Zeroed s.1.2.1) :
    Given (fun _ => True) lowZero (fun r => Plain₂ r.1 ∧ Zeroed r.2.1.2.1) (step₂ i run x s) := by
  have next (tr pair) (p : Round Γ) (x) : Given (fun _ => True) lowZero (∀ r ∈ ·, Plain₂ r.1) (p.next tr pair i x) := by
    cases x <;> simp only [Round.next] <;> repeat' first | split | refine .seq fun _ => ?_ | (rintro _ ⟨⟩ <;> rintro _ _ ⟨⟩)
  have pool (id : B32) (x : In₂ Γ) : Given (fun _ => True) lowZero (fun r => Plain₂ r.1 ∧ Zeroed r.2.1.2.1)
      ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    cases s.2 id
    · exact ⟨nofun, t⟩
    · exact .seq fun _ => (next ..).bind fun | none, _ => ⟨nofun, t⟩ | some r, h => ⟨h r rfl, t⟩
  have plain (sent x) {s : State₂ Γ} (t : Zeroed s.1.2.1) : Given (fun _ => True) lowZero (fun r => Plain₂ r.1 ∧ Zeroed r.2.1.2.1)
      ((fun r => (Said₂.inner r.1, r.2)) <$> inner i run sent x s) := (zero_inner i run sent x t).bind fun _ h => ⟨nofun, h.2⟩
  rcases x with _ | x
  · simp only [step₂, outer, via_map, via_call]; exact plain _ _ t
  cases x <;> simp only [step₂, outer, via_map, via_call, via_bind, via_via, via_self]
  case pool7 => exact (pool ..).bind fun _ h => plain _ _ h.2
  case pool1 => exact (zero_inner _ _ _ _ t).bind fun _ h => ⟨by dsimp only; split_ifs <;> exact nofun, h.2⟩
  case prove => exact (zero_inner _ _ _ _ t).bind fun _ h => ⟨by dsimp only; split_ifs; exacts [nofun, fun _ _ e => by cases e; exact h.1], h.2⟩
  all_goals first | exact plain _ _ t | exact pool ..
theorem zero_step₃ (i run x) {s : (scheme₃ Γ).State} (t : Zeroed s.1.1.2.1) :
    Given (fun _ => True) topZero (fun r => Plain₂ r.1.1.1 ∧ Zeroed r.2.1.1.2.1) ((scheme₃ Γ).step i run x () s) := by
  dsimp only
  split_ifs
  exacts [⟨nofun, t⟩, .map ((zero_step₂ i run _ t).served (zero_argue i _) _)]

end Glaze.Game.Generated.Signing
