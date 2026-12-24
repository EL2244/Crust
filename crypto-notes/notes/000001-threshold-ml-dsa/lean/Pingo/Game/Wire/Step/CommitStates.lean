import Pingo.Game.Wire.Step.Mid

/-! # Pingo: the states after the calls of Commit and Score -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The state after the call for the cells of attempt `k`. -/
def Mir.celled (s : Mir Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (w : Γ.tw.W) (a : Secret Γ) (u o : Pad 10) : Mir Γ where
  book := { s.book with padded := fun p b' l k' => if (p, b', l, k') = (pid, b, j, k) then o else s.book.padded p b' l k' }
  ledger := ⟨.cells pid b k j w, o⟩ :: s.ledger
  foul := s.foul
  truth := { s.truth.put pid b k j a with pad := fun p b' j' k' => if (p, b', j', k') = (pid, b, j, k) then u else s.truth.pad p b' j' k' }
/-- The state after the call for the score of attempt `k`. -/
def Mir.marked (s : Mir Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (c : Challenge) (a : Secret Γ) (o : Score) : Mir Γ :=
  { s with ledger := ⟨.score pid b k j c, o⟩ :: s.ledger, truth := s.truth.put pid b k j a }
/-- The state after the call for a commitment, with the calls that stay on the list. -/
def Mir.pledged (s : Mir Γ) (pid : Dig) (b : Serial) (j : Place Γ) (sd : Sd) (d : Dig) (calls : List (Other Γ)) : Mir Γ where
  book := { s.book with calls, cm := fun p b' l => if (p, b', l) = (pid, b, j) then d else s.book.cm p b' l }
  ledger := ⟨.commit pid b j, ()⟩ :: s.ledger
  foul := s.foul
  truth := { s.truth with sd := fun p b' j' => if (p, b', j') = (pid, b, j) then sd else s.truth.sd p b' j' }

theorem secret_put_map {β : Type} {t : Truth Γ} {pid b k j a a'} {φ : Secret Γ → β} (e : t.att pid b k j = some a) (q : φ a' = φ a) (p b' k' j') :
    ((t.put pid b k j a').att p b' k' j').map φ = (t.att p b' k' j').map φ := by
  simp only [Truth.put]; split_ifs with c
  · cases c; simp [e, q]
  · rfl
theorem secret_put_far {t : Truth Γ} {pid b k j a'} (p b' k' j') (ne : (p, b', j') ≠ (pid, b, j)) :
    (t.put pid b k j a').att p b' k' j' = t.att p b' k' j' := if_neg fun c => by cases c; exact ne rfl
theorem vault_put {t : Truth Γ} {v : Vault Γ} {pid b k j a} (e : ∀ b k, v.att b k = t.att pid b k j) (b' k') :
    (v.put b k a).att b' k' = (t.put pid b k j a).att pid b' k' j := by
  simp only [Truth.put, Vault.put, update_apply, ← e]
  by_cases q : b' = b
  · subst q; simp [update_apply]
  · simp [q]

namespace Mid
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s : Mir Γ} {L : Rec Γ} {v : Vault Γ} (M : Mid X h c n Y j x m tr b s L v)
include M
/-- A state that has opened is bound to its content. -/
theorem opened (o : s.ledger.Opened x.pid b j) : ∃ ct, s.book.opened ct j ∧ Bound s Y j x.pid b ct := by
  obtain ⟨ct, Y', last, e, o⟩ := o
  cases M.layout.symm.trans (Ledger.place_layout e)
  have := (M.names.opened ct j).1.2 ⟨_, o⟩
  exact ⟨ct, this, e, ((M.names.replied ct j).2 ((M.names.opened ct j).2 this).1).1⟩
theorem closed (u : Unbound s Y j x.pid b) : ¬ s.ledger.Opened x.pid b j := fun o =>
  let ⟨ct, _, e, q⟩ := M.opened o; u ct e q
theorem twist_commit {pid b k j} (t : s.ledger.twist pid b k j ≠ none) : s.ledger.Has (.commit pid b j) := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 t
  obtain ⟨a, e⟩ := Ledger.twist_mem e
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem e
  obtain ⟨_, ok⟩ := M.names.lawful _ l₂ ⟨l₁, e.symm⟩
  exact ok.2.1.mono (e ▸ (List.suffix_cons _ _).trans (List.suffix_append _ _))
theorem cells (U : Unmoved) {k w a y hd} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.cells x.pid b k j w))
    (u : Unbound s Y j x.pid b) (e : s.truth.att x.pid b k j = some a) :
    let z : Ora Γ := .other (.pad x.pid b (Y.S j) (s.truth.sd x.pid b j) k); let a' := { a with nonce := y, held := hd }
    let o : Pad 10 := JointTest.cells (image X.p.key.1.2 (JointTest.parts y)) + show Pad 10 from X.g z
    let s' := s.celled x.pid b k j w a' (X.g z) o
    Adds X.C s s' (.cells x.pid b k j w) o (x.pid, b, j) ∧ Mid X h c n Y j x m tr b s' (⟨.mint z, X.g z⟩ :: L) (v.put b k a') := by
  intro z a' o s'
  have A : Adds X.C s s' (.cells x.pid b k j w) o (x.pid, b, j) :=
    ⟨rfl, ok, rfl, rfl, rfl, rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, secret_put_map e rfl, secret_put_far⟩
  have hit : s.Hit X.C (.pad x.pid b (Y.S j) (s.truth.sd x.pid b j) k) := ⟨Y, M.layout, j, rfl, ok.2.1, rfl, M.closed u⟩
  refine ⟨A, M.adds U A (List.suffix_cons _ _) (A.tabs M.tabs (.inr ⟨_, rfl, A.hit_to hit, fun u q => ?_,
    .inr ⟨_, _, _, _, _, Y, M.layout, rfl, by simp [s', Mir.celled]⟩⟩) (fun y q => .inl ?_) (fun _ q => .inl q) nofun
    (fun pid b' k' j' t => ?_) ?_) nofun nofun (vault_put M.vault.1) fun b' q => M.vault.2 b' (by simpa [s', Mir.celled] using q)⟩
  · obtain ⟨Y', e, j', e', t⟩ := M.tabs.padOnly _ _ _ _ _ u q hit
    cases M.layout.symm.trans e; cases Y.S.injective e'; exact t ok.1
  · by_cases c : (∀ pid b i sd, y ≠ .digest (.commit pid b i sd)) ∧ ∀ pid b i sd k, y ≠ .pad pid b i sd k
    · exact (A.hit c).1 q
    simp only [not_and_or, not_forall, not_not] at c
    rcases c with ⟨pid, b, i, sd, rfl⟩ | ⟨pid, b, i, sd, k, rfl⟩ <;> exact (A.hitSd.1 q).resolve_right (by simp)
  · have ne : (pid, b', k', j') ≠ (x.pid, b, k, j) := fun c => by cases c; exact t ok.1
    have ne' : (pid, b', j', k') ≠ (x.pid, b, j, k) := fun c => by cases c; exact t ok.1
    exact ⟨rfl, if_neg ne', if_neg ne', congrArg _ (if_neg ne)⟩
  · rintro _ _ _ _ _ ⟨⟩ Y' e
    cases M.layout.symm.trans e
    simp only [s', Mir.celled, Truth.put, if_true, Option.mem_def, Option.some.injEq, forall_eq']
    exact ⟨List.mem_cons_self, rfl⟩
theorem score (U : Unmoved) {k ch a nn hd o} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.score x.pid b k j ch))
    (e : s.truth.att x.pid b k j = some a) (st : Stands X.g X.p.key s L x.pid b k j ch) :
    let a' := { a with held := hd, score := nn }; let s' := s.marked x.pid b k j ch a' o
    Adds X.C s s' (.score x.pid b k j ch) o (x.pid, b, j) ∧ Mid X h c n Y j x m tr b s' L (v.put b k a') := by
  intro a' s'
  have A : Adds X.C s s' (.score x.pid b k j ch) o (x.pid, b, j) :=
    ⟨rfl, ok, rfl, rfl, rfl, rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, secret_put_map e rfl, secret_put_far⟩
  refine ⟨A, M.adds U A List.suffix_rfl (A.tabs M.tabs (.inl rfl) (fun y q => .inl ?_) (fun _ q => .inl q) nofun
    (fun pid b' k' j' t => ⟨rfl, rfl, rfl, secret_put_map (a' := a') e rfl ..⟩) nofun) nofun (by rintro _ _ _ _ _ ⟨⟩; exact st) (vault_put M.vault.1)
    fun b' q => M.vault.2 b' (by simpa [s', Mir.marked] using q)⟩
  by_cases c : (∀ pid b i sd, y ≠ .digest (.commit pid b i sd)) ∧ ∀ pid b i sd k, y ≠ .pad pid b i sd k
  · exact (A.hit c).1 q
  simp only [not_and_or, not_forall, not_not] at c
  rcases c with ⟨pid, b, i, sd, rfl⟩ | ⟨pid, b, i, sd, k, rfl⟩ <;> exact (A.hitSd.1 q).resolve_right (by simp)
theorem pledge (U : Unmoved) {sd calls} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.commit x.pid b j))
    (u : Unbound s Y j x.pid b)
    (kept : ∀ y ∈ s.book.calls, y ∈ calls ∨ (∃ sd, y = .digest (.commit x.pid b (Y.S j) sd)) ∨ ∃ sd k, y = .pad x.pid b (Y.S j) sd k)
    (miss : .digest (.commit x.pid b (Y.S j) sd) ∉ s.book.calls ∧ ∀ k, .pad x.pid b (Y.S j) sd k ∉ s.book.calls) :
    let z : Ora Γ := .other (.digest (.commit x.pid b (Y.S j) sd)); let s' := s.pledged x.pid b j sd (X.g z) calls
    Adds X.C s s' (.commit x.pid b j) () (x.pid, b, j) ∧
      Mid X h c n Y j x m tr b s' (⟨.mint z, X.g z⟩ :: L) { v with sd := update v.sd b sd } := by
  intro z s'
  have A : Adds X.C s s' (.commit x.pid b j) () (x.pid, b, j) :=
    ⟨rfl, ok, rfl, rfl, rfl, rfl, fun _ _ _ q => ⟨if_neg fun c => by cases c; exact q rfl, if_neg fun c => by cases c; exact q rfl⟩,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have e : s'.truth.sd x.pid b j = sd := if_pos rfl
  have un {sd} : ¬ s.Made (.digest (.commit x.pid b (Y.S j) sd)) := fun ⟨Y', e, j', e', q⟩ => by
    cases M.layout.symm.trans e; cases Y.S.injective e'; exact ok.1 q
  have t1 : s.book.table z = none := by_contra fun q => (M.tabs.calls _ q).elim miss.1 un
  have t2 (k) : s.book.table (.other (.pad x.pid b (Y.S j) sd k)) = none :=
    by_contra fun q => (M.tabs.calls _ q).elim (miss.2 k) (un (sd := sd))
  have made {sd} : s'.Made (.digest (.commit x.pid b (Y.S j) sd)) := ⟨Y, A.layout ▸ M.layout, j, rfl, _, List.mem_cons_self⟩
  refine ⟨A, M.adds U A (List.suffix_cons _ _) (A.tabs M.tabs (.inr ⟨_, rfl,
    A.hitSd.2 (.inr ⟨Y, M.layout, j, rfl, rfl, e, M.closed u⟩), fun u q => ?_, .inl ⟨_, _, _, _, rfl⟩⟩) (fun y q => ?_)
    (fun y q => (kept y q).imp_right ?_) ?_ (fun pid b' k' j' t => ⟨(A.cm _ _ _ ?_).2, rfl, rfl, rfl⟩) nofun) ?_ nofun M.vault.1
    fun b' q => ?_⟩
  · rcases M.tabs.covered _ _ q with c | ⟨y, c, q⟩
    · rw [t1] at c; cases c
    cases c
    obtain ⟨Y', e, j', e', q, -⟩ := q.resolve_right id
    exact un (sd := sd) ⟨Y', e, j', e', q⟩
  · by_cases c : (∀ pid b i sd, y ≠ .digest (.commit pid b i sd)) ∧ ∀ pid b i sd k, y ≠ .pad pid b i sd k
    · exact .inl ((A.hit c).1 q)
    simp only [not_and_or, not_forall, not_not] at c
    rcases c with ⟨pid, b, i, sd, rfl⟩ | ⟨pid, b, i, sd, k, rfl⟩ <;> refine (A.hitSd.1 q).imp_right ?_ <;>
      rintro ⟨Y', e', j', rfl, ⟨⟩, rfl, -⟩ <;> cases M.layout.symm.trans e' <;> rw [e]
    exacts [t1, t2 k]
  · rintro (⟨_, rfl⟩ | ⟨sd, _, rfl⟩)
    exacts [made, made (sd := sd)]
  · rintro _ _ _ ⟨⟩ Y' e'
    cases M.layout.symm.trans e'
    simp only [s', Mir.pledged, if_true]; exact List.mem_cons_self
  · rintro ⟨⟩; exact ok.1 (M.twist_commit t)
  · rintro _ _ _ ⟨⟩ ct Y' e'
    cases M.layout.symm.trans (Ledger.place_layout e'); exact u ct e'
  · by_cases c : b' = b
    · subst c; rw [e]; exact update_self ..
    · rw [(A.cm _ _ _ (by simp [Ne.symm c])).2, ← M.vault.2 b' (by simpa [s', Mir.pledged, c] using q)]; exact update_of_ne c ..
end Mid
end Pingo.Game
