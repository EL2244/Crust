import ExactSeeds.Proof.GuessRunStep
/-! # A step of a simulated run reads little of an accepted plan -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Online
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain law_bind law_map law_pure law_ret law_draw)
open scoped BigOperators ENNReal

section Moves
variable {st st' : State Plan} {x : Ask} {τ : ℕ}
theorem Moves.length (h : Moves st x st') : st'.attempts.length ≤ st.attempts.length + x.isAttempt.toNat := by
  cases h <;> simp [State.put, Ask.isAttempt]
theorem Moves.log (h : Moves st x st') {e : Bytes × Option Sig} (he : e ∈ st.log) : e ∈ st'.log := by
  cases h <;> simp [State.put, he]
/-- After its message an attempt keeps its plan and its message. -/
theorem Moves.keep (h : Moves st x st') {p : Plan} {g : Stage} {m : Bytes} (e : st.attempts[τ]? = some ⟨p, g, m⟩)
    (hg : g ≠ .ready) : ∃ g', st'.attempts[τ]? = some ⟨p, g', m⟩ ∧ g' ≠ .ready ∧ (GuessLate g → GuessLate g') := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  cases h with
  | same => exact ⟨g, e, hg, id⟩
  | fresh => exact ⟨g, (List.getElem?_append_left lt).trans e, hg, id⟩
  | carry i r hr =>
    simp only [List.getElem?_append_left (show τ < (st.attempts.set i _).length by simpa using lt)]
    by_cases c : i = τ
    · subst c
      obtain rfl := Option.some.inj (hr.symm.trans e)
      exact ⟨.closed, List.getElem?_set_self lt, by simp, fun _ => trivial⟩
    · exact ⟨g, (List.getElem?_set_ne c).trans e, hg, id⟩
  | next _ i p' g1 g' m' more hr h1 h2 =>
    by_cases c : i = τ
    · subst c
      cases Option.some.inj (hr.symm.trans e)
      exact ⟨g', List.getElem?_set_self lt, h1, h2⟩
    · exact ⟨g, (List.getElem?_set_ne c).trans e, hg, id⟩
  | top i p' m' p'' msg hr =>
    by_cases c : i = τ
    · subst c
      cases Option.some.inj (hr.symm.trans e)
      exact absurd rfl hg
    · exact ⟨g, (List.getElem?_set_ne c).trans e, hg, id⟩
/-- An attempt gets a signature only with its message. -/
theorem Moves.unsigned (h : Moves st x st') (e : ∀ r, st.attempts[τ]? = some r → r.hidden.sig = none)
    (hx : ¬ ∃ msg p m, x = .top τ msg ∧ st.attempts[τ]? = some ⟨p, .ready, m⟩) :
    ∀ r, st'.attempts[τ]? = some r → r.hidden.sig = none := by
  have app (l : List (Rec Plan)) (hl : ∀ r, l[τ]? = some r → r.hidden.sig = none) (r : Rec Plan)
      (hr : (l ++ [(⟨.blank, .ready, []⟩ : Rec Plan)])[τ]? = some r) : r.hidden.sig = none := by
    rw [List.getElem?_append] at hr
    split_ifs at hr
    · exact hl r hr
    · rw [List.mem_singleton.1 (List.mem_of_getElem? hr)]; rfl
  have put (i : ℕ) (r' : Rec Plan) (h' : i = τ → r'.hidden.sig = none) (r : Rec Plan)
      (hr : (st.attempts.set i r')[τ]? = some r) : r.hidden.sig = none := by
    rw [List.getElem?_set] at hr
    split_ifs at hr with c
    · cases hr; exact h' c
    · exact e r hr
  cases h with
  | same => exact e
  | fresh => exact app _ e
  | carry i r hr => exact app _ (put _ _ fun c => e r (c ▸ hr))
  | next _ i p' g1 g' m' more hr h1 h2 => exact put _ _ fun c => e ⟨p', g1, m'⟩ (c ▸ hr)
  | top i p' m' p'' msg hr => exact put _ _ fun c => absurd ⟨msg, p', m', c ▸ rfl, c ▸ hr⟩ hx
end Moves

variable (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (signer : Bytes → Plain (Option Sig))

/-- A step that does not name attempt `τ` does not read it. -/
theorem blind_ne {τ i : ℕ} (c : i ≠ τ) {st : State Plan} (lt : τ < st.attempts.length) (p : Plan) (x : Ask)
    (hx : x = .attempt (some i) ∨ x = .spoil i ∨ (∃ m, x = .top i m) ∨ (∃ l, x = .low i l) ∨ (∃ l, x = .nonce i l) ∨
      (∃ n, x = .window i n) ∨ x = .release i) :
    simHost H S L a t signer (.inr x) (swap τ p st) =
      (fun o => (o.1, swap τ p o.2)) <$> simHost H S L a t signer (.inr x) st := by
  rcases hx with rfl | rfl | ⟨m, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨n, rfl⟩ | rfl
  all_goals
    simp only [host, swap_ne c, swap_put_ne c]
    split
    rotate_left
    · rfl
  · split
    · simp only [simulated, pure_bind, map_pure, swap, modify_set_ne _ c, modify_append _ _ (show τ < (st.attempts.set i _).length by simpa using lt)]
    · rfl
  · simp only [map_bind, map_pure]
  · simp only [map_bind, map_pure]
  · simp only [map_bind, map_pure]
  · simp only [map_bind, map_pure]
  · split
    · simp only [map_bind, map_pure]
    · rfl
  · rfl

/-- The two plans show the same before the low part opens. -/
def Agree (p p0 : Plan) : Prop := p.w1 = p0.w1 ∧ p.low = p0.low ∧ p.nonce = p0.nonce
/-- The steps that read more of a plan: the opening of its low part, and its release. -/
def Reads (τ : ℕ) (x : Ask) (g : Stage) : Prop :=
  (∃ n, x = .window τ n ∧ g = .nonce true true ∧ ∀ k, 0 ≤ n k ∧ n k ≤ S.f * 1023) ∨ (x = .release τ ∧ g = .opened true)

theorem blind {τ : ℕ} {st : State Plan} {p p0 : Plan} {g : Stage} {m : Bytes} (e : st.attempts[τ]? = some ⟨p0, g, m⟩)
    (hg : g ≠ .ready) (ag : Agree p p0) (x : Ask) (hx : ¬ Reads S τ x g) :
    simHost H S L a t signer (.inr x) (swap τ p st) =
      (fun o => (o.1, swap τ p o.2)) <$> simHost H S L a t signer (.inr x) st := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have e' := swap_at e p
  obtain ⟨a1, a2, a3⟩ := ag
  rcases x with (_ | i) | i | ⟨i, msg⟩ | ⟨i, lie⟩ | ⟨i, lie⟩ | ⟨i, n⟩ | i
  · simp only [host, simulated, pure_bind, map_pure, swap, modify_append _ _ lt]
  all_goals
    by_cases c : i = τ
    swap
    · exact blind_ne H S L a t signer c lt p _ (by simp)
    subst c
    simp only [host, e, e']
  · split
    · simp only [simulated, pure_bind, map_pure, swap, ← modify_append _ _ (show i < (st.attempts.set i _).length by simpa using lt), ← modify_set_self]
    · rfl
  · rcases g with _ | _ | b | ⟨b, d⟩ | b | _
    · exact absurd rfl hg
    all_goals rfl
  · rcases g with _ | _ | b | ⟨b, d⟩ | b | _
    · exact absurd rfl hg
    all_goals rfl
  · rcases g with _ | _ | b | ⟨b, d⟩ | b | _
    case topped => simp only [simulated, a1, a2, map_bind, map_pure, swap_put i p p0]
    all_goals rfl
  · rcases g with _ | _ | b | ⟨b, d⟩ | b | _
    case low => simp only [simulated, a3, map_bind, map_pure, swap_put i p p0]
    all_goals rfl
  · rcases g with _ | _ | b | ⟨_ | _, _ | _⟩ | b | _
    case nonce.true.false =>
      simp only [simulated, opening, Bool.false_eq_true, false_and, if_false]
      split
      · simp only [map_bind, map_pure, swap_put i p p0]
      · rfl
    case nonce.true.true =>
      simp only
      rw [if_neg fun h => hx (.inl ⟨n, rfl, rfl, h⟩), if_neg fun h => hx (.inl ⟨n, rfl, rfl, h⟩)]
      rfl
    all_goals rfl
  · rcases g with _ | _ | b | ⟨b, d⟩ | (_ | _) | _
    case opened.true => exact absurd (.inr ⟨rfl, rfl⟩) hx
    all_goals rfl
end ExactSeeds.Proof
