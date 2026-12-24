-- Counterpart under static corruption: `MoulinHelped.Proof.PostAgree`.
import Moulin.Proof.Majority.Early.Mix
import MoulinHelped.Adaptive.Static.Proof.Invariants.Grow
import MoulinHelped.Adaptive.Static.Proof.PostBack
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
universe u
variable {G : Setup} {m : Type → Type u} [Monad m] [LawfulMonad m] {ρ : Task G → Plan}

def Beside (w w' : World G) : Prop := w'.committed = w.committed ∧ w.tables <:+ w'.tables
def FirstAgrees (μ : Mode G m) (g : World G → PrepRun G → PrepResult G → m (Party G → OutputShares)) (w : World G) : Prop :=
  ∀ w' a κ I, Beside w w' → a.transcript.sid = some I → w'.committed.lookup I = none → g w' a κ = μ.firstCommit w' a κ
variable {μ : Mode G m} {g : World G → PrepRun G → PrepResult G → m (Party G → OutputShares)} {w : World G}

theorem pass_first (hg : FirstAgrees μ g w) {w₂ : World G} (hb : Beside w w₂) (b : PrepRun G) (κ : PrepResult G) :
    w₂.commit { μ with firstCommit := g } b κ = w₂.commit μ b κ := by
  cases hI : b.transcript.sid with
  | none => rw [pass_none (μ := { μ with firstCommit := g }) (w := w₂) hI, pass_none (μ := μ) (w := w₂) hI]
  | some I =>
    rw [pass_eq (μ := { μ with firstCommit := g }) (w := w₂) hI, pass_eq (μ := μ) (w := w₂) hI]
    unfold World.firstAt
    split_ifs with h
    · rfl
    · have e : g w₂ b κ = μ.firstCommit w₂ b κ := hg w₂ b κ I hb hI (Option.not_isSome_iff_eq_none.1 h)
      show (_ <$> g w₂ b κ) >>= _ = _
      rw [e]
theorem settle_first (hg : FirstAgrees μ g w) {w₁ : World G} (hb : Beside w w₁) (c : ℕ) (b : PrepRun G)
    (fl : PreCommit G (PrepResult G)) : w₁.settle { μ with firstCommit := g } c b fl = w₁.settle μ c b fl := by
  cases fl with
  | done κ =>
    rw [settle_done, settle_done]
    refine pass_first hg ?_ _ _
    exact ⟨hb.1, hb.2⟩
  | _ => rfl
theorem answer_first (hg : FirstAgrees μ g w) (x : Move G) : answer ρ { μ with firstCommit := g } x w = answer ρ μ x w := by
  cases x with
  | reply c r p =>
    cases hc : w.runs[c]? with
    | none =>
      have hh : w.hears c r p = none := by simp [World.hears, hc]
      rw [answer_reply_none (μ := { μ with firstCommit := g }) _ _ hh, answer_reply_none (μ := μ) _ _ hh]
    | some a =>
      cases hh : w.hears c r p with
      | none => rw [answer_reply_none (μ := { μ with firstCommit := g }) _ _ hh, answer_reply_none (μ := μ) _ _ hh]
      | some y =>
        cases y with
        | inl x => rw [answer_reply_word (μ := { μ with firstCommit := g }) _ _ hc hh, answer_reply_word (μ := μ) _ _ hc hh]
        | inr fl =>
          rw [answer_reply (μ := { μ with firstCommit := g }) _ _ hc hh, answer_reply (μ := μ) _ _ hc hh]
          have cont (w₁ : World G) (hb : Beside w w₁) :
              ((if Draws a then ({ μ with firstCommit := g } : Mode G m).dither w₁ (took a r) else pure a.own.2) >>= fun v =>
                w₁.settle { μ with firstCommit := g } c (heard a r p v) fl) =
              ((if Draws a then μ.dither w₁ (took a r) else pure a.own.2) >>= fun v => w₁.settle μ c (heard a r p v) fl) :=
            bind_congr fun v => settle_first hg hb c _ fl
          unfold World.drawn
          cases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with
          | none => dsimp only; rw [pure_bind, pure_bind]; exact cont w ⟨rfl, List.suffix_refl _⟩
          | some I =>
            dsimp only
            by_cases hl : (List.lookup I w.tables).isSome
            · rw [if_pos hl, pure_bind, pure_bind]; exact cont w ⟨rfl, List.suffix_refl _⟩
            · rw [if_neg hl, bind_map_left, bind_map_left]
              exact bind_congr fun T => cont _ ⟨rfl, List.suffix_cons _ _⟩
  | start j t => rw [answer_start, answer_start]
  | abort c => rw [answer_stop, answer_stop]
  | look => rfl
  | online x => rfl
theorem idxOf_unique {l : List (SessionId G)} {I I' : SessionId G} {n : ℕ} (h : l.idxOf? I = some n) (h' : l.idxOf? I' = some n) : I = I' := by
  simp only [List.idxOf?, List.findIdx?_eq_some_iff_getElem, beq_iff_eq] at h h'
  obtain ⟨hn, e, -⟩ := h
  obtain ⟨hn', e', -⟩ := h'
  exact e.symm.trans e'
theorem lookup_ne_none {V : Type} {l : List (SessionId G × V)} {I : SessionId G} (h : I ∈ l.map (·.1)) : l.lookup I ≠ none := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    by_cases e : I = x1
    · subst e; simp [List.lookup]
    · have : (I == x1) = false := by simpa using e
      simp only [List.lookup, this]
      exact ih (by simpa [e] using h)
theorem agreeing_of (hK : Keeps) : Agreeing := by
  intro G α ρ U pay k f₁ f₂ hG hρ agree ω w s A e hp
  have keep := hK G ρ hG hρ
  have stay (x : Move G) (z : World G × U.σ) (hz : z.1.Sane ρ ∧ z.1.PassedAt k) :
      ∀ r ∈ (step ρ ((withFirst ρ f₂).given k ω) x z).support, r.2.1.Sane ρ ∧ r.2.1.PassedAt k := by
    intro r hr
    have mv := keep.2.2 U _ x z r hr
    refine ⟨keep.2.1 x _ _ hz.1 mv, ?_⟩
    have gr := grows_move hG hρ hz.1 mv
    obtain ⟨I, hI, hk⟩ := hz.2
    refine ⟨I, ?_, idxOf_suffix gr.tables hk⟩
    exact List.Sublist.subset (List.IsPrefix.sublist (List.IsPrefix.map _ gr.passed)) hI
  have same (x : Move G) (z : World G × U.σ) (hz : z.1.Sane ρ ∧ z.1.PassedAt k) :
      step ρ ((withFirst ρ f₁).given k ω) x z = step ρ ((withFirst ρ f₂).given k ω) x z := by
    have hg : FirstAgrees ((withFirst ρ f₁).given k ω) f₂ z.1 := by
      intro w' a κ I hb hI hl
      obtain ⟨I₀, hI₀, hk⟩ := hz.2
      refine (agree w' a κ fun t => ?_).symm
      simp only [World.index, hI, Option.bind_some] at t
      have := idxOf_unique t (idxOf_suffix hb.2 hk)
      subst this
      exact lookup_ne_none (hb.1 ▸ hI₀) hl
    unfold step
    rw [← answer_first hg x]
    rfl
  exact MoulinMajority.Check.val_agree (fun a z => pay a z.2) (fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.PassedAt k)
    (fun x z hz r hr => stay x z hz r hr) (fun x z hz => same x z hz) A (w.put k ω, s)
    ⟨(show (w.put k ω).Sane ρ from e), (passedAt_put k ω).2 hp⟩
end MoulinHelped.Adaptive
