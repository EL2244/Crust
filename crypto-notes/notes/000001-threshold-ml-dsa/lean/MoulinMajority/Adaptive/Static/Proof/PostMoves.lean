-- Counterpart under static corruption: `MoulinMajority.Proof.PostMoves`.
import MoulinMajority.Adaptive.Static.Proof.PostReplyB
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {f₁ f₂ : First U} {w : World G} {s : U.σ}

theorem atPass_put (ω : Draw G) (x : Move G) : AtPass k x (w.put k ω) ↔ AtPass k x w := by
  simp only [AtPass, post_put_get, Option.map_eq_some_iff, put_index, put_passed, put_tags]
  refine exists_congr fun c => exists_congr fun r => exists_congr fun p => ⟨fun ⟨a', κ, e, ⟨a, h, ha⟩, i, n, t⟩ => ?_,
    fun ⟨a, κ, e, h, i, n, t⟩ => ⟨_, κ, e, ⟨a, h, rfl⟩, by simpa using i, by simpa using n, ?_⟩⟩
  · subst ha
    refine ⟨a, κ, e, h, by simpa using i, by simpa using n, ?_⟩
    rw [take_putRun] at t
    simpa [put_apart, apart_putRun] using t
  · rw [take_putRun]
    simpa [put_apart, apart_putRun] using t
theorem mem_of_lookup {l : List (SessionId G × (Party G → OutputShares))} {I : SessionId G} {v : Party G → OutputShares} (h : l.lookup I = some v) :
    I ∈ l.map (·.1) := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases e : I = a1
    · subst e; simp
    · have : (I == a1) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)
theorem hears_some {c : ℕ} {r : Broadcast G} {p : Private G} {y : Response G ⊕ PreCommit G (PrepResult G)} (h : w.hears c r p = some y) :
    ∃ a, w.runs[c]? = some a ∧ (a.transcript.past.length ≠ 0 → a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some y) ∧
      (∀ fl, y = .inr fl → a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some y) := by
  unfold World.hears at h
  cases hc : w.runs[c]? with
  | none => simp [hc] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    cases ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with
    | none => simp [hc, ht] at h
    | some y' =>
      simp only [hc, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      refine ⟨fun hn => by rw [if_neg fun t => hn t.1] at h; rw [h], fun fl e => ?_⟩
      split_ifs at h with q
      · subst e; cases h
      · rw [h]
theorem form_reply (hG : G.Ok) (l₁ : f₁.Local k) (l₂ : f₂.Local k)
    (agree : ∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) (hw : w.Tidy ρ) (c : ℕ) (r : Broadcast G) (p : Private G)
    (hx : ¬ AtPass k (.reply c r p) w) (hs : ¬ w.Shut k) : Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  cases hh : w.hears c r p with
  | none => exact form_reply_none hh
  | some y =>
    obtain ⟨a, hc, -, ht⟩ := hears_some hh
    cases y with
    | inl x => exact form_reply_word hc hh
    | inr fl =>
      have ht := ht fl rfl
      by_cases hd : ∃ κ, fl = .done κ
      · obtain ⟨κ, rfl⟩ := hd
        obtain ⟨kk, s₀, b₀, hk, -, -, e⟩ := take_inr.1 ht
        have h2 : 2 ≤ a.transcript.past.length := by
          by_contra h2
          obtain ⟨s', k', e'⟩ := early_fly hw hc (by omega) hk r (if s₀.spread then p.received false else r.list)
          rw [← e] at e'; cases e'
        have hi : w.index a.transcript ≠ some k := by
          intro hi
          by_cases hpass : ∀ I ∈ a.transcript.sid, w.committed.lookup I = none
          · exact hx ⟨c, r, p, a, κ, rfl, hc, hi, hpass, ht⟩
          · simp only [not_forall] at hpass
            obtain ⟨I, hI, hl⟩ := hpass
            refine hs (.inr ⟨I, ?_, ?_⟩)
            · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hl
              exact mem_of_lookup hv
            · rw [World.index, hI, Option.bind_some] at hi; exact hi
        exact form_reply_pass hw l₁ l₂ agree hc hh hi h2
      · exact form_reply_go hG hw hc hh fun κ e => hd ⟨κ, e⟩
theorem form_exists (hG : G.Ok) (hρ : Fitting ρ) (l₁ : f₁.Local k) (l₂ : f₂.Local k)
    (agree : ∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) (hw : w.Tidy ρ) (x : Move G) (hx : ¬ AtPass k x w)
    (hs : ¬ w.Shut k) : Nonempty (MoveForm ρ U k f₁ f₂ x w s) := by
  cases x with
  | start j t => exact form_start j t
  | reply c r p => exact form_reply hG l₁ l₂ agree hw c r p hx hs
  | abort c => exact form_stop hw c
  | look => exact form_look
  | online y => exact form_after y
theorem splitting_of (hK : Keeps) : Splitting := by
  intro G ρ U k f₁ f₂ hG hρ l₁ l₂ agree x ⟨w₀, s⟩ hx hs
  by_cases some : ∃ ω₀, w₀.Explains ρ k ω₀
  · obtain ⟨ω₀, e₀⟩ := some
    have F := form_exists (s := s) hG hρ l₁ l₂ agree e₀.toTidy x (by rwa [atPass_put]) (by rwa [shut_put])
    exact splits_of_form hK hG hρ e₀ F.some
  · exact ⟨_, step ρ (withFirst ρ f₁) x (w₀, s), fun _ ζ => ζ, fun ω e => absurd ⟨ω, e⟩ some,
      fun _ _ ω e => absurd ⟨ω, e⟩ some⟩
end MoulinMajority.Adaptive
