import MoulinHelped.Adaptive.Proof.MoreBoxedOne
/-! # The moves of closed rounds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

variable {k : ℕ} {σ' : OutputShares}

theorem pre_succ (p : d.Pre d') (lt : d.past.length < d'.past.length) : ∃ r, Transcript.Pre ⟨d.task, r :: d.past⟩ d' := by
  have : Bad := ⟨fun _ => False⟩
  have lt' : d'.past.length - (d.past.length + 1) < d'.past.length := by omega
  refine ⟨d'.past[d'.past.length - (d.past.length + 1)], lt, ?_⟩
  have e : d.past = d'.past.drop (d'.past.length - d.past.length) := congrArg Transcript.past p.2
  simp only [Transcript.upto, List.length_cons, Transcript.mk.injEq]
  refine ⟨p.t, ?_⟩
  rw [List.drop_eq_getElem_cons lt', show d'.past.length - (d.past.length + 1) + 1 = d'.past.length - d.past.length by omega, ← e]
theorem pred_before (d : Transcript G) : (pred d).Pre d := by
  refine ⟨by simp [pred], ?_⟩
  simp only [pred, Transcript.upto, List.length_tail, Transcript.mk.injEq, true_and]
  rcases d.past with _ | ⟨r, m⟩ <;> simp
theorem pred_length (d : Transcript G) : (pred d).past.length = d.past.length - 1 := List.length_tail
theorem Roster.mem (ro : Roster w) (hC : C ∈ crowds w) : (crowds w)[C.no]? = some C := by
  obtain ⟨no, h⟩ := List.getElem?_of_mem hC
  rw [(ro.one no C h).1, h]
theorem Chain.round' (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (cl : Cl d) (u : C.Under d) : Round C d := by
  obtain ⟨C', hC', r⟩ := ch.round d cl
  rwa [← ro.apart C hC C' hC' d u r.under]
theorem Round.three (r : Round C d) : 3 ≤ C.at d := r.short.1.2
theorem Round.low (ro : Roster w) (hC : C ∈ crowds w) (r : Round C d) (h : k ∈ C.ts d) : k < 32 :=
  (ro.one _ C (ro.mem hC)).2.2.2.2.2 k (r.tries.2.2 k h)
theorem Chain.down (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (cl : Cl d') (p : d.Pre d') (u : C.Under d) (h3 : 3 ≤ C.at d) : Cl d := by
  have : Bad := ⟨fun _ => False⟩
  obtain ⟨m, e⟩ : ∃ m, d'.past.length = d.past.length + m := ⟨d'.past.length - d.past.length, by have := p.1; omega⟩
  induction m generalizing d' with
  | zero => rwa [p.eq (.refl d') e.symm]
  | succ m ih =>
    have u' := u.of_pre p
    have l := u.length; have l' := u'.length
    have q : d.Pre (More.pred d') := ⟨by rw [pred_length]; omega, by rw [(pred_before d').upto (by rw [pred_length]; omega)]; exact p.2⟩
    exact ih (ch.pred d' cl C hC u' (by omega)) q (by rw [pred_length]; omega)
theorem Chain.top (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (cl : Cl d) (u : C.Under d) : ∃ d', Top Cl d' ∧ d.Pre d' := by
  have : Bad := ⟨fun _ => False⟩
  obtain ⟨m, e⟩ : ∃ m, C.at d + m = 6 := ⟨6 - C.at d, by have := (ch.round' ro hC cl u).most; omega⟩
  induction m generalizing d with
  | zero => exact ⟨d, ⟨cl, fun r c => by have := (ch.round' ro hC c (u.cons r)).most; rw [u.at_cons] at this; omega⟩, .refl d⟩
  | succ m ih =>
    by_cases h : ∃ r, Cl ⟨d.task, r :: d.past⟩
    · obtain ⟨r, c⟩ := h
      obtain ⟨d', top, p⟩ := ih c (u.cons r) (by rw [u.at_cons]; omega)
      exact ⟨d', top, (d.pre_cons r).trans p⟩
    · exact ⟨d, ⟨cl, fun r c => h ⟨r, c⟩⟩, .refl d⟩
theorem Top.last (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (top : Top Cl d) (u : C.Under d) (cl : Cl d') (p : d.Pre d') : d' = d := by
  have : Bad := ⟨fun _ => False⟩
  rcases p.1.eq_or_lt with e | lt
  · exact (p.eq (.refl d') e).symm
  · obtain ⟨r, q⟩ := pre_succ p lt
    exact absurd (ch.down hC cl q (u.cons r) (by rw [u.at_cons]; have := (ch.round' ro hC top.1 u).three; omega)) (top.2 r)
theorem Top.unique (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (top : Top Cl d) (top' : Top Cl d') (u : C.Under d) (u' : C.Under d')
    (h : k ∈ C.ts d) (h' : k ∈ C.ts d') : d' = d := by
  rcases le_total (C.at d) (C.at d') with le | le
  · exact top.last ro ch hC u top'.1 (ch.line d d' top.1 top'.1 C hC u u' k h h' le)
  · exact (top'.last ro ch hC u' top.1 (ch.line d' d top'.1 top.1 C hC u' u k h' h le)).symm
variable (g) in
/-- What the closed rounds add for attempt k. -/
def owedAt (Cl : Transcript G → Prop) (C : Crowd G) (l : List KeyState) (σ : OutputShares) (k : ℕ) : OutputShares :=
  if h : ∃ d, Top Cl d ∧ C.Under d ∧ k ∈ C.ts d then gain g C h.choose l σ k else 0
theorem owed_eq : owed g Cl C l σ = ∑ k : Fin 32, owedAt g Cl C l σ k := rfl
theorem owedAt_top (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (top : Top Cl d) (u : C.Under d) (h : k ∈ C.ts d) :
    owedAt g Cl C l σ k = gain g C d l σ k := by
  have e : ∃ d, Top Cl d ∧ C.Under d ∧ k ∈ C.ts d := ⟨d, top, u, h⟩
  rw [owedAt, dif_pos e, top.unique ro ch hC e.choose_spec.1 u e.choose_spec.2.1 h e.choose_spec.2.2]
theorem owedAt_none (h : ∀ d, Cl d → C.Under d → k ∉ C.ts d) : owedAt g Cl C l σ k = 0 := dif_neg fun ⟨d, top, u, m⟩ => h d top.1 u m
theorem owedAt_cases (P : OutputShares → Prop) (h0 : P 0) (h : ∀ d, Top Cl d → C.Under d → k ∈ C.ts d → P (gain g C d l σ k)) : P (owedAt g Cl C l σ k) := by
  unfold owedAt
  split_ifs with e
  exacts [h _ e.choose_spec.1 e.choose_spec.2.1 e.choose_spec.2.2, h0]

theorem owed_hidden (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (cl : Cl d) (under : C.Under d) :
    Hidden (mat g C.t) (rank C d) (owed g Cl C l σ - gains g C d l σ) := by
  have : Bad := ⟨fun _ => False⟩
  rw [owed_eq, gains, ← sum_sub_distrib]
  refine Hidden.sum _ fun k _ => ?_
  by_cases h : k.val ∈ C.ts d
  · obtain ⟨d', top, p⟩ := ch.top ro hC cl under
    have u' := under.of_pre p
    rw [owedAt_top ro ch hC top u' (Crowd.ts_pre p (ch.round' ro hC cl under).three ▸ h)]
    exact gain_pre p under (ch.round' ro hC top.1 u').most (by rw [rank, if_pos h]; exact min_le_right _ _)
  · rw [gain_off h, sub_zero]
    exact owedAt_cases _ .zero fun d' top u' _ => gain_hidden (ch.round' ro hC top.1 u').most (if_neg h)
theorem owed_loose (ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) :
    Hidden (mat g C.t) (loose Sx C.t C.no) (owed g Cl C l σ) ∧ Within C.t (fun k => C.told k ≠ none) (owed g Cl C l σ) := by
  rw [owed_eq]
  refine ⟨Hidden.sum _ fun k _ => owedAt_cases _ .zero fun d top u h => ?_, Within.sum _ fun k _ => owedAt_cases _ .zero fun d top u h => ?_⟩
  · have r := ch.round' ro hC top.1 u
    refine gain_hidden r.most ?_
    have b := r.short.1.1
    have off := (ch.off d top.1 C hC u k h).1
    generalize C.t = ta at b
    cases ta <;> first | exact if_neg off | cases b
  · have r := ch.round' ro hC top.1 u
    have ht : C.t.attempts ≠ 0 := by
      have b := r.short.1.1
      have ok := (ro.one _ C (ro.mem hC)).2.1
      revert b ok
      rcases C.t with _ | ⟨S, key, K, k, w', b⟩ | _ <;> intro b ok
      · cases b
      · have := ok.2.2.2.1; show K ≠ 0; omega
      · cases b
    unfold gain
    rcases base C l k with _ | b
    · exact .zero
    · exact after_within ht (r.tries.2.2 k h)
/-- The moves read the attempts as they were made, and the secrets at the attempts of the round. -/
theorem gains_congr (_r : Round C d) (hb : ∀ k < 32, base C l' k = base C l k) (hσ : ∀ k ∈ C.ts d, σ' (.nonce k) = σ (.nonce k)) :
    gains g C d l' σ' = gains g C d l σ := sum_congr rfl fun k _ => gain_congr (hb k k.2) (hσ k)
theorem owed_congr (_ro : Roster w) (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (hb : ∀ k < 32, base C l' k = base C l k)
    (hσ : ∀ k, ¬ Sx C.no k → σ' (.nonce k) = σ (.nonce k)) : owed g Cl C l' σ' = owed g Cl C l σ := by
  refine sum_congr rfl fun k _ => ?_
  split_ifs with e
  · exact gain_congr (hb k k.2) fun h => hσ k (ch.off _ e.choose_spec.1.1 C hC e.choose_spec.2.1 k h).1
  · rfl
end MoulinHelped.Adaptive.More
