import GyreHelped.Engine.Statement.Check
/-! # Rules for plans run on inputs, and for soundness off bad coins

A plan reads one input at each node. These lemmas run plans on lists of inputs, and give rules, node by node, for the
property `Safe`: there are bad sets of coins, within each coin node's budget, such that a run that passes, with true lists and no
bad coin, gives a property of its result. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

namespace Plan
variable {κ : ℕ} {S α : Type}
@[simp] theorem run_nil (c : Plan κ S α) : c.run [] = c := rfl
@[simp] theorem run_cons (c : Plan κ S α) (e : Input κ) (V : List (Input κ)) : c.run (e :: V) = (c.after e).run V := rfl
theorem run_append (c : Plan κ S α) (V W : List (Input κ)) : c.run (V ++ W) = (c.run V).run W := by
  simp [run, List.foldl_append]
@[simp] theorem after_stop (e : Input κ) : (Plan.stop : Plan κ S α).after e = .stop := by cases e <;> rfl
@[simp] theorem run_stop (V : List (Input κ)) : (Plan.stop : Plan κ S α).run V = .stop := by
  induction V with
  | nil => rfl
  | cons e V ih => simp [ih]
@[simp] theorem after_pass (a : α) (e : Input κ) : (Plan.pass a : Plan κ S α).after e = .stop := by cases e <;> rfl
theorem run_pass_eq {a b : α} {V : List (Input κ)} (h : (Plan.pass a : Plan κ S α).run V = .pass b) : V = [] ∧ a = b := by
  cases V with
  | nil => exact ⟨rfl, by simpa using h⟩
  | cons e V => simp at h
theorem stop_ne_pass {a : α} : (Plan.stop : Plan κ S α) ≠ .pass a := fun h => by cases h
@[simp] theorem after_show_shown (v : List (Show S)) (k : List (Fin κ → Fq) → Plan κ S α) (o : List (Fin κ → Fq)) :
    (Plan.show v k).after (.shown o) = if o.length = v.length then k o else .stop := rfl
@[simp] theorem after_list_listed (v : List (S × ℕ)) (k : List Fq[X] → Plan κ S α) (ps : List Fq[X]) :
    (Plan.list v k).after (.listed ps) = if ps.length = v.length then k ps else .stop := rfl
@[simp] theorem after_sealed_sealed (v : List (S × ℕ)) (k : List Fq[X] → Plan κ S α) (ps : List Fq[X]) :
    (Plan.sealed v k).after (.sealed ps) = if ps.length = v.length then k ps else .stop := rfl
@[simp] theorem after_coin_coin (t : Tag) (k : Ext Fq → Plan κ S α) (r : Ext Fq) : (Plan.coin t k).after (.coin r) = k r := rfl
@[simp] theorem after_echo_echoed (k : Plan κ S α) : (Plan.echo k).after .echoed = k := rfl
@[simp] theorem after_take_taken (k : Plan κ S α) : (Plan.take k).after .taken = k := rfl
@[simp] theorem after_deal_dealt (r c : ℕ) (k : Plan κ S α) : (Plan.deal r c k).after .dealt = k := rfl
end Plan

theorem prefix_cons_iff {β : Type} {V₀ : List β} {e e' : β} {V : List β} :
    V₀ ++ [e] <+: e' :: V ↔ (V₀ = [] ∧ e = e') ∨ ∃ V₁, V₀ = e' :: V₁ ∧ V₁ ++ [e] <+: V := by
  constructor
  · rintro ⟨t, ht⟩
    cases V₀ with
    | nil => left; simp at ht; exact ⟨rfl, ht.1⟩
    | cons x V₁ =>
      right
      simp only [List.cons_append, List.cons.injEq] at ht
      exact ⟨V₁, by rw [ht.1], ⟨t, ht.2⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨V₁, rfl, t, ht⟩)
    · exact ⟨V, rfl⟩
    · exact ⟨t, by simp [← ht]⟩

variable {κ : ℕ} {α : Type}

/-- The premises along inputs: each list is answered by polynomials with its lanes, and no coin is bad. -/
def Pre (c : Plan κ (Fin κ → Fq) α) (bad : List (Input κ) → Finset (Ext Fq)) (V : List (Input κ)) : Prop :=
  (∀ V₀ ps, V₀ ++ [.listed ps] <+: V → (c.run V₀).ListTrue ps) ∧ (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀)
theorem Pre.cons {c : Plan κ (Fin κ → Fq) α} {bad} {e : Input κ} {V : List (Input κ)} (h : Pre c bad (e :: V)) :
    Pre (c.after e) (fun W => bad (e :: W)) V :=
  ⟨fun V₀ ps hp => by simpa using h.1 (e :: V₀) ps (by simpa using hp),
   fun V₀ r hp => h.2 (e :: V₀) r (by simpa using hp)⟩
theorem Pre.first_list {c : Plan κ (Fin κ → Fq) α} {bad} {ps} {V : List (Input κ)} (h : Pre c bad (.listed ps :: V)) :
    c.ListTrue ps := by simpa using h.1 [] ps (by simp)
theorem Pre.first_coin {c : Plan κ (Fin κ → Fq) α} {bad} {r} {V : List (Input κ)} (h : Pre c bad (.coin r :: V)) :
    r ∉ bad [] := h.2 [] r (by simp)

/-- Off bad coins within each coin node's budget (with `off` shows before), a pass gives `P` of its result. -/
def Safe (off : ℕ) (P : α → Prop) (c : Plan κ (Fin κ → Fq) α) : Prop :=
  ∃ bad : List (Input κ) → Finset (Ext Fq), (∀ V, #(bad V) ≤ (c.run V).budget (off + showCount V)) ∧
    ∀ V a, c.run V = .pass a → Pre c bad V → P a

/-- The count of shows that one input opens. -/
def Input.shows : Input κ → ℕ | .shown o => o.length | _ => 0
theorem showCount_cons (e : Input κ) (V : List (Input κ)) : showCount (e :: V) = e.shows + showCount V := by
  cases e <;> rfl
@[simp] theorem showCount_nil : showCount ([] : List (Input κ)) = 0 := rfl
@[simp] theorem budget_stop (n : ℕ) : (Plan.stop : Plan κ (Fin κ → Fq) α).budget n = 0 := rfl
theorem Safe.mono {off : ℕ} {P Q : α → Prop} {c : Plan κ (Fin κ → Fq) α} (h : Safe off P c) (hPQ : ∀ a, P a → Q a) :
    Safe off Q c := let ⟨bad, hb, hp⟩ := h; ⟨bad, hb, fun V a h1 h2 => hPQ a (hp V a h1 h2)⟩
theorem safe_stop (off : ℕ) (P : α → Prop) : Safe off P (.stop : Plan κ (Fin κ → Fq) α) :=
  ⟨fun _ => ∅, fun V => by simp, fun V a h _ => by simp at h⟩
theorem safe_pass (off : ℕ) {P : α → Prop} {a : α} (h : P a) : Safe off P (.pass a : Plan κ (Fin κ → Fq) α) := by
  refine ⟨fun _ => ∅, fun V => by simp, fun V b hr _ => ?_⟩
  obtain ⟨-, rfl⟩ := Plan.run_pass_eq hr
  exact h
theorem safe_ite {off : ℕ} {P : α → Prop} {p : Prop} [Decidable p] {c d : Plan κ (Fin κ → Fq) α}
    (hc : p → Safe off P c) (hd : ¬ p → Safe off P d) : Safe off P (if p then c else d) := by
  by_cases h : p
  · rw [if_pos h]; exact hc h
  · rw [if_neg h]; exact hd h

/-- A node that reads one input of a fixed kind and goes on to `k`, counting `m` shows. -/
theorem safe_step {off m : ℕ} {P : α → Prop} {c k : Plan κ (Fin κ → Fq) α} (e : Input κ) (hc : ∀ a, c ≠ .pass a)
    (hb : c.budget off = 0) (he : c.after e = k) (hoth : ∀ e', e' ≠ e → c.after e' = .stop)
    (hm : e.shows = m) (h : Safe (off + m) P k) : Safe off P c := by
  obtain ⟨bad, hbad, hp⟩ := h
  refine ⟨fun V => match V with | e' :: V' => if e' = e then bad V' else ∅ | [] => ∅, fun V => ?_, fun V a hr hpre => ?_⟩
  · rcases V with _ | ⟨e', V'⟩
    · simp
    · by_cases h : e' = e
      · simp only [if_pos h]
        rw [Plan.run_cons, h, he, showCount_cons, hm, ← add_assoc]
        exact hbad V'
      · simp [if_neg h, hoth e' h]
  · rcases V with _ | ⟨e', V'⟩
    · exact absurd hr (hc a)
    · by_cases h : e' = e
      · subst h
        have h2 := hpre.cons
        rw [he] at h2
        rw [Plan.run_cons, he] at hr
        exact hp V' a hr (by simpa using h2)
      · rw [Plan.run_cons, hoth e' h, Plan.run_stop] at hr; exact absurd hr Plan.stop_ne_pass

theorem safe_echo {off : ℕ} {P : α → Prop} {k : Plan κ (Fin κ → Fq) α} (h : Safe off P k) : Safe off P (.echo k) :=
  safe_step (k := k) (m := 0) .echoed (fun _ h => by cases h) rfl rfl
    (fun e' he => by cases e' <;> first | rfl | exact absurd rfl he) rfl (by simpa using h)
theorem safe_take {off : ℕ} {P : α → Prop} {k : Plan κ (Fin κ → Fq) α} (h : Safe off P k) : Safe off P (.take k) :=
  safe_step (k := k) (m := 0) .taken (fun _ h => by cases h) rfl rfl
    (fun e' he => by cases e' <;> first | rfl | exact absurd rfl he) rfl (by simpa using h)
theorem safe_deal {off r c : ℕ} {P : α → Prop} {k : Plan κ (Fin κ → Fq) α} (h : Safe off P k) : Safe off P (.deal r c k) :=
  safe_step (k := k) (m := 0) .dealt (fun _ h => by cases h) rfl rfl
    (fun e' he => by cases e' <;> first | rfl | exact absurd rfl he) rfl (by simpa using h)
theorem safe_show {off : ℕ} {P : α → Prop} {v : List (Show (Fin κ → Fq))} {k : List (Fin κ → Fq) → Plan κ (Fin κ → Fq) α}
    (h : ∀ o : List (Fin κ → Fq), o.length = v.length → Safe (off + o.length) P (k o)) : Safe off P (.show v k) := by
  choose bad hb hp using fun o : {o : List (Fin κ → Fq) // o.length = v.length} => h o.1 o.2
  refine ⟨fun V => match V with
    | .shown o :: V' => if ho : o.length = v.length then bad ⟨o, ho⟩ V' else ∅
    | _ => ∅, fun V => ?_, fun V a hr hpre => ?_⟩
  · rcases V with _ | ⟨e, V'⟩
    · simp
    · cases e with
      | shown o =>
        by_cases ho : o.length = v.length
        · simp only [dif_pos ho, Plan.run_cons, Plan.after, if_pos ho, showCount_cons, Input.shows]
          rw [← add_assoc]; exact hb ⟨o, ho⟩ V'
        · simp [ho, Plan.after]
      | _ => simp [Plan.after]
  · rcases V with _ | ⟨e, V'⟩
    · simp at hr
    · cases e with
      | shown o =>
        by_cases ho : o.length = v.length
        · have h2 := hpre.cons
          simp only [Plan.after_show_shown, if_pos ho] at h2
          simp only [Plan.run_cons, Plan.after_show_shown, if_pos ho] at hr
          exact hp ⟨o, ho⟩ V' a hr (by simpa [dif_pos ho] using h2)
        · simp [Plan.after, ho] at hr
      | _ => simp [Plan.after] at hr
theorem safe_list {off : ℕ} {P : α → Prop} {v : List ((Fin κ → Fq) × ℕ)} {k : List Fq[X] → Plan κ (Fin κ → Fq) α}
    (h : ∀ ps, LanesOf v ps → Safe off P (k ps)) : Safe off P (.list v k) := by
  choose bad hb hp using fun ps : {ps : List Fq[X] // LanesOf v ps} => h ps.1 ps.2
  refine ⟨fun V => match V with
    | .listed ps :: V' => if hl : LanesOf v ps then bad ⟨ps, hl⟩ V' else ∅
    | _ => ∅, fun V => ?_, fun V a hr hpre => ?_⟩
  · rcases V with _ | ⟨e, V'⟩
    · simp
    · cases e with
      | listed ps =>
        by_cases hl : LanesOf v ps
        · simp only [dif_pos hl, Plan.run_cons, Plan.after, if_pos hl.1, showCount_cons, Input.shows, zero_add]
          exact hb ⟨ps, hl⟩ V'
        · simp only [dif_neg hl, card_empty]; exact Nat.zero_le _
      | _ => simp [Plan.after]
  · rcases V with _ | ⟨e, V'⟩
    · simp at hr
    · cases e with
      | listed ps =>
        have hl : LanesOf v ps := hpre.first_list
        have h2 := hpre.cons
        simp only [Plan.after_list_listed, if_pos hl.1] at h2
        simp only [Plan.run_cons, Plan.after_list_listed, if_pos hl.1] at hr
        exact hp ⟨ps, hl⟩ V' a hr (by simpa [dif_pos hl] using h2)
      | _ => simp [Plan.after] at hr
theorem safe_coin {off : ℕ} {P : α → Prop} {tag : Tag} {k : Ext Fq → Plan κ (Fin κ → Fq) α} {Q : Ext Fq → α → Prop}
    (B : Finset (Ext Fq)) (hB : #B ≤ (Plan.coin tag k).budget off) (h : ∀ r, Safe off (Q r) (k r))
    (hP : ∀ r ∉ B, ∀ a, Q r a → P a) : Safe off P (.coin tag k) := by
  choose bad hb hp using h
  refine ⟨fun V => match V with
    | [] => B
    | .coin r :: V' => bad r V'
    | _ => ∅, fun V => ?_, fun V a hr hpre => ?_⟩
  · rcases V with _ | ⟨e, V'⟩
    · simpa using hB
    · cases e with
      | coin r =>
        simp only [Plan.run_cons, Plan.after, showCount_cons, Input.shows, zero_add]
        exact hb r V'
      | _ => simp [Plan.after]
  · rcases V with _ | ⟨e, V'⟩
    · simp at hr
    · cases e with
      | coin r =>
        have hr0 : r ∉ B := by simpa using hpre.first_coin
        have h2 := hpre.cons
        simp only [Plan.after_coin_coin] at h2
        simp only [Plan.run_cons, Plan.after_coin_coin] at hr
        exact hP r hr0 a (hp r V' a hr (by simpa using h2))
      | _ => simp [Plan.after] at hr
end GyreHelped.Engine
