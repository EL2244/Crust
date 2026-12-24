import QuorumLock.Proof.Hiding.SpanLocal
/-! # The span event along the ideal run -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

def outV (st : IdealState P) : Query P → P.Honest → Option (P.Slot × P.Msg)
  | .lock s i g _ => fun j => (Function.update (st.2.votes s) i (some g) j).map fun g' => (s, g')
  | _ => fun _ => none

open Classical in
noncomputable def indS (φ : P.Slot → P.Free) (T : P.Input → P.Salt × P.Payload) (e : P.Label → P.Salt × P.Payload) :
    Alg (Query P) (Answer P) Bool → IdealState P → (P.Slot × P.Msg → Fin P.K → P.F) →
      Alg (P.Slot × P.Msg) (Fin P.K → P.F) (P.Honest → Option (P.Slot × P.Msg))
  | .ret _, _, _ => .ret fun _ => none
  | .ask q k, st, ρ =>
    match qName q with
    | some a => .ask a fun h =>
        if SpanHit ⟨φ, Function.update ρ a h, T, e⟩ st [] q then .ret (outV st q)
        else indS φ T e (k (idealStep ⟨φ, Function.update ρ a h, T, e⟩ st q).1)
          (idealStep ⟨φ, Function.update ρ a h, T, e⟩ st q).2 (Function.update ρ a h)
    | none => indS φ T e (k (idealStep ⟨φ, ρ, T, e⟩ st q).1) (idealStep ⟨φ, ρ, T, e⟩ st q).2 ρ

variable (φ : P.Slot → P.Free) (T : P.Input → P.Salt × P.Payload) (e : P.Label → P.Salt × P.Payload)

theorem multCall_iff (q : Query P) : Query.MultCall q ↔ qName q ≠ none := by cases q <;> simp [Query.MultCall, qName]

theorem indS_bound : ∀ (B : Alg (Query P) (Answer P) Bool) (Q : ℕ) (st : IdealState P) (ρ : P.Slot × P.Msg → Fin P.K → P.F),
    B.Bound Query.MultCall Q → (indS φ T e B st ρ).Bound (fun _ => True) Q
  | .ret _, _, _, _, _ => by simp [indS]
  | .ask q k, Q, st, ρ, hb => by
    simp only [indS]
    cases hq : qName q with
    | none => exact indS_bound _ Q _ _ ((Alg.bound_ask.1 hb).2 (by rw [multCall_iff, hq]; simp) _)
    | some a =>
      obtain ⟨m, rfl, hk⟩ := (Alg.bound_ask.1 hb).1 (by rw [multCall_iff, hq]; simp)
      refine Alg.bound_ask_succ fun h => ?_
      split_ifs
      · exact Alg.bound_ret _ _ _
      · exact indS_bound _ m _ _ (hk _)

def GoodT (H : P.Slot × P.Msg → Fin P.K → P.F) (st : IdealState P)
    (t : Alg (P.Slot × P.Msg) (Fin P.K → P.F) (P.Honest → Option (P.Slot × P.Msg))) : Prop :=
  (∀ i a, t.run H i = some a → Voted st a ∨ a ∈ t.asked H) ∧
    ∃ t0, (Voted st t0 ∨ t0 ∈ t.asked H) ∧ (univ.filter fun i => t.run H i = some t0).card < P.D ∧
      tensor (D := P.D) (mult (H t0)) 0 ∈ Submodule.span P.F
        {v | ∃ i g', t.run H i = some g' ∧ v = tensor (D := P.D) (mult (H g')) (P.x i.1)}

theorem ind_span (H : P.Slot × P.Msg → Fin P.K → P.F) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (st : IdealState P) (log : List P.LockInput) (ρ : P.Slot × P.Msg → Fin P.K → P.F),
      (∀ a, Voted st a → ρ a = H a) → occurs ⟨φ, H, T, e⟩ (SpanHit ⟨φ, H, T, e⟩) B st log → GoodT H st (indS φ T e B st ρ)
  | .ret _, _, _, _, _, h => by simp [occurs] at h
  | .ask q k, st, log, ρ, hv, h => by
    simp only [occurs] at h
    simp only [indS]
    cases hq : qName q with
    | none =>
      have hs := step_local (φ := φ) (T := T) (e := e) st q hv (by rw [hq]; simp)
      have hne : ¬ SpanHit ⟨φ, H, T, e⟩ st log q := by cases q <;> first | exact id | cases hq
      have hV : ∀ a, Voted (idealStep ⟨φ, H, T, e⟩ st q).2 a → Voted st a := fun a ha =>
        (voted_step _ st q a ha).resolve_right (by rw [hq]; simp)
      obtain ⟨h1, t0, h2, h3⟩ := ind_span H _ _ _ ρ (fun a ha => hv a (hV a ha)) (h.resolve_left hne)
      simp only [hs]
      exact ⟨fun i a hi => (h1 i a hi).imp (hV a) id, t0, h2.imp (hV t0) id, h3⟩
    | some a =>
      have hv' : ∀ b, Voted st b → Function.update ρ a (H a) b = H b := by
        intro b hb
        by_cases e : b = a
        · subst e; simp
        · rw [Function.update_of_ne e]; exact hv b hb
      have hq' : ∀ b, qName q = some b → Function.update ρ a (H a) b = H b := by
        intro b hb; rw [hq] at hb; cases hb; simp
      have hs := step_local (φ := φ) (T := T) (e := e) st q hv' hq'
      have hsp := spanHit_local (φ := φ) (T := T) (e := e) st q [] log hv' hq'
      unfold GoodT
      simp only [Alg.run_ask, Alg.asked_ask, hs]
      by_cases hE : SpanHit ⟨φ, H, T, e⟩ st log q
      · rw [if_pos (hsp.2 hE)]
        simp only [Alg.run_ret, Alg.asked_ret]
        cases q with
        | lock s i g p =>
          cases hq
          obtain ⟨-, t, ⟨j, hj⟩, hc, hd⟩ := hE
          have vo : ∀ j g', Function.update (st.2.votes s) i (some g) j = some g' → Voted st (s, g') ∨ (s, g') ∈ [(s, g)] := by
            intro j g' h'
            by_cases e : j = i
            · subst e; simp at h'; subst h'; simp
            · rw [Function.update_of_ne e] at h'; exact Or.inl ⟨j, h'⟩
          refine ⟨fun j b hb => ?_, (s, t), vo j t hj, ?_, ?_⟩
          · obtain ⟨g', h1, rfl⟩ := Option.map_eq_some_iff.1 hb
            exact vo j g' h1
          · refine lt_of_eq_of_lt (congrArg Finset.card (Finset.filter_congr fun j _ => ?_)) hc
            simp [outV]
          · refine Submodule.span_mono ?_ hd
            rintro v ⟨j, g', h1, rfl⟩
            exact ⟨j, (s, g'), by simp [outV, h1], rfl⟩
        | _ => exact hE.elim
      · rw [if_neg fun h' => hE (hsp.1 h')]
        have hV : ∀ b, Voted (idealStep ⟨φ, H, T, e⟩ st q).2 b → Voted st b ∨ b = a := fun b hb =>
          (voted_step _ st q b hb).imp id fun h' => by rw [hq] at h'; exact (Option.some.inj h').symm
        obtain ⟨h1, t0, h2, h3⟩ := ind_span H _ _ _ (Function.update ρ a (H a))
          (fun b hb => (hV b hb).elim (hv' b) fun h' => by subst h'; simp) (h.resolve_left hE)
        have lift : ∀ b {l : List (P.Slot × P.Msg)}, Voted (idealStep ⟨φ, H, T, e⟩ st q).2 b ∨ b ∈ l →
            Voted st b ∨ b ∈ a :: l := by
          rintro b l (hb | hb)
          · exact (hV b hb).imp id fun h' => by subst h'; exact List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ hb)
        exact ⟨fun i b hi => lift b (h1 i b hi), t0, lift t0 h2, h3⟩

theorem card_honest (P : Params) : Fintype.card P.Honest = P.N - P.g := by
  simp [Params.N, Params.g, Fintype.card_subtype_compl]

theorem bound_span : BoundSpan := by
  intro P B Q' φ T e hn hg hF hB
  have nv : ∀ a, ¬ Voted (IdealState.init : IdealState P) a := fun a ⟨j, hj⟩ => by cases hj
  refine le_trans (Ex_mono _ fun H => ind_mono fun hs => ?_)
    (Adaptive.span_adaptive P.F P.Honest (P.Slot × P.Msg) (fun i => P.x i.1) P.N P.f P.g P.K Q'
      (fun i j h => Subtype.ext (P.x_inj h)) (fun i => P.x_ne _) hF hn hg (card_honest P).le
      (indS φ T e B IdealState.init 0) (indS_bound φ T e B Q' _ _ hB))
  obtain ⟨h1, t0, h2, h3, h4⟩ := ind_span φ T e H B IdealState.init [] 0 (fun a ha => absurd ha (nv a)) hs
  exact ⟨fun i a hi => (h1 i a hi).resolve_left (nv a), t0, h2.resolve_left (nv t0), h3, h4⟩

end QuorumLock
