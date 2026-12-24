import Stateless.Proof.Sessions.Respond.Link
/-! # The honest parties answer alike on the true values and on the simulator's tables

A step of the game of sessions with the simulator's check (`simValues`) and the same step of the simulator (`listedValues`,
with the item tags of its tables) give one answer and one book, if every session that passed step 5 is covered, its facts
hold and the cookies of honest parties are true, and if the request's own session is ready (`ReadyFor`). The cookies that
honest parties add are true facts (`respond_agrees`). The facts that a session's list needs hold once the session starts
(`factsTrue_of_starts`). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

section Top
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {U : Party → Poly → Fin 256 → Tag}
  {Hd : Dig → Party → Item → Poly → Tag} {pk : PK} {st : SimState} {L : Listed.State} {b : Book}

/-- What a request needs of the simulator's tables before the honest parties answer: the nonces of a session for nonces,
and the attempts of a session for attempts that starts. -/
def ReadyFor (H : Bytes → Out) (pk : PK) (J : Party) (Hd : Dig → Party → Item → Poly → Tag) (st : SimState)
    (L : Listed.State) (b : Book) : Ask → Prop
  | .nonces S => S.Distinct → ∀ ν, (S.items ν).isSome → (L.nonces (muOf H pk S.msg, (ν : ℕ))).isSome
  | .attempts S => Starts H pk J b S → Covered H pk Hd st L S
  | _ => True

/-- Among the three members of a session, some other than an honest evaluator is honest too. -/
theorem other_honest {S : Session} (hd : S.Distinct) {e : Party} (he : e = S.E₁ ∨ e = S.E₂) :
    ∃ o ∈ ({S.D, S.E₁, S.E₂} : Finset Party), o ≠ e ∧ o ≠ J := by
  obtain ⟨h1, h2, h3⟩ := hd
  by_cases hD : S.D = J
  · rcases he with rfl | rfl
    · exact ⟨S.E₂, by simp, Ne.symm h3, fun h => h2 (hD.trans h.symm)⟩
    · exact ⟨S.E₁, by simp, h3, fun h => h1 (hD.trans h.symm)⟩
  · rcases he with rfl | rfl
    · exact ⟨S.D, by simp, h1, hD⟩
    · exact ⟨S.D, by simp, h2, hD⟩

theorem takes_true {F : Pieces} {S : Session} (hd : S.Distinct)
    (hC : ∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s F (List.ofFn l) f) {e : Party}
    (he : e = S.E₁ ∨ e = S.E₂) (heJ : e ≠ J) {l : Dig} {f : Fact} (h : Takes J b.cookies l S e f) :
    TrueFact H A s F (List.ofFn l) f := by
  rcases h with h | h
  · exact hC e l f h heJ
  · obtain ⟨o, ho, hoe, hoJ⟩ := other_honest (J := J) hd he
    exact hC o l f ((h o ho hoe).resolve_left hoJ) hoJ

/-- **The facts of a session's list hold once it starts.** -/
theorem factsTrue_of_starts {F : Pieces} {S : Session} (hS : Starts H pk J b S)
    (hC : ∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s F (List.ofFn l) f) : FactsTrue H A s pk F S := by
  obtain ⟨hd, hf⟩ := hS
  have hex : ∃ e, (e = S.E₁ ∨ e = S.E₂) ∧ e ≠ J := by
    by_cases h : S.E₁ = J
    · exact ⟨S.E₂, Or.inr rfl, fun h' => hd.2.2 (h.trans h'.symm)⟩
    · exact ⟨S.E₁, Or.inl rfl, h⟩
  obtain ⟨e, he, heJ⟩ := hex
  have hF := hf e (by rcases he with rfl | rfl <;> simp) heJ
  have tr := fun f (h : Takes J b.cookies (S.label H pk) S e f) => takes_true (H := H) (A := A) (s := s) (F := F) hd hC he heJ h
  simp only [Session.label, ofFn_label_muOf] at tr
  intro ν
  exact ⟨fun r hr a ha => tr _ ((hF ν).1 r hr |>.2 a ha), fun hn hl => Or.inl (tr _ ((hF ν).2 hn hl))⟩

/-- The step of a passed session is fine: the values agree on it, the true values meet its facts, and they take only true
claims. -/
theorem fine_of (hT : Tables H A s J (piecesOf n J own) Hd st L) {S : Session}
    (h : S.Distinct ∧ FactsTrue H A s pk (piecesOf n J own) S ∧ Covered H pk Hd st L S) :
    Reads.Fine H pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd)
      (listedValues H A J n U st) S :=
  ⟨agree_sim hT h.2.2, factsP_sim.2 h.2.1, okTrue_sim _⟩

theorem cookie_of_fact {F : Pieces} {S : Session} {y : Party × Dig × Fact}
    (h : y.2.1 = S.label H pk ∧ Reads.TrueFactP H pk (image A s) S
      (simValues H A s J (keyOf n J s) F n U Hd (muOf H pk S.msg)) y.2.2) :
    TrueFact H A s F (List.ofFn y.2.1) y.2.2 := by
  rw [h.1, Session.label, ofFn_label_muOf]; exact (trueFactP_sim _).1 h.2

/-- **The honest parties answer alike on the true values and on the simulator's tables, and add true cookies.** -/
theorem respond_agrees (hT : Tables H A s J (piecesOf n J own) Hd st L)
    (hC : ∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s (piecesOf n J own) (List.ofFn l) f)
    (hP : ∀ S ∈ b.passed, S.Distinct ∧ FactsTrue H A s pk (piecesOf n J own) S ∧ Covered H pk Hd st L S)
    (x : Ask) (hx : ReadyFor H pk J Hd st L b x) :
    respond H A pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) x b =
      respond H A pk (image A s) J (listedValues H A J n U st) (heldOf st) x b ∧
    ∀ e l f, (e, l, f) ∈ (respond H A pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd)
      (hdRead Hd) x b).2.cookies → e ≠ J → TrueFact H A s (piecesOf n J own) (List.ofFn l) f := by
  have fine : ∀ S ∈ b.passed, Reads.Fine H pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd)
      (listedValues H A J n U st) S := fun S h => fine_of hT (hP S h)
  cases x with
  | nonces S =>
    simp only [respond]
    by_cases hd : S.Distinct
    · rw [if_pos hd, if_pos hd]
      refine ⟨?_, fun e l f hy he => ?_⟩
      · congr 2
        funext ν
        cases h : S.items ν with
        | none => rfl
        | some r =>
          have hs := hx hd ν (by simp [h])
          obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hs
          simp only [Option.map_some, lv_g, sv_g]
          rw [hT.2.1, ofFn_label_muOf, hr']; rfl
      · rcases hy with hy | ⟨_, _, _, ν, hν, _⟩
        · exact hC e l f hy he
        · simp only at hν; subst hν; trivial
    · rw [if_neg hd, if_neg hd]; exact ⟨rfl, fun e l f hy he => hC e l f hy he⟩
  | attempts S =>
    simp only [respond]
    by_cases hs : Starts H pk J b S
    · rw [if_pos hs, if_pos hs]
      have hc := hx hs
      refine ⟨?_, fun e l f hy he => hC e l f hy he⟩
      congr 2
      funext i
      by_cases hi : S.Lists i
      · rw [if_pos hi, if_pos hi, lv_w1, shown_of_covered hT hc hi, sv_w1]
        have e : ∀ W, heldOf st (muOf H pk S.msg) W i = hdRead Hd (muOf H pk S.msg) W i := fun W => by
          funext p
          simp only [heldOf, hdRead]
          rw [show st.held (label (muOf H pk S.msg)) (maskAt i p) =
              some (hdAt Hd (label (muOf H pk S.msg)) (maskAt i p)) from hc.1 (maskAt i p) ⟨i, p, hi, rfl⟩,
            Option.getD_some]; rfl
        simp only [e]; rfl
      · rw [if_neg hi, if_neg hi]
    · rw [if_neg hs, if_neg hs]; exact ⟨rfl, fun e l f hy he => hC e l f hy he⟩
  | step6 S =>
    exact ⟨(Reads.respond_step6 (fine S)).symm, fun e l f hy he => by
      simp only [respond] at hy; exact hC e l f hy he⟩
  | step7 S m6 =>
    obtain ⟨e1, e2⟩ := Reads.respond_step7 (A := A) (m6 := m6) (held := hdRead Hd)
      (held' := heldOf st) (fine S)
    refine ⟨e1.symm, fun e l f hy he => ?_⟩
    rcases e2 _ hy with h | h
    · exact hC e l f h he
    · exact cookie_of_fact h
  | step8 S m7 =>
    obtain ⟨e1, e2⟩ := Reads.respond_step8 (A := A) (m7 := m7) (held := hdRead Hd)
      (held' := heldOf st) (fine S)
    refine ⟨e1.symm, fun e l f hy he => ?_⟩
    rcases e2 _ hy with h | h
    · exact hC e l f h he
    · exact cookie_of_fact h
  | step9 S m6 m8 =>
    obtain ⟨e1, e2⟩ := Reads.respond_step9 (A := A) (m6 := m6) (m8 := m8) (held := hdRead Hd)
      (held' := heldOf st) (fine S)
    refine ⟨e1.symm, fun e l f hy he => ?_⟩
    rcases e2 _ hy with h | h
    · exact hC e l f h he
    · exact cookie_of_fact h
  | check S W l =>
    exact ⟨(Reads.respond_check (A := A) (held := hdRead Hd) (held' := heldOf st) (fine S)).symm,
      fun e l' f hy he => by simp only [respond] at hy; exact hC e l' f hy he⟩
end Top
end Stateless.Sessions
