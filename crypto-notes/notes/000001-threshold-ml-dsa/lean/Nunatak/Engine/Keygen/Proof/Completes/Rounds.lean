import Nunatak.Engine.Keygen.Proof.Completes.Messages
/-! # Rounds 3 to 8 and the last delivery of an honest run

In each round an honest party takes the messages of the round before, passes each test, and sends the messages of the
honest run. After the last delivery it keeps its share of the key. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

theorem forall_three {P : Fin 3 → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h a => by rcases three_cases a with rfl | rfl | rfl; exacts [h.1, h.2.1, h.2.2]⟩

variable {G : FieldQ} {κ : Kem} {Yb : Type}

/-- The program `p` of the party in role `b` sends the messages of round `r`, and ends in a state that holds all bodies of the
rounds before `r` and has answered round `r`. -/
def Answers (w : Setup G κ Yb) (i : Party) (p : PProg G κ (Outbox G κ × PState G κ)) (b : Role) (r : ℕ) : Prop :=
  ∃ st, ev (w.ans i) p = some (w.out r b, st) ∧ Knows w st b r [] ∧ st.stage = r + 1

namespace Knows
variable {w : Setup G κ Yb} {st : PState G κ} {a b : Role} {n r : ℕ} {J : List Role} {i : Party} {x : Body G}

theorem out_none (h : ∀ a, w.body r b a = none) : w.out r b = fun _ => none :=
  funext fun j => by simp [Setup.out, Setup.msg, h]

theorem sendAll (k : Knows w st b n J) (l : List Party) (f : Party → Body G)
    (h : ∀ a, w.body n b a = if w.roles a ∈ l then some (f (w.roles a)) else none) :
    ev (w.ans i) (st.sendWith n (l.map fun j => (j, f j))) = some (w.out n b) := by
  refine k.sendWith _ fun a x => ?_
  rw [h a]
  by_cases e : w.roles a ∈ l <;> simp [e]

theorem sendOthers (k : Knows w st b n J) (f : Party → Body G) (h : ∀ a, b ≠ a → w.body n b a = some (f (w.roles a))) :
    ev (w.ans i) (st.sendWith n (st.others.map fun j => (j, f j))) = some (w.out n b) := by
  refine k.sendAll _ _ fun a => ?_
  rcases eq_or_ne b a with rfl | e
  · simp [Setup.body, k.mem_others]
  · simp [h a e, k.mem_others, e.symm]

theorem takeList (l : List Party) (k : Knows w st b n J) (h : ∀ a, w.roles a ∈ l → (w.body n a b).isSome) :
    ∃ st' J', ev (w.ans i) (l.foldlM (fun st j => do pure (← st.take n j (w.inbox n b)).2) st) = some st' ∧
      Knows w st' b n J' ∧ ∀ a, a ∈ J ∨ w.roles a ∈ l → a ∈ J' := by
  induction l generalizing st J with
  | nil => exact ⟨st, J, rfl, k, by simp⟩
  | cons j l ih =>
    obtain ⟨a, rfl⟩ := w.roles.surjective j
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨st', J', e, k', hJ⟩ := ih (k.keep hx) fun a' ha' => h a' (by simp [ha'])
    refine ⟨st', J', ?_, k', fun a' ha' => hJ a' (by simpa [or_assoc, or_left_comm] using ha')⟩
    rw [List.foldlM_cons, ev_bind, ev_bind, k.take hx]
    exact e

theorem takeAll (l : List Party) (k : Knows w st b n J) (h : ∀ a, w.roles a ∈ l ↔ (w.body n a b).isSome) :
    ∃ st', ev (w.ans i) (l.foldlM (fun st j => do pure (← st.take n j (w.inbox n b)).2) st) = some st' ∧
      Knows w st' b (n + 1) [] := by
  obtain ⟨st', J', e, k', hJ⟩ := k.takeList (i := i) l fun a ha => (h a).1 ha
  exact ⟨st', e, k'.next fun a ha => hJ a (.inr ((h a).2 ha))⟩

theorem round₃ (k : Knows w st b 2 []) : Answers w i (st.round₃ (w.inbox 2 b)) b 3 := by
  obtain rfl | rfl | rfl := three_cases b
  · have k₁ := (k.keep w.body210).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 2) [w.roles 1] (by simp [forall_three, Setup.body])
    have hs := k₁.sendWith (i := i) [(w.roles 2, .final (w.fin₁ 1))] (by simp [Setup.body, eq_comm])
    refine ⟨_, ?_, k₁.staged 4, rfl⟩
    simp only [PState.round₃, k.role, k.roles, if_true, ev_bind, he, k.take w.body210, Option.bind_some,
      k₁.dealerFinal₁ le_rfl, hs, ev_pure]
  · have k₁ := (k.keep w.body201).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 2) [w.roles 0] (by simp [forall_three, Setup.body])
    have hs := k₁.sendWith (i := i) [(w.roles 2, .final (w.fin₁ 0))] (by simp [Setup.body, eq_comm])
    refine ⟨_, ?_, k₁.staged 4, rfl⟩
    simp only [PState.round₃, k.role, k.roles, show (1 : Role) ≠ 0 by decide, if_true, if_false, ev_bind, he,
      k.take w.body201, Option.bind_some, k₁.firstFinal₀ le_rfl, hs, ev_pure]
  · have k₀ := k.keep w.body202
    have k₁ := (k₀.keep w.body212).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 2) [w.roles 0, w.roles 1] (by simp [forall_three, Setup.body])
    have hs := k₁.sendWith (i := i) [(w.roles 0, .digestsFinal (w.pf 2).2 (w.fin₂ 1)),
      (w.roles 1, .signerFinal (w.δ 2) w.d₂ (w.pf 2).1 (w.fin₂ 0))] (by simp [forall_three, Setup.body, eq_comm])
    refine ⟨_, ?_, k₁.staged 4, rfl⟩
    simp only [PState.round₃, k.role, k.roles, show (2 : Role) ≠ 0 by decide, show (2 : Role) ≠ 1 by decide, if_false,
      ev_bind, he, k.take w.body202, k₀.take w.body212, Option.bind_some, k₁.secondFinal₀ le_rfl, k₁.secondFinal₁ le_rfl,
      k₁.dealtTwoAtE₂ (.inl (by omega)), k₁.digits (K := 2) (by decide), k₁.seedPiece (K := 1) (by decide),
      k₁.held (K := 1) (by decide)]
    refine (congrArg (Option.bind · _) (k₁.prove (i := i))).trans ?_
    refine (congrArg (Option.bind · _) hs).trans ?_
    rfl

theorem round₄ (k : Knows w st b 3 []) : Answers w i (st.round₄ (w.inbox 3 b)) b 4 := by
  obtain rfl | rfl | rfl := three_cases b
  · have k₁ := (k.keep w.body320).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 3) [w.roles 2] (by simp [forall_three, Setup.body])
    have hs := k₁.sendWith (i := i) [(w.roles 1, .final (w.fin₁ 2))] (by simp [forall_three, Setup.body, eq_comm])
    refine ⟨_, ?_, k₁.staged 5, rfl⟩
    simp only [PState.round₄, k.role, k.roles, if_true, ev_bind, he, k.take w.body320, Option.bind_some,
      k₁.dealerFinal₁ (by omega), k₁.dealerFinal₂ le_rfl, ev_need _ (w.passes 1), hs, ev_pure]
  · have k₁ := (k.keep w.body321).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 3) [w.roles 2] (by simp [forall_three, Setup.body])
    have hs := k₁.sendWith (i := i) [(w.roles 0, .final (w.fin₂ 2))] (by simp [forall_three, Setup.body, eq_comm])
    refine ⟨_, ?_, k₁.staged 5, rfl⟩
    simp only [PState.round₄, k.role, k.roles, show (1 : Role) ≠ 0 by decide, if_true, if_false, ev_bind, he,
      k.take w.body321, Option.bind_some, k₁.firstFinal₀ (by omega), k₁.firstFinal₂ le_rfl, ev_need _ (w.passes 0), hs,
      ev_pure]
  · have k₀ := k.keep w.body302
    have k₁ := (k₀.keep w.body312).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 3) [w.roles 0, w.roles 1] (by simp [forall_three, Setup.body])
    have ho : w.out 4 2 = fun _ => none := out_none (by simp [Setup.body])
    refine ⟨_, ?_, k₁.staged 5, rfl⟩
    simp only [PState.round₄, k.role, k.roles, show (2 : Role) ≠ 0 by decide, show (2 : Role) ≠ 1 by decide, if_false,
      ev_bind, he, k.take w.body302, k₀.take w.body312, Option.bind_some, k₁.secondFinal₀ (by omega),
      k₁.secondFinal₁ (by omega), ev_need _ (w.passes 0), ev_need _ (w.passes 1), ev_pure, ho]

theorem openRho (k : Knows w st b 5 []) (hb : b ≠ 0) :
    ev (w.ans i) (st.others.mapM fun j => do pure (j, Body.rho (G := G) (← st.rhoOpening (fun _ => none) j))) =
        some (st.others.map fun j => (j, Body.rho (w.rhoOpen (w.roles b) j))) ∧
      ev (w.ans i) (st.sendWith 5 (st.others.map fun j => (j, Body.rho (w.rhoOpen (w.roles b) j)))) = some (w.out 5 b) := by
  refine ⟨ev_mapM _ _ _ _ fun j hj => ?_, k.sendOthers _ fun a e => by simp [Setup.body, hb, e]⟩
  rw [ev_bind, k.rhoOpening (k.mem_others.1 hj)]; rfl

theorem round₅ (k : Knows w st b 4 []) : Answers w i (st.round₅ (fun _ => none) (w.inbox 4 b)) b 5 := by
  obtain rfl | rfl | rfl := three_cases b
  · have k₁ := (k.keep w.body410).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 4) [w.roles 1] (by simp [forall_three, Setup.body])
    have ho : w.out 5 0 = fun _ => none := out_none (by simp [Setup.body])
    refine ⟨_, ?_, k₁.staged 6, rfl⟩
    simp only [PState.round₅, k.role, k.roles, if_true, ev_bind, he, k.take w.body410, Option.bind_some,
      k₁.dealerFinal₂ (by omega), ev_need _ (w.passes 2), ev_pure, ho]
  · have k₁ := (k.keep w.body401).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 4) [w.roles 0] (by simp [forall_three, Setup.body])
    obtain ⟨hm, hs⟩ := k₁.openRho (i := i) (by decide)
    refine ⟨_, ?_, k₁.staged 6, rfl⟩
    simp only [PState.round₅, k.role, k.roles, show (1 : Role) ≠ 0 by decide, if_true, if_false, ev_bind, he,
      k.take w.body401, Option.bind_some, k₁.firstFinal₂ (by omega), ev_need _ (w.passes 2), ev_pure, hm, hs]
  · have k₁ := k.next (by simp [Setup.body])
    have he := k.expect (i := i) (r := 4) [] (by simp [Setup.body])
    obtain ⟨hm, hs⟩ := k₁.openRho (i := i) (by decide)
    refine ⟨_, ?_, k₁.staged 6, rfl⟩
    simp only [PState.round₅, k.role, show (2 : Role) ≠ 0 by decide, show (2 : Role) ≠ 1 by decide, if_false,
      ev_bind, he, Option.bind_some, ev_pure, hm, hs]

theorem round₆ (k : Knows w st b 5 []) : Answers w i (st.round₆ (fun _ => none) w.expandA (w.inbox 5 b)) b 6 := by
  obtain rfl | rfl | rfl := three_cases b
  · have b₁ : w.body 5 1 0 = some (.rho (w.rhoOpen (w.roles 1) (w.roles 0))) := by simp [Setup.body]
    have b₂ : w.body 5 2 0 = some (.rho (w.rhoOpen (w.roles 2) (w.roles 0))) := by simp [Setup.body]
    have k₀ := k.keep b₁
    have k₁ := (k₀.keep b₂).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 5) [w.roles 1, w.roles 2] (by simp [forall_three, Setup.body])
    have hm := ev_mapM (w.ans i) (fun j => do
        pure (j, Body.rhoT (G := G) (← PState.rhoOpening _ (fun _ => none) j) (← PState.tOpening _ (fun _ => none) _ j)))
      (fun j => (j, Body.rhoT (w.rhoOpen (w.roles 0) j) (w.tOpen (w.roles 0) j))) [w.roles 1, w.roles 2] fun j hj => by
        have hj' : j ≠ w.roles 0 := by rintro rfl; simp at hj
        rw [ev_bind, k₁.rhoOpening hj', Option.bind_some, ev_bind, k₁.tOpening (by omega) hj']; rfl
    have hs := k₁.sendAll (i := i) [w.roles 1, w.roles 2]
      (fun j => .rhoT (w.rhoOpen (w.roles 0) j) (w.tOpen (w.roles 0) j)) (by simp [forall_three, Setup.body])
    refine ⟨_, ?_, k₁.staged 7, rfl⟩
    simp only [PState.round₆, k.role, k.roles, if_true, ev_bind, he, k.take b₁, k₀.take b₂, Option.bind_some,
      k₁.rhoNow le_rfl (by decide), hm, hs, ev_pure]
  · have b₂ : w.body 5 2 1 = some (.rho (w.rhoOpen (w.roles 2) (w.roles 1))) := by simp [Setup.body]
    have k₁ := (k.keep b₂).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 5) [w.roles 2] (by simp [forall_three, Setup.body])
    have ho : w.out 6 1 = fun _ => none := out_none (by simp [Setup.body])
    refine ⟨_, ?_, k₁.staged 7, rfl⟩
    simp only [PState.round₆, k.role, k.roles, show (1 : Role) ≠ 0 by decide, if_true, if_false, ev_bind, he,
      k.take b₂, Option.bind_some, ev_pure, ho]
  · have b₁ : w.body 5 1 2 = some (.rho (w.rhoOpen (w.roles 1) (w.roles 2))) := by simp [Setup.body]
    have k₁ := (k.keep b₁).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 5) [w.roles 1] (by simp [forall_three, Setup.body])
    have ho : w.out 6 2 = fun _ => none := out_none (by simp [Setup.body])
    refine ⟨_, ?_, k₁.staged 7, rfl⟩
    simp only [PState.round₆, k.role, k.roles, show (2 : Role) ≠ 0 by decide, show (2 : Role) ≠ 1 by decide, if_false,
      ev_bind, he, k.take b₁, Option.bind_some, ev_pure, ho]

theorem round₇ (k : Knows w st b 6 []) : Answers w i (st.round₇ (fun _ => none) w.expandA (w.inbox 6 b)) b 7 := by
  rcases eq_or_ne b 0 with rfl | hb
  · have k₁ := k.next (by simp [Setup.body])
    have he := k.expect (i := i) (r := 6) [] (by simp [Setup.body])
    have ho : w.out 7 0 = fun _ => none := out_none (by simp [Setup.body])
    refine ⟨_, ?_, k₁.staged 8, rfl⟩
    simp only [PState.round₇, k.role, if_true, ev_bind, he, Option.bind_some, ev_pure, ho]
  · have b₀ : w.body 6 0 b = some (.rhoT (w.rhoOpen (w.roles 0) (w.roles b)) (w.tOpen (w.roles 0) (w.roles b))) := by
      simp [Setup.body, hb.symm]
    have k₁ := (k.keep b₀).next (by simp [forall_three, Setup.body])
    have he := k.expect (i := i) (r := 6) [w.roles 0] (by simp [forall_three, Setup.body, hb.symm])
    have hm := ev_mapM (w.ans i) (fun j => do pure (j, Body.t (G := G) (← PState.tOpening _ (fun _ => none) _ j)))
      (fun j => (j, Body.t (w.tOpen (w.roles b) j))) (PState.others _) fun j hj => by
        rw [ev_bind, k₁.tOpening (by omega) (k₁.mem_others.1 hj)]; rfl
    have hs := k₁.sendOthers (i := i) (fun j => .t (w.tOpen (w.roles b) j)) fun a e => by simp [Setup.body, hb, e]
    refine ⟨_, ?_, k₁.staged 8, rfl⟩
    simp only [PState.round₇, k.role, k.roles, hb, if_false, ev_bind, he, k.take b₀, Option.bind_some,
      k₁.rhoNow (by omega) (fun _ => le_rfl), hm, hs, ev_pure]

theorem round₈ (k : Knows w st b 7 []) : Answers w i (st.round₈ (fun _ => none) w.expandA (w.inbox 7 b)) b 8 := by
  have hl : ∀ a, w.roles a ∈ [st.roles 1, st.roles 2].filter (· ≠ st.me) ↔ (w.body 7 a b).isSome := by
    obtain rfl | rfl | rfl := three_cases b <;> simp [forall_three, Setup.body, k.me, k.roles]
  have he := k.expect (i := i) (r := 7) _ fun a _ => (hl a).symm
  obtain ⟨st₁, ht, k₁⟩ := k.takeAll (i := i) _ hl
  have hm := ev_mapM (w.ans i)
    (fun j => do pure (j, Body.echo (G := G) (← st₁.echoTo w.ρ w.t (w.roles b) j) (← st₁.pieceHashOf j)))
    (fun j => (j, Body.echo (w.echo (w.roles b) j) (w.pieceHash j))) st₁.others fun j hj => by
      have hj' := k₁.mem_others.1 hj
      rw [ev_bind, k₁.echoTo (by omega) (third_ne hj'.symm).1, Option.bind_some, ev_bind, k₁.pieceHashOf (by omega) hj']; rfl
  have hs := k₁.sendOthers (i := i) (fun j => .echo (w.echo (w.roles b) j) (w.pieceHash j)) fun a e => by
    simp [Setup.body, e]
  refine ⟨_, ?_, k₁.staged 9, rfl⟩
  simp only [PState.round₈, ev_bind, he, ht, Option.bind_some, k₁.rhoNow (by omega) (fun _ => by omega),
    k₁.tReceived le_rfl, k₁.takeT (by omega), k₁.me, hm, hs, ev_pure]

theorem last (k : Knows w st b 8 []) :
    ∃ out st', ev (w.ans i) (st.last (fun _ => none) w.expandA (w.inbox 8 b)) = some (out, st') ∧
      st'.kept = some ⟨fun p => if p = w.roles b then 0 else w.pieceAt p, ((w.ρ, w.expandA w.ρ), w.t)⟩ := by
  have hl : ∀ a, w.roles a ∈ st.others ↔ (w.body 8 a b).isSome := fun a => by
    rw [k.mem_others]
    by_cases e : a = b <;> simp [Setup.body, e]
  have he := k.expect (i := i) (r := 8) _ fun a _ => (hl a).symm
  obtain ⟨st₁, ht, k₁⟩ := k.takeAll (i := i) _ hl
  obtain ⟨h1, h2, h3⟩ := near (w.roles b)
  have hb {j : Party} (hj : j ≠ w.roles b) :
      ev (w.ans i) (st₁.body 8 j) = some (.echo (w.echo j (w.roles b)) (w.pieceHash (w.roles b))) := by
    obtain ⟨a, rfl⟩ := w.roles.surjective j
    exact k₁.body (.inl (by omega)) (by simp [Setup.body, show a ≠ b from fun e => hj (by rw [e])])
  have hp : update (update (0 : Party → ModPair) (w.roles b + 1) (w.pieceAt (w.roles b + 1))) (w.roles b + 2)
      (w.pieceAt (w.roles b + 2)) = fun p => if p = w.roles b then 0 else w.pieceAt p := by
    generalize w.roles b = j
    funext p
    fin_cases j <;> fin_cases p <;> rfl
  refine ⟨fun _ => none, { st₁ with stage := 10, kept := _ }, ?_, rfl⟩
  simp only [PState.last, ev_bind, he, ht, Option.bind_some, k₁.rhoNow (by omega) (fun _ => by omega),
    k₁.tReceived (by omega), k₁.takeT (by omega), k₁.me, hb h1, hb h2, ev_pure, k₁.echoTo (by omega) (third_ne h1).2,
    k₁.echoTo (by omega) (third_ne h2).2, ev_need _ trivial, k₁.piece (by omega) h1, k₁.piece (by omega) h2, hp]

end Knows
end Nunatak.Engine.Keygen.Honest
