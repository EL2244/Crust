import ExactSeeds.Robust.Proof.Join.AccountStep
/-! # Accounts and answers on both sides -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)
open RobustTools (Checks Accounting veil)
open Batching
namespace Counting

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}
  {q : Quiet (J a.2)} {T : Tapes (J a.2)} {T' : Tape G} {w : (J a.2).Inner' (h a.2) × Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h}

/-- A program on the oracle of accounts, and what follows it on both sides. -/
theorem counts_then (r : Rel H s (q, T, w) (k, x, T', ())) {α β β' : Type} (p : Mine (J a.2) α) {Next : _ → _ → Prop}
    {f : α → Blind (J a.2) β} {f' : α × Clerk J h a.2 → G.Caller (rule J h) (.plain H E) β'} {P : α → Prop} (hP : Leaves P (p.via lift))
    (next : ∀ y T₁ t, P y → Rel H s (q, T₁, w) ({ k with table := t }, x, T', ()) → Coupled Next 1 0
      (lawWith (lower (J a.2) (h a.2)) (f y) (T₁, w)) (lawWith (below J h H E cap a s hid) (f' (y, { k with table := t })) (x, T', ()))) :
    Coupled Next 1 0 (lawWith (lower (J a.2) (h a.2)) ((p.via lift).via blind >>= f) (T, w))
      (lawWith (below J h H E cap a s hid) (k.counts (.plain H E) p >>= f') (x, T', ())) := by
  have e : k.table = fun y => T (.inr y) := r.tape.2
  have e' : T' = fun y => T (.inl y) := r.tape.1
  rw [lawWith_seq, lawWith_seq, lower_via, Clerk.counts, lawWith_map, PMF.bind_map, e]
  refine coupled_then (coupled_support (mine_both (below J h H E cap a s hid) (x, T', ()) w p T) fun y hy y' z =>
    And.intro (lawWith_leaves hP _ y hy) z) ?_
  rintro ⟨y, T₁, w₁⟩ ⟨⟨y', t⟩, z⟩ ⟨py, e1, e2, e3, e4, e5⟩
  dsimp only at py e1 e2 e3 e4 e5
  subst e1 e4 e5
  exact next _ T₁ t py (rel_tape r (e'.trans e3.symm) e2)

/-- The relation reads no message of an account, and it reads signed digests only as equal notes. -/
theorem rel_notes (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) (r : Rel H s (q, T, w) (k, x, T', ())) (j : G.H) (p g) :
    let n := { (q.st.party j).notes with proved := p, signed := g }
    Rel H s ({ q with st := q.st.put j { q.st.party j with notes := n } }, T, w) ({ k with notes := update k.notes j n }, x, T', ()) := by
  intro n
  have cut {P : (i : G.H) → (J a.2).Party → Prop} (one : P j { q.st.party j with notes := n }) (rest : ∀ i, i ≠ j → P i (q.st.party i)) (i) :
      P i ((q.st.put j { q.st.party j with notes := n }).party i) := by
    by_cases c : i = j
    · subst c; simp only [State.put, update_self]; exact one
    · simp only [State.put, update_of_ne c]; exact rest i c
  obtain ⟨g1, g2⟩ := marks_keep ms f f' r (st' := q.st.put j { q.st.party j with notes := n }) ⟨fun _ => rfl,
    cut (P := fun i y => ∀ (b : ℕ) B, (q.st.party i).books[b]? = some B → ∃ B' ∈ y.books[b]?, B'.x = B.x ∧ B'.req = B.req ∧
      (B.out ≠ none → B'.out = B.out)) (fun _ B e => ⟨B, e, rfl, rfl, fun _ => rfl⟩) fun _ _ _ B e => ⟨B, e, rfl, rfl, fun _ => rfl⟩,
    cut (P := fun i y => ∀ u ∈ (q.st.party i).mind.runs, ∃ u' ∈ y.mind.runs, u'.req = u.req ∧ (u.live = false → u' = u))
      (fun u e => ⟨u, e, rfl, fun _ => rfl⟩) fun _ _ u e => ⟨u, e, rfl, fun _ => rfl⟩⟩
  exact { r with
    desks := { r.desks with }
    party := cut (P := fun i y => Beside w.1.desk { k with notes := update k.notes j n } x i y)
      { r.party j with notes := update_self .., usable := { (r.party j).usable with } }
      fun i c => { r.party i with notes := (update_of_ne c ..).trans (r.party i).notes }
    closed := cut (P := fun _ y => Closed H a s y) (r.closed j) fun i _ => r.closed i
    walked := fun i au => ⟨cut (P := fun _ y => ∀ o ∈ y.notes.tasks au, ∀ z ∈ o, Walked H a s z) (r.walked j au).1
      (fun i _ => (r.walked i au).1) i, (r.walked i au).2⟩
    signed := fun m hm => g1 m (r.signed m hm)
    given := fun y hy => g2 _ _ (r.given y hy)
    shut := fun i => ⟨cut (P := fun _ y => ∀ z ∈ y.notes.ended, Ending H a s z) (r.shut j).1 (fun i _ => (r.shut i).1) i, (r.shut i).2⟩ }

/-- The relation at the end of a call, on the states before the last map. -/
abbrev Ends (H : Bytes → Out) (s : Pair) (r : ((J a.2).Answer × Quiet (J a.2)) × Tapes (J a.2) × (J a.2).Inner' (h a.2) × Flags (J a.2))
    (r' : ((J a.2).Answer × Clerk J h a.2) × Ideal J h × Tape G × Unit) : Prop :=
  r'.1.1 = r.1.1 ∧ Rel (h := h) H s (r.1.2, r.2) (r'.1.2, r'.2)

theorem account_both (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) (r : Rel H s (q, T, w) (k, x, T', ())) (j : G.H) (l : G.Items ℕ) :
    Coupled (Ends H s) 1 0 (lawWith (lower (J a.2) (h a.2)) (quiet H a s (moved hid) (.inr (.account j l)) q) (T, w))
      (lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) (.inr (.account j l)) k) (x, T', ())) := by
  let p : Mine (J a.2) _ := account mine (a, image a.2 s) (q.st.party j).books (q.st.party j).notes j l fun g S =>
    Checks.talk S (fun r g e => mine (.fold r g e)) (fun t => sample (Accounting.drawn S t)) (Checks.depth S + 2) g []
  have e : p.via lift = account oracle' (a, image a.2 s) (q.st.party j).books (q.st.party j).notes j l fun g S =>
      Checks.talk S (fun r g e => oracle' (.fold r g e)) (fun t => sample (Accounting.drawn S t)) (Checks.depth S + 2) g [] := by
    refine (account_via lift ..).trans ?_
    congr 1
    funext g S
    exact talk_via lift ..
  have e₁ : quiet H a s (moved hid) (.inr (.account j l)) q = (p.via lift).via blind >>= fun y =>
      pure (y.1.elim .refused .proved, { q with st := q.st.put j { q.st.party j with notes := y.2 } }) := by
    rw [e, bind_pure_comp]
    exact via_map ..
  have e₂ : clerk (.plain H E) (a, image a.2 s) (.inr (.account j l)) k = k.counts (.plain H E) p >>= fun y =>
      pure (y.1.1.elim .refused .proved, { y.2 with notes := update k.notes j y.1.2 }) := by
    rw [bind_pure_comp]
    simp only [p]
    rw [← twins_account (r.party j).books, ← show k.notes j = (q.st.party j).notes from (r.party j).notes]
    rfl
  rw [e₁, e₂]
  refine counts_then r p (e ▸ account_notes ..) ?_
  rintro ⟨y, _⟩ T₁ t ⟨pr, sg, rfl⟩ r₁
  exact Coupled.pure ⟨rfl, rel_notes ms f f' r₁ j pr sg⟩

theorem answer_both (r : Rel H s (q, T, w) (k, x, T', ())) (l : G.H) (y : (J a.2).Summary) :
    Coupled (Ends H s) 1 0 (lawWith (lower (J a.2) (h a.2)) (quiet H a s (moved hid) (.inr (.answer l y)) q) (T, w))
      (lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) (.inr (.answer l y)) k) (x, T', ())) := by
  have no : Coupled (Ends H s) 1 0 (lawWith (lower (J a.2) (h a.2)) (pure (.refused, q)) (T, w))
      (lawWith (below J h H E cap a s hid) (pure (.refused, k)) (x, T', ())) := Coupled.pure ⟨rfl, r⟩
  have e : k.notes y.j = (q.st.party y.j).notes := (r.party y.j).notes
  obtain ⟨⟨c, party, tally⟩, z, said⟩ := q
  obtain ⟨inner, known, names, salts, books, waits, notes, tally', said', table⟩ := k
  obtain rfl : known = c.bind fun k => z.map fun z => ((z.1, z.2, k.1), k.2) := r.known.1
  obtain rfl : said' = said := r.said
  cases c with
  | none => exact no
  | some c =>
    cases z with
    | none => exact no
    | some z =>
      simp only [quiet, clerk, Option.bind_some, Option.map_some, Option.elim_some]
      split_ifs
      · rw [← mine_lift]
        refine counts_then r (mine (.summary y)) (leaves_all (P := fun _ => True) _ fun _ => trivial) fun sm T₁ t _ r₁ => ?_
        dsimp only at e ⊢
        by_cases c : y.j ∈ G.corrupt ∨ (party y.j).notes.signed sm
        · rw [if_pos c, if_pos (e ▸ c)]
          refine coupled_then (Coupled.refl _) fun d d' c => ?_
          subst c
          exact Coupled.pure ⟨rfl, { r₁ with said := rfl, desks := { r₁.desks with }, party := fun i => { r₁.party i with } }⟩
        · rw [if_neg c, if_neg (e ▸ c)]
          exact Coupled.pure ⟨rfl, r₁⟩
      · exact no
end Counting

theorem stepAccount_of (usable : UsableStays) (marks : MarksStay) : StepAccount := by
  intro Γ G J h H E cap a s hid f f' c ⟨q, T, w⟩ ⟨k, x, T', ⟨⟩⟩ hc r _
  rw [Batching.left_eq, Batching.right_eq]
  rcases c with c | c
  · exact hc.elim
  cases c <;> try exact hc.elim
  · exact ((Counting.account_both marks f f' r _ _).mono (fun _ _ z => Or.inr z) le_rfl le_rfl).map
  · exact ((Counting.answer_both r _ _).mono (fun _ _ z => Or.inr z) le_rfl le_rfl).map
end ExactSeeds.Robust.Join.Proof
