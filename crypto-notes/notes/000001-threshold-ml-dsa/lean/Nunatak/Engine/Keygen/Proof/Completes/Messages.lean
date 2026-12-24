import Nunatak.Engine.Keygen.Proof.Completes.Calls
/-! # Taking and sending the messages of an honest run

An honest party accepts each message of the honest run, sends the messages of the honest run, and takes the same `ρ` and
`t` from the openings as the other parties. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

theorem find_graph {α β γ : Type} [DecidableEq α] (ms : List (α × β)) (f : α → β → γ) (j : α) (o : Option β)
    (h : ∀ x, (j, x) ∈ ms ↔ o = some x) :
    ((ms.map fun m => (m.1, f m.1 m.2)).find? (·.1 = j)).map (·.2) = o.map (f j) := by
  cases e : (ms.map fun m => (m.1, f m.1 m.2)).find? (·.1 = j) with
  | none =>
    cases o with
    | none => rfl
    | some x => simpa using List.find?_eq_none.1 e _ (List.mem_map_of_mem ((h x).2 rfl))
  | some m =>
    have h1 := List.find?_some e
    obtain ⟨⟨j', x⟩, hm, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    obtain rfl : j' = j := by simpa using h1
    rw [(h x).1 hm]; rfl

theorem near (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by revert i; decide
theorem third_ne {i j : Fin 3} (h : i ≠ j) : third i j ≠ i ∧ third i j ≠ j := by revert i j; decide

variable {G : FieldQ} {κ : Kem} {Yb : Type}
namespace Knows
variable {w : Setup G κ Yb} {st : PState G κ} {a b : Role} {n r : ℕ} {J : List Role} {i : Party} {x : Body G}

/-! ## Heads, inputs and outputs -/

theorem headsTo (k : Knows w st b n J) (hx : w.body n b a = some x) :
    ev (w.ans i) (st.headsTo n (w.roles a)) = some (w.heads n b a) := by
  have hδ (hb : b ≠ 0) : ev (w.ans i) (st.delta b) = some (w.δ b) :=
    k.delta hb (fun e _ => .inl (by have := (Setup.body_round hx).2 e; omega)) fun _ e => absurd rfl e
  have hg (p : Fin 3) (e : finalOf n b a = some p) : ev (w.ans i) (st.myDigests p) = some (w.pf p).2 :=
    k.myDigests (Setup.finalOf_spec e).1 (Setup.finalOf_spec e).2.2
  rw [PState.headsTo, k.role, k.roles, Equiv.symm_apply_apply, Setup.heads]
  cases e : finalOf n b a with
  | none => by_cases hb : b = 0 <;> simp [hb, hδ]
  | some p => by_cases hb : b = 0 <;> simp [hb, hδ, hg p e]

theorem take (k : Knows w st b n J) (hx : w.body n a b = some x) :
    ev (w.ans i) (st.take n (w.roles a) (w.inbox n b)) = some (x, st.keep n (w.roles a) x) := by
  have k' := k.keep hx
  have hab := Setup.body_ne hx
  have hδ (ha : a ≠ 0) : ev (w.ans i) ((st.keep n (w.roles a) x).delta a) = some (w.δ a) := by
    refine k'.delta ha (fun e e' => absurd (e'.trans e.symm) hab) fun _ _ => ?_
    have h2 := (Setup.body_round hx).1
    obtain rfl | rfl := not_zero ha
    · exact (lt_or_eq_of_le h2).imp id fun e => ⟨e, by simp⟩
    · exact (lt_or_eq_of_le ((Setup.body_round hx).2 rfl)).imp id fun e => ⟨e, by simp⟩
  have hg (p : Fin 3) (e : finalOf n a b = some p) :
      ev (w.ans i) ((st.keep n (w.roles a) x).myDigests p) = some (w.pf p).2 :=
    k'.myDigests (Setup.finalOf_spec e).2.1 (Setup.finalOf_spec e).2.2
  have hin : w.inbox n b (w.roles a) = some (.body (w.heads n a b) x) := by simp [Setup.inbox, Setup.msg, hx]
  have hfit := ev_need (w.ans i) (Setup.body_fit hx)
  rw [PState.take, hin]
  simp only [ev_bind, hfit, Option.bind_some, k.role, k.roles, Equiv.symm_apply_apply, Setup.heads]
  cases e : finalOf n a b with
  | none => rcases eq_or_ne a 0 with rfl | ha <;> simp [*, ev_need]
  | some p => have := hg p e; rcases eq_or_ne a 0 with rfl | ha <;> simp [*, ev_need]

theorem sendWith (k : Knows w st b n J) (ms : List (Party × Body G))
    (hms : ∀ a x, (w.roles a, x) ∈ ms ↔ w.body n b a = some x) : ev (w.ans i) (st.sendWith n ms) = some (w.out n b) := by
  rw [PState.sendWith, ev_bind,
    ev_mapM _ _ (fun m => (m.1, Msg.body (w.heads n b (w.roles.symm m.1)) m.2)) _ fun m hm => ?_, Option.bind_some, ev_pure]
  · refine congrArg some (funext fun j => ?_)
    obtain ⟨a, rfl⟩ := w.roles.surjective j
    rw [find_graph ms (fun j x => Msg.body (w.heads n b (w.roles.symm j)) x) _ _ (hms a)]
    simp [Setup.out, Setup.msg]
  · obtain ⟨j, x⟩ := m
    obtain ⟨a, rfl⟩ := w.roles.surjective j
    simp [k.headsTo ((hms a x).1 hm)]

theorem expect (k : Knows w st b n J) (senders : List Party)
    (h : ∀ a, a ≠ b → ((w.body r a b).isSome ↔ w.roles a ∈ senders)) :
    ev (w.ans i) (st.expect (w.inbox r b) senders) = some () := by
  refine ev_need _ fun j hj => ?_
  obtain ⟨a, rfl⟩ := w.roles.surjective j
  rw [← h a fun e => hj (by rw [e, k.me])]
  simp [Setup.inbox, Setup.msg]

theorem mem_others (k : Knows w st b n J) {j : Party} : j ∈ st.others ↔ j ≠ w.roles b := by
  simp [PState.others, k.me]

/-! ## Openings -/

theorem rhoPiece (k : Knows w st b n J) {p : Party} (hp : p ≠ w.roles b) :
    ev (w.ans i) (st.rhoPiece (fun _ => none) p) = some (w.recAt p).rho := by
  simp only [PState.rhoPiece, ev_bind, k.valuesAt hp, Option.bind_some, ev_pure]

theorem tPiece (k : Knows w st b n J) (hn : 4 ≤ n) (A : Mat) {p : Party} (hp : p ≠ w.roles b) :
    ev (w.ans i) (st.tPiece (fun _ => none) A p) = some (tOf A (w.pieceAt p)) := by
  simp only [PState.tPiece, ev_bind, k.piece hn hp, Option.bind_some, ev_pure]

theorem rhoOpening (k : Knows w st b n J) {j : Party} (hj : j ≠ w.roles b) :
    ev (w.ans i) (st.rhoOpening (fun _ => none) j) = some (w.rhoOpen (w.roles b) j) := by
  rw [PState.rhoOpening, ev_bind, k.rhoPiece hj, Option.bind_some, k.me, Setup.rhoOpen]
  split_ifs with h
  · rfl
  · rw [ev_bind, k.valuesAt (Ne.symm h)]; rfl

theorem tOpening (k : Knows w st b n J) (hn : 4 ≤ n) {j : Party} (hj : j ≠ w.roles b) :
    ev (w.ans i) (st.tOpening (fun _ => none) (w.expandA w.ρ) j) = some (w.tOpen (w.roles b) j) := by
  rw [PState.tOpening, ev_bind, k.tPiece hn _ hj, Option.bind_some, k.me, Setup.tOpen]
  split_ifs with h
  · rfl
  · rw [ev_bind, k.valuesAt (Ne.symm h)]; rfl

theorem takeRho (k : Knows w st b n J) :
    ev (w.ans i) (st.takeRho (fun _ => none) (w.rhoOpen (w.roles b + 1) (w.roles b))
      (w.rhoOpen (w.roles b + 2) (w.roles b))) = some w.ρ := by
  obtain ⟨h1, h2, h3⟩ := near (w.roles b)
  rw [PState.takeRho, k.me, ev_bind, k.valuesAt h1, Option.bind_some, ev_bind, Setup.rhoOpen, if_pos rfl, Setup.rhoOpen,
    if_neg h3]
  refine (Option.bind_some _ _).trans ?_
  rw [ev_bind, ev_need _ ?_, Option.bind_some, ev_bind, k.rhoPiece h1, Option.bind_some, ev_bind, k.rhoPiece h2]
  exacts [congrArg some (xor_three (fun p => (w.recAt p).rho) _), rfl]

theorem takeT (k : Knows w st b n J) (hn : 4 ≤ n) :
    ev (w.ans i) (st.takeT (fun _ => none) (w.expandA w.ρ) (w.tOpen (w.roles b + 1) (w.roles b))
      (w.tOpen (w.roles b + 2) (w.roles b))) = some w.t := by
  obtain ⟨h1, h2, h3⟩ := near (w.roles b)
  rw [Setup.tOpen, if_pos rfl, Setup.tOpen, if_neg h3, PState.takeT, k.me, ev_bind, k.valuesAt h1, Option.bind_some, ev_bind]
  refine (Option.bind_some _ _).trans ?_
  rw [ev_bind, ev_need _ ?_, Option.bind_some, ev_bind, k.tPiece hn _ h1, Option.bind_some, ev_bind, k.tPiece hn _ h2]
  exacts [congrArg some (add_three (fun p => tOf (w.expandA w.ρ) (w.pieceAt p)) _), rfl]

theorem rhoBody (k : Knows w st b n J) (hn : 6 ≤ n) (hn' : b ≠ 0 → 7 ≤ n) {j : Party} (hj : j ≠ w.roles b) :
    ev (w.ans i) (st.body (if w.roles.symm j = 0 then 6 else 5) j) = some (if w.roles.symm j = 0 then
      .rhoT (w.rhoOpen j (w.roles b)) (w.tOpen j (w.roles b)) else .rho (w.rhoOpen j (w.roles b))) := by
  obtain ⟨a, rfl⟩ := w.roles.surjective j
  have hab : a ≠ b := fun e => hj (by rw [e])
  rw [Equiv.symm_apply_apply]
  split_ifs with ha
  · exact k.body (.inl (hn' (ha ▸ hab.symm))) (by simp [Setup.body, hab, ha, ha ▸ hab])
  · exact k.body (.inl hn) (by simp [Setup.body, hab, ha])

theorem tBody (k : Knows w st b n J) (hn : 8 ≤ n) {j : Party} (hj : j ≠ w.roles b) :
    ev (w.ans i) (st.body (if w.roles.symm j = 0 then 6 else 7) j) = some (if w.roles.symm j = 0 then
      .rhoT (w.rhoOpen j (w.roles b)) (w.tOpen j (w.roles b)) else .t (w.tOpen j (w.roles b))) := by
  obtain ⟨a, rfl⟩ := w.roles.surjective j
  have hab : a ≠ b := fun e => hj (by rw [e])
  rw [Equiv.symm_apply_apply]
  split_ifs with ha
  · exact k.body (.inl (by omega)) (by simp [Setup.body, hab, ha, ha ▸ hab])
  · exact k.body (.inl hn) (by simp [Setup.body, hab, ha])

theorem rhoReceived (k : Knows w st b n J) (hn : 6 ≤ n) (hn' : b ≠ 0 → 7 ≤ n) :
    ev (w.ans i) st.rhoReceived = some (w.rhoOpen (w.roles b + 1) (w.roles b), w.rhoOpen (w.roles b + 2) (w.roles b)) := by
  obtain ⟨h1, h2, -⟩ := near (w.roles b)
  simp only [PState.rhoReceived, k.me, k.roles, ev_bind, k.rhoBody hn hn' h1, k.rhoBody hn hn' h2, Option.bind_some]
  split_ifs <;> rfl

theorem tReceived (k : Knows w st b n J) (hn : 8 ≤ n) :
    ev (w.ans i) st.tReceived = some (w.tOpen (w.roles b + 1) (w.roles b), w.tOpen (w.roles b + 2) (w.roles b)) := by
  obtain ⟨h1, h2, -⟩ := near (w.roles b)
  simp only [PState.tReceived, k.me, k.roles, ev_bind, k.tBody hn h1, k.tBody hn h2, Option.bind_some]
  split_ifs <;> rfl

theorem rhoNow (k : Knows w st b n J) (hn : 6 ≤ n) (hn' : b ≠ 0 → 7 ≤ n) :
    ev (w.ans i) (st.rhoNow fun _ => none) = some w.ρ := by
  rw [PState.rhoNow, ev_bind, k.rhoReceived hn hn']; exact k.takeRho

theorem echoTo (k : Knows w st b n J) (hn : 4 ≤ n) {j j' : Party} (h : third j j' ≠ w.roles b) :
    ev (w.ans i) (st.echoTo w.ρ w.t j j') = some (w.echo j j') := by
  rw [PState.echoTo, ev_bind, k.valuesAt h, Option.bind_some, ev_bind, k.piece hn h, k.sid]; rfl

theorem pieceHashOf (k : Knows w st b n J) (hn : 4 ≤ n) {j : Party} (h : j ≠ w.roles b) :
    ev (w.ans i) (st.pieceHashOf j) = some (w.pieceHash j) := by
  rw [PState.pieceHashOf, ev_bind, k.valuesAt h, Option.bind_some, ev_bind, k.piece hn h]; rfl

end Knows
end Nunatak.Engine.Keygen.Honest
