import Nunatak.Engine.Keygen.Proof.Control.Trace
/-! # The control against the host of the real game, on fixed answers

On fixed answers of the oracles, one round of the control against the host of the real game takes the three parties through
one round of the honest run: the host gives each honest party the messages of the round before, and the control steps the
corrupt party on the messages that it was shown. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Control
open Classical Finset Function Common Nunatak.Protocol Honest

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem result_map (h : (x : Q) → R x) (f : α → β) (p : Prog Q R α) : result h (f <$> p) = (result h p).map f := by
  rw [← bind_pure_comp, result_seq]; cases result h p <;> rfl

/-- A host whose answers from the state `s` are `a` and keep `s` gives the result on the answers `a`. -/
theorem result_serve (g : (x : Q') → R' x) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (a : (x : Q) → R x) (s : σ)
    (e : ∀ x, result g (h x s) = some (a x, s)) (p : Prog Q R α) :
    result g (p.serve h s) = (result a p).map (·, s) := by
  induction p with
  | ret b => rfl
  | draw l k ih => rfl
  | ask x k ih =>
    show result g (h x s >>= fun r => (k r.1).serve h r.2) = _
    rw [result_seq, e, Option.bind_some, ih]; rfl
end General

variable {G : FieldQ} {κ : Kem} {Yb X α : Type} {RX : X → Type} [Fintype Yb] [Nonempty Yb]

theorem result_of_ev {h : (x : PCall G κ) → x.Reply} {p : PProg G κ α} {a : α} (e : ev h p = some a) :
    result h p.run = some (some a) := by
  unfold ev at e
  cases e' : result h p.run with
  | none => simp [e'] at e
  | some o => simp only [e', Option.bind_some, id] at e; rw [e]

variable {w : Setup G κ Yb} {c : Party} {g : (x : Call G κ ⊕ X) → Two Call.Reply RX x}

/-- In the real game the host answers an honest party's calls as in the honest run. -/
theorem result_answer (hg : ∀ x, g (.inl x) = w.g x) (r : Run G κ Yb) (i : Party) (hc : r.coins i = w.coins i)
    (x : PCall G κ) (T : Tables G Yb) : result g (answer w.F c (.real : Mode G κ Yb X RX) r i x T) = some (w.ans i x, T) := by
  cases x with
  | oracle x => exact congrArg (fun y => some (y, T)) (hg x)
  | derive p ss s => simp only [answer]; split_ifs <;> rfl
  | seed p k s => simp only [answer]; split_ifs <;> rfl
  | keypair j => simp only [answer, Mode.real, hc]; rfl
  | encaps j ek => simp only [answer, Mode.real, hc, ite_self]; rfl
  | decaps j ct => simp only [answer, Mode.real, hc, ite_self]; rfl

/-- A delivery to an honest party that answers. -/
theorem result_deliver (hg : ∀ x, g (.inl x) = w.g x) {r : Run G κ Yb} {i : Party} (hi : i ≠ c) (hc : r.coins i = w.coins i)
    (hd : ¬ (r.party i).done) {bad : Option (Msg G κ)} {out : Outbox G κ} {st : PState G κ}
    (e : ev (w.ans i) ((r.party i).step (fun _ => none) w.expandA (inboxOf c r i bad true)) = some (out, st)) :
    result g (host w.F c w.expandA (fun _ => (.real : Mode G κ Yb X RX)) (.inr (.deliver 0 i bad true)) [r]) =
      some (some (showAll c out), [r.after i (r.party i).stage (some (out, st))]) := by
  simp only [host, List.getElem?_cons_zero, hi, hd, or_self, if_false, runStep, result_seq, result_map,
    result_serve g _ _ _ (fun x => result_answer hg r i hc x r.tables), result_of_ev e]
  rfl

/-- The control answers the corrupt party's calls as in the honest run, and the host keeps its state. -/
theorem result_own (hg : ∀ x, g (.inl x) = w.g x) (s : List (Run G κ Yb)) (p : Prog (PCall G κ) PCall.Reply α) :
    result g ((p.via (ownAnswer w.F (w.coins c))).serve
      (host w.F c w.expandA fun _ => (.real : Mode G κ Yb X RX)) s) = (result (w.ans c) p).map (·, s) := by
  rw [serve_via]
  refine result_serve g _ _ s (fun x => ?_) p
  cases x with
  | oracle x => exact congrArg (fun y => some (y, s)) (hg x)
  | _ => rfl

theorem toCorrupt_showAll (out : Outbox G κ) : toCorrupt c (some (showAll c out)) = out c := by
  simp only [toCorrupt, showAll, Option.bind_some]
  cases out c <;> simp [shown]

/-- The host's run and the control's state stand at `s` after `n` rounds. -/
structure At (w : Setup G κ Yb) (c : Party) (n : ℕ) (s : Stand G κ) (r : Run G κ Yb)
    (cs : PState G κ × Outbox G κ × Outbox G κ) : Prop where
  coins : ∀ i, i ≠ c → r.coins i = w.coins i
  party : ∀ i, i ≠ c → r.party i = s.1 i
  sent : ∀ i, i ≠ c → ∀ j, (if 1 ≤ n then r.sent (n - 1) i j else none) = s.2 i j
  own : cs.1 = s.1 c
  mine : cs.2.1 = s.2 c
  theirs : cs.2.2 = fun j => if j = c then none else s.2 j c

theorem parties (c : Party) : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ third (c + 1) c = c + 2 ∧ third (c + 2) c = c + 1 ∧
    ∀ j, j = c ∨ j = c + 1 ∨ j = c + 2 := by
  revert c; decide

/-- The host gives an honest party the messages of the round before. -/
theorem inbox_eq {n : ℕ} {s : Stand G κ} {r : Run G κ Yb} {i : Party} (hi : i ≠ c) (hself : s.2 i i = none)
    (hst : (r.party i).stage = n) (hsid : 3 ≤ n → (r.party i).sid = (r.party (third i c)).sid)
    (hsent : (if 1 ≤ n then r.sent (n - 1) (third i c) i else none) = s.2 (third i c) i) :
    inboxOf c r i (s.2 c i) true = fun j => s.2 j i := by
  have h3 : ∀ i j : Party, i ≠ c → j ≠ c → j ≠ third i c → j = i := by
    generalize c = c; revert c; decide
  funext j
  simp only [inboxOf, hst, true_and]
  by_cases e : j = c
  · rw [if_pos e, e]
  rw [if_neg e]
  by_cases e' : j = third i c
  · rw [if_pos e', e', ← hsent]
    refine if_congr ⟨And.left, fun h => ⟨h, ?_⟩⟩ rfl rfl
    by_cases h2 : n ≤ 2
    exacts [.inl h2, .inr (hsid (by omega))]
  · rw [if_neg e', h3 i j hi e e', hself]

/-- One round of the control takes the three parties through one round of the honest run. -/
theorem round (hg : ∀ x, g (.inl x) = w.g x) {n : ℕ} (hn : n < 10) {s s' : Stand G κ} {r : Run G κ Yb}
    {cs : PState G κ × Outbox G κ × Outbox G κ} (h : At w c n s r cs) (f : Fine w n s) (hself : ∀ i, s.2 i i = none)
    (e : Steps w s s') (f' : Fine w (n + 1) s') :
    ∃ r' cs', result g ((controlRound w.F c w.expandA (w.coins c) cs).serve
      (host w.F c w.expandA fun _ => (.real : Mode G κ Yb X RX)) [r]) = some (cs', [r']) ∧ At w c (n + 1) s' r' cs' := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := parties c
  obtain ⟨st, mine, theirs⟩ := cs
  obtain ⟨coins, party, sent, own, hm, ht⟩ := h
  dsimp only at own hm ht
  have nd (i : Party) : ¬ (s.1 i).done := by
    rw [PState.done, (f i).1, (f i).2.1]; simp; omega
  have ht' : theirs = fun j => s.2 j c := by
    rw [ht]; funext j; split_ifs with e
    · rw [e, hself]
    · rfl
  subst own hm ht'
  have i1 := inbox_eq (n := n) (s := s) (r := r) h1 (hself _) (by rw [party _ h1, (f _).1])
    (fun l => by rw [t1, party _ h1, party _ h2, (f _).2.2 l, (f _).2.2 l]) (by rw [t1]; exact sent _ h2 _)
  have d1 := result_deliver (bad := s.2 c (c + 1)) hg h1 (coins _ h1) (by rw [party _ h1]; exact nd _)
    (by rw [i1, party _ h1]; exact e (c + 1))
  rw [party _ h1, (f _).1] at d1
  set r₁ := r.after (c + 1) n (some (s'.2 (c + 1), s'.1 (c + 1))) with hr₁
  have p1 : r₁.party (c + 1) = s'.1 (c + 1) := update_self ..
  have p2 : r₁.party (c + 2) = s.1 (c + 2) := (update_of_ne h21 _ _).trans (party _ h2)
  have i2 := inbox_eq (n := n) (s := s) (r := r₁) h2 (hself _) (by rw [p2, (f _).1])
    (fun l => by rw [t2, p1, p2, (f _).2.2 l, (f' _).2.2 (by omega)]) (by
      rw [t2, ← sent _ h1]
      split_ifs with l
      · exact congrFun (congrFun (update_of_ne (by omega) _ _) _) _
      · rfl)
  have d2 := result_deliver (r := r₁) (bad := s.2 c (c + 2)) hg h2 (coins _ h2) (by rw [p2]; exact nd _)
    (by rw [i2, p2]; exact e (c + 2))
  rw [p2, (f _).1] at d2
  refine ⟨r₁.after (c + 2) n (some (s'.2 (c + 2), s'.1 (c + 2))),
    (s'.1 c, s'.2 c, fun j => if j = c then none else s'.2 j c), ?_, coins, fun i hi => ?_, fun i hi j => ?_, rfl, rfl, rfl⟩
  · simp only [controlRound, serve_seq, serve_call, result_seq, d1, d2, Option.bind_some, nd c, if_false,
      result_own hg, result_of_ev (e c), Option.map_some, toCorrupt_showAll, serve_pure]
    refine congrArg (fun o => some ((s'.1 c, s'.2 c, o), _)) (funext fun j => ?_)
    rcases all j with rfl | rfl | rfl <;> simp [*, h1.symm, h2.symm]
  · rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact (update_of_ne h21.symm _ _).trans p1
    · exact update_self ..
  · rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · simp [hr₁, Run.after, h21.symm]
    · simp [Run.after]

/-- The rounds of the control follow the chain of the honest run to states that agree. -/
theorem rounds (hg : ∀ x, g (.inl x) = w.g x) (l : List ℕ) {n : ℕ} (hn : n + l.length = 10) {s : Stand G κ}
    {r : Run G κ Yb} {cs : PState G κ × Outbox G κ × Outbox G κ} (h : At w c n s r cs) (f : Fine w n s)
    (e : Leads w l.length n s) :
    ∃ r' cs' s', result g ((l.foldlM (fun s _ => controlRound w.F c w.expandA (w.coins c) s) cs).serve
      (host w.F c w.expandA fun _ => (.real : Mode G κ Yb X RX)) [r]) = some (cs', [r']) ∧ At w c 10 s' r' cs' ∧
      Agree w.expandA s'.1 := by
  induction l generalizing n s r cs with
  | nil => exact ⟨r, cs, s, rfl, by simpa [show n = 10 from hn] using h, e⟩
  | cons a l ih =>
    obtain ⟨hself, s', e₁, f', e₂⟩ := e
    rw [List.length_cons] at hn
    obtain ⟨r', cs', d, h'⟩ := round hg (by omega) h f hself e₁ f'
    rw [List.foldlM_cons, serve_seq, result_seq, d, Option.bind_some]
    exact ih (by omega) h' f' e₂

end Nunatak.Engine.Keygen.Control
