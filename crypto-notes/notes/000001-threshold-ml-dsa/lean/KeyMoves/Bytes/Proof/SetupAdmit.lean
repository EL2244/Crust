import KeyMoves.Bytes.Proof.RunKit

/-! # Bytes and symbols: Admit -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool}

theorem _root_.KeyMoves.Bytes.Case.Gives.simTo {α β : Type} {S : Term T → Prop} {u : Store F} {c : Code F α} {a : α} {b : β} {Q} {R : Store F → α → β → Prop} (h : X.Gives S u c a Q)
    (k : ∀ u', X.Next S u u' → Q u'.book → R u' a b) : X.Sim S u c (some b) R := by
  rw [← bind_pure c]; exact Sim.given h fun u' n q => .pure (k u' n q)
theorem _root_.KeyMoves.Bytes.Case.Sim.iff {α β : Type} {S : Term T → Prop} {u : Store F} {c : Code F α} {a : β} {R : Store F → α → β → Prop} {P Q : Prop} {i : Decidable P} {j : Decidable Q}
    (h : X.Sim S u c (@ite _ P i (some a) none) R) (e : Q ↔ P) : X.Sim S u c (@ite _ Q j (some a) none) R := by convert h
theorem _root_.KeyMoves.Bytes.Case.Rel.setups {b : Book F} {s s' : State (On T)} {p g g'} (h : X.Rel b s s') (e : X.Maps b (fun _ => X.Setup b (((s.place p).seat.map (·.2)).getD 0)) g g') :
    X.Rel b (s.put p { s.place p with setups := g }) (s'.put p { s'.place p with setups := g' }) := h.put { h.place p with setups := e }
theorem admit_ok (p kind L h l) : X.StepOk C i (.admit p kind L h l) := by
  intro k u s s' tr b₀ ev st y
  have hh : X.Name u.book h (b₀.name X.G h) := (st.kept.mono (by simp [Act.strings])).name
  have hl : X.Stays u.book (·.pairs X.G l) (b₀.pairs X.G l) := (st.kept.mono (by simp [Act.strings])).pairs
  let su (K) := KeyMoves.suOf X.G.D K kind L (b₀.name X.G h) (b₀.pairs X.G l)
  refine ⟨(val X.t (s'.seat X.G.D p)).bind fun z => some (claims z.1 L .accept (su z.1)), fun _ => False, fun _ => True, fun _ y' _ => y' = y, ?_, ?_, ?_,
    nofun, fun u₁ n w g => ⟨.refl w g, trivial⟩, fun b e v _ _ _ _ _ => .pure fun _ _ => ⟨rfl, nofun⟩, ?_, ?_⟩
  · refine (seat_sim st.base.rel).bind ?_
    rintro u₁ ⟨K, j⟩ _ - n ⟨rfl, -⟩
    exact ((suOf_gives (hh.up n.le) (hl.up n.le)).map _).simTo fun _ _ q => claims_tied q
  · rcases e : val X.t (s'.seat X.G.D p) with _ | z
    · simp
    · exact (claims_length (st.base.trace.seat_ok List.mem_cons_self (Can.of_val e).seat.seat).2.2.2.1).trans (by omega)
  · intro b e v hv _ _ _
    refine .pure fun _ _ => ?_
    simp only [hv, veil_seat_val _ _ _ X.t]
    cases val X.t (s'.seat X.G.D p) <;> rfl
  · rintro b _ e rfl; exact ⟨rfl, rfl⟩
  rintro u₁ _ e b le - - rfl - pr
  refine ⟨fun _ _ => False, ?_⟩
  generalize hN : Option.getD _ [] = N at pr ⊢
  rw [show (if (∀ n ∈ N, X.Pass u₁.signed ev n) ∧ ¬ Tr.Capped (F := F) s'.veil y then val X.t (KeyMoves.step X.G.D (X.G.picks C) k y s') else none) =
    (val X.t (s'.seat X.G.D p)).bind fun z => ((s'.place p).setups (su z.1)).bind fun x => (if (∀ n ∈ N, X.Pass u₁.signed ev n) ∧
      ∀ j ∈ L, s'.Signed X.G.D z.1 j (.claim z.1 j .accept (su z.1)) then some () else none).bind fun _ => some ([], { s'.put p { s'.place p with
        setups := update (s'.place p).setups (su z.1) (some { x with admitted := true }) } with past.admitted := su z.1 :: s'.past.admitted }) by
    simp only [y, Book.act, KeyMoves.step, KeyMoves.admit, Tr.Capped, val_bind, val_some?, val_guard, val_pure, su]
    by_cases c : ∀ n ∈ N, X.Pass u₁.signed ev n
    · simp only [eq_true c, true_and, not_false_eq_true, if_true]
    · simp only [eq_false c, false_and, if_false, Option.bind_none, Option.bind_fun_none]]
  refine Done.bind (seat_sim b.rel) ?_
  rintro u₂ ⟨K, j⟩ _ hz n ⟨rfl, sits⟩
  rw [hz] at hN; subst hN
  refine .given (suOf_gives ((hh.up le).up n.le) ((hl.up le).up n.le)) fun u₃ n₃ q => ?_
  have rel := b.rel.up n₃.fine (n.le.trans n₃.le)
  refine .bind (.need ((rel.place p).setups.rel _ _ q)) fun u₄ x x' _ n₄ r => ?_
  have sg : u₄.signed = u₁.signed := by rw [n₄.signed, n₃.signed, n.signed]
  refine .bind (sg ▸ claims_sim (q.up n₄.le) (sg ▸ pr)) fun u₅ _ _ _ n₅ _ => .of (.pure ?_)
  have le₅ : u₃.book ≤ u₅.book := n₄.le.trans n₅.le
  have rel₅ := rel.up n₅.fine le₅
  refine Post.tags rfl b n₅.wf n₅.fine (by have := n.le; have := n₃.le; order) rfl ?_ rfl (List.append_nil _).symm nofun (List.append_nil _).symm nofun
    (n₅.signed.trans sg) rfl
  exact { rel₅.setups ((rel₅.place p).setups.update n₅.fine (q.up le₅) (x := some { x with admitted := true }) (y := some { x' with admitted := true })
    (.some { r.up le₅ with admitted := rfl })) with }

end KeyMoves.Bytes.Setups
