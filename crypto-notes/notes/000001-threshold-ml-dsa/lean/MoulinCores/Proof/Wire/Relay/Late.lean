import MoulinCores.Proof.Wire.Relay.Moves

/-! # The steps that send a message, and the call for the verdict -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C : Finset p.Party) (N : Counts) (key : Key)

/-- All honest members of `O` have sent under the label. -/
def All (B : Book p) (O : Finset p.Party) (l : Label) : Prop := ∀ i ∈ O \ C, Sent B i l
/-- What the translator learns from the reply of the ideal steps, where `B` is their book after the call, and `P` says that it asks for the
verdict. -/
def Learnt (V : Vault p) (B : Book p) (c : p.Crew) (j : p.Party) (M M' : Notes R) (P : Prop) : Label → Prop
  | l@(.top a _) => ∃ w : High, M' = { M with arc := update M.arc a fun i => if w i = 0 then M.arc a i else w i } ∧
      (∀ i, w i = 0 ∨ w i = (V.tries a).arc i) ∧
      (∀ i, j ∈ p.openers c (p.slot i) → All C B (p.openers c (p.slot i)) l → w i = (V.tries a).arc i) ∧
      (All C B (p.signers c) l → w = (V.tries a).arc)
  | l@(.stage a s v) => M' = { M with
      low := update M.low a (M.low a + fun i =>
        if p.stage (p.slot i) = s ∧ j ∈ p.openers c (p.slot i) ∧ All C B (p.openers c (p.slot i)) l then V.low key a v.chal i else 0)
      mask := update M.mask a (if s = p.last ∧ All C B (p.signers c) l then V.masked key a v else M.mask a) }
  | l@(.release a v) => M' = M ∧ (P ↔ All C B (p.signers c) l ∧ v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal ∧ v.mask = V.masked key a v) ∧
      (P → B.agreed a = some v)

/-- The code gives the value `a` for certain, and keeps the state. -/
def Gives {τ α : Type} (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (t : τ) (c : Code p α) (a : α) : Prop :=
  lawWith (withG g h) c t = .pure (a, t)
namespace Gives
variable {g} {τ α β : Type} {h : (x : Ask p) → τ → PMF (x.Reply × τ)} {t : τ} {c c' : Code p α} {a : α}
theorem of_eq (e : c = c') (k : Gives g h t c' a) : Gives g h t c a := e ▸ k
theorem ret (a : α) : Gives g h t (pure a) a := rfl
theorem seq {f : α → Code p β} {b : β} (k : Gives g h t c a) (k' : Gives g h t (f a) b) : Gives g h t (c >>= f) b := by
  rw [Gives, lawWith_seq, k, PMF.pure_bind]; exact k'
theorem map (k : Gives g h t c a) (f : α → β) : Gives g h t (f <$> c) (f a) := k.seq rfl
theorem ends (k : Gives g h t c a) {f : α → β} : Gives g h t (c >>= fun y => pure (f y)) (f a) := k.seq rfl
theorem ask {z : Ask p} {y : z.Reply} (e : h z t = .pure (y, t)) : Gives g h t (vault z) y := (lawWith_vault g h z t).trans e
theorem cast {b : α} (k : Gives g h t c a) (e : a = b) : Gives g h t c b := e ▸ k
end Gives

/-- The host refuses the steps after the message. -/
def Idle {τ : Type} (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (t : τ) : Prop := ∀ z, Ask.Ahead z = false → h z t = .pure (z.refuse, t)
theorem idle_half (V : Vault p) : Idle (half key) V := fun z e => by simp [half, e]
theorem idle_echoed (x : Call p) (r : x.Reply) : Idle (echoed x r) () := fun z e => by
  cases z <;> first | exact Bool.noConfusion e | (cases x <;> rfl)
/-- The runs of a step that may send a message, beside the true vault and beside a host that refuses. -/
structure Runs (B : Book p) (V : Vault p) (x : Call p) (r r' : x.Reply) (B' : Book p) : Prop where
  true : Gives g (Vault.answer key) V (Book.step C N x B) (r', B')
  idle : ∀ (τ : Type) h (t : τ), Idle h t → Gives g h t (Book.step C N x (blank B)) (r, blank B')
  asked : B'.asked = B.asked ∧ B'.tests = B.tests

theorem onSlots_filter {β : Type} [Zero β] (P : p.Slot → Prop) [DecidablePred P] (v : Place → β) :
    onSlots {b | P b} v = fun i => if P (p.slot i) then v i else 0 := funext fun i => by simp only [onSlots, mem_filter, mem_univ, true_and]

theorem learn_last (M : Notes R) (n i j κ ψ D c) : M.learn (.act n (.open i j κ)) (some (ψ, some (D, c))) =
    { M with low := update M.low (n, i) (M.low (n, i) + ψ), mask := update M.mask (n, i) D } := rfl

theorem late_runs (B : Book p) (V : Vault p) (x : Call p) (hx : Call.Late x) (M : Notes R) :
    ∃ r r' B', Runs g C N key B V x r r' B' ∧ ∀ (W : Desk R) named marks,
      ((W.note named marks (blank B') x r).2 = none ∧ M.learn x r' = M) ∨ ∃ j l q, (W.note named marks (blank B') x r).2 = some (j, l) ∧
        B.At l.attempt.1 q ∧ Learnt C key V B' q.crew j M (M.learn x r') (Call.Agreed x r') l := by
  have refused {n y} (e : Book.step C N (.act n y) B = pure (none, B))
      (e' : Book.step C N (.act n y) (blank B) = pure (none, blank B)) : ∃ r r' B', Runs g C N key B V (.act n y) r r' B' ∧
      ∀ (W : Desk R) named marks, ((W.note named marks (blank B') (.act n y) r).2 = none ∧ M.learn (.act n y) r' = M) ∨
        ∃ j l q, (W.note named marks (blank B') (.act n y) r).2 = some (j, l) ∧ B.At l.attempt.1 q ∧
          Learnt C key V B' q.crew j M (M.learn (.act n y) r') (Call.Agreed (.act n y) r') l :=
    ⟨none, none, B, ⟨.of_eq e (.ret _), fun _ _ _ _ => .of_eq e' (.ret _), rfl, rfl⟩, fun _ _ _ => .inl (by cases y <;> exact ⟨rfl, rfl⟩)⟩
  cases x with
  | act n y =>
    cases hk : B.key with
    | none => exact refused (by simp only [Book.step, hk]) (by simp only [Book.step, hk])
    | some k =>
    cases hr : B.requests[n]? with
    | none => exact refused (by simp only [Book.step, hk, hr]) (by simp only [Book.step, hk, hr])
    | some q =>
    have e : Book.step C N (.act n y) B = B.act C N k.pk n q y := by simp only [Book.step, hk, hr]
    have e' : Book.step C N (.act n y) (blank B) = (blank B).act C N k.pk n q y := by simp only [Book.step, hk, hr]
    cases y with
    | top i j msg =>
      simp only [Book.act] at e e'
      by_cases h : (B.phase j (n, i)).map (·.1) = some .ready
      · rw [if_pos h] at e e'
        by_cases all : ∀ l ∈ p.signers q.crew \ C, update (B.tops (n, i)) j (some msg) l = some msg
        · rw [if_pos all] at e e'
          have t := Gives.of_eq (g := g) (h := Vault.answer key) (t := V) e (((Gives.ask rfl).map _).map _)
          refine ⟨_, _, _, ⟨t, fun _ _ _ k => .of_eq e' (((Gives.ask (k _ rfl)).map _).map _), ?_⟩,
            fun _ _ _ => .inr ⟨j, .top (n, i) msg, q, rfl, hr, _, rfl, ?_⟩⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨fun _ => .inr rfl, fun _ _ _ => rfl, fun _ => rfl⟩
        · rw [if_neg all] at e e'
          have t := Gives.of_eq (g := g) (h := Vault.answer key) (t := V) e (((Gives.ask rfl).map _).map _)
          refine ⟨_, _, _, ⟨t, fun _ _ _ k => .of_eq e' (((Gives.ask (k _ rfl)).map _).map _), ?_⟩,
            fun _ _ _ => .inr ⟨j, .top (n, i) msg, q, rfl, hr, _, rfl, fun l => ?_, fun l a b => ?_, fun a => ?_⟩⟩
          · exact ⟨rfl, rfl⟩
          · simp only [onSlots]; split_ifs <;> simp
          · exact if_pos (mem_filter.2 ⟨mem_univ _, a, fun l' h' => by simpa [Sent] using b l' h'⟩)
          · exact (all fun l' h' => by simpa [Sent] using a l' h').elim
      · rw [if_neg h] at e e'; exact refused e e'
    | «open» i j κ =>
      simp only [Book.act] at e e'
      split at e
      · next s v h =>
        simp only [h] at e'
        by_cases c : (∀ b, p.stage b = s → B.held j (.block (q.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → B.Free j q.crew (.kit κ))
        · replace e := e.trans (if_pos c); replace e' := e'.trans (if_pos c)
          generalize (if s = p.last then ({ v with kit := κ } : View) else v) = v' at e e'
          by_cases all : s = p.last ∧ ∀ l ∈ p.signers q.crew \ C, update (B.opens (n, i) s) j (some v') l = some v'
          · simp only [if_pos all] at e e'
            have t := Gives.of_eq (g := g) (h := Vault.answer key) (t := V) e
              (((Gives.ask rfl).seq ((Gives.ask rfl).seq ((Gives.ask rfl).ends))).map _)
            refine ⟨some (0, some (0, False, none)), _, _, ⟨t, fun _ _ _ k => .of_eq e'
              ((((Gives.ask (k _ rfl)).seq ((Gives.ask (k _ rfl)).seq ((Gives.ask (k _ rfl)).ends))).map _).cast rfl), ?_⟩,
              fun _ _ _ => .inr ⟨j, .stage (n, i) s v', q, ?_, hr, ?_⟩⟩
            · exact ⟨rfl, rfl⟩
            · simp [Desk.note, Book.setPhase]
            · clear e e' t refused
              refine (learn_last M n i j κ _ _ _).trans ?_
              simp only [All, Sent, update_self, if_pos all, onSlots_filter]
          · simp only [if_neg all] at e e'
            have t := Gives.of_eq (g := g) (h := Vault.answer key) (t := V) e (((Gives.ask rfl).ends).map _)
            refine ⟨some (0, none), _, _, ⟨t, fun _ _ _ k => .of_eq e' (((Gives.ask (k _ rfl)).ends).map _), ?_⟩,
              fun _ _ _ => .inr ⟨j, .stage (n, i) s v', q, ?_, hr, ?_⟩⟩
            · exact ⟨rfl, rfl⟩
            · simp [Desk.note, Book.setPhase]
            · clear e e' t refused
              simp only [Learnt, Notes.learn, Option.elim, All, Sent, update_self, if_neg all, onSlots_filter]
        · exact refused (e.trans (if_neg c)) (e'.trans (if_neg c))
      · next h =>
        split at e'
        · next s v h' => exact (h s v h').elim
        · exact refused e e'
    | release i j =>
      simp only [Book.act] at e e'
      split at e
      · next v h =>
        simp only [h] at e'
        by_cases c : B.held j (.nonce (q.nonce i)) = some (.bound (n, i))
        · rw [if_pos c] at e e'
          by_cases all : ∀ l ∈ p.signers q.crew \ C, update (B.releases (n, i)) j (some v) l = some v
          · rw [if_pos all] at e e'
            have t := Gives.of_eq (g := g) (h := Vault.answer key) (t := V) e (((Gives.ask rfl).ends).map _)
            refine ⟨some (some False), _, _, ⟨t, fun _ _ _ k => .of_eq e' ((((Gives.ask (k _ rfl)).ends).map _).cast ?_), ?_⟩,
              fun _ _ _ => .inr ⟨j, .release (n, i) v, q, ?_, hr, rfl, ⟨fun t => ⟨?_, t⟩, fun t => t.2⟩, fun t => ?_⟩⟩
            · refine Prod.ext rfl ((if_neg not_false).trans ?_)
              dsimp only; split_ifs <;> rfl
            · dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
            · simp only [Desk.note]; split_ifs <;> simp
            · intro l hl; dsimp only; split_ifs <;> simpa [Sent] using all l hl
            · dsimp only [Call.Agreed] at t ⊢; rw [if_pos t]; simp
          · rw [if_neg all] at e e'
            have t := Gives.of_eq (g := g) (h := Vault.answer key) (t := V) e ((Gives.ret _).map _)
            refine ⟨some none, _, _, ⟨t, fun _ _ _ _ => .of_eq e' ((Gives.ret _).map _), ?_⟩,
              fun _ _ _ => .inr ⟨j, .release (n, i) v, q, ?_, hr, rfl, ⟨False.elim, fun t => all fun l hl => ?_⟩, False.elim⟩⟩
            · exact ⟨rfl, rfl⟩
            · simp [Desk.note]
            · simpa [Sent] using t.1 l hl
        · rw [if_neg c] at e e'; exact refused e e'
      · next h =>
        split at e'
        · next v h' => exact (h v h').elim
        · exact refused e e'
    | _ => cases hx
  | _ => cases hx

/-- The call for the verdict. -/
theorem ask_run {B : Book p} {a : Name} {v : View} {q} (hk : B.key ≠ none) (hq : B.At a.1 q) (hv : B.agreed a = some v) (hn : a ∉ B.asked)
    (ht : B.tests < N.tests) (V : Vault p) : lawWith (withG g (Vault.answer key)) (Book.step C N (.act a.1 (.ask a.2)) B) V =
      .pure ((some (if (V.kits v.kit).Passes p.k v.mask then some (modq ((V.tries a).noise.1 + scale v.chal key.2.1)) else none),
        { B with asked := insert a B.asked, tests := B.tests + 1 }), V) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Book.step, hk, show B.requests[a.1]? = some q from hq, Book.act, hv, if_pos (And.intro hn ht)]
  exact ((Gives.ask rfl).map _).map _

end MoulinCores.Wire.Relay
