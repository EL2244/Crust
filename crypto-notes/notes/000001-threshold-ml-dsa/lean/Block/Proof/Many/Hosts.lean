import Block.Proof.Many.Cells
/-! # Twins under two resources that agree on a session -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {σ σ' : Type}

abbrev World (σ : Type) := (Prep × σ) × Board rounds
abbrev Ora := Prog Oracle Oracle.Answer
/-- How a resource finds the key of a session, what it notes at a draw, and how it names. -/
structure Kind (σ : Type) where
  (key : ℕ → Task → σ → Pair) (next : ℕ → Task → σ → σ) (name : ℕ → Task → Named → Prep × σ → Prep × σ)
def Kind.draw (D : Kind σ) (bad : ℕ → Prop) (sid : ℕ) (t : Task) (N : Named) (k : σ) : Ora ((ℕ → Fetched) × σ) := do
  pure (deliver bad t N (← sample (totals (D.key sid t k) t)) (← sample Extra.law), D.next sid t k)
def toss (_ : ℕ) : Ora kit.Pub := sample (unif kit.Pub)
def host (D : Kind σ) (Q : Caps) (bad : ℕ → Prop) (i : ℕ) : (c : PCall) → World σ → Ora (PAns c × World σ)
  | .inl (.inl z), w => (·, w) <$> call z
  | .inl (.inr (.name sid t N)), w => pure ((), D.name sid t N w.1, w.2)
  | .inl (.inr (.fetch sid t new)), w => (fun r => (r.1, r.2, w.2)) <$> Prep.answer Q bad (D.draw bad) toss (some i) (.fetch sid t new) w.1
  | .inl (.inr (.join sid)), w => pure ((), (w.1.1.join sid, w.1.2), w.2)
  | .inl (.inr (.coin sid)), w => (fun r => (r.1, r.2, w.2)) <$> Prep.answer Q bad (D.draw bad) toss (some i) (.coin sid) w.1
  | .inr y, w => pure ((w.2.act bad i y).1, w.1, (w.2.act bad i y).2)
/-- The world has changed in the session `s` alone. -/
structure Moved (s : Option ℕ) (w₀ w : World σ) : Prop where
  prep : ∀ o, s ≠ some o → PrepCell o w₀.1.1 w.1.1
  board : ∀ o, s ≠ some o → BoardCell o w₀.2 w.2
  named : w.1.1.named = w₀.1.1.named
  count : w.1.1.count = w₀.1.1.count
  offer : w.2.offer = w₀.2.offer
  leave : w.2.leave = w₀.2.leave
  coins : w.1.1.coins = w₀.1.1.coins
theorem Moved.refl {s} {w : World σ} : Moved s w w := ⟨fun _ _ => .refl, fun _ _ => .refl, rfl, rfl, rfl, rfl, rfl⟩
variable (D : Kind σ) (D' : Kind σ') (s : Option ℕ) (G : Task → Prop) (w₀ : World σ) (w₀' : World σ')
/-- Nothing was drawn, or the session was drawn for the first time. -/
def Drew (w : World σ) (w' : World σ') : Prop :=
  (w.1.2 = w₀.1.2 ∧ w'.1.2 = w₀'.1.2 ∧ ∀ o, s = some o → (w.1.1.drawn o = none ↔ w₀.1.1.drawn o = none)) ∨
  ∃ o t N, s = some o ∧ w₀.1.1.named o = some (t, N) ∧ w₀.1.1.drawn o = none ∧ G t ∧ w.1.1.drawn o ≠ none ∧
    w.1.2 = D.next o t w₀.1.2 ∧ w'.1.2 = D'.next o t w₀'.1.2
structure InStep (w : World σ) (w' : World σ') : Prop where
  left : Moved s w₀ w
  right : Moved s w₀' w'
  prep : ∀ o, s = some o → PrepCell o w.1.1 w'.1.1
  board : ∀ o, s = some o → BoardCell o w.2 w'.2
  heads : ∃ l, w.2.heads = w₀.2.heads ++ l ∧ w'.2.heads = w₀'.2.heads ++ l
  drew : Drew D D' s G w₀ w₀' w w'
variable {D D' s G w₀ w₀'} {Q : Caps} {bad : ℕ → Prop} {i : ℕ}
theorem InStep.give {w : World σ} {w' : World σ'} (h : InStep D D' s G w₀ w₀' w w') {sid new f k k'} (e : s = some sid)
    (d : Drew D D' s G w₀ w₀' ((w.1.1.give i sid new f, k), w.2) ((w'.1.1.give i sid new f, k'), w'.2)) :
    InStep D D' s G w₀ w₀' ((w.1.1.give i sid new f, k), w.2) ((w'.1.1.give i sid new f, k'), w'.2) := by
  have ne {o} (c : s ≠ some o) : o ≠ sid := fun e' => c (e' ▸ e)
  exact ⟨⟨fun o c => (h.left.prep o c).trans (give_frame (ne c)), h.left.board, h.left.named, h.left.count, h.left.offer, h.left.leave, h.left.coins⟩,
    ⟨fun o c => (h.right.prep o c).trans (give_frame (ne c)), h.right.board, h.right.named, h.right.count, h.right.offer, h.right.leave, h.right.coins⟩,
    fun o c => by cases e.symm.trans c; exact give_pair (h.prep _ e) _ _, h.board, h.heads, d⟩
theorem InStep.act (offer : w₀'.2.offer = w₀.2.offer) (leave : w₀'.2.leave = w₀.2.leave) {w : World σ} {w' : World σ'}
    (h : InStep D D' s G w₀ w₀' w w') {y} (l : Local s G (.inr y)) : (w.2.act bad i y).1 = (w'.2.act bad i y).1 ∧
      InStep D D' s G w₀ w₀' (w.1, (w.2.act bad i y).2) (w'.1, (w'.2.act bad i y).2) := by
  obtain ⟨a, b, v, e, e'⟩ := act_pair (bad := bad) (i := i) l h.board (h.right.offer.trans (offer.trans h.left.offer.symm))
    (h.right.leave.trans (leave.trans h.left.leave.symm))
  obtain ⟨u, f, f'⟩ := h.heads
  have x := act_frame (B := w.2) (bad := bad) (i := i) l; have x' := act_frame (B := w'.2) (bad := bad) (i := i) l
  exact ⟨a, ⟨h.left.prep, fun o c => (h.left.board o c).trans (x.1 o c), h.left.named, h.left.count, x.2.1.trans h.left.offer, x.2.2.trans h.left.leave, h.left.coins⟩,
    ⟨h.right.prep, fun o c => (h.right.board o c).trans (x'.1 o c), h.right.named, h.right.count, x'.2.1.trans h.right.offer,
      x'.2.2.trans h.right.leave, h.right.coins⟩, h.prep, b, ⟨u ++ v, by rw [e, f, List.append_assoc], by rw [e', f', List.append_assoc]⟩, h.drew⟩
/-- The keys agree wherever a first draw is allowed. -/
def KeysAgree (D : Kind σ) (D' : Kind σ') (s : Option ℕ) (G : Task → Prop) (w₀ : World σ) (w₀' : World σ') : Prop := ∀ o t N, s = some o → G t →
  w₀.1.1.named o = some (t, N) → w₀.1.1.drawn o = none → D'.key o t w₀'.1.2 = D.key o t w₀.1.2
theorem host_step (offer : w₀'.2.offer = w₀.2.offer) (leave : w₀'.2.leave = w₀.2.leave) (keys : KeysAgree D D' s G w₀ w₀') (c w w')
    (l : Local s G c) (h : InStep D D' s G w₀ w₀' w w') :
    Sim (fun r r' => r.1 = r'.1 ∧ Told w₀.1.1.named i c r.1 ∧ InStep D D' s G w₀ w₀' r.2 r'.2) (host D Q bad i c w) (host D' Q bad i c w') := by
  rcases c with (z | y) | y
  · exact (Sim.refl _).map fun _ _ e => ⟨e, trivial, h⟩
  · cases y with
    | name => exact l.elim
    | coin => exact l.elim
    | join sid =>
      have ne {o} (c : s ≠ some o) : home sid ≠ o := fun e => c (e ▸ l)
      exact .ret ⟨rfl, trivial, ⟨fun o c => (h.left.prep o c).trans (join_frame (ne c)), h.left.board, h.left.named, h.left.count, h.left.offer,
        h.left.leave, h.left.coins⟩, ⟨fun o c => (h.right.prep o c).trans (join_frame (ne c)), h.right.board, h.right.named, h.right.count,
        h.right.offer, h.right.leave, h.right.coins⟩, fun o c => join_pair (h.prep o c) _, h.board, h.heads, h.drew⟩
    | fetch sid t new =>
      obtain ⟨⟨b, k⟩, B⟩ := w; obtain ⟨⟨b', k'⟩, B'⟩ := w'
      have p : PrepCell sid b b' := h.prep _ l.1
      simp only [host, Prep.answer, p.may, p.drawn]
      cases e : b.may bad i sid t new with
      | none => exact .ret ⟨rfl, nofun, h⟩
      | some N =>
        have m := may_some e
        have nm : w₀.1.1.named sid = some (t, N) := (congrFun h.left.named sid).symm.trans m.1
        have told {f} : Told w₀.1.1.named i (.inl (.inr (.fetch sid t new))) (some f) := fun _ => ⟨⟨N, nm⟩, m.2⟩
        have got {f} : (b.give i sid new f).drawn sid ≠ none := by simp [Prep.give]
        cases d : b.drawn sid with
        | some f =>
          refine .ret ⟨rfl, told, h.give l.1 (h.drew.imp (fun x => ⟨x.1, x.2.1, fun o c => ?_⟩) ?_)⟩
          · cases l.1.symm.trans c
            exact iff_of_false got fun z => nomatch d.symm.trans ((x.2.2 _ c).2 z)
          · rintro ⟨o, t', N', c, x₁, x₂, x₃, -, x₅⟩
            cases l.1.symm.trans c
            exact ⟨_, t', N', c, x₁, x₂, x₃, got, x₅⟩
        | none =>
          rcases h.drew with ⟨rfl, rfl, x⟩ | ⟨o, _, _, c, _, _, _, x, _⟩
          swap; · cases l.1.symm.trans c; exact (x d).elim
          have was := (x _ l.1).1 d
          simp only [Option.elim, Kind.draw, keys _ _ _ l.1 l.2 nm was]
          exact .draw _ fun _ => .draw _ fun _ => .ret ⟨rfl, told, h.give l.1 (.inr ⟨_, t, N, l.1, nm, was, l.2, got, rfl, rfl⟩)⟩
  · exact .ret ⟨(h.act offer leave l).1, by cases y <;> trivial, (h.act offer leave l).2⟩
theorem InStep.start {w : World σ} {w' : World σ'} (p : ∀ o, s = some o → PrepCell o w.1.1 w'.1.1) (b : ∀ o, s = some o → BoardCell o w.2 w'.2) :
    InStep D D' s G w w' w w' :=
  ⟨.refl, .refl, p, b, ⟨[], (List.append_nil _).symm, (List.append_nil _).symm⟩, .inl ⟨rfl, rfl, fun _ _ => .rfl⟩⟩
end Block.Many
