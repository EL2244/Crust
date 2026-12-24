import Graupel.Adaptive.Whole.Proof.HopWait
import Graupel.Moves.Proof.NatCode
/-! # Across resharing: the code with waiting values over two pairs of routines on pads and coins -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
variable {Q Q' π π' τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} {L : Line}

section
variable {j : Judge R R'} {T : ℕ → j.W → Prop} {c u : ℕ} (less : ∀ k k' w, k ≤ k' → T k' w → T k w) (P : Setting E)
  {read : (z : Place L) → Prog Q R z.Ans} {read' : (z : Place L) → Prog Q' R' z.Ans} (hr : ∀ z, j.Still T c (read z) (read' z))
  {up : (z : Top) → Prog Q R (z.Ans engine)} {up' : (z : Top) → Prog Q' R' (z.Ans engine)} (hu : ∀ z, j.Still T u (up z) (up' z)) (v : RQ)
attribute [local irreducible] Common.each
include less hr
theorem still_nonce (y : At E L) : j.Still T (2 * c) (y.nonce P read v) (y.nonce P read' v) :=
  Still.mono less (c := 0 + c + c) ((hr _).bind fun _ => (hr _).bind fun _ => .pure less _) (by omega)
omit less in
theorem still_value (y : Live E L) : j.Still T c (y.value P read v) (y.value P read' v) := (hr _).map _
include hu
theorem still_lock (y : Live E L) (v' l') : j.Still T (5 * u + 2 * c) (y.lock P read up v v' l') (y.lock P read' up' v v' l') :=
  Still.mono less (c := 0 + c + c + 5 * u)
    ((Still.multipliers less hu _ _ _).bind fun _ => (hr _).bind fun _ => (hr _).bind fun _ => .pure less _) (by omega)
theorem still_response (y : Live E L) (v' l') : j.Still T (u + 4 * c) (y.response P read up v v' l') (y.response P read' up' v v' l') :=
  Still.mono less (c := 0 + u + c + c + 2 * c)
    ((still_nonce less P hr v _).bind fun _ => (hr _).bind fun _ => (hr _).bind fun _ => (hu _).bind fun _ => .pure less _) (by omega)
theorem still_worth (m : Memory E L) (x i) : j.Still T (5 * u + 4 * c) (m.worth P read up v x i) (m.worth P read' up' v x i) := by
  cases x <;> refine .elim (.pure less _) fun _ => .map _ ?_
  · exact (still_nonce less P hr v _).mono less (by omega)
  · exact (still_value P hr v _).mono less (by omega)
  · exact (still_lock less P hr hu v _ _ _).mono less (by omega)
  · exact (still_response less P hr hu v _ _ _).mono less (by omega)
omit hr hu
theorem still_due {stream : Stem × Digest → Prog Q R (Digest × Rounded)} {stream' : Stem × Digest → Prog Q' R' (Digest × Rounded)}
    (hs : ∀ z, j.Still T 0 (stream z) (stream' z)) (s : Commit.State (seals caps engine)) (m : Memory E L) (kept tid l pieces) :
    j.Still T 0 (m.due P s stream kept tid l pieces) (m.due P s stream' kept tid l pieces) := by
  unfold Memory.due
  split; · exact .pure less _
  split; · exact .pure less _
  exact .ite (.map _ (Still.each0 less fun _ => .ite (Still.behind less hs s _ _) (.pure less _))) (.pure less _)
omit P
variable {S : Pad.Setup} {C : Type} {cell : C → Pad.Cell S → Prog Q R S.G} {cell' : C → Pad.Cell S → Prog Q' R' S.G}
  (h : ∀ c z, j.Still T 0 (cell c z) (cell' c z))
include h
theorem still_padReal (x s) : j.Still T 0 (Pads.realHost S cell x s) (Pads.realHost S cell' x s) := by
  cases x
  exacts [.map _ (Still.padReal less (fun _ => .elim (h _ _) fun _ => .pure less _) _ _), .pure less _]
theorem still_padIdeal (x s) : j.Still T 0 (Pads.idealHost S cell x s) (Pads.idealHost S cell' x s) := by
  cases x
  exacts [.map _ (Still.padIdeal less (h _) _ _), .pure less _]
end
instance table_countable : ∀ z : Table' L, Countable z.Ans
  | .top z => Up.Sums.top_countable z
  | .own (.inl _) => inferInstanceAs (Countable Dig)
  | .own (.inr _) => inferInstanceAs (Countable (Dig × Rounded))
  | .place z => Falls.Wide.prf_countable (.coins z.j z.string z.u z.x)
  | .deal (.inl _) => inferInstanceAs (Countable Point)
  | .deal (.inr _) => inferInstanceAs (Countable Deal.Blinds)
  | .seal _ | .coin _ | .gate _ | .pad .. | .fresh _ => inferInstance
/-- The tables that the code reads itself, and not through the routines on pads and coins. -/
def Table'.shared : Table' L → Bool | .pad .. | .coin _ | .fresh _ => false | _ => true
/-- The two states agree on all but the routines' own parts. -/
def Waiting.Same (s : Waiting L π τ) (s' : Waiting L π' τ') : Prop :=
  s.seals = s'.seals ∧ s.body = s'.body ∧ s.stream = s'.stream ∧ s.gate = s'.gate ∧ s.kept = s'.kept
variable {j : Judge (Two R (Table'.Ans (L := L))) (Two R' (Table'.Ans (L := L)))} {P : Setting E} (κ : Dealt L)
  {Low : ℕ → π × τ → π' × τ' → j.W → Prop} {o : ℕ}
  (less : ∀ k k' a a' w, k ≤ k' → Low k' a a' w → Low k a a' w)
  (cells : ∀ a a' (z : Table' L), z.shared → j.Still (Low · a a') 0 (table z) (table z))
  {pad : (x : Pads.Call (pads L P) L.Place) → π → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (x.Reply × π)}
  {pad' : (x : Pads.Call (pads L P) L.Place) → π' → Prog (Q' ⊕ Table' L) (Two R' Table'.Ans) (x.Reply × π')}
  (hp : ∀ x k p c p' c' w, Low k (p, c) (p', c') w → j.J w (pad x p) (pad' x p') fun a b w' => a.1 = b.1 ∧ Low k (a.2, c) (b.2, c') w')
  {toss : Toss.Call coins → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × τ)}
  {toss' : Toss.Call coins → τ' → Prog (Q' ⊕ Table' L) (Two R' Table'.Ans) (Digest × τ')}
  (ht : ∀ x k p c p' c' w, Low (k + if x.isAsk then o else 0) (p, c) (p', c') w →
    j.J w (toss x c) (toss' x c') fun a b w' => a.1 = b.1 ∧ Low k (p, a.2) (p', b.2) w')
include hp in
theorem edges_follow (a name i k c c') : ∀ (l : List Party) p p' w, Low k (p, c) (p', c') w →
    j.J w (edges P pad a name i l p) (edges P pad' a name i l p') fun a b w' => a.1 = b.1 ∧ Low k (a.2, c) (b.2, c') w'
  | [], _, _, _, r => j.ret ⟨rfl, r⟩
  | _ :: l, _, _, _, r => j.bind (hp _ _ _ _ _ _ _ r) fun _ _ w e =>
      j.map (edges_follow a name i k c c' l _ _ w e.2) fun _ _ _ e' => ⟨by rw [e.1, e'.1], e'.2⟩
include less cells hp ht in
theorem waiting_follows : Follows j (waiting P κ pad toss) (waiting P κ pad' toss')
    (fun k _ s s' w => s.Same s' ∧ Low k (s.pads, s.coins) (s'.pads, s'.coins) w) ⟨0, o, o, 0, 0, 0, 0⟩ := by
  have ls (a a') : ∀ k k' w, k ≤ k' → Low k' a a' w → Low k a a' w := fun _ _ _ => less _ _ _ _ _
  have top (a a' z) := cells a a' (.top z) rfl
  have place (a a' z) := cells a a' (.place z) rfl
  have own (a a' z) := cells a a' (.own z) rfl
  have gate (a a' x s) := Still.late (ls a a') (fun z => cells a a' (.gate z) rfl) x s
  have cell (a a') (z : Commit.Cell (seals caps engine)) := Still.via (ls a a') (own a a') (Commit.factored _ z)
  have still {α : Type} {s : Waiting L π τ} {s' : Waiting L π' τ'} {p p'} (n : ℕ)
      (u : s.Same s' → j.Still (α := α) (Low · (s.pads, s.coins) (s'.pads, s'.coins)) 0 p p') :
      j.Still (fun k w => s.Same s' ∧ Low k (s.pads, s.coins) (s'.pads, s'.coins) w) n p p' := fun k w r =>
    j.mono (u r.1 k w (less _ _ _ _ _ (Nat.le_add_right ..) r.2)) fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  refine {
    less := fun _ _ _ _ _ _ l r => ⟨r.1, less _ _ _ _ _ l r.2⟩, low := Nat.zero_le _, low' := le_rfl
    up := fun _ _ _ _ => still _ fun _ => top _ _ _
    commit := fun _ s s' _ _ => still _ fun e => by
      show j.Still _ 0 (s.seals.read _ _ _) (s'.seals.read _ _ _); rw [← e.1]; exact Still.read (ls _ _) _ (cell _ _) _ _
    gate := fun _ s s' _ _ _ _ => still _ fun e => by
      show j.Still _ 0 (_ <$> Gate.lateHost _ _ s.gate) (_ <$> Gate.lateHost _ _ s'.gate); rw [← e.2.2.2.1]; exact (gate _ _ _ _).map _
    look := fun _ _ _ _ => still _ fun _ => place _ _ _
    grow := fun _ _ _ _ _ _ r => r, frees := rfl
    coin := fun m tid l pieces => ?_, edge := fun _ _ _ _ _ _ => ?_, value := fun _ _ => ?_, give := fun _ _ _ _ => ?_
    enter := fun _ _ _ => ?_, lot := fun _ _ _ _ _ => ?_, fix := fun _ _ _ => ?_
    bare := fun _ _ _ _ _ => ?_, «unseal» := fun _ h u => ?_, test := fun _ _ _ _ => ?_, settle := fun m W a => ?_
    free := fun _ _ _ _ _ => ?_, emit := fun _ _ _ _ => ?_, tell := fun _ _ => ?_, close := fun _ _ _ _ => ?_, mark := fun _ _ => ?_
    sync := fun _ _ _ => ?_ }
  all_goals rintro k ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, p', c'⟩ w ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
  all_goals
    have same {a b c d e} {p c' p' c''} :
        Waiting.Same (⟨a, b, c, d, e, p, c'⟩ : Waiting L π τ) (⟨a, b, c, d, e, p', c''⟩ : Waiting L π' τ') := ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine j.bind (still_due (ls _ _) P (fun z => own (p, c) (p', c') (.inr z)) s1 m s5 tid l pieces (k + o) w r) ?_
    rintro (_ | d | y) _ w ⟨rfl, r⟩
    · exact j.map (ht (.ask _ false) _ _ _ _ _ w r) fun _ _ _ e => ⟨e.1, same, e.2⟩
    · exact j.ret ⟨rfl, same, less _ _ _ _ _ (Nat.le_add_right ..) r⟩
    · exact j.map (ht (.ask _ true) _ _ _ _ _ w r) fun _ _ _ e => ⟨e.1, e.1 ▸ same, e.2⟩
  · exact j.map (hp _ k _ _ _ _ w (less _ _ _ _ _ (Nat.le_add_right ..) r)) fun _ _ _ e => ⟨e.1 ▸ rfl, same, e.2⟩
  · exact j.map (gate _ _ _ _ k w (less _ _ _ _ _ (Nat.le_add_right ..) r)) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · exact j.map (hp _ k _ _ _ _ w r) fun _ _ _ e => ⟨same, e.2⟩
  · exact j.ret ⟨same, r⟩
  · exact j.map (Still.lot (ls _ _) s1 _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · exact j.map (Still.lot (ls _ _) s1 _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (ht .draw k _ _ _ _ w r) ?_
    rintro ⟨u, c⟩ ⟨_, c'⟩ w ⟨rfl, r⟩
    exact j.draw _ fun x _ => j.map (Still.opens (ls _ _) s1 _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (mid := fun a b w => a.1 = b.1 ∧ Low k (a.2, c) (b.2, c') w) ?_ ?_
    · show j.J w ((s3 h).elim _ _) ((s3 h).elim _ _) _
      cases s3 h
      swap; · exact j.ret ⟨rfl, r⟩
      refine j.bind (still_nonce (ls _ _) P (place _ _) _ u k w r) ?_
      rintro y _ w ⟨rfl, r⟩
      exact j.bind (edges_follow hp _ _ _ _ _ _ _ _ _ w r) fun _ _ _ e => j.ret ⟨by rw [e.1], e.2⟩
    · rintro ⟨x, p⟩ ⟨_, p'⟩ w ⟨rfl, r⟩
      exact j.map (Still.opens (ls _ _) s1 _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · exact j.map (Still.test (ls _ _) s1 (cell _ _) _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (hp _ k _ _ _ _ w r) ?_
    rintro ⟨x, p⟩ ⟨_, p'⟩ w ⟨rfl, r⟩
    refine j.bind (Still.each0 (ls _ _) (fun _ => .ite (still_worth (ls _ _) P (place _ _) (top _ _) _ m _ _) (.pure (ls _ _) _)) k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    exact j.ret ⟨same, r⟩
  · exact j.map (gate _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ same, e.2⟩
  · exact j.map (gate _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (still_value P (place _ _) _ _ k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    exact j.map (hp _ k _ _ _ _ w r) fun _ _ _ e => ⟨e.1 ▸ rfl, same, e.2⟩
  · refine j.bind (still_response (ls _ _) P (place _ _) (top _ _) _ _ _ _ k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    refine j.bind (hp _ k _ _ _ _ w r) ?_
    rintro ⟨x, p⟩ ⟨_, p'⟩ w ⟨rfl, r⟩
    refine j.bind (still_lock (ls _ _) P (place _ _) (top _ _) _ _ _ _ k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    exact j.bind (hp _ k _ _ _ _ w r) fun _ _ _ e => j.ret ⟨by rw [e.1], same, e.2⟩
  · exact j.map (hp _ k _ _ _ _ w r) fun _ _ _ e => ⟨rfl, same, e.2⟩
  · exact j.map (hp _ k _ _ _ _ w r) fun _ _ _ e => ⟨same, e.2⟩
end Graupel.Reshare.Moves.Wide
