import OutsideTables.Proof.Engine.Over.Basic
import OutsideTables.Proof.Engine.Over.Kernel

/-! # Moves of signers read neither the list of made items nor nonces and kits -/
noncomputable section
namespace OutsideTables.Run.Over
open Common Common.KeyOnly Finset Function Classical Wire
open MoulinTables (Name Item)
open OutsideTables.Run.Kernel
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key} {α : Type}
attribute [local instance] exactDraws

/-- The book with another set of made items. -/
abbrev wear (M : Set Item) (B : Book p) : Book p := { B with made := M }
/-- The calls of signers, and `H₊`. -/
def Signs : Call p → Prop | .key | .nonce .. | .kit .. | .commit .. | .order .. => False | _ => True
theorem ite_congr' {β γ : Type 1} {P P' : Prop} [Decidable P] [Decidable P'] {a b : β} {a' b' : γ} {f : γ → β} (h : P ↔ P') (h₁ : P → a = f a')
    (h₂ : ¬ P → b = f b') : (if P then a else b) = f (if P' then a' else b') := by
  by_cases c : P
  · rw [if_pos c, if_pos (h.1 c), h₁ c]
  · rw [if_neg c, if_neg (mt h.2 c), h₂ c]
theorem onList_wear (M) (B : Book p) (j n) (f f' : Open p → Option (Book p)) (h : ∀ o, f' o = (f o).map (wear M)) :
    (wear M B).onList j n f' = ((B.onList j n f).1, wear M (B.onList j n f).2) := by
  unfold Book.onList
  show (B.lists j n).elim _ _ = _
  cases B.lists j n with
  | none => rfl
  | some o => simp only [Option.elim_some, h]; cases f o <;> rfl
theorem step_wear (M) (gate : Prop) (x : Call p) (hx : Signs x) (B : Book p) :
    Book.step C Cs cap gate x (wear M B) = (fun r => (r.1, wear M r.2)) <$> Book.step C Cs cap gate x B := by
  unfold Book.step
  show (match B.key with | some k => _ | none => _) = _
  cases B.key with
  | none => cases x <;> first | exact hx.elim | rfl
  | some k =>
    cases x <;> try exact hx.elim
    case plus => simp only [Book.act, Functor.map_map]
    case list j n msg pairs named =>
      simp only [Book.act]
      refine ite_congr' Iff.rfl (fun _ => ite_congr' Iff.rfl (fun _ => ?_) fun _ => rfl) fun _ => rfl
      rw [Functor.map_map]; rfl
    case mask j n i =>
      simp only [Book.act]
      show (B.lists j n).elim _ _ = _
      cases B.lists j n with
      | none => rfl
      | some o =>
        simp only [Option.elim_some]
        cases o.seeds with
        | none => rfl
        | some e =>
          refine ite_congr' Iff.rfl (fun _ => ?_) fun _ => rfl
          rw [_root_.map_bind]
          refine congrArg _ (funext fun π => ?_)
          cases π with
          | none => rfl
          | some π =>
            show (B.records n).elim _ _ = _ <$> (B.records n).elim _ _
            cases B.records n with
            | none => rfl
            | some r => exact ite_congr' Iff.rfl (fun _ => by rw [Functor.map_map]; rfl) fun _ => rfl
    case ask n i =>
      simp only [Book.act]
      show (B.records n).elim _ _ = _
      cases B.records n with
      | none => rfl
      | some r =>
        simp only [Option.elim_some]
        cases r.masks i with
        | none => rfl
        | some y => exact ite_congr' Iff.rfl (fun _ => by rw [Functor.map_map]; rfl) fun _ => rfl
    case seeds | «open» | respond | «show» =>
      exact congrArg pure (onList_wear M B _ _ _ _ fun o => by split_ifs <;> rfl)
    case answer j n i =>
      refine congrArg pure (onList_wear M B _ _ _ _ fun o => ?_)
      cases o.picks[i]? <;> cases o.told i <;> first | rfl | (dsimp only; split_ifs <;> rfl)
    case spend j y =>
      refine congrArg pure (Prod.ext rfl ?_)
      show (match B.mark j y with | .listed n | .masked n => _ | _ => _) = wear M (match B.mark j y with | .listed n | .masked n => _ | _ => _)
      cases B.mark j y <;> rfl
    all_goals first | rfl | (simp only [Book.act, map_pure]; refine congrArg pure ?_; split_ifs <;> first | rfl | contradiction)

theorem leaves_ite {Q : Type} {A : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q A α} (h : Leaves P a) (h' : Leaves P b) :
    Leaves P (if c then a else b) := by split_ifs <;> assumption
/-- Such a call keeps the key and the requests. -/
theorem step_keeps (gate : Prop) (x : Call p) (hx : Signs x) (B : Book p) :
    Leaves (fun r => r.2.key = B.key ∧ r.2.orders = B.orders) (Book.step C Cs cap gate x B) := by
  have lists (j n) (f : Open p → Option (Book p)) (h : ∀ o, ∀ B' ∈ f o, B'.key = B.key ∧ B'.orders = B.orders) :
      (B.onList j n f).2.key = B.key ∧ (B.onList j n f).2.orders = B.orders := by
    unfold Book.onList
    cases B.lists j n with
    | none => exact ⟨rfl, rfl⟩
    | some o =>
      simp only [Option.elim_some]
      rcases e : f o with _ | B'
      exacts [⟨rfl, rfl⟩, h o B' e]
  unfold Book.step
  split
  · cases x <;> try exact hx.elim
    case plus => exact leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)
    case seeds | «open» | respond | «show» =>
      refine lists _ _ _ fun o B' e => ?_
      split_ifs at e <;> cases e <;> exact ⟨rfl, rfl⟩
    case answer j n i =>
      refine lists _ _ _ fun o B' e => ?_
      split at e
      · split_ifs at e <;> cases e; exact ⟨rfl, rfl⟩
      · cases e
    case mask j n i =>
      simp only [Book.act]
      cases B.lists j n with
      | none => exact ⟨rfl, rfl⟩
      | some o =>
        simp only [Option.elim_some]
        cases o.seeds with
        | none => exact ⟨rfl, rfl⟩
        | some e =>
          dsimp only
          generalize pick _ o.list e i = q
          refine leaves_ite (leaves_bind (leaves_true q) fun π _ => ?_) ⟨rfl, rfl⟩
          cases π with
          | none => exact ⟨rfl, rfl⟩
          | some π =>
            show Leaves _ ((B.records n).elim _ _)
            cases B.records n with
            | none => exact ⟨rfl, rfl⟩
            | some r => exact leaves_ite (leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩
    case ask n i =>
      simp only [Book.act]
      cases B.records n with
      | none => exact ⟨rfl, rfl⟩
      | some r =>
        simp only [Option.elim_some]
        cases r.masks i with
        | none => exact ⟨rfl, rfl⟩
        | some y => exact leaves_ite (leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩
    case spend j y => simp only [Book.act]; split <;> exact ⟨rfl, rfl⟩
    case list => exact leaves_ite (leaves_ite (leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    case drop | close | restart => exact ⟨rfl, rfl⟩
    all_goals simp only [Book.act]; split_ifs <;> exact ⟨rfl, rfl⟩
  · cases x <;> first | exact hx.elim | exact ⟨rfl, rfl⟩
/-- Calls that read the key, nonces or kits of the vault on messages. -/
def items : Bytes ⊕ Ask p → Bool | .inr .key | .inr (.nonce ..) | .inr (.kit ..) => true | _ => false
theorem zero_bind {Q β : Type} {A : Q → Type} {o : Q → Bool} {x : Prog Q A α} {f : α → Prog Q A β} (a : x.Calls o 0) (b : ∀ y, (f y).Calls o 0) :
    (x >>= f).Calls o 0 := Prog.Calls.bind a b
theorem step_items (gate : Prop) (x : Call p) (hx : Signs x) (B : Book p) : (Book.step C Cs cap gate x B).Calls items 0 := by
  have v (z : Ask p) (h : items (.inr z) = false) : (vault z).Calls items 0 := Prog.Calls.call_zero h 0
  have h (z : Bytes) : (hash (p := p) z).Calls items 0 := Prog.Calls.call_zero rfl 0
  unfold Book.step
  split
  · cases x <;> try exact hx.elim
    case plus => exact Prog.Calls.map (v _ rfl)
    case list => exact Prog.Calls.ite (Prog.Calls.ite (Prog.Calls.map (v _ rfl)) trivial) trivial
    case mask j n i =>
      simp only [Book.act]
      cases B.lists j n with
      | none => trivial
      | some o =>
        simp only [Option.elim_some]
        split
        · refine Prog.Calls.ite (zero_bind ?_ fun π => ?_) trivial
          · refine zero_bind (v _ rfl) fun _ => zero_bind (zero_bind (h _) fun _ => zero_bind (h _) fun _ => trivial) fun _ => zero_bind ?_ fun _ => trivial
            exact (Nat.mul_zero 16 ▸ Prog.Calls.each (a := 0) fun _ => zero_bind (h _) fun _ => zero_bind (h _) fun _ => Prog.Calls.pure _ _ :)
          · cases π with
            | none => trivial
            | some π =>
              show Prog.Calls _ ((B.records n).elim _ _) _
              cases B.records n with
              | none => trivial
              | some r => exact Prog.Calls.ite (Prog.Calls.map (v _ rfl)) trivial
        · trivial
    case ask n i =>
      simp only [Book.act]
      cases B.records n with
      | none => trivial
      | some r =>
        simp only [Option.elim_some]
        cases r.masks i with
        | none => trivial
        | some y => exact Prog.Calls.ite (Prog.Calls.map (v _ rfl)) trivial
    all_goals trivial
  · cases x <;> first | exact hx.elim | trivial
/-- The vault of `booked`. -/
def onWire (key : Key) : (z : Bytes ⊕ Ask p) → Vault p → With R Bytes (fun _ => Out) (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)
theorem serve_items (c : Code p α) (hc : c.Calls items 0) (V V₀ : Vault p) (e : V.shifts = V₀.shifts) :
    (c.serve (onWire (R := R) key) V).Same ((fun r => (r.1, { V with shifts := r.2.shifts })) <$> c.serve (onWire key) V₀) := by
  induction c generalizing V V₀ with
  | ret a => exact .of_eq (congrArg Prog.ret (Prod.ext rfl (by dsimp only; rw [← e])))
  | draw l k ih => exact Prog.Same.right (sample l) fun b => ih b (hc b) V V₀ e
  | ask z k ih =>
    have hz : items z = false := by simpa using hc.1
    have hk (r) : (k r).Calls items 0 := by simpa [hz] using hc.2 r
    have one : (onWire (R := R) key z V).Same ((fun r => (r.1, { V with shifts := r.2.shifts })) <$> onWire key z V₀) := by
      rcases z with z | z
      · exact .of_eq (by simp only [onWire, Functor.map_map, ← e])
      · cases z
        case key | nonce | kit => cases hz
        case plus =>
          intro σ g s
          simp only [onWire, Stays, if_true, Vault.answer, e, lawWith_map, lawWith_sample, PMF.monad_map_eq_map, PMF.map_comp]
          rfl
        all_goals exact .of_eq (by simp only [onWire, Stays, Bool.false_eq_true, if_false, map_pure, ← e])
    show (onWire key z V >>= fun r => (k r.1).serve _ r.2).Same (_ <$> (onWire key z V₀ >>= fun r => (k r.1).serve _ r.2))
    refine (one.left _).trans ?_
    rw [bind_map_left, _root_.map_bind]
    exact Prog.Same.right _ fun r => ih r.1 (hk _) _ r.2 rfl
/-- The state on the right side, from that on the left. -/
def lifted (W : Desk R) (V : Vault p) (s : Desk R × Vault p) : Desk R × Vault p :=
  ({ W with book := wear W.book.made s.1.book }, { V with shifts := s.2.shifts })
/-- The desk keeps all but its book, and the book keeps its key and requests. -/
def Still (W₀ W : Desk R) : Prop := W = { W₀ with book := W.book } ∧ W.book.key = W₀.book.key ∧ W.book.orders = W₀.book.orders
variable {W W₀ : Desk R} {V V₀ : Vault p}
theorem booked_eq (gate x) (s : Desk R × Vault p) : booked C Cs cap key gate x s =
    (fun r => (r.1.1, { s.1 with book := r.1.2 }, r.2)) <$> (Book.step C Cs cap gate x s.1.book).serve (onWire key) s.2 := by
  unfold booked; congr 2
theorem booked_same (gate x) (hx : Signs x) (b : W.book = wear W.book.made W₀.book) (e : V.shifts = V₀.shifts) :
    (booked C Cs cap key gate x (W, V)).Same ((fun r => (r.1, lifted W V r.2)) <$> booked C Cs cap key gate x (W₀, V₀)) := by
  rw [booked_eq, booked_eq, Functor.map_map]
  dsimp only
  rw [b, step_wear _ _ _ hx, serve_map, Functor.map_map]
  exact ((serve_items _ (step_items gate x hx _) V V₀ e).map _).trans (.of_eq (by rw [Functor.map_map]; rfl))
theorem booked_still (gate x) (hx : Signs x) : Leaves (fun r => Still W₀ r.2.1) (booked C Cs cap key gate x (W₀, V₀)) := by
  rw [booked_eq]
  exact leaves_map (leaves_mono (leaves_serve (step_keeps gate x hx _) _ _) fun r h => ⟨rfl, h⟩)
theorem sending_same (x e') (hx : Signs x) (b : W.book = wear W.book.made W₀.book) (e : V.shifts = V₀.shifts) :
    (sending C Cs cap key x e' (W, V)).Same ((fun r => (r.1, lifted W V r.2)) <$> sending C Cs cap key x e' (W₀, V₀)) := by
  unfold sending
  refine ((booked_same True x hx b e).left _).trans (.of_eq ?_)
  rw [bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  have : sends (lifted W V r.2).1.book e' x r.1 = sends r.2.1.book e' x r.1 := by
    unfold sends; cases x <;> rfl
  dsimp only
  rw [this]
  cases sends r.2.1.book e' x r.1 with
  | none => rfl
  | some y => simp only [Option.elim_some, Functor.map_map]
theorem sending_still (x e') (hx : Signs x) : Leaves (fun r => Still W₀ r.2.1) (sending C Cs cap key x e' (W₀, V₀)) := by
  unfold sending
  refine leaves_bind (booked_still True x hx) fun r h => ?_
  dsimp only
  cases sends r.2.1.book e' x r.1 with
  | none => exact h
  | some y => exact leaves_map (leaves_all _ fun _ => h)
/-- The moves of signers, and calls of `G` and `H₊`. -/
def Signing : Move R → Prop | .key _ | .enrol .. | .hand .. => False | .call x => Plain x → Signs x | _ => True
theorem move_same (x : Move R) (hx : Signing x) (b : W.book = wear W.book.made W₀.book) (e : V.shifts = V₀.shifts) :
    (move C C' Cs cap key x (W, V)).Same ((fun r => (r.1, lifted W V r.2)) <$> move C C' Cs cap key x (W₀, V₀)) := by
  have same : lifted W V (W₀, V₀) = (W, V) := by rw [lifted, ← b, ← e]
  cases x <;> try exact hx.elim
  case oracle z => exact .of_eq (by simp only [move, Functor.map_map, same])
  case take j n w c mac =>
    have : macsHold (Q := Bytes) (A := fun _ => Out) C W j n c mac = macsHold C W₀ j n c mac := by rw [macsHold, b]; rfl
    simp only [move, this, _root_.map_bind]
    exact Prog.Same.right _ fun _ => booked_same _ _ (by trivial) b e
  case seeds j n c =>
    have : seedsHold (Q := Bytes) (A := fun _ => Out) W j n c = seedsHold W₀ j n c := by rw [seedsHold, b]; rfl
    simp only [move, this, _root_.map_bind]
    exact Prog.Same.right _ fun _ => booked_same _ _ (by trivial) b e
  case answer j n i y =>
    simp only [move]
    exact ((sending_same (.answer j n i) y trivial b e).map _).trans (.of_eq (by simp only [Functor.map_map]))
  case «show» j n i c κ =>
    have : tokensHold (Q := Bytes) (A := fun _ => Out) W j n i c κ = tokensHold W₀ j n i c κ := by rw [tokensHold, Desk.shown, b]; rfl
    simp only [move, this, _root_.map_bind]
    exact Prog.Same.right _ fun _ => booked_same _ _ (by trivial) b e
  case call x =>
    simp only [move]
    split_ifs with h
    exacts [sending_same x 0 (hx h) b e, .of_eq (by rw [map_pure, same])]
theorem move_still (x : Move R) (hx : Signing x) : Leaves (fun r => Still W₀ r.2.1) (move C C' Cs cap key x (W₀, V₀)) := by
  have same : Still W₀ W₀ := ⟨rfl, rfl, rfl⟩
  cases x <;> try exact hx.elim
  case oracle z => exact leaves_map (leaves_all _ fun _ => same)
  case answer j n i y => exact leaves_map (sending_still (.answer j n i) y trivial)
  case call x => simp only [move]; split_ifs with h; exacts [sending_still x 0 (hx h), same]
  case take j n w c _ => exact leaves_bind (leaves_true _) fun y _ => booked_still y (.take j n w c) trivial
  case seeds j n c => exact leaves_bind (leaves_true _) fun y _ => booked_still y (.seeds j n c) trivial
  case «show» j n i c _ => exact leaves_bind (leaves_true _) fun y _ => booked_still y (.show j n i c) trivial

end OutsideTables.Run.Over
