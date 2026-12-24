import NunatakCores.Proof.Plan
import NunatakCores.Proof.Store.Cells
/-! # The functionality as code whose items, copies and dithers lie in a store -/
noncomputable section
namespace NunatakCores.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile}

variable (p) in
/-- The places of an attempt's items: 0 for the nonce, and `b + 1` for the block in slot `b`. -/
abbrev Pos := Fin (p.slots + 1)
variable (p) in
inductive Cell | item (y : Item p) | copy (a : Name) (o : Pos p) | dither (a : Name)
variable (p) in
/-- The value of a cell. One part counts, and the others are fixed. -/
abbrev Val := Nonce p × Core p × High
def asN (x : Nonce p) : Val p := (x, ⟨0, default⟩, 0)
def asC (x : Core p) : Val p := (⟨0, default, 0⟩, x, 0)
def asD (u : High) : Val p := (⟨0, default, 0⟩, ⟨0, default⟩, u)
variable (p) in
abbrev Cells := Cell p → PMF (Val p)
variable (p) in
abbrev Prg := Code (Cell p) (Val p)

/-- The item of a plan at a place. -/
def itemAt (π : Plan p) : Pos p → Item p := Fin.cons (.nonce π.nonce) fun b => .block (π.block b)
@[simp] theorem itemAt_zero (π : Plan p) : itemAt π 0 = .nonce π.nonce := rfl
@[simp] theorem itemAt_succ (π : Plan p) (b) : itemAt π b.succ = .block (π.block b) := rfl
theorem names_iff {π : Plan p} {y : Item p} : π.Names y ↔ ∃ o, itemAt π o = y :=
  ⟨fun h => h.elim (fun e => ⟨0, e.symm⟩) fun ⟨b, e⟩ => ⟨b.succ, e.symm⟩,
    fun ⟨o, e⟩ => Fin.cases (fun e => .inl e.symm) (fun b e => .inr ⟨b, e.symm⟩) o e⟩
theorem names_at (π : Plan p) (o) : π.Names (itemAt π o) := names_iff.2 ⟨o, rfl⟩
theorem itemAt_injective (π : Plan p) : Injective (itemAt π) := fun o o' =>
  Fin.cases (Fin.cases (fun _ => rfl) (fun _ e => nomatch e) o') (fun _ => Fin.cases (fun e => nomatch e) (fun _ e =>
    congrArg Fin.succ (congrArg Prod.snd (Item.block.inj e))) o') o
/-- The cells of the originals. -/
def orig (π : Plan p) (o : Pos p) : Cell p := .item (itemAt π o)
theorem orig_injective (π : Plan p) : Injective (orig π) := fun _ _ e => itemAt_injective π (Cell.item.inj e)
theorem copy_injective (a : Name) : Injective (Cell.copy (p := p) a) := fun _ _ e => (Cell.copy.inj e).2
/-- The values of items, place by place. -/
def valAt (X : Items p) : Pos p → Val p := Fin.cons (asN X.1) fun b => asC (X.2 b)
def itemsOf (v : Pos p → Val p) : Items p := ((v 0).1, fun b => (v b.succ).2.1)
@[simp] theorem itemsOf_valAt (X : Items p) : itemsOf (valAt X) = X := rfl
/-- The distribution of an unread item, given the record. -/
def lawOf (s : Seen p) : Item p → PMF (Val p)
  | .nonce n => (s.births n).again.map asN
  | .block b => (newCore (s.named b)).map asC
/-- The distributions of fresh items, place by place. -/
def laws (σ : Setting p) : Pos p → PMF (Val p) := Fin.cons (σ.birth.again.map asN) fun b => (newCore (σ.named b)).map asC
theorem laws_setting (s : Seen p) (π : Plan p) (R o) : laws (s.setting π R) o = lawOf s (itemAt π o) :=
  Fin.cases rfl (fun _ => rfl) o

/-- How an attempt is entered. -/
inductive Mode | real | copy | redraw | blind (copies : Bool)
def Mode.entry (A : Mat) : Mode → Entry p
  | .real => trueEntry A | .copy => copyEntry A | .redraw => redrawEntry A | .blind c => blindEntry c
def Mode.Copies : Mode → Prop | .copy | .blind true => True | _ => False
/-- Attempts before `k` read copies, attempt `k` has the mode `X`, and later ones are true. -/
def modes (k : ℕ) (X : Mode) (j : ℕ) : Mode := if j < k then .copy else if j = k then X else .real
theorem mix_eq (A : Mat) (k : ℕ) (X : Mode) : mix (p := p) A k (X.entry A) = fun j => (modes k X j).entry A := by
  funext j; simp only [mix, modes]; split_ifs <;> rfl

variable (g : Bytes → Out) (key : Key) (mode : ℕ → Mode) (flat : ℕ → Prop)
/-- The attempt was entered on copies. -/
def Copied (s : Seen p) (a : Name) : Prop := ∃ j, (s.tries a).number = some j ∧ (mode j).Copies
/-- The cells that an attempt reads. -/
def home (s : Seen p) (a : Name) : Pos p → Cell p := if Copied mode s a then .copy a else orig (s.tries a).plan
/-- The cells of an entry in a mode. -/
def Mode.target (X : Mode) (a : Name) (π : Plan p) : Pos p → Cell p := if X.Copies then .copy a else orig π
def getItems (h : Pos p → Cell p) : Prg p (Items p) := itemsOf <$> each _ fun o => getCell (h o)
def putItems (h : Pos p → Cell p) (σ : Setting p) : Prg p Unit := (fun _ => ()) <$> each _ fun o => putCell (h o) (laws σ o)
def putDither (a : Name) : Prg p Unit := putCell (.dither a) ((unif High).map asD)
def getDraw (s : Seen p) (m : Name → Pair) (a : Name) : Prg p (Draw p) := do
  let X ← getItems (home mode s a); let u ← getCell (.dither a)
  pure ⟨X, m a, u.2.2⟩
/-- An entry that reads its cells. -/
def reading (σ : Setting p) (a : Name) (h : Pos p → Cell p) (m : Name → Pair) : Prg p (Option (Vec 6 ℕ) × (Name → Pair)) := do
  let X ← getItems h; let ms ← sample Stock.key; putDither a; let u ← getCell (.dither a)
  pure (p.cells (Draw.term ⟨X, ms, u.2.2⟩ key.1.2 σ.R), update m a ms)
def entering (X : Mode) (σ : Setting p) (a : Name) (π : Plan p) (m : Name → Pair) : Prg p (Option (Vec 6 ℕ) × (Name → Pair)) :=
  match X with
  | .real => reading key σ a (orig π) m
  | .copy => do putItems (.copy a) σ; reading key σ a (.copy a) m
  | .redraw => do putItems (orig π) σ; reading key σ a (orig π) m
  | .blind c => do
    let own ← sample (p.cells <$> unif (Vec 6 Fq)); putItems ((Mode.blind c).target a π) σ
    let ms ← sample Stock.key; putDither a
    pure (own, update m a ms)
/-- `ψ'` on the residues of one block. -/
def lowOf (s : Pair) (J : Vec 6 ℕ) (c : Chal) (ξ : Vec 6 Fq) : Vec 6 Fq := ξ + (16 : Fq) • p.moved J - (16 : Fq) • scale c (modq s.2)
/-- The answers as code. An attempt whose number `flat` names shows a uniform `w₁`. -/
def code : (x : Ask p) → Seen p → (Name → Pair) → Prg p (x.Shows × (Name → Pair))
  | .key, _, m => pure (key.pub, m)
  | .nonce n v rest, _, m => do
    let r ← sample (unif (Vec 5 (ZMod 8))); putCell (.item (.nonce n)) ((Birth.again ⟨v, rest, r⟩).map asN); pure (r, m)
  | .block b v, _, m => do putCell (.item (.block b)) ((newCore v).map asC); pure ((), m)
  | .enter a π R, s, m => entering key (mode s.count) (s.setting π R) a π m
  | .showNonce n, _, m => (fun v => (v.1, m)) <$> getCell (.item (.nonce n))
  | .showBlock b, _, m => (fun v => (v.2.1, m)) <$> getCell (.item (.block b))
  | .spoil a, s, m => (fun x => ((x.items, x.dither), m)) <$> getDraw mode s m a
  | .settle a msg ρ, s, m => (fun w => ((w, chalOf g key.pub.pk msg w), m)) <$>
      if ∃ j, (s.tries a).number = some j ∧ flat j then sample (unif High)
      else (·.top (s.tries a).setting ρ) <$> getDraw mode s m a
  | .low a b c, s, m => (fun v => (onSlot b v, m)) <$>
      if Copied mode s a ∧ (s.tries a).chal ≠ some c then sample (unif (Vec 6 Fq))
      else (fun v => lowOf (p := p) key.2 (s.tries a).round.J c v.2.1.xi) <$> getCell (home mode s a b.succ)
  | .resp a c, s, m => (·, m) <$>
      if Copied mode s a ∧ (s.tries a).chal ≠ some c then sample (unif (Vec 5 Fq))
      else (fun v => v.1.xi + (8 : Fq) • scale c (modq key.2.1)) <$> getCell (home mode s a 0)
  | .release a, s, m => (fun x => ((x.outcome key.2 (s.tries a).setting (s.tries a).round ((s.tries a).chal.getD 0)).2, m)) <$>
      getDraw mode s m a

/-- The cells that a call may touch. -/
def Touched (s : Seen p) : Ask p → Cell p → Prop
  | .key, _ => False
  | .nonce n .., i | .showNonce n, i => i = .item (.nonce n)
  | .block b _, i | .showBlock b, i => i = .item (.block b)
  | .enter a π _, i => (∃ o, i = (mode s.count).target a π o) ∨ i = .dither a
  | .spoil a, i | .settle a .., i | .release a, i => (∃ o, i = home mode s a o) ∨ i = .dither a
  | .low a b _, i => i = home mode s a b.succ
  | .resp a _, i => i = home mode s a 0

theorem within_getItems {S : Cell p → Prop} {h : Pos p → Cell p} (e : ∀ o, S (h o)) : Within S (getItems h) :=
  (Within.each fun o => .get (e o)).map _
theorem within_putItems {S : Cell p → Prop} {h : Pos p → Cell p} (e : ∀ o, S (h o)) (σ) : Within S (putItems h σ) :=
  (Within.each fun o => .put (e o) _).map _
theorem within_getDraw (s : Seen p) (m a) : Within (fun i => (∃ o, i = home mode s a o) ∨ i = .dither a) (getDraw mode s m a) :=
  (within_getItems fun o => .inl ⟨o, rfl⟩).bind fun _ => (Within.get (.inr rfl)).bind fun _ => trivial
theorem within_reading (σ : Setting p) (a h m) : Within (fun i => (∃ o, i = h o) ∨ i = .dither a) (reading key σ a h m) :=
  (within_getItems fun o => .inl ⟨o, rfl⟩).bind fun _ => (Within.sample _).bind fun _ => (Within.put (.inr rfl) _).bind fun _ =>
    (Within.get (.inr rfl)).bind fun _ => trivial
theorem target_real (a : Name) (π : Plan p) : Mode.real.target a π = orig π := if_neg id
theorem target_copy (a : Name) (π : Plan p) : Mode.copy.target a π = .copy a := if_pos trivial
theorem target_redraw (a : Name) (π : Plan p) : Mode.redraw.target a π = orig π := if_neg id
theorem target_false (a : Name) (π : Plan p) : (Mode.blind false).target a π = orig π := if_neg id
theorem target_true (a : Name) (π : Plan p) : (Mode.blind true).target a π = .copy a := if_pos trivial
theorem within_code (x : Ask p) (s : Seen p) (m) : Within (Touched mode s x) (code g key mode flat x s m) := by
  have get {x : Ask p} {i : Cell p} (h : Touched mode s x i) : Within (Touched mode s x) (getCell i : Prg p _) := .get h
  have put {x : Ask p} {i : Cell p} (h : Touched mode s x i) (l) : Within (Touched mode s x) (putCell i l : Prg p _) := .put h l
  cases x with
  | key => trivial
  | nonce n v rest => exact (Within.sample _).bind fun _ => (put (by rfl) _).bind fun _ => trivial
  | block b v => exact (put (by rfl) _).bind fun _ => trivial
  | enter a π R =>
    show Within (fun i => (∃ o, i = (mode s.count).target a π o) ∨ i = .dither a) (entering key (mode s.count) _ a π m)
    cases mode s.count with
    | real => rw [target_real]; exact within_reading ..
    | copy => rw [target_copy]; exact (within_putItems (fun o => .inl ⟨o, rfl⟩) _).bind fun _ => within_reading ..
    | redraw => rw [target_redraw]; exact (within_putItems (fun o => .inl ⟨o, rfl⟩) _).bind fun _ => within_reading ..
    | blind c => exact (Within.sample _).bind fun _ => (within_putItems (fun o => .inl ⟨o, rfl⟩) _).bind fun _ =>
        (Within.sample _).bind fun _ => (Within.put (.inr rfl) _).bind fun _ => trivial
  | showNonce n => exact (get (by rfl)).map _
  | showBlock b => exact (get (by rfl)).map _
  | spoil a => exact (within_getDraw ..).map _
  | settle a msg ρ => exact (Within.ite (fun _ => .sample _) fun _ => (within_getDraw ..).map _).map _
  | low a b c => exact (Within.ite (fun _ => .sample _) fun _ => (get (by rfl)).map _).map _
  | resp a c => exact (Within.ite (fun _ => .sample _) fun _ => (get (by rfl)).map _).map _
  | release a => exact (within_getDraw ..).map _

/-- The first state: all cells hold the values of an empty vault. -/
def cellsOf (V : Vault p) : Cells p
  | .item (.nonce n) => .pure (asN (V.nonces n))
  | .item (.block b) => .pure (asC (V.cores b))
  | .copy a o => .pure (valAt ((V.copies a).getD (⟨0, default, 0⟩, fun _ => ⟨0, default⟩)) o)
  | .dither a => .pure (asD (V.dithers a))
def first : (Name → Pair) × Cells p := (0, cellsOf {})
/-- The value of a test beside the code, with the cells that `late` names drawn late. -/
def worth {α : Type} (Q : ℕ) (late : Cell p → Prop) (D : Caller p α) (F : α × Seen p → ℝ≥0∞) : ℝ≥0∞ :=
  value Q (onStore late (code g key mode flat)) first D F
theorem worth_late {α : Type} (Q : ℕ) (late late' : Cell p → Prop) (D : Caller p α) (F : α × Seen p → ℝ≥0∞) :
    worth g key mode flat Q late D F = worth g key mode flat Q late' D F := value_late ..
/-- The functionality is the code over a store. -/
def Link : Prop := ∀ (p : Profile) (Q : ℕ) (g : Bytes → Out) (key : Key) (mode : ℕ → Mode) (α : Type) (D : Caller p α)
  (F : α × Seen p → ℝ≥0∞), (∀ r, F r ≤ 1) →
  value Q (direct g key fun j => (mode j).entry key.1.2) {} D F = worth g key mode (fun _ => False) Q (fun _ => False) D F
/-- On `E_k`, the blind attempt `k` may show a uniform `w₁`. -/
def Flat : Prop := ∀ (p : Profile) (Q k : ℕ) (g : Bytes → Out) (key : Key) (c : Bool) (α : Type) (D : Caller p α)
  (F : α × Seen p → ℝ≥0∞), (∀ r, F r ≤ 1) → let late : Cell p → Prop := fun i => ∃ a, i = .dither a
  worth g key (modes k (.blind c)) (fun _ => False) Q late D (onLost k F) = worth g key (modes k (.blind c)) (· = k) Q late D (onLost k F)
/-- On `E_k`, such an attempt shows the same on originals and on copies. -/
def Apart : Prop := ∀ (p : Profile) (Q k : ℕ) (g : Bytes → Out) (key : Key) (α : Type) (D : Caller p α)
  (F : α × Seen p → ℝ≥0∞), (∀ r, F r ≤ 1) →
  worth g key (modes k (.blind false)) (· = k) Q (fun _ => True) D (onLost k F) =
    worth g key (modes k (.blind true)) (· = k) Q (fun _ => True) D (onLost k F)
theorem stepBlind_of (h₁ : Link) (h₂ : Flat) (h₃ : Apart) : StepBlind := by
  intro p Q k g key α D F one
  have one' (r) : onLost k F r ≤ 1 := mul_le_one' (one r) (ind_le_one _)
  have e (c : Bool) : value Q (direct g key (mix key.1.2 k (blindEntry c))) {} D (onLost k F) =
      worth g key (modes k (.blind c)) (· = k) Q (fun _ => True) D (onLost k F) := by
    rw [show blindEntry (p := p) c = (Mode.blind c).entry key.1.2 from rfl, mix_eq, h₁ _ _ _ _ _ _ _ _ one',
      worth_late (late' := fun i => ∃ a, i = .dither a), h₂ _ _ _ _ _ _ _ _ _ one, worth_late (late' := fun _ => True)]
  rw [e, e, h₃ _ _ _ _ _ _ _ _ one]
end NunatakCores.Store
