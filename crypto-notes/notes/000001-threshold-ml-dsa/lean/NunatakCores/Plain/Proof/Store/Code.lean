import NunatakCores.Plain.Proof.Plan
import NunatakCores.Proof.Store.Parts
/-! # The functionality as code whose items, copies and dithers lie in a store -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
open scoped ENNReal
variable {p : Profile} {ω : Widths}

/-- The distribution of an unread item, given the record. -/
def lawOf (s : Seen p) : Item p → PMF (Val p)
  | .nonce n => (s.births n).again.map asN
  | .block b => (newCore (s.named b)).map asC
/-- The distributions of fresh items, place by place. -/
def laws (σ : Start p) : Pos p → PMF (Val p) := Fin.cons (σ.born.again.map asN) fun b => (newCore (σ.named b)).map asC
theorem laws_setting (s : Seen p) (π : Plan p) (o) : laws (s.start π) o = lawOf s (itemAt π o) :=
  Fin.cases rfl (fun _ => rfl) o

/-- How an attempt is entered. -/
inductive Mode | real | copy | redraw | blind (copies : Bool)
def Mode.entry (ω : Widths) (A : Mat) : Mode → Entry p
  | .real => trueEntry ω A | .copy => copyEntry ω A | .redraw => redrawEntry ω A | .blind c => blindEntry ω c
def Mode.Copies : Mode → Prop | .copy | .blind true => True | _ => False
/-- Attempts before `k` read copies, attempt `k` has the mode `X`, and later ones are true. -/
def modes (k : ℕ) (X : Mode) (j : ℕ) : Mode := if j < k then .copy else if j = k then X else .real
theorem mix_eq (A : Mat) (k : ℕ) (X : Mode) : mix (p := p) ω A k (X.entry ω A) = fun j => (modes k X j).entry ω A := by
  funext j; simp only [mix, modes]; split_ifs <;> rfl

/-- How `g` shows on a nonce that an attempt holds: read off the nonce, or drawn first, with the nonce drawn at once or put off. -/
inductive Turn | read | drawn | put
/-- Attempt `k` has the turn `t`. -/
def turnAt (k : ℕ) (t : Turn) (j : Option ℕ) : Turn := if j = some k then t else .read
variable (ω) (g : Bytes → Out) (key : Key) (mode : ℕ → Mode) (flat : ℕ → Prop) (turn : Option ℕ → Turn)
/-- The attempt was entered on copies. -/
def Copied (s : Seen p) (a : Name) : Prop := ∃ j, (s.tries a).number = some j ∧ (mode j).Copies
/-- The cells that an attempt reads. -/
def home (s : Seen p) (a : Name) : Pos p → Cell p := if Copied mode s a then .copy a else orig (s.tries a).plan
/-- The cells of an entry in a mode. -/
def Mode.target (X : Mode) (a : Name) (π : Plan p) : Pos p → Cell p := if X.Copies then .copy a else orig π
def putItems (h : Pos p → Cell p) (σ : Start p) : Prg p Unit := (fun _ => ()) <$> each _ fun o => putCell (h o) (laws σ o)
def getDraw (s : Seen p) (m : Name → Pair) (a : Name) : Prg p (Draw p) := do
  let X ← getItems (home mode s a); let u ← getCell (.dither a)
  pure ⟨X, m a, u.2.2⟩
/-- An entry that reads its cells. -/
def reading (a : Name) (h : Pos p → Cell p) (m : Name → Pair) : Prg p (Vec 6 Fq × (Name → Pair)) := do
  let X ← getItems h; let ms ← sample ω.masks; putDither a; let u ← getCell (.dither a)
  pure (Draw.term ⟨X, ms, u.2.2⟩ key.1.2 0, update m a ms)
def entering (X : Mode) (σ : Start p) (a : Name) (π : Plan p) (m : Name → Pair) : Prg p (Vec 6 Fq × (Name → Pair)) :=
  match X with
  | .real => reading ω key a (orig π) m
  | .copy => do putItems (.copy a) σ; reading ω key a (.copy a) m
  | .redraw => do putItems (orig π) σ; reading ω key a (orig π) m
  | .blind c => do
    let own ← sample (unif (Vec 6 Fq)); putItems ((Mode.blind c).target a π) σ
    let ms ← sample ω.masks; putDither a
    pure (own, update m a ms)
/-- `ψ'` on the residues of one block. -/
def lowOf (s : Pair) (D : Vec 6 Fq) (c : Chal) (ξ : Vec 6 Fq) : Vec 6 Fq := ξ + (16 : Fq) • D - (16 : Fq) • scale c (modq s.2)
/-- The nonce with a given rounding. -/
def turned (first late : p.Named) (U : Vec 5 ℤ) (r : Vec 5 (ZMod 8)) : PMF (Nonce p) := Born.again ⟨first, some ⟨late, U, r⟩⟩
/-- The rounding of the nonce in the cell `i`. -/
def arcing (t : Turn) (i : Cell p) (first late : p.Named) (U : Vec 5 ℤ) : Prg p (Vec 5 (ZMod 8)) :=
  match t with
  | .read => (fun v => arcOf v.1 late U) <$> getCell i
  | .drawn => do let r ← sample (unif _); let x ← sample (turned first late U r); putCell i (.pure (asN x)); pure r
  | .put => do let r ← sample (unif _); putCell i ((turned first late U r).map asN); pure r
/-- The answers as code. An attempt whose number `flat` names shows a uniform `w₁`. -/
def code : (x : Ask p) → Seen p → (Name → Pair) → Prg p (x.Shows × (Name → Pair))
  | .nonce n v v' U, _, m => (·, m) <$> arcing .put (.item (.nonce n)) v v' U
  | .early n v, _, m => do putCell (.item (.nonce n)) ((newNonce v).map asN); pure ((), m)
  | .arc n v U, s, m => do
    let r ← arcing (turn (s.tries (s.holder n)).number) (home mode s (s.holder n) 0) (s.births n).first v U
    (fun _ => (r, m)) <$> if Copied mode s (s.holder n) then putCell (.item (.nonce n)) ((turned (s.births n).first v U r).map asN)
      else pure ()
  | .block b v, _, m => do putCell (.item (.block b)) ((newCore v).map asC); pure ((), m)
  | .enter a π, s, m => entering ω key (mode s.count) (s.start π) a π m
  | .showNonce n, _, m => (fun v => (v.1, m)) <$> getCell (.item (.nonce n))
  | .showBlock b, _, m => (fun v => (v.2.1, m)) <$> getCell (.item (.block b))
  | .spoil a, s, m => (·, m) <$> getDraw mode s m a
  | .settle a msg ρ, s, m => (fun w => ((w, chalOf g key.pub.pk msg w), m)) <$>
      if ∃ j, (s.tries a).number = some j ∧ flat j then sample (unif High)
      else (s.scene ω key.1.2 a ρ).top <$> getDraw mode s m a
  | .low a b c, s, m => (fun v => (onSlot b v, m)) <$>
      if Copied mode s a ∧ (s.tries a).chal ≠ some c then sample (unif (Vec 6 Fq))
      else (fun v => lowOf key.2 (s.scene ω key.1.2 a (s.tries a).known).D c v.2.1.xi) <$> getCell (home mode s a b.succ)
  | .resp a c, s, m => (·, m) <$>
      if Copied mode s a ∧ (s.tries a).chal ≠ some c then sample (unif (Vec 5 Fq))
      else (fun v => v.1.xi + (8 : Fq) • scale c (modq key.2.1)) <$> getCell (home mode s a 0)
  | .release a, s, m => (fun x => (released ω key s a x, m)) <$> getDraw mode s m a

/-- The cells that a call may touch. -/
def Touched (s : Seen p) : Ask p → Cell p → Prop
  | .nonce n .., i | .early n _, i | .showNonce n, i => i = .item (.nonce n)
  | .arc n .., i => i = home mode s (s.holder n) 0 ∨ i = .item (.nonce n)
  | .block b _, i | .showBlock b, i => i = .item (.block b)
  | .enter a π, i => (∃ o, i = (mode s.count).target a π o) ∨ i = .dither a
  | .spoil a, i | .settle a .., i | .release a, i => (∃ o, i = home mode s a o) ∨ i = .dither a
  | .low a b _, i => i = home mode s a b.succ
  | .resp a _, i => i = home mode s a 0

theorem within_arcing {S : Cell p → Prop} {i : Cell p} (e : S i) (t first late U) : Within S (arcing t i first late U) := by
  cases t
  · exact (Within.get e).map _
  · exact (Within.sample _).bind fun _ => (Within.sample _).bind fun _ => (Within.put e _).bind fun _ => trivial
  · exact (Within.sample _).bind fun _ => (Within.put e _).bind fun _ => trivial
theorem within_putItems {S : Cell p → Prop} {h : Pos p → Cell p} (e : ∀ o, S (h o)) (σ) : Within S (putItems h σ) :=
  (Within.each fun o => .put (e o) _).map _
theorem within_getDraw (s : Seen p) (m a) : Within (fun i => (∃ o, i = home mode s a o) ∨ i = .dither a) (getDraw mode s m a) :=
  (within_getItems fun o => .inl ⟨o, rfl⟩).bind fun _ => (Within.get (.inr rfl)).bind fun _ => trivial
theorem within_reading (a) (h : Pos p → Cell p) (m) : Within (fun i => (∃ o, i = h o) ∨ i = .dither a) (reading ω key a h m) :=
  (within_getItems fun o => .inl ⟨o, rfl⟩).bind fun _ => (Within.sample _).bind fun _ => (Within.put (.inr rfl) _).bind fun _ =>
    (Within.get (.inr rfl)).bind fun _ => trivial
theorem target_real (a : Name) (π : Plan p) : Mode.real.target a π = orig π := if_neg id
theorem target_copy (a : Name) (π : Plan p) : Mode.copy.target a π = .copy a := if_pos trivial
theorem target_redraw (a : Name) (π : Plan p) : Mode.redraw.target a π = orig π := if_neg id
theorem target_false (a : Name) (π : Plan p) : (Mode.blind false).target a π = orig π := if_neg id
theorem target_true (a : Name) (π : Plan p) : (Mode.blind true).target a π = .copy a := if_pos trivial
theorem within_code (x : Ask p) (s : Seen p) (m) : Within (Touched mode s x) (code ω g key mode flat turn x s m) := by
  have get {x : Ask p} {i : Cell p} (h : Touched mode s x i) : Within (Touched mode s x) (getCell i : Prg p _) := .get h
  have put {x : Ask p} {i : Cell p} (h : Touched mode s x i) (l) : Within (Touched mode s x) (putCell i l : Prg p _) := .put h l
  cases x with
  | nonce n v v' U => exact (within_arcing (by rfl) ..).map _
  | early n v => exact (put (by rfl) _).bind fun _ => trivial
  | arc n v U => exact (within_arcing (Or.inl rfl) ..).bind fun _ => (Within.ite (fun _ => put (x := .arc n v U) (Or.inr rfl) _) fun _ => Within.pure _).map _
  | block b v => exact (put (by rfl) _).bind fun _ => trivial
  | enter a π =>
    show Within (fun i => (∃ o, i = (mode s.count).target a π o) ∨ i = .dither a) (entering ω key (mode s.count) _ a π m)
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

/-- The value of a test beside the code, with the cells that `late` names drawn late. -/
def worth {α : Type} (Q : ℕ) (late : Cell p → Prop) (D : Asker p α) (F : α × Seen p → ℝ≥0∞) : ℝ≥0∞ :=
  value ω Q (onStore late (code ω g key mode flat turn)) first D F
theorem worth_late {α : Type} (Q : ℕ) (late late' : Cell p → Prop) (D : Asker p α) (F : α × Seen p → ℝ≥0∞) :
    worth ω g key mode flat turn Q late D F = worth ω g key mode flat turn Q late' D F := value_late ..
end NunatakCores.Plain.Store
