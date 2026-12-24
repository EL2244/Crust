import OutsideTables.Proof.Wire.Grid
import Common.KeyOnly.Proof.Fixed
import Common.Tools.Prog
import Common.Tools.Law

/-! # The code on messages with one rule dropped

`moveBy r` is `move` with a switch for each rule below. The value `r` names the rule that is dropped, and with `none` it is the code of the game. The second part gives the
results of this code when all oracles are fixed functions. -/
noncomputable section
namespace OutsideTables.Wire.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Plus firstRank)
variable {p : Profile} {R : Rings p}

/-- The test of a coin's commitments, the test of a showing, commitments under the MAC, commitments kept from Take, the pads among `R₁` and among `R₂`, the hand-off
once, streams on rows, the size of `S` at enrolment, and the list in the label of the pads of List. -/
inductive Drop | seeds | showing | covered | kept | padsWide | padsNarrow | once | streams | size | listPads
/-- The rule `x` is kept. -/
def On (r : Option Drop) (x : Drop) : Prop := r ≠ some x
@[simp] theorem on_none (x : Drop) : On none x := by simp [On]
@[simp] theorem on_some (x y : Drop) : On (some x) y ↔ x ≠ y := by simp [On]

section Code
variable (r : Option Drop) {Q : Type} {A : Q → Type} (C C' : Finset p.Helper) (Cs : Finset p.Holder)
/-- The signers whose streams stand on rows. -/
def toward (S : Finset p.Holder) : Finset p.Holder := if On r .streams then S \ Cs else ∅
/-- What a MAC reads of the commitments. -/
def under (s : Sealed p) : Sealed p := if On r .covered then s else 0
variable (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper)
def enrolBy (S : Finset p.Holder) : With R Q A (Rows R) := m.rows 0 (.enrol S) a (toward r Cs S) <$> look (.rows (.enrol S))
def giftBy (S : Finset p.Holder) (n : Name) (y : Pair) : With R Q A (Gift R × (Bool → Word)) := do
  let ρ ← look (.rows (.attempt n)); let pad ← look (.makers n); let π ← look (.parts n)
  let pads (O : Finset p.Helper) := ∑ l ∈ (O \ C).erase a, signed a l (pad s(a, l))
  let d := if a ∈ p.narrow n then image M y + (if On r .padsNarrow then (pads (p.narrow n)).2 else 0) else 0
  let u := if a ∈ p.wide n then modq y.1 + (if On r .padsWide then (pads (p.wide n)).1 else 0) else 0
  let rows := m.rows 0 (.attempt n) a (toward r Cs S) ρ
  if ∃ t, p.keeper (.attempt n) t = a then do
    let t : Parts R := ∑ j ∈ S \ Cs, π a j; let κ := t.2.2 + ν.token n a
    let cover : Vec 5 Fq ← look (.oracle (.cover n a κ.1 (κ.2 true))); let wrap : Wrap R ← look (.oracle (.wrap n a κ.1))
    let c₀ : Word ← look (.oracle (.show n a false (κ.2 false))); let c₁ : Word ← look (.oracle (.show n a true (κ.2 true)))
    pure ((rows, d, u - t.1 - cover, wrap - t.2.1), fun b => if b then c₁ else c₀)
  else pure ((rows, d, u, 0), 0)
def handBy (noise : Name → PMF Pair) (b : Name) (x : Order p) : With R Q A (Handed R) := do
  let S := x.signers
  let g ← each p.most fun i => if i < x.attempts then do giftBy r C Cs m ν M a S (nameOf b i) (← sample (noise (nameOf b i))) else pure 0
  let k ← each p.most fun t => if R.κ * t < x.kits then m.rows x.kits (.kits b t) a (toward r Cs S) <$> look (.rows (.kits b t)) else pure 0
  let c ← each p.most fun i => if i < x.coins then sealing Cs ν a S (nameOf b i) else pure 0
  let s := own (fun i _ => beyond (g · |>.2) i, fun i _ => beyond c i) b x a
  let macs ← each p.N fun j => if j ∈ S \ Cs then look (.mac b a j (under r s)) else pure 0
  pure ⟨(g · |>.1), k, s, macs⟩
/-- What the pads of List read of the list: all of it, or `S` alone. -/
def labelled (l : Listing p) : Listing p := if On r .listPads then l else ⟨l.signers, [], 0, 0, []⟩
def padsBy : (l : Label R) → With R Q A (Sym2 p.Holder → l.Msg)
  | .list l => look (.pads (.list (labelled r l)))
  | l => look (.pads l)
def sendBy (j : p.Holder) (l : Label R) : With R Q A l.Msg := do
  let S := l.listing.signers; let x := l.position; let z := homes (R := R) S x
  let ρ ← each 3 fun g => look (.rows (z g)); let π ← look (.parts x.attempt); let e ← look (.seeds l.listing.coin); let pad ← padsBy r l
  let honest {β : Type} [Zero β] (y : Item) (g : p.Helper → β) (t : p.Place) : β := if p.keeper y t ∈ C then 0 else g (p.keeper y t)
  pure (term (fun k => (k.grid R).weigh (R.senders (z k.group) k) C (ρ k.group k · j)) (honest (.attempt x.attempt) (π · j))
    (honest (.coin l.listing.coin) (e · j)) l + ∑ i ∈ (S \ Cs).erase j, signed j i (pad s(j, i)))
def ReadyBy (W : Desk R) (a : p.Helper) (b : Name) (x : Order p) : Prop := a ∉ C ∧ W.book.key ≠ none ∧ x.Fits ∧ (On r .once → (a, b) ∉ W.handed) ∧
  ∀ y, x.Has b y → (∀ n, y ≠ .coin n) → y ∈ W.book.made
def macsBy (W : Desk R) (j : p.Holder) (b : Name) (s : Sealed p) (mac : Word) : With R Q A Prop := (W.book.orders b).elim (pure False) fun x =>
  (fun g => mac = ∑ a, g a) <$> each p.M fun a => if a ∈ C then pure 0 else look (.mac b a j (under r (own s b x a)))
def seedsBy (W : Desk R) (j : p.Holder) (n : Name) (e : Seeds p) : With R Q A Prop := if On r .seeds then seedsHold W j n e else pure True
/-- If commitments are not kept, a showing is tested on the commitments `told` that come with it. -/
def tokensBy (told : p.Place → Word) (W : Desk R) (j : p.Holder) (n i : ℕ) (b : Bool) (κ : p.Place → R.K) : With R Q A Prop :=
  if On r .showing then (W.shown j n i b).elim (pure False) fun c => (· = if On r .kept then c.2 else told) <$>
    each (p.h + 1) fun t => look (.oracle (.show c.1 (p.keeper (.attempt c.1) t) b (κ t)))
  else pure True
variable (cap : ℕ) (key : Key)
def sendingBy (x : Call p) (e : R.L × R.K) (s : Desk R × Vault p) : With R Bytes (fun _ => Out) ((x.Reply × Option (Message R)) × Desk R × Vault p) := do
  let (o, s) ← booked C Cs cap key True x s
  (sends s.1.book e x o).elim (pure ((o, none), s)) fun y => (fun u => ((o, some ⟨y.2, u⟩), s)) <$> sendBy r C Cs y.1 y.2
def moveBy (told : p.Place → Word) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .enrol a S, (W, V) => if a ∉ C ∧ W.book.key ≠ none ∧ (On r .size → #S = p.T) then do
      (fun u => (some u, W, V)) <$> enrolBy r Cs (← points C' key V (W.naming 0) 0 a) a S
    else pure (none, W, V)
  | .hand a b ν, (W, V) => (W.book.orders b).elim (pure (none, W, V)) fun x => if ReadyBy r C W a b x then do
      let ν := W.naming b ν
      let (W, _) ← (List.range x.attempts).foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
        let m ← points C' key V ν b a
        (fun u => (some u, { W with handed := insert (a, b) W.handed }, V)) <$> handBy r C Cs m ν W.matrix a (m.noise ν · a) b x
      else pure (none, W, V)
    else pure (none, W, V)
  | .take j b w c mac, s => do booked C Cs cap key (← macsBy r C s.1 j b c mac) (.take j b w c) s
  | .seeds j n e, s => do booked C Cs cap key (← seedsBy r s.1 j n e) (.seeds j n e) s
  | .answer j n i e, s => (fun o => (o.1.2, o.2)) <$> sendingBy r C Cs cap key (.answer j n i) e s
  | .show j n i b κ, s => do booked C Cs cap key (← tokensBy r told s.1 j n i b κ) (.show j n i b) s
  | .call x, s => if Plain x then sendingBy r C Cs cap key x 0 s else pure ((x.refuse, none), s)
  | x, s => move C C' Cs cap key x s
/-- A player beside this code, with `H` and all other oracles left open. -/
def playedBy {α : Type} (P' : Player R α) : With R Bytes (fun _ => Out) (α × Desk R × Vault p) := P'.serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveBy r C C' Cs cap key 0 x s) ({}, {})

theorem under_none : under (p := p) none = fun s => s := funext fun _ => if_pos (on_none _)
theorem giftBy_none (S n y) : giftBy (Q := Q) (A := A) none C Cs m ν M a S n y = gift C Cs m ν M a S n y := by
  simp only [giftBy, gift, toward, on_none, if_true]
theorem handBy_none (noise b x) : handBy (Q := Q) (A := A) none C Cs m ν M a noise b x = hand C Cs m ν M a noise b x := by
  unfold handBy; rw [under_none]
  simp only [hand, giftBy_none, toward, on_none, if_true]
theorem sendBy_none (j : p.Holder) (l : Label R) : sendBy (Q := Q) (A := A) none C Cs j l = send C Cs j l := by
  have : padsBy (Q := Q) (A := A) none l = look (.pads l) := by
    cases l
    exacts [by rw [padsBy, labelled, if_pos (on_none _)], rfl, rfl, rfl, rfl]
  simp only [sendBy, send, this]
/-- **With all rules kept this is the code of the game.** -/
theorem moveBy_none (told : p.Place → Word) (x : Move R) (s : Desk R × Vault p) : moveBy none C C' Cs cap key told x s = move C C' Cs cap key x s := by
  obtain ⟨W, V⟩ := s
  have ready (a b x) : ReadyBy none C W a b x ↔ W.Ready C a b x := by simp only [ReadyBy, Desk.Ready, on_none, true_implies]
  have macs (j b s mac) : macsBy (Q := Bytes) (A := fun _ => Out) none C W j b s mac = macsHold C W j b s mac := by unfold macsBy; rw [under_none]; rfl
  cases x <;> simp only [moveBy, move, ready, handBy_none, enrolBy, enrol, toward, macs, seedsBy, tokensBy, tokensHold, sendingBy, sending,
    sendBy_none, on_none, if_true, true_implies]
theorem run_eq {α : Type} (P' : Player R α) : run C C' Cs cap key P' = aside Table.law (playedBy none C C' Cs cap key P') := by
  unfold run playedBy
  congr 2
  funext x s
  cases x
  exacts [rfl, (moveBy_none ..).symm]
end Code

/-! ## Under fixed oracles -/
/-- The functions `H` and `g` as oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z | .inl x => H x | .inr z => g z
theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (a i)) : fixed g (each n f) = .pure a := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, fixed_bind, h 0, PMF.pure_bind, fixed_bind, ih (a := fun i => a i.succ) fun i => h i.succ, PMF.pure_bind,
      show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]
    rfl
theorem mem_fixed_bind {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {c : Prog Z V α} {f : α → Prog Z V β} {y} :
    y ∈ (fixed g (c >>= f)).support ↔ ∃ x ∈ (fixed g c).support, y ∈ (fixed g (f x)).support := by rw [fixed_bind, PMF.mem_support_bind_iff]
theorem mem_fixed_each {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}
    (h : a ∈ (fixed g (each n f)).support) (i : Fin n) : a i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ] at h
    obtain ⟨x, hx, h⟩ := mem_fixed_bind.1 h
    obtain ⟨v, hv, h⟩ := mem_fixed_bind.1 h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact Fin.cases hx (fun i => ih hv i) i

variable (r : Option Drop) (H : Bytes → Out) (g : (z : Table R) → z.Val) (C C' : Finset p.Helper) (Cs : Finset p.Holder)
theorem fixed_look (z : Table R) : fixed (oracles H g) (look (A := fun _ : Bytes => Out) z) = .pure (g z) := rfl
/-- The points of a helper. -/
def pointsAt (key : Key) (V : Vault p) (ν : Named R) (b : Name) (a : p.Helper) : Mine R :=
  (truth key V (g .locks) fun n => beyond (fun i : Fin p.most => g (.guards (nameOf b i))) n.unpair.2).fill C' ν.slot ν.points a
theorem fixed_points (key : Key) (V : Vault p) (ν : Named R) (b : Name) (a : p.Helper) :
    fixed (oracles H g) (points C' key V ν b a) = .pure (pointsAt g C' key V ν b a) := by
  rw [points, fixed_bind, fixed_look, PMF.pure_bind, fixed_bind, fixed_each (a := fun i => g (.guards (nameOf b i))) _ fun _ => rfl, PMF.pure_bind]
  rfl
/-- The sum of the pads of a maker with the other honest members of `O`. -/
def padded (pad : Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) (a : p.Helper) (O : Finset p.Helper) : Vec 5 Fq × Vec 6 Fq :=
  ∑ l ∈ (O \ C).erase a, signed a l (pad s(a, l))
/-- The values for an attempt. -/
def giftAt (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper) (S : Finset p.Holder) (n : Name) (y : Pair) : Gift R × (Bool → Word) :=
  let d := if a ∈ p.narrow n then image M y + (if On r .padsNarrow then (padded C (g (.makers n)) a (p.narrow n)).2 else 0) else 0
  let u := if a ∈ p.wide n then modq y.1 + (if On r .padsWide then (padded C (g (.makers n)) a (p.wide n)).1 else 0) else 0
  let rows := m.rows 0 (.attempt n) a (toward r Cs S) (g (.rows (.attempt n)))
  let t : Parts R := ∑ j ∈ S \ Cs, g (.parts n) a j; let κ := t.2.2 + ν.token n a
  if ∃ t, p.keeper (.attempt n) t = a then
    ((rows, d, u - t.1 - (g (.oracle (.cover n a κ.1 (κ.2 true))) : Vec 5 Fq), (g (.oracle (.wrap n a κ.1)) : Wrap R) - t.2.1),
      fun b => if b then g (.oracle (.show n a true (κ.2 true))) else g (.oracle (.show n a false (κ.2 false))))
  else ((rows, d, u, 0), 0)
theorem fixed_gift (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper) (S : Finset p.Holder) (n : Name) (y : Pair) :
    fixed (oracles H g) (giftBy r C Cs m ν M a S n y) = .pure (giftAt r g C Cs m ν M a S n y) := by
  unfold giftBy giftAt
  by_cases k : ∃ t, p.keeper (.attempt n) t = a
  · simp only [if_pos k]; rfl
  · simp only [if_neg k]; rfl
/-- The message of List. -/
def listed (j : p.Holder) (l : Listing p) : Seeds p :=
  (fun t => if p.keeper (.coin l.coin) t ∈ C then 0 else g (.seeds l.coin) (p.keeper (.coin l.coin) t) j) +
    ∑ i ∈ (l.signers \ Cs).erase j, signed j i (g (.pads (.list (labelled r l))) s(j, i))
theorem fixed_list (j : p.Holder) (l : Listing p) : fixed (oracles H g) (sendBy r C Cs j (.list l)) = .pure (listed r g C Cs j l) := by
  rw [sendBy, fixed_bind, fixed_each (a := fun k => g (.rows (homes l.signers (l.at 0) k))) _ fun _ => rfl, PMF.pure_bind]
  rfl
/-- A step of the book that calls nothing. -/
theorem fixed_booked (cap : ℕ) (key : Key) (gate : Prop) (x : Call p) (W : Desk R) (V : Vault p) {o : x.Reply × Book p}
    (h : Book.step C Cs cap gate x W.book = pure o) : fixed (oracles H g) (booked C Cs cap key gate x (W, V)) = .pure (o.1, { W with book := o.2 }, V) := by
  simp only [booked, h]; rfl
theorem step_act {B : Book p} {k : Public} (h : B.key = some k) (cap : ℕ) (gate : Prop) (x : Call p) :
    Book.step C Cs cap gate x B = B.act C Cs cap gate k x := by simp only [Book.step, h]

end OutsideTables.Wire.Controls
