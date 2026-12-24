import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases
/-! The balance rule with u64 arithmetic, link telescoping, solvency with mints and burnt fees. -/
namespace ValueBalance

/-- A leaf with an opening of its string: (a, v, r) for a commitment, or r for a checkpoint string. -/
structure Leaf where
  pos : Nat
  mint : Bool
  a : Nat
  v : Nat
  r : Nat
  amt : Nat
  ck : Bool
deriving DecidableEq
def Leaf.asset (l : Leaf) : Nat := if l.mint then 0 else l.a
def Leaf.eff (l : Leaf) : Nat := if l.mint then l.amt else l.v - l.amt
/-- effective value in asset a -/
def Leaf.val (a : Nat) (l : Leaf) : Int := if l.asset = a then l.eff else 0

/-- A counted value of the balance rule. -/
structure Cnt where
  a : Nat
  v : Nat
  b : Bool
structure Out where
  pos : Nat
  a : Nat
  v : Nat
  r : Nat
  b : Bool
/-- Preimage of a link. -/
structure Opening where
  salt : Nat
  astar : Nat
  u0 : Nat
  u1 : Nat
deriving DecidableEq
/-- One side of a part: public link (none = flag off), witnessed salt and carries. -/
structure Side (D : Type) where
  lk : Option D
  salt : Nat
  u0 : Nat
  u1 : Nat

structure Part (D : Type) where
  slots : List (Option (Leaf × Bool))   -- none = checkpoint or dummy
  pos0 : Nat
  v0 : Nat
  r0 : Nat
  outs : List (Option Out)              -- outputs j > 0; none = ck
  F0 : Nat
  j : Nat                               -- the level sent
  w : Nat                               -- the string sent with it
  k : Nat                               -- the level approved
  x : Nat                               -- what else the chain E absorbs
  pub : Int
  astar : Nat
  lin : Side D
  lout : Side D

variable {D : Type}
def T (j : Nat) : Nat := [2,3,4,6,8,12,16,24,32].getD j 0
def Part.f (P : Part D) (j : Nat) : Nat := P.F0 * T j
def Part.spends (P : Part D) : List (Leaf × Bool) := P.slots.filterMap id
def Part.notes (P : Part D) : List Out := P.outs.filterMap id
def Part.cin (P : Part D) : List Cnt := P.spends.map fun s => ⟨s.1.asset, s.1.eff, s.2⟩
def Part.cout (P : Part D) : List Cnt := ⟨0, P.v0, false⟩ :: P.notes.map fun o => ⟨o.a, o.v, o.b⟩
def coord (c : Bool) (l : List Cnt) : Nat := (l.map fun x => if x.b = c then x.v else 0).sum
def perA (a : Nat) (l : List Cnt) : Int := (l.map fun x => if x.a = a then (x.v : Int) else 0).sum
def Side.op (s : Side D) (astar : Nat) : Opening := ⟨s.salt, astar, s.u0, s.u1⟩
def Side.okB (B : Nat) (H : Opening → D) (s : Side D) (astar : Nat) : Prop :=
  (s.lk = none ∧ s.u0 = 2^62 ∧ s.u1 = 2^62) ∨
  (s.lk = some (H (s.op astar)) ∧ s.u0 < B ∧ s.u1 < B)
abbrev Side.ok (H : Opening → D) (s : Side D) (astar : Nat) : Prop := s.okB (2^63) H astar
def Part.L0 (P : Part D) : Nat := coord false P.cin + P.lin.u0 + (-P.pub).toNat
def Part.R0 (P : Part D) : Nat := coord false P.cout + P.lout.u0 + P.pub.toNat
def Part.L1 (P : Part D) : Nat := coord true P.cin + P.lin.u1
def Part.R1 (P : Part D) : Nat := coord true P.cout + P.lout.u1

/-- The value rules, with carries below B; the balance is checked only modulo 2^64. -/
structure RelB (B : Nat) (H : Opening → D) (P : Part D) : Prop where
  sigma : P.slots.length ≤ 8
  omega : P.outs.length + 1 ≤ 32
  spend_lt : ∀ s ∈ P.spends, s.1.v < 2^51 ∧ s.1.amt < 2^51
  o0 : P.v0 < 2^51
  o : ∀ o ∈ P.notes, o.v < 2^51
  cap : P.f P.k ≤ P.v0
  k8 : P.k ≤ 8
  j8 : P.j ≤ 8
  pub : -2^51 < P.pub ∧ P.pub < 2^51
  bit : ∀ x ∈ P.cin ++ P.cout, x.a = if x.b then P.astar else 0
  lin : P.lin.okB B H P.astar
  lout : P.lout.okB B H P.astar
  b0 : P.L0 % 2^64 = P.R0 % 2^64
  b1 : P.L1 % 2^64 = P.R1 % 2^64
/-- The rules of the ledger: carries are below 2^63. -/
abbrev Rel (H : Opening → D) (P : Part D) : Prop := RelB (2^63) H P

theorem coord_le (c) (M : Nat) : ∀ l : List Cnt, (∀ x ∈ l, x.v ≤ M) → coord c l ≤ l.length * M
  | [], _ => by simp [coord]
  | x :: l, h => by
      have := coord_le c M l fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      simp only [coord, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul] at *
      split_ifs <;> omega

/-- No side of the balance rule reaches 2^64 (nor any partial sum, all terms being naturals). -/
theorem no_overflow {H : Opening → D} {P} (r : Rel H P) :
    P.L0 < 2^64 ∧ P.R0 < 2^64 ∧ P.L1 < 2^64 ∧ P.R1 < 2^64 := by
  have li : P.cin.length ≤ 8 := by
    simp only [Part.cin, Part.spends, List.length_map]
    exact (List.length_filterMap_le _ _).trans r.sigma
  have lo : P.cout.length ≤ 32 := by
    have := List.length_filterMap_le id P.outs
    have := r.omega
    simp only [Part.cout, Part.notes, List.length_map, List.length_cons]; omega
  have hi : ∀ x ∈ P.cin, x.v ≤ 2^51 := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have := r.spend_lt s hs
    simp only [Leaf.eff]; split_ifs <;> omega
  have ho : ∀ x ∈ P.cout, x.v ≤ 2^51 := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact r.o0.le
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact (r.o s hs).le
  have a1 := coord_le false _ _ hi
  have a2 := coord_le true _ _ hi
  have a3 := coord_le false _ _ ho
  have a4 := coord_le true _ _ ho
  have p := r.pub
  have u : P.lin.u0 < 2^63 ∧ P.lin.u1 < 2^63 := by rcases r.lin with h | h <;> omega
  have w : P.lout.u0 < 2^63 ∧ P.lout.u1 < 2^63 := by rcases r.lout with h | h <;> omega
  simp only [Part.L0, Part.R0, Part.L1, Part.R1]
  omega

theorem balance_int {H : Opening → D} {P} (r : Rel H P) : P.L0 = P.R0 ∧ P.L1 = P.R1 := by
  have := no_overflow r
  have := r.b0
  have := r.b1
  omega

theorem perA_coord (a s : Nat) : ∀ l : List Cnt, (∀ x ∈ l, x.a = if x.b then s else 0) →
    perA a l = (if a = 0 then (coord false l : Int) else 0) + (if a = s then (coord true l : Int) else 0)
  | [], _ => by simp [perA, coord]
  | ⟨xa, xv, xb⟩ :: l, h => by
      have ih := perA_coord a s l fun y hy => h y (List.mem_cons_of_mem _ hy)
      have h0 := h _ List.mem_cons_self
      have e1 : perA a (⟨xa, xv, xb⟩ :: l) = (if xa = a then (xv : Int) else 0) + perA a l := by
        simp [perA]
      have e2 : ∀ c, coord c (⟨xa, xv, xb⟩ :: l) = (if xb = c then xv else 0) + coord c l := by
        intro c; simp [coord]
      rw [e1, e2, e2, ih]
      cases xb <;> simp at h0 ⊢ <;> split_ifs <;> omega

def carry (a : Nat) (o : Opening) : Int :=
  (if a = 0 then (o.u0 : Int) - 2^62 else 0) + (if a = o.astar then (o.u1 : Int) - 2^62 else 0)
def nativeOnly (a : Nat) (x : Int) : Int := if a = 0 then x else 0

theorem part_asset {H : Opening → D} {P} (r : Rel H P) (a : Nat) :
    perA a P.cin + carry a (P.lin.op P.astar)
      = perA a P.cout + carry a (P.lout.op P.astar) + nativeOnly a P.pub := by
  have := balance_int r
  rw [perA_coord a P.astar _ fun x h => r.bit x (List.mem_append_left _ h),
    perA_coord a P.astar _ fun x h => r.bit x (List.mem_append_right _ h)]
  simp only [Part.L0, Part.R0, Part.L1, Part.R1, carry, nativeOnly, Side.op] at *
  split_ifs <;> omega

/-- Part i+1 has link-in iff part i has link-out, with that value; the last has none out. -/
def Linked : Option D → List (Part D) → Prop
  | p, [] => p = none
  | p, P :: r => P.lin.lk = p ∧ Linked P.lout.lk r
def openings (l : List (Part D)) : List Opening :=
  l.flatMap fun P => [P.lin.op P.astar, P.lout.op P.astar]

theorem carry_off {H : Opening → D} {s : Side D} {x} (h : s.ok H x) (e : s.lk = none) (a) :
    carry a (s.op x) = 0 := by
  rcases h with h | h
  · simp [carry, Side.op, h.2.1, h.2.2]
  · rw [e] at h; cases h.1

theorem tele {H : Opening → D} (S : List Opening) (inj : ∀ x ∈ S, ∀ y ∈ S, H x = H y → x = y) (a) :
    ∀ (l : List (Part D)) (s : Side D) (x : Nat), s.ok H x → (s.lk ≠ none → s.op x ∈ S) →
    (∀ o ∈ openings l, o ∈ S) → (∀ P ∈ l, Rel H P) → Linked s.lk l →
    (l.map fun P => perA a P.cin).sum + carry a (s.op x)
      = (l.map fun P => perA a P.cout).sum + nativeOnly a (l.map (·.pub)).sum
  | [], s, x, h, _, _, _, k => by simp [carry_off h k, nativeOnly]
  | P :: l, s, x, h, hs, ho, hr, k => by
      have r := hr P List.mem_cons_self
      have ih := tele S inj a l P.lout P.astar r.lout (fun _ => ho _ (by simp [openings]))
        (fun o h => ho o (by simp only [openings, List.flatMap_cons] at h ⊢; exact List.mem_append_right _ h))
        (fun Q h => hr Q (List.mem_cons_of_mem _ h)) k.2
      have e := part_asset r a
      have c : carry a (s.op x) = carry a (P.lin.op P.astar) := by
        by_cases n : s.lk = none
        · rw [carry_off h n, carry_off r.lin (k.1.trans n)]
        · rcases h with h | h
          · exact absurd h.1 n
          · rcases r.lin with g | g
            · exact absurd (k.1.symm.trans g.1) n
            · rw [inj _ (hs n) (P.lin.op P.astar) (ho _ (by simp [openings]))
                (Option.some.inj (h.1.symm.trans (k.1.symm.trans g.1)))]
      simp only [List.map_cons, List.sum_cons, nativeOnly] at *
      split_ifs at * <;> omega

def NoColl (H : Opening → D) (l : List (Part D)) : Prop :=
  ∀ x ∈ openings l, ∀ y ∈ openings l, H x = H y → x = y

theorem tx_balance_of {H : Opening → D} {l : List (Part D)} (hr : ∀ P ∈ l, Rel H P)
    (k : Linked none l) (nc : NoColl H l) (a : Nat) :
    (l.map fun P => perA a P.cin).sum
      = (l.map fun P => perA a P.cout).sum + nativeOnly a (l.map (·.pub)).sum := by
  have := tele (openings l) nc a l ⟨none, 0, 2^62, 2^62⟩ 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    (fun h => absurd rfl h) (fun _ h => h) hr k
  simpa [carry, Side.op] using this

/-- Two different link openings of these parts have the same hash. -/
def Coll (H : Opening → D) (l : List (Part D)) : Prop := ∃ x ∈ openings l, ∃ y ∈ openings l, x ≠ y ∧ H x = H y
theorem noColl {H : Opening → D} {l : List (Part D)} (h : ¬ Coll H l) : NoColl H l :=
  fun x hx y hy e => by_contra fun ne => h ⟨x, hx, y, hy, ne, e⟩

/-- Linked parts balance in every asset, or two of their link openings collide. -/
theorem tx_balance {H : Opening → D} {l : List (Part D)} (hr : ∀ P ∈ l, Rel H P)
    (k : Linked none l) :
    Coll H l ∨ ∀ a, (l.map fun P => perA a P.cin).sum
      = (l.map fun P => perA a P.cout).sum + nativeOnly a (l.map (·.pub)).sum :=
  or_iff_not_imp_left.2 fun c => tx_balance_of hr k (noColl c)

/-! The fee ladder, the note commitment and the checkpoint string, as calls of one hash G. -/
inductive Call
  | lad (i w : Nat)
  | eff (k x : Nat)
  | cm (a v r : Nat)
  | ck (r : Nat)
deriving DecidableEq
/-- The string at level 0 that w at level n hashes down to. -/
def down (G : Call → Nat) : Nat → Nat → Nat
  | 0, w => w
  | n + 1, w => down G n (G (.lad n w))
/-- The calls on the way down. -/
def rungs (G : Call → Nat) : Nat → Nat → List Call
  | 0, _ => []
  | n + 1, w => .lad n w :: rungs G n (G (.lad n w))
def Inj (G : Call → Nat) (S : List Call) : Prop := ∀ x ∈ S, ∀ y ∈ S, G x = G y → x = y

theorem down_inj {G S} (i : Inj G S) : ∀ n u w, rungs G n u ⊆ S → rungs G n w ⊆ S → down G n u = down G n w → u = w
  | 0, _, _, _, _, e => e
  | n + 1, u, w, a, b, e => by
      have := i _ (a List.mem_cons_self) _ (b List.mem_cons_self)
        (down_inj i n _ _ (List.subset_of_cons_subset a) (List.subset_of_cons_subset b) e)
      injection this
/-- Without a collision, a string that hashes down to the same w0 as E was sent at a level at most that of E. -/
theorem level_le {G S} (i : Inj G S) {k x} (hE : .eff k x :: rungs G k (G (.eff k x)) ⊆ S) :
    ∀ j w, rungs G j w ⊆ S → down G j w = down G k (G (.eff k x)) → j ≤ k
  | 0, _, _, _ => Nat.zero_le _
  | j + 1, w, a, e => by
      have l := List.subset_of_cons_subset a
      by_cases c : j = k
      · subst c
        cases i _ (a List.mem_cons_self) _ (hE List.mem_cons_self) (down_inj i _ _ _ l (List.subset_of_cons_subset hE) e)
      · by_contra n
        have := level_le i hE j _ l e
        omega
/-- The validators and the witness reach the same w0. -/
def Part.ladder (G : Call → Nat) (P : Part D) : Prop := down G P.j P.w = down G P.k (G (.eff P.k P.x))
def Part.rungs (G : Call → Nat) (P : Part D) : List Call :=
  ValueBalance.rungs G P.j P.w ++ .eff P.k P.x :: ValueBalance.rungs G P.k (G (.eff P.k P.x))
def Leaf.cm (l : Leaf) : Call := if l.ck then .ck l.r else .cm l.a l.v l.r
/-- A spend opens a commitment l and meets the appended leaf m, of any kind. The commitment of a mint is not tested. -/
def Opens (G : Call → Nat) (l m : Leaf) : Prop :=
  l.pos = m.pos ∧ l.mint = m.mint ∧ l.amt = m.amt ∧ l.ck = false ∧ (m.mint = false → G l.cm = G m.cm)

/-! Chain state. X is the transparent value of the chain. -/
structure Tx (D : Type) where
  parts : List (Part D)
  xin : Nat
  xout : Nat
  burn : Nat
structure Block (D : Type) where
  txs : List (Tx D)
  cbOut : Nat                           -- X outputs of the coinbase
  mints : List (Nat × Nat)              -- position, amt
  subsidy : Nat
  cks : List (Nat × Nat)                -- checkpoint outputs: position, input of the string
structure State where
  created : Finset Leaf
  spent : Finset Leaf
  pool : Int
  X : Int
  burnt : Int
  issued : Int

def Part.real (P : Part D) : List Leaf := P.spends.map (·.1)
def Part.new (P : Part D) : List Leaf :=
  ⟨P.pos0, false, 0, P.v0, P.r0, P.f P.j, false⟩ :: P.notes.map fun o => ⟨o.pos, false, o.a, o.v, o.r, 0, false⟩
def Tx.real (t : Tx D) : List Leaf := t.parts.flatMap Part.real
def Tx.new (t : Tx D) : List Leaf := t.parts.flatMap Part.new
def Tx.flow (t : Tx D) : Int := (t.parts.map fun P : Part D => P.pub + (P.f P.j : Int)).sum
def Tx.fee (t : Tx D) : Int := t.xin - t.xout + t.flow
def Block.minted (b : Block D) : List Leaf := b.mints.map fun m => ⟨m.1, true, 0, 0, 0, m.2, false⟩
def Block.marks (b : Block D) : List Leaf := b.cks.map fun m => ⟨m.1, false, 0, 0, m.2, 0, true⟩
def Block.amt (b : Block D) : Int := (b.mints.map fun m => (m.2 : Int)).sum
def Block.real (b : Block D) : List Leaf := b.txs.flatMap Tx.real
def Block.new (b : Block D) : List Leaf := b.txs.flatMap Tx.new ++ b.minted ++ b.marks
/-- The calls of G in a block: its ladders, the commitments of the notes that it spends or creates, and its checkpoint strings. -/
def Block.calls (G : Call → Nat) (b : Block D) : List Call :=
  (b.txs.flatMap fun t => t.parts.flatMap (Part.rungs G) ++ (t.real ++ t.new).map Leaf.cm) ++ b.marks.map Leaf.cm

structure TxOK (H : Opening → D) (G : Call → Nat) (t : Tx D) : Prop where
  rel : ∀ P ∈ t.parts, Rel H P
  link : Linked none t.parts
  ladder : ∀ P ∈ t.parts, P.ladder G

/-- The checks on a block, apart from the coinbase bound. The check pool >= 0 is not among them. -/
structure BlockValid (H : Opening → D) (G : Call → Nat) (s : State) (b : Block D) : Prop where
  tx : ∀ t ∈ b.txs, TxOK H G t
  real : ∀ l ∈ b.real, ∃ m ∈ s.created \ s.spent, Opens G l m
  real_nodup : (b.real.map (·.pos)).Nodup
  fresh : ∀ l ∈ b.new, ∀ m ∈ s.created, l.pos ≠ m.pos
  fresh' : (b.new.map (·.pos)).Nodup
  x : (b.txs.map fun t => (t.xin : Int) - t.xout).sum ≤ s.X   -- transparent inputs exist
def Claim (b : Block D) : Prop :=
  b.cbOut + b.amt ≤ b.subsidy + (b.txs.map fun t : Tx D => t.fee - (t.burn : Int)).sum

def apply (s : State) (b : Block D) : State where
  created := s.created ∪ b.new.toFinset
  spent := s.spent ∪ s.created.filter (·.pos ∈ b.real.map (·.pos))
  pool := s.pool + b.amt - (b.txs.map Tx.flow).sum
  X := s.X + b.cbOut + (b.txs.map fun t => (t.xout : Int) - t.xin).sum
  burnt := s.burnt + (b.txs.map fun t => (t.burn : Int)).sum
  issued := s.issued + b.subsidy

theorem fee_le {H : Opening → D} {P} (r : Rel H P) (jk : P.j ≤ P.k) : P.f P.j ≤ P.f P.k ∧ P.f P.j ≤ P.v0 := by
  have h : T P.j ≤ T P.k := by
    have := r.k8
    generalize P.j = j at *
    generalize P.k = k at *
    interval_cases k <;> interval_cases j <;> decide
  have : P.f P.j ≤ P.f P.k := Nat.mul_le_mul_left _ h
  exact ⟨this, this.trans r.cap⟩

def sv (a : Nat) (l : List Leaf) : Int := (l.map (Leaf.val a)).sum
theorem sv_append (a l m) : sv a (l ++ m) = sv a l + sv a m := by simp [sv]
theorem val_nonneg (a l) : 0 ≤ Leaf.val a l := by unfold Leaf.val; split_ifs <;> omega
theorem sv_nonneg (a) : ∀ l, 0 ≤ sv a l
  | [] => by simp [sv]
  | x :: l => by
      have := sv_nonneg a l
      have := val_nonneg a x
      simp only [sv, List.map_cons, List.sum_cons] at *; omega

theorem part_real (a) (P : Part D) : sv a P.real = perA a P.cin := by
  simp only [sv, Part.real, perA, Part.cin, List.map_map]; rfl
theorem part_new {H : Opening → D} {P} (r : Rel H P) (jk : P.j ≤ P.k) (a) :
    sv a P.new = perA a P.cout - nativeOnly a (P.f P.j) := by
  have := (fee_le r jk).2
  have e : sv a (P.notes.map fun o => (⟨o.pos, false, o.a, o.v, o.r, 0, false⟩ : Leaf))
      = perA a (P.notes.map fun o => ⟨o.a, o.v, o.b⟩) := by
    simp only [sv, perA, List.map_map]; rfl
  simp only [sv, perA, Part.new, Part.cout, List.map_cons, List.sum_cons] at e ⊢
  rw [e]
  simp only [Leaf.val, Leaf.asset, Leaf.eff, nativeOnly, Bool.false_eq_true, ite_false]
  split_ifs <;> omega

theorem parts_sum {H : Opening → D} (a) : ∀ l : List (Part D), (∀ P ∈ l, Rel H P ∧ P.j ≤ P.k) →
    sv a (l.flatMap Part.real) = (l.map fun P => perA a P.cin).sum ∧
    sv a (l.flatMap Part.new) + nativeOnly a (l.map fun P : Part D => P.pub + (P.f P.j : Int)).sum
      = (l.map fun P => perA a P.cout).sum + nativeOnly a (l.map (·.pub)).sum
  | [], _ => by simp [sv, nativeOnly]
  | P :: l, h => by
      have ih := parts_sum a l fun Q g => h Q (List.mem_cons_of_mem _ g)
      have e1 := part_real a P
      have e2 := part_new (h P List.mem_cons_self).1 (h P List.mem_cons_self).2 a
      simp only [List.flatMap_cons, sv_append, List.map_cons, List.sum_cons, nativeOnly] at *
      split_ifs at * <;> omega

/-- Effective values, unless two link openings or two ladder calls collide: spent = created + [native asset] sum (pub + f). -/
theorem tx_flow {H : Opening → D} {G} {t : Tx D} (h : TxOK H G t) (nc : ¬ Coll H t.parts)
    (i : Inj G (t.parts.flatMap (Part.rungs G))) (a) :
    sv a t.real = sv a t.new + nativeOnly a t.flow := by
  have := tx_balance_of h.rel h.link (noColl nc) a
  have := parts_sum a t.parts fun P hP =>
    have s : P.rungs G ⊆ t.parts.flatMap (Part.rungs G) := fun _ c => List.mem_flatMap.2 ⟨P, hP, c⟩
    ⟨h.rel P hP, level_le i (List.append_subset.1 s).2 _ _ (List.append_subset.1 s).1 (h.ladder P hP)⟩
  simp only [Tx.real, Tx.new, Tx.flow]; omega

theorem txs_flow {H : Opening → D} {G} (a) : ∀ l : List (Tx D),
    (∀ t ∈ l, TxOK H G t ∧ ¬ Coll H t.parts ∧ Inj G (t.parts.flatMap (Part.rungs G))) →
    sv a (l.flatMap Tx.real) = sv a (l.flatMap Tx.new) + nativeOnly a (l.map Tx.flow).sum
  | [], _ => by simp [sv, nativeOnly]
  | t :: l, h => by
      have ih := txs_flow a l fun Q g => h Q (List.mem_cons_of_mem _ g)
      have e := tx_flow (h t List.mem_cons_self).1 (h t List.mem_cons_self).2.1 (h t List.mem_cons_self).2.2 a
      simp only [List.flatMap_cons, sv_append, List.map_cons, List.sum_cons, nativeOnly] at *
      split_ifs at * <;> omega

theorem mint_sum (a) (b : Block D) : sv a b.minted = nativeOnly a b.amt := by
  simp only [sv, Block.minted, Block.amt, nativeOnly, List.map_map]
  split_ifs with c
  · subst c; rfl
  · exact List.sum_eq_zero fun x hx => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      simp [Leaf.val, Leaf.asset, Ne.symm c]

theorem mark_sum (a) (b : Block D) : sv a b.marks = 0 := List.sum_eq_zero fun x hx => by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hl
  simp [Leaf.val, Leaf.eff]

structure Inv (S : List Call) (s : State) : Prop where
  sub : s.spent ⊆ s.created
  pos : ∀ l ∈ s.created, ∀ m ∈ s.created, l.pos = m.pos → l = m
  cm : ∀ m ∈ s.created, m.mint = false → m.cm ∈ S
  bal : ∀ a, ∑ l ∈ s.created \ s.spent, l.val a = nativeOnly a s.pool

/-- Without a collision, a spend counts the asset and value with which its leaf was created. -/
theorem Opens.val {G S l m} (i : Inj G S) (o : Opens G l m) (hl : l.cm ∈ S) (hm : m.mint = false → m.cm ∈ S) (a) :
    l.val a = m.val a := by
  obtain ⟨-, x, y, k, z⟩ := o
  cases c : m.mint
  · have := i _ hl _ (hm c) (z c)
    cases k' : m.ck <;> simp only [Leaf.cm, k, k', Bool.false_eq_true, ite_false, ite_true, Call.cm.injEq, reduceCtorEq] at this
    simp [Leaf.val, Leaf.asset, Leaf.eff, x, y, c, this]
  · simp only [Leaf.val, Leaf.asset, Leaf.eff, x, y, c, ite_true]

open Finset in
theorem step {H : Opening → D} {G S s b} (i : Inv S s) (v : BlockValid H G s b) (nc : ∀ t ∈ b.txs, ¬ Coll H t.parts)
    (g : Inj G (b.calls G ++ S)) : Inv (b.calls G ++ S) (apply s b) := by
  have cm : ∀ t ∈ b.txs, ∀ l ∈ t.real ++ t.new, l.cm ∈ b.calls G ++ S := fun t ht l hl =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, List.mem_append_right _ (List.mem_map_of_mem hl)⟩))
  have sub : (apply s b).spent ⊆ (apply s b).created := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · exact mem_union_left _ (i.sub h)
    · exact mem_union_left _ (mem_filter.1 h).1
  refine ⟨sub, fun l hl m hm e => ?_, fun m hm c => ?_, fun a => ?_⟩
  · rcases mem_union.1 hl with hl | hl <;> rcases mem_union.1 hm with hm | hm
    · exact i.pos l hl m hm e
    · exact absurd e.symm (v.fresh m (List.mem_toFinset.1 hm) l hl)
    · exact absurd e (v.fresh l (List.mem_toFinset.1 hl) m hm)
    · exact List.inj_on_of_nodup_map v.fresh' (List.mem_toFinset.1 hl) (List.mem_toFinset.1 hm) e
  · rcases mem_union.1 hm with hm | hm
    · exact List.mem_append_right _ (i.cm m hm c)
    · rcases List.mem_append.1 (List.mem_toFinset.1 hm) with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
          exact cm t ht m (List.mem_append_right _ h)
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
          cases c
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
  rw [sum_sdiff_eq_sub sub]
  have bb := i.bal a
  rw [sum_sdiff_eq_sub i.sub] at bb
  choose f f1 f2 using v.real
  have onto : ∀ m ∈ s.created.filter (·.pos ∈ b.real.map (·.pos)), ∃ l, ∃ hl : l ∈ b.real, f l hl = m := fun m hm => by
    obtain ⟨l, hl, e⟩ := List.mem_map.1 (mem_filter.1 hm).2
    exact ⟨l, hl, i.pos _ (mem_sdiff.1 (f1 l hl)).1 _ (mem_filter.1 hm).1 ((f2 l hl).1.symm.trans e)⟩
  have d1 : Disjoint s.created b.new.toFinset :=
    disjoint_right.2 fun p h g => v.fresh p (List.mem_toFinset.1 h) p g rfl
  have d2 : Disjoint s.spent (s.created.filter (·.pos ∈ b.real.map (·.pos))) :=
    disjoint_right.2 fun p h => by
      obtain ⟨l, hl, rfl⟩ := onto p h
      exact (mem_sdiff.1 (f1 l hl)).2
  have r : ∑ l ∈ b.real.toFinset, l.val a = ∑ m ∈ s.created.filter (·.pos ∈ b.real.map (·.pos)), m.val a := by
    refine sum_bij (fun l hl => f l (List.mem_toFinset.1 hl)) (fun l hl => ?_) (fun l hl m hm e => ?_) (fun m hm => ?_) fun l hl => ?_
    · exact mem_filter.2 ⟨(mem_sdiff.1 (f1 l _)).1, (f2 l _).1 ▸ List.mem_map_of_mem (List.mem_toFinset.1 hl)⟩
    · exact List.inj_on_of_nodup_map v.real_nodup (List.mem_toFinset.1 hl) (List.mem_toFinset.1 hm)
        ((f2 l _).1.trans ((congrArg Leaf.pos e).trans (f2 m _).1.symm))
    · obtain ⟨l, hl, e⟩ := onto m hm
      exact ⟨l, List.mem_toFinset.2 hl, e⟩
    · obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hl)
      exact (f2 l _).val g (cm t ht l (List.mem_append_left _ h))
        (fun c => List.mem_append_right _ (i.cm _ (mem_sdiff.1 (f1 l _)).1 c)) a
  have e := txs_flow a b.txs fun t ht => ⟨v.tx t ht, nc t ht,
    have s : t.parts.flatMap (Part.rungs G) ⊆ b.calls G ++ S := fun _ c =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, List.mem_append_left _ c⟩))
    fun x hx y hy => g x (s hx) y (s hy)⟩
  have m := mint_sum a b
  have n : sv a b.new = sv a (b.txs.flatMap Tx.new) + sv a b.minted := by
    rw [Block.new, sv_append, sv_append, mark_sum, Int.add_zero]
  simp only [apply]
  rw [sum_union d1, sum_union d2, ← r, List.sum_toFinset _ (List.Nodup.of_map _ v.fresh'),
    List.sum_toFinset _ (List.Nodup.of_map _ v.real_nodup)]
  change _ + sv a b.new - (_ + sv a (b.txs.flatMap Tx.real)) = _
  simp only [nativeOnly] at *
  split_ifs at * <;> omega

theorem fee_sum : ∀ l : List (Tx D), (l.map fun t : Tx D => t.fee - (t.burn : Int)).sum
    = (l.map Tx.flow).sum - (l.map fun t => (t.xout : Int) - t.xin).sum
      - (l.map fun t => (t.burn : Int)).sum
  | [] => by simp
  | t :: l => by
      have := fee_sum l
      simp only [List.map_cons, List.sum_cons, Tx.fee] at *; omega

def init : State := ⟨∅, ∅, 0, 0, 0, 0⟩
/-- Reach H G bs s: the blocks bs, newest first, pass the checks and lead from the empty state to s. -/
inductive Reach (H : Opening → D) (G : Call → Nat) : List (Block D) → State → Prop
  | init : Reach H G [] init
  | step {bs s b} : Reach H G bs s → BlockValid H G s b → Claim b → Reach H G (b :: bs) (apply s b)
/-- Two link openings of some transaction collide, or two different calls of G in the chain do. -/
def Collide (H : Opening → D) (G : Call → Nat) (bs : List (Block D)) : Prop := (∃ b ∈ bs, ∃ t ∈ b.txs, Coll H t.parts) ∨
  ∃ x ∈ bs.flatMap (Block.calls G), ∃ y ∈ bs.flatMap (Block.calls G), x ≠ y ∧ G x = G y

theorem invariant {H : Opening → D} {G bs s} (h : Reach H G bs s) (nc : ¬ Collide H G bs) :
    Inv (bs.flatMap (Block.calls G)) s := by
  induction h with
  | init => exact ⟨by simp [init], by simp [init], by simp [init], fun a => by simp [init, nativeOnly]⟩
  | step _ v _ ih =>
    refine step (ih fun c => nc (c.imp (fun ⟨b, hb, c⟩ => ⟨b, List.mem_cons_of_mem _ hb, c⟩) fun ⟨x, hx, y, hy, c⟩ =>
      ⟨x, List.mem_append_right _ hx, y, List.mem_append_right _ hy, c⟩)) v
      (fun t ht c => nc (.inl ⟨_, List.mem_cons_self, t, ht, c⟩))
      fun x hx y hy e => by_contra fun ne => nc (.inr ⟨x, hx, y, hy, ne, e⟩)

/-- Solvency: unless two calls collide, the pool is the value of the unspent notes, and other assets have no value. -/
theorem solvency {H : Opening → D} {G bs s} (h : Reach H G bs s) : Collide H G bs ∨
    (s.pool = ∑ l ∈ s.created \ s.spent, l.val 0 ∧ 0 ≤ s.pool ∧ ∀ l ∈ s.created \ s.spent, l.asset ≠ 0 → l.eff = 0) := by
  refine or_iff_not_imp_left.2 fun nc => ?_
  have i := invariant h nc
  have b0 := i.bal 0
  simp only [nativeOnly, ite_true] at b0
  refine ⟨b0.symm, b0 ▸ Finset.sum_nonneg fun l _ => val_nonneg 0 l, fun l hl ha => ?_⟩
  have ba := i.bal l.asset
  simp only [nativeOnly, ha, ite_false] at ba
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => val_nonneg l.asset x).1 ba l hl
  simpa [Leaf.val] using this

theorem neg_sum : ∀ l : List (Tx D), (l.map fun t => (t.xin : Int) - t.xout).sum = - (l.map fun t => (t.xout : Int) - t.xin).sum
  | [] => by simp
  | t :: l => by have := neg_sum l; simp only [List.map_cons, List.sum_cons] at *; omega

theorem books {H : Opening → D} {G bs s} (h : Reach H G bs s) : s.pool + s.X + s.burnt ≤ s.issued ∧ 0 ≤ s.X ∧ 0 ≤ s.burnt := by
  induction h with
  | init => simp [init]
  | @step _ s b _ v c ih =>
    have := fee_sum b.txs
    have := neg_sum b.txs
    have := v.x
    have : 0 ≤ (b.txs.map fun t => (t.burn : Int)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx; omega
    simp only [Claim, apply] at *; omega

/-- Supply: unless two calls collide, the unspent notes, the transparent value X and the burnt fees, each at least 0, add up to at most the subsidies. -/
theorem supply {H : Opening → D} {G bs s} (h : Reach H G bs s) : Collide H G bs ∨
    (∑ l ∈ s.created \ s.spent, l.val 0 + s.X + s.burnt ≤ s.issued ∧ 0 ≤ s.X ∧ 0 ≤ s.burnt) :=
  (solvency h).imp_right fun ⟨a, _⟩ => a ▸ books h

/-! Examples. -/
instance [DecidableEq D] (B) (H : Opening → D) (s x) : Decidable (Side.okB B H s x) := by
  unfold Side.okB; infer_instance
instance [DecidableEq D] (H : Opening → D) (l) : Decidable (Coll H l) := by unfold Coll; infer_instance
instance decLinked [DecidableEq D] : ∀ (p : Option D) l, Decidable (Linked p l)
  | _, [] => by unfold Linked; infer_instance
  | _, P :: r => by unfold Linked; have := decLinked P.lout.lk r; infer_instance
instance [DecidableEq D] (B) (H : Opening → D) (P) : Decidable (RelB B H P) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩⟩
instance (G) (P : Part D) : Decidable (P.ladder G) := by unfold Part.ladder; infer_instance
instance (G l m) : Decidable (Opens G l m) := by unfold Opens; infer_instance
instance [DecidableEq D] (H : Opening → D) (G t) : Decidable (TxOK H G t) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
instance [DecidableEq D] (H : Opening → D) (G s b) : Decidable (BlockValid H G s b) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
instance (b : Block D) : Decidable (Claim b) := by unfold Claim; infer_instance
instance [DecidableEq D] (H : Opening → D) (G bs) : Decidable (Collide H G bs) := by unfold Collide; infer_instance
def off : Side D := ⟨none, 0, 2^62, 2^62⟩
def on (H : Opening → D) (x u0 u1 : Nat) : Side D := ⟨some (H ⟨7, x, u0, u1⟩), 7, u0, u1⟩
def m0 : Leaf := ⟨0, true, 0, 0, 0, 100, false⟩
/-- Hashes with 256 values. -/
def H8 (o : Opening) : Nat := (o.salt + 3 * o.astar + 5 * o.u0 + 7 * o.u1) % 256
def G8 : Call → Nat
  | .lad i w => (1 + 7 * i + 3 * w) % 256
  | .eff k x => (2 + 11 * k + 5 * x) % 256
  | .cm a v r => (3 + 13 * a + v + 17 * r) % 256
  | .ck r => r % 256
def A1 : Part Nat :=
  ⟨[some (m0, false), none], 1, 40, 1, [none], 5, 1, 80, 2, 0, 0, 0, off, on H8 0 (2^62+60) (2^62)⟩
def A2 : Part Nat :=
  ⟨[none, none], 2, 10, 1, [some ⟨3, 0, 30, 1, false⟩], 5, 0, 2, 0, 0, 20, 0, on H8 0 (2^62+60) (2^62), off⟩
def b1 : Block Nat := ⟨[], 0, [(0, 100)], 100, []⟩
def b2 (x : Part Nat) : Block Nat := ⟨[⟨[A1, x], 0, 20, 5⟩], 10, [(4, 10)], 0, [(7, 200)]⟩
/-- A part that spends the leaf at position p, opened to the value v. -/
def A4 (p v : Nat) : Part Nat :=
  ⟨[some (⟨p, false, 0, v, 1, 0, false⟩, false), none], 5, 10, 2, [some ⟨6, 0, v - 10, 2, false⟩], 5, 0, 7, 0, 1, 0, 0, off, off⟩
def b3 (p v : Nat) : Block Nat := ⟨[⟨[A4 p v], 0, 0, 0⟩], 10, [], 0, []⟩
/-- A mint, then a linked two-part transaction with a withdrawal, fee 25, 5 burnt, 10 minted again and a checkpoint, then
a spend of one of its notes. The first part pays below the level approved. No collision. -/
theorem accept : let s := apply (apply (apply init b1) (b2 A2)) (b3 3 30)
    Reach H8 G8 [b3 3 30, b2 A2, b1] s ∧ ¬ Collide H8 G8 [b3 3 30, b2 A2, b1] ∧ s.pool = 55 :=
  ⟨.step (.step (.step .init (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide), by decide, by decide⟩
/-- With a collision, the second part opens the link to a carry that is 256 larger, and 256 is created. -/
def A3 : Part Nat := { A2 with outs := [some ⟨3, 0, 286, 0, false⟩], lin := on H8 0 (2^62+316) (2^62) }
theorem collision_wins : let s := apply (apply init b1) (b2 A3)
    Reach H8 G8 [b2 A3, b1] s ∧ s.issued = 100 ∧ ∑ l ∈ s.created \ s.spent, l.val 0 = 321 :=
  ⟨.step (.step .init (by decide) (by decide)) (by decide) (by decide), by decide, by decide⟩
/-- With a collision of the commitment, the note of value 30 is spent at 286. -/
theorem cm_collision_wins : let s := apply (apply (apply init b1) (b2 A2)) (b3 3 286)
    Reach H8 G8 [b3 3 286, b2 A2, b1] s ∧ s.issued = 100 ∧ ∑ l ∈ s.created \ s.spent, l.val 0 = 311 :=
  ⟨.step (.step (.step .init (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide), by decide, by decide⟩
/-- With a collision of a commitment and a checkpoint string, the checkpoint leaf is spent at 180. -/
theorem ck_collision_wins : let s := apply (apply (apply init b1) (b2 A2)) (b3 7 180)
    Reach H8 G8 [b3 7 180, b2 A2, b1] s ∧ s.issued = 100 ∧ ∑ l ∈ s.created \ s.spent, l.val 0 = 235 :=
  ⟨.step (.step (.step .init (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide), by decide, by decide⟩
/-- With a collision of the ladder and no link, a part approved at level 0 pays at level 8: its fee of 160 exceeds its
output of 100, and the coinbase claims it. -/
def A5 : Part Nat := ⟨[some (m0, false), none], 2, 100, 1, [none], 5, 8, 94, 0, 0, 0, 0, off, off⟩
theorem ladder_collision_wins : let b : Block Nat := ⟨[], 0, [(0, 100), (1, 100)], 200, []⟩
    let c : Block Nat := ⟨[⟨[A5], 0, 0, 0⟩], 160, [], 0, []⟩
    let s := apply (apply init b) c
    Reach H8 G8 [c, b] s ∧ s.issued = 200 ∧ s.pool = 40 ∧ s.X = 160 ∧ ∑ l ∈ s.created \ s.spent, l.val 0 = 100 :=
  ⟨.step (.step .init (by decide) (by decide)) (by decide) (by decide), by decide, by decide, by decide, by decide⟩

/-- Without the coinbase bound every other rule holds and supply is exceeded. -/
example : let b : Block Opening := ⟨[], 0, [(0, 100)], 0, []⟩
    BlockValid id G8 init b ∧ (apply init b).pool = 100 ∧ (apply init b).issued = 0 := by decide

/-- If the coinbase may claim sum f instead of fee(tx), an all-dummy part with
pub = -f leaves the pool unchanged and 10 is claimed from nothing; Claim refuses this. -/
def dummyPart : Part Opening := ⟨[none, none], 1, 10, 0, [none], 5, 0, 2, 0, 0, -10, 0, off, off⟩
example : let b : Block Opening := ⟨[⟨[dummyPart], 0, 0, 0⟩], 10, [], 0, []⟩
    Rel id dummyPart ∧ dummyPart.f dummyPart.j = 10 ∧ (apply init b).pool = 0 ∧ (apply init b).X = 10 ∧ ¬ Claim b :=
  ⟨by constructor <;> decide, by decide, by decide, by decide, by unfold Claim; decide⟩

/-- Without a* in the link, value changes asset (100 of the native asset becomes 100 of asset 9). -/
def Hno (o : Opening) : Nat × Nat × Nat := (o.salt, o.u0, o.u1)
def B1 : Part (Nat × Nat × Nat) :=
  ⟨[some (m0, true), none], 1, 0, 0, [none], 0, 0, 2, 0, 0, 0, 0, off, on Hno 0 (2^62) (2^62+100)⟩
def B2 : Part (Nat × Nat × Nat) :=
  ⟨[none, none], 2, 0, 0, [some ⟨3, 9, 100, 0, true⟩], 0, 0, 2, 0, 0, 0, 9, on Hno 9 (2^62) (2^62+100), off⟩
example : Rel Hno B1 ∧ Rel Hno B2 ∧ Linked none [B1, B2] ∧
    perA 9 B1.cin + perA 9 B2.cin = 0 ∧ perA 9 B1.cout + perA 9 B2.cout = 100 :=
  ⟨by constructor <;> decide, by constructor <;> decide, ⟨rfl, rfl, rfl⟩, by decide, by decide⟩

def wrapSide (n : Nat) : Side Opening := if n % 512 = 0 then off else on id 0 ((2^62 + 2^64 - n * 2^55) % 2^64) (2^62)
def wrapPart (n : Nat) : Part Opening :=
  ⟨[], 0, 2^50, 0, List.replicate 31 (some ⟨0, 0, 2^50, 0, false⟩), 0, 0, 2, 0, 0, 0, 0, wrapSide n, wrapSide (n + 1)⟩
/-- With carries below 2^64 instead of 2^63, 512 linked parts with no input and an injective hash pay out 2^64. -/
theorem carry_bound_needed : let l := (List.range 512).map wrapPart
    (∀ P ∈ l, RelB (2^64) id P) ∧ Linked none l ∧ (l.map fun P => perA 0 P.cin).sum = 0 ∧
    (l.map fun P => perA 0 P.cout).sum = 2^64 ∧ (l.map (·.pub)).sum = 0 := by
  refine ⟨fun P hP => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hP
  clear hP
  constructor <;> (revert n; decide +kernel)

#print axioms tx_balance
#print axioms solvency
#print axioms supply
#print axioms accept
#print axioms collision_wins
#print axioms cm_collision_wins
#print axioms ck_collision_wins
#print axioms ladder_collision_wins
#print axioms carry_bound_needed
end ValueBalance
