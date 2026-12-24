import Glaze.Game.Quantum.Proof.Pool.TiedDefs
/-! # The relation between world six and the layered game around the clerk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}

/-- The common tables. -/
def Fix (V : Z → Type) (Γ : Setting) := (x : (((Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) ⊕ Extra Γ) ⊕ Hybrid.Point Γ) → Full V x
namespace Fix
variable (g : Fix V Γ)
def floor (x : (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) : Ground V x := g (.inl (.inl x))
def extra (x : Extra Γ) : x.Ans := g (.inl (.inr x))
def tab (x : Hybrid.Point Γ) : Dig := g (.inr x)
def hash (y : Bytes) : Out := g.floor (.inl (.inl y))
def mine (z : Ora₂ Γ) : z.Ans := g.floor (.inr (.inr (.inl (.inr z))))
def salt (h : Label Γ) : B32 := g.extra (.salt h)
/-- The hash of the key. -/
def tr (k : Public) : Bytes := take 64 (g.hash k.pk.encode)
def host : Host _ (Full (Γ := Γ) V) Unit := (Env.fixed g).answer
end Fix
variable (g : Fix V Γ) (C : Finset (Party Γ.ρ)) (K : Party Γ.ρ → Party Γ.ρ → B32) (k : Public)

/-! ## Coins -/
/-- What an honest member gains by the difference of its pads with cheaters. -/
def surplus (id : B32) (S : Finset (Party Γ.ρ)) (size : ℕ) (a : Party Γ.ρ) (n : ℕ) : Coin :=
  if n < size ∧ a ∈ S \ C then signed S a fun l => if l ∈ S ∩ C then
    g.mine (.pads (pairKey K l a) id (min a l) (max a l) n) - g.extra (.pub (.pads (pairKey K l a) id (min a l) (max a l) n)) else 0 else 0
/-- The coins of the layered game. -/
def moved (id : B32) (p : Coins Γ) : Coins Γ := let δ := surplus g C K id p.set (p.blocks * Γ.ρ.K); { p with
  named n l := if n < p.blocks * Γ.ρ.K then p.named n l + (if l = p.last then -∑ a ∈ p.set \ C, δ a n else δ l n) else p.named n l
  shares := p.shares.map fun u n l => u n l + δ l n }
/-- The number of attempts of a pool. -/
def sizeOf' (co : CoinSt Γ) (id : B32) : Option ℕ := (co.coins id).map (·.blocks * Γ.ρ.K)

/-! ## Commitments -/
def shiftOf (c : Clerk Γ) (h : Label Γ) : Ext := if h.1 = 2 then (c.chair h.2.2 h.2.1).elim 0 (·.shift) else 0
def linePart (kind : Fin 3) (x : Line) : Dig := if kind = 0 then x.2.1 else x.2.2
/-- Party `i` accepted a list that holds `cm` under the label. -/
def Owner (c : Clerk Γ) (i : Party Γ.ρ) (h : Label Γ) (cm : Dig) : Prop :=
  ∃ q, c.chair i h.2.1 = some q ∧ 2 ≤ q.step ∧ cm = linePart h.1 (q.lines h.2.2)
/-- The lists on commitments, with the committed values, the listed commitments and the makers of stand-ins. -/
structure Marks (own : Party Γ.ρ → Label Γ → Dig → Prop) (c : Clerk Γ) (value : Label Γ → Ext) (listed : Set (Label Γ × Dig)) : Prop where
  made : ∀ h v, c.made h = some v → h.2.2 ∉ C ∧ v = g.tab (h, value h - shiftOf c h, g.salt h) ∧ (h.1 ≠ 2 → value h = 0) ∧
    ∃ q, c.chair h.2.2 h.2.1 = some q ∧ (h.1 = 2 → 5 ≤ q.step)
  opened : ∀ h y, c.opened h = some y → c.made h = some y.2.2 ∧ y.1 = g.salt h ∧ y.2.1 = value h
  found : ∀ h cm, c.found (h, cm) ≠ none → (h, cm) ∈ listed ∧ c.made h ≠ some cm
  stands : ∀ h cm, h.1 ≠ 2 → (c.stand (h, cm) = none ↔ c.found (h, cm) = none)
  stand : ∀ h cm y, c.stand (h, cm) = some y → h.1 ≠ 2 ∧ y.2 = g.tab (h, 0, y.1) ∧ (c.opened h).elim (∀ j, j ≠ 0 → y.1 j = 0) (·.1 ≠ y.1) ∧
    ∃ i, y.1 0 = Fin.ofNat _ i.val ∧ own i h cm
/-- A listed commitment whose secret is known. -/
def Known (c : Clerk Γ) (h : Label Γ) (cm : Dig) (x : B32) : Prop := c.secret h cm = some x ∧ (c.made h = some cm ∨ c.stand (h, cm) ≠ none)
/-- The inputs of seeds, in the terms of the layered game. -/
def tossIn (c : Clerk Γ) (id : B32) (L : Party Γ.ρ → Option (Dig × Dig × B32)) : Party Γ.ρ → Option (Dig × Dig × B32) :=
  fun l => (L l).map fun y => (y.1, c.standing (0, id, l) y.2.1 y.2.2)
def checkIn (c : Clerk Γ) (id : B32) (L : Party Γ.ρ → Option (Dig × B32)) : Party Γ.ρ → Option (Dig × B32) :=
  fun l => (L l).map fun y => c.standing (1, id, l) y.1 y.2
/-- The written points, and the table of tosses of the layered game. -/
structure Pages (c : Clerk Γ) (co : CoinSt Γ) (T : Tab (Ora₂.Ans (Γ := Γ))) : Prop where
  under : ∀ z, seedOf z ≠ none → T z = c.written z
  pads : ∀ key id a b n, c.written (.pads key id a b n) = none
  checkPad : ∀ key id v a b, c.written (.checkPad key id v a b) = none
  toss : ∀ tr id L sd, c.written (.toss tr id L) = some sd → (∀ l y, L l = some y → Known c (0, id, l) y.2.1 y.2.2) ∧
    T (.toss tr id (tossIn c id L)) = some sd ∧ c.written (.link sd) ≠ none ∧
      ∃ m, sizeOf' co id = some m ∧ ∀ l, L l ≠ none → ∀ n < m, c.written (.tossOut sd l n) ≠ none
  tossed : ∀ tr id L', T (.toss tr id L') ≠ none → ∃ L, c.written (.toss tr id L) ≠ none ∧ L' = tossIn c id L
  check : ∀ id sd L sd', c.written (.checkSeed id sd L) = some sd' → (∀ l y, L l = some y → Known c (1, id, l) y.1 y.2) ∧
    T (.checkSeed id sd (checkIn c id L)) = some sd' ∧ ∃ m, sizeOf' co id = some m ∧ ∀ n < m, c.written (.weights sd' n) ≠ none
  checked : ∀ id sd L', T (.checkSeed id sd L') ≠ none → ∃ L, c.written (.checkSeed id sd L) ≠ none ∧ L' = checkIn c id L

/-! ## Seats -/
/-- The value that was measured behind a commitment to a check share. -/
def foundValue (c : Clerk Γ) (id : B32) (l : Party Γ.ρ) (cm : Dig) : Ext := (c.found ((2, id, l), cm)).join.elim 0 (·.1)
/-- The chair is the public part of the left seat. -/
structure Faces (q : Chair Γ) (p p' : Seat Γ) : Prop where
  (set : q.set = p.set) (size : q.size = p.size) (step : q.step = min p.step 7) (own : q.own = p.own) (lines : q.lines = p.lines)
  (seed : q.seed = p.seed) (links : q.links = p.links) (commits : q.commits = p.commits)
  (share : 5 ≤ p.step → p'.share = p.share - q.shift) (plain : p.set ∩ C = ∅ → q.shift = 0)
/-- The seats of party `i` in the pool `id` on both sides. -/
structure Sits (c : Clerk Γ) (value : Label Γ → Ext) (co : CoinSt Γ) (i : Party Γ.ρ) (id : B32) (p p' : Seat Γ) : Prop where
  honest : i ∉ C
  (set : p'.set = p.set) (size : p'.size = p.size) (step : p'.step = p.step) (own : p'.own = p.own) (seed : p'.seed = p.seed) (lam : p'.lam = p.lam)
  (links : p'.links = p.links) (trip : p'.trip = p.trip) (entries : p'.entries = p.entries) (commit : p'.commit = p.commit)
  root : ∀ l, (p'.lines l).1 = (p.lines l).1
  coins : ∃ q, co.coins id = some q ∧ q.set = p.set ∧ p.size = q.blocks * Γ.ρ.K ∧ i ∈ q.taken ∧ i ∈ p.set ∧ q.shares ≠ none
  known : ∀ n, p.known n = p'.known n + surplus g C K id p.set p.size i n
  free : p.step < 3 → co.lam (id, i) = none
  empty : p.step = 0 → c.chair i id = none
  chair : 1 ≤ p.step → ∃ q, c.chair i id = some q ∧ Faces C q p p'
  first : 1 ≤ p.step → c.made (0, id, i) = some p.own.2.1 ∧ c.made (1, id, i) = some p.own.2.2
  fifth : 5 ≤ p.step → c.made (2, id, i) = some p.commit ∧ value (2, id, i) = p.share
  lines : 2 ≤ p.step → ∀ l ∈ p.set, ∀ kind : Fin 3, kind ≠ 2 →
    (c.made (kind, id, l) = some (linePart kind (p.lines l)) ∨ c.stand ((kind, id, l), linePart kind (p.lines l)) ≠ none) ∧
      linePart kind (p'.lines l) = (c.standing (kind, id, l) (linePart kind (p.lines l)) 0).1
  seeded : 3 ≤ p.step → ∀ l ∈ p.set, ∀ n < p.size, c.written (.tossOut p.seed l n) ≠ none
  commits : p.step = 6 → ∀ q, c.chair i id = some q → (∀ l ∈ p.set, if c.made (2, id, l) = some (p.commits l) then p'.commits l = p.commits l else
      c.found ((2, id, l), p.commits l) ≠ none ∧ p'.commits l = g.tab ((2, id, l), q.stand l)) ∧
    ∑ l ∈ p.set, (if c.made (2, id, l) = some (p.commits l) then -shiftOf c (2, id, l) else (q.stand l).1 - foundValue c id l (p.commits l)) = 0
/-- The seed of a list is written once its secrets are known. -/
def Tossed (c : Clerk Γ) (id : B32) (p : Seat Γ) : Prop := 2 ≤ p.step → ∀ x, c.secrets 0 id p.set (fun l => (p.lines l).2.1) = some x →
  c.written (.toss (g.tr k) id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, x l))) ≠ none
def Checked (c : Clerk Γ) (id : B32) (p : Seat Γ) : Prop := 4 ≤ p.step → ∀ x, c.secrets 1 id p.set (fun l => (p.lines l).2.2) = some x →
  ∃ sd, c.written (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, x l))) = some sd ∧
    c.written (.view p.seed sd ((List.range p.size).map p.links)) ≠ none
/-- The relation below the caller, but for the seeds of complete lists. The makers of stand-ins are `own`. -/
structure Base (own : Party Γ.ρ → Label Γ → Dig → Prop) (s : Under Γ) (c : Clerk Γ) (t : Over Γ) : Prop where
  (board : t.1.board = s.1.board) (joins : t.1.joins = s.1.joins) (tr : s.1.tr.getD (g.tr k) = g.tr k) (tr' : t.1.tr.getD (g.tr k) = g.tr k)
  seats : ∀ i id, s.1.seats i id = none ∧ t.1.seats i id = none ∧ c.chair i id = none ∧ s.2.1.lam (id, i) = none ∨
    ∃ p p', s.1.seats i id = some p ∧ t.1.seats i id = some p' ∧ Sits g C K c s.2.2.value s.2.1 i id p p'
  (coins : ∀ id, t.2.1.coins id = (s.2.1.coins id).map (moved g C K id)) (lam : t.2.1.lam = s.2.1.lam)
  fit : ∀ id q, s.2.1.coins id = some q → q.last ∈ q.set ∧ q.last ∉ C ∧ q.blocks * Γ.ρ.K < 2 ^ 16
  (lists : c.toLists = s.2.2.toLists) (keys : s.2.2.K = K) (key : c.key = k) (pair : ∀ l ∈ C, ∀ i, c.pair l i = pairKey K l i)
  (marks : Marks g C own c s.2.2.value s.2.2.listed) (pages : Pages c s.2.1 t.2.2)
/-- **The relation below the caller.** -/
structure Core (s : Under Γ) (c : Clerk Γ) (t : Over Γ) : Prop extends Base g C K k (Owner c) s c t where
  tossed : ∀ i id p, s.1.seats i id = some p → Tossed g k c id p
  checked : ∀ i id p, s.1.seats i id = some p → Checked c id p
/-- The ledgers fit the seats, and the clerk knows each proved block. -/
def Owed (o : Party Γ.ρ → Hybrid.Own Γ) (seats : Party Γ.ρ → B32 → Option (Seat Γ)) (c : Clerk Γ) : Prop :=
  ∀ i id P, (o i).1.pools id = some P → ∃ p, seats i id = some p ∧ p.set = P.set ∧ p.size = P.blocks * Γ.ρ.K ∧ 1 ≤ p.step ∧ (p.step = 7 → P.tag ≠ none) ∧
    (∀ b, P.stage b ≠ .fresh → b < P.blocks) ∧ ∀ b ct n x os, P.stage b = .proved ct n x os → c.block (id, b, i) = some (ct, number b n)
def joinsOf (w : Log (scheme₂ Γ)) : List (B32 × ℕ) := w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none
def answersOf (w : Log (scheme₂ Γ)) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.answer id b _)) (.inner (.response _)) _ => some (id, b) | _ => none
/-- The logs agree on all that the rules and the verdict read. -/
structure Agree (w w' : Log (scheme₂ Γ)) : Prop where
  (pub : w'.pub = w.pub) (started : w'.Started = w.Started) (corrupt : w'.Corrupt = w.Corrupt) (noted : w'.Noted = w.Noted)
  (joins : joinsOf w' = joinsOf w) (answers : answersOf w' = answersOf w)
abbrev Room (Γ : Setting) := (Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) × Under Γ
/-- **The relation between the two games.** -/
structure Knit (w : Room Γ) (c : Clerk Γ) (s : Hall Γ) : Prop where
  (log : Agree w.1.1 s.1.1) (own : s.1.2 = w.1.2) (owed : Owed w.1.2 w.2.1.seats c) (core : Core g C K k w.2 c s.2)

/-! ## Hosts -/
variable (D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ) (Qa Qs Qr : ℕ)
/-- The database beside the tables. -/
def deskL := joint D g.host
def lowL (σ : Ext) := under (under (deskL g D) ((kit₂ C).serve C σ)) (coinLayer (R := Rest.Ans) C false)
def topL := under (deskL g D) ((kit₂ C).middle C Qa Qr)
def lowR := under (under g.host (lowest C K)) (coinLayer (R := Rest.Ans) C false)
def topR := under g.host (storey C Qa Qr K)
/-- The database beside the game below the clerk. -/
def deskR := joint D (under g.host (hall C Qa Qs Qr K k))
/-- A coupling that ends in `Post`, or with a flag up on the left. -/
def Until (Bad : α → Prop) (Post : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled (fun a b => Bad a ∨ Post a b) 1 0 p q
/-- The move `x` keeps the relation. -/
def Stepped (x : Move (scheme₂ Γ)) : Prop := ∀ w c s d, Knit g C K k w c s →
  Until (·.2.1.2.2.bad) (fun r r' => r.1.1 = r'.1.1 ∧ r.2.2.1 = r'.2.1 ∧ Knit g C K k (r.1.2, r.2.1) r'.1.2 r'.2.2.1)
    (lawWith (topL g C D Qa Qr) (calling C Qa Qs Qr k x w.1) (w.2, d, ())) (lawWith (deskR g C K k D Qa Qs Qr) (clerking C (.inl x) c) (d, s, ()))
/-- A claim on the moves that `P` marks. -/
def Moves (P : ∀ Γ : Setting, Move (scheme₂ Γ) → Prop) : Prop := ∀ (Γ : Setting) (Z τ : Type) (V : Z → Type) (g : Fix V Γ) C K k
  (D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ) Qa Qs Qr x, Γ.ρ.N ≤ 256 → D.Swaps → P Γ x → Stepped g C K k D Qa Qs Qr x
end Glaze.Game.Quantum.Pool
