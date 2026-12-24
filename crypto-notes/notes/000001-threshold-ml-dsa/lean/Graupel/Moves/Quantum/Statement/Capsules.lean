import Adaptive.Tables.Statement
import Graupel.Moves.Quantum.Statement.Front
/-! # Graupel under adaptive corruption across resharing, for calls in superposition: the reductions to ML-KEM

The step on capsules takes the claims of Adaptive/Tables twice. The box draws all key pairs and one capsule for each slot at
the start. Capsule number j for an honest member s takes slot (s, j). The stores run on the box: they hold no decapsulation
key and no secret of a slot until the box shows it. On the way there, a party names the secret of a slot by its symbol. On
the way back, a party reads a private table while both ends of the slot are honest, and notes the input. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {β : Type}

/-- Key pairs come from a uniform seed. -/
structure Seeded (kem : Kem) where
  (Sd : Type) [fin : Fintype Sd] [ne : Nonempty Sd] (gen : Sd → kem.EK × kem.DK) (law : kem.keygen = (unif Sd).map gen)
attribute [instance] Seeded.fin Seeded.ne
/-- The slots of the members, for the caps n. -/
abbrev Slot (L : Line) (n : L.Place → ℕ) := (s : Seat L) × Fin (if s.2.val < L.n s.1 then n s.1 else 0)
/-- An input of the PRF on both capsules. -/
abbrev Twin (kem : Kem) := Number × Number × Digest × kem.CT × kem.CT
def Twin.input (x : Twin kem) : PrfIn kem.CT := .pair x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
variable (σ : Seeded kem) (L) (n : L.Place → ℕ)
/-- The box. A secret counts only beside its own capsule, at the place of the sender. -/
abbrev box : Adaptive.Tables.Box Key :=
  { Sd := σ.Sd, Cn := Key, EK := kem.EK, DK := kem.DK, CT := kem.CT, B := Seat L, E := Slot L n, X := Twin kem, Y := Key, ν := 1
    gen := σ.gen, enc := kem.encaps, dec := kem.decaps, dest := (·.1), may := fun pub x _ e => sentIn x.input = some (pub.2 e) }
variable {L}
/-- The private tables of the stores and of the players. -/
abbrev Beside (L : Line) (kem : Kem) := Spot L kem.CT ⊕ Oracles
abbrev Beside.Ans : Beside L kem → Type := Two Spot.Ans Oracles.Ans
/-- Programs on the box, beside the tables of the stores alone or beside both. -/
abbrev Answers := Adaptive.Tables.Box.Call.Reply (box L σ n) (Spot.Ans (L := L) (CT := kem.CT))
abbrev Boxed := Prog ((box L σ n).Call (Spot L kem.CT)) (Answers σ n)
abbrev Wider := Prog ((box L σ n).Call (Beside L kem)) (Adaptive.Tables.Box.Call.Reply (box L σ n) Beside.Ans)
def widen : (c : (box L σ n).Call (Spot L kem.CT)) → Wider σ n (Answers σ n c)
  | .hash p x => .ask (.hash p x) .ret | .open b c => .ask (.open b c) .ret | .sender e => .ask (.sender e) .ret
  | .receiver b => .ask (.receiver b) .ret | .other z => .ask (.other (.inl z)) .ret
/-- The names whose values lie in private tables at this step: hk, coin keys and dealt keys. -/
def Early : Label L kem.CT → Prop | .hk _ | .coin .. | .pair _ none .. => True | _ => False
/-- The stores, the slot of each capsule with its sender and the input of its coins, the coins of the slots that are shown,
and the inputs that were read in private under a slot. -/
structure Shell (kem : Kem) (n : L.Place → ℕ) where
  (v : Vault L kem) (used : List (Slot L n × Seat L × PrfIn kem.CT)) (coins : Slot L n → Option Key) (noted : List (Slot L n × Twin kem))
variable {σ n} (pub : (box L σ n).Public) (back : Bool) (t : Shell kem n)
def hash (p : (box L σ n).Place) (x : Twin kem) : Boxed σ n Key := (·.getD 0) <$> call (Adaptive.Tables.Box.Call.hash (fun _ => p) x)
def spot (z : Spot L kem.CT) : Boxed σ n z.Ans := call (Adaptive.Tables.Box.Call.other z)
/-- The machine that sent the capsule of the slot e, and the private table of this capsule. -/
def Shell.sender (e : Slot L n) : Seat L := ((t.used.find? (·.1 = e)).map (·.2.1)).getD e.1
def own (e : Slot L n) (x : Twin kem) : Boxed σ n Key := spot (.own (.inl (.inr (.capsule (pub.2 e) (t.sender e) e.1), x.input)))
/-- The PRF at a string, on both capsules. -/
def plain (k : Key) (x : Twin kem) : Boxed σ n Key :=
  ((t.noted.find? fun y => y.2 = x ∧ ∃ u ∈ t.coins y.1, (kem.encaps (pub.1 y.1.1) u).2 = k).map (·.1)).elim (hash (.str k) x) (own pub t · x)
/-- The means: the coins of a slot that is shown come from the box. -/
def shelled : Means L kem (Answers σ n) :=
  let m := tabled (spot (σ := σ) (n := n))
  let public' (k : Key) : (x : PrfIn kem.CT) → Boxed σ n x.Ans | .pair a b d lo hi => plain pub t k (a, b, d, lo, hi) | x => m.pub k x
  { m with pub := public', secret := fun v h k x => if Early h then match x with
      | .capsule me fresh j tid => ((t.used.find? (·.2.2 = .capsule me fresh j tid)).bind (t.coins ·.1)).elim (m.secret v h k (.capsule me fresh j tid)) pure
      | x => m.secret v h k x
    else public' k x }
/-- A party's read under the secret of the slot e, which p names. -/
def named (e : Slot L n) (p : (box L σ n).Place) (x : Twin kem) : Boxed σ n (Key × Shell kem n) :=
  if back ∧ sentIn x.input = some (pub.2 e) ∧ ((e, x) ∈ t.noted ∨ t.coins e = none ∧ ∃ y ∈ t.used, y.1 = e) then
    (·, { t with noted := (e, x) :: t.noted }) <$> own pub t e x
  else (·, t) <$> hash p x
omit t in
/-- The needs of the store of s. last is the input of the coins that it read last. -/
def needs (s : Seat L) (ek : Seat L → kem.EK) : (x : Need L kem.CT) → Shell kem n × PrfIn kem.CT → Boxed σ n (x.Ans × Shell kem n × PrfIn kem.CT)
  | .prf (.sent r k c) key (.pair a b d lo hi), (t, last) =>
      match (t.v.dest s r k).bind fun d => t.used.find? fun y => y.1.1 = d ∧ pub.2 y.1 = c with
      | some y => (fun r => (r.1, r.2, last)) <$> named pub back t y.1 (.sent y.1) (a, b, d, lo, hi)
      | none => (·, t, last) <$> plain pub t key (a, b, d, lo, hi)
  | .prf (.got c) _ (.pair a b d lo hi), (t, last) => call (Adaptive.Tables.Box.Call.open s c) >>= fun
      | .inl e => (fun r => (r.1, r.2, last)) <$> named pub back t e (.got e) (a, b, d, lo, hi)
      | .inr key => (·, t, last) <$> plain pub t key (a, b, d, lo, hi)
  | .wrap dest u, (t, last) => if h : dest ∉ t.v.fallen ∧ t.v.toward dest < if dest.2.val < L.n dest.1 then n dest.1 else 0 then
      let e : Slot L n := ⟨dest, t.v.toward dest, h.2⟩
      pure ((pub.2 e, 0), { t with v := t.v.note (.wrapped (pub.2 e) 0 s dest true), used := (e, s, last) :: t.used }, last)
    else (fun r => (r.1, { t with v := r.2 }, last)) <$> supply (shelled pub t) s ek (.wrap dest u) t.v
  | .unwrap _, y => pure (0, y)
  | .prf u k x, (t, _) => (fun r => (r.1, { t with v := r.2 }, x)) <$> supply (shelled pub t) s ek (.prf u k x) t.v
variable (F : Prims E L kem.CT)
omit t in
/-- The stores on the box. A corruption gets the machine's seed, and the coins of each used slot at one of whose ends it stands. -/
def shells : (x : Hatch L kem) → Shell kem n → Boxed σ n (x.Reply × Shell kem n)
  | .inr z, t => (·, t) <$> t.v.peek (shelled pub t) z.1 z.2
  | .inl (.key s ek x), t => (fun y => (y.1.1, { y.2.1 with v := t.v.after y.2.1.v s y.1.2 x })) <$>
      (store F s.2 x (t.v.ring s)).serve (needs pub back s ek) (t, .coinKey 0 0)
  | .inl (.fall s share), t => do
      let seed ← call (Adaptive.Tables.Box.Call.receiver s)
      let c ← t.used.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then
        (fun (u : Key) => update c y.1 (some u)) <$> call (Adaptive.Tables.Box.Call.sender y.1) else pure c) t.coins
      (fun r => ({ r.1 with dk := (σ.gen seed).2 }, { t with v := r.2, coins := c })) <$> stores F (shelled pub t) (.fall s share) t.v
  | .inl x, t => (fun r => (r.1, { t with v := r.2 })) <$> stores F (shelled pub t) x t.v
variable (S : Source)
/-- A quantum program in the interface of the game. -/
abbrev QuantumAdversary := Quantum.Attacker (Table × (Seat L → kem.EK)) (Call F S) (Replies F S) (Bytes × Sig)
variable (σ n) (P : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) β)
omit pub t in
/-- The player of the box: the adversary B with the layer P over these stores. emb gives the private oracles of P, and fin the output. -/
def player {γ : Type} (emb : (z : P.Z) → Wider σ n (P.V z)) (fin : β → Shell kem n → γ) (B : QuantumAdversary F S) :
    (box L σ n).Player (Beside.Ans (L := L) (kem := kem)) γ :=
  ⟨B.S, B.start, fun pub =>
    let low : (y : Hatch L kem ⊕ P.Z) → Shell kem n → Wider σ n (Two Hatch.Reply P.V y × Shell kem n)
      | .inl x, t => (shells pub back F x t).via (widen σ n) | .inr z, t => (·, t) <$> emb z
    Quantum.after (closed (rings L kem) >>= fun k => (P.first pub.1).serve low ⟨.first pub.1 k.2, [], fun _ => none, []⟩) fun y =>
      (B.tree y.1.1).serve (fun x (s : P.σ × Shell kem n) => (fun r => (r.1.1, r.1.2, r.2)) <$> (P.host x s.1).serve low s.2)
        (fun a s => (fun r => fin r.1 r.2) <$> (P.last a s.1).serve low s.2) (y.1.2, y.2)⟩
omit pub t P in
/-- The sum of the advantages against IND-CCA, one for each slot, on the way there or back. -/
def advSlots (B : QuantumAdversary F S) : ℝ := ∑ e, Adaptive.Tables.Box.advantage (M := box L σ n) (Env.random (laws Spot.law Oracles.dist))
  (player σ n back F S (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ())
    (fun z => call (Adaptive.Tables.Box.Call.other (Sum.inr z))) (fun _ _ => ()) B) e
end Graupel.Reshare.Moves.Steady
