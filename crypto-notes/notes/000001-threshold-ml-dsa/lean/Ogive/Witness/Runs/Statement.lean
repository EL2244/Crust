import Ogive.Witness.Statement
import Ogive.Statement.Adaptive
/-! # More honest runs

A corrupt party that follows the protocol, grids, a later stage, a list over two pools, and slots. Each coordinator gives up at the first request with no reply and at
the first test that fails. The runs have a positive chance and no more. They are on rows of the specification, and the proofs play them with zero pieces and toy samplers, so they show
the order of the steps. Slots shows the values that slots hold. No run of two pairs has a corrupt signer, a later stage or a second pool. -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Function Common
open Finset hiding image
variable {f : Form} {Γ : Setting} {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A coordinator that may give up, the forgery that it ends with, and its calls of the hashes. -/
abbrev Lead (f : Form) (Γ : Setting) (R : Q → Type) := OptionT (Moves f Γ R)
def Lead.done (p : Lead f Γ R Forgery) : Moves f Γ R Forgery := (·.getD nothing) <$> p.run
def hashes (p : Code f Γ α) : Lead f Γ R α := .lift (open' p)

/-! ## Three signers -/
section
open Three
abbrev Lead₃ (Γ : Setting) := Lead .three Γ (Move.Reply (Γ := Γ))
/-- A pool of 16 and its first block of K. It gives pid and the attempts. -/
def stock (S : Three.Seats Γ) (pk : PK) (K : ℕ) : Lead₃ Γ (Hash × List Attempt) := do
  let pid ← .mk (send (Move.pool S 16 16)); let toss ← .mk (send (Move.toss pid ⟨0, 0⟩))
  let _ ← each 3 fun p => .lift (send (Move.keep (S p) pid))
  let c ← each 3 fun p => .mk (send (Move.commit (S p) pid 0 K))
  let cm (l : Fin 3) := (c l).1; let sum (j : Fin 64) := Form.three.add fun p => (c p).2 j
  let o ← each 3 fun p => .mk (send (Move.open (S p) pid 0 K cm sum))
  let sd (p : Fin 3) := (o p).1 + ∑ l, (o l).2 p
  let _ ← each 3 fun p => .mk (send (Move.take (S p) pid 0 K sd))
  pure (pid, (← hashes (listed pk (request pid S 0 K) toss cm sum sd)).2.places)
/-- One stage. It gives the values o and the word. -/
def stage (S : Three.Seats Γ) (d₁ : Hash) (r : Fin 3 → Request Γ) : Lead₃ Γ ((Fin 3 → Counts Γ) × Word) := do
  let x ← each 3 fun p => .mk (send (Move.score (S p) d₁ (r p)))
  let told (g : Fin 3) := (x g).1 - (x (g + 1)).2.1
  pure (told, ∑ p, Front.share p told (x p).2.2)
/-- Two pools with a block of K each, and one list that takes their attempts in turn and names the first pool. The first stage covers s places, each with a pick,
and must have no pass. The second covers the others, and its first pass must be at its place n, on an attempt of the second pool. After Release the coordinator
reclaims the later places and lists them again under the second pool. The pieces of the key, the masks and the pieces of kits that it names are zero. -/
def stages (S : Three.Seats Γ) (K s n : ℕ) : Three.Adversary Γ := fun a => Lead.done do
  let t ← .mk (send (Move.deal 0))
  let (pid, l₀) ← stock S (.of a t) K; let (pid', l₁) ← stock S (.of a t) K
  let l := (l₀.zip l₁).flatMap fun x => [x.1, x.2]
  let r : Ask .three Γ := { request pid S 0 0 with places := l.map fun x => (x.pid, x.j) }
  let (mu, d₁) ← hashes (Front.naming (.of a t) r l)
  let h ← each 3 fun p => .mk (send (Move.list (S p) r))
  let coin := ∑ p, h p
  let (told, word) ← stage S d₁ fun _ => .first s 0 coin
  test (word = 0 ∧ (← hashes (picks a.2 t d₁ ⟨pid, mu, l, ()⟩ coin 0 s)).length = s)
  let later (p : Fin 3) : Request Γ := .later (2 * K - s) s (told (p + 1))
  let (told, word) ← stage S d₁ later
  let y ← need (← hashes (picks a.2 t d₁ ⟨pid, mu, l, ()⟩ coin s (2 * K - s)))[n]?
  test (((List.finRange 64).find? (word · = 1)).map (·.val) = some n ∧ y.2.1.pid = pid' ∧ pid' ≠ pid)
  let z ← each 3 fun p => .mk (send (Move.release (S p) d₁ (n + 1) (told (p + 1))))
  let sealed (p : Fin 3) := ∑ l, (z l).2 p
  let m ← each 3 fun p => hashes do
    let pb ← H (.asked (← H (.asked (← H (.asked d₁ (.first s 0 coin))) (later p))) (.release (n + 1) (told (p + 1))))
    pure ((z p).1 - (← H (.mask pb (S p) (sealed p))))
  let _ ← each 3 fun p => .mk (send (Move.reclaim (S p) d₁ (sealed p)))
  let _ ← each 3 fun p => .mk (send (Move.list (S p) { r with pid := pid', places := r.places.drop (y.1 + 1), msg := [0] }))
  hashes (signature a.2 t [] d₁ coin y (Form.three.add m))

/-- Runs a program with its calls answered by h, which keeps a state and may give up. -/
def within (h : (x : Q') → σ → Lead f Γ R (R' x × σ)) : Prog Q' R' α → σ → Lead f Γ R α
  | .ret a, _ => pure a
  | .draw p k, s => do within h (k (← .lift (sample p))) s
  | .ask x k, s => do let r ← h x s; within h (k r.1) r.2
/-- A call by code of u. The coordinator gives up at a keyed call that the game refuses. -/
def known : (z : Ora f Γ) → Unit → Lead f Γ R (z.Ans × Unit)
  | .inl y, _ => (·, ()) <$> hashes (fips y) | .inr (.inl x), _ => (·, ()) <$> hashes (H x)
  | .inr (.inr x), _ => (·, ()) <$> .mk (call (R := Two Ora.Reply R) (.inl (.inr (.inr x))))
/-- What u holds of the key, the pools in the making, and the keeper of u. -/
structure Held (Γ : Setting) where (key : Option (Γ.Party → Pair)) (making : Hash → Option (Making Γ)) (keeper : Three.Keeper Γ)
/-- A request for u runs here, as the step of the game on what u holds. All else goes to the game. -/
def act (a : Rho × Mat) : (x : Ora .three Γ ⊕ Move Γ) → Held Γ → Lead₃ Γ (Reply Γ x × Held Γ)
  | .inl z, k => (·, k) <$> .lift (call (R := Reply Γ) (.inl z))
  | .inr (.deal rest), k => (fun t => (some t, { k with key := some (update rest Γ.u (Ogive.Adaptive.standIn t)) })) <$> .mk (send (Move.deal rest))
  | .inr (.pool S J J'), k => (fun pid => (some pid, { k with making := update k.making pid (some ⟨S, J, J', none⟩) })) <$> .mk (send (Move.pool S J J'))
  | .inr (.toss pid x), k => (fun toss => (some toss, { k with making := update k.making pid ((k.making pid).map ({ · with tossed := some (toss, x) })) })) <$>
      .mk (send (Move.toss pid x))
  | .inr (.keep i pid), k =>
    if i = Γ.u then pure ((), { k with keeper := Adaptive.keep Γ.u pid k.keeper (k.making pid) }) else (·, k) <$> .lift (send (Move.keep i pid))
  | .inr m, k => if Adaptive.party m = Γ.u then (fun r => (r.1, { k with keeper := r.2.1 })) <$> within known (Adaptive.alone a k.key k.keeper m) ()
    else (·, k) <$> .lift (send m)
/-- The coordinator 𝒜, which also plays u. -/
def beside (𝒜 : Three.Adversary Γ) : Three.Adversary Γ := fun a => Lead.done (within (act a) (𝒜 a) ⟨none, fun _ => none, .empty⟩)
end

/-! ## Two pairs with slots -/
section
open Pairs
/-- The decoder of pack20. -/
def unpack20 (b : Slot) : Resp := fun i => ((∑ e : Fin 20, (b ⟨20 * i + e, by omega⟩).val * 2 ^ e.val : ℕ) : ZMod p')
/-- A pool, a block of K, one list with w slots and the one Answer. The coordinator opens the bodies of the places in turn and counts the passes of each pair. A pair must miss at
each place before n, both pairs must pass at n, and one of them must have passed before. It reads the parts from the slots and sends no Call. -/
def slotted (S : Pairs.Seats true Γ) (K w n : ℕ) : Pairs.Adversary true Γ := fun a => Lead.done do
  let t ← .mk (send (Move.deal 0))
  let fresh ← each 4 fun p => .mk (send (Move.toss (S p) S K))
  let _ ← each 4 fun p => .lift (send (Move.keep (slots := true) (Γ := Γ) p fresh))
  let pid ← hashes (H (.pool S K fresh))
  let c ← each 4 fun p => .mk (send (Move.commit (S p) pid 0 K))
  let cm (l : Fin 4) := (c l).1; let sum (j : Fin 64) := (Form.pairs true).add fun p => (c p).2.1 j
  let link (p : Fin 4) := (c (mateOf p)).2.2
  let o ← each 4 fun p => .mk (send (Move.open (S p) pid 0 K cm sum (link p)))
  let sd (p : Fin 4) := (o p).1 + ∑ l, (o l).2 p
  let _ ← each 4 fun p => .mk (send (Move.take (S p) pid 0 K sd))
  let r := request pid S w K
  let (d₁, l) ← hashes (listed (.of a t) r pid cm sum sd)
  let h ← each 4 fun p => .mk (send (Move.list (S p) r))
  let coin (g : Fin 2) := ∑ p, if groupOf p = g then (h p).1 else (h p).2
  let x ← each 4 fun p => .mk (send (Move.flags (S p) d₁ 0 K (some coin)))
  let first ← each 4 fun p => need (x p).1
  let d ← hashes (H (.opened d₁ coin))
  let y ← need (← hashes (picks a.2 t d₁ l coin 0 K))[n]?
  let two (g : Fin 2) (v : Fin 4 → Key) := (v (seat g 0), v (seat g 1))
  let ch ← each 2 fun g => hashes (H (.begin d (S.group g) (two g fun p => (first p).1) (two (g + 1) fun p => (first p).2)))
  let opened (ch : Fin 2 → Hash) (m : Fin 64) := each 4 fun p => hashes do
    let pad ← H (.body (ch (groupOf p)) (S p) (link p)); pure ((x p).2.1 m + pad.1, (x p).2.2.1 m + pad.2)
  let (ch, used) ← ((List.finRange 64).take n).foldlM (fun (y : (Fin 2 → Hash) × (Fin 2 → ℕ)) m => do
    let b ← opened y.1 m
    let flag (g : Fin 2) : Bool := (b (seat g 0)).1 = 1
    test ((∀ g, (b (seat g 0)).1 = (b (seat g 1)).1) ∧ ∃ g, ¬ flag g)
    let ch ← each 2 fun g => hashes (H (.chain (y.1 g) (flag g) (if flag g then two (g + 1) fun p => (b p).2 else 0)))
    pure (ch, fun g => y.2 g + (flag g).toNat)) (ch, 0)
  let b ← opened ch (Fin.ofNat 64 n)
  test (y.1 = n ∧ (∀ p, (b p).1 = 1) ∧ (∀ g, used g < w) ∧ ∃ g, 0 < used g)
  let z ← each 4 fun p => let g := groupOf p; hashes do
    let cover ← H (.slot (ch g) (← H (.shows (ch g) (two (g + 1) fun l => (b l).2))) (S p) (link p))
    pure (unpack20 ((x p).2.2.2 (Fin.ofNat 8 (used g)) + cover))
  hashes (signature a.2 t [] d₁ coin y ((Form.pairs true).add z))
end

/-! ## The claims -/
/-- The setting has the row n of the specification. -/
def OnRow (Γ : Setting) (n : ℕ) : Prop := rows[n - 1]? = some Γ.ρ
/-- Each image of a nonce is the last point of the grid at all places, so the sums of values wrap. -/
def AtLast (Γ : Setting) : Prop := ∀ A x, ∃ y ∈ Γ.D.nonce A x, Γ.ρ.OnGrid (image A y) ∧ Γ.ρ.value (image A y) = -1
/-- **A corrupt signer, on a grid.** At N = 3 on row 7, where L = 32, with u at each place. -/
def Corrupt : Prop := ∀ p : Fin 3, ∃ (Γ : Setting) (S : Three.Seats Γ), Γ.N = 3 ∧ OnRow Γ 7 ∧ Γ.ρ.L = 32 ∧ AtLast Γ ∧ S p = Γ.u ∧
  0 < (Three.game Signed).chance (beside (stages S 3 2 1))
/-- The control. A coordinator that first computes the salt of another party gives up, and wins no run. -/
def Refused : Prop := ∀ (Γ : Setting) (i : Γ.Party) pid a K new (𝒜 : Three.Adversary Γ), i ≠ Γ.u →
  (Three.game new).chance (fun x => Lead.done do let _ ← within known (sdOf i pid a K) (); .lift (𝒜 x)) = 0
/-- **Two stages on a list over two pools.** Three honest signers at N = 4 on row 2, which has cells. -/
def Later : Prop := ∃ (Γ : Setting) (S : Three.Seats Γ), Γ.N = 4 ∧ OnRow Γ 2 ∧ (∀ p, S p ≠ Γ.u) ∧ 0 < (Three.game Signed).chance (stages S 3 2 1)
/-- **Slots.** Two honest pairs on row 15, where L = 22, sign on the second of three places with two slots. -/
def Slotted : Prop := ∃ (Γ : Setting) (S : Pairs.Seats true Γ), OnRow Γ 15 ∧ Γ.ρ.L = 22 ∧ AtLast Γ ∧ (∀ p, S p ≠ Γ.u) ∧
  0 < (Pairs.game Signed).chance (slotted S 3 2 1)
/-- **What slots hold,** at each table. Let the place y follow the places l₁ in the Answer of a party, let its pair pass at k < w of these, and pass at y with the
response z. Then slot k less its cover decodes to the part of z. The cover reads the chain value after l₁ and the keys of the other pair for a pass at y. -/
def Slots : Prop := ∀ (Γ : Setting) g pid (S : Pairs.Seats true Γ) p x w how l₁ y l₂ out c z,
  let k := l₁.countP fun y => (Hop.eval g (how y)).1
  let ch := (Hop.eval g (Pairs.bodies pid S p x w how l₁ 0 0 out c)).2.ch
  let cover := Hop.eval g (do H (.slot ch (← H (.shows ch (← Pairs.keys pid S (Pairs.groupOf p) c.d y.1 true))) (S p) x))
  k < w → w ≤ 8 → Hop.eval g (how y) = (true, z) →
    unpack20 ((Hop.eval g (Pairs.bodies pid S p x w how (l₁ ++ y :: l₂) 0 0 out c)).1.2.2 (Fin.ofNat 8 k) + cover) = Pairs.partOf p z
end Ogive.Witness.Runs
