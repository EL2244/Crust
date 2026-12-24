import Refine.MoulinSealedBound.AdaptiveMoves.Statement
/-! # A fall that shows the translated state of the code

The game is that of `AdaptiveMoves/Statement`, with the same machines, moves, set-up and goals. Here the reply to a fall also holds the state that the translated code and its hand-written caller keep at the machine: the approvals, the stored
shares with their pair keys, and each key run, batch and phase that has not ended, as the translated types hold it.

*What this state lacks.* It is not a read of a real machine. Runs and phases that have ended hold nothing. In the translation a wipe leaves an empty vector, and growth moves no value. Bytes that the code frees or overwrites, the stack, registers,
the hashing inside ML-KEM and a fall inside a call are absent. So is all that the module host of the crate keeps: the key of its tagged store, marks, old names, approvals of moves and key files. So are the fresh bytes from which the
specification derives seed and hedge, which proofs/resets-moulin-majority.md calls first bytes and the game of its Theorem E shows at a fall.

*Claims with no premise on a count.* `Determined`: the state is the code run again on the store of the set-up and the calls that the machine took. `SomeCount` and `SomeCountOnce`: some program forms this state with a bounded number of calls of
the hashes. Their proof serves each function that reaches the tables through the models of hashes alone, so no change of the Rust code over these models can make them false. `Transfer`: in each setting that suits the code and under each cap on
steps, a win in this game is a win on bytes, around one such program. The program is not written and its calls are not counted, so this gives no bound, and it tests nothing of the added state.

*The premise* `Replays` says that a program forms this state from the seed, the hedge, the public keys and the calls that the machine took, with at most c calls of H, ExpandA, the hash of the tie weights, Hash, XOF and PRF for each of these calls.
Under it a fall costs c more classical calls for each step (`Passes`). `FromOnce` reduces it to a count for one call. `NeedsCalls` shows that it fails at c = 0.

*The four bounds are conditional and are not listed among the top theorems.* They are the bounds of `AdaptiveMoves/Statement` with n + c M calls in the place of n, or h + c M in the place of h. No claim shows the premise at a count where they have content.
- The program of `SomeCount` reads each input that a slice of bytes can name. Its c lies far above 2^258, where the premise on calls fails for each attacker with a step. At 2^59 steps it fails from about c = 2^199 on (by hand).
- The program is free. The premise fixes it only on stores of the set-up and on calls that return. Its work is not counted, and it runs inside all solvers. So the bounds mean something only for the rerun of the code, which is not written.
- The step from the other four bounds to these reads no code, so a change of the code can only void the premise.

*The count, by reading and by runs.* The translated code takes the models of hashes as plain functions, and no lemma counts their uses. The premise holds at each table, so c must cover the worst one. Each loop that reaches a hash runs over a range or a list
(by scripts, which follow calls through traits by name alone). One loop hashes until a test passes: the pick of an offset tries up to 16 offsets, which are at most 2^10 hashes at 32 attempts. The hand-written caller of an old party looks for the new
committee among the hashes of all committees, outside the translated code, and nothing but M + n ≤ 2^59 caps their number. So one call needs c' plus the number of committees. In runs of the crate (tests/laws.rs, runs/replays.txt) a call makes at most 1,792 hashes, at committees up to 128 and 32 attempts. A hash reads at most two points. With the worst picks and the 30 hashes by which the caller expands a key, this puts c' below 2^13. The runs do not reach all tables and replies, so the count is tested and not proved.

*Figures, by hand,* at 2^59 steps among 256 or 2^15 machines, with indexed tables and before any call of the attacker. Each replayed call passes the relay at up to 2^40.3 steps. Up to c = 2^20 the sums over 2^23 keys stay within 0.1 bit of 2^-33.7
at 181.0 bits and 2^-17.0 at 164.3 bits. At c = 2^30 the 2^89 calls cost up to 2^129.3 steps, above the 2^124.1 of the solver, and the sums are 2^-28.5 and 2^-11.8. They are void from c = 2^58.6 and c = 2^41.9. All other
limits and terms are those of `AdaptiveMoves/Statement`. `Whole/Witness` shows that this game can be won, where a call that does not return counts as a win (in the proof each call returns). No witness uses the added state, and no claim names circuits for it. -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes)
open Refine.Moulin (Tables Rest upper Point)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk Spread)
open scoped ENNReal
variable {G : Setup} {α : Type} (T : Site)

/-- The replies of the game, where a fall also shows the translated state of the code. -/
abbrev Reply : Call G → Type
  | .ora z => z.Ans | .fn f => f.Ans | .spare x => Two Spot.Ans More.Ans x | .key _ => Bytes | .step .. => Option (Said G)
  | .fall _ => Option (((Store G × Desk G) × List (Bytes × KeyInfo × Vals)) × Bench G)
abbrev Adversary (G : Setup) (α : Type) := Unit → Prog (Call G) Reply α
variable (X : Tables)
def move : (x : Call G) → World X.K G → Spare G (Reply x × World X.K G)
  | .fall i, w => (fun y => (y.1.map (·, w.bench i), y.2)) <$> World.move T X (.fall i) w
  | .ora z, w => World.move T X (.ora z) w
  | .fn f, w => World.move T X (.fn f) w
  | .spare x, w => World.move T X (.spare x) w
  | .key j, w => World.move T X (.key j) w
  | .step i run x, w => World.move T X (.step i run x) w
/-- A call does not return, or the goal is reached. -/
def play (win : Goal (layered (gear X.K G)) α) (A : Adversary G α) : Spare G Prop := do
  let y ← (onBytes T X.K G).setup.via (reading X)
  let (a, w) ← (A ()).serve (move T X) { log := ⟨y.1, []⟩, pk := y.2.2, store := fun i => (y.2.1 i).1 }
  pure (w.broke ∨ (← ((win a w.read).via (T.oracle (fun _ => []) fun _ => [])).via (reading X)))
/-- The chance of this, over the tables and the spare tables. -/
def chance (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (gear K G)) α) (A : Adversary G α) : ℝ :=
  upper fun d => lazy (laws Spot.law More.law) (play T (tablesOf K r d) win A) (fun _ => none) True

/-! ## The premise, and the code that uses it -/
/-- The code of machine i again, from the store s on the calls l, newest first. -/
def again (i : Party G) (s : Store G) : List (Given G) → Option (Bench G)
  | [] => some {}
  | x :: l => (again i s l).bind fun d => (coded T X i s d x).map (·.2)
/-- Programs over H, ExpandA, the hash of the tie weights, Hash, XOF and PRF that form the state of a machine from its first store and its calls. -/
abbrev Redo (G : Setup) := Party G → Store G → List (Given G) → Prog Point Point.Ans (Bench G)
/-- The program draws nothing and makes at most c calls for each call of the machine. At each table it gives the state of the code, from each store that the set-up can give and on short calls that all return. -/
def Replays (K : MoulinMajority.Kem) (r : Rest) (redo : Redo G) (c : ℕ) : Prop := (∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) ∧
  ∀ d i spare hedge seeds l b, let s : Store G := ((spare, hedge), { seed := seeds i, pk := publicKeys (gear K G) seeds })
    (∀ x ∈ l, Short x) → again T (tablesOf K r d) i s l = some b → fixed d (redo i s l) = .pure b
/-- Programs over the same calls that form the state after one more call from the state before it. -/
abbrev Once (G : Setup) := Party G → Store G → Bench G → Given G → Prog Point Point.Ans (Bench G)
/-- One such program for each call that the machine took, oldest first. -/
def fold (one : Once G) : Redo G
  | _, _, [] => pure {}
  | i, s, x :: l => fold one i s l >>= fun b => one i s b x
/-- The premise for one call. The program draws nothing and makes at most c calls. At each table it gives the state after a short call that returns, from each state that such calls reach. -/
def ReplaysOnce (K : MoulinMajority.Kem) (r : Rest) (one : Once G) (c : ℕ) : Prop := (∀ i s b x, Law.Plain (fun _ => true) (one i s b x) c) ∧
  ∀ d i spare hedge seeds l b x y, let s : Store G := ((spare, hedge), { seed := seeds i, pk := publicKeys (gear K G) seeds })
    (∀ x ∈ l, Short x) → Short x → again T (tablesOf K r d) i s l = some b → coded T (tablesOf K r d) i s b x = some y → fixed d (one i s b x) = .pure y.2
def asked : (z : Point) → Prog (Call G) Call.Reply z.Ans | .inl z => .ask (.ora z) .ret | .inr f => .ask (.fn f) .ret
/-- The code keeps the first M calls that machines take. At a fall it forms the state of the code from the store that is shown, less its ciphertexts. All calls pass on. -/
def replay (redo : Redo G) (M : ℕ) (α : Type) : Quantum.Code Unit (Reply (G := G)) α Unit (Call.Reply (G := G)) α where
  σ := (Party G → List (Given G)) × ℕ
  first _ := pure ((), fun _ => [], M)
  host
    | .ora z, s => .ask (.ora z) fun y => .ret (y, s)
    | .fn f, s => .ask (.fn f) fun y => .ret (y, s)
    | .spare x, s => .ask (.spare x) fun y => .ret (y, s)
    | .key j, s => .ask (.key j) fun y => .ret (y, s)
    | .step i run x, s => .ask (.step i run x) fun y => .ret (y, if y.isSome ∧ s.2 ≠ 0 then (update s.1 i (x :: s.1 i), s.2 - 1) else s)
    | .fall i, s => .ask (.fall i) fun y => y.elim (pure (none, s)) fun m =>
        (fun b => (some (m, b), update s.1 i [], s.2)) <$> (redo i (m.1.1.1, { m.1.1.2 with made := [] }) (s.1 i)).via asked
  last a _ := pure a
/-- The attacker as one of the game in which a fall does not show this state. -/
def replayed (redo : Redo G) (M : ℕ) (A : Adversary G α) : AdaptiveMoves.Adversary G α := (replay redo M α).run A

/-! ## The claims -/
/-- At most M steps, falls and reads of the directory. Each machine is asked to start at most r key runs. -/
def Paced (A : Adversary G α) (M r : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls (Call.makes i) (A ()) r
/-- Under the premise each goal has the chance that it has in the other game around this code, which makes at most c M more calls and keeps the pace. -/
def Passes : Prop := ∀ (G : Setup) (α : Type) (T : Site) K ρ redo c M (A : Adversary G α), Replays T K ρ redo c → Sends Call.isOra A M →
  (∀ win, chance T K ρ win A = AdaptiveMoves.chance T K ρ win (replayed redo M A)) ∧
  (∀ n, Law.Calls Call.isOra (A ()) n → Law.Calls Call.isOra (replayed redo M A ()) (n + c * M)) ∧ ∀ r, Paced A M r → AdaptiveMoves.Paced (replayed redo M A) M r
/-- With no premise, on each path and in both games, the state of the code at a machine is the code run again on the store of the set-up and the calls that the machine took. -/
def Determined : Prop := ∀ (G : Setup) (α : Type) (T : Site) (X : Tables) e (y : (types G Unit).Pub × (Party G → Store G × Desk G) × (Party G → Bytes)),
  let P (w : World X.K G) := ∀ i, again T X i (y.2.1 i).1 (w.taken i) = some (w.bench i)
  (∀ A : AdaptiveMoves.Adversary G α, ∀ r ∈ (fixed e (run T X A y)).support, P r.2) ∧
  ∀ A : Adversary G α, ∀ r ∈ (fixed e ((A ()).serve (move T X) { log := ⟨y.1, []⟩, pk := y.2.2, store := fun i => (y.2.1 i).1 })).support, P r.2
/-- The premise for one call gives the premise, at the same count. -/
def FromOnce : Prop := ∀ (G : Setup) (T : Site) K ρ (one : Once G) c, ReplaysOnce T K ρ one c → Replays T K ρ (fold one) c
/-- The premise holds on the code at some count, for each set-up, KEM and free bytes. This shows that it can be met, and does not test the code. -/
def SomeCount : Prop := ∀ (G : Setup) (T : Site) K ρ, ∃ (redo : Redo G) (c : ℕ), Replays T K ρ redo c
/-- The same for the premise for one call. -/
def SomeCountOnce : Prop := ∀ (G : Setup) (T : Site) K ρ, ∃ (one : Once G) (c : ℕ), ReplaysOnce T K ρ one c
/-- With no premise on a count, what is won in this game is won on bytes, around one program that forms the state. -/
def Transfer : Prop := ∀ (G : Setup) (T : Site) K ρ, Suits T G K → ∃ (redo : Redo G) (c : ℕ), Replays T K ρ redo c ∧ ∀ M,
  (∀ A : Adversary G _, Sends Call.isOra A M → chance T K ρ forged A ≤ reach T K forged (lifted T K (replayed redo M A))) ∧
  ∀ A : Adversary G _, Sends Call.isOra A M → chance T K ρ exposed A ≤ reach T K exposed (lifted T K (replayed redo M A))
/-- Forgery, within the budget or with few forks, against a classical attacker with n₀ calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K ρ redo c₀ n₀ M r (A : Adversary G _), let n := n₀ + c₀ * M
  Replays T K ρ redo c₀ → Suits T G K → Fits (gear K G) (n + 4 * M + G.n) (M + G.n) → Law.Calls Call.isOra (A ()) n₀ → Paced A M r →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run (lifted T K (replayed redo M A))
  let bound := lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ ((unlayer (gear K G) (forging G)).run B)) + fixedPoint c (moves m)) +
    collision c (moves m) + addedTerm (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm judged (pairs G) r B c + byteTerm K G
  chance T K ρ forged A ≤ bound ∧ ∀ e, Few G e → chance T K ρ (forgedFew e) A ≤ bound
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K ρ redo c₀ n₀ M r pre (A : Adversary G _), let n := n₀ + c₀ * M
  Replays T K ρ redo c₀ → Suits T G K → Fits (gear K G) (n + 4 * M + G.n) (M + G.n) → Law.Calls Call.isOra (A ()) n₀ → Paced A M r →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run (lifted T K (replayed redo M A))
  let bound := lossFalls G (fun κ => resigned G ((unlayer (gear K G) (naming G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm sighted (pairs G) r B c + byteTerm K G
  chance T K ρ exposed A ≤ bound ∧ ∀ e, Few G e → chance T K ρ (exposedFew e) A ≤ bound
/-- A quantum attacker, and the same attacker with its registers, slots and layers as one on bytes. -/
abbrev Foe (G : Setup) (α : Type) := Quantum.Attacker Unit (Call G) Reply α
def raised (K : MoulinMajority.Kem) (redo : Redo G) (M : ℕ) (A : Foe G α) : Superposed.Foe T K G α := AdaptiveMoves.raised T K (A.inside (replay redo M α))
/-- The premises, for q queries in superposition in d layers and h₀ classical calls, to which the code adds c₀ M. -/
def Met (K : MoulinMajority.Kem) (ρ : Rest) (redo : Redo G) (c₀ : ℕ) (w : Walk) (fin : α → Seats (gear K G) → Moulin.Proof.Box.X Bool) (r : ℕ) (A : Foe G α) (c s : ℝ) (q d h₀ M : ℕ) : Prop :=
  let h := h₀ + c₀ * M; let n := Superposed.reads G h M
  Replays T K ρ redo c₀ ∧ Suits T G K ∧ Fits (gear K G) (2 * (q + d + h) + 4 * M + G.n) (M + G.n) ∧ A.Caps Call.isOra 1 q d h₀ ∧ Paced A.shadow M r ∧ Spread K c s ∧
    Superposed.Holds w (kit (gear K G) (pairs G) r) fin (raised T K redo M A) q n ∧ (8 * d * q + n : ℝ) * (2 / 2 ^ 256) < 1
/-- Forgery, against calls in superposition. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K ρ redo c₀ r (A : Foe G Claim) w c s q d h₀ M, Met T K ρ redo c₀ w judged r A c s q d h₀ M →
  let near (p) := Superposed.Close w K G r c s q d (h₀ + c₀ * M) M p true fun κ =>
    World.rom.nma65 true (forgerFallsLate G false κ ((unlayer (gear K G) (forging G)).run ((relay T K G _).run (raised T K redo M A).shadow)))
  near (chance T K ρ forged A.shadow) ∧ ∀ e, Few G e → near (chance T K ρ (forgedFew e) A.shadow)
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K ρ redo c₀ r (A : Foe G (Guess G)) w c s q d h₀ M pre, Met T K ρ redo c₀ w sighted r A c s q d h₀ M →
  let near (p) := Superposed.Close w K G r c s q d (h₀ + c₀ * M) M p false (resigned G ((unlayer (gear K G) (naming G)).run ((relay T K G _).run (raised T K redo M A).shadow)) pre)
  near (chance T K ρ exposed A.shadow) ∧ ∀ e, Few G e → near (chance T K ρ (exposedFew e) A.shadow)
/-- By definition, the reply to the fall of a machine that stands holds the state of its code. -/
def Reads : Prop := ∀ (G : Setup) (T : Site) (X : Tables) e (w : World X.K G) i, ¬ w.log.Corrupt i → ∀ y ∈ (fixed e (move T X (.fall i) w)).support, y.1.map (·.2) = some (w.bench i)
/-- Control: where keys can differ and a resharing fits, no program forms the state of the code with no call. -/
def NeedsCalls : Prop := ∀ (G : Setup) (T : Site) K ρ (redo : Redo G) seeds S key n, Suits T G K → Injective (publicKeys (gear K G) seeds) →
  (MoulinMajority.Adaptive.Task.reshare (G := G) S key n).Ok → ¬ Replays T K ρ redo 0
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
