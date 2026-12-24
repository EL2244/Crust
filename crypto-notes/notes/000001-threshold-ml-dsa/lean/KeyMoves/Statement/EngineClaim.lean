import KeyMoves.Statement.EngineGame

/-! # Moves of a key on rows: Frazil on messages, the reduction and the claim

A part of Theorem 5 of proofs/key-moves-by-rows.md, in the table game: steps 1, 3 and 5 for Frazil in three rounds, with a weaker last term than that file has. The reduction runs the
adversary once behind the same gates. It runs the ideal world of the moves on a key of zeros, and for each working key the three translators of
`MoulinTables`. It reads no secret.

**Against that theorem.** It pays the errors of the engine and of the messages once, at the counts for all keys. Here each name pays at caps of its own.
* The sum runs over each name of a working key in any call, also in a call of its hashes under a name that no place holds, and such names are free.
* The caps of a name are fixed once the public key shows, and they hold on all paths. With the same caps for `n` names the term is `n` times the error for one key.
* If the caps of the names on each path sum to given counts, the term is about one payment at these counts. A witness checks this at `2^128` calls.
* An adversary that picks late, by a reply or a coin, where it puts its calls has large caps under all names that it may pick. One call under each of `N` names
  and `N` calls under the one that it picks give `14 N² / 2^256` or more. This is over `2^-94`, the floor at `2^65` attempts, at `N = 2^80` and over 1 at
  `N = 2^127`, and then the claim says nothing. These figures are no thresholds: at batches of 512, calls on items reach them at about `N = 2^75` and `N = 2^122`.
* A sum over the keys that serve alone does not follow from the bound for one key as it stands, since the adversary may pick such a key after it has seen many oracles.
* The field `K` of the engine has `2^256` elements. The adversary wins only under a key that passes its test, and the end term is forgery from the public key alone, with `t` given.
* No claim or witness shows that a working key serves, that a batch passes or that honest holders reach a signature.

**Cost.** Running time is not counted, and `ReductionCalls` counts calls of the hash and of the ideal steps alone.
* As written, `known` reads one entry of the reduction's own table for each label of the engine when a key first serves. These are `2^528` entries or more at
  digests of 64 bytes, far more work than the end term is meant for. So this term has content only for a form that reads each entry at its first use. The
  positions are fixed when the key serves, so this form has the same law (proofs/key-moves-by-rows.md argues it). No claim states it.
* Each move loads again, and each ideal piece reads all known pieces. At 25 lines these are about `2^39.5` reads a move unless they are kept.
* `Barred` and `front` invert labels and names. So the claim has content only where teams, layouts, forms, labels, splits, names and picks are cheap.
* No choice ranges over a secret. The remarks on cost in `Engine/Translator` hold here. -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open SeedEngine.Setting (simulator)
open MoulinTables.Run (Joined)
open MoulinTables.Run.Frame (matching withRounds Copy)
open MoulinTables.Wire (Desk Notes)

/-! ## The translators for one working key -/
namespace Team
variable (t : Team) (Q : ℕ)
/-- The engine's simulator around one move, a copy of `Frame.through` for one call. The proof relates the two. -/
def through (x : t.Move) (s : t.G.Sim) : t.F.RunPlayer t.C t.C' (t.Reply x × t.G.Sim) :=
  let ask (y : t.F.Turn t.C t.C' t.G.Adv) : t.F.RunPlayer t.C t.C' (y.Reply ℕ (SeedEngine.Setting.Adv.Ans _)) := call (R := Two _ _) (.inr y)
  let sim (c : t.G.Bare) (s : t.G.Sim) := (simulator t.X.profile matching c s).via fun z => ask (.engine z)
  match x with
  | .hash z => (·, s) <$> ask (.hash z) | .key a b => (·, s) <$> ask (.key a b) | .read rid => (·, s) <$> ask (.read rid)
  | .fix k => (fun _ => ((), { s with known := some (s.known.getD fun _ => k) })) <$> ask (.fix k)
  | .draw j => (·, s) <$> ask (.draw j) | .collect j n => (·, s) <$> ask (.collect j n) | .commit j a => (·, s) <$> ask (.commit j a)
  | .show j n i k => (·, s) <$> ask (.show j n i k) | .late x => (·, s) <$> ask (.late x)
  | .start j x => do
    match (← ask (.start j x) : Option (t.F.Dg × ℕ)) with
    | none => pure (none, s)
    | some (rid, n) => do
      let υ : Option t.F.Rounds ← ask (.read rid)
      let s := { s with known := s.known.map fun k P => { k P with src := update (k P).src rid (withRounds ((k P).src rid) (υ.getD 0)) } }
      (fun o => (some (rid, o.1), o.2)) <$> sim (.started j n x rid) s
  | .engine (.hash z) => (·, s) <$> ask (.engine (.hash z))
  | .engine (.join j n y) => sim (.join j n y) s | .engine (.reply j n e) => sim (.reply j n e) s | .engine (.verdict j n y) => sim (.verdict j n y) s
/-- The states of the three translators. -/
abbrev Below := (t.G.Sim × t.F.Copy t.C t.C') × Desk t.F.R × Notes t.F.R
def start : t.Below := ((⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩,
  { func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ }), {}, {})
/-- Code that calls the hash, the ideal steps and oracles of its own. -/
abbrev Down := Prog ((Bytes ⊕ MoulinTables.Call t.p) ⊕ t.Own) (Two (Two (fun _ => Out) MoulinTables.Call.Reply) (Own.Val t))
/-- One move through all three, as in `Frame.translate` and `Wire.translate`. -/
def down (x : t.Move) (s : t.Below) : t.Down (t.Reply x × t.Below) :=
  let ask := call (R := Two (Two (fun _ : Bytes => Out) (MoulinTables.Call.Reply (p := t.p))) (Own.Val t))
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> ((t.through x s.1.1).serve (σ := t.F.Copy t.C t.C') (fun
    | .inl z, c => (·, c) <$> MoulinTables.Run.Frame.relay (.inl z) | .inr y, c => Copy.move t.X y c) s.1.2).serve (σ := Desk t.F.R × Notes t.F.R) (fun
    | .inl (.inl z), d => (·, d) <$> ask (.inl (.inl z))
    | .inl (.inr y), d => (MoulinTables.Wire.relay t.C t.C'.1 Q y d).via fun | .inl z => ask (.inl z) | .inr z => ask (.inr (.inl (.inr z)))
    | .inr z, d => (·, d) <$> ask (.inr (.inl (.inl z)))) s.2
end Team

/-! ## The reduction -/
variable {T : Sorts} {D : Design T} (C : Picks T) {g : ℕ} (π : Plan D g) (Q : ℕ)
namespace Plan
@[reducible] def crew : Option (Serving D g) → Crew | none => π.idle | some w => ⟨(π.at' w).p, (π.at' w).C, (π.at' w).C'.1⟩
/-- The position at which an honest holder reads a label in the ideal world of the moves, in the state `z`. -/
def cell (z : State T × Named T) (w : Serving D g) (m : (π.at' w).Mark) : Pos T := let t := π.at' w; let su := w.1.su D
  (match m.key with
    | .inl U => if w.1.K.bad D ∩ w.1.L ⊆ t.lines U then none else (z.2.seeds su).map (· (t.lines U))
    | .inr (.inl a) => if h : ∃ y : t.p.Party × t.p.Party, a = s(y.1, y.2) ∧ y.1 ∉ t.C ∧ y.2 ∈ t.C then
        (z.1.past.accepted su (h.choose.1.val + 1)).map (·.pair (h.choose.2.val + 1)) else none
    | _ => none, D.H (π.word w m))
/-- Code that calls the hash, the ideal steps under each working key, a table for the moves and further oracles. -/
abbrev Up := Prog ((Bytes ⊕ CrewCalls π.crew) ⊕ Pos T ⊕ π.Own) (Two (Two (fun _ => Out) (CrewCalls.Reply π.crew)) (Two (fun _ => Val T) (Own.Val π)))
def ask := call (R := Two (Two (fun _ : Bytes => Out) (CrewCalls.Reply π.crew)) (Two (fun _ : Pos T => Val T) (Own.Val π)))
/-- The ideal world of the moves, the working keys that have served, and the translators. -/
structure Front where
  moves : (State T × Named T) × (ℕ → T.V) := (({}, {}), 0)
  served : Set (Serving D g) := ∅
  below : (w : Serving D g) → (π.at' w).Below := fun w => (π.at' w).start
def down (w : Serving D g) (x : (π.at' w).Move) (s : π.Front) : π.Up ((π.at' w).Reply x × π.Front) :=
  (fun r => (r.1, { s with below := update s.below w r.2 })) <$> ((π.at' w).down Q x (s.below w)).via fun
    | .inl (.inl z) => π.ask (.inl (.inl z)) | .inl (.inr y) => π.ask (.inl (.inr ⟨some w, y⟩)) | .inr z => π.ask (.inr (.inr ⟨w, z⟩))
/-- The values of these labels of the engine, from the table. -/
def known (z : State T × Named T) (w : Serving D g) : List (π.at' w).G.Use → π.Up (π.at' w).G.Answers
  | [] => pure (Classical.arbitrary _)
  | u :: l => do
    let v : Val T ← π.ask (.inr (.inl (π.cell z w (.engine u)))); (update · u (π.split w (.engine u) v.2).1) <$> known z w l
/-- A working key serves for the first time. The points of `C⁺` come from the named shift and pieces, and the known streams from the table. -/
def serve (w : Serving D g) (y : π.Loaded w) (s : π.Front) : π.Up π.Front := do
  let d := (s.moves.1.2.pieces (w.1.kid D g)).getD 0; let at' := π.forms.share (π.at' w) d.1 fun U => d.2 ((π.at' w).lines U)
  let n : (π.at' w).Named := y.2.elim (fun _ => ({ s₁ := fun i j => (at' j).s₁ i, gram := fun i j => (at' j).gram i }, fun l j => (at' j).ring l)) id
  let (_, s) ← π.down Q w (.key (fun _ => n.1) fun _ => n.2) s
  let (_, s) ← π.down Q w (.fix (← π.known s.moves.1 w univ.toList).table) s
  pure { s with served := insert w s.served }
/-- One call that has passed the gates. A look at pieces `υ_U` of a seed in use shows those of the game. -/
def front : (x : (Bytes ⊕ Act T) ⊕ π.Order) → π.Front → π.Up (Two (Two (fun _ => Out) fun _ => Reply T) (fun x => (π.at' x.1.1).Reply x.1.2) x × π.Front)
  | .inl (.inl z), s => (·, s) <$> π.ask (.inl (.inl z))
  | .inl (.inr x), s => do
    let r ← (keyed (ideal D C) x s.moves).via fun z => π.ask (.inr (.inl z))
    let s := { s with moves := r.2 }
    if h : ∃ c : (w : Serving D g) × (π.at' w).F.Dg × (π.at' w).G.Sets, r.1.isSome ∧ ∃ k, x = .look k (π.word c.1 (.round c.2.1 c.2.2)) ∧
        (π.cell s.moves.1 c.1 (.round c.2.1 c.2.2)).1 = some k then do
      let c := h.choose; let e := π.split c.1 (.round c.2.1 c.2.2)
      let (υ, s) ← π.down Q c.1 (.read c.2.1) s
      pure (r.1.map fun y => (y.1.map fun v => (v.1, e.symm ((υ : Option _).getD 0 c.2.2, (e v.2).2)), y.2), s)
    else pure (r.1, s)
  | .inr ⟨⟨w, x⟩, y⟩, s => do π.down Q w x (← if w ∈ s.served then pure s else y.elim (pure s) (π.serve Q w · s))
/-- **The reduction.** -/
def reduction (A : Public → π.Player (Bytes × Sig)) : Forger π.crew (Bytes × Sig) :=
  aside (V' := Two (fun _ : Pos T => Val T) (Own.Val π)) (fun | .inl _ => unif (Val T) | .inr z => Team.Own.law _ z.2) do
    let pub : Option Public ← π.ask (.inl (.inr ⟨none, .key⟩))
    let pub := pub.getD (KeyOnly.Key.pub (Classical.arbitrary _))
    (·.1.1) <$> ((A pub).serve (π.gates Q 0 pub) {}).serve (π.front C Q) {}

/-! ## The claim -/
/-- The premises: each team fits its set-up and meets the premises of `UnforgeableOnEngine`, and no number serves two labels. -/
structure Ok (k most : ℕ) (ε : ℝ) : Prop where
  idle : π.idle.Ok π.rank
  labels : Injective fun x : (w : Serving D g) × (π.at' w).Mark => π.label x.1 x.2
  teams : ∀ w : Serving D g, let t := π.at' w
    Joined t.X k ε ∧ t.p.rank = π.rank ∧ t.p.N = w.1.K.N ∧ t.p.f = w.1.K.f ∧ t.F.family = ∅ ∧ t.F.most ≤ most ∧ (∀ j ∈ t.p.preparers, j.val + 1 ∈ w.1.L) ∧
      (∀ j, j ∈ t.C ↔ j.val + 1 ∈ w.1.K.bad D ∩ w.1.L) ∧ t.lines t.C' = C.plus w.1.K
variable {π}
/-- Over all working keys: at most `h` calls of `H`, and `m` calls of the signer beside its two hashes and looks under its labels, of which at most `b` are looks,
starts and collects. A look counts under any seed, and the known streams of a batch take about `2^21` looks at 25 lines. -/
structure Counted {α : Type} (A : π.Player α) (h m b : ℕ) : Prop where
  hash : A.Calls (· matches .inl (.inl _)) h
  moves : A.Calls (fun | .inr ⟨_, .hash _⟩ | .inr ⟨_, .engine (.hash _)⟩ => false | .inr _ | .inl (.inr (.look _ (.seed _ _ (.other _)))) => true | _ => false) m
  items : A.Calls (fun | .inr ⟨_, .start ..⟩ | .inr ⟨_, .collect ..⟩ | .inl (.inr (.look _ (.seed _ _ (.other _)))) => true | _ => false) b
/-- Caps for one working key: calls of `Hash` and of the engine's hash, other calls with looks at its pieces `υ_U`, and among these looks, starts and collects. -/
structure Caps where (wire engine moves items : ℕ)
/-- Each name has its caps on all paths. -/
structure Capped {α : Type} (A : π.Player α) (c : Serving D g → Caps) : Prop where
  wire : ∀ w, A.Calls (fun | .inr ⟨w', .hash _⟩ => w' = w | _ => false) (c w).wire
  engine : ∀ w, A.Calls (fun | .inr ⟨w', .engine (.hash _)⟩ => w' = w | _ => false) (c w).engine
  moves : ∀ w, A.Calls (fun | .inr ⟨_, .hash _⟩ | .inr ⟨_, .engine (.hash _)⟩ => false | .inr ⟨w', _⟩ => w' = w
                            | .inl (.inr (.look _ x)) => ∃ rid U, x = π.word w (.round rid U) | _ => false) (c w).moves
  items : ∀ w, A.Calls (fun | .inr ⟨w', .start ..⟩ | .inr ⟨w', .collect ..⟩ => w' = w
                            | .inl (.inr (.look _ x)) => ∃ rid U, x = π.word w (.round rid U) | _ => false) (c w).items
variable (π) in
/-- The errors of the engine and of the messages under one working key, at its caps. -/
def price (k most : ℕ) (ε : ℝ) (c : Serving D g → Caps) (w : Serving D g) : ℝ :=
  (π.at' w).F.error k (c w).engine (3 * (c w).moves) + 2 * ((c w).wire + (3 * (c w).moves + 6 * most * (c w).items : ℕ)) * ε
end Plan
/-- On each path, `p` holds of the set of all names that `f` reads in calls. -/
def Names {Y ι α : Type} {R : Y → Type} (f : Y → Option ι) (p : Finset ι → Prop) : Prog Y R α → Finset ι → Prop
  | .ret _, S => p S
  | .draw _ k, S => ∀ b, Names f p (k b) S
  | .ask x k, S => ∀ r, Names f p (k r) (S ∪ (f x).toFinset)
/-- **A part of Theorem 5, for Frazil in three rounds on messages.** The bound of Frazil holds at the reduction, and the errors of the moves are added once.
The last term `e` bounds, on each path, the sum of the errors of engine and messages over all names of working keys in a call, each at its caps. -/
def UnforgeableServed : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) (A : Public → π.Player (Bytes × Sig))
  (e₁ e₂ e₃ ε e : ℝ) (k most h m b q₁ q₂ q₃ : ℕ), D.Ok e₁ e₂ e₃ → C.Ok D → π.Ok C k most ε → Q ≤ 2 ^ 65 → 0 ≤ ε → 0 ≤ e →
  (∀ pub, Plan.Counted (A pub) h m b ∧
    (∃ c, Plan.Capped (A pub) c ∧ Names (·.getRight?.map (·.1)) (∑ w ∈ ·, π.price k most ε c w ≤ e) (A pub) ∅) ∧
    (A pub).Calls (fun | .inl (.inr x) => x.opensCoin | _ => false) q₁ ∧ (A pub).Calls (fun | .inl (.inr x) => x.weighs | _ => false) q₂ ∧
    (A pub).Calls (fun | .inl (.inr x) => x.tests | _ => false) q₃) →
  let m' := 3 * m + 6 * most * b
  Pr (π.game C Q A) ≤ bound π.crew Q (π.reduction C Q A) (h + 544 * m') (33 * m' + 1) + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃) + e
/-- **The calls of the reduction,** of the hash and of the ideal steps. Reads of its own tables are not counted. The key-only forger at the end calls the
hash up to `h + 18,496 m' + 544` times by these counts, and `Fine/Statement` counts its calls by signing moves alone. -/
def ReductionCalls : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) (A : Public → π.Player (Bytes × Sig)) most h m b,
  (∀ w, (π.at' w).F.most ≤ most) → (∀ pub, Plan.Counted (A pub) h m b) → let m' := 3 * m + 6 * most * b
  Law.Calls Sum.isLeft (π.reduction C Q A) (h + 544 * m') ∧ Law.Calls Sum.isRight (π.reduction C Q A) (33 * m' + 1)
/-- **A holder loads its key.** A member that has admitted the set-up and holds the working key loads it, on the real steps and any table. This is the test
`load` alone, in a state that is assumed and not reached, and it says nothing of the loaded values. The gates also ask that the key is born and that the cap
is not reached, and a first key needs named points. -/
def GatesOpen : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) k most ε, π.Ok C k most ε → ∀ (s : π.Gates) w j (st : State T) κ x h,
  let y := st.place (π.place w j)
  D.named (π.place w j) = false → y.gone = false → y.seat = some (w.1.K, j.val + 1) → y.gen.isSome → y.setups (w.1.su D) = some x → x.admitted →
  x.K = w.1.K → x.kind = .whole → x.L = w.1.L →
  (if w.1.origin = .first then (y.rows.lookup (w.1.kid D g)).isSome ∧ (s.named w).isSome else ∃ u ∈ y.works (w.1.kid D g), u.su = w.1.su D) →
  (∀ a z, h (.inl (.inr a)) z = keyed (real D C) a z) → Leaves (fun r => r.1.isSome ∧ r.2 = (st, κ)) ((π.load s w j).serve h (st, κ))

end KeyMoves.OnEngine
