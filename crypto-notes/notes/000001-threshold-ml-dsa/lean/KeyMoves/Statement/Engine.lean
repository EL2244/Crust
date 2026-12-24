import KeyMoves.Statement.Signer
import MoulinTables.Statement.Engine.Translator
import SeedEngine.Keyed.Statement.Asks

/-! # Moves of a key on rows: Frazil on messages, working keys and labels

Frazil in three rounds, in the form that aborts, runs on messages under many working keys, beside the real steps of set-ups, rows and loads. Batches run on
the engine in query form (`SeedEngine/Keyed`), and Commit and signing are the messages of `MoulinTables/Engine/Game`. An honest place reads each stream of a
seed or pair key by the acts `stream` and `link`. At each move it reads shift and pieces by the act `piece` and forms its points, value by value, from least lifts
where points are held modulo `2^22`. The points of the first key are an ideal step on points that the adversary names.

**Layers.** A `Team` holds what is fixed for one working key, `Mark` lists its labels, and a `Plan` gives both for all keys. The adversary is a `Player`. The
`gates` hand its calls on once the party that moves has loaded the working key. Behind them `honest` is the code of the signer, and `Low` its calls of the hash,
the moves and the oracles. In the reduction `front` stands in for this code: it runs the ideal moves, and `down` takes each call through three translators to
the ideal steps of a `Crew`.

**Limits.**
* The limits of both models hold: keys are symbols, corruption is static, oracles are classical, noise is exact and the matrix is uniform.
* There is one key number `g`, its public key shows from the start, and it serves on whole set-ups of `3f + 1 ≤ 25` lines.
* No set has a key for covers, so no place of a batch is packed.
* Streams are read exactly uniform, and all batches read them alike.
* The pieces `υ_U` have a label of their own. The adversary looks under it only once the working key has served, which is later than the time at which the
  seeds stand. This leaves the second term of Lemma 4 of proofs/frazil.md unpriced, as in `Engine/Game`.
* `H₊` answers 0 until the working key has served, and the adversary cannot open it alone as it can over the ideal steps. These early calls are not priced.
* Each working key has oracles and labels of its own. In proofs/key-moves-by-rows.md they hold its name through digests, whose collisions across keys are not priced.
* Pads after a pass toward corrupt lines are left out.
* A step asks for more labels than it needs, and toward lines outside the set-up it takes private values.
* The cap is a count over all committees that the game enforces. That file has no step that counts it.
* A string splits exactly into the values of its label and a rest, so `q` divides the number of strings and strings of bits fit no plan. -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open SeedEngine (Sets)
open MoulinTables (Profile Short Fp KeyTest Row)
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (turn coefficient)

/-! ## One working key -/
/-- Profile, frame and rules of the signer, with the sets `C` and `C⁺`. Party `j` is line `j + 1`. -/
structure Team where (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C')
namespace Team
variable (t : Team)
abbrev G := t.F.setting t.C t.C'
abbrev Move := t.F.Turn t.C t.C' (t.F.Mail t.C t.C')
abbrev Reply (x : t.Move) : Type := x.Reply (t.p.Party → t.F.Mac) fun z => SeedEngine.Setting.Call.Ans _ z.call
/-- The labels: those of the engine, the pieces `υ_U` under a name, pads after a pass, and a test that the seed is held. -/
inductive Mark
  | engine (u : t.G.Use) | round (rid : t.F.Dg) (U : t.G.Sets) | pad (l : MoulinTables.Wire.Label t.p) (a : Sym2 t.p.Party) | probe (U : t.G.Sets)
variable {t} in
abbrev Mark.Val : t.Mark → Type | engine u => u.Ans _ | round .. => t.F.Index → Fp | pad l _ => l.Msg t.F.R | probe _ => Unit
variable {t} in
def Mark.key : t.Mark → t.G.KeyName | engine u => u.key | round _ U | probe U => .inl U | pad _ a => .inr (.inl a)
variable {t} in
def Mark.law : (m : t.Mark) → PMF m.Val
  | engine _ | round .. | pad (.commit _) _ | pad (.list _) _ | pad (.step _) _ | probe _ => unif _
/-- The oracles of a working key: the engine's hash, those of the messages, and private values. -/
abbrev Own := (t.G.Hash ⊕ MoulinTables.Wire.Table t.F.R) ⊕ t.Mark
abbrev Own.Val : t.Own → Type := Two (Two (SeedEngine.Setting.Hash.Ans _) MoulinTables.Wire.Table.Val) Mark.Val
def Own.law : (z : t.Own) → PMF (Own.Val t z) | .inl (.inl z) => SeedEngine.Setting.Hash.law _ z | .inl (.inr z) => z.law | .inr m => m.law
def lines (U : t.G.Sets) : Finset ℕ := U.1.image (·.val + 1)
/-- The sets whose seeds party `j` holds. -/
def without (j : t.p.Party) : List t.G.Sets := (univ.filter (j ∉ ·.1)).toList
/-- Points on the key: named ones of `C⁺`, and those of one party in each slot, in each lane, and of `g₀ Γ`. -/
abbrev Named := MoulinTables.Wire.Named t.F.R × (t.F.R.Slot × Frame.Entry → t.p.Party → t.F.words.R)
structure Share where (ring : t.F.R.Slot × Frame.Entry → t.F.words.R) (s₁ : Fin (t.p.T - t.p.f) → Vec 5 Fq) (gram : Fin 256 → t.F.R.L)
/-- The points that the key and the named points fix. -/
def filled (key : KeyOnly.Key) (n : t.Named) (j : t.p.Party) : t.Share where
  ring l := t.F.words.pts.fill (t.F.words.slot l.1) t.C'.1 (coefficient key l.2) (n.2 l) j
  s₁ s l := t.F.R.ptsQ.fill (t.F.R.lanes.x s) t.C'.1 (key.2.1 l) (n.1.s₁ s · l) j
  gram i := t.F.R.ptsL.fill 0 t.C'.1 (t.F.R.up (Row.three.gain * MoulinTables.gram key.2 i)) (n.1.gram i) j
variable {t} in
/-- The lasting wires as one party holds them. It reads its own point alone. -/
def Share.store (y : t.Share) : t.G.Store
  | .ring n, l => if n = 16 then some (0, fun _ => y.ring l) else none
  | .bit, l | .zero, l | .lane _, l | .wide, l | .key, l | .toss, l | .guard, l => l.elim
/-- The party that moves, if any, with the reply to a refusal. Calls of `Hash` and of the engine's hash pass freely, under any name. Late calls with no party,
`H₊` among them, wait until the working key has served. -/
def gate : (x : t.Move) → Option (Option t.p.Party × t.Reply x)
  | .draw j | .start j _ | .commit j _ => some (some j, none) | .collect j _ | .show j .. => some (some j, False)
  | .engine (.join j ..) | .engine (.reply j ..) => some (some j, .stop) | .engine (.verdict j ..) => some (some j, ())
  | .late x => some (match x with | .take j .. | .list j _ | .step j .. | .close j _ | .spend j _ | .restart j => some j | _ => none, x.refuse, none)
  | _ => none
end Team

/-! ## Names and rules -/
variable {T : Sorts} (D : Design T) (C : Picks T) (g : ℕ)
inductive Origin (T : Sorts) | first | bare (G : Genesis T) (R : T.Name) (shift : T.V) (rest : T.Name) | padded (G : Genesis T) (o : Order T) (e : T.V)
/-- The fields from which the names of a whole set-up and of a working key are formed. -/
structure Fields (T : Sorts) where (K : Com T) (L : Finset ℕ) (heard : T.Name) (list : List ((ℕ × ℕ) × T.Name)) (origin : Origin T)
def Fields.su (w : Fields T) : T.Name := suOf D w.K .whole w.L w.heard w.list
def Fields.kid (w : Fields T) : T.Name := match w.origin with
  | .first => D.H (.first g (w.su D))
  | .bare G R shift rest => D.H (.bare (D.H (.genesis G)) w.K R (w.su D) shift rest)
  | .padded _ o e => D.H (.padded (D.H (.chain (D.H (.order o)) e)))
/-- A place can hold such a key of key number `g`. -/
def Fields.Ok (w : Fields T) : Prop := w.K.Admissible D ∧ (D.forest w.K .whole w.L).Fits D w.L w.K .whole ∧ w.L ⊆ w.K.all ∧ match w.origin with
  | .first => True | .bare G .. => G.key = g | .padded G o _ => G.key = g ∧ o.gen = D.H (.genesis G) ∧ o.K = w.K ∧ o.su = w.su D
abbrev Serving := {w : Fields T // w.Ok D g}
/-- The vector of forms of a key, and the values in a vector: `s₁` modulo `2^17` and `q`, `s₂` modulo `2^16`, and `Γ` modulo `P`. -/
structure Forms (T : Sorts) where
  of : Pair → T.V
  (wide : T.V →+ Vec 5 Short) (narrow : T.V →+ Vec 6 MoulinTables.Wire.Narrow) (residue : T.V →+ Vec 5 Fq) (gram : T.V →+ Fin 256 → Fp)
  true : ∀ s, wide (of s) = (fun i => (s.1 i : Short)) ∧ narrow (of s) = (fun i => (s.2 i : MoulinTables.Wire.Narrow)) ∧ residue (of s) = modq s.1 ∧
    gram (of s) = fun i => (MoulinTables.gram s i : Fp)
/-- The least lift of a value. -/
def Forms.lift (φ : Forms T) (v : T.V) : Frame.Entry → ℕ := Sum.elim (fun i => (φ.wide v i).val) fun i => (φ.narrow v i).val
/-- The points of `j` from the shift `Δ` and the pieces `ϱ`. -/
def Forms.share (φ : Forms T) (t : Team) (Δ : T.V) (ϱ : t.G.Sets → T.V) (j : t.p.Party) : t.Share where
  ring l := φ.lift Δ l.2 + t.F.words.pts.point (t.F.words.slot l.1) (fun U => φ.lift (ϱ U) l.2) j
  s₁ s l := φ.residue Δ l + t.F.R.ptsQ.point (t.F.R.lanes.x s) (fun U => φ.residue (ϱ U) l) j
  gram i := t.F.R.up Row.three.gain * (t.F.R.up (φ.gram Δ i) + t.F.R.ptsL.point 0 (fun U => t.F.R.up (φ.gram (ϱ U) i)) j)
/-- What is fixed ahead: the team of each set-up, the forms, the number of each label, and the way to read a string as the values of its label and a rest. -/
structure Plan where
  team : Com T → Finset ℕ → Team
  forms : Forms T
  label : (w : Serving D g) → (team w.1.K w.1.L).Mark → ℕ
  Rest : (w : Serving D g) → (team w.1.K w.1.L).Mark → Type
  split : ∀ w m, T.S ≃ m.Val × Rest w m
  /-- A crew under which the reduction asks for the public key, and the ranking of offsets. -/
  idle : Crew
  rank : Mat → Moulin.Digits → Fin 16 → Fin 8192
variable {D g} (π : Plan D g)
namespace Plan
abbrev at' (w : Serving D g) : Team := π.team w.1.K w.1.L
/-- The word under which a label is read. -/
def word (w : Serving D g) (m : (π.at' w).Mark) : Word T := match m.key with
  | .inl U => .seed (w.1.su D) ((π.at' w).lines U) (.other (π.label w m))
  | .inr (.inl a) => .link (w.1.su D) (a.inf.val + 1) (a.sup.val + 1) (.other (π.label w m))
  | _ => .none
/-- The place at the line of party `j`. -/
def place (w : Serving D g) (j : (π.at' w).p.Party) : Place := ((w.1.K.line (j.val + 1)).getD (0, 0)).1

end Plan

end KeyMoves.OnEngine
