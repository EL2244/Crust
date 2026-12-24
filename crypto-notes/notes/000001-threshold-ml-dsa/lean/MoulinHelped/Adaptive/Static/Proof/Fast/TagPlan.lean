-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPlan`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalDefs
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {α : Type}

structure Gap (G : Setup) where (pre post : ℕ → Party G → OutputShares) (recs : ℕ → Vals)
def Gap.world (Γ : Gap G) (w : World G) : World G := { w with committed := w.committed.mapIdx fun n y => (y.1, y.2 + Γ.pre n) }
def Gap.run (Γ : Gap G) (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, a.own.2 + Γ.post a.own.1 a.party) }
def Gap.state (Γ : Gap G) (s : State G) : State G :=
  { s with runs := s.runs.map Γ.run, stored := s.stored.map fun x => (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • Γ.recs x.2.1.keyNo) }
def land : Task G → ℕ | .reshare _ _ ρ => ρ | t => t.committee
def bump (t : Task G) (ε : Vals) (j : Party G) : OutputShares := match t with
  | .keygen ρ => Pi.single .tagTest (vanishing ρ j • ε)
  | .reshare _ _ ρ => Pi.single .keyMask (vanishing ρ j • cat (5912, 2608) 0 ε) + Pi.single .part (if t.IsLeader j then cat (5912, 2608) 0 ε else 0)
  | _ => 0
def lump (t : Task G) (ε : Vals) (j : Party G) : OutputShares :=
  if j ∈ t.testers ∧ ¬ t matches .batch .. then Pi.single .tagTest (vanishing (land t) j • ε) else 0
def taskAt (w : World G) (n : ℕ) : Task G := w.committed[n]?.elim (.keygen 0) (·.1.1)
def shift (w : World G) (ε : ℕ → Vals) : Gap G := ⟨fun n => bump (taskAt w n) (ε n), fun n => lump (taskAt w n) (ε n), 0⟩
def drew (s : State G) (no k : ℕ) : Option Vals := s.fast.drawn.lookup (no, k)
def notes (s : State G) (no : ℕ) : Vals := (drew s no 3).getD 0 + (drew s no 4).getD 0 + (drew s no 5).getD 0
def virt (w : World G) (s : State G) : World G := (shift w (notes s)).world w

variable (s : State G) (C : Crowd G) (d : Transcript G)
def Tests : Prop := ¬ C.t matches .batch ..
def AtStep (k : ℕ) : Prop := C.Under d ∧ C.at d = C.lag k
def Barred (w : World G) (j : Party G) : Prop := d.task.receivers ≠ ∅ ∧ ∃ i ∈ ((d.task.parties ∪ d.task.receivers) \ G.corrupt).erase j, w.Parted d j i ∨ w.Parted d i j
def first : Vals := (drew s C.keyNo 0).getD (cut (2944, 1280) (C.record d C.totT))
def errs : Vals := errors (C.record d C.totT) (first s C d) (element (C.totT .tagTest) 2 + element (C.sums d) 0)
def dealt (j : Party G) : Vals := cat (5912, 2608) (C.E j .keyMask) (C.E j .tagTest)
def Fit : Prop := C.t.receivers = ∅ ∨ Fitted G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C)
def Opened : Prop := ∃ τ ∈ s.tags, AtStep C τ.2.1 2
def coinDigest : Transcript G := (s.tags.find? fun τ => AtStep C τ.2.1 2).elim C.base (·.2.1)
def RootAt : Prop := Root (errs s C d) C.r ∨ C.t.receivers ≠ ∅ ∧ Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) C.r
def Rooted : Prop := Tests C ∧ Opened s C ∧ ∀ τ ∈ s.tags, AtStep C τ.2.1 2 → RootAt s C τ.2.1
def Fooled : Prop := let d := coinDigest s C; let z := wide (C.z d)
  (drew s C.no 5).isSome ∧ (Dirty4 (errs s C d) ∧ z.1 = 0 ∨ Dirty8 (errs s C d) ∧ z.2 = 0)
structure Noted (cs : List (Crowd G)) : Prop where
  drawn : ∀ no k v, drew s no k = some v → k = 0 ∨ k ∈ Icc 3 5 ∧ ∃ C ∈ cs[no]?, Tests C ∧ ∃ i d, s.Reached C i d ∧ AtStep C d k ∧
    ∃ u, v = noted (C.t.receivers ≠ ∅) k C.r (errs s C d) u
  sent : ∀ C ∈ cs, Tests C → ∀ τ ∈ s.tags, ∀ k ∈ Icc 3 5, AtStep C τ.2.1 k → (drew s C.no k).isSome
  zero : ∀ C ∈ cs, Tests C → (∀ k ∈ [0, 1, 3, 4], element (C.totT .tagTest) k = element (notes s C.no) k) ∧
    (C.t.receivers = ∅ → cut (16, 32) (C.totT .macKeys) = 0)
  base : ∀ C ∈ cs, C.t matches .keygen _ → ∀ v, drew s C.of 0 = some v → (drew s C.no 5).isSome ∧
    v = cut (2944, 1280) (C.record (coinDigest s C) C.totT)
  based : ∀ C ∈ cs, Tests C → (drew s C.no 5).isSome → (drew s C.keyNo 0).isSome
  made : ∀ of v, drew s of 0 = some v → ∃ C ∈ cs, C.t matches .keygen _ ∧ C.of = of

abbrev Loc := Fin 8 → Elt
abbrev Noise (G : Setup) := Fin G.maxRuns → Loc
structure Ghost (G : Setup) where (pre : ℕ → Loc → Party G → OutputShares) (ρ₁ ρ₂ : ℕ → Elt → Elt → Elt) (stuck : ℕ → Prop)
variable (Γ : Ghost G)
def testRow (x : Loc) : ℕ → Elt
  | 0 => x 0 | 1 => x 1 | 2 => Γ.ρ₁ C.no (x 0) (x 1) | 3 => x 2 | 4 => x 3 | 5 => Γ.ρ₂ C.no (x 2) (x 3)
  | 6 => if C.t.receivers = ∅ then 0 else x 4 | _ => 0
def loc (n : Noise G) : Loc := let d := coinDigest s C; let N := element (notes s C.no); let u := nth n C.no
  let tk := nth n C.keyNo 6; let v₀ := nth n C.keyNo 7; let R := recGap tk v₀ (first s C d); let l := element (C.l d)
  let pick (k : ℕ) (x y : Elt) := if (drew s C.no k).isSome then x else y
  let A := pick 3 (tk + N 0) (u 0); let B := pick 3 (C.r * v₀ + N 1) (u 1)
  let B' := pick 4 (N 4 + l 0 * (C.r * v₀) + l 1 * tk + A * B - combineBy C.r (tagAt R)) (u 3); let x := C.y d + B'
  let g := pick 5 (if x.1 = 0 then (u 2).1 else (N 5).1 / x.1, if x.2 = 0 then (u 2).2 else (N 5).2 / x.2) (u 2)
  let y := testRow C Γ ![A, B, g, B', 0, 0, 0, 0]
  let β := N 6 - wide (fitSum (5960, 2704) C.r (cat (5912, 2608) R (row (update (fun k => y k - N k) 6 0))))
  ![A, B, g, B', if C.t.receivers = ∅ then 0 else pick 3 β (u 4), 0, tk, v₀]
def mend (x : Loc) : Vals := if (drew s C.no 5).isSome then
  row (Pi.single 5 (C.y (coinDigest s C) * x 2 + Γ.ρ₂ C.no (x 2) (x 3) - element (notes s C.no) 5)) else 0
def keyGap (of : ℕ) (tk v₀ : Elt) : Vals := recGap tk v₀ ((drew s of 0).getD 0)
def filled (x : Loc) (j : Party G) : OutputShares := fill C.t j (vanishing C.t.committee j • keyGap s C.keyNo (x 6) (x 7)) (Γ.pre C.no x j)
def realGap (cs : List (Crowd G)) (n : Noise G) : Gap G where
  pre no := cs[no]?.elim 0 fun C => Γ.pre no (loc s C Γ n)
  post no j := cs[no]?.elim 0 fun C => if Tests C then let x := loc s C Γ n
    filled s C Γ x j - lump C.t (notes s no + mend s C Γ x) j else 0
  recs of := keyGap s of (nth n of 6) (nth n of 7)
def Shut : Prop := Tests C ∧ ¬ Γ.stuck C.no ∧ ¬ Opened s C
def mask (cs : List (Crowd G)) (n : Noise G) (no : ℕ) : Vals :=
  cs[no]?.elim 0 fun C => if Shut s C Γ then row (Pi.single C.coinAt (nth n no 5)) else 0
def firstSum (j : Party G) : OutputShares → Vals := if C.t.receivers = ∅ then keySum C.t j else handSum C.t j (land C.t)
structure Hides (w : World G) : Prop where
  sum : ∀ x, ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, ¬ Barred C.base w j → ∀ o : OutputShares, (∀ y ∈ [Output.key, .tieMask, .macKeys, .pad], o y = C.E j y) →
    cut (48, 96) (o .tagTest) = cut (48, 96) ((C.E j - lump C.t (notes s C.no) j) .tagTest) → firstSum C j (o + filled s C Γ x j) = firstSum C j o
  make : C.t.receivers = ∅ → ¬ Γ.stuck C.no ∧ ∀ x, ∀ j ∈ C.t.parties \ G.corrupt, ∀ y, y ≠ .pad → y ≠ .tagTest →
    filled s C Γ x j y = vanishing C.t.committee j • makeGap (x 6) (x 7) 0 C.totT y
  hand : C.t.receivers ≠ ∅ → (drew s C.keyNo 0).isSome ∧ (¬ Γ.stuck C.no → ∀ x, ∀ j ∈ C.t.receivers \ G.corrupt,
    filled s C Γ x j .keyMask = vanishing (land C.t) j • keyGap s C.keyNo (x 6) (x 7))
  test : ∀ x, ∃ τ, (∀ j ∈ C.t.testers \ G.corrupt, filled s C Γ x j .tagTest = vanishing (land C.t) j • τ) ∧ element τ C.coinAt = 0 ∧
    (¬ Γ.stuck C.no → τ = row (testRow C Γ x))
  prod : ¬ Γ.stuck C.no → Fit C → ∀ a b, Γ.ρ₁ C.no a b = a * b ∧ Γ.ρ₂ C.no a b = a * b
  stuck : Γ.stuck C.no → ∃ j ∈ C.t.testers \ G.corrupt, Barred C.base w j
variable (g : Oracles) (w : World G) (ds : List (Due G))
abbrev crowds : List (Crowd G) := (virt w s).crowds ds
structure Good : Prop where
  well : Well (virt w s) g s ds
  len : ds.length ≤ G.maxRuns
  noted : Noted s (crowds s w ds)
  hides : ∀ C ∈ crowds s w ds, if Tests C then Hides s C Γ w else Γ.pre C.no = 0
def Bad : Prop := ∃ C ∈ crowds s w ds, ¬ Γ.stuck C.no ∧ (Rooted s C ∨ Fooled s C)
abbrev Z3 (G : Setup) := World G × State G × Bool
def ideal (n : Noise G) : Z3 G := let S := shift w (mask s Γ (crowds s w ds) n); (S.world w, S.state s, false)
def member (n : Noise G) : Z3 G := let R := realGap s Γ (crowds s w ds) n; let z := ideal s Γ w ds n
  (R.world z.1, { R.state z.2.1 with fast.drawn := [] }, false)
def budget : ℕ := 200 * (G.maxRuns - ds.length) + ∑ no ∈ range ds.length, (crowds s w ds)[no]?.elim 0 fun C =>
  (if Shut s C Γ then 192 else 0) + if Tests C ∧ ¬ Γ.stuck C.no ∧ drew s no 5 = none then 2 else 0
def pot : ℝ≥0∞ := (if Bad s Γ w ds then 1 else 0) + budget s Γ w ds * (1 / 2 ^ 346)

structure Bounds {β : Type} (F F' : β × Z3 G → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  lost : ∀ r w s, F (r, w, s, true) = 0
  fam : ∀ r s Γ w ds, Good s Γ g w ds → avg (unif (Noise G)) (fun n => F (r, member s Γ w ds n)) ≤
    avg (unif (Noise G)) (fun n => F' (r, ideal s Γ w ds n)) + pot s Γ w ds
def Local (pad : Pad G) : Prop := Pad.Fits g pad ∧ ∀ a f x (s : State G) runs recs drawn, let φ (s : State G) : State G :=
    { s with runs := runs, stored := recs, fast.drawn := drawn }
  (φ s).sharesOf a.own.1 = s.sharesOf a.own.1 → fixed g (pad a f x (φ s)) = (fixed g (pad a f x s)).map fun r => (r.1, φ r.2)
abbrev plainly (pad : Pad G) : Hooks G X := hooksOf (fun _ => drawWideMask) false pad
abbrev ideally (pad : Pad G) : Hooks G X := hooksOf (fun _ => drawWideMask) true pad
def Locals : Prop := ∀ (G : Setup) g, Local g (State.padded (G := G)) ∧ Local g (State.ideal (G := G))
def Bumps : Prop := ∀ (G : Setup) g (s : State G) Γ w ds C (a : OnlineRun G) k, G.Ok → Good s Γ g w ds →
  (crowds s w ds)[a.own.1]? = some C → Tests C → s.Reached C a.party a.transcript → AtStep C a.transcript k → k ∈ Icc 3 5 → drew s C.no k = none →
  ∀ s' ∈ (fixed g (s.retag a k C.keyNo (C.record a.transcript) (C.sums a.transcript))).support, Good s' Γ g w ds
def Calm (s' : State G) (no : Option ℕ) : Prop := s'.fast.drawn = s.fast.drawn ∧ (s'.tags = s.tags ∨ ∃ τ, s'.tags = τ :: s.tags ∧
  ∀ C ∈ crowds s w ds, Tests C → (AtStep C τ.2.1 2 → Shut s C Γ → some C.no = no) ∧ ∀ k ∈ Icc 3 5, AtStep C τ.2.1 k → (drew s C.no k).isSome)
def Stays : Prop := ∀ (G : Setup) g (s s' : State G) Γ w w' ds, G.Ok → Good s Γ g w ds → Well (virt w' s') g s' ds → w'.committed = w.committed →
  (∀ d i j, w.Parted d i j → w'.Parted d i j) → (Calm s Γ w ds s' none → Good s' Γ g w' ds ∧ pot s' Γ w' ds ≤ pot s Γ w ds ∧ ∀ n,
    realGap s' Γ (crowds s' w' ds) n = realGap s Γ (crowds s w ds) n ∧ mask s' Γ (crowds s' w' ds) n = mask s Γ (crowds s w ds) n) ∧
  ∀ C j d v, (crowds s w ds)[C.no]? = some C → Shut s C Γ → AtStep C d 2 → s'.tags = (j, d, v) :: s.tags → Calm s Γ w ds s' (some C.no) →
    ¬ Bad s Γ w ds → Good s' Γ g w' ds ∧ pot s' Γ w' ds + 192 / 2 ^ 346 ≤ (if RootAt s C d then 1 else 0) + pot s Γ w ds ∧ ∀ n,
      realGap s' Γ (crowds s' w' ds) n = realGap s Γ (crowds s w ds) n ∧
        mask s' Γ (crowds s' w' ds) n = update (mask s Γ (crowds s w ds) n) C.no 0
def Turns : Prop := ∀ (G : Setup) g (s : State G) Γ w ds C d, G.Ok → Good s Γ g w ds → (crowds s w ds)[C.no]? = some C → Shut s C Γ →
  let S (ε : Elt) := shift w (Pi.single C.no (row (Pi.single C.coinAt ε))); let cs (ε : Elt) := crowds ((S ε).state s) ((S ε).world w) ds
  (∀ ε, Good ((S ε).state s) Γ g ((S ε).world w) ds ∧ (pot ((S ε).state s) Γ ((S ε).world w) ds = pot s Γ w ds ∧
    (Bad ((S ε).state s) Γ ((S ε).world w) ds → Bad s Γ w ds)) ∧
    (∃ C' ∈ (cs ε)[C.no]?, C'.base = C.base ∧ C'.no = C.no ∧ Shut ((S ε).state s) C' Γ ∧ ∀ i d, C.at d ≤ C.lag 2 → C'.flow g i d = C.flow g i d) ∧ ∀ n,
      realGap ((S ε).state s) Γ (cs ε) n = realGap s Γ (crowds s w ds) n ∧ mask ((S ε).state s) Γ (cs ε) n = mask s Γ (crowds s w ds) n) ∧
  avg (unif Elt) (fun ε => if ∃ C' ∈ (cs ε)[C.no]?, RootAt ((S ε).state s) C' d then 1 else 0) ≤ 192 / 2 ^ 346
def Blinds : Prop := ∀ (G : Setup) g (s : State G) Γ w ds C (a : OnlineRun G) (n : Noise G), G.Ok → Good s Γ g w ds → ¬ Bad s Γ w ds →
  (crowds s w ds)[a.own.1]? = some C → s.Reached C a.party a.transcript → (∃ u, a.own.2 = C.owns g a + Pi.single .wideMask u) →
  (C.at a.transcript = 0 → ¬ Barred C.base w a.party) → (∀ k ∈ Icc 3 5, Tests C → AtStep C a.transcript k → (drew s C.no k).isSome) →
  (Shut s C Γ → AtStep C a.transcript 2 → a.party ∈ C.t.testers → nth n C.no 5 = 0) →
  (Tests C → ∀ τ ∈ s.tags, τ.1 = a.party → C.Under τ.2.1 → C.at τ.2.1 < C.at a.transcript) →
  let P := C.flow g a.party a.transcript; let R := realGap s Γ (crowds s w ds) n
  let a' := (shift w (mask s Γ (crowds s w ds) n)).run a; let a'' := R.run a'
  (∀ f k, P.head g = .send f k → f.body a'.own.2 = f.body a.own.2 ∧ f.body a''.own.2 = f.body a.own.2) ∧
  (∀ key share, .store key share ∈ P.asks g → share a'.own.2 = share a.own.2 ∧
    share a''.own.2 = share a.own.2 + vanishing key.committee a.party • R.recs key.keyNo) ∧ (¬ Tests C → a' = a ∧ a'' = a)
def Draws : Prop := ∀ (G : Setup) g (s : State G) Γ w ds C (a : OnlineRun G) k (Φ : Z3 G → ℝ≥0∞), G.Ok → Good s Γ g w ds → ¬ Bad s Γ w ds →
  (crowds s w ds)[a.own.1]? = some C → Tests C → s.Reached C a.party a.transcript → AtStep C a.transcript k → k ∈ Icc 3 5 → drew s C.no k = none →
  (∀ z, Φ z ≤ 1) → let L (s : State G) (a : OnlineRun G) := fixed g (s.retag a k C.keyNo (C.record a.transcript) (C.sums a.transcript))
  avg (unif (Noise G)) (fun n => Φ (member s Γ w ds n)) + avg (L s a) (fun s' => pot s' Γ w ds) ≤
    avg (L s a) (fun s' => avg (unif (Noise G)) fun n => Φ (member s' Γ w ds n)) + pot s Γ w ds ∧
  ∀ n, L (ideal s Γ w ds n).2.1 a = (L s a).map (fun s' => (ideal s' Γ w ds n).2.1) ∧
    ∀ s' ∈ (L s a).support, mask s' Γ (crowds s' w ds) n = mask s Γ (crowds s w ds) n
def Lasts : Prop := ∀ (G : Setup) g (s : State G) Γ w ds n, G.Ok → Good s Γ g w ds →
  (member s Γ w ds n).2.1.seen = (ideal s Γ w ds n).2.1.seen ∧ (¬ Bad s Γ w ds → ¬ (member s Γ w ds n).2.1.Split)
def Laters : Prop := ∀ (G : Setup) (β : Type) g pad (F F' : β × Z3 G → ℝ≥0∞) s Γ w ds (x : OnlineMove G) (f : x.Reply → β), G.Ok → Local g pad →
  Bounds g F F' → Good s Γ g w ds → avg (unif (Noise G)) (fun n => let z := member s Γ w ds n
      avg (fixed g (State.answer (plainly pad) x z.2.1)) fun r => F (f r.1, z.1, r.2, false)) ≤
    avg (unif (Noise G)) (fun n => let z := ideal s Γ w ds n
      avg (fixed g (State.answer (ideally pad) x z.2.1)) fun r => F' (f r.1, z.1, r.2, false)) + pot s Γ w ds
def entered {β : Type} (η : Hooks G X) (F : β × Z3 G → ℝ≥0∞) (f : Response G → β) (I : SessionId G) (a : PrepRun G) (κ : PrepResult G) (z : Z3 G) : ℝ≥0∞ :=
  avg (fixed g (State.enter η (z.1.entryAt I a κ) z.2.1)) fun r => F (f r.1, z.1, r.2, false)
def Entries : Prop := ∀ (G : Setup) (β : Type) g pad (F F' : β × Z3 G → ℝ≥0∞) s Γ w ds f I a κ, G.Ok → Bounds g F F' → Good s Γ g w ds →
  Ready (virt w s) g s ds a κ I → avg (unif (Noise G)) (fun n => entered g (plainly pad) F f I a κ (member s Γ w ds n)) ≤
    avg (unif (Noise G)) (fun n => entered g (ideally pad) F' f I a κ (ideal s Γ w ds n)) + pot s Γ w ds
def Aims (aim : Aim G) : Prop := (∀ w a κ, ¬ a.transcript.task matches .batch .. → aim w a κ = World.ideal w a κ) ∧
  ∀ (w : World G) p a κ, aim { w with committed := p } a κ = aim w a κ
def Passes : Prop := ∀ (G : Setup) g (aim : Aim G) s Γ w₀ w ds a κ I (Φ Φ' : Z3 G → ℝ≥0∞) c, G.Ok → Aims aim → Good s Γ g w₀ ds →
  (virt w₀ s).Passing s.takes (virt w s) a κ I → w.committed = w₀.committed → w₀.committed.lookup I = none → w.Sound Task.plan a.transcript →
  let ds' := ds ++ [w.due a κ s]; let add (z : Z3 G) (v : Party G → OutputShares) : Z3 G := (z.1.with I v, z.2)
  (∀ Γ' v, Good s Γ' g (w.with I v) ds' → Ready (virt (w.with I v) s) g s ds' a κ I → pot s Γ' (w.with I v) ds' ≤ pot s Γ w₀ ds →
    avg (unif (Noise G)) (fun n => Φ (member s Γ' (w.with I v) ds' n)) ≤ avg (unif (Noise G)) (fun n => Φ' (ideal s Γ' (w.with I v) ds' n)) + c) →
  avg (unif (Noise G)) (fun n => avg (aim w a κ) fun x => avg (unif (Table G)) fun π => Φ (add (member s Γ w ds n) (w.added a κ x π))) ≤
    avg (unif (Noise G)) (fun n => avg (aim.untagged w a κ) fun x => avg (unif (Table G)) fun π => Φ' (add (ideal s Γ w ds n) (w.added a κ x π))) + c
def Retags : Prop := ∀ (G : Setup) (α : Type) g pad (aim : Aim G) (pay pay' : α → State G × Bool → ℝ≥0∞) A, G.Ok → Local g pad → Aims aim →
  (∀ a z, pay a z ≤ 1) → (∀ a s, pay a (s, true) = 0) → (∀ a s Γ w ds n, Good s Γ g w ds → ¬ Bad s Γ w ds →
    pay a (member s Γ w ds n).2 ≤ pay' a (ideal s Γ w ds n).2) →
  playOn g (plainly pad) aim pay A ≤ playOn g (ideally pad) aim.untagged pay' A + G.maxRuns / 2 ^ 337
end MoulinHelped.Adaptive.Tags
