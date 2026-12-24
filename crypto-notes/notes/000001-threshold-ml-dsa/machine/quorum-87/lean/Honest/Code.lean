import Honest.Stmt
import Moulin.Fits
import MoulinProg.OPickCode
/-! Honest sessions of the program text. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
noncomputable section

/-- A process: its store, its last reply less the public part of a stored share, its stored share, and whether all its calls were free of faults. -/
structure PartyCode where
  store : Store
  out : Bytes := []
  file : Option (Bytes × Bytes) := none
  clean : Prop := True
variable (O : Oracle)
/-- The entry e runs on the store. -/
def PartyCode.act (x : PartyCode) (e : Entry) (inp msg priv coins : Bytes) : PartyCode :=
  let l := marks O (JCode.entry e) [x.store.1, x.store.2, inp, msg, priv, coins]; let r := (replies l).headD ([], [])
  ⟨(stored l).getD x.store, if r.2 = [] then r.1 else r.1.drop 8813, if r.2 = [] then x.file else some (r.1.take 8813, r.2),
    x.clean ∧ Ev.fault ∉ l ∧ orderly l⟩

/-- A task for a crew: the numbers of the old and the new committee, the input of the start, and the sizes of the stores. -/
structure Job where
  C : Crew
  (old new : Num)
  inp : Bytes
  (a b : Nat)
namespace Job
variable (J : Job) (W : Num → Com) (o : Ops) (U : Setup)
/-- Key and secret of the party at place i, as make gives them; the keys of the old (false) and the new committee. -/
def made (i : Place) : Bytes × Bytes :=
  (replies (marks O (JCode.entry .make) [[], [], [], [], [], J.C.kem i ++ J.C.hedge i])).headD ([], [])
def keys (nw : Bool) (j : Nat) : Bytes := (J.made O (Fin.ofNat 256 (j + if nw then 128 else 0))).1
def entry (i : Place) : Entry :=
  match J.C.hd.kind with | .keygen => .keygen | .batch => .batch | .reshare => if 128 ≤ i.val then .join else .leave
def own (i : Place) : Num := if 128 ≤ i.val then J.new else J.old
def other (i : Place) : Num := if 128 ≤ i.val then J.old else J.new
def partySlot (i : Place) : Party := (J.own i, Fin.ofNat 128 i.val)
/-- Descriptions and stored share of the start at place i. -/
def added (i : Place) : Option (Bytes × Bytes) :=
  given W (J.partySlot i) (J.entry i) (J.own i) (J.other i) (J.keys O (128 ≤ i.val)) (J.keys O (i.val < 128)) (J.C.file i)
/-- A party encapsulates to a generated key that is blank. -/
def Blank : Prop := ∃ i ∈ (U.par J.C.hd).places, ∃ j ∈ keyPlaces (U.par J.C.hd) i, blankKey (Kem.keyGen (J.C.kem j)).1
/-- Each place takes the input as the task of the crew, with its stored share, the stores have room, and no key of the run is blank. -/
def Fit : Prop := IsBytes J.inp ∧ (fits U J.C.hd J.a J.b ∧ ¬ J.Blank U) ∧ ∀ i ∈ (U.par J.C.hd).places, i.val % 128 < (W (J.own i)).N ∧ (J.added O W i).isSome ∧
  (∀ y, J.C.file i = some y → FileOk W (J.partySlot i) y ∧ bytesOf y.name = J.inp.take 64) ∧
  taskOf (J.entry i) (i.val % 128) (J.own i) (J.other i) (W (J.own i)) (W (J.other i)) (J.C.file i) J.inp
    (Moulin.bound o (if J.entry i = .leave then comDescrOf W J.new (J.keys O true) else comDescrOf W (J.own i) (J.keys O (128 ≤ i.val)))) = some (J.C.hd, J.C.name)
def start (i : Place) : PartyCode := let x := (J.added O W i).getD ([], [])
  PartyCode.act O { store := (.replicate J.a 0, .replicate J.b 0) } (J.entry i) J.inp ((J.made O i).1 ++ x.1) ((J.made O i).2 ++ x.2)
    (bytesOf (J.C.seed i) ++ le 8 (J.C.per i))
/-- **The session of the program text** after the replies to n rounds, under the coordinator. -/
def run : Nat → (Place → PartyCode) × RS
  | 0 => (J.start O W, {})
  | n + 1 => let s := run n; let R := U.par J.C.hd
    let x := coordinator o U J.C.hd J.C.name J.C.salt (n + 1) s.2 fun i => (s.1 i).out
    (fun j => if (if n = 0 then j ∈ R.places else Hears R (n + 1) j) then (s.1 j).act O (if n = 0 then .first else .step) (x.2 j) [] [] []
      else { s.1 j with out := [] }, x.1)
/-- The stored shares of the specification as bytes. -/
def bytesOfFile (i : Place) (x : File) : Bytes × Bytes := (filePub W (J.partySlot i) x, fileSec W (J.partySlot i) x)
end Job

/-- A phase of the program text. -/
def phaseC (o : Ops) (R : Par) (rs : RS) (q : Req) (x : Place → PartyCode) : Said × (Place → PartyCode) :=
  drive o R rs q (fun y e inp msg => (y.act O e inp msg [] [], (y.act O e inp msg [] []).out)) x
/-- The processes after a batch and the requests l, in the program text and in the specification. -/
def Job.after (J : Job) (W : Num → Com) (o : Ops) (U : Setup) (l : List Req) : Place → PartyCode :=
  l.foldl (fun x q => (phaseC O o (U.par J.C.hd) (J.run O W o U 20).2 q x).2) (J.run O W o U 20).1
def Crew.after (C : Crew) (o : Ops) (U : Setup) (l : List Req) : Place → SP :=
  l.foldl (fun P q => (phase o U (U.par C.hd) (session o U C 20).rs q P).2) (session o U C 20).P

/-- The setting of all claims. -/
def Set (W : Num → Com) (h : ∀ d, (W d).Fit) (o : Ops) (J : Job) : Prop := Tied O o ∧ J.C.Sound (setup W h) ∧ J.Fit O W o (setup W h)
/-- **The program text follows the specification**: no fault, and the same replies, stored shares and state of the coordinator. -/
def FollowsC : Prop := ∀ O W h o J n, Set O W h o J → let U := setup W h; let c := J.run O W o U n; let s := session o U J.C n
  c.2 = s.rs ∧ ∀ i ∈ (U.par J.C.hd).places, (c.1 i).clean ∧ (c.1 i).out = outOf (s.out i) ∧ (c.1 i).file = (s.file i).map (J.bytesOfFile W i)
/-- The places G have reported the name y, and hold the stored shares fl. -/
def Reported (W : Num → Com) (J : Job) (G : List Place) (x : Place → PartyCode) (fl : Place → Option File) (y : Y) (k : Key) : Prop :=
  ∀ i ∈ G, (x i).clean ∧ (x i).out = bytesOf y ∧ (x i).store.1.take 2593 = 5 :: k.pk ∧
    ∃ F, fl i = some F ∧ FileOk W (J.partySlot i) F ∧ (x i).file = some (J.bytesOfFile W i F)
def KeygenC : Prop := ∀ O W h o J, Set O W h o J → J.C.hd.kind = .keygen →
  let U := setup W h; let R := U.par J.C.hd; let s := session o U J.C 28; let x := keyK R (J.C.lanes o U)
  ¬ KemErr o U J.C → ¬ FewK R (J.C.lanes o U) → rowL.KeyTest x → ¬ Wraps o R.S x (session o U J.C 23).P s.P →
  ∃ y k, Kept o R.S R.f s.file y k x ∧ Reported W J R.S (J.run O W o U 28).1 s.file y k
def ReshareC : Prop := ∀ O W h o J y k x, Set O W h o J → J.C.hd.kind = .reshare → J.C.hd.kh = some k → J.C.name = some y →
  let U := setup W h; let R := U.par J.C.hd; let s := session o U J.C 7
  Kept o R.S R.f J.C.file y k x → (∀ j ∈ R.N, J.C.file j = none) → ¬ KemErr o U J.C →
  ∃ y', Kept o (R.N.map (· - 128)) R.f' (fun i => s.file (i + 128)) y' k x ∧ Reported W J R.N (J.run O W o U 7).1 s.file y' k ∧
    ∀ i ∈ R.S, ((J.run O W o U 7).1 i).clean
def BatchC : Prop := ∀ O W h o J y k x, Set O W h o J → J.C.hd.kind = .batch → J.C.hd.kh = some k → J.C.name = some y →
  let U := setup W h; let R := U.par J.C.hd; let c := J.run O W o U 20
  Kept o R.places R.f J.C.file y k x → (side o U J.C.hd J.C.salt (J.C.rid o U)).wd 1 ≠ .none → ¬ FewP R (J.C.lanes o U) →
  (∀ i ∈ R.places, (c.1 i).clean) ∧ ∃ d a wh, Ready o U J.C.hd k x d a c.2 wh (J.C.after o U []) ∧
    (∀ i ∈ R.S, (J.C.after o U [] i).unused = R.codes c.2.cs) ∧
    Drawn R (J.C.lanes o U) c.2.cs d ∧ wh = loaded o U J.C.hd (J.run O W o U 19).2 (fun i => ((J.run O W o U 19).1 i).out) ∧
    ∀ i ∈ R.D, (J.C.after o U [] i).ω = J.C.dithers o U i
/-- The tests of Assemble on the response z, the offset κ and the challenge c. -/
def Tests (A : Mat) (k : Key) (wt : Nat → Nat → Int) (κ : Nat) (c : Sig.NP Int) (z : Nat → Fq) : Prop :=
  let zz := Sig.Assemble.zOf (polyQ z 0) (fun _ => 0) κ; let t1 := fun i => Sig.Assemble.ofInts fun j => k.t1 i j
  let w := Sig.Assemble.w1Of A wt κ; let hint := Sig.Assemble.hOf A t1 (Sig.Assemble.toq c) zz w
  Sig.Assemble.ShortZ zz ∧ Sig.Encode.weight hint ≤ 75 ∧
    ∀ i, i < 8 → ∀ j, j < 256 → Sig.Assemble.useHints A t1 (Sig.Assemble.toq c) zz hint i j = w i j
/-- **A phase of the program text**, after a batch and the requests l, at ready holders: the claims of Phase on the messages of the
program text. At the selected challenge Assemble returns a string, which is not empty if its tests hold, and which then passes the verifier
unless a stream runs out. -/
def PhaseC : Prop := ∀ O W h o J k x d a wh (l : List Req) (q : Req), Set O W h o J →
  let U := setup W h; let R := U.par J.C.hd; let rs := (J.run O W o U 20).2; let P := J.C.after o U l; let P' := J.C.after o U (l ++ [q])
  (∀ r ∈ l, r.Form R) → Ready o U J.C.hd k x d a rs wh P → Asked U J.C.hd q P →
  let s := phaseC O o R rs q (J.after O W o U l)
  (∀ i ∈ R.S, (s.2 i).clean) ∧ Ready o U J.C.hd k x d a rs wh P' ∧ Ends o R k x d a rs wh q s.1 P P' fun g c =>
    let wt := wtAt o R k rs wh q.I (psiOf o R rs q s.1) g
    ∃ σ, marks O JCode.j_asm [[], [], asmIn o R k rs wh q s.1 g c, q.M, [], []] = [.reply σ []] ∧
      (Tests (o.E.xa k.ρ) k wt (offsetOf o k q.M wt c) c (response o R rs q s.1 g) → σ ≠ []) ∧
      (σ = [] ∨ Gives O (Fips.verify k.pk q.M σ) (some true) ∨ Gives O (Fips.verify k.pk q.M σ) none) ∧
      ((∀ B, Gives O (Fips.expandA (rhoBytes k.ρ)) B → ∀ r ∈ B, 256 ≤ r.length) → σ ≠ [] → Gives O (Fips.verify k.pk q.M σ) (some true))
end
end Threshold.Moulin.Hon
