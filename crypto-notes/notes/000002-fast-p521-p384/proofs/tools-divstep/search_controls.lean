import NistP.Inversion.Tree
import NistP.Inversion.Sweep
import NistP.Inversion.CountDataHalf
/-!
Controls for the backward searches, outside the library:  lake lean tools-divstep/search_controls.lean

The search of `Tree.lean` ends in an exact test at step 0, so it has to accept the true worst case and refuse one step
fewer: for six rules, two starts and small sizes this is compared with a run over all inputs.  At full size it has to
agree with known counts, the states of slow runs have to survive every block, and normals made 1% tighter have to be refused.  The search of `Sweep.lean` refuses
counts that a slow input refutes; a certificate with a forged rate passes it and fails `Cert.check`.  No output but
the worst cases means that all controls hold.
-/
open NistP.Inversion NistP.Inversion.Tree

/-- The steps until `g = 0` (at most 80), and one more than the last count with `g ≠ 0` and `|f| ≥ 3`. -/
def late (r : Rule) (s : State) : Nat × Nat := Id.run do
  let mut s := s
  let mut u := 0
  for n in [0:80] do
    if s.g = 0 then return (n, u)
    if s.f.natAbs ≥ 3 then u := n + 1
    s := step (r n) s
  return (80, u)

def worst (r : Rule) (S : Start) : Nat × Nat := Id.run do
  let mut w := (0, 0)
  for h in [0:S.M / 2] do
    for g in [0:4 * h + 3] do
      if S.has (2 * h + 1) (g - (2 * h + 1)) then
        let l := late r ⟨S.y, 2 * h + 1, g - (2 * h + 1)⟩
        w := (max w.1 l.1, max w.2 l.2)
  return w

def rules : List (String × Rule) := [("half", halfDelta), ("one", oneDelta), ("three", periodThree),
  ("subtract", alwaysSubtract), ("mixed", halfDelta.append 7 periodThree), ("fifty", periodFifty)]

#eval show IO Unit from do
  for (name, r) in rules do
    for S in [.bits 5, .bits 8, .bits 10, ⟨1, 2 ^ 9, -1, 4, 12⟩] do
      let T : Tune := {P := 7, beta := 20, k := 4, p := 4, chunk := 20}
      let w := worst r S
      let ok := fun n q => (List.range 3).all (check T r S S.misses n q 1 3)
      IO.println s!"{name} {S.y} {S.M}: {w}"
      unless ok w.1 1 && ok w.2 3 && !ok (w.1 - 1) 1 && !ok (w.2 - 1) 3 do throw (.userError "control fails")

/-- Follow the run from `(f, g)` backwards through the blocks, dropping all other states: in how many arrays, that of
the ends included, is it missing? -/
def lostFrom (T : Tune) (r : Rule) (S : Start) (n : Nat) (f g : Int) : Nat :=
  let R := S.y.natAbs + n
  let (K, l) := build T R r S n
  let e := if (run r ⟨S.y, f, g⟩ n).f < 0 then -1 else 1
  let t := run r ⟨S.y, e * f, e * g⟩ n
  let a := (ends 1 K).filter (·.state R == t)
  ((blocks T n l).foldl (fun (a, j, c) B =>
    let j := j - B.levels.length
    let t := run r ⟨S.y, e * f, e * g⟩ j
    let a := (expandAll R B a).filter (·.state R == t)
    (a, j, c + 1 - a.size)) (a, n, 1 - a.size)).2.2

def lost (T : Tune) (r : Rule) (b n : Nat) (f g : Int) : Nat := lostFrom T r (.bits b) n f g

#guard 0 == lost {} halfDelta 384 883
  0xc43b2f75adcd37bdcfda76150c8b4e5f869406fd60797f41089ab548d493ca077a97848c36622e40b0bb5fb5fa21e463
  0xbf447e24b81983fbffb85091b8340b1a33ed7551a666d712c0fd7b7a7ff5b13cc1437870c7b7f2a3810942ef192214d6
#guard 0 == lost {} halfDelta 384 881
  0xc25b6259c6a07841003a94686619a59786563259960f829b4b333948d8e6acb3f95f5a6ca49b7cb5aba37d771ba6e5c5
  0xc0d2b408a961fb9b15719153d5df892161730210ed8fedbdcc05d7d74e77ee5cf0aad6534ac23ce662f02cf555abbdd4
#guard 0 == lost {P := 8, beta := 20} periodThree 384 997
  0xddfcb3db8242378d5dfe0ba02cd533e605e80c71176682d4a5af64c8140d759dc34f2928a8930cbfbe8422ca833b9c47
  0xda29f1497f38538c0f919d22e9934fab0450ddafafa3fcef2b54ebc52e0483a04a0f9e2f5fd538756eb13c9ba8577b10
#guard 0 == lost {P := 8, beta := 20} periodThree 521 1356
  0x1cf8ba18dd2a56ddc13517b3ed581c6b185745841f0e6ded02b5a7fc56801118a534d8434efd003c376cf4cdf5e4e9d6e44f38d48dcfe75aea353ba286d76740405
  0x16de4a25d480a259aa456d65a213bcad292a8aae02869164f8936dcbc13e5cb4352f79efda553f108f6a5cabd79c7a216799fc314eec78ce2ebbce3a68d99b6ed18
#guard 0 == lost {P := 8, beta := 20} periodFifty 521 1366
  0x1ea81199d90a4a51241a6d6d064fc548c617d66e31430022aec7b73f5a4e9ef0da6b019d5606981a7a18fc8a5323084628bea2226ef28cf2c4227587d7bc453aebf
  0x1b20a84b2c6886d794e406e1171351feae430a871863fdca0a14816d5315a9521cf94cdffe8a117e4c04fa3112f532e0ff8a7ad50c9606a58d4cb8f480fd3bee8c8
#guard 0 == lost {P := 8, beta := 20} (halfDelta.append 52 periodThree) 384 993
  0xb8328b34aefe96344c81a56db8420a4e78b82b313400684345737fc397e25dd7aed518c5f031d912f40503302e77f301
  0xb7b24ee1c99cfdc8adc2e7c8804439c826716e0d80ed90621f98fa48357c4ab25f139f9a00cfb27191842f7ff05c8d8a
#guard 0 == lostFrom {} halfDelta ⟨1, 2 ^ 521, -1, 65537, 196608⟩ 1195
  0x19e9756227e80c95b322942b9577eb256fdaae0502fcb2432d880b8cf1e52da4d92c438ff1a0588161c106d2326c2daeea1beddb97171332ae6384f2e2567118bdd
  0x8a27790a9cd45c1c4abdd9d2e3c6e0e0b306fddc09abbce3f6c1fa0e28b0363dbaf81965eaf1de080697f510dd451d4e9f4a265e1eab884ca874981bbf19d2bd1a
#guard 0 == lostFrom {} halfDelta ⟨1, 2 ^ 521, -1, 65537, 196608⟩ 1197
  0x1a7b64b29d10dacc0ab8243c1f89287caf9c0253d7a178a849cef8ed89b459f20afba4266692923675e0075439fcd864b4024efc7656f941de7c14967c7bc0d050d
  0x8c6d09ff94a0d80db80be4a80472c6b77fad7684e20af98a993ccf2bea9231ee1e5f7d65b5e2220ecd7123e4f7851edc89a64b3483c6699039589ce8c0b0bd3afa
-- the input of period three at 384 bits does not fit 383 bits: one of the 77 blocks has to drop it
#guard (fun c => 0 < c && c ≤ 77) <| lost {P := 8, beta := 20} periodThree 383 997
  0xddfcb3db8242378d5dfe0ba02cd533e605e80c71176682d4a5af64c8140d759dc34f2928a8930cbfbe8422ca833b9c47
  0xda29f1497f38538c0f919d22e9934fab0450ddafafa3fcef2b54ebc52e0483a04a0f9e2f5fd538756eb13c9ba8577b10

/-- How many proposed normals for counter 0 after 201 steps are valid when scaled by `c / 100`, and how many there are. -/
def scaled (c : Int) : Nat × Nat :=
  let K := (build {} 200 halfDelta (.bits 384) 200).1
  let p := K.points {} 200
  let cs := propose halfKind false 1 1e-7 (p (-1)) (p (-1)) (p 0)
  (cs.countP fun x => valid 200 24 halfKind K 0 ((x.a - 1073741824) * c / 100) ((x.b - 1073741824) * c / 100) x 1 K.rho, cs.size)

#guard (scaled 100).1 = (scaled 100).2 && (scaled 101).1 = 0 && 20 < (scaled 101).2
#guard checkBits {} halfDelta 256 590 1 0 1 0 && checkBits {} halfDelta 521 1198 3 0 1 0 && checkBits {} halfDelta 521 1200 1 0 1 0
#guard checkBits {} halfDelta 128 295 1 0 1 0 && !checkBits {} halfDelta 128 294 1 0 1 0 && !checkBits {} halfDelta 256 589 1 0 1 0

example : Half.cert.sweeps 256 589 4 1 300 = false := by decide +kernel
example : Half.cert.sweeps 521 1199 4 1 300 = false := by decide +kernel
example : Half.cert.sweeps 521 1197 7 3 300 = false := by decide +kernel
example : Half.cert.sweeps 521 1198 5 3 242 = false ∧ Half.cert.sweeps 521 1198 5 3 243 = true := by decide +kernel
def forged : Cert := {Half.cert with A := 1351500}
example : forged.sweeps 521 1199 4 1 300 = true ∧ forged.check = false := by decide +kernel
