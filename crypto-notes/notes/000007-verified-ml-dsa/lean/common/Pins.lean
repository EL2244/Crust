import Challenge
import Quant.Real.Embed
import Quant.PinDef
import Target.PinNums
import Signer.View
import Timing.Leaky
import Pins.Paths
import Pins.Textbook
import Pins.Broken
import Pins.Lattice
import Pins.Echo
import Pins.Views
import Pins.LayoutDef
import Pins.SpinDef
import Pins.SignerDef
/-! Claims that fix what the definitions under the results mean, show that premises are met, and show that broken signers fail. -/
namespace MlDsa.Claim
open Skel Skel.Q Skel.QL Lang Processor Signer Classical
open OnProgram (entry entries)
open Problems (bytesOf)

/-! ### The game: its rules stated a second time, the textbook game inside it, and the size of the bound -/
/-- An X as in unforgeable, which counts a call that never ends as a fault. All such X give the same chance of a forgery. -/
def playable : Prop := let X := Finite.calls (signer entry) entry
  Plays (signer entry) entry X ∧ Strict (signer entry) entry X ∧ ∀ X', Plays (signer entry) entry X' →
    ∀ strong A, A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 → succ X' strong A = succ X strong A
/-- A budget bounds the sum of the costs along each path. -/
def budget : Prop := ∀ {Q A α : Type} [Nonempty A] (c : Q → Nat) (T : Prog Q A α) n, T.Budget c n ↔ ∀ l, Asks T l → (l.map c).sum ≤ n
/-- What each command costs, and when it is admitted. -/
def costs : Prop := ∀ x (c : Cmd), let (off, ok) := (unfit (signer entry) entry x c, x.2.Ok (signer entry x.1) entry)
  match c with
  | .xof _ => (c.isXof, c.isMake, c.isSign) = (1, 0, 0) ∧ off = 0
  | .expose _ => (c.isXof, c.isMake, c.isSign) = (0, 0, 0) ∧ off = 0
  | .make => (c.isXof, c.isMake, c.isSign) = (0, 1, 0) ∧ (off = 0 ↔ ok)
  | .again _ => (c.isXof, c.isMake, c.isSign) = (0, 0, 1) ∧ (off = 0 ↔ ok)
  | .sign _ _ _ m _ => (c.isXof, c.isMake, c.isSign) = (0, 0, 1) ∧ (off = 0 ↔ ok ∧ m.length ≤ 2 ^ 31)
/-- The game reads the first reply of a call. -/
def firstReply : Prop := ∀ u v p s, (∀ p s, .reply p s ∉ u) → reply (u ++ .reply p s :: v) = (p, s)
/-- Answer and next world of each command. A new seed is uniform. -/
def commands : Prop := ∀ O (run : Exec) (w : Signer.World), let after (l : Signer.Events) := w.fault || decide (.fault ∈ l)
  (∀ p, Gives O (step run w (.xof p)) (.y (O p), w)) ∧
  (∀ F : Seed → Signer.Events, (∀ ξ, Gives O (run .keygen [[], [], [], bytesOf ξ]) (F ξ)) → ∀ ξ,
    ((step run w .make).run (fixed O) ()).Pr (·.1 = (.seen ((F ξ).map outside),
      ⟨w.seeds ++ [bytesOf ξ], w.keys ++ [reply (F ξ)], w.log, w.exposed, after (F ξ)⟩)) = 1 / 2 ^ 256) ∧
  (∀ g quick ext m rnd pk sk l, w.keys[g]? = some (pk, sk) → pk ≠ [] → Gives O (run (.sign quick ext) [[], m.nat, sk, bytesOf rnd]) l →
    Gives O (step run w (.sign g quick ext m rnd)) (.seen (l.map outside), ⟨w.seeds, w.keys, (g, ext, m.nat, (reply l).1) :: w.log, w.exposed, after l⟩)) ∧
  (∀ g ξ l, w.seeds[g]? = some ξ → Gives O (run .keygen [[], [], [], ξ]) l →
    Gives O (step run w (.again g)) (.seen (l.map outside), ⟨w.seeds, w.keys, w.log, w.exposed, after l⟩)) ∧
  ∀ g ξ pk sk, w.seeds[g]? = some ξ → w.keys[g]? = some (pk, sk) →
    Gives O (step run w (.expose g)) (.seen [.reveal (ξ ++ sk)], ⟨w.seeds, w.keys, w.log, g :: w.exposed, w.fault⟩)
/-- When a forgery wins. -/
def verdict : Prop := ∀ O strong g (M σ : Octets) (w : Signer.World) tr μ v, let pk := (w.keys.getD g ([], [])).1
  Gives O (hash .shake256 pk 64) tr → Gives O (hash .shake256 (tr ++ M.nat) 64) μ → Gives O (Fips.verify pk M.nat σ.nat) v →
  Gives O (won strong (g, M, σ) w) (decide (w.fault ∨ v ≠ some false ∧ g ∉ w.exposed ∧
    ∀ σ', (g, false, M.nat, σ') ∈ w.log ∨ (g, true, μ, σ') ∈ w.log → strong ∧ σ' ≠ σ.nat))
/-- Each failure counts in the games of answers, permutationAnswers and complete. -/
def failures : Prop := ∀ O,
  (∀ (M : Octets) (w : Signer.World), let pk g := (w.keys.getD g ([], [])).1
    let bad g m σ := Params.signs m ∧ ¬ Gives O (Fips.verify (pk g) m σ) (some true)
    (w.fault ∨ (∃ k ∈ w.keys, k.1 = []) ∨ (∃ g m σ, (g, false, m, σ) ∈ w.log ∧ bad g m σ) ∨ ∃ g μ σ, (g, true, μ, σ) ∈ w.log ∧
      (μ.length = 64 ∧ σ = [] ∨ Gives O (do hash .shake256 ((← hash .shake256 (pk g) 64) ++ M.nat) 64) μ ∧ bad g M.nat σ)) →
    Gives O (lost M w) true) ∧
  (∀ w : Signer.World, (w.fault ∨ (∃ k ∈ w.keys, k.1 = []) ∨
    ∃ g ext m, (g, ext, m, []) ∈ w.log ∧ if ext then m.length = 64 else Params.signs m) → empty w) ∧
  ∀ A : Bytes × Bytes → Bytes × Seed, ((trial fun k => .ret (A k)).run (fixed O) ()).Pr (·.1) =
    (Problems.unifT Seed).Pr fun ξ => ¬ ∃ k, Gives O (Fips.keyGen (bytesOf ξ)) (some k) ∧ (Params.signs (A k).1 →
      ∃ σ, Gives O (Fips.sign k.2 (A k).1 (bytesOf (A k).2)) (some σ) ∧ Gives O (Fips.verify k.1 (A k).1 σ) (some true))
/-- Answers of the oracles are uniform, independent at two points, and the same at one point. -/
def oracle : Prop := ∀ run p p' y y',
  wins (step run) {} (fun r _ => .ret (r = (Ans.y y, Ans.y y'))) (.ask (.xof p) fun a => .ask (.xof p') fun b => .ret (a, b)) =
    if p = p' then if y = y' then 1 / 2 ^ 512 else 0 else 1 / 2 ^ 1024
/-- A forger in the textbook game for Algorithms 6 to 8 wins at least as often against each binary, within the same budgets. -/
def textbook : Prop := ∀ X, Plays (signer entry) entry X → ∀ i H, Shell.Ok (signer entry i) entry H → ∀ strong quick (A : Textbook.Adv) q n,
  (∀ pk, (A pk).Budget Textbook.hashes q ∧ (A pk).Budget Textbook.signs n ∧ (A pk).Budget Textbook.long 0) →
  let A' := Textbook.plays (i, H) quick A
  Textbook.succ strong A ≤ succ X strong A' ∧ A'.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 ∧
    A'.Budget (·.1.isXof) q ∧ A'.Budget (·.1.isMake) 1 ∧ A'.Budget (·.1.isSign) n
/-- A signer whose keys have t₁ = 0 and whose signatures are empty loses after n keys and the commands l, whenever the rules let it. -/
def weakKey : Prop := ∀ strong g n (M : Octets) (l : List Cmd), M ≠ [] → (∀ c ∈ l, c ≠ .make ∧ ∀ g q m r, c ≠ .sign g q true m r) →
  succ (broken Weak.key) strong (sends (forge M) g M (.replicate n .make ++ l)) =
    if g < n ∧ .expose g ∉ l ∧ (strong ∨ ∀ q r, .sign g q false M r ∉ l) then 1 else 0
section
open Witness (echo dry zero thief stolen)
/-- Under echo, a signer that shows its key in one command, as leakage, as a reveal or as lengths, loses to the thief. If it shows
nothing, the thief fails. -/
def shownKey : Prop := ∀ strong (M : Octets), M ≠ [] → ∀ c ∈ [Cmd.make, .again 0, .sign 0 false false (0 :: M) fun _ => 0], let A := thief c M
    (∀ ch ∈ [Ev.leak, .reveal, (.hash .shake256 · 0)], stolen ch strong A = 1) ∧ stolen (fun _ => .leak []) strong A = 0 ∧
    A.Budget (·.1.isXof) (2 ^ 17) ∧ A.Budget (·.1.isMake) 2 ∧ A.Budget (·.1.isSign) 1
end
section
open Signer.Test
/-- Over random oracles, a signer that shows its key loses to the thief, except with chance 2^-trialBits. -/
def leaking : Prop := ∀ strong (M : Octets) (rnd : Seed), Params.signs M.nat →
  1 - 1 / 2 ^ Params.trialBits ≤ succ Test.leaky strong (thief () M (bytesOf rnd))
/-- A signer without keys, and one whose signatures are empty or one byte long, lose the game of answers. -/
def silent : Prop :=
  1 ≤ wins (fun w c => step ((fun (_ : Unit) _ _ => .ret [.reply [] []]) c.2) w c.1) {} lost (.ask (.make, ()) fun _ => .ret []) ∧
  ∀ (σ : Bytes) ext (M : Octets) rnd, σ.length ≤ 1 → Params.signs M.nat →
    1 ≤ wins (fun w c => step (mute σ c.2) w c.1) {} lost (once () ext M rnd)
/-- The bounds of complete, for M' and rnd chosen without queries, and of answers. At ML-DSA-44 the latter passes 1 at 2^47 calls
or 2^65 queries on 2^10 keys, at 2^57 calls or 2^75 queries on one key, and at 2^29 keys alone. At each set it passes 1 at 2^54 keys. -/
def rare : Prop :=
  (Complete → ∀ A, (∀ k, (A k).Budget (fun _ => 1) 0) → ((trial A).run (lazy (FinSum.univ Problems.Y)) []).Pr (·.1) ≤ 1 / 2 ^ Params.trialBits) ∧
  (∀ {X : Type} (run : X → Exec) off, Answers run off → ∀ (A : Prog (Cmd × X) Ans Octets) q k n, A.Budget (fun c => off c.2 c.1) 0 → A.Budget (·.1.isXof) q →
    A.Budget (·.1.isMake) k → A.Budget (·.1.isSign) n → wins (fun w c => step (run c.2) w c.1) {} lost A ≤ miss q k n) ∧
  miss 0 1 1 ≤ 1 / 2 ^ Params.firstBits ∧ miss (2 ^ Params.many) (2 ^ 10) (2 ^ Params.many) ≤ 1 / 2 ^ Params.manyBits ∧
  (Params.k = 4 → 1 ≤ miss 0 (2 ^ 10) (2 ^ 47) ∧ 1 ≤ miss (2 ^ 65) (2 ^ 10) 0 ∧ 1 ≤ miss 0 1 (2 ^ 57) ∧ 1 ≤ miss (2 ^ 75) 1 0 ∧
    1 ≤ miss 0 (2 ^ 29) 0) ∧ 1 ≤ miss 0 (2 ^ 54) 0
/-- The terms of Bound, BoundQ and SecureC for 2^10 keys and 2^64 calls. Summed over the keys, they stay below 1 up to these counts of
queries and not beyond. Those of SecureC pass 1 at 2^146 queries, however few of them are in superposition. -/
def reach : Prop := (∀ {X : Type} (run : X → Exec) off strong q,
    (∀ ε P, Bound run off ε P → ∀ A, A.Budget (fun c => off c.2 c.1) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) (2 ^ 10) →
      A.Budget (·.1.isSign) (2 ^ 64) → succ run strong A ≤ lsum (List.range (2 ^ 10)) fun g => ε A g (all q (2 ^ 10) (2 ^ 64)) strong + rest q) ∧
    ∀ ε P, BoundQ run off ε P → ∀ G A x, Quant.Plain A → A.Budget (fun c => off c.2 c.1) 0 0 → A.Budget (·.1.isXof) 1 q →
      A.Budget (·.1.isMake) 0 (2 ^ 10) → A.Budget (·.1.isSign) 0 (2 ^ 64) → succ run strong (A.den fun U => (lift U).mapQ (·, x)) ≤
        lsum (List.range (2 ^ 10)) fun g => 2 * (1 + 1 / 2 ^ 60) * ε G A g (all q (2 ^ 10) (2 ^ 64)) strong + restQ q) ∧
  (2 ^ 10 * rest (2 ^ 240) ≤ 1 / 2 ^ 4 ∧ 1 ≤ 2 ^ 10 * rest (2 ^ 245) ∧ 2 ^ 10 * restQ (2 ^ 96) ≤ 1 / 2 ^ 50 ∧ 1 ≤ 2 ^ 10 * restQ (2 ^ 122)) ∧
  (∀ {X : Type} (run : X → Exec) off red (x : X), SecureC run off red → ∀ strong G A q s, s ≤ q → Quant.Plain A →
    A.Budget (fun c => off c.2 c.1) 0 0 → A.Budget (·.1.isXof) 1 q → A.Budget (fun _ => 0) 1 s → A.Budget (·.1.isMake) 0 (2 ^ 10) →
    A.Budget (·.1.isSign) 0 (2 ^ 64) → Sig.Real.ofRat (succ run strong (QP.den (R := G) (fun U => (lift U).mapQ (·, x)) A)) ≤
      rsum (List.range (2 ^ 10)) fun g => .ofRat (2 * (1 + 1 / 2 ^ 60)) * (red _ (toComplex A).real g).adv strong + .ofRat (restC q s)) ∧
  2 ^ 10 * restC (2 ^ 140) (2 ^ 64) ≤ 1 / 2 ^ 16 ∧ 1 ≤ 2 ^ 10 * restC (2 ^ 146) 0
end
/-- The bound for 2^64 queries, 2^10 keys and 2^64 calls. -/
def levels : Prop := ∀ X, Plays (signer entry) entry X → ∀ strong A, A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 →
  A.Budget (·.1.isXof) (2 ^ 64) → A.Budget (·.1.isMake) (2 ^ 10) → A.Budget (·.1.isSign) (2 ^ 64) →
  succ X strong A ≤ lsum (List.range (2 ^ 10)) (fun g => (reduceM entry (binShows entry) A g).adv strong + 1 / 2 ^ Params.level) ∧
    ∀ g sb M t, ((reduceM entry (binShows entry) A g).solve sb M t).Budget (fun _ => 1) (2 ^ 84)

/-! ### The lattice problems, over the integers -/
section
open Problems (Mat Sb Sol Env Y matLaw flatT keyLaw unifT advMLWE succSTM bytesOf)
open Lattice Params
/-- The matrix, t and the key are uniform. -/
def laws : Prop :=
  (∀ A₀ : Mat, matLaw.Pr (fun A => ∀ i < k, ∀ m < l, A i m = A₀ i m) = 1 / (q : Rat) ^ (256 * (k * l))) ∧
  (∀ t₀ : List Modular.Fq, t₀.length = 256 * k → flatT.Pr (· = t₀) = 1 / (q : Rat) ^ (256 * k)) ∧
  (∀ s₀, Small η (256 * (l + k)) s₀ → keyLaw.Pr (fun s => ∀ n < 256 * (l + k), s n = s₀ n) = 1 / (2 * η + 1 : Nat) ^ (256 * (l + k))) ∧
  ∀ (α : Type) [FinSum.FinT α] (a : α), (unifT α).Pr (· = a) = 1 / (FinSum.card α : Rat)
/-- MLWE: A s₁ + s₂ against uniform. Without t the advantage is 0, and exhaustive search comes within 2^-256 of 1. -/
def learning : Prop :=
  (∀ D, advMLWE D = matLaw.E fun A => keyLaw.E (fun s => (D A (sample A s)).Pr id) - flatT.E fun t => (D A t).Pr id) ∧
  (∀ D : Mat → Skel.Dist Bool, advMLWE (fun A _ => D A) = 0) ∧
  1 - 1 / 2 ^ 256 ≤ advMLWE fun A t => .pure (∃ s, Small η (256 * (l + k)) s ∧ t = sample A s)
/-- MSIS, the sum of the advantages, and the count of queries. -/
def shortVector : Prop :=
  (∀ B, succMSIS B = matLaw.E fun A => (B A).Pr fun x => (∃ n < 256 * (l + k), x n ≠ 0) ∧ Small ζstar (256 * (l + k)) x ∧
    ∀ i < k, ∀ j < 256, (times A x i j + x (256 * (l + i) + j)) % q = 0) ∧ 4 * ζstar < q ∧
  (∀ B : Signer.Red, B.adv false = advMLWE B.dist + succSTM B.solve ∧ B.adv true = B.adv false + succMSIS B.short) ∧
  ∀ a b n, all a b n = a + perCall * (b + n + 1)
/-- SelfTargetMSIS: the equation, the game, and the challenge as SampleInBall of FIPS 204. -/
def selfTarget : Prop :=
  (∀ A t c (x : Sol), x.Ok A t c ↔ (∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j * (2 * γ₂) < q - 1) ∧ Small ζ (256 * l) x.z ∧ Small ζ (256 * k) x.e ∧
    ∀ i < k, ∀ j < 256, (times A x.z i j - conv c.coeff (fun n => (t.getD (256 * i + n) 0).val) j + x.e (256 * i + j) - 2 * γ₂ * x.w1 i j) % q = 0) ∧
  (∀ B, succSTM B = (unifT Sb).E fun sb => matLaw.E fun A => flatT.E fun t => ((B sb A t).run (lazy (FinSum.univ Y)) []).E fun (x, T) =>
    (lazy (FinSum.univ Y) T (x.μ ++ Sig.Encode.w1Encode x.w1)).Pr fun (y, _) => x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y)) ∧
  ∀ O (E : Env) (y : Y), let c := (bytesOf y).take hashBytes
    Gives O (hash .shake256 c ballBytes) (bytesOf (E.sb fun i => y (.ofNat 64 i))) → Gives O ((Fips.sampleInBall c).map (.ofCoeffs ·.1)) (E.chal y)
/-- It is rarely won without a query, and the key gives a solution for each challenge. -/
def selfTargetEnds : Prop :=
  (∀ B, (∀ sb A t, (B sb A t).Budget (fun _ => 1) 0) → succSTM B ≤ 1 / 2 ^ (11 * k)) ∧
  ∀ A s (E : Env) y μ, Small η (256 * (l + k)) s → let cs := fun n => conv (E.chal y).coeff (fun j => s (256 * (n / 256) + j)) (n % 256)
    Sol.Ok A (sample A s) (E.chal y) ⟨μ, fun _ _ => 0, cs, fun n => cs (256 * l + n)⟩
end

/-! ### The reductions -/
/-- If the adversary hands in no signature, all advantages are 0. -/
def unsolved : Prop := ∀ A, Cover.Rets (·.2.2 = []) A → ∀ g strong, (reduceM entry (binShows entry) A g).adv strong = 0
/-- The solvers find nothing themselves. A solution of SelfTargetMSIS has z and w1 of the forgery, the distinguisher says true just for
a solution under the value of H at its point, and a short vector is 0 or starts with the difference of the forged z and a simulated one, which is drawn without M and t. -/
def extracted : Prop := ∀ E M t,
  (∀ (P : Octets → Prop) g sb, let Q (x : Problems.Sol) := ∃ σ, P σ ∧ x.z = Problems.sigFlat σ.nat
    (∀ A, Cover.Rets (P ·.2.2) A → Cover.Rets Q ((reduceM entry (binShows entry) A g).solve sb M t)) ∧
    ∀ A, Cover.Rets (P ·.2.2) A → Cover.Rets Q ((Leaky.reduce A g).solve sb M t)) ∧
  (∀ g r, (only g r).2 = r.1.2) ∧
  (∀ ρ r, Cover.Rets (fun x => x.z = Problems.sigFlat r.1.2.2.nat ∧ Problems.sigW1 E ⟨ρ, t⟩ r.1.2.2.nat = some x.w1) (claim E ⟨ρ, t⟩ r)) ∧
  (∀ O r, Gives O (free E M t r) (decide (look r.2.ov (solPt r.1) = none ∧ r.1.Ok M t (E.chal (O (solPt r.1)))))) ∧
  (∀ r, gap E M t r = (fun _ => 0) ∨ ∃ e ∈ r.2, ∀ n < Params.cols, gap E M t r n = r.1.z n - e.2.getD n 0) ∧
  ∀ l, (∀ p, Cover.Rets (·.2 = l) (simStep M E.chal t l (.inl p))) ∧ ∀ q (σ : Type) (st : Step σ XQ Problems.Y) s (f : List (List Int) → Rat),
    ((simStep M E.chal t l (.inr q)).run st s).E (fun r => f (r.1.2.map (·.2))) =
      (passLaw q.b).E fun z => f (Problems.tab Params.cols z :: l.map (·.2))
/-- Reads and hash calls are counted, an entry is drawn once, programs with other results are not alike, and the clock of erasedCost
counts the turns of a loop whose length is revealed. -/
def reading : Prop := (∀ j p c, (Lazy.Few c (Reads.read j) ↔ 1 ≤ c) ∧ (Lazy.Few c (Reads.up (.ask p .ret)) ↔ 1 ≤ c)) ∧
  (∀ (law : Nat → Skel.Dist Nat) j, Reads.drawn law ((Reads.read j : Reads Nat Nat Unit Unit Nat).bind fun x => (Reads.read j).map (x, ·)) =
    .coin (law j) fun x => .ret (x, x)) ∧
  (∀ a b : Nat, (Prog.ret a : Prog Unit Unit Nat).Alike (.ret b) ↔ a = b) ∧
  ∀ n < 256, Proc.erasedWork (fun _ _ => 0) ⟨⟨"", 0, [⟨"n", .u8, .pub⟩, ⟨"i", .u8, .pub⟩], [], []⟩,
    .seq (.reveal 0 (.lit 0)) (.for 1 (.lit 0) (.var 0) .skip), .lit 0⟩ [] [[n]] = 7 + 2 * n
/-- The two tests of the reductions that range over infinite or whole types are bounded on what they are given: a claimed solution solves
the instance for the c~ of the forgery, so its w1 is in range, and a call of the tables in superposition is a permutation of basis states. -/
def boundedTests : Prop := (∀ E k r, Cover.Rets (·.Ok (E.xa k.ρ) k.t (E.sib (Sig.Encode.sigC r.1.2.2.nat))) (claim E k r)) ∧
  ∀ (G : Reg XQ Problems.Y) E pad u (k : QP G Cmd Ans Forgery), ∃ I : Ins (reg G) Unit,
    land E pad (.qry u k) = .meas I (fun _ => .qry [] (land E pad k)) ∧ I.l = [()] ∧
    ∀ v, (reg G).app (I.M ()) v = fun b => v ((Orc.known E pad (G.pt b)).elim b (G.act · b))

/-! ### The quantum model -/
/-- Matrices form an instrument if they do not add weight. After an instrument I and one call, a measurement gives o and b with the
squared amplitude as the chance. A budget bounds the cost of every path, and Plain says that no path has a call with a list. -/
def modelQ : Prop := ∀ {X Y Q A : Type} [DecidableEq X] [Nonempty A] (R : Reg X Y),
  (∀ {β : Type} (l : List β) M, (∃ I : Ins R β, I.l = l ∧ I.M = M) ↔
    ∀ v : R.B → Rat, (lsum l fun o => lsum R.uB fun b => lsum R.uB (fun c => M o b c * v c) ^ 2) ≤ lsum R.uB fun b => v b ^ 2) ∧
  (∀ {β σ : Type} (I : Ins R β) u h v (st : Step σ Q A) s (f : β × R.B → Rat), R.nrm v = 1 →
    ((QP.born h (.meas I fun o => .qry u (.meas (Quant.basis R) fun b => .ret (o, b))) v).run st s).E (fun r => f r.1) =
      lsum I.l fun o => lsum R.uB fun b =>
        lsum R.uB (fun c => I.M o (R.act ((look u (R.pt b)).getD (h (R.pt b))) b) c * v c) ^ 2 * f (o, b)) ∧
  ∀ {α : Type} (T : QP R Q A α), (∀ c cq n, T.Budget c cq n ↔ ∀ l, Quant.Path false T l → (l.map (Sum.elim c fun _ => cq)).sum ≤ n) ∧
    ∀ {G : Reg X Problems.Y} (T : QP G Q A α), Quant.Plain T ↔ ∀ l, Quant.Path true T l → ∀ u, .inr u ∈ l → u = []
/-- In the game of any signer, one call in superposition finds the parity of two values of the game's oracle. Without such a call,
and with one classical query or none, the chance is 1/2 at most. A classical adversary keeps its budgets and its chance. -/
def superposed : Prop := ∀ {X : Type} (run : X → Exec) x, let l := fun U => (lift U).mapQ (·, x)
  (∀ p, p false ≠ p true →
    Quant.Plain (deutsch p x) ∧ (∀ c cq, c (.expose 1, x) = 0 → (deutsch p x).Budget c cq cq) ∧ tells run p ((deutsch p x).den l) = 1 ∧
    ∀ G (T : QP G (Cmd × X) Ans Bool), T.Budget (·.1.isXof) 1 0 ∨ T.Budget (·.1.isXof) 2 1 → T.Budget (·.1.isMake) 0 0 →
      T.Budget (·.1.isSign) 0 0 → tells run p (T.den l) ≤ 1 / 2) ∧
  ∀ G P, let T : QP G (Cmd × X) Ans Forgery := .ofProg P
    Quant.Plain T ∧ (∀ c cq n, T.Budget c cq n ↔ P.Budget c n) ∧ ∀ strong, succ run strong (T.den l) = succ run strong P
/-- A quantum solver has one random oracle on its points. For SelfTargetMSIS the judge reads it at the inputs of H. Classical
solvers keep their laws. -/
def solversQ : Prop := ∀ B : QRed, let O : Sys B.X Problems.Y := ⟨_, .pure [], lazy (FinSum.univ _)⟩
  (∀ hp : Bytes → B.X, (∀ p x, B.inH p = some x ↔ p = hp x) → ∀ sb M t (judge : Problems.Sol → Prog Bytes Problems.Y Bool),
    (((B.den.solve sb M t).bind judge).out Problems.sysH).Pr id =
      ((((B.solve sb M t).den id).bind fun x => (judge x).mapQ hp).out O).Pr id) ∧
  (∀ M t, B.den.dist M t = ((B.dist M t).den id).out O) ∧ (∀ M, B.den.short M = ((B.short M).den id).out O) ∧
  (∀ {α : Type} (P : Prog B.X Problems.Y α), (((QP.ofProg P : QP B.R _ _ _).den id).out O).Eqv (P.out O)) ∧
  ∀ p x, inH p = some x ↔ p = hpt x
/-- What SecureQ gives: the queries of the solvers for an adversary that makes q calls in superposition, the terms and queries at
2^10 keys and 2^64 queries and calls, and a large advantage against a signer that one call in superposition breaks, also in the form
with one oracle. -/
def countedQ : Prop :=
  (∀ {X : Type} (run : X → Exec) off red (x : X), SecureQ run off red →
    (∀ G q g M t sb, let B := red G (Quant.calls (.ofProg .fail) q) g
      (B.short M).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧ (B.dist M t).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧
        (B.solve sb M t).Budget (fun _ => 1) 1 (q + 2 ^ 19)) ∧
    ∀ strong G A, Quant.Plain A → A.Budget (fun c => off c.2 c.1) 0 0 → A.Budget (·.1.isXof) 1 (2 ^ 64) →
      A.Budget (·.1.isMake) 0 (2 ^ 10) → A.Budget (·.1.isSign) 0 (2 ^ 64) → succ run strong (A.den fun U => (lift U).mapQ (·, x)) ≤
        lsum (List.range (2 ^ 10)) (fun g => 2 * (1 + 1 / 2 ^ 60) * (red G A g).den.adv strong + 1 / 2 ^ 124) ∧
      ∀ g M t sb, ((red G A g).solve sb M t).Budget (fun _ => 1) 1 (2 ^ 84)) ∧
  (∀ {X : Type} U F (run : X → Exec) off red (x : X), Std.SecureQ U F run off red → ∀ G q g,
    Target.CountedQ U (all q 0 0) (red G (Quant.calls (.ofProg .fail) q) g).toQRed) ∧
  ∀ p, (∀ red strong, SecureQ (fragile p) (fun _ _ => 0) red → 99 / 100 ≤ (red _ (breaker p) 0).den.adv strong) ∧
    (¬ SecureQ (fragile p) (fun _ _ => 0) fun G _ _ => idle G) ∧
    ∀ U F red strong, Std.SecureQ U F (fragile p) (fun _ _ => 0) red → let B := red _ (breaker p) 0
      99 / 100 ≤ Std.adv B.den (Target.termQ U F Target.zeta (all 1 1 0) B.toQRed) strong
/-- On rational amplitudes, budgets, chances, reductions and advantages are those of unforgeableQ and leakyQ. The matrix i keeps the norm
and has the square -1. -/
def complexModel : Prop := ∀ G : Reg XQ Problems.Y,
  (∀ {X : Type} (run : X → Exec) strong x (A : QP G (Cmd × X) Ans Forgery), (Quant.PlainC (toComplex A) ↔ Quant.Plain A) ∧
    (∀ c cq n, ((toComplex A).Budget c cq n ↔ A.Budget c cq n) ∧ ((toReal A).Budget c cq n ↔ A.Budget c cq n)) ∧
    Amplitudes.oddsC (fun w c => step (run c.2) w c.1) {} (won strong) (fun U => (lift U).mapQ (·, x)) (toComplex A) =
      .ofRat (succ run strong (A.den fun U => (lift U).mapQ (·, x)))) ∧
  (∀ A g strong, (Real.reduceM entry (binShows entry) G (toReal A) g).adv strong =
    .ofRat ((reduceMQ entry (binShows entry) G A g).den.adv strong)) ∧
  (∀ A g strong, (Real.reduceLeaky G (toReal A) g).adv strong = .ofRat ((Leaky.reduceQ G A g).den.adv strong)) ∧
  ∀ v : VC G, let i := appC (fun _ _ => 0) (unit G); i (i v) = (fun b => - v.1 b, fun b => - v.2 b) ∧ nrmC (i v) = nrmC v
/-- What SecureC gives on rational adversaries, as in countedQ but with 2^100 queries, of which 2^64 are calls in superposition.
The solvers then make at most 2^64 such calls, and 2^65 after the step to one oracle. Complex matrices form an instrument if they do not add weight, a factor i on the state does not change a run, and
T.real runs as T. -/
def countedC : Prop :=
  (unforgeableC → ∀ G (A : CP G _ _ _) (x : Bool × Shell Entry), Quant.PlainC A → A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 0 →
    A.Budget (·.1.isXof) 1 (2 ^ 100) → A.Budget (fun _ => 0) 1 (2 ^ 64) → A.Budget (·.1.isMake) 0 (2 ^ 10) → A.Budget (·.1.isSign) 0 (2 ^ 64) →
    ∀ g W, (Target.Real.reduce (Target.small Target.known) (Real.reduceM entry (binShows entry) _ A.real g) W).Budget (fun _ => 0) 1 (2 ^ 65)) ∧
  (∀ {X : Type} (run : X → Exec) off red (x : X), SecureC run off red →
    (∀ G q g M t sb, let B := red _ (toComplex (Quant.calls (.ofProg .fail) q : QP G _ _ _)).real g
      (B.short M).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧ (B.dist M t).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧
        (B.solve sb M t).Budget (fun _ => 1) 1 (q + 2 ^ 19)) ∧
    ∀ strong G A, Quant.Plain A → A.Budget (fun c => off c.2 c.1) 0 0 → A.Budget (·.1.isXof) 1 (2 ^ 100) →
      A.Budget (fun _ => 0) 1 (2 ^ 64) → A.Budget (·.1.isMake) 0 (2 ^ 10) → A.Budget (·.1.isSign) 0 (2 ^ 64) →
      Sig.Real.ofRat (succ run strong (QP.den (R := G) (fun U => (lift U).mapQ (·, x)) A)) ≤ rsum (List.range (2 ^ 10)) (fun g =>
        .ofRat (2 * (1 + 1 / 2 ^ 60)) * (red _ (toComplex A).real g).adv strong + .ofRat (1 / 2 ^ 124)) ∧
      ∀ g M t sb, let B := red _ (toComplex A).real g
        (B.short M).Budget (fun _ => 0) 1 (2 ^ 64) ∧ (B.dist M t).Budget (fun _ => 0) 1 (2 ^ 64) ∧
          (B.solve sb M t).Budget (fun _ => 0) 1 (2 ^ 64) ∧ (B.solve sb M t).Budget (fun _ => 1) 1 (2 ^ 101)) ∧
  ∀ G : Reg XQ Problems.Y,
    (∀ {β : Type} (l : List β) P S, (∃ I : InsC G β, I.l = l ∧ I.P = P ∧ I.S = S) ↔
      ∀ v, rsum l (fun o => nrmC (appC (P o) (S o) v)) ≤ nrmC v) ∧
    ∀ {Q A α σ : Type} h (st : Step σ Q A) g (T : CP G Q A α) (v : VC G) s,
      T.run h st g (fun b => - v.2 b, v.1) s = T.run h st g v s ∧ T.real.run h st g (join v) s = T.run h st g v s
/-- Cauchy sequences of rationals have limits. A step with any real or complex matrices is free and plain, and acts by these matrices.
The value of a game on real amplitudes is the same in every context that plays the game. On rational solvers the values are those of
the games of the problems, so these games have contexts, and the step to one oracle is that of toOneOracle. -/
def realValues : Prop :=
  (∀ f : Nat → Rat, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, f m - f n ≤ ε) →
    ∃ x : Sig.Real, ∀ ε > 0, ∃ N, ∀ n ≥ N, x ≤ .ofRat (f n) + .ofRat ε ∧ .ofRat (f n) ≤ x + .ofRat ε) ∧
  (∀ {X ι Q A α β σ : Type} [DecidableEq X] (R : Reg X Problems.Y),
    (∀ (I : InsC R β) (k : β → CP R Q A α), (Quant.PlainC (.meas I k) ↔ ∀ o, Quant.PlainC (k o)) ∧
      (∀ c cq n, (CP.meas I k).Budget c cq n ↔ ∀ o, (k o).Budget c cq n) ∧ ∀ h (st : Step σ Q A) g v s,
        (CP.meas I k).run h st g v s = rsum I.l fun o => (k o).run h st g (appC (I.P o) (I.S o) v) s) ∧
    (∀ (I : InsR R β) (k : β → RP R Q A α), (∀ c cq n, (RP.meas I k).Budget c cq n ↔ ∀ o, (k o).Budget c cq n) ∧
      ∀ h (st : Step σ Q A) g v s, (RP.meas I k).run h st g v s = rsum I.l fun o => (k o).run h st g (appR R (I.M o) v) s) ∧
    ∀ G (C : Ctx ι Q A α) l (T : ι → RP R Q A α), (∀ P, G P = C.val P) → realVal G l T = C.valR l T) ∧
  (∀ B : QRed, let U : RRed := ⟨B.X, B.inH, B.R, fun M t => toReal (B.dist M t), fun sb M t => toReal (B.solve sb M t),
      fun M => toReal (B.short M)⟩
    let D := Target.small Target.known
    (∀ strong, U.adv strong = .ofRat (B.den.adv strong)) ∧ U.stm = .ofRat (Problems.succSTM B.toQRed.den.solve) ∧
      realVal (Target.succ Target.zeta) id (Target.Real.reduce D U) = .ofRat (Target.succ Target.zeta (Target.reduceQ D B.toQRed).den)) ∧
  ∀ F, let D := Target.small Target.known
    Target.Real.Tight F (Target.Real.reduce D) → Target.TightQ F (Target.reduceQ D)
/-- The random oracle that a quantum solver with q queries keeps for itself may consist of polynomials with 2q uniform coefficients, one
over each field with 2^(2^n) elements: the advantages stay the same. A point is answered in the least field from n = 9 on that holds
its number, whatever the other points are, and a number takes 17 bits for each byte of the input. Without coefficients the oracle is 0. -/
def polynomialOracle : Prop := (∀ n, FinSum.card (Quant.tower n).T = 2 ^ 2 ^ n) ∧ (∀ p p', Signer.number p = Signer.number p' → p = p') ∧
  (∀ p : XQ, IsBytes p.2.1 → Signer.number p < 2 ^ (17 * p.2.1.length + 2 * p.2.2.log2 + 8)) ∧
  (∀ m, 9 ≤ grade m ∧ m < 2 ^ 2 ^ grade m ∧ ∀ n, 9 ≤ n → m < 2 ^ 2 ^ n → grade m ≤ n) ∧
  (∀ p : XQ, IsBytes p.2.1 → p.2.2 < 2 ^ 64 → let n := grade (Signer.number p)
    (p.2.1.length ≤ 3800 → n ≤ 16) ∧ (p.2.1.length ≤ 30000 → n ≤ 19) ∧ (p.2.1.length ≤ 2 ^ 31 + 64 → n ≤ 36)) ∧
  ∀ (B : QRed) (c : B.X → Nat), (∃ zs n, Reach B zs ∧ ∀ x ∈ zs, grade (c x) < n) ∧
  (∀ k n f, (graded c k n).Supp f → ∀ j < n, ∃ cs : List (Quant.tower j).T, cs.length = k ∧
    ∀ p, grade (c p) = j → f p = Signer.bytes (FinSum.peval cs (Quant.ofNum j (c p)))) ∧
  (∀ n p (f : _ → _ → Int) M, (B.short M = .ask p fun y => .ret (f y)) → ∀ g,
    ((B.sampled (graded c 0 n)).short M).E g = g (f fun _ => 0)) ∧
  ∀ zs n q strong, (∀ x y, c x = c y → x = y) → Reach B zs → (∀ x ∈ zs, grade (c x) < n) →
    (∀ M, (B.short M).Budget (fun _ => 1) 1 q ∧ ∀ t, (B.dist M t).Budget (fun _ => 1) 1 q ∧ ∀ sb, (B.solve sb M t).Budget (fun _ => 1) 1 q) →
    (B.sampled (graded c (2 * q) n)).adv strong = B.den.adv strong

/-! ### The problem with one oracle -/
section
open Target Target.Level Problems Modular
open Params (k l τ γ₁ γ₂ β)
/-- The game with one oracle: [I | A] y modulo q and X^256 + 1, the set of challenges, and the chance of each solver that asks at one
point p A and answers f A c. The test reads the oracle at ([I | A] y, M), which gives c at p A and a fresh c' elsewhere. -/
def standardForm : Prop :=
  (∀ (A : Fin k → Fin (l + 1) → Fin 256 → Fq) y i j, ((image A y i j).val : Int) = (y (256 * i + j) +
    ((List.finRange (l + 1)).map fun m => ((List.finRange 256).map fun n => (A i m n).val *
      if n ≤ j then y (256 * (k + m) + (j - n)) else - y (256 * (k + m) + (256 + j - n))).sum).sum) % 8380417) ∧
  FinSum.card Ball = Nat.choose 256 τ * 2 ^ τ ∧ (∀ a b : Ball, (∀ j, a.coef j = b.coef j) → a = b) ∧
  (∀ c : Ball, (∀ j, (c.coef j).natAbs ≤ 1) ∧ (List.finRange 256).countP (c.coef · ≠ 0) = τ) ∧
  (∀ ζ (p : Wide → (Fin k → Fin 256 → Fq) × List (Fin 256)) (f : Wide → Ball → (Nat → Int) × List (Fin 256)),
    Target.succ ζ (fun A => .ask (p A) fun c => .ret (f A c)) = (unifT Wide).E fun A => (unifT Ball).E fun c => (unifT Ball).Pr fun c' =>
      let (y, M) := f A c
      (∀ n < 256 * (k + l + 1), (y n).natAbs ≤ ζ) ∧ ∀ j : Fin 256, y (256 * (k + l) + j) = (if (image A y, M) = p A then c else c').coef j) ∧
  ∀ ζ R B, Target.succ ζ (Solver.den ⟨R, fun A => .ofProg (B A)⟩) = Target.succ ζ B
/-- The game with one oracle is won with one query at the bound (q - 1) / 2, and never at the bound 0. -/
def standardEnds : Prop := (∃ B, (∀ A, (B A).Budget (fun _ => 1) 1) ∧ Target.succ 4190208 B = 1) ∧ ∀ B, Target.succ 0 B = 0
/-- The count of uses of the table of SampleInBall. A solver that returns the entries at distinct keys cs has the count n just if n is
at least their number, and a quantum solver with the count 0 does not depend on the table. -/
def tableUses : Prop :=
  (∀ (cs : List Quant.Cnt.Key) n, cs.Nodup → let out (sb : Sb) : Sol := ⟨(cs.map sb).flatMap bytesOf, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
    (∀ D, Reads n ⟨D, fun sb _ _ => .ret (out sb)⟩ ↔ cs.length ≤ n) ∧
    ∀ D, ReadsQ n ⟨Bytes, some, still, D, fun sb _ _ => .ret (out sb)⟩ ↔ cs.length ≤ n) ∧
  ∀ B, ReadsQ 0 B → ∀ sb sb' M t g, ((B.den.solve sb M t).out sysH).E g = ((B.den.solve sb' M t).out sysH).E g
/-- The bound ζ of Kiltz, Lyubashevsky and Schaffner, the factor, and the losses, also for 2^64 queries, 2^10 keys and 2^64 calls. -/
def oneOracleTerms : Prop := let c := all (2 ^ 64) (2 ^ 10) (2 ^ 64)
  zeta = max (γ₁ - β) (2 * γ₂ + 1 + 2 ^ 12 * τ) ∧ 2 * zeta < 8380417 ∧ 1 ≤ Params.factor ∧ Params.factor ≤ 81 / 40 ∧
  (∀ q r : Nat, loss q = (q + 2) / 2 ^ δ ∧ lossQ q = 5 * (2 * q + 1) ^ 2 / 2 ^ δ ∧
    lossD q r = loss q + (q + 1) * (q + r + 1) / FinSum.card Quant.Cnt.Key) ∧
  loss c ≤ 1 / 2 ^ lossBits ∧ lossQ c ≤ 1 / 2 ^ lossBitsQ ∧ lossD c c ≤ 1 / 2 ^ lossBitsD
/-- What the statements with one oracle ask. One term of the advantage is replaced; solvers that pass keep their counts; and with
solvers that never win, a signer passes only if it almost never faults. -/
def oneOracleStrict : Prop := ∀ T U F,
  (∀ (B : Signer.Red) s c, Std.adv B (term T F zeta c B.toRed) s + succSTM B.solve = B.adv s + (F * Target.succ zeta (T B.solve) + loss c)) ∧
  (∀ (B : Signer.QRed) s c, Std.adv B.den (termQ U F zeta c B.toQRed) s + succSTM B.den.solve =
    B.den.adv s + (F * Target.succ zeta (U B.toQRed).den + lossQ c)) ∧
  let c := all 0 0 0
  let faults (d : Skel.Dist Bool) (_ : Unit) : Exec := fun _ _ => .coin d fun b => .ret (if b then [.fault] else [])
  (∀ run run' off a (B : Signer.Red), Std.Secure T F (X := Unit) run off (fun _ _ => B) ∨ Std.SecureP T F run' off a (fun _ _ _ => B) →
    Reads c B.toRed ∧ ∀ A, (T B.solve A).Budget (fun _ => 1) (c + 1)) ∧
  (∀ run off (B : Signer.QRed), Std.SecureQ U F (X := Unit) run off (fun _ _ _ => B) →
    ReadsQ c B.toQRed ∧ (∀ A, ((U B.toQRed).run A).Budget (fun _ => 1) 1 (2 * c + 1)) ∧
      ∀ M t, (B.dist M t).Budget (fun _ => 1) 1 c ∧ (B.short M).Budget (fun _ => 1) 1 c) ∧
  (∀ d (B : Signer.Red), advMLWE B.dist = 0 → Target.succ zeta (T B.solve) = 0 →
    Std.Secure T F (faults d) (fun _ _ => 0) (fun _ _ => B) ∨
      Std.SecureP T F (fun _ => faults d) (fun _ _ => 0) Params.permCalls (fun _ _ _ => B) → d.Pr id ≤ 1 / 2 ^ 234) ∧
  (∀ d (B : Signer.Red) C, advMLWE B.dist = 0 → Target.succ zeta (direct C) = 0 → Std.Direct (faults d) (fun _ _ => 0) (fun _ _ => B) (fun _ _ => C) →
    d.Pr id ≤ 1 / 2 ^ 216 ∧ (∀ A, (direct C A).Budget (fun _ => 1) (c + 2)) ∧
      ∀ M t, (C M t).Budget Reads.isRead c ∧ ∀ sb, (Reads.fix sb (C M t)).Budget (fun _ => 1) c) ∧
  ∀ d (B : Signer.QRed), advMLWE B.den.dist = 0 → Target.succ zeta (U B.toQRed).den = 0 →
    Std.SecureQ U F (faults d) (fun _ _ => 0) (fun _ _ _ => B) → d.Pr id ≤ 1 / 2 ^ 233
end

/-! ### The model of the permutation -/
section
open Sponge OnBinary
/-- π is uniform among the permutations, and both directions answer. Keccak-f is one of them, and the sponge over it is SHAKE. -/
def permutationLaw : Prop := let D := perms
  D.mass = 1 ∧ (∀ π, D.Supp π ↔ ∀ x y, π x = π y → x = y) ∧ (∀ π σ, D.Supp π → D.Supp σ → D.Pr (· = π) = D.Pr (· = σ)) ∧
    (∀ π, D.Supp π → ∀ x, answer π (true, x) = π x ∧ π (answer π (false, x)) = x) ∧ D.Supp keccakF ∧ sponge keccakF = keccakOracle
/-- For a call of π the simulator, with paths of L blocks, asks four chunks at most, of strings shorter than L blocks. -/
def permutationSimulator : Prop := ∀ L (s : Sponge.Sim) p, let S := s.step (capped L) p
  S.Budget (fun _ => 1) 4 ∧ S.Budget (fun x => if x.2.1.length < rate x.1 * L ∧ x.2.2 < 3 * L + 4 then 0 else 1) 0
/-- What the budgets count, and the bound for 2^64 calls of π, 2^10 keys and 2^64 calls on messages of 64 bytes. -/
def permutationCounts : Prop := ∀ {X : Type}, (∀ (l : List ((Cmd × X) ⊕ PQ)) o, let A := Weak.line l o
  (∀ q, A.Budget isPerm q ↔ l.countP (·.isRight) ≤ q) ∧ (∀ c n, A.Budget (onCmd c) n ↔ ((l.filterMap (·.getLeft?)).map c).sum ≤ n) ∧
    (∀ P, Ends P A ↔ ∀ b, P (o b)) ∧ ∀ g quick ext M r, (Cmd.sign g quick ext M r).bytes = M.length) ∧
  ∀ run off ε P, BoundP run off Params.permCalls ε P → ∀ strong (A : AdvP X),
    A.Budget (onCmd fun c => off c.2 c.1 + c.1.isXof + (c.1.bytes - 64)) 0 → A.Budget isPerm (2 ^ 64) → A.Budget (onCmd (·.1.isMake)) (2 ^ 10) →
    A.Budget (onCmd (·.1.isSign)) (2 ^ 64) → A.Budget (onCmd (·.1.bytes)) (2 ^ 70) → Sponge.Ends (·.2.1.length ≤ 64) A →
    let c := all (2 ^ 66) (2 ^ 10) (2 ^ 64)
    Sponge.wins (fun π w c => step (run π c.2) w c.1) {} (won strong) A ≤
      lsum (List.range (2 ^ 10)) (fun g => ε 64 A g c strong + 1 / 2 ^ Params.level) + 1 / 2 ^ 174 ∧ ∀ g, P 64 A g c
/-- Steps are those of the code but at the place of π. A call in the game has the events of its run, or a fault if it is stuck or never
ends. Over every π the binaries end with the reveals and the reply of the specification, and with the verdict of the verifier. -/
def permutationCalls : Prop := ∀ π i,
  (∀ (c : Call) (s : State) O, (c.ideal = false → s.rip.toNat ≠ c.P.code + OnBinary.place i → c.moveOn (place i) π s = c.move O s) ∧
    (s.rip.toNat ≠ c.P.back → c.moveOn (place i) π s = none → c.RunsOn (place i) π s [.fault])) ∧
  (∀ (B : Bool → Binary Entry) H e ins, let R := (H.call (B i) entry e ins).RunsOn (place i) π (H.start e ins)
    (∀ u, R u → resultsOn B entry place π (i, H) e ins = .ret u) ∧ ((¬ ∃ u, R u) → resultsOn B entry place π (i, H) e ins = .ret [.fault])) ∧
  (∀ e P ins junk s, let c := (signer entry i).call entry e P ins junk true
    Fit e ins → c.Ready s ins → ∃ u, c.RunsOn (place i) π s u ∧ Gives (sponge π) (Spec.exec e ins) (noLeak u)) ∧
  ∀ pk M σ P junk s, let ins := [pk, M, σ, []]
    let c := (signer (fun _ : Unit => PCode.verify) i).call (fun _ => PCode.verify) () P ins junk true
    IsBytes pk ∧ IsBytes M ∧ IsBytes σ → c.Ready s ins → ∃ u v, c.RunsOn (place i) π s u ∧ Gives (sponge π) (Fips.verify pk M σ) v ∧
      .fault ∉ u ∧ reply u = ([if v = some true then 1 else 0], [])
/-- A signer whose keys have t₁ = 0 always loses, and meets the bound only with advantages close to 1. -/
def permutationBroken : Prop := ∀ i H strong, H.Ok (signer entry i) entry →
  Sponge.wins (fun π w c => step (Weak.run π c.2) w c.1) {} (won strong) (Weak.forger (i, H)) = 1 ∧
  ∀ red, SecureP Weak.run (unfit (signer entry) entry) Params.permCalls red → 1 - 1 / 2 ^ 233 ≤ (red 1 (Weak.forger (i, H)) 0).adv strong
end

/-! ### What the model of a call shows, clears and allows -/
/-- A state has at most one run. -/
def oneRun : Prop := ∀ (c : Call) s u u', (∀ O, c.Runs O s u → c.Runs O s u' → u = u') ∧ ∀ k π, c.RunsOn k π s u → c.RunsOn k π s u' → u = u'
section
open Isa Isa.Core Machine
/-- Each step shows its address, and a call out to the shell shows flags and registers. An instruction reads memory only in the 15 bytes
from its address and in the n bytes from p, which it shows, and writes only to these, in the stack or a range that may be written. -/
def addresses : Prop :=
  (∀ (c : Call) s t O l, c.move O s = some (l, t) →
    ∃ w r, l = .leak (s.rip.toNat :: w) :: r ∧ (s.rip.toNat ∈ c.P.shell.drop 1 → w = c.T.seen.map (val s))) ∧
  ∀ T ∈ [x64, a64], ∀ R code u s t w, T.step R code u s = some (w, t) → let (p, n) : Isa.W × Nat := (.ofNat 64 (w.getD 1 0), w.getD 2 0)
    (∀ a, t.mem a ≠ s.mem a → (a - p).toNat < n ∧ w.getD 3 0 = 1 ∧ inside (R.stack :: R.write) p.toNat n = true) ∧
    ∀ mem, (∀ a, (a - s.rip).toNat < 15 ∨ (a - p).toNat < n → mem a = s.mem a) →
      ∃ mem', T.step R code u { s with mem := mem } = some (w, { t with mem := mem' })
/-- The observer has all rules of the model but two. A division shows its operands, a shift its amount, a product of 64-bit words the upper halves, a branch
its outcome, and an instruction that lowers sp the words that it stores. -/
def operands : Prop := (∀ r, r ∈ observer ↔ r ≠ .reload ∧ r ≠ .vectorMul) ∧
  ∀ (c : Call) s t w i next, c.step s = some ([.leak w], t) → (c.T.fetch s.mem).code s.rip = some (i, next) →
  let (r, x, shown) := (val s, fun n => val s (A64.xLoc n), w.drop 4)
  (∀ n < 16, (i.mn = .s .div → i.ops = [.r n 64] → r 2 ∈ shown ∧ r 0 ∈ shown ∧ r n ∈ shown) ∧
    (∀ m ∈ [X86.SMn.shl, .shr, .sar, .rol, .ror], ∀ v ∈ [32, 64], i.mn = .s m → i.ops = [.r n v, .r 1 8] → r 1 % v ∈ shown) ∧
    (i.mn = .s .mul → i.ops = [.r n 64] → r 0 / 2 ^ 32 ∈ shown ∧ r n / 2 ^ 32 ∈ shown) ∧
    (∀ d < 16, i.mn = .s .imul → i.ops = [.r d 64, .r n 64] → r d / 2 ^ 32 ∈ shown ∧ r n / 2 ^ 32 ∈ shown) ∧
    ∀ d k, i.mn = .s .imul → i.ops = [.r d 64, .r n 64, .imm k] → d < 16 → r n / 2 ^ 32 ∈ shown) ∧
  (∀ n < 31, ∀ m < 31, ∀ d wide, let v := if wide = true then 64 else 32
    (i.mn = .a (.udiv wide d n m) → x n % 2 ^ v ∈ shown ∧ x m % 2 ^ v ∈ shown) ∧ (∀ k, i.mn = .a (.shiftv k wide d n m) → x m % v ∈ shown) ∧
    ((∃ b, i.mn = .a (.madd wide true d n m b)) ∨ i.mn = .a (.mulh wide d n m) → x n / 2 ^ 32 ∈ shown ∧ x m / 2 ^ 32 ∈ shown)) ∧
  (i.mn = .s (.jcc .e) ∨ i.mn = .a (.bcond .eq) → (if r .zf = 0 then 1 else 0) ∈ shown) ∧
  (c.T = x64 ∨ c.T = a64 → (c.junk s).reg c.T.sp = s.reg c.T.sp → val t c.T.sp < val s c.T.sp →
    ∃ ws, t.mem = s.mem.write (t.reg c.T.sp) (w.getD 2 0) ws ∧ ∀ y ∈ ws, y.toNat ∈ shown)
/-- Not listed: vector shifts by a register, wide vector products, masks, carry chains, shuffles by a table, and floating point. -/
def unlisted : Prop := (∀ m ∈ [X86.VMn.psllw, .pslld, .psllq, .psrlw, .psrld, .psrlq], ∀ d r, ¬ listed { mn := .v m, ops := [.v d 128, .v r 128] }) ∧
  (∀ i : Instr, listed i → i.mask = 0 ∧ (∀ m ∈ [X86.VMn.vpmuludq, .vpmulld, .vpsllvd, .vpshufb, .vmulpd, .aesenc], i.mn ≠ .v m) ∧
    (∀ m ∈ [X86.SMn.adc, .sbb, .pdep, .repStosq], i.mn ≠ .s m) ∧ ∀ r d n m, (∀ op ∈ [A64.V3.ushl, .sshl, .mla, .sqdmulh, .fmul], i.mn ≠ .a (.v3 op r d n m)) ∧
      (i.mn = .a (.v3 .mul r d n m) → r.esize = 16) ∧ ∀ op u, i.mn ≠ .a (.vlong op u r d n m)) ∧
  listed { mn := .v .pslld, ops := [.v 0 128, .imm 1] } ∧ listed { mn := .a (.v3 .mul ⟨16, 8⟩ 0 1 2) }
/-- An instruction is a listed step of the model on the code in memory, lies in the image, and shows its address, its access and what the observer
is shown. Only a store at the new sp lowers sp, which stays in the stack; other stores go to the workspace, and only a load at sp that
raises it reads the stack. Registers that do not show keep their value or are cleared. Location 21, for PF and AF, follows comparisons
and holds anything after other arithmetic. -/
def steps : Prop := ∀ (c : Call) s e t, c.step s = some (e, t) →
  ∃ i next x t₀, (c.T.fetch s.mem).code s.rip = some (i, next) ∧ stepM c.T.fetch observer (c.junk s).reg s = some (t₀, x) ∧
    (t.mem = t₀.mem ∧ t.rip = t₀.rip ∧ ∀ l, l ≠ 21 → t.reg l = t₀.reg l) ∧ (listed i ∧ (i.mn = .a .nop → load s.mem s.rip.toNat 4 = 0xd503245f)) ∧
    ((∀ a < 16, ∀ b < 16, i.mn = .s .cmp → i.ops = [.r a 64, .r b 64] → val t 21 = val s a % 256 + 256 * (val s b % 256)) ∧
      (∀ a < 16, ∀ k, i.mn = .s .cmp → i.ops = [.r a 64, .imm k] → val t 21 = val s a % 256 + 256 * (k.toNat % 256)) ∧
      (∀ m ∈ [X86.SMn.add, .sub, .and, .or, .xor, .mul, .imul, .div, .shl, .shr, .rol], i.mn = .s m → t.reg 21 = (c.junk s).reg 21) ∧
      ∀ m ∈ [X86.SMn.mov, .movzx, .lea, .not, .jmp, .push, .pop, .call, .ret], i.mn = .s m → t.reg 21 = s.reg 21) ∧
    let (a, b, p, n) := (val s c.T.sp, val t₀ c.T.sp, x.addr.toNat, x.size)
    let within (l : List (Nat × Nat)) := ∃ r ∈ l, r.1 ≤ p ∧ p + n ≤ r.1 + r.2
    e = [.leak (s.rip.toNat :: p :: n :: (if x.isStore then 1 else 0) :: x.leaks.map (·.toNat))] ∧
    c.P.code ≤ s.rip.toNat ∧ s.rip.toNat + (next - s.rip).toNat ≤ c.P.code + c.I.bytes.length ∧
    (b < a → x.isStore ∧ p = b ∧ c.top - c.I.stack ≤ b ∧ (8 ≤ n ∧ b + n ≤ a ∧ a ≤ b + 16) ∧ a ≤ c.top - c.I.stack + c.I.stack + c.over) ∧
    (a < b → b ≤ c.top - c.I.stack + c.I.stack + c.over) ∧
    (a ≤ b → n ≠ 0 → if x.isStore then within [(c.P.work, c.work)] else
      within (c.rights.read ++ [(c.P.work, c.work)]) ∨ p = a ∧ (n ≤ 8 ∧ a + n ≤ b) ∧ c.top - c.I.stack ≤ a) ∧
    ∀ l < 288, l ∉ c.T.seen → t₀.reg l = s.reg l ∨ l ∈ c.T.upper ∧ t₀.reg l = 0
open A64 in
/-- The flags, with location 21 on x86-64, all general registers but x18 and the 128 bits of xmm0 to xmm15 and v0 to v31 show, but for the upper halves of v8 to v15.
A call gives back what the C conventions name. -/
def registers : Prop :=
  (∀ r < 16, r ∈ x64.seen ∧ Loc.v r 0 ∈ x64.seen ∧ Loc.v r 1 ∈ x64.seen ∧ (r ∈ x64.held ↔ r ∈ [3, 4, 5, 12, 13, 14, 15])) ∧
  (∀ r < 31, (xLoc r ∈ a64.seen ↔ r ≠ 18) ∧ (xLoc r ∈ a64.held ↔ 19 ≤ r ∧ r ≤ 29)) ∧
  (∀ r < 32, Loc.v r 0 ∈ a64.seen ∧ (Loc.v r 1 ∈ a64.seen ↔ r / 8 ≠ 1) ∧ (Loc.v r 0 ∈ a64.held ↔ r / 8 = 1)) ∧
  (∀ T ∈ [x64, a64], (∀ l ∈ [Loc.cf, .zf, .sf, .of], l ∈ T.free) ∧ (∀ l ∈ T.free, l ∉ T.held) ∧
    ∀ l ∈ T.upper, ∃ r < 32, l = .v r 2 ∨ l = .v r 3) ∧
  21 ∈ x64.free ∧ (x64.seen.length, x64.held.length, x64.sp, x64.link, x64.upper, x64.equal, x64.args) = (53, 7, 4, none, [], [.zf], [7, 6, 2, 1, 8, 9]) ∧
  (a64.seen.length, a64.held.length, a64.sp, a64.link, a64.equal, a64.args) =
    (91, 20, spLoc, some (xLoc 30), [zLoc, cLoc], [0, 1, 2, 3, 4, 5, 6, 7].map xLoc)
end
/-- Two events look the same from outside only if they are equal but for the private part of a reply, and before cuts a run at reveal
or reply number k. -/
def visible : Prop := (∀ e e', outside e = outside e' ↔ e = e' ∨ ∃ a b b', e = .reply a b ∧ e' = .reply a b') ∧
  ∀ u, (∀ k, (noLeak u).length ≤ k → Ends.before k u = u) ∧ ∀ e t, e.isLeak = false → Ends.before (noLeak u).length (u ++ e :: t) = u
/-- A call that ends with the leakage clean has the flags of a comparison of zeros and zero in free registers, stack and workspace, and has
restored the other registers that show. -/
def cleared : Prop := ∀ (c : Call) s, c.last s = [.leak c.clean] → val s c.T.sp = c.top + c.over ∧
  (∀ r ∈ c.T.seen, r ≠ c.T.sp → s.reg r = if r ∈ c.T.held ++ c.T.link.toList then c.P.regs r else if r ∈ c.T.equal then 1 else 0) ∧
  ∀ a, inside [(c.top - c.I.stack, c.I.stack), (c.P.work, c.work)] a 1 = true → s.mem (.ofNat 64 a) = 0
/-- At the entry, the flags, the registers that hold no argument or return address and are not given back, the workspace, the stack and
all memory outside the call may hold anything. -/
def layouts : Prop := ∀ (c : Call) s ins, c.Ready s ins → ∀ reg mem,
  (∀ r ∈ c.T.held ++ c.T.link.toList ++ c.T.args, reg r = s.reg r) →
  (∀ a, inside ((c.top, c.over) :: c.rights.read) a 1 = true → mem (.ofNat 64 a) = s.mem (.ofNat 64 a)) → c.Ready ⟨reg, mem, s.rip⟩ ins
/-- A shell stays admissible whatever it leaves, from the inputs of the call, in free registers, in unused memory and after calls out. -/
def shells : Prop := ∀ {ε : Type} (B : Binary ε) code (H : Shell ε) start junk, H.Ok B code →
  (∀ e ins, (H.call B code e ins).Same (H.start e ins) (start e ins)) → Shell.Ok B code ⟨H.place, start, junk⟩
/-- After a call out to the shell, the flags, the registers that a call need not give back, the stack below sp and all memory outside the call may hold anything. -/
def leftovers : Prop := ∀ (c : Call) k s l t, c.out k s = some (l, t) → ∀ j : State,
  ∃ t', Call.out { c with junk := fun _ => j } k s = some (l, t') ∧ (∀ r, r ∉ c.T.held → t'.reg r = j.reg r) ∧
    ∀ a, c.top - c.I.stack ≤ a.toNat ∧ a.toNat < val s c.T.sp ∨
      (∀ r ∈ c.rights.stack :: c.rights.read ++ c.rights.write, a.toNat < r.1 ∨ r.1 + r.2 ≤ a.toNat) → t'.mem a = j.mem a
/-- The first state and the leftovers of a call may depend on more than its inputs, such as other keys in memory. From each state that
is ready at the place of the shell, the run has the events of the game. No chance changes, for classical or quantum adversaries, if the calls Y
start from states that depend on the oracle, or on π, and on the seeds, keys and replies that the game has stored. -/
def elsewhere : Prop := let B := signer entry
  let call i (H : Shell Entry) e ins junk := (B i).call entry e (H.place e (ins.map (·.length))) ins junk true
  let fit i (H : Shell Entry) e ins := H.Ok (B i) entry ∧ Fit e ins ∧ ∀ b ∈ ins, b.length ≤ 2 ^ 32
  (∀ X, Plays B entry X →
    (∀ O i H e ins junk s, fit i H e ins → (call i H e ins junk).Ready s ins →
      ∃ l, (call i H e ins junk).Runs O s l ∧ Gives O (X (i, H) e ins) l) ∧
    ∀ Y : World → Callee Bool Entry, (∀ O w i H e ins, fit i H e ins → ∃ junk s, (call i H e ins junk).Ready s ins ∧
      ∀ l, (call i H e ins junk).Runs O s l → Gives O (Y w (i, H) e ins) l) →
      ∀ {F : Type} won, let (new, old) := (fun w (c : Cmd × _) => step (Y w c.2) w c.1, fun w (c : Cmd × _) => step (X c.2) w c.1)
        (∀ A : Prog _ _ F, A.Budget (fun c => unfit B entry c.2 c.1) 0 → wins new {} won A = wins old {} won A) ∧
        ∀ G (A : CP G _ _ F) x, Quant.PlainC A → A.Budget (fun c => unfit B entry c.2 c.1) 0 0 → let l := fun U => (lift U).mapQ (·, x)
          Amplitudes.oddsC new {} won l A = Amplitudes.oddsC old {} won l A) ∧
  ∀ T : _ → World → Shell Entry → Shell Entry, (∀ π w i H, H.Ok (B i) entry → (T π w H).Ok (B i) entry ∧ (T π w H).place = H.place) →
    ∀ {F : Type} won (A : Prog ((Cmd × Bool × Shell Entry) ⊕ _) (Ans ⊕ _) F), A.Budget (Sponge.onCmd fun c => unfit B entry c.2 c.1) 0 →
      Sponge.wins (fun π w c => step (resultsOn B entry OnBinary.place π (c.2.1, T π w c.2.2)) w c.1) {} won A =
        Sponge.wins (fun π w c => step (resultsOn B entry OnBinary.place π c.2) w c.1) {} won A
/-- Small programs on two secrets: those in leaky have different views, those in quiet the same view, and those in wild fault. -/
def probes : Prop := ∀ i, (∃ X, Plays (Probe.binary i) Probe.proc X) ∧ ∀ X, Plays (Probe.binary i) Probe.proc X →
  (∀ p ∈ Probe.leaky i, p.Views i X fun u v => u ≠ v ∧ .fault ∉ u ++ v) ∧
  (∀ p ∈ Probe.quiet i, p.Views i X fun u v => u = v ∧ .fault ∉ u) ∧
  ∀ p ∈ Probe.wild i, p.Views i X fun u v => .fault ∈ u ∧ .fault ∈ v
/-- A binary that never returns loses at its first call, under an admissible shell. -/
def endless : Prop := ∀ i, let B := fun _ : Unit => spin Entry i
  (Plays B entry (Finite.calls B entry) ∧ Strict B entry (Finite.calls B entry)) ∧ ∃ H, unfit B entry ((), H) .make = 0 ∧
    ∀ X strong o, Strict B entry X → succ X strong (.ask (.make, (), H) fun _ => .ret o) = 1
section
open Witness (echo dry zero thief stolen)
/-- The premises of the claims on single calls hold: calls can be set up at a place that depends on lengths alone, and the program
does not fault. -/
def premises : Prop :=
    (∀ i, ∃ P : Entry → List Nat → Place, ∀ e ins, Fit e ins → (∀ b ∈ ins, b.length ≤ 2 ^ 32) → (∀ O, .fault ∉ trace O (entry e) ins) ∧
      ∃ s, ∀ junk ideal, ((signer entry i).call entry e (P e (ins.map (·.length))) ins junk ideal).Ready s ins) ∧
    ∀ i pk M σ, (∀ b ∈ [pk, M, σ], IsBytes b ∧ b.length ≤ 2 ^ 32) → ∃ P s, ∀ junk ideal,
      ((signer (fun _ : Unit => PCode.verify) i).call (fun _ => PCode.verify) () P [pk, M, σ, []] junk ideal).Ready s [pk, M, σ, []]
end

/-! ### The specification and the trees of C -/
/-- What the specification shows, from the algorithms of FIPS 204 alone. k tells which test a rejected quick attempt failed first. -/
def views : Prop := ∀ O l, (∀ ξ, Gives O (Spec.exec .keygen [[], [], [], ξ]) l → Gives O (keyView ξ) (l.map outside)) ∧
  ∀ quick ext M sk rnd, Gives O (Spec.exec (.sign quick ext) [[], M, sk, rnd]) l →
    ∃ k, Gives O (signView (if quick then some k else none) ext sk M rnd) (l.map outside)
/-- Seeds fit, and so do generated keys and all byte strings of their length. -/
def fits : Prop := (∀ ξ, Fit .keygen [[], [], [], ξ] ↔ ξ.length = 32 ∧ IsBytes ξ) ∧
  ∀ O ξ pk sk, Gives O (Fips.keyGen ξ) (some (pk, sk)) → IsBytes sk ∧ ∀ quick ext M x rnd,
    Fit (.sign quick ext) [[], M, x, rnd] ↔ IsBytes M ∧ x.length = sk.length ∧ IsBytes x ∧ rnd.length = 32 ∧ IsBytes rnd
/-- The string M' of Algorithms 2 and 3 fixes context and message, and it is a string of bytes, so that the game on M' covers both. -/
def formatted : Prop := ∀ ctx M : Bytes, let M' := 0 :: ctx.length :: ctx ++ M
  (∀ ctx' N : Bytes, M' = 0 :: ctx'.length :: ctx' ++ N → ctx = ctx' ∧ M = N) ∧ (ctx.length ≤ 255 → IsBytes ctx → IsBytes M → IsBytes M' ∧ M' ≠ [])
/-- Under the oracle still each seed gives a key that signs. The signature verifies, but not with another c~ or one more byte. -/
def signs : Prop := ∀ ξ M rnd, M ≠ [] → ∃ pk sk σ, Gives still (Fips.keyGen ξ) (some (pk, sk)) ∧ Gives still (Fips.sign sk M rnd) (some σ) ∧
  Gives still (Fips.verify pk M σ) (some true) ∧
  (∀ c, IsBytes c → c.length = (Sig.Encode.sigC σ).length → c ≠ Sig.Encode.sigC σ → Gives still (Fips.verify pk M (c ++ σ.drop c.length)) (some false)) ∧
  ∀ b, Gives still (Fips.verify (pk ++ [b]) M σ) (some false) ∧ Gives still (Fips.verify pk M (σ ++ [b])) (some false)
/-- The premise of constantTime is met by other secrets. Under mild O all seeds show the same and give a key. All keys with one ρ,
made under any oracle, show the same in quiet signing under bent O and in quick signing under mild O. -/
def alike : Prop := (∃ v, v.getLast? ≠ some (.reply [] []) ∧ ∀ O ξ, Gives (mild O) (keyView ξ) v) ∧
  (∀ O O' ξ pk sk μ rnd, Gives O' (Fips.keyGen ξ) (some (pk, sk)) →
    Gives (bent O) (muView none sk μ rnd) (.reveal (pk.take 32) :: .replicate 1024 (.reveal [0]) ++ [.reply [] []])) ∧
  ∀ O μ, μ.length = 64 → ∃ c, ∀ O' ξ pk sk rnd, Gives O' (Fips.keyGen ξ) (some (pk, sk)) →
    Gives (mild O) (Spec.exec (.sign true true) [[], μ, sk, rnd])
      (.reveal (pk.take 32) :: (List.replicate 1024 [.reveal c, .reveal [1], .reveal [0]]).flatten ++ [.reply [] []])
/-- The same for an accepted attempt: keys made under mild O that agree in ρ and s₁ only show the same under still, and sign. -/
def alikeAccepted : Prop := ∀ O O' ξ ξ' pk pk' sk sk', Gives (mild O) (Fips.keyGen ξ) (some (pk, sk)) → Gives (mild O') (Fips.keyGen ξ') (some (pk', sk')) →
  front sk = front sk' → ∀ quick μ rnd rnd', μ.length = 64 → ∃ l, Gives still (Spec.exec (.sign quick true) [[], μ, sk, rnd]) l ∧
    Gives still (Spec.exec (.sign quick true) [[], μ, sk', rnd']) l ∧ (reply l).1 ≠ []
/-- Gives names the one value of the run in a game, and marks drops leakage only. -/
def plain : Prop := (∀ O (T : Orc Lang.Events) x, Gives O T x → ∀ g, (T.run (fixed O) ()).E g = g (x, ())) ∧
  ∀ O p ins e, e ∈ marks O p ins ↔ e ∈ trace O p ins ∧ (∀ l, e ≠ .leak l) ∧ ∀ d l n, e ≠ .hash d l n
/-- The trees name objects by number and the text by name; both agree. -/
def printedNames : Prop := ∃ P, Program.check OnProgram.shipped = .ok P ∧ C.Names P
/-- What the trees show tells the inputs 0 and 1 apart, for each way in which time can depend on a value. -/
def printedShows : Prop := ∀ c ∈ Timing.choice :: Timing.ways,
  let t (x : Nat) := C.timed keccakOracle (Timing.leaky c) [[x], [], [], []]
  .fault ∉ t 0 ∧ (noLeak (t 0)).map outside = (noLeak (t 1)).map outside ∧ (t 0).map outside ≠ (t 1).map outside
/-- The trees fault where C leaves the behaviour undefined, and where the body of a loop changes the counter. -/
def printedFaults : Prop := ∀ c ∈ Timing.clashes ++ Timing.wrongs,
  let t (x : Nat) := C.events keccakOracle (Timing.leaky c) [[x], [], [], []]
  .fault ∉ t 0 ∧ .fault ∈ t 1
end MlDsa.Claim
