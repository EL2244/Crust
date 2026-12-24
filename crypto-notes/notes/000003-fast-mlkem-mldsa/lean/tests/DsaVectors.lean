import Cases
import Spec.DsaApi
import Spec.Real
import Proof.Twin.Sponge
import Standards.Fips204.Fast
import Proof.Twin.Fips202
/-! Runs the contracts of ML-DSA on files of vectors (../vectors/README.md): dsavectors FILE..
`dsavectors rare FILE..` counts the rare events in them. -/
open PQ PQ.Spec PQ.MlDsa Standards.Fips204
open Standards (bitsOfBytesLsb)

namespace PQ.MlDsa
recompile keyGenInternal signMu sign verifyMu verify
end PQ.MlDsa

/-! ## The conditions in the contracts are decided by running them -/

instance {P ρ} : Decidable (FullA P ρ) := by unfold FullA; infer_instance
instance {P ρ} : Decidable (FullS P ρ) := by unfold FullS; infer_instance
instance {P c} : Decidable (FullC P c) := by unfold FullC; infer_instance
instance {P sk} : Decidable (InRange P sk) := by unfold InRange; infer_instance
instance {P ξ} : Decidable (FallsShort P ξ) := by unfold FallsShort; infer_instance
instance {P v pk σ s} : Decidable (Returns P v pk σ s) := by unfold Returns; infer_instance
instance {i j} : Decidable (Lengths i j) := by unfold Lengths; infer_instance

theorem ended {p q : Nat → Prop} {n} (h : ∀ m < n, p m ∧ ¬q m) (hq : ¬q n) (hp : ¬p n) : ¬∃ n, (∀ m < n, p m) ∧ q n := by
  rintro ⟨k, a, b⟩
  rcases Nat.lt_trichotomy k n with c | rfl | c
  · exact (h k c).2 b
  · exact hq b
  · exact hp (a n c)

partial def search {p q : Nat → Prop} [DecidablePred p] [DecidablePred q] (n : Nat) (h : ∀ m < n, p m ∧ ¬q m) :
    Decidable (∃ n, (∀ m < n, p m) ∧ q n) :=
  if hq : q n then isTrue ⟨n, fun m c => (h m c).1, hq⟩ else if hp : p n then
    search (n + 1) fun m c => (Nat.lt_succ_iff_lt_or_eq.1 c).elim (h m) (· ▸ ⟨hp, hq⟩)
  else isFalse (ended h hq hp)

def searchOn {α : Type} (x : Option α) {p q : α → Nat → Prop} [∀ a, DecidablePred (p a)] [∀ a, DecidablePred (q a)] :
    Decidable (∃ a n, x = some a ∧ (∀ m < n, p a m) ∧ q a n) :=
  match x with
  | none => isFalse (by simp)
  | some a => have := search (p := p a) (q := q a) 0 nofun; decidable_of_iff (∃ n, (∀ m < n, p a m) ∧ q a n) (by simp)

instance {P sk μ rnd A n} : Decidable (Rejected P sk μ rnd A n) :=
  decidable_of_iff ((attempt P sk μ rnd A n).map (·.isNone) = some true) (by unfold Rejected; rcases attempt .. with _ | _ | _ <;> simp)
instance {P sk μ rnd} : Decidable (GivesUp P sk μ rnd) := by unfold GivesUp; exact searchOn _
instance {P sk μ rnd} : Decidable (Refuses P sk μ rnd) := by unfold Refuses; infer_instance

/-! ## The cases -/

/-- The least number of bytes after which `count` reaches 256. -/
def least (z : Bytes) (count : Bytes → Nat) : Nat := (List.range (z.length + 1)).findIdx fun j => 256 ≤ count (z.take j)

/-- What the contracts count among the bytes of a stream is what the samplers take from it: the last coefficient comes from the bytes
that complete the count. -/
def counted (P : ParameterSet) (ξ : Bytes) : Bool :=
  let (ρ, ρ') := ((seeds P ξ).take 32 ++ [0, 0], ((seeds P ξ).drop 32).take 64 ++ [0, 0])
  let (y, z) := ((G ρ 1008).toList, (H ρ' 544).toList)
  let (i, j) := (least y triples - 3, least z (fun z => (verdicts P z).count 1) - 1)
  let halves := [⟨z[j]!.toNat % 16, by omega⟩, ⟨z[j]!.toNat / 16, by omega⟩].filterMap CoeffFromHalfByte
  (RejNTTPoly (fit _ ρ)).map (·[255]) == CoeffFromThreeBytes y[i]! y[i + 1]! y[i + 2]! &&
    (RejBoundedPoly (fit _ ρ')).map (·[255].val) == halves[255 - (verdicts P (z.take j)).count 1]?.map (·.val) &&
    verdicts P [0x0f, 0xf0] == [0, 1, 1, 0]

/-- The byte that completes the count is the place of the last nonzero coefficient. -/
def placedAt (P : ParameterSet) (c : Bytes) : Bool :=
  let z := (H c 272).toList
  let j := least z (placed P) - 1
  (SampleInBall (fit _ c)).any fun f => f[z[j]!.toNat]! == if (bitsOfBytesLsb z)[τ - 1]! then -1 else 1

def set (f : List String) := match f.getD 1 "" with | "44" => ML_DSA_44 | "65" => ML_DSA_65 | _ => ML_DSA_87

def signer (P : ParameterSet) (f : List String) : Bytes :=
  let key := hex (f.getD 4 "")
  if f.getD 3 "" == "seed" then ((keyGenInternal P key).map (·.2)).getD [] else key

def tries (P : ParameterSet) (sk μ rnd : Bytes) : Nat :=
  let A := (ExpandA (fit _ sk)).getD 0
  1 + (List.range 1024).findIdx fun n => !Rejected P sk μ rnd A n

/-- For the attempt that is accepted, signing shows the start of the signature and an index past the end. -/
def accepted (P : ParameterSet) (sk μ rnd σ : Bytes) : Bool :=
  let (A, n) := ((ExpandA (fit _ sk)).getD 0, tries P sk μ rnd - 1)
  (commitHash P sk μ rnd A n).toList.isPrefixOf σ && firstRefused P sk μ rnd A n == some (P.ℓ + P.k)

/-- A call that must be refused is given the results of the algorithm without its checks. -/
def passes (f : List String) : Option Bool :=
  let P := set f
  let h (i : Nat) := hex (f.getD i "")
  let ok := f.getD 2 "" == "1"
  let sized (b : Bytes) := [b, word b.length]
  let digest (tr : Bytes) (domain : Nat) (ctx M : Bytes) (ok : Bool) :=
    contract% muC on ok ([tr, word domain] ++ sized ctx ++ sized M) [(H (tr ++ [.ofNat 8 domain, .ofNat 8 ctx.length] ++ ctx ++ M) 64).toList, word 1]
  match f.getD 0 "" with
  | "dsa-keygen" => counted P (h 2) && (seeds P (h 2)).take 32 == (h 3).take 32 && !FallsShort P (h 2) && contract% keygen P on true [h 2] [h 3, h 4, word 1]
  | "dsa-sign" =>
    if f.getD 3 "" == "seed" && (h 4).length != 32 then !ok else
    let sk := signer P f
    match f.getD 6 "" with
    | "pure" => digest (part sk 64 64) 0 (h 8) (h 7) (sk.length ≥ 128 && (h 8).length < 256) &&
      (!ok || mu 0 (part sk 64 64) (h 8) (h 7) == (H (part sk 64 64 ++ [0, .ofNat 8 (h 8).length] ++ h 8 ++ h 7) 64).toList) &&
      let σ := if ok || sk.length != skBytes P then h 10 else (sign P sk (h 7) (h 8) (h 9)).getD []
      contract% signC P on ok ([sk] ++ sized (h 7) ++ sized (h 8) ++ [h 9]) [σ, word 1]
    | "inner" => digest (part sk 64 64) 1 [] (h 7) true && digest (part sk 64 64) 2 [] (h 7) false && (ML_DSA.Sign_internal (fit _ sk) (bitsOfBytesLsb (h 7)) (fit _ (h 9))).map (·.toList) == some (h 10)
    | _ => accepted P sk (h 7) (h 9) (h 10) == ok && contract% signMuC P on ok [sk, h 7, h 9] [h 10, word 1]
  | "dsa-verify" =>
    let sizes := (h 3).length == pkBytes P && (h 7).length == sigBytes P
    if !sizes then !ok else placedAt P (part (h 7) 0 (P.lam / 4)) && FullA P (part (h 3) 0 32) &&
    match f.getD 4 "" with
    | "pure" => contract% verifyMessage P on true ([h 3, h 7] ++ sized (h 5) ++ sized (h 6)) [word ok.toNat]
    | "inner" => ML_DSA.Verify_internal (fit _ (h 3)) (bitsOfBytesLsb (h 5)) (fit _ (h 7)) == some ok
    | _ => contract% verifyMuC P on ((h 5).length == 64 || ok) [h 3, h 7, h 5] [word ok.toNat]
  | _ => none

/-! ## Rare events -/

/-- The most bytes that an entry of s₁ or s₂ needs. -/
def needed (P : ParameterSet) (ξ : Bytes) : Nat := ((List.range (P.ℓ + P.k)).map fun n =>
  least (H (((seeds P ξ).drop 32).take 64 ++ (IntegerToBytes n 2).toList) 544).toList fun z => (verdicts P z).count 1).foldl max 0

/-- The parameter set with one more hint. -/
def wider (f : List String) : ParameterSet := match f.getD 1 "" with
  | "44" => {ML_DSA_44 with ω := 81, range := by decide} | "65" => {ML_DSA_65 with ω := 56, range := by decide}
  | _ => {ML_DSA_87 with ω := 76, range := by decide}

/-- Bytes for an entry of s, attempts, a signature with ω hints, an attempt with ω + 1 hints. -/
def rare (f : List String) : List Nat :=
  let P := set f
  let h (i : Nat) := hex (f.getD i "")
  if f.getD 0 "" == "dsa-keygen" then [needed P (h 2), 0, 0, 0] else if f.getD 0 "" != "dsa-sign" || f.getD 2 "" == "0" then [0, 0, 0, 0] else
  let sk := signer P f
  let μ := match f.getD 6 "" with | "pure" => mu 0 (part sk 64 64) (h 8) (h 7) | "inner" => (H (part sk 64 64 ++ h 7) 64).toList | _ => h 7
  let n := tries P sk μ (h 9)
  [0, n, ((h 10).getLast?.map (·.toNat) == some P.ω).toNat, (decide (tries (wider f) sk μ (h 9) < n)).toNat]

def main : List String → IO UInt32
  | "rare" :: files => do
    let lines ← files.flatMapM fun f : String => (·.toList) <$> IO.FS.lines f
    let r := (lines.map fun l => Task.spawn fun _ => rare (l.splitOn " ")).map (·.get)
    let column (j : Nat) := r.map (·[j]!)
    IO.println s!"at most {(column 0).foldl max 0} bytes for an entry of s ({(column 0).countP (272 < ·)} seeds with a third block), \
      {(column 1).foldl max 0} attempts; {(column 2).sum} signatures with ω hints, {(column 3).sum} after an attempt with ω + 1"
    pure 0
  | files => runFiles files passes
