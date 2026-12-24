import Refine.Pingo.Statement.Calls
import Refine.Pingo.Statement.Draws
import Refine.Pingo.Statement.Keys
import Rust.PingoBound.Funs
/-! # The parts of late binding

Radii, the latent, veils, the nonce and the relation of form 3 in section 13 of specs/pingo.md. Proposals, thresholds, the rotation, Entries, the
claim, Fold and Point are the model's functions, and Nonce is the program of Statement.Draws. The shifts of the coins, the veils, sizes and centres, the order
of the 327 entries, the 38th weight, the changed equation (R3) and (R11) are this text's reading of the specification. ct::secret is read as the
identity. No law of a value, no soundness, no hiding and nothing on what opens is claimed. Statement.LateSteps has the steps of a pool in this form. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs firstKept retry)
open _root_.Pingo.Relation (Entry Shared)
open _root_.Pingo.Squares (Vectors)
open Folding (Triple)
open Coin (Row)
open List (ofFn)
namespace Late

/-! ## Radii and the latent -/

def dropped (l : ℕ) : ℕ := [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0][l]!
def radiusIn (l : ℕ) : Flow → ℕ → Option (ℤ × ℕ) := firstKept 31 fun b => let rad := Scores.proposed l (number (b.take 16))
  if (number (b.drop 16) / 2 ^ dropped l : ℕ) < Scores.threshold l rad then some rad else none
def radiiAt (f : Flow) (i : ℕ) : Option (List ℤ × ℕ) :=
  (List.range 16).foldlM (fun y l => (radiusIn l f y.2).map fun r => (y.1 ++ [r.1], r.2)) ([], i)
def InShells (ρ : List ℤ) : Prop := ∀ l < 16, Squares.least l ≤ (ρ[l]! + 2 ^ 99) / 2 ^ 100 ∧ (ρ[l]! + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends l
/-- radii draws sixteen radii whose roundings lie in the ranges of their shells, rounded rounds them, and draw forms the latent at the radius of the rank's shell. -/
def Radii : Prop := Words64 →
  (∀ d f i out, Gives d f i → Runs (latent.late.radii d out) (radiiAt f i) fun r y => Gives r.1 f y.2 ∧ ints r.2.val = y.1 ∧ InShells y.1) ∧
  ∀ ρ : Std.Array I128 16#usize, InShells (ints ρ.val) →
    latent.late.rounded ρ ⦃ r => ints r.val.val = (ints ρ.val).map fun x => (x + 2 ^ 99) / 2 ^ 100 ⦄ ∧
    ∀ (x : latent.Fixed) (w : latent.Twist) hat T, IntsAre x.direction.val hat → ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 → x.u.val < 2 ^ 32 →
      w.shift.val < 2 ^ 32 → IsRotation w.rotation T → let l := Scores.shell (Scores.rank x.u.val w.shift.val)
      let g (t : Fin 257) := (ints ρ.val)[l]! * T.turned hat t / 2 ^ 112
      latent.late.draw x ρ w ⦃ r => IsLatent r (l, (ints ρ.val)[l]!, g) ∧ ∑ t, g t ^ 2 < 2 ^ 170 ⦄

/-! ## Veils and the nonce -/

/-- The veils toward the other active signers, with plus toward a higher place. -/
def veilOf {Γ : Family} (K : Signer Γ) (actives : List (Place Γ)) (x : Bytes) : Option (Common.Vec 6 Fq) :=
  ((actives.filter (· ≠ K.j)).mapM fun p => (Run.below (K.ofPair "pingo/veil" x p)).map fun v (c : Fin (6 * 256)) =>
    (if K.j < p then 1 else -1) * ((v[c.val]! : ℕ) : Fq)).map List.sum
def six (z : List Mldsa.Poly) : Common.Vec 6 Fq := fun c => (((z[c.val / 256]!).val[c.val % 256]!).val : Fq)
/-- Nonce, with the test and the cells on the image plus the veil v. -/
def nonceAt (r : Row) (S : Shaped) (A : Common.Mat) (g : Fin 257 → ℤ) (v : Common.Vec 6 Fq) (f : Flow) : ℕ → Option (Nonce × ℕ) :=
  retry (fun i => do
    let n ← firstKept 64 (baseOf r) f i
    pure (← rounding (read f n.2 64) (centreBy r S g n.1), n.2 + 64)) fun y => ∀ c, (Common.image A (JointTest.parts y) + v) c ≠ -1
/-- The veils of signers with one signer set and equal keys at both ends of each pair sum to zero. -/
def Cancels : Prop := ∀ (Γ : Family) (K : Place Γ → Signer Γ) (actives : List (Place Γ)) x (v : Place Γ → Common.Vec 6 Fq), actives.Nodup →
  (∀ p q, (K p).j = p ∧ (K p).S = (K q).S ∧ (K p).pair q = (K q).pair p) → (∀ p ∈ actives, veilOf (K p) actives x = some (v p)) → (actives.map v).sum = 0
/-- veil sums the veils, and build is Nonce on the veiled image, which is Nonce itself at the veil zero. That build fails to end where the
program does rests on Prompt. -/
def Veils : Prop := Cancels ∧ (∀ r S A g, nonceAt r S A g 0 = Pingo.nonceAt r S A g) ∧ (Words64 →
  (∀ (Γ : Family) (key : key.Key) (K : Signer Γ) (a : Slice Usize) (actives : List (Place Γ)) (x : Slice U8), IsKey key K →
    nats a.val = actives.map (·.val) → actives.length ≤ 17 → x.length ≤ 95 →
    Runs (nonce.late.label >>= fun l => nonce.late.veil key l a x) (veilOf K actives (bytes x.val)) fun r y =>
      r.val.length = 6 ∧ Mldsa.AllRed r.val.val 6 ∧ six r.val.val = y) ∧
  ∀ (G : key.Group) r, OnRow G.d r → ∀ A (t : key.Turn) S d f i (g0 : Slice I128) g (v : Slice Mldsa.Poly), IsGroup G A → IsShape t.shape r S →
    Gives d f i → ints g0.val = (ofFn g).take 256 → ∑ k : Fin 257, g k ^ 2 < 2 ^ 170 → v.length = 6 → Mldsa.AllRed v.val 6 →
    (Prompt → nonceAt r S (Fips204.toMat A) g (six v.val) f i = none → nonce.late.build d G t g0 v = .div) ∧
    ∀ y ∈ nonceAt r S (Fips204.toMat A) g (six v.val) f i, nonce.late.build d G t g0 v ⦃ x d' => Gives d' f y.2 ∧
      x.y.length = 11 ∧ joined x.y.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ x.cells.length = 6 ∧ x.cells.val.flatMap (nats ·.val) =
        ofFn fun k => (JointTest.cells (Common.image (Fips204.toMat A) (JointTest.parts y.1) + six v.val) k).val ⦄)

/-! ## The relation -/

def least (l : ℕ) : ℤ := Scores.start (l + 1)
/-- The 327 entries: direction and u, the radii ρ, and the later entries. -/
def listOf {R : Type} (s : Entry → R) (ρ : Fin 16 → R) : List R := (order s).take 258 ++ ofFn ρ ++ (order s).drop 258
/-- Entries, with the roots of the new (R3) and the test of (R11). -/
def entriesOf (x : Squares.Secrets) (r : Row) (P : Relation.Public) (ρ : Fin 16 → ℤ) : Option (Shared ℤ) :=
  let u := Squares.four (4 * ((x.rank P - least (x.shell P)) * (Scores.start (x.shell P) - 1 - x.rank P)) + 1)
  if (ofFn ρ)[x.shell P]! = x.radius then (x.entries r P).map fun s => { s with later := fun | .root3 i => u i | e => s.later e } else none
/-- The model's claim, changed at the rank (place 434) and at the shell bits (places 405 to 420). The 38th weight is that of (R11). -/
def claimOf (r : Row) (P : Relation.Public) (s : Shared F) (ρ : Fin 16 → F) (x : F) (w : ℕ → F) : Triple F :=
  let g := Folding.claimOf r P s x (w ·)
  ⟨fun i => if i = 434 then g.X i - ∑ l ∈ Finset.range 16, (least l : F) * g.X (405 + l) else g.X i,
    fun i => if 405 ≤ i ∧ i < 421 then g.Y i + w 37 * (ofFn ρ)[i - 405]! else g.Y i, g.Z + w 37 * s.later .radius⟩
def weights (nm : Bytes) (sent : ℕ) (masked : List ℤ) (i : ℕ) : F :=
  drawF (stream cshake "pingo/fold" [[0], nm, two sent, masked.flatMap put16]) (64 + 32 * i)
def foldingOf (r : Row) (P : Relation.Public) (nm : Bytes) (s : Shared F) (ρ : Fin 16 → F) (masked : List ℤ) (μ : List F) : List F :=
  let g := claimOf r P s ρ μ[18]! (weights nm P.sent.val masked)
  let t := sure (Common.fixed (folds 0) (Prod.fst <$> (Folding.fold 9 g.X g.Y (pairs μ)).serve (Folding.chain (S := shape 0))
    (0, (folds 0 (.first ⟨nm, P.sent.val, masked⟩)).1)))
  listed t.v t.x
def pointOf (r : Row) (P : Relation.Public) (nm : Bytes) (s : Shared F) (ρ : Fin 16 → F) (masked : List ℤ) (v μ : List F) : F :=
  let c := sure (Common.fixed (folds 0) (Folding.coins ⟨⟨nm, P.sent.val, masked⟩, pairs v, v[18]!⟩))
  Folding.point 9 (pairs v) c.s v[18]! c.γ (pairs μ) (claimOf r P s ρ μ[18]! (weights nm P.sent.val masked))
def centre (l : ℕ) : ℤ := if l = 0 then (2 ^ 15 + Scores.ends 0) / 2 else (Scores.ends (l - 1) - 1 + Scores.ends l) / 2
def size (l : ℕ) : ℕ := if l = 0 then 14 else if l = 15 then 13 else 10

/-- The tables of sizes and centres. -/
def Tables : Prop := relation.late.SIZES ⦃ s => nats s.val = listOf Entry.size (size ·) ⦄ ∧
  ∀ i : Usize, i.val < 327 → relation.late.centre i ⦃ c => c.val = (listOf Entry.centre (centre ·))[i.val]! ⦄
/-- entries on honest secrets, with short values also where its test fails, prove, and point on any sent values. -/
def Relates : Prop := Words64 → ∀ d r st nm P, OnRow d r → IsPublic st nm P →
  (∀ w x (radii : Std.Array I64 16#usize) ρ, IsSecret w x P → x.Honest r P → IntsAre radii.val ρ → relation.late.entries d st w radii ⦃ v ok =>
    v.val.length = 327 ∧ (∀ y ∈ v.val.val, |y.val| ≤ 2 ^ 120) ∧ (if ok then some (ints v.val.val) else none) = (entriesOf x r P ρ).map fun s => listOf s.entry ρ ⦄) ∧
  ∀ (masked : Slice I128) (fold : Slice field.Fe) μ, masked.length = 327 → Holds fold.val μ → μ.length = 19 →
    (∀ (s : Shared ℤ) ρ (x : Slice I128) (w : relation.Witness), ints x.val = listOf s.entry ρ → IntsAre w.kappa.val s.kappa →
      (nats w.sums.val).map Nat.cast = ofFn s.sums → relation.late.prove d st w x masked fold ⦃ y =>
        Holds y.val.val (foldingOf r P nm (s.map Int.cast) (ρ ·) (ints masked.val) μ) ⦄) ∧
    ∀ (s : Shared F) ρ sent v (masks kappa : Slice field.Fe) m sums, (∀ x ∈ masked.val, |x.val| < 2 ^ 126) → Holds sent.val v →
      Holds masks.val m → m.length = 327 →
      listOf s.entry ρ = (listOf Entry.centre (centre ·)).mapIdx (fun i c => (((ints masked.val)[i]! + c : ℤ) : F) - m[i]!) →
      Holds kappa.val (ofFn s.kappa) → Holds sums.val (ofFn s.sums) →
      relation.late.point d st masked sent masks fold kappa sums ⦃ y => Is y (pointOf r P nm s ρ (ints masked.val) v μ) ⦄
/-- The left sides of the model's 37 equations, with the new (R3). -/
def leftOf {R : Type} [CommRing R] (r : Row) (P : Relation.Public) (s : Shared R) : Relation.Rule → R
  | .r3 => 4 * ((s.rank P - ∑ l : Fin 16, s.e l * least l) * (s.lastRank - s.rank P)) + 1
  | q => Relation.left r P s q
/-- <X, Y> - Z is the sum of the residues of these equations, each times its weight and sign, and of the residue of (R11) times its weight.
On honest secrets and a row with B at most 0.17, entries that pass make it zero under all weights. -/
def Weighs : Prop := (∀ r P (s : Shared F) ρ x w, let c := claimOf r P s ρ x w
    Folding.dot 512 c.X c.Y - c.Z = ∑ q : Relation.Rule, w q.index * (q.sign * (leftOf r P s q - Relation.right r P s q)) +
      w 37 * (∑ l, s.e l * ρ l - s.later .radius)) ∧
  ∀ r P (x : Squares.Secrets) ρ, Relation.dev r ≤ 0.17 → x.Honest r P → ∀ s ∈ entriesOf x r P ρ, ∀ y w,
    (claimOf r P (s.map Int.cast) (ρ ·) y w).Holds 512

def Parts : Prop := Radii ∧ Veils ∧ Tables ∧ Relates ∧ Weighs

end Late
end Refine.Pingo
