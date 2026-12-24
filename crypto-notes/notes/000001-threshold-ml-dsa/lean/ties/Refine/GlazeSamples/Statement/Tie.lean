import Rust.GlazeSamplesSetup.Funs
import Refine.GlazeSamples.Statement.Tags
import Refine.GlazeSamples.Statement.Bytes
import Refine.GlazeLasting.Statement.SetupCalls
/-! # The tosses, claims, tests and tie of a set-up (steps 7 to 10 of section 5 of specs/glaze-lasting-samples.md)

π holds the keys of the party with all N parties. The bound b_W and the lanes W_l are those of Refine.GlazeLasting. Tags, keys and trees are inputs here,
and Statement/SetupKeys holds step 6. A step has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeSamples.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (F Runs Words64 cshake draws firstKept stream text)
open Glaze.Argument (sample)
open GlazeLasting (ZQ AreZ IsZ Pairs drawQ lagrange need outcome packZ unpackZ)
open GlazeLasting.Setup (Ask Seats partner lanes)
open _root_.Refine.MoulinUnaided (Elt Opens RowsOf Stores)
open glaze_lasting (error.Abort zq.Zq)

/-! ## The text -/
/-- Toss A: four lanes chi' on the own secret, two lanes on the places with 1 at the own mask, and omega plus 2^23. -/
structure First where
  chi : List ℤ
  lanes : List (List ZQ)
  omega : List ℕ
def First.new (dg total : Bytes) : Option First := do
  let f := stream cshake "glaze-samples/toss-a" [dg, total]
  let (chi, i) ← draws (drawWide f) (4 * 9984) 0
  let (u, i) ← draws (draws (drawQ f) 8205) 2 i
  let (omega, _) ← draws (firstKept 4 (fun b => if number b < 255 * (2 ^ 24 + 1) then some (number b % (2 ^ 24 + 1)) else none) f) (12 * 8192) i
  pure ⟨chi, [u[0]! ++ [1, 0], u[1]! ++ [0, 1]], omega⟩
def First.w (x : First) (l i : ℕ) : ℤ := x.omega[l * 8192 + i]! - 2 ^ 23
/-- chi' v plus a mask value, in lane l. -/
def First.weighed (x : First) (v : ℕ → ℤ) (mask : ℤ) (l : ℕ) : ℤ := (∑ i ∈ range 9984, x.chi[9984 * l + i]! * v i + mask) % Q2
/-- Value 4 τ + l is that of tree τ in lane l. -/
def First.trees (x : First) (t masks : ℕ → ℤ) (j : ℕ) : ℤ := x.weighed (fun i => t (9984 * (j / 4) + i)) (masks j) (j % 4)
def First.column (x : First) (f : ℕ → ZQ) (j : ℕ) : ZQ := Tags.laneSum 8207 ((x.lanes[j % 2]!)[·]!) f (j / 2)
def packed (trees : ℕ → ℤ) (columns : ℕ → ZQ) : Bytes := packWide ((List.range 160).map trees) ++ packZ ((List.range 40).map columns)
def First.claims (x : First) (π : Pairs) (dg : Bytes) (tied y : List ZQ) : Option (List ZQ) := π.padQ "glaze-lasting/claim-pad" [dg] <|
  (List.range 12).map fun l => lagrange π.set π.place 0 * ∑ i ∈ range 8192, (x.w l i : ZQ) * tied[i]! + y[l]!
/-- The listed values of step 8, from 121 bytes. -/
def opened (b : Bytes) : Option (List ℤ × List ZQ) := do pure (← unpackWide 4 (b.take 88), ← unpackZ 2 (b.drop 88))
/-- Toss B: chi, the sum of chi_l omega_l, omega_0, lambda_j and c_j by party, and chi'. -/
structure Second where
  (chi joined zero : List ZQ)
  factors : List (ZQ × ZQ)
  mac : List Moulin.F
def Second.new (a : Ask) (x : First) (dg total : Bytes) : Option Second := do
  let f := stream cshake "glaze-samples/toss-b" [dg, total]
  let (chi, i) ← draws (drawQ f) 12 0
  let (zero, i) ← draws (drawQ f) 8192 i
  let (gamma, i) ← draws (drawQ f) (a.N - a.T) i
  let (mac, _) ← draws (draws (sample f) 3) 12 i
  pure ⟨chi, (List.range 8192).map fun i => ∑ l ∈ range 12, chi[l]! * x.w l i, zero,
    (List.range a.N).map fun j => let lam := lagrange (List.range a.N) j 0
      (lam, lam * (j + 1 : ℕ) * ∑ e ∈ range gamma.length, gamma[e]! * (j + 1 : ℕ) ^ e),
    mac.map Glaze.three⟩
/-- The sum of step 10 for prover j on the share, Y and M, or on their joined tags or keys. -/
def Second.sum (x : Second) (j : ℕ) (v : List ZQ) : ZQ := x.factors[j]!.1 * ∑ i ∈ range 8192, x.joined[i]! * v[i]! +
  x.factors[j]!.2 * ∑ i ∈ range 8192, x.zero[i]! * v[i]! + ∑ l ∈ range 12, x.chi[l]! * v[8192 + l]! + v[8204]!
def Second.ties (x : Second) (rho : List ZQ) (w : List ℤ) : Except error.Abort Unit := need (rho.sum = ∑ l ∈ range 12, x.chi[l]! * w[l]!) .Tie
def Second.factor (x : Second) (y : First) (k : Fin 8204) : Moulin.F :=
  if k.val < 8192 then ∑ l ∈ range 12, ((y.w l k : ℤ) : F) • x.mac.getD l 0 else x.mac.getD (k.val - 8192) 0
def Second.constant (x : Second) (w : List ℤ) : Moulin.F := -∑ l ∈ range 12, ((w[l]! : ℤ) : F) • x.mac.getD l 0
/-- The hash of the listed entry and the sums for each partner, handed under its tag. -/
def hashes (a : Ask) (π : Pairs) (step : ℕ) (dg listed : Bytes) (sums : List Bytes) : Bytes := (List.range (a.N - 1)).flatMap fun k =>
  π.hand (partner π.place k) step dg (Packed.sums dg π.place (partner π.place k) listed sums[k]!)
def tagged (a : Ask) (π : Pairs) (step : ℕ) (dg handed : Bytes) : Except error.Abort Unit :=
  need (∀ k < a.N - 1, (π.handed (partner π.place k) step dg ((handed.drop (96 * k)).take 96)).isSome) .Tag
/-- The digit tests of all partners on listed entries of n bytes, with one verdict. -/
def test (a : Ask) (π : Pairs) (n : ℕ) (dg handed listed : Bytes) (due : List Bytes) : Except error.Abort Unit :=
  need (∀ k < a.N - 1, let j := partner π.place k
    Packed.sums dg j π.place ((listed.drop (n * j)).take n) due[k]! = (handed.drop (96 * k)).take 64) .Column

/-! ## The calls -/
def Sized (s : setup.shape.Shape) (a : Ask) : Prop := s.form = params.Form.SAMPLES ∧ s.threshold.val = a.T ∧ s.parties.val = a.N ∧ a.Fits
/-- The code holds chi' in eight pieces of 22 bits. -/
structure FirstIs (f : setup.tie.First) (x : First) : Prop where
  chi : x.chi.length = 4 * 9984 ∧ (∀ c ∈ x.chi, 0 ≤ c ∧ c < Q2) ∧ f.chi.val.length = 32 * 9984 ∧
    ∀ l < 4, ∀ p < 8, ∀ i < 9984, f.chi.val[(8 * l + p) * 9984 + i]!.val = x.chi[9984 * l + i]! / 2 ^ (22 * p) % 2 ^ 22
  lanes : Tags.Lanes IsZ f.lanes.val 2 8207 fun l v => (x.lanes[l]!)[v]!
  omega : nats f.omega.val = x.omega ∧ x.omega.length = 12 * 8192 ∧ ∀ w ∈ x.omega, w ≤ 2 ^ 24
def SecondIs (a : Ask) (s : setup.tie.Second) (x : Second) : Prop := (AreZ s.chi.val x.chi ∧ x.chi.length = 12) ∧
  (AreZ s.joined.val x.joined ∧ x.joined.length = 8192) ∧ (AreZ s.zero.val x.zero ∧ x.zero.length = 8192) ∧
  (List.Forall₂ (fun (u : Std.Array zq.Zq 2#usize) v => AreZ u.val [v.1, v.2]) s.factors.val x.factors ∧ x.factors.length = a.N) ∧
  List.Forall₂ Elt s.mac.val x.mac ∧ x.mac.length = 12
/-- n entries of size 2^23 at most, and n residues. -/
def Short (l : List I32) (n : ℕ) (f : ℕ → ℤ) : Prop := Tags.Holds (·.val = ·) l n f ∧ ∀ i < n, |f i| ≤ 2 ^ 23
def Residues (l : List moulin_mpc.ring.int192.I192) (n : ℕ) (f : ℕ → ℤ) : Prop := Tags.Bigs l n f ∧ ∀ i < n, 0 ≤ f i ∧ f i < Q2
def SideIs (s : setup.keys.Side) (t masks : ℕ → ℤ) (f : ℕ → ZQ) : Prop :=
  Short s.trees.val (40 * 9984) t ∧ Residues s.masks.val 160 masks ∧ s.long.val.length = 20 * 9984 ∧ Tags.IsTable IsZ s.table 8207 f
def Texts (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) (x : List Bytes) : Prop := v.val.map (text ·.val) = x ∧ ∀ y ∈ x, y.length < 2 ^ 32

/-- **Toss A.** -/
def Tossed [Ext] : Prop := ∀ s a dg total, Sized s a → Runs (setup.tie.First.new s dg total) (First.new (bytes dg.val) (bytes total.val)) FirstIs
/-- **The sums of step 8.** -/
class Weights [Ext] : Prop where
  opens : ∀ {f x os masks v} (o : setup.keys.Own), FirstIs f x → Short o.secret.val 9984 os → Residues o.masks.val 4 masks → Tags.Holds IsZ o.values.val 8207 v →
    f.open o ⦃ r => Residues r.own.val 4 (fun l => x.weighed os (masks l) l) ∧ Tags.Holds IsZ r.columns.val 2 fun l => ∑ i ∈ range 8207, (x.lanes[l]!)[i]! * v i ⦄
  sums : ∀ {f x s t masks g}, FirstIs f x → SideIs s t masks g → f.sums s ⦃ r => text r.val = packed (x.trees t masks) (x.column g) ⦄
  expected : ∀ {f x t masks g nu d own u} (h : setup.keys.Held) (o : setup.tie.Opened), FirstIs f x → SideIs h.keys t masks g →
    Tags.Holds (·.val = ·) h.missing.val 40 nu → (∀ i < 40, |nu i| ≤ 64) → Tags.Smalls h.digits.val d 2048 → Residues o.own.val 4 own → Tags.Holds IsZ o.columns.val 2 u →
    f.expected h o ⦃ r => text r.val = packed (fun j => (nu (j / 4) * own (j % 4) - x.trees t masks j) % Q2) fun j => x.column g j - d (j / 2) * u (j % 2) ⦄
/-- **Claims, toss B, its sums and the element of the MAC check.** -/
class Ties [Ext] : Prop where
  claims : ∀ {a f x p π u v} dg (tied y : Slice zq.Zq), FirstIs f x → Seats p π a → AreZ tied.val u → u.length = 8192 → AreZ y.val v → v.length = 12 →
    Runs (f.claims p dg tied y) (x.claims π (bytes dg.val) u v) fun r z => AreZ r.val z ∧ z.length = 12
  second : ∀ {s a f x} (set : Slice Usize) dg total, Sized s a → FirstIs f x → nats set.val = List.range a.N →
    Runs (setup.tie.Second.new s f set dg total) (Second.new a x (bytes dg.val) (bytes total.val)) (SecondIs a)
  sum : ∀ {a s x v} (j : Usize) (y : Slice zq.Zq), SecondIs a s x → j.val < a.N → AreZ y.val v → 8205 ≤ v.length → s.sum j y ⦃ r => IsZ r (x.sum j.val v) ⦄
  element : ∀ {a s x f y R first} {S : RowsOf 1 8204} (w : Slice I64), SecondIs a s x → FirstIs f y → Stores R first S → w.length = 12 →
    s.element f R w ⦃ o => Opens o first S (fun _ => x.factor y) fun _ => x.constant (ints w.val) ⦄
/-- **Bytes and tests**, on all bytes of the lengths named. -/
class Tests [Ext] : Prop where
  read : ∀ b : Slice U8, 88 ≤ b.length → setup.tie.Opened.read b ⦃ r =>
    Option.Rel (fun (o : setup.tie.Opened) y => Bigs o.own.val y.1 ∧ AreZ o.columns.val y.2) r (opened (bytes b.val)) ⦄
  write : ∀ {u v} (o : setup.tie.Opened), Bigs o.own.val u → (∀ y ∈ u, 0 ≤ y ∧ y < Q2) → u.length = 4 → AreZ o.columns.val v → v.length = 2 →
    o.write ⦃ r => text r = packWide u ++ packZ v ⦄
  lanes : ∀ {s a} (x : Slice U64), Sized s a → x.length = 36 → setup.tie.lanes s x ⦃ r => outcome (fun v : alloc.vec.Vec I64 => ints v.val) r = lanes a (nats x.val) ⦄
  ties : ∀ {a s y R} (x : Slice zq.Zq) (w : Slice I64), SecondIs a s y → AreZ x.val R → w.length = 12 → s.ties x w ⦃ r => outcome id r = y.ties R (ints w.val) ⦄
  hashes : ∀ {a p π K} step dg (listed : Slice U8) k, a.Fits → Seats p π a → listed.length < 2 ^ 32 → Texts k K → K.length = a.N - 1 →
    setup.tie.hashes p step dg listed k ⦃ r => text r = hashes a π step.val (bytes dg.val) (bytes listed.val) K ⦄
  tagged : ∀ {a p π} step dg (handed : Slice U8), a.Fits → Seats p π a → handed.length = 96 * (a.N - 1) →
    setup.tie.tagged p step dg handed ⦃ r => outcome id r = tagged a π step.val (bytes dg.val) (bytes handed.val) ⦄
  test : ∀ {a p π K n} dg (handed listed : Slice U8) k, a.Fits → Seats p π a → handed.length = 96 * (a.N - 1) → listed.length = n * a.N → n < 2 ^ 16 →
    Texts k K → K.length = a.N - 1 → setup.tie.test p dg handed listed k ⦃ r => outcome id r = test a π n (bytes dg.val) (bytes handed.val) (bytes listed.val) K ⦄

/-- Each class follows from the laws of the layers below it. -/
def Tossed.Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [Wide.Laws], Tossed
def Weights.Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [Wide.Laws] [Tags.Laws modQ onQ IsZ], Weights
def Ties.Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide], Ties
def Tests.Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [Wide.Laws] [Packed.Laws], Tests

end Refine.GlazeSamples.Tie
