import Refine.GlazeDealer.Statement.Deal
import Refine.Glaze.Statement.AsCode
import Refine.Glaze.Statement.Honest
/-! # What the dealer's keys meet

These are the laws on keys that the claims of Refine.Glaze take as premises. -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq Pair)
open Fips204 (R Rq real modq toRq pkDecode ringProduct hintFor useHint sigEncode)
open Mldsa (par used intProduct ballLoop)
open _root_.Glaze.Game (Row rows Party PieceSet B32 dealt)
open Play (Flat Holds₅ Setup Outer shapeOf)
open List (range Forall₂)

/-- The keys K are those of one signer set of the group. Each meets the premises on a key, fits the group, and has its scale,
pair keys that are apart and an own key apart from these. The shares add up modulo q. This binds no secret: keys formed from t alone can be ready. -/
structure Ready (g : session.Group) (A : MatrixOf g) (K : List session.Key) : Prop where
  set : let S := K.map (·.id.val); S.length = (setting g).signers ∧ S.Pairwise (· < ·) ∧ (∀ i ∈ S, i < (setting g).n) ∧
    ∀ k ∈ K, (keyOf k).set = S
  keys : ∀ k ∈ K, (keyOf k).Ok ∧ Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf k.tested) ∧
    (∀ O : Outside, O.H = cshake → (keyOf k).Fits O (setting g)) ∧ (keyOf k).Sound (setting g)
  own : ∀ k ∈ K, OwnApart (keyOf k).pairs k.id.val
  adds : AddsUp A (pkDecode _ (setting g).pk).2 (g.public.t0.val.map ip) (setting g).scale (g.centre.map (·.val.map ip))
    (K.map fun k => (keyOf k).share)
/-- Both parties of each pair hold one key. -/
def Paired (K : List session.Key) : Prop := ∀ a ∈ K, ∀ b ∈ K, (keyOf a).pairs[b.id.val]! = (keyOf b).pairs[a.id.val]!

/-- The keys are paired, and each passes the test of Pool1 on the share. -/
def Fitted (r : params.Row) (K : List session.Key) : Prop := Paired K ∧ ∀ k ∈ K, Tied r k

/-- **Keys that are ready and fitted pass both tests** that open the public Pool1. -/
def Opened : Prop := ∀ g A K, Ready g A K → Fitted g.row K → ∀ k ∈ K, Opens g k

/-- **The keys of assemble are ready and fitted**, under the premises of Assembles. -/
def AssembledKeys : Prop := ∀ [Ext] (r : params.Row) π p (u : Option (Vec Ints)) (M : Vec dealer.Member) A g K,
  Words64 → IsRow r → Given r p A →
  dealer.assemble r π p u M = .ok (.Ok (⟨g⟩, K)) → ∃ A' L, HEq A' A ∧ Made g A' L ∧ Ready g A' K.val ∧ Fitted r K.val ∧ g.row = r
/-- **deal_for never panics on the 31 rows with no number, and its keys are ready and fitted**, where its draws end. -/
def DealtKeys : Prop := ∀ [Ext] (r : params.Row) (π : Params) (seed : Seed), Words64 → IsRow r →
  ∀ y ∈ deal r π.hash_bytes.val (bytes seed.val), dealer.deal_for r π seed ⦃ z => ∀ g K, z = .Ok (⟨g⟩, K) →
    ∃ A L, HEq A (y.matrix r.format) ∧ bytes g.public.rho.val = y.rho ∧ (g.row = r ∧ g.proof = π ∧ g.per_block = r.per_block) ∧ Made g A L ∧ Ready g A K.val ∧ Fitted r K.val ∧
      K.val.map (·.id.val) = range r.n.val ⦄
/-- **The pieces of a deal add up**, so its members are whole just if no pair key or own key is zero or repeats. -/
def Sums : Prop := ∀ (r : params.Row) hash seed p M, IsRow r ∨ IsListed r → r.t = r.n → ∀ y ∈ deal r hash seed, y.Held r p M →
  (Whole r p (y.matrix _) none M ↔ M.Pairwise (fun a b => ∀ x < r.n.val, ∀ z < r.n.val,
      (strs a.pairs.val)[x]! = (strs b.pairs.val)[z]! → x = b.id.val ∧ z = a.id.val) ∧ ∀ m ∈ M, OwnApart (strs m.pairs.val) m.id.val ∧
    let x := others (strs m.pairs.val) (ids M) m.id.val; .replicate 32 0 ∉ x ∧ x.Nodup)
/-- Each entry loads under the name of the public key, and the keys are ready in each group that is made on the row. -/
def Loading [Ext] (l : list.List) (r : params.Row) (p : fips.Public) (A : Matrix r.format) (u : Option (List Ints))
    (E : List list.Entry) (more : List session.Key → Prop) : Prop :=
  ∀ x, bytes x.val = nameOf p → ∃ K, Forall₂ (fun e k => list.load x l e = .ok (.Ok k)) E K ∧ more K ∧
    ∀ g A' L file, MadeListed g A' L file → g.row = r → g.public = p → g.centre.map (·.val) = u → HEq A' A →
      (file = none ↔ r.dev0.val = 0) → Ready g A' K
/-- **The entries that entries gives load**, and their keys are fitted. -/
def EntriesLoad : Prop := ∀ [Ext] l (r : params.Row) p A (u : Option (Slice Ints)) M E, Words64 →
  IsListed r → Given r p A →
  dealer.entries l r.number p u M = .ok (.Ok E) → Loading l r p A (u.map (·.val)) E.val (Fitted r)
/-- **So do those of deal_listed**, which gives entries at N = T only. -/
def ListedLoad : Prop := ∀ [Ext] (l : list.List) c π seed p E, Words64 →
  Listed.CheckList c (nats l.rows.val) (nats l.sets.val) →
  dealer.deal_listed l π seed = .ok (.Ok (p, E)) → Forall₂ (fun (E : Vec list.Entry) n => ∀ r, IsListed r → r.number = n →
    let A := Mldsa.matrixOf _ real used (bytes p.rho.val); Given r p A ∧ Loading l r p A none E.val (Fitted r)) E.val l.rows.val
/-- **Ready keys meet the premises on keys** of the claims on a signer and, if they are paired, of an honest run. -/
def Feeds : Prop := ∀ [Ext] g A K, Words64 → Ready g A K →
  (∀ L Z, Made g A L → Proves g.proof Z → ∀ k ∈ K, Premises g k (own g A L k Z) ranges) ∧
  (∀ L Z file, MadeListed g A L file → Proves g.proof Z → ∀ k ∈ K,
    Premises g k (ownWith g A L k Z (file.map fun b => Centred.decode (bytes b.val))) ranges) ∧
  ∀ (S : Session) (O : Outside), Paired K → O.H = cshake → S.set = K.map (·.id.val) → (∀ k ∈ K, S.key k.id.val = keyOf k) → (setting g).n < 2 ^ 16 →
    (S.set.length = (setting g).signers ∧ S.set.length < 2 ^ 16 ∧ S.set.Pairwise (· < ·) ∧ ∀ j ∈ S.set, j < (setting g).n ∧ j < 2 ^ 16) ∧
    (∀ i ∈ S.set, (S.key i).id = i ∧ (S.key i).set = S.set ∧ (S.key i).Fits O (setting g) ∧ (S.key i).Sound (setting g)) ∧
    Shared (fun i => (S.key i).pairs) S.set.toFinset

/-! ## What combine reads in an honest run -/

/-- **A z - c t1 2^13 in the members' own values.** After the twelve rounds of an honest run on ready keys, at least one, let y be the nonces that the members
drew, U the offset of the pick, z and e the two parts of the sum of y + c share / D less c u_0, and w the image of U plus the
sum of y. Then the text of combine gives a value just if U + z is short and a hint of at most omega ones turns w - e + c t0 into the w1
of the pick. No clause relates w1 to w, bounds e, or says that FIPS 204 accepts the value, which is Accepted. -/
def Signs : Prop := ∀ [Ext] g A K O (S : Session) played, let Γ := setting g; let P := par (setOf g.row.format)
  K ≠ [] → Ready g A K → S.set = K.map (·.id.val) → (∀ k ∈ K, S.key k.id.val = keyOf k) → S.Adds O Γ played →
  (∀ m ≤ 11, played m ∧ S.Replied m) → ∃ drawn : ℕ → List (Latent × Nonce),
    (∀ i ∈ S.set, ∃ p ∈ (S.state 8 i).pool, ∃ seed cm, p.state[S.b]! = .committed (drawn i) seed cm) ∧
    ∀ pick, S.Names O Γ pick → let ct := pick.ct.take (P.lambda / 4); toRq (ballLoop real used P.tau ct).1 = toRq pick.c →
      let y (i : ℕ) := (drawn i)[S.k]!.2.y; let u := g.centre.map (·.val.map ip)
      let sum (j : ℕ) : Rq := .ofFn fun x => (S.set.map fun i => Pool.bare (S.key i) pick.c (y i) (j * 256 + x.val)).sum -
        (u.elim 0 fun u => (intProduct u[j]! pick.c)[x] : ℤ)
      let z : Vector Rq P.l := .ofFn fun j => .ofFn fun x => (pick.shift j x : Fq) + (sum j)[x]
      let w := image A fun j => .ofFn fun x => (if j < P.l then pick.shift j x else 0) + (S.set.map fun i => ((y i)[j]!)[x]).sum
      let v := Fips204.add (Fips204.sub w (.ofFn fun i => sum (P.l + i)))
        (.ofFn fun i => ringProduct (toRq pick.c) (toRq (ip g.public.t0.val[i.val]!)))
      let w1 : Vector R P.k := .ofFn fun i => pick.w1[i.val]!; let h := hintFor P w1 v
      combine P A Γ.pk u pick (S.all 11) = if Vector.zipWith (Vector.zipWith (useHint P)) h v = w1 ∧
        Fips204.norm (Fips204.centre z) < P.gamma1 - P.beta ∧ Fips204.weight h ≤ P.omega
      then some (sigEncode P ct (Fips204.centre z) h) else none

/-! ## The deal beside the game -/

/-- The crate's dealer as a rule of the game at T = N: a rest is the piece, kappa is that of the check, and a deal passes if the
check passes each piece. -/
def rules (ρ : Row) (d : params.Derived) : Glaze.Game.Dealer ρ :=
  let check (x : Pair) := Listed.check (Listed.rowOf d) (Play.polys x) 1
  { cut _ _ _ := 0
    shape x t := match check x with | .ok y => y.1[t.val]! | .error _ => 0
    pass D := ∀ U, (check (D.piece U)).isOk }
/-- **At the four rows of the game with T = N, the deal is a deal of the game.** The rule meets the clause of Dealer.Sound on the
check. A deal that deal_for gives at level 192 passes the rule, and group and keys hold what the game deals on these pieces, matrix
and pair keys, as AsCode asks, and the sampler has the game's variances. The step goes one way: the code also refuses
weak pair keys. Pair keys and own keys come from the seed. The pieces come from Rime's sampler on cSHAKE256 and the matrix from rho, where the game draws
them exactly and apart, and no rate is shown, so no bound carries. -/
def InGame : Prop := ∀ a, params.ROWS = .ok a → ∀ r ∈ a.val, r.t = r.n → ∀ d, params.derive r = .ok d →
  variances r = ((5184, 100), 2175625, 10 ^ 6) ∧ ∃ ρ ∈ rows, ρ.T = r.t.val ∧ ρ.N = r.n.val ∧ let Δ := rules ρ d
    (∀ D, Δ.pass D → ∀ S : Finset (Party ρ), S.card = ρ.T → ∀ i ∈ S, ρ.Passes (Δ.rest D S i) (Δ.shape (Δ.rest D S i))) ∧
    ∀ [Ext] (π : Params) (seed : Seed) g K, Words64 → Argument.ParamsIs π Argument.level192 →
      ∀ y ∈ deal r π.hash_bytes.val (bytes seed.val),
      dealer.deal_for r π seed = .ok (.Ok (⟨g⟩, K)) →
      (g.row = r ∧ g.per_block = r.per_block ∧ ∃ A, HEq A (y.matrix .MlDsa65) ∧ Made g A Argument.level192) ∧
      ∃ (D : Glaze.Game.Deal ρ) (pair : Party ρ → Party ρ → B32) (m : Common.Rho × Common.Mat), Δ.pass D ∧ D.estimate = 0 ∧
        (∀ (U : PieceSet ρ) i, i ∉ U.1 → Play.polys (D.piece U) = y.pieces[i.val]!) ∧
        ∀ steer heavy L C n Qr Z (X : Outer), X.H = cshake → X.shake = real.H →
          X.blockCommit = Z.blockCommit ∧ X.leaf = Z.leaf ∧ X.prove = Z.prove →
          let Y : Setup := ⟨ρ, Δ, steer, heavy, shapeOf Start.reciprocal Start.root ρ, L, C, n, Qr⟩
          ∀ i : Party ρ, ∃ k ∈ K.val[i.val]?, Holds₅ (Y := Y) g (y.matrix .MlDsa65) k Z X
            (dealt (Γ := Y.G) (m, Common.image m.2 D.secret) D pair i) i .univ

/-! ## Witnesses -/

/-- At each of the 81 rows and both levels, some parts meet Given and suit the row, some members are whole, and a centred row has
installed tables. So the groups are built, entries gives entries at each numbered row, and assemble gives keys at each other row.
In the proof the key, u_0, shares and rests are zero, and a
kept pass stands in for Rate. No witness shows that a deal from a seed
ends or passes, or a whole run on ready keys. -/
def Met : Prop := Words64 → ∀ r d, params.derive r = .ok d → ∀ L ∈ Argument.levels, ∃ π p A, ∃ u : Option (Vec Ints), ∃ M : Vec dealer.Member,
  Argument.ParamsIs π L ∧ Given r p A ∧
  (IsListed r → (∃ l c, Listed.CheckList c (nats l.rows.val) (nats l.sets.val) ∧ (entries l r d p A (u.map (·.val)) M.val).isOk) ∧
    ∀ [Ext], ∃ file x, (file = none ↔ r.dev0.val = 0) ∧ Installed r p file x) ∧
  (IsRow r → (assembled r d π p A (u.map (·.val)) M.val).isOk)
/-- At each of the 31 rows with no number, assemble gives keys that are ready and paired in a group that is Made. They are zero in the proof. -/
def ReadyMet : Prop := Words64 → ∀ r, IsRow r → ∃ (_ : Ext) (g : session.Group) (A : MatrixOf g) (L : Argument.Level) (K : List session.Key),
  g.row = r ∧ g.per_block = r.per_block ∧ Made g A L ∧ Ready g A K ∧ Paired K ∧ K ≠ [] ∧
  ∃ M y, dealer.assemble r g.proof g.public g.centre M = .ok (.Ok (⟨g⟩, y)) ∧ y.val = K
/-- Control: zero shares do not add up to a key whose t is not zero. -/
def Unsummed : Prop := ∀ (k l : ℕ) (A : Vector (Vector Rq l) k) (t1 : Vector R k) t0 n,
  AddsUp A t1 t0 1 none (.replicate n []) → ∀ (i : Fin k) (c : Fin 256), ((2 ^ 13 * t1[i][c] + (t0[i.val]!)[c] : ℤ) : Fq) = 0

end Refine.Glaze.Dealer
