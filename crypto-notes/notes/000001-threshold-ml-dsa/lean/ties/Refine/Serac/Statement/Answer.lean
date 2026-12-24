import Refine.Serac.Statement.Sign
import Rust.Serac.Funs.Answer
/-! # The number D, deposits, Open and Answer

Algorithms 4 and 5 of specs/serac.md, the term of D in step 3 of Algorithm 7, and the labels of section 10. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Common.Negacyclic (mul conj)
open Fips204 (Rq)
open Refine.Mldsa (read rq centre1 norm1)
open _root_.MoulinCores (Chal gain cross)

/-! ## T(c) -/
/-- The weights of T(c) on û, and on Γ₀ to Γ₁₂₇. -/
def onU (c : Chal) : List Fp := List.ofFn fun i => (c i : Fp)
def onGamma (k : ℕ) (c : Chal) : List Fp :=
  List.ofFn fun i : Fin 128 => ((if i.val = 0 then 1 else 2) * gain k * mul c (conj c) (i.castLE (by omega)) : ℤ)
def statistic (k : ℕ) (c : Chal) (u Γ : List Fp) : Fp := dot (onU c) u + dot (onGamma k c) Γ
def IsStatistic (t : answer.Statistic) (k : ℕ) (c : Chal) : Prop :=
  RedP t.c.val ∧ resPs t.c.val = onU c ∧ RedP t.gamma.val ∧ resPs t.gamma.val = onGamma k c

/-! ## Lists of values over P and in K -/
@[ext] structure Both where (p : List Six) (k : List K)
def both (x : deposits.Both) : Both := ⟨elsSix x.p.val, elsK x.k.val⟩
/-- x holds a values over P and b in K. -/
def Sized (x : deposits.Both) (n : ℕ × ℕ) : Prop := x.p.val.length = n.1 ∧ x.k.val.length = n.2 ∧ RedSix x.p.val
def IsBoth (x : deposits.Both) (y : Both) : Prop := RedSix x.p.val ∧ both x = y
def bothBytes (n : ℕ × ℕ) : ℕ := (6 * n.1 * 49 + 7) / 8 + 32 * n.2
namespace Both
def zeros (n : ℕ × ℕ) : Both := ⟨.replicate n.1 0, .replicate n.2 0⟩
def add (x y : Both) : Both := ⟨.zipWith (· + ·) x.p y.p, .zipWith (· + ·) x.k y.k⟩
def scale (L : Fp × K) (x : Both) : Both := ⟨x.p.map (· * inSix L.1), x.k.map (· * L.2)⟩
def write (x : Both) : Bytes := sixesBytes x.p ++ x.k.flatMap kBytes
/-- The values from exactly their bytes. -/
def parse (n : ℕ × ℕ) (b : Bytes) : Option Both :=
  let first := bothBytes (n.1, 0)
  if b.length = bothBytes n then (unpackP (6 * n.1) (b.take first)).map fun l =>
    ⟨(List.range n.1).map fun i => sixFrom (l.drop (6 * i)), (List.range n.2).map fun i => kOf ((b.drop (first + 32 * i)).take 32)⟩
  else none
/-- x plus all values that some strings hold, unless one is malformed. -/
def sum (x : Both) (n : ℕ × ℕ) (all : List Bytes) : Option Both := (all.mapM (parse n)).map (·.foldl add x)
/-- x plus σ times the elements of the stream s, and plus those of t. -/
def shift (x : Both) (s t : Tape) (σ : ℤ) : Option Both := do
  let p ← (x.p.mapM fun v : Six => (v + σ • ·) <$> nextSix s).run' 0
  let k ← (x.k.mapM fun v => (v + ·) <$> nextK t).run' 0
  pure ⟨p, k⟩
end Both

/-! ## Deposits -/
/-- The places of a pool, of a kit and of a nonce of the batch g. -/
inductive Lot | pool | kit (i : ℕ) | nonce (g : Bytes) (i : ℕ)
def Lot.sizes (t : ℕ) : Lot → ℕ × ℕ | pool => (129, 1) | kit _ => (1 + t, 63 + t) | nonce .. => (256, 0)
def Lot.label (h l : ℕ) : Lot → Bytes
  | pool => .replicate 64 0 ++ le 1 h ++ le 1 l ++ le 1 0 ++ le 2 0
  | kit i => .replicate 64 0 ++ le 1 h ++ le 1 l ++ le 1 1 ++ le 2 i
  | nonce g i => g ++ le 1 h ++ le 1 l ++ le 1 2 ++ le 2 i
/-- The streams of the hand pads of helper h and signer l under their layer key, over P and in K. The sealed form names kid. -/
def handTapes (kid : Option Bytes) (key pool : Bytes) (y : Lot) (h l : ℕ) : Tape × Tape :=
  let x := pool ++ y.label h l
  match kid with
  | none => (prf key "serac/hand-p" x, prf key "serac/hand-k" x)
  | some kid => (prf key "serac/sealed-hand-p" (kid ++ x), prf key "serac/sealed-hand-k" (kid ++ x))
/-- x plus these pads. -/
def handed (kid : Option Bytes) (key pool : Bytes) (y : Lot) (h l : ℕ) (x : Both) : Option Both :=
  x.shift (handTapes kid key pool y h l).1 (handTapes kid key pool y h l).2 1

section
variable (sh : key.Share) (layer : List Bytes)
/-- The weights of the holder over a set, modulo P and in E. -/
def weights (O : ℕ) : Fp × K := (weight pointP 0 O sh.me.val, weight (pointE (deg sh.group.profile.cores)) 0 O sh.me.val)
/-- The sum of a signer's hand pads with all helpers. -/
def hands (S : ℕ) (pool : Bytes) (y : Lot) : Option Both :=
  (helpers sh.group.profile S).foldlM (fun x h => handed (sealedKid sh.group) layer[h]! pool y h sh.me.val x) (.zeros (y.sizes (T sh.group.profile)))
/-- A helper's deposit of the products x. -/
def deposit (S : ℕ) (pool : Bytes) (y : Lot) (x : Both) : Option Bytes :=
  ((listed S).foldlM (fun x l => handed (sealedKid sh.group) layer[l]! pool y sh.me.val l x)
    (x.scale (weights sh (everyone sh.group.profile)))).map Both.write
/-- The products at the places of a pool, a kit and a nonce, under the blinds λ. -/
def atPool (β : Twin) : Both := ⟨(resPs sh.gamma.val).map (β.1 * inSix ·) ++ [β.1], [β.2]⟩
def atKit (β : Twin) (κ : items.Kit) : Both :=
  let screened := κ.factors.val.map fun x => twin x * twin κ.screens
  ⟨β.1 * inSix (resP κ.mask) :: screened.map (·.1),
    ((nats κ.products.val).drop 1).map (β.2 * inE (deg sh.group.profile.cores) ·) ++ screened.map (·.2)⟩
def atNonce (β : Twin) (y : items.Nonce) : Both := ⟨(resPs y.u.val).map (β.1 * inSix ·), []⟩
/-- One message lists the pool and then its kits, or the nonces of the batch g. -/
def poolDeposits (S : ℕ) (pool : Bytes) (β : Twin) (kits : List items.Kit) : Option Bytes := do
  let head ← deposit sh layer S pool .pool (atPool sh β)
  let rest ← kits.zipIdx.mapM fun x => deposit sh layer S pool (.kit x.2) (atKit sh β x.1)
  pure (head ++ rest.flatten)
def nonceDeposits (S : ℕ) (pool : Bytes) (β : Twin) (g : Bytes) (nonces : List items.Nonce) : Option Bytes :=
  (nonces.zipIdx.mapM fun x => deposit sh layer S pool (.nonce g x.2) (atNonce β x.1)).map List.flatten
end
/-- The coordinator's sums over the helpers' messages, for items of these sizes in turn. -/
def summed (sizes : List (ℕ × ℕ)) (all : List Bytes) : Option (List Both) :=
  if ∀ m ∈ all, m.length = (sizes.map bothBytes).sum then
    sizes.zipIdx.mapM fun x => (Both.zeros x.1).sum x.1 (all.map fun m => (m.drop ((sizes.take x.2).map bothBytes).sum).take (bothBytes x.1))
  else none

/-! ## Open and Answer -/
/-- The weights that write Δ₁ and Δ' on the places of pool, kit and nonce. -/
def weigh (k : ℕ) (c : Chal) (D : ℕ) (pool kit nonce : Both) : Twin :=
  (kit.p[0]! - pool.p[128]! * inSix D + dot nonce.p ((onU c).map inSix) + dot pool.p ((onGamma k c).map inSix),
    ∑ a ∈ Finset.range 64 with (verdict D ^^^ 1).testBit a, (pool.k[0]! :: kit.k)[a]!)
def second (vw reply : Bytes) : Bytes := digest "serac/opened" (vw ++ reply)
/-- The bytes b under the wrap of signer l, and its lock. -/
def wrapped (vw : Bytes) (l : ℕ) (ξ : Six) (b : Bytes) : Bytes :=
  xorBytes b (read (oracle "serac/answer-wrap" (vw ++ le 1 l ++ sixBytes ξ)) 0 b.length)
def lockOf (vw : Bytes) (l : ℕ) (ξ : Twin) : Option (List Fq) :=
  (padQ (oracle "serac/answer-lock" (vw ++ le 1 l ++ sixBytes ξ.1 ++ kBytes ξ.2)) 1 (.replicate 1280 0)).run' 0
def answerBytes (t : ℕ) : ℕ := bothBytes (t, t) + 3680
/-- The streams of the keys of Answer, over P and in K. The sealed form names kid. -/
def keyTapes (sh : key.Share) (vw : Bytes) : Tape × Tape :=
  let (own, x) := (bytes sh.own.val, vw ++ le 1 sh.me.val)
  match sealedKid sh.group with
  | none => (prf own "serac/key-p" x, prf own "serac/key-k" x)
  | some kid => (prf own "serac/sealed-key-p" (kid ++ x), prf own "serac/sealed-key-k" (kid ++ x))

section
variable (sh : key.Share) (layer : List Bytes) (κ : items.Kit) (kit : Ident) (vw : Bytes)
/-- The stream of pads with signer l, and x with the pads of all other signers. -/
def pairTape (label : String) (l : ℕ) : Tape :=
  prf layer[l]! label (bytes sh.group.kid.val ++ vw ++ le 1 (min sh.me.val l) ++ le 1 (max sh.me.val l))
def among (S : ℕ) (overP overK : String) (x : Both) : Option Both :=
  let P := padsOf sh layer S vw
  P.others.foldlM (fun x l => x.shift (pairTape sh layer vw overP l) (pairTape sh layer vw overK l) (P.sign l)) x
/-- Open, for the spent kit κ with the name kit, and the points u of the spent nonce. -/
def openMessage (nonce : Ident) (c : Chal) (D : ℕ) (β : Twin) (u : List Fp) : Option Bytes := do
  let p := sh.group.profile
  let S := κ.signers.val
  let (L, L', a) := (weights sh (everyone p), weights sh S, twin κ.screens)
  let Δ := statistic p.scale.val c u (resPs sh.gamma.val) + resP κ.mask - D
  let hand := weigh p.scale.val c D (← hands sh layer S kit.1 .pool) (← hands sh layer S kit.1 (.kit kit.2))
    (← hands sh layer S kit.1 (.nonce nonce.1 nonce.2))
  Both.write <$> among sh layer vw S "serac/open-p" "serac/open-k"
    ⟨[β.1 * inSix (Δ * L.1) - a.1 * inSix L'.1 - hand.1], [β.2 * failing (deg p.cores) κ D * L.2 + a.2 * L'.2 + hand.2]⟩
/-- Answer, on the reply to Open with the values e, and the response z. -/
def answerMessage (reply : Bytes) (e : Both) (z : List Fq) : Option Bytes := do
  let j := sh.me.val
  let S := κ.signers.val
  let vw' := second vw reply
  let (L, L', a) := (weights sh (everyone sh.group.profile), weights sh S, twin κ.screens)
  let ξ : Twin := (← (nextSix (keyTapes sh vw').1).run' 0, kOf (read (keyTapes sh vw').2 0 32))
  let factor : Twin := (e.p[0]! * inSix L'.1 + a.1 * inSix L.1, e.k[0]! * L'.2 + a.2 * L.2)
  let hand ← hands sh layer S kit.1 (.kit kit.2)
  let toward := (listed S).mapIdx fun i l =>
    twin κ.factors.val[i]! * factor - (hand.p[1 + i]!, hand.k[63 + i]!) + if l = j then ξ else 0
  let x ← among sh layer vw' S "serac/answer-p" "serac/answer-k" ⟨toward.map (·.1), toward.map (·.2)⟩
  let P := padsOf sh layer S vw'
  let y ← P.others.foldlM (fun y l => (padQ (pairTape sh layer vw' "serac/answer-mask" l) (P.sign l) y).run' 0)
    (.zipWith (· + ·) (← lockOf vw' j ξ) z)
  pure (sixesBytes x.p ++ wrapped vw' j ξ.1 (x.k.flatMap kBytes) ++ qBytes y)
end

/-- The coordinator's reply to Open. -/
def openReply (k : ℕ) (c : Chal) (D : ℕ) (pool kit nonce : Both) (all : List Bytes) : Option Bytes :=
  let w := weigh k c D pool kit nonce
  (Both.sum ⟨[w.1], [w.2]⟩ (1, 1) all).map Both.write
/-- The sum of the responses with wraps and locks taken off, or a refusal. -/
def answered (vw reply : Bytes) (S : ℕ) (kit : Both) (all : List Bytes) : Option (Except Abort (List Fq)) :=
  let t := (listed S).length
  let vw' := second vw reply
  let first := bothBytes (t, 0)
  match (Both.sum ⟨kit.p.drop 1, []⟩ (t, 0) (all.map (·.take first))).filter fun _ => ∀ m ∈ all, m.length = answerBytes t with
  | none => some (.error .Malformed)
  | some keys => do
    let twins ← Both.sum ⟨[], kit.k.drop 63⟩ (0, t) (all.mapIdx fun j m => wrapped vw' (listed S)[j]! keys.p[j]! ((m.drop first).take (32 * t)))
    let locks ← (listed S).zipIdx.mapM fun x => lockOf vw' x.1 (keys.p[x.2]!, twins.k[x.2]!)
    pure (orElse .Malformed ((all.mapM fun m => unpackQ 1280 (m.drop (first + 32 * t))).map fun sent =>
      (List.range 1280).map fun i => (sent.map fun z => ((z[i]! : ℕ) : Fq)).sum - (locks.map (·[i]!)).sum))

/-! ## Claims -/
/-- **T(c) is the model's,** on true values. -/
def Folded : Prop := ∀ k (s₁ : Fin (5 * 256) → ℤ) (n : MoulinCores.Nonce) (c : Chal),
  (statistic k c (List.ofFn fun i => ((n.product i).val : Fp)) (List.ofFn fun i : Fin 128 => (cross s₁ s₁ (i.castLE (by omega)) : Fp))).val =
    (MoulinCores.statistic k s₁ n c).val

variable [X : serac.Ext]
abbrev Sent (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b
def strings (l : List (alloc.vec.Vec U8)) : List Bytes := l.map (bytes ·.val)

/-- **T(c).** -/
def Statistics : Prop := Words64 → ∀ L p, Row p → IsLimits L p →
  (∀ c, Mldsa.Red c → norm1 (centre1 (rq c)) ≤ 1 → answer.Statistic.new L c ⦃ t => IsStatistic t p.scale.val (chal (rq c)) ⦄) ∧
  ∀ t c (u Γ : Slice U64), IsStatistic t p.scale.val c → u.val.length = 256 → RedP u.val → Γ.val.length = 128 → RedP Γ.val →
    answer.Statistic.on t u Γ ⦃ r => IsP r (statistic p.scale.val c (resPs u.val) (resPs Γ.val)) ⦄

/-- **Deposits.** The sums return on all messages. -/
def Deposits : Prop := Words64 →
  (∀ (sh : key.Share) L (layer : Slice (Array U8 32#usize)) S pool (β : items.Blinds) b, let p := sh.group.profile
    FitShare sh → IsLimits L p → NamesKey L sh.group → layer.val.length = N p → p.kind = .First → RedP β.1.val →
    (∀ kits : Slice items.Kit, kits.val ≠ [] → kits.val.length ≤ 1024 → (∀ κ ∈ kits.val, FitKit p κ ∧ κ.signers.val = S) →
      poolDeposits sh (keyBytes layer.val) S (bytes pool.val) (twin β) kits.val = some b →
      deposits.of_pool (sh, L) layer pool β kits ⦃ r => Sent r b ⦄) ∧
    ∀ g (nonces : Slice items.Nonce), nonces.val.length ≤ 128 → (∀ y ∈ nonces.val, FitNonce p sh.me.val y ∧ y.signers.val = S) →
      nonceDeposits sh (keyBytes layer.val) S (bytes pool.val) (twin β) (bytes g.val) nonces.val = some b →
      deposits.of_nonces (sh, L) layer pool β g nonces ⦃ r => Sent r b ⦄) ∧
  ∀ (t count : Usize) (all : Slice (alloc.vec.Vec U8)), t.val ≤ 32 → count.val ≤ 1024 →
    deposits.pool_sums t count all ⦃ r => Matches (fun v l => List.Forall₂ IsBoth v.val l) r
      (orElse .Malformed (summed ((129, 1) :: .replicate count.val (1 + t.val, 63 + t.val)) (strings all.val))) ⦄ ∧
    deposits.nonce_sums count all ⦃ r => Matches (fun v l => List.Forall₂ IsBoth v.val l) r
      (orElse .Malformed (summed (.replicate count.val (256, 0)) (strings all.val))) ⦄

/-- **Open and Answer at a signer.** Answer returns on all replies, and a refusal appends nothing. -/
def Answers : Prop := Words64 → ∀ sh layer L (names : answer.Names) (κ : items.Kit) vw (out : alloc.vec.Vec U8),
  let p := sh.group.profile
  let keys := keyBytes layer.val
  let kit : Ident := (bytes names.kit.1.val, names.kit.2.val)
  Signer sh layer L κ.signers.val → p.kind = .First → FitKit p κ → out.val.length < 2 ^ 58 →
  (∀ t c (D : U64) (β : items.Blinds) (u : Slice U64) b, IsStatistic t p.scale.val c → D.val < wideP → RedP β.1.val →
    u.val.length = 256 → RedP u.val →
    openMessage sh keys κ kit (bytes vw.val) (bytes names.nonce.1.val, names.nonce.2.val) c D.val (twin β) (resPs u.val) = some b →
    answer.send_open (sh, layer, L) names κ vw t D β u out ⦃ r => bytes r.val = bytes out.val ++ b ⦄) ∧
  ∀ (reply : Slice U8) (z : Slice U32), z.val.length = 1280 → Red z.val → match Both.parse (1, 1) (bytes reply.val) with
    | none => answer.send_answer (sh, layer, L) names κ vw reply z out ⦃ r o => r = .Err .Malformed ∧ o = out ⦄
    | some e => ∀ b, answerMessage sh keys κ kit (bytes vw.val) (bytes reply.val) e (resQ z.val) = some b →
      answer.send_answer (sh, layer, L) names κ vw reply z out ⦃ r o => r = .Ok () ∧ bytes o.val = bytes out.val ++ b ⦄

/-- **Open and Answer at the coordinator,** on all messages. -/
def Opens : Prop := Words64 → ∀ (t : ℕ) kit (all : Slice (alloc.vec.Vec U8)), Sized kit (1 + t, 63 + t) →
  (∀ w k c (D : U64) pool nonce, IsStatistic w k c → D.val < wideP → Sized pool (129, 1) → Sized nonce (256, 0) →
    answer.opened w D pool kit nonce all ⦃ r =>
      Matches Sent r (orElse .Malformed (openReply k c D.val (both pool) (both kit) (both nonce) (strings all.val))) ⦄) ∧
  ∀ L vw (reply : Slice U8) (S : U32) x, (members S.val).card = t → all.val.length = t →
    answered (bytes vw.val) (bytes reply.val) S.val (both kit) (strings all.val) = some x →
    answer.answered L vw reply S kit all ⦃ r => Matches (fun v z => Red v.val ∧ resQ v.val = z) r x ⦄

end Refine.Serac
