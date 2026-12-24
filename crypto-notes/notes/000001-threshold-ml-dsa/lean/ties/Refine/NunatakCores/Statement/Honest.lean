import Refine.NunatakCores.Statement.Coordinator
import Refine.NunatakCores.Statement.Party
/-! # The messages of signers and the sums of the coordinator fit

Sections 2 to 4 and 8 of specs/nunatak-cores.md, on the specification alone. The points of T signers fix one polynomial of degree f.
The sums under the weights of the signers are its values at 0 or at a slot (Rebuilds in Statement.Import). -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq)

/-- T signers hold shares of one group, and each two hold one layer key. -/
structure Team (g : key.Group) (S : ℕ) (sh : ℕ → key.Share) (layer : ℕ → List Bytes) : Prop where
  row : Row g.profile
  signers : (members S).card = T g.profile ∧ S < 2 ^ g.profile.n.val
  own : ∀ j ∈ members S, (sh j).group = g ∧ (sh j).me.val = j
  keys : ∀ j ∈ members S, ∀ l ∈ members S, (layer j)[l]! = (layer l)[j]!

/-- The values at 0 modulo q and in F, and at a point z of E, for the points y j of the signers. -/
def atQ (S : ℕ) (y : ℕ → Fq) : Fq := ∑ j ∈ members S, weight pointQ 0 S j * y j
def atF (S : ℕ) (y : ℕ → F) : F := ∑ j ∈ members S, inF (weight pointQ 0 S j) * y j
def atE (m : ℕ) (z : K) (S : ℕ) (y : ℕ → K) : K := ∑ j ∈ members S, weight (pointE m) z S j * y j
/-- The shared polynomial number i, and the shared values of an item. -/
def sharedPoly (S : ℕ) (s : ℕ → List Mldsa.Poly) (i : ℕ) : Rq := Vector.ofFn fun k => atQ S fun j => (rq (s j)[i]!)[k]
def sharedAt (S : ℕ) (x : ℕ → items.Item) (l : ℕ) : Fq := atQ S fun j => res (x j).points.val[l]!
/-- Digit i / 1536 of W at place i mod 1536, in its slot. -/
def sharedDigit (p : profile.Profile) (S : ℕ) (a : ℕ → items.Attempt) (i : ℕ) : K :=
  atE (deg p) (slotE p (slotOf p (block p) (i % 1536 % block p))) S fun j => lane (deg p) 24 ((a j).w.val[i / 1536]!).val (i % 1536)
/-- ξ + a c s at n places, in 23 bits each, for the transforms s of the shared polynomials. -/
def shiftedSum (n : ℕ) (ξ : ℕ → Fq) (c : Rq) (s : ℕ → Rq) (a : Fq) : Bytes :=
  pack 23 ((List.range n).map fun l => (ξ l + a * (intt (multiplyNTT (ntt c) (s (l / 256))))[l % 256]!).val)
/-- ζ_v + Σ c_s σ_v,s and ζ'_v, for signer v. -/
def sharedTags (p : profile.Profile) (S : ℕ) (sh : ℕ → key.Share) (a : ℕ → items.Attempt) (c : Rq) (v : ℕ) : F × K :=
  let i := (listed S).idxOf v
  (atF S (fun j => elF (a j).zeta.val[i]!) + ∑ s : Fin 256, atF S (fun j => elF (sh j).sigmas.val[256 * v + s]!) * inF (ntt c)[s],
    atE (deg p) 0 S fun j => elK (a j).bit_zeta.val[i]!)
/-- The attempt after a reply with this common part and these private sums. -/
def Live.took (g : key.Group) (f : Live) (common : Bytes) (sums : List Bytes) : Except Abort (Live × Bool) :=
  (take g.profile (tOf g) f.view f.sent common).map fun x => ({ f with common, sums, view := x.1 }, x.2)

/-- **Layer keys.** Two holders with one pair key, one mark and one set-up derive one layer key. -/
def Symmetric : Prop := ∀ (k k' : seed_engine.keys.Keys) group, Either k → Either k' → k.terms.n = k'.terms.n → k.«name» = k'.«name» →
  (keyList k.pairs)[k'.me.val]! = (keyList k'.pairs)[k.me.val]! → markOf k k'.me.val = markOf k' k.me.val →
  (layerKeys k group)[k'.me.val]! = (layerKeys k' group)[k.me.val]!

/-- **The pads cancel.** The answers hold the messages of the signers in rising order, from place i on. The reply to the top is then W,
to a block ξ' - 16 c s₂ and to the nonce ξ + 8 c s₁. The private sums of signer v and its own terms add up to its tags and its private
replies. The releases add up to 8 m + U. -/
def Cancels : Prop := ∀ g S sh layer, Team g S sh layer → ∀ (d : Bytes) (a : ℕ → items.Attempt) (x : ℕ → items.Item) (f : Live)
    (answers : List Bytes) (i : ℕ), let p := g.profile; let n := p.stages.val
  (f.sent = 0 → cut answers i 768 = (listed S).map (fun j => topMessage (sh j) (layer j) S d (a j)) →
    f.add g answers i = f.took g (le 768 (Nat.ofBits fun b : Fin 6144 => pr (deg p) (sharedDigit p S a b))) f.sums) ∧
  (1 ≤ f.sent → f.sent ≤ n → (∀ j ∈ members S, (x j).points.val.length = block p) →
    (listed S).mapM (fun j => blockMessage (sh j) (layer j) S d f.sent f.view.c (x j)) = some (cut answers i (replyBytes p f.sent)) →
    f.add g answers i = f.took g (shiftedSum (block p) (sharedAt S x) f.view.c
      (fun r => sharedPoly S (fun j => (sh j).s2.val) ((f.sent - 1) * (block p / 256) + r)) (-16)) f.sums) ∧
  (f.sent = n + 1 → (∀ j ∈ members S, (x j).points.val.length = 1280 ∧ FitShare (sh j)) → ∀ own : ℕ → F × K,
    (∀ j ∈ members S, ∃ b, nonceMessage (sh j) (layer j) S d f.view.c (a j) (x j) = some (b, own j) ∧
      (cut answers i (sentBytes p (n + 1)))[(listed S).idxOf j]? = some b) → answers.length = T p →
    ∃ sums : ℕ → F × K, f.add g answers i = f.took g (shiftedSum 1280 (sharedAt S x) f.view.c (sharedPoly S fun j => (sh j).s1.val) 8)
        ((listed S).map fun v => fBytes (sums v).1 ++ kBytes (sums v).2) ∧
      ∀ v ∈ members S, own v + sums v = sharedTags p S sh a f.view.c v + (elF (a v).shown.1, elK (a v).shown.2)) ∧
  ∀ u : ℕ → Bytes, (∀ j ∈ members S, FitAttempt p (a j) ∧ (u j).length = 1280) →
    (listed S).mapM (fun j => releaseMessage (sh j) (layer j) S d (a j) (u j)) = some answers →
    releases p answers = some ((List.range 1280).map fun l => let y := ∑ j ∈ members S, (released (a j) (u j))[l]!
      match releaseBits p with
      | some w => (y % 2 ^ w).toNat
      | none => ((y : Fq) + 8 * atQ S fun j => res (a j).joint.val[l]!).val)

/-- **Check passes on true tags.** The view holds ξ + 8 c s₁, ξ' - 16 c s₂ and the bits W. The terms add up to ζ + Σ c_s σ_s and ζ' with
the private replies, σ_s is K_s ⟨8 s₁, -16 s₂⟩_s, and ζ and ζ' with the replies are the tags of ξ, ξ' and W. The signer then reads the
private sums from their bytes, and Check holds. -/
def Complete : Prop := ∀ (sh : key.Share) (s : Shown) (ξ s₁ : Vector Rq 5) (ξ' s₂ : Vector Rq 6) (W : ℕ → Bool) (own sums ζ : F × K)
    (σ : ℕ → F), sh.tag.val.length = 256 →
  (∀ i : Fin 5, ∀ k : Fin 256, s.psi[i][k] = ξ[i][k] + 8 * (intt (multiplyNTT (ntt s.c) s₁[i]))[k]) →
  (∀ i : Fin 6, ∀ k : Fin 256, s.low[i][k] = ξ'[i][k] - 16 * (intt (multiplyNTT (ntt s.c) s₂[i]))[k]) →
  s.top = le 768 (Nat.ofBits fun b : Fin 6144 => W b) →
  own + sums = (ζ.1 + ∑ k : Fin 256, σ k * inF (ntt s.c)[k], ζ.2) → (∀ k < 256, σ k = elF sh.tag.val[k]! * scaledF s₁ s₂ k) →
  ζ.1 = dot (elsF sh.tag.val) ((List.range 256).map (slotF (ξ.map ntt) (ξ'.map ntt))) → Row sh.group.profile →
  ζ.2 = dot (elsK sh.bit_tag.val) (barred sh.group.profile fun b => ((W b).toNat : K)) →
  let b := fBytes sums.1 ++ kBytes sums.2
  ∃ l, unpackQ 11 (b.take 32) = some l ∧ Check sh s own (fOf l, kOf ((b.drop 32).take 32))

/-- **Approvals and heads.** The MACs that the approvers give for a batch g pass Approved at signer number i, if all hold one kid, set-up
and message and one layer key for each pair. The head of an entry names its kind and finds its attempt, unless an earlier attempt has
the same number and the same first eight bytes. -/
def Finding : Prop :=
  (∀ (P : ℕ → Party) (A : ℕ → Approval) (S i : ℕ) (m : Memory Flying) (a : Opened Flying) (answers : List Bytes) (rest : Bytes),
    let j := (listed S)[i]!
    i < (listed S).length → S < 2 ^ 32 → a.key.1.length = 64 → listed a.approvers ≠ [] → (P j).share.me.val = j →
    (∀ v ∈ members a.approvers, (P v).share.me.val = v ∧ (P v).share.group.kid = (P j).share.group.kid ∧ (P v).keys.«name» = (P j).keys.«name» ∧
      (A v).message = (A j).message ∧ (Signer.layer (P v))[j]! = (Signer.layer (P j))[v]!) →
    (listed a.approvers).mapM (fun v => (Signer.approves (P v) (A v) (a.key.1 ++ le 4 S)).toOption) = some answers →
    (Signer.approved (P j) (A j) m a ((cut answers (32 * i) 32).flatten ++ rest)).1 = .ok (32 * (listed a.approvers).length, [])) ∧
  ∀ (φ : Type) (m : Memory φ) (i kind : ℕ) (rest : Bytes), ∀ a ∈ m.attempts[i]?, kind < 256 → a.key.2 < 256 → a.key.1.length = 64 →
    (∀ i' < i, ∀ a' ∈ m.attempts[i']?, ¬ (a'.key.2 = a.key.2 ∧ a.key.1.take 8 <+: a'.key.1)) →
    let b := head kind a.key ++ rest
    (b.getD 0 0).val = kind ∧ m.attempt ((b.drop 1).take 8) (b.getD 9 0).val = some i ∧ b.drop 10 = rest

end Refine.NunatakCores
