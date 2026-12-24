import Refine.MoulinBlock.Statement.Met
import Refine.MoulinUnaided.Statement.HonestPrep
/-! # Honest blocks and requests on bytes

These claims speak of the specification, not of the code. Honest signers and an honest coordinator run a block, on the network
of Refine.MoulinUnaided.Statement.HonestPrep. The run ends, or it stops at a test of the engine, of the program or of values, and no
check of the channel stops it. That the tests pass is not claimed, and no witness reaches the end of a block. A request on
blocks that agree ends in the signatures on the sums of the signers' shares, and on true shares these sums sign. -/
noncomputable section
namespace Refine.MoulinBlock.Honest
open Common _root_.Moulin Classical
open Refine.MoulinUnaided (Gives)
open Refine.MoulinUnaided.Wire hiding signing outcome outcomes Finishes Possible Begin
open _root_.MoulinBlock.Engine (Setup Scene)
open _root_.MoulinUnaided (keyVec offsetVec)
open _root_.Block (Fetched packed pubDigits)
open Finset (range)

/-! ## A request -/
/-- The signature of one attempt, which is u at the coordinator and t i at signer i, on the sums of the signers' four shares. -/
def outcome (H : Bytes → Out) (S : List ℕ) (f : ℕ → Fixed) (fc : Fixed) (msg : Bytes) (t : ℕ → Item) (u : Item) : Option Sig :=
  let W' := (S.map fun i => (f i).shareW (t i)).sum
  (shareV H fc msg u W').bind fun (p, _) =>
    let v' := (S.map fun i => ((shareV H (f i) msg (t i) W').map (·.2)).getD 0).sum
    let σ' := (S.map fun i => shareCheck (f i) ⟨t i, W', p⟩ v').sum
    fc.signature H msg ⟨u, W', p⟩ (S.map fun i => (f i).shareZ ⟨t i, W', p⟩ σ').sum
/-- The signatures of the listed attempts that have one. -/
def outcomes (H : Bytes → Out) (b : ℕ → Batch) (bc : Batch) (ns : List ℕ) (msg : Bytes) : List Sig :=
  ns.filterMap fun n => (bc.left.getD n none).bind fun u => outcome H (bc.ch.parties.places .signers)
    (fun i => (b i).fixed) bc.fixed msg (fun i => ((b i).left.getD n none).getD u) u
/-- Each signer starts on the request, and within four rounds the coordinator ends with these signatures, each of which the
verifier accepts. -/
def Finishes : Prop := ∀ O H b bc ns msg c y, OneBatch O b bc ns msg c y → (∀ n ∈ ns, n < 256) →
  let sigs := outcomes H b bc ns msg
  ∃ (p : ℕ → Party Request) (ys : ℕ → Bytes), (∀ i ∈ bc.ch.parties.places .all, ((b i).start O y msg).1 = .ok (p i, ys i)) ∧
    relay O (fun i => signing O H (b i)) (signing O H bc) 4 (fun i => some (p i)) ys c = .ok sigs ∧
    ∀ s ∈ sigs, Gives H (accepts call 55 bc.fixed.pk msg s) True
/-- **Signing on true shares is correct**, for each key s, matrix and hash. Up to 128 signers hold shares of the values β of a
block and shares ks of s₁, and the load and the packed commitments were summed truly. If an offset passes, the rejection test
accepts, and the response, the gap and the hints keep the bounds of Moulin.Correct.Honest, then the attempt gives the signature
whose response is the sum of the lifted nonce, the offset and c s₁. How often these events hold is not claimed. -/
def Correct : Prop := ∀ [set : Grade] H rho A (s : Pair) msg n (me : ℕ → Fetched) (ks : ℕ → Vec 5 Fq) (β : Block.Batch) pub a
    (fc : Fixed) (u : Item) p, let ρ := rowOf set.size; let pk := PK.of (rho, A) (image A s); let x := β.tries a
  let y j := (me j).lifted (j = 0) a; let W := ∑ j ∈ range n, packed A (y j)
  let y₀ := (liftVec set.size.lift₁ pub.1 0, liftVec set.size.lift₂ pub.2 0)
  let z := ∑ j ∈ range n, (y j).1 + (y₀.1 + offsetVec p.offset) + scale p.c (modq s.1)
  let σ : Sig := ⟨p.ct, z, hintsFor pk p.c z (bucket (offsetBy A (unpack W + pubDigits A pub) p.offset))⟩
  0 < n → n ≤ 128 → ∑ j ∈ range n, (me j).batch = β.total ρ → (∀ j < n, (me j).pub a = pub) → ∑ j ∈ range n, ks j = modq s.1 →
  fc.pk = pk → u.a.pub = pubDigits A pub → u.ypub = y₀.1 →
  Gives H (pick call A (fc.mu H msg) (unpack W + pubDigits A pub)) (some p) →
  Accepts ρ ((linearForm p.c (cross ρ x.x s) (gram ρ s) : ℤ) + x.E + x.r) x.r → size (centred z) < 524288 - 196 →
  size (centred (∑ j ∈ range n, (y j).2 + y₀.2 + scale p.c (modq s.2) - scale p.c (modq (low (image A s))))) ≤ 228350 →
  weight σ.h ≤ 55 →
  outcome H (List.range n) (fun j => ⟨true, j = 0, set.size, pk, keyVec s - β.M.1, ks j⟩) fc msg
    (fun j => ⟨W - x.mw, y₀.1, (me j).attempt (j = 0) A a⟩) u = some σ
/-- At each parameter set, two signers and the coordinator have states of the code whose attempts give a signature under a key
other than 0. The key has one coefficient 1, the nonce, the masks and the MAC keys are 0, and the hash is picked for the run.
In the proof the message is empty, which the plain start alone takes. -/
def Possible : Prop := ∀ k O, ∃ H b bc ns msg c y, OneBatch O b bc ns msg c y ∧ (∀ n ∈ ns, n < 256) ∧
  bc.ch.parties.signers.length = 2 ∧ (bc.fixed.k = k ∧ ∀ i, (b i).fixed.k = k) ∧ bc.fixed.pk.t1 ≠ 0 ∧
  (∃ p, PreparedIs p bc) ∧ (∀ i < 2, ∃ p, PreparedIs p (b i)) ∧ outcomes H b bc ns msg ≠ []

/-! ## A block -/
section
variable [Grade] {ε ω : Type}
/-- On each toss the program goes along, all holders keep the same attempts with the same public values, and the signers'
shares meet Q. -/
def Goes (run : BlockRun ω) (S : List ℕ) (Q : (ℕ → BlockKept) → Prop) : Prop := ∀ t (fresh products : ℕ → List Fp) opened,
  Along S (fun k x => (∀ j ∈ S, (k j).1.2 = x.1.2 ∧ (k j).1.1.pub = x.1.1.pub) ∧ x.1.2.length ≤ 238 ∧ Q fun j => (k j).1)
    (fun j => run t (some (fresh j, products j, decide (j = 0))) opened) (run t none opened)
/-- The signers s and the coordinator z hold one task and one key, and await the nonces. -/
def Opened (S : List ℕ) (s : ℕ → Blocking ε ω) (z : Blocking ε ω) : Prop :=
  z.phase = .nonces ∧ ∀ j ∈ S, (s j).phase = .nonces ∧ (s j).task = z.task ∧ (s j).pk = z.pk
/-- A block stops at a test, or the coordinator ends with its block. Then all signers end with blocks on which each request
meets OneBatch, or all abort at the MAC check. Which holds is read from shares k, of which only Q is known. -/
def Ends : Prop := ∀ (ε ω : Type) O (E : ℕ → Engine ε ω) C (run : BlockRun ω) ps ch c (s : ℕ → Blocking ε ω) z y Q,
  let S := ps.places .signers
  C.Shaped ps → (∀ j ∈ S, (E j).Formed C ps.signers.length) → Goes run S Q → Begun ps ch c (fun j => (s j).coins) y → Opened S s z →
  ∃ n, Passes (relayAll O (fun j => blocking O (E j) run) (blocking O C run) n (fun j => some ⟨ch j, s j, ⟨nonces .signers, [y j]⟩⟩) y
      (opens c z (nonces .signers))) fun x => ∃ k, Q k ∧
    let D := (S.map fun j => ps.weight Fp j • (s j).sh - (k j).1.batch.1).sum
    if (S.map fun i => (k i).1.batch.check D).sum = 0 then ∃ b : ℕ → Batch, (∀ j ∈ S, x.2 j = .ok (.done (b j))) ∧ ∀ ns msg c y,
      x.1.ch.sid.length < 2 ^ 61 → msg.length < 2 ^ 61 → (x.1.request O ns msg).1 = .ok (c, y) → OneBatch O b x.1 ns msg c y
    else ∀ j ∈ S, x.2 j = .error .MacCheck
/-- Two signers can begin a block, whatever the engine. The witness has an empty task. -/
def Begin : Prop := ∀ ε ω : Type, ∃ ps ch c, ∃ s : ℕ → Blocking ε ω, ∃ z y, ps.signers.length = 2 ∧
  Begun ps ch c (fun j => (s j).coins) y ∧ Opened (ps.places .signers) s z
/-- The two starts leave the signers and the coordinator so, if the signers S hold shares of one sharing, whose stored keys agree
pair by pair. -/
def Starts : Prop := ∀ (ε ω : Type) O ready com g S (id : ℕ → Identity) (sh : ℕ → Share) (fresh : ℕ → Bytes)
    (p : ℕ → Party (Blocking ε ω)) (ys : ℕ → Bytes) (c : Coordinator (Blocking ε ω)) y,
  Blocking.coordinator O com g S = .ok (c, y) → com.Valid → g.Formed →
  (∀ j < S.length, (sh j).com = com ∧ (sh j).group = g ∧ (sh j).index = S.getD j 0 ∧
    (∀ k < S.length, (sh j).keyFor S k = (sh k).keyFor S j) ∧ Blocking.party O ready (id j) (sh j) y (fresh j) = .ok (p j, ys j)) →
  let ps := c.ch.parties
  ps.signers = S ∧ c = opens c.ch c.state (nonces .signers) ∧ (∀ j < S.length, (p j).waiting = ⟨nonces .signers, [ys j]⟩) ∧
    Begun ps (fun j => (p j).ch) c.ch (fun j => (p j).state.coins) ys ∧ Opened (ps.places .signers) (fun j => (p j).state) c.state
/-- At each key set two signers and the coordinator meet these premises, on any fresh strings. The witness has the key 0. -/
def Joinable : Prop := ∀ (k : Size) (ε ω : Type) O, ∃ com g, ∃ (id : ℕ → Identity) (sh : ℕ → Share), sizeOf com = k ∧ com.Valid ∧
  g.Formed ∧ ∀ fresh : ℕ → Bytes, ∃ (p : ℕ → Party (Blocking ε ω)) (ys : ℕ → Bytes) (c : Coordinator (Blocking ε ω)), ∃ y,
    Blocking.coordinator O com g [1, 2] = .ok (c, y) ∧ ∀ j < 2, (sh j).com = com ∧ (sh j).group = g ∧ (sh j).index = [1, 2].getD j 0 ∧
      (∀ i < 2, (sh j).keyFor [1, 2] i = (sh i).keyFor [1, 2] j) ∧
      Blocking.party O (fun _ => True) (id j) (sh j) y (fresh j) = .ok (p j, ys j)
/-- The crate's program goes along at any holders. -/
def Alongs : Prop := ∀ (G : Setup) O S, Goes (Runs.blockRun G Met.read O) S fun _ => True
end
/-- At each seat the long engine has fields for the signers, sends messages in their form and refuses only at tests. -/
def Forms : Prop := ∀ (G : Setup) (D : Scene G) j σ (ps : Parties) H, Met.Sits D j σ → ps.signers = σ.signers →
  let E i := Engine.lattice H i D Met.shown Met.held
  (E j).Shaped ps ∧ ∀ i, (E i).Formed (E j) ps.signers.length
def Runs : Prop := Finishes ∧ Correct ∧ Possible ∧ Forms ∧ ∀ [Grade], Ends ∧ Begin ∧ Starts ∧ Alongs
end Refine.MoulinBlock.Honest
