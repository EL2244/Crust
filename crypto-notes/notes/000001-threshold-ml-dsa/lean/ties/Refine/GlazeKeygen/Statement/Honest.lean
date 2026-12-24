import Refine.GlazeKeygen.Statement.Calls
import Refine.Glaze.Statement.Public
/-! # An honest run, and the key that it gives -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Rust Classical glaze_keygen Finset
open Common (Bytes Fq Pair)
open Refine.Glaze (Words64 keyOf text two MadeListed)
open Refine.Glaze.Dealer (Installed Ready Paired)
open Refine.Glaze.Play (Flat Same)
open Refine.Pingo (P Crypto Obeys hashed slice)
open _root_.Glaze.Game (Row rows Party PieceSet Deal Dealer Short)

/-- All parties follow the steps, and the relay passes their messages on. Rounds count from 0. -/
structure Honest where
  s : Setup
  (seed fresh : ℕ → Bytes)
  count : ℕ → ℕ
  run : ℕ → ℕ → Run
  sent : ℕ → ℕ → Bytes
  (record stored : ℕ → Bytes)
namespace Honest
variable (C : Crypto) (h : Honest)
def all (n : ℕ) : List Bytes := (List.range h.s.c.N).map (h.sent n)
def seen (n : ℕ) : List Bytes := (List.range n).map fun r => (h.all r).flatMap (·.take (h.s.common r))
def relay (n : ℕ) := (h.s.relay (h.seen n) (h.all n) []).run
/-- The reply to party i after round n. -/
def reply (n i : ℕ) : Bytes := ((h.relay n).bind (·.toOption)).elim [] (·.1.2[i]!)
def result (n i : ℕ) := ((h.run n i).reply C (h.reply n i)).run
/-- Each party sends its message of round n. -/
def Sent : ℕ → Prop
  | 0 => ∀ i < h.s.c.N, (begin C (h.seed i) i h.s.desc (h.count i) (h.fresh i) []).run = some (.ok ((h.run 0 i, h.sent 0 i), []))
  | n + 1 => ∀ i < h.s.c.N, h.result C n i =
      some (.ok (if n < 3 then .inl (h.run (n + 1) i, h.sent (n + 1) i) else .inr (h.record i, h.stored i, h.sent 4 i), []))
def Described : Prop := (setup C h.s.desc []).run = some (.ok (h.s, []))
/-- The relay forms the record x. -/
def Forms (x : Bytes) : Prop := (h.s.relayed (h.seen 4) []).run = some (.ok (x, []))
/-- A draw of 32 bytes in the run of party i, and its signature on the record x. -/
def draw (i kind x : ℕ) : Bytes := hashed "glaze/key-draw"
  (hashed "glaze/key-run" (h.seed i ++ h.s.did ++ two i ++ le 4 (h.count i) ++ h.fresh i) 64 ++ le 1 kind ++ le 4 x) 32
def sign (x : Bytes) (i : ℕ) : Option Bytes := C.sign (hashed "glaze/enrol-identity" (h.seed i) 32) context (kidOf x ++ two i) (h.draw i 4 0)
/-- All seeds, as their dealers drew them, under the names of the run. -/
def world (i : ℕ) : Held := { (h.run 2 0).k with i, seed := fun H => (h.run 0 (h.s.c.dealer H)).k.seed H }
/-- The sum of all pieces, and u_0 on a recentred class. -/
def key : V := ∑ H ∈ h.s.c.holders, (h.world 0).value H
def centre : V := if h.s.c.Recentred then h.key + ∑ i ∈ range h.s.c.N, (h.run 2 i).psi.getD 0 else 0
/-- The three refusals that an honest run can meet: (G5), a long u_0, and a signer that gives up. -/
def Excused (n i : ℕ) (e : pingo.Abort) : Prop :=
  (n = 1 ∧ e = .Own ∧ let r := h.run 1 i; let x := toss r.k.sid (h.seen 2)[1]!
    let r := { r with k := { r.k with salt := x.drop 32 } }; ¬ (r.k.Checked ∧ (h.s.c.Recentred → r.psi.isSome))) ∨
  (n = 3 ∧ e = .Test ∧ ∃ x < 256 * h.s.c.centred, 2 ^ 18 ≤ |h.centre x|) ∨
  (n = 3 ∧ e = .Own ∧ ∃ x, h.Forms x ∧ h.sign C x i = none)
end Honest
/-- ML-KEM and ML-DSA are right on the calls of this run, with their lengths. A signer may give up. -/
structure Correct (C : Crypto) (h : Honest) : Prop where
  kem : ∀ i < h.s.c.N, ∀ j < h.s.c.N, i ≠ j → ∃ y ∈ C.encaps (h.s.kem j) (h.draw i 2 j), y.1.length = 1568 ∧ y.2.length = 32 ∧
    C.decaps (hashed "glaze/enrol-kem" (h.seed j) 64) y.1 = some y.2
  sign : ∀ x, h.Forms x → ∀ i < h.s.c.N, ∀ y ∈ h.sign C x i, y.length = 4627 ∧ C.verify (h.s.identity i) context (kidOf x ++ two i) y

/-- **An honest run goes on.** Round 1 passes on (G0) and (G1), the relay takes all messages, and each party sends its next message, refuses for an excuse, or draws a mask that never ends. -/
def GoesOn : Prop := ∀ C (h : Honest), Correct C h → h.Described C →
  (∀ i, Admits C h.s (h.seed i) i (h.count i) (h.fresh i) → ∃ y, (begin C (h.seed i) i h.s.desc (h.count i) (h.fresh i) []).run = some (.ok (y, []))) ∧
  ∀ n ≤ 4, (∀ m ≤ n, h.Sent C m) → (∃ y, h.relay n = some (.ok y)) ∧
    (n < 4 → ∀ i < h.s.c.N, match h.result C n i with
      | some (.ok y) => y.2 = [] ∧ (y.1.isLeft ↔ n < 3) | some (.error e) => h.Excused C n i e | none => n = 1 ∧ h.s.c.Recentred)
/-- **It ends on one key.** All hold the record that the relay forms, and it verifies. The masks have cancelled: u_0 is the sum of
all pieces and noises psi modulo q, and t is the image of the sum of all pieces less u_0. Each string loads. Both ends of a pair hold one
key, and Keys gives, for each request that (G10) admits, the share and rest of ShareAndRest on the dealt seeds. -/
def Ends : Prop := ∀ C (h : Honest), Correct C h → h.Described C → (∀ m ≤ 4, h.Sent C m) → ∃ (x : Record) (st : ℕ → Store),
  let c := h.s.c; let cert := (h.seen 5)[4]!
  h.Forms x.bytes ∧ (verified C h.s.desc x.kid x.bytes cert []).run = some (.ok (x, [])) ∧
  (∀ e < 256 * c.centred, x.u e = h.centre e) ∧ (∀ e < 256 * c.par.k, x.t e = c.image x.rho (fun e => h.key e - h.centre e) e) ∧
  ∀ i < c.N, h.record i = x.bytes ∧ h.reply 4 i = cert ∧
    (loaded C h.s.desc x.kid i cert (h.stored i)).run = some (.ok (st i, [])) ∧ (st i).x = x ∧
    (∀ j < c.N, j ≠ i → (st i).pair j = (st j).pair i) ∧
    ∀ asked rs, (asked.mapM (st i).admit []).run = some (.ok (rs, [])) → ∃ y, ((st i).keys asked []).run = some (.ok (y, [])) ∧
      y.map (fun k => (k.row.1.number.val, k.set)) = asked ∧
      ∀ k ∈ y, ∀ e < 256 * c.polys, (k.share e : Fq) = (h.world i).share k.set.toFinset e ∧ k.rest e = (h.world i).rest k.set.toFinset e
/-- The runs that round 1 and replies on any bytes reach. -/
inductive Reached (C : Crypto) : Run → Prop
  | first {seed i desc count fresh r out} : (begin C seed i desc count fresh []).run = some (.ok ((r, out), [])) → Reached C r
  | next {r m r' out rest} : Reached C r → (r.reply C m).run = some (.ok (.inl (r', out), rest)) → Reached C r'
/-- **The string of any run loads** (Lemma D (d)), whatever the other parties sent, under a certificate whose signatures verify.
Keys then gives, for each request that (G10) admits, the share and the rest that the run checked in round 3. -/
def Reloads : Prop := ∀ C r m record stored sig rest (cert : Bytes), Reached C r → (r.reply C m).run = some (.ok (.inr (record, stored, sig), rest)) →
  cert.length = 4627 * r.k.c.N → (∀ j < r.k.c.N, C.verify (r.s.identity j) context (kidOf record ++ two j) (slice cert 4627 j)) →
  ∃ st, (loaded C r.s.desc (kidOf record) r.k.i cert stored).run = some (.ok (st, [])) ∧ st.x.bytes = record ∧ st.i = r.k.i ∧ r.k.Checked ∧
    ∀ asked rs, (asked.mapM st.admit []).run = some (.ok (rs, [])) → ∃ y, (st.keys asked []).run = some (.ok (y, [])) ∧
      y.map (fun k => (k.row.1.number.val, k.set)) = asked ∧
      ∀ k ∈ y, ∀ e < 256 * r.k.c.polys, (k.share e : Fq) = r.k.share k.set.toFinset e ∧ k.rest e = r.k.rest k.set.toFinset e
/-- **The shares of a set add up to D times the sum of all pieces**, for each set of T or more parties. -/
def Adds : Prop := ∀ (k : Held) (S : Finset ℕ), k.c.T ≤ k.c.N → 1 ≤ k.c.T → S ⊆ range k.c.N → k.c.T ≤ #S →
  ∑ i ∈ S, Held.share { k with i } S = k.c.D • ∑ H ∈ k.c.holders, k.value H
/-- **A run of the code is a run of the text.** The relay takes the messages of four rounds, and each party starts and replies. -/
def Plays : Prop := ∀ [pingo.Keys] C (desc : Slice U8) (seed fresh : Usize → Std.Array U8 64#usize) (count : Usize → U32) W (I : Workers W) w
  (x : ℕ → Usize → run.KeyGen) (sent : ℕ → Slice (Glaze.Vec U8)) (relay : ℕ → run.Relay) (replies : ℕ → Glaze.Vec (Glaze.Vec U8))
  (record : Usize → Glaze.Vec U8) (stored : Usize → zeroize.Zeroizing (Glaze.Vec U8)),
  Obeys C → Words64 → Returns I w → run.Relay.new desc = .ok (.Ok (relay 0)) →
  (∀ n < 4, (relay n).round (sent n) = .ok (.Ok (replies n), relay (n + 1))) →
  (∀ i : Usize, i.val < (sent 0).length → run.KeyGen.start (seed i) i desc (count i) (fresh i) = .ok (.Ok (x 0 i, (sent 0).val[i.val]!)) ∧
    ∀ n < 4, run.KeyGen.reply I (x n i) ((replies n).val[i.val]!).deref w = .ok (.Ok
      (if n < 3 then .Send (x (n + 1) i) (sent (n + 1)).val[i.val]! else .Certify (record i) (stored i) (sent 4).val[i.val]!))) →
  ∃ h : Honest, h.s.desc = bytes desc.val ∧ h.s.c.N = (sent 0).length ∧ h.Described C ∧ (∀ m ≤ 4, h.Sent C m) ∧ ∀ i : Usize, i.val < h.s.c.N →
    h.seed i.val = bytes (seed i).val ∧ h.fresh i.val = bytes (fresh i).val ∧ h.count i.val = (count i).val ∧
    h.record i.val = text (record i) ∧ h.stored i.val = text (stored i).val ∧ ∀ n ≤ 4, h.sent n i.val = text (sent n).val[i.val]!
/-- **The keys of an honest run are ready and paired**, as the claims on a session ask. The members of a set load their strings
with the code and ask for one row and set. That their pair keys and own keys are not zero and differ is a premise. -/
def Joined : Prop := ∀ [pingo.Keys] C (h : Honest) (desc cert : Slice U8) kid (set : Slice Usize) n
  (stored : Usize → Slice U8) (s : Usize → store.Store) (K : Usize → glaze.session.Key) W (I : Workers W) w tables g file,
  Obeys C → Correct C h → Words64 → Returns I w → h.Described C → (∀ m ≤ 4, h.Sent C m) →
  bytes desc.val = h.s.desc → set.val ≠ [] →
  (∀ i ∈ set.val, bytes (stored i).val = h.stored i.val ∧ store.load desc (kid, i) (stored i) cert = .ok (.Ok (s i)) ∧
    (∃ a y, a.val = [(n, set)] ∧ (s i).keys I a w = .ok (.Ok y) ∧ y.val = [K i]) ∧ 
    ((keyOf (K i)).apart = true ∧ Glaze.OwnApart (keyOf (K i)).pairs (keyOf (K i)).id) ∧
    (s i).record.group n tables = .ok (.Ok ⟨g⟩)) →
  Installed g.row g.public file tables → ∃ A L, MadeListed g A L file ∧ Ready g A (set.val.map K) ∧ Paired (set.val.map K)

/-! ## Beside the game -/

/-- A vector of ML-DSA-65 as a pair, and a set of parties as numbers. -/
def pairOf (x : V) : Pair := (fun e => x e, fun e => x (1280 + e))
def numbered {ρ : Row} (S : Finset (Party ρ)) : Finset ℕ := S.map Fin.valEmbedding
/-- The specification's weights and check at the row r, as a rule of the game. -/
def rules (ρ : Row) (c : Class) (r : glaze.params.Derived) : Dealer ρ :=
  let check (x : Pair) := Glaze.Listed.check (Glaze.Listed.rowOf r) (Glaze.Play.polys x) ρ.D
  let cut (S : Finset (Party ρ)) (i : Party ρ) (e : Finset (Party ρ) → Pair) : Pair :=
    let y := ∑ G with i ∈ G ∧ #G < c.m, c.beta #S #G (#(G ∩ S) - 1) • e G
    (fun x => (c.D * y.1 x + 2 ^ 29) / 2 ^ 30, fun x => (c.D * y.2 x + 2 ^ 29) / 2 ^ 30)
  { cut, listed S := c.Serves (numbered S)
    shape x t := match check x with | .ok y => y.1[t.val]! | .error _ => 0
    pass d := ∀ S, #S = ρ.T → c.Serves (numbered S) → ∀ i ∈ S, (check ((d.heldBy i).share S i - cut S i (d.heldBy i).estimate)).isOk }
/-- The pieces and estimates of k, with u for the empty group. Groups of m or more have no estimate. -/
def dealOf (ρ : Row) (k : Held) (u : V) : Deal ρ :=
  ⟨fun U => pairOf (k.value (numbered U.1ᶜ)), fun G => pairOf (if G = ∅ then u else if #G < k.c.m then k.estimate (numbered G) else 0)⟩
/-- **At a listed row with the numbers of a row of the game, shares and rests are the game's.** Widths and variances of pieces
and groups are those of the game's table, the rule meets the clause of Dealer.Sound on the check, and the deal of an honest run is one
that the game can draw (which reads only where it is zero) and passes it. The game draws exactly and by a dealer, with one noise at 100 in u_0 for N noises at 100 / m, and no rate is shown, so no bound carries. -/
def InGame : Prop := ∀ rs sets c, classOf rs sets = some c → ∀ r ∈ c.rows, ∀ ρ ∈ rows, Same ρ r.1 r.2 → ρ.N = c.N → ρ.T = c.T →
  let Δ := rules ρ c r.2
  ints c.first.widths.val = [7200, 1475] ∧ (alphas (c.T, c.N)).map (fun a : ℕ => (a : ℚ) / 1000) = ρ.groups ++ [ρ.α] ∧ ρ.α₀ = (if c.Recentred then some 100 else none) ∧
  (∀ d, Δ.pass d → ∀ S, #S = ρ.T → Δ.listed S → ∀ i ∈ S, let x := Δ.rest d S i
    Short (Δ.shape x) ∧ (ρ.checked x (Δ.shape x)).Passes 49 44.76 0.0159925) ∧
  (∀ (k : Held) u (i : Party ρ) S, k.c = c → k.i = i → i ∈ S →
    (dealOf ρ k u).share S i = pairOf (k.share (numbered S)) ∧ Δ.rest (dealOf ρ k u) S i = pairOf (k.rest (numbered S))) ∧
  ∀ C (h : Honest), Correct C h → h.Described C → h.s.c = c → (∀ m ≤ 4, h.Sent C m) → let d := dealOf ρ (h.world 0) h.centre
    d ∈ (Glaze.Game.deal ρ).support ∧ Δ.pass d ∧ d.secret = pairOf (h.key - h.centre)

/-! ## Witnesses and controls -/

/-- Some calls obey a text that is right on a run in which seven honest parties pass rounds 1 and 2, and start of the code gives
their runs. No witness shows a run that passes (G5), which Ends, Reloads, Plays, Joined, the last part of InGame,
GoesOn from n = 2 and the states before rounds 4 and 5 in Generates ask. -/
def Started : Prop := Words64 → ∃ (_ : pingo.Keys) (C : Crypto) (h : Honest), Obeys C ∧ Correct C h ∧ h.Described C ∧ h.s.c.N = 7 ∧
  h.Sent C 0 ∧ h.Sent C 1 ∧ ∃ desc : Slice U8, bytes desc.val = h.s.desc ∧ ∀ i : Usize, i.val < 7 → ∃ seed count fresh y,
    bytes seed.val = h.seed i.val ∧ count.val = h.count i.val ∧ bytes fresh.val = h.fresh i.val ∧ run.KeyGen.start seed i desc count fresh = .ok (.Ok y)
/-- At each listed row with N > T the premises of Feeds hold together, with a key on this row. In the proof one set is listed, the
rest and the pair keys are zero and verify accepts all. No witness gives keys from seeds, or keys whose pair keys are apart. -/
def Keyed : Prop := Words64 → ∀ r, Glaze.IsListed r → r.t.val < r.n.val →
  ∃ (_ : pingo.Keys) (C : Crypto), ∃ desc filed stored cert s asked K k tables g file,
  Obeys C ∧ asked.length = 1 ∧ Returns Alone.Insts.Glaze_keygenWorkers () ∧
  store.load desc filed stored cert = .ok (.Ok s) ∧ s.keys Alone.Insts.Glaze_keygenWorkers asked () = .ok (.Ok K) ∧ K.val = [k] ∧
  k.tested.row = r.number ∧ s.record.group r.number tables = .ok (.Ok ⟨g⟩) ∧ Installed g.row g.public file tables
/-- Controls: the tests bite. Another value at the own place is refused in rounds 2 and 4, and so are other tags same in round 3,
other tags agree in round 4, and in round 5 an opening that is not the committed one. -/
def Bites : Prop := ∀ C (r : Run) (a b : Bytes), a.length = 64 * r.k.c.N →
  (r.round = 1 ∨ r.round = 3 → slice a 64 r.k.i ≠ r.own → (r.reply C (a ++ b)).run = some (.error .Refused)) ∧
  (r.round = 2 → b.length = 32 * r.k.others.length → b ≠ ((r.k.others.zip r.sent).flatMap fun y => r.same y.1 r.k.i y.1 y.2) →
    (r.reply C (a ++ b)).run = some (.error .Test)) ∧
  (r.round = 3 → slice a 64 r.k.i = r.own → b.length = 32 * r.k.others.length → b ≠ (r.k.others.flatMap fun j => r.agree j r.k.i j) →
    (r.reply C (a ++ b)).run = some (.error .Test)) ∧
  (r.round = 4 → 0 < r.s.c.N → r.s.opening ≤ b.length →
    hashed "glaze/key-commit" (r.k.sid ++ two 0 ++ b.take r.s.opening) 64 ≠ slice r.listed 64 0 → (r.reply C b).run = some (.error .Test))

end Refine.GlazeKeygen
