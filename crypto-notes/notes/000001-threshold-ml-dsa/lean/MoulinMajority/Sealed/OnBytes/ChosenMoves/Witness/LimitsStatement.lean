import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
/-! # The sealed game on bytes with chosen keys and resharing: what the limits cost, and further witnesses

The first three claims show limits of the game. An old party refuses each committee outside the set-up, which stands for the approval of a move. A key is as safe as the least committee. One start on a public
part that no honest party had stored ends each goal. The others show that the bytes of a plain batch give the order to start, how a phase for a key file opens, that pair keys agree, that the goal on shares can be met, and that the premises hold at full size. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (holding types)

/-- If the bytes of the new committee list no committee of the set-up, an old party refuses the resharing at each table. -/
def Outside : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) i l p task period seed old new, let parts := (decodeParts task).getD []
  ((parts.getD 1 []).headD 0).val = 3 → (∀ j, ¬ Lists pk new (G.committee j)) → Hop.eval o (order pk K i l (.open p task period seed none old new)) = .copy p p
/-- The move of a key from a committee with threshold 128 to one with threshold 3 is a fit task, and after one store there two approvals excuse a message, in both goals. -/
def Least : Prop := ∃ (G : Setup) (a b : Party G), G.Ok ∧ G.threshold 0 = 128 ∧ G.threshold 1 = 3 ∧ (∀ key : KeyInfo, key.committee = 0 → (Task.reshare (G := G) (G.members 0) key 1).Ok) ∧
  ∀ (W : Wire G) (w : Log (layered W)) key no msg ts, let key' : KeyInfo := { key with runNo := no, committee := 1 }
    let r : Request (types G Unit) := ⟨holding G Unit (formOf W).level [key'] key', G.members 1, msg, .attempts ts⟩
    Stored w key' → w.Approved a r → w.Approved b r → ExcusedHere w key msg ∧ Excused w key msg
/-- A new party reads nothing that it holds and starts on each named public part, and one start on a public part that no honest party had stored ends each goal that asks for trusted starts, whatever follows. -/
def Voids : Prop := ∀ (G : Setup) (W : Wire G),
  (∀ i (d : Desk G) S key ρ parts name, W.shape parts key.committee ρ = some (bare (.reshare S key ρ), name) → i ∉ S →
    d.holds i W (.reshare S key ρ) parts = some (0, ⟨fun _ => none, G.members ρ⟩)) ∧
  (∀ i S key ρ p s parts about name (o : (x : Wish G) → x.Ans), (Task.reshare S key ρ : Task G).Ok → i ∈ G.members ρ → W.shape parts key.committee ρ = some (bare (.reshare S key ρ), name) →
    Hop.eval o (admits (.reshare S key ρ) about parts) = true →
    (Hop.eval o (Desk.step i W {} (.inr (.start p (.reshare S key ρ) s parts about)))).1.trusts = some (name, key)) ∧
  ∀ (w : Log (layered W)) (l l' : List (Event (layered W))) i run x (y : Said G) notes (z : Bytes × KeyInfo), w.events = l ++ .step i run x y notes :: l' → y.trusts = some z →
    (∀ j run' x' (y' : Said G) n', Event.step j run' x' y' n' ∈ l' → y'.stored ≠ some z.2) → ¬ Capped w
/-- At each table, the bytes of a fit plain batch give the order to start at a party that holds the sharing. -/
def OpensBatch : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) S key (n : ℕ) (name keyed y old new : Bytes) i l p period seed, G.Ok →
  let t : Task G := .batch S key ⟨n, 0, 0⟩; let parts := written (fun _ => List.ofFn (o (.inr (.inl (hashIn "cohort" [y]))) : Dig)) name keyed t
  t.Ok → Takes pk K i t (y, y) → name.length = 64 → Brief parts → Brief [encode parts] → Hop.eval o (keyHash key) = keyed → l.lookup name = some (key, y) →
  Hop.eval o (order pk K i l (.open p (encode parts) period seed none old new)) = .start p t (period + 2 ^ 64 * 2, seed) parts (y, y)
/-- The bid for a key file opens a phase on 255 and the hash of the report, if the report is that of the sharing of the batch, and on no other string. A plain feed cannot take its form, and a batch passes over a plain request under 255 and a foreign report. -/
def Files : Prop := ∀ (G : Setup) (pk : Party G → Bytes) (K : MoulinMajority.Kem) (o : (z : Octet G) → Octet.Ans G z) i l p k (rid count msg report : Bytes), Brief [rid, count, msg, report] → let y := encode [rid, count, msg, report]
  Hop.eval o (order pk K i l (.file p k report (encode [rid, count, msg]))) = (if msg = 255 :: List.ofFn (o (.inr (.inl (hashIn "holds" [report]))) : Dig) then .feed p (.sign k y) else .copy p p) ∧
  order pk K i l (.feed p (.sign k y)) = pure (.copy p p) ∧
  (msg.take 1 = [255] → ∀ W (a : Seat G), a.reads i W (.sign k (encode [rid, count, msg])) = pure (.layer .pass)) ∧
  (∀ W (a : Seat G), (∀ S key K, a.proc.t.afterCommit = .batch S key K → ∀ old, report ≠ encode [a.proc.parts.getD 3 [], a.proc.parts.getD 5 [], List.ofFn key.rho,
    pack [(true, 1536)] (ofQ (Moulin.Engine.nth key.t)), a.proc.parts.getD 0 [], old]) → a.reads i W (.sign k y) = pure (.layer .pass)) ∧
  ∀ (W : Wire G) (a : Proc G) S key K x, a.t.afterCommit = .batch S key K → rid = List.ofFn a.rid → count = counted (count.tail.map (·.val)) →
    filed W a (.sign k y) x = if ∃ old, report = encode [a.parts.getD 3 [], a.parts.getD 5 [], List.ofFn key.rho, pack [(true, 1536)] (ofQ (Moulin.Engine.nth key.t)), a.parts.getD 0 [], old] then
      .sign k ⟨holding G Unit (formOf W).level (keyIn a.t).toList key, S, msg, .attempts (count.tail.map (·.val))⟩ else x
/-- At each table, two honest machines with one name and the same first bytes form one pair key, if each decapsulates what the other made. This holds for any answers, so it tests no bytes. -/
def Agree : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) pk top (o : (z : Octet G) → Octet.Ans G z) (i j : Party G), j ≠ i → i ∉ G.corrupt → j ∉ G.corrupt → ∀ (h : Handle G) (b b' : RealKem.Purse G) s s',
  (b.made.lookup (j, h.from i j)).getD 0 = RealKem.decaps K b'.seed (h.from i j) → (b'.made.lookup (i, h.from j i)).getD 0 = RealKem.decaps K b.seed (h.from j i) →
  (Hop.eval o (((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b).via (oracle pk top))).1 =
    (Hop.eval o (((keyOf j s' i (some h)).serve (RealKem.Purse.use K j) b').via (oracle pk top))).1
/-- On a path that moves a key to a committee with a corrupt member (a step that drops would count), the goal on shares is met at each honest new party, within the budget, the caps and the trust, and with neither of the two events that count as wins. -/
def Exposed : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧
    ∃ y ∈ (fixed (tableAt g f 0) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support,
    ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧ Ran (RealKem.plain (asRead y.2)).log (.reshare (G.members key.committee) key ρ) rid ∧
    no = code rid ∧ (G.members ρ ∩ G.corrupt).Nonempty ∧ (G.members ρ \ G.corrupt).Nonempty ∧ (∀ i ∈ (G.members key.committee ∪ G.members ρ) \ G.corrupt, ∀ k < 5, ∃ run x z l, .step i run x z l ∈ (RealKem.plain (asRead y.2)).log.events ∧ z.mark = some (.reshare (G.members key.committee) key ρ, rid, k)) ∧
    ∀ i ∈ G.members ρ \ G.corrupt, ¬ (RealKem.plain (asRead y.2)).log.Corrupt i → ∃ v, RealKem.exposed (wire K G) (.modQ i { key with runNo := no, committee := ρ } v) (RealKem.plain (asRead y.2)) = pure True
/-- The counts fit two committees with threshold 128 and 63 corrupt members each, 2^23 keys, caps of 2^64 resharings and 2^67 runs, 2^59 steps and 2^160 calls. -/
def Large : Prop := ∃ G : Setup, #(G.members 0) = 128 ∧ #(G.members 1) = 128 ∧ #(G.members 0 ∩ G.corrupt) = 63 ∧ #(G.members 1 ∩ G.corrupt) = 63 ∧ G.threshold 0 = 128 ∧ G.threshold 1 = 128 ∧
  G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 64 ∧ G.maxRuns = 2 ^ 67 ∧ Fits G (4 * (2 ^ 160 + 2 ^ 64 + 2 ^ 160) + 5 * (2 ^ 59 - 256)) (2 ^ 59 - 256 + G.n)
/-- The premises on committees and counts hold among 2^15 machines at 2^59 steps, with caps of 2^23 keys, 2^64 resharings and 2^67 runs. For each KEM its term is then at least 2^-84 with a start at each step, and 2^-112 at 2^31 starts. -/
def Floor : Prop := ∃ (G : Setup) (T : Site), G.n = 2 ^ 15 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 64 ∧ G.maxRuns = 2 ^ 67 ∧ T.Codes G ∧ let M := 2 ^ 59 - 2 ^ 15
  Fits G (4 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 5 * M) (M + G.n) ∧ ∀ (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire K G)) α) B,
    1 / 2 ^ 84 ≤ RealKem.kemTerm K (wire K G) win (M + G.n) M B ∧ 1 / 2 ^ 112 ≤ RealKem.kemTerm K (wire K G) win (M + G.n) (2 ^ 31) B
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
