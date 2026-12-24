import Refine.FrazilLarge.Statement.Coordinator
import Refine.FrazilLarge.Statement.Keygen
import Refine.FrazilLarge.Statement.Party
import Refine.LargeEngine.Statement.Program
import Refine.LargeEngine.Statement.Relay
import Refine.LargeEngine.Statement.Run
/-! # Batches return

The other files take the calls of the engine and of a batch as they return. Here plans return and keep the engine's rules of shape, and in states that
are in shape these calls return, with outputs of the sizes that the other files ask for, unless a stream of the call holds too few good strings.
Replies lie under 2^56 bytes and messages under 2^48. -/
noncomputable section
namespace Refine.FrazilLarge.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order)
open frazil_large.batch (Batch)
open frazil_large.coordinator (Coordinator)
open frazil_large.keygen (Keygen Host)
open large_engine.base (Ring)
open large_engine.program (Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open large_engine.relay (Relay)

/-- A caller may read the wires w of the plan, which have these rings and counts. -/
def Outs (P : Plan) (w : List Wire) (l : List (Ring × ℕ)) : Prop :=
  List.Forall₂ (fun (u : Wire) x => Open P u ∧ (nodeAt P u.val).ring = x.1 ∧ (nodeAt P u.val).count.val = x.2) w l
/-- The sizes of the outputs of a batch. -/
def outsOf (p : Profile) (o : Order) : List (Ring × ℕ) := let (sets, V) := (setsOf p o, valuesOf p)
  if o.kits then [(.Wide, p.terms.slots.val * sets), (.Wide, o.count.val), (.Bit, 128 * sets * V)] else if Loads o then [(.Small, 2816), (.Q, 1280)]
  else [(.Small, sets * 2816 / foldOf p o), (.Small, 64 * sets * V), (.Q, o.count.val * bundles p), (.Bit, o.count.val * (p.t.val + 1) * 32)]
def Laid (p : Profile) (P : Plan) (w : List Wire) (l : List (Ring × ℕ)) : Prop := LargeEngine.Formed P ∧ P.terms = p.terms ∧ Outs P w l
/-- The outputs of the two programs of key generation. -/
def firstOuts (p : Profile) (w : keygen.First) (P : Plan) : Prop := let W := Generation.wiresOf p
  Laid p P ([w.packed, w.equal, w.stored, w.gamma, w.spread, w.rho, w.seed] ++ w.masks.val ++ w.bits.val)
    ([(.Wide, W), (.Wide, 2816), (.Wide, if p.absent then 704 else 2816), (.Wide, 128), (.Wide, 1), (.Wide, p.terms.slots.val), (.Bit, 32),
      (.Wide, W), (.Wide, 12), (.Q, W), (.Q, W), (.Q, W), (.Q, W), (.Q, 12)] ++ List.replicate 64 (.Bit, 1)) ∧ w.masks.val.length = 7
def secondOuts (p : Profile) (w : List Wire) (P : Plan) : Prop := Laid p P w [(.Q, valuesOf p * Generation.wiresOf p), (.Q, 1280), (.Bit, 2)]

/-- **Plans return.** A plan that comes back keeps the engine's rules of shape (Formed), and its outputs have the sizes of the order. -/
def Plans : Prop := Words64 →
  (∀ p o, Seated p → batch.layout p o ⦃ r => match r with | .Ok x => Bounded o ∧ Laid p x.2 x.1.val (outsOf p o) | .Err e => e = .Order ⦄) ∧
  ∀ p, Listed p → keygen.first p ⦃ r => match r with | .Ok x => firstOuts p x.1 x.2 | .Err e => e = .Order ⦄ ∧
    keygen.second p ⦃ r => match r with | .Ok x => secondOuts p x.1.val x.2 | .Err e => e = .Order ⦄
/-- **The builder refuses none of these programs.** -/
def Accepts : Prop := Words64 → (∀ p o, Seated p → Bounded o → (Loads o → p.absent) → ∃ x, batch.layout p o = .ok (.Ok x)) ∧
  ∀ p, Listed p → (∃ x, keygen.first p = .ok (.Ok x)) ∧ ∃ x, keygen.second p = .ok (.Ok x)

/-- The run r on the keys k is in shape, on a plan that meets c. -/
def Running (r : Run) (k : Keys) (c : Plan → Prop) : Prop := ∃ s, IsParty r s ∧ s.Ready ∧ ¬ s.Passed ∧ s.Owns k ∧ c s.plan
/-- The streams hold enough good strings for the start of this run, and for the reply b. -/
def WetStart (k : Keys) (P : Plan) (q : Request) (salt : Salt) (fresh : Common.Bytes) : Prop :=
  ∀ G C, (LargeEngine.Party.start k P q salt G C fresh).run ≠ none
def WetStep (r : Run) (k : Keys) (b fresh : Common.Bytes) : Prop := ∀ s, IsParty r s → (s.step k b fresh).run ≠ none
/-- The batch in work is in shape. -/
def Alive (P : party.Party) : Prop := ∀ B ∈ P.work, Part P.signer.share.group.profile B.seat.profile ∧ Bounded B.order ∧
  Running B.run B.keys fun G => Laid B.seat.profile G B.wires.val (outsOf B.seat.profile B.order)
def Relaying (r : Relay) : Prop := Halted r ∨ ∃ d, IsDesk r d ∧ d.Ready

variable [X : frazil.Ext]
/-- **A holder's calls on batches return,** and so do the calls of the batch that Holder.Joins and Holder.Rounds take. A pass gives items in shape. -/
def Holders : Prop := Real X → ∀ P (b : Slice U8), Holder.FitParty P → Alive P → b.val.length < 2 ^ 56 → let s := P.signer
  (∀ fresh : Array U8 32#usize, P.used.val + 144 < 2 ^ 64 → (∀ q o seat salt k w G, Holder.admitted P (bytes b.val) = .ok (q, o, seat, salt) →
      Keys.among s.keys seat.profile.terms = .ok (some k) → batch.layout seat.profile o = .ok (.Ok (w, G)) → WetStart k G q salt (bytes fresh.val)) →
    (∀ q o seat salt ring, Holder.admitted P (bytes b.val) = .ok (q, o, seat, salt) → Holder.wiresOf s o seat = .ok ring →
      ∃ x, Batch.start (s.share, s.keys, ring) salt q (o, seat) fresh = .ok x) ∧
    party.Party.join P fresh b ⦃ _ P' => Holder.FitParty P' ∧ Alive P' ⦄) ∧
  ∀ fresh : Array U8 48#usize, let note := arr 32#usize (fixed _ fresh.val)
    (∀ B ∈ P.work, WetStep B.run B.keys (bytes b.val) (bytes note.val)) →
    (∀ B ∈ P.work, ∃ x B', Batch.step B b note = .ok (x, B') ∧ (x = .Ok none → (∃ y, Script.Gave B' y) ∧
      ∃ made, Batch.made B' = .ok (.Ok made) ∧ FitMade s.share.group.profile made)) ∧
    ((∀ B ∈ P.work, ∀ B' made, Batch.step B b note = .ok (.Ok none, B') → Batch.made B' = .ok (.Ok made) →
      (Holder.committed s made (bytes fresh.val)).isSome) → party.Party.step P fresh b ⦃ _ P' => Holder.FitParty P' ∧ Alive P' ⦄)
/-- The calls on a relay return, on a plan that keeps the rules. -/
def Opens (G : Plan) : Prop := ∀ q : Request, q.body.val.length < 2 ^ 56 → ∃ y, Relay.new G q = .ok y ∧ ∀ r, y = .Ok r → LargeEngine.Formed r.plan
def Answers (r : Relay) (m : Messages) : Prop := ∃ x r', Relay.impl.round r m = .ok (x, r') ∧ LargeEngine.Formed r'.plan
/-- **The coordinator's calls on batches return,** and so do the calls that Desk.Batches takes. -/
def Desks : Prop := Real X → ∀ c (m : Messages), Desk.FitDesk c → Desk.Small (Desk.board c) → (∀ w ∈ c.work, Relaying w.1) → (∀ x ∈ m.val, x.val.length < 2 ^ 48) →
  (∀ o, ∃ x, batch.plan c.next o = .ok x ∧ ∀ G, x = .Ok G → Opens G) ∧ (∀ w ∈ c.work, Answers w.1 m) ∧
  (∀ o, Coordinator.request c o m ⦃ _ c' => Desk.FitDesk c' ∧ ∀ w ∈ c'.work, Relaying w.1 ⦄) ∧
  Coordinator.batch c m ⦃ _ c' => Desk.FitDesk c' ∧ ∀ w ∈ c'.work, Relaying w.1 ⦄

/-- The run of a holder in key generation is in shape. -/
def Making (K : Keygen) (k : Keys) : Prop := match K.stage with
  | .First r w => Running r k (firstOuts K.profile w)
  | .Second r w => Running r k (secondOuts K.profile w.val)
  | _ => True
/-- The streams of this call hold enough good strings. -/
def WetCall (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Array U8 32#usize) : Prop := let p := K.profile
  match K.stage with
  | .Salted s => ∀ q w G, Generation.requestOf p (bytes b.val) = .ok q → keygen.first p = .ok (.Ok (w, G)) → WetStart k G q s (bytes fresh.val)
  | .First r _ => WetStep r k (bytes b.val) (bytes fresh.val)
  | .Opened s => ∀ q w G, Generation.requestOf p ((bytes b.val).drop (handedBytes (Generation.partsOf p 1) + 32)) = .ok q →
      keygen.second p = .ok (.Ok (w, G)) → WetStart k G q s (bytes fresh.val)
  | .Second r _ => WetStep r k (bytes b.val) (bytes fresh.val) ∧ ∀ r' g, Run.step r k b fresh = .ok (.Ok none, r') → Run.digest r' = .ok (.Ok g) →
      (manyBelowQ (oracle "frazil-large/weights" (Generation.named (bytes g.val) 2 [])) (12 * 2816) 0).isSome
  | _ => True
/-- The step of the run returns, and at a pass the digest and outputs that meet c stand. -/
def Passes (r : Run) (k : Keys) (b : Slice U8) (fresh : Array U8 32#usize) (c : Run → Prop) : Prop :=
  ∃ x r', Run.step r k b fresh = .ok (x, r') ∧ (x = .Ok none → (∃ g, Run.digest r' = .ok (.Ok g)) ∧ c r')
omit X in
/-- **Key generation returns,** and at the pass of a batch the outputs that Generation.Batches takes stand. -/
def Makers : Prop := Words64 →
  (∀ K k (b : Slice U8) (fresh : Digest), Generation.FitHolder K → Generation.On K k → Making K k → b.val.length < 2 ^ 56 →
    WetCall K k b (Generation.half fresh) → let p := K.profile
    (match K.stage with
      | .First r w => Passes r k b (Generation.half fresh) fun r' => ∃ y own, Generation.Passed₁ p r' w y own
      | .Second r w => Passes r k b (Generation.half fresh) fun r' => ∃ key turns under, Script.Shows .Q r' w.val 0 1 (valuesOf p * Generation.wiresOf p) key ∧
          Script.Shows .Q r' w.val 1 1 1280 turns ∧ Script.Shows .Bit r' w.val 2 8 2 under
      | _ => True) ∧
    Keygen.step K k b fresh ⦃ _ K' => Generation.FitHolder K' ∧ Generation.On K' k ∧ Making K' k ⦄) ∧
  ∀ H (m : Messages), Generation.FitHost H → (∀ r ∈ H.relay, Relaying r) → (∀ x ∈ m.val, x.val.length < 2 ^ 48) →
    (∀ r ∈ H.relay, Answers r m) ∧ Host.round H m ⦃ _ H' => Generation.FitHost H' ∧ ∀ r ∈ H'.relay, Relaying r ⦄

end Refine.FrazilLarge.Joined
