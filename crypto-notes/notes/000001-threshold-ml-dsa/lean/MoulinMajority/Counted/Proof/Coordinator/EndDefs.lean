import MoulinMajority.Counted.Proof.Coordinator.EndLow
import MoulinMajority.Counted.Proof.Coordinator.FormDefs
open Moulin MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (Parts gather)
variable {G : Setup} {α γ : Type} (l : Link G) (h : ByteBlame.RoundLog G)

def nonceOf (i : Party G) : Bytes := h[0]?.elim [] fun y => (y.2.1 i)[0]?.elim [] (·.2.headD [])
def fails (i : Party G) (seeds : List (ℕ × Bytes)) : Acts G Bool := seeds.anyM fun y =>
  (fun s => decide (s.read 0 192 ≠ (h.octets 0 i).getD y.1 [])) <$> gLow "seed" [y.2, nonceOf h i, le 2 (l.task.number i), le 2 y.1]
def dithers (i : Party G) (c : ℕ) (x : Bytes) : Acts G Pair := if l.ditherSalt = [] then pure 0 else
  (fun v => ditherOf l.task.roundingRow (nth v)) <$> each 8 fun j => gLow "dither" [x, l.sid, l.ditherSalt, le 2 (l.task.number i), le 2 c, le 2 j]
def oneAt (key : Bytes) (a b : Party G) (u : Use) (g : Bool) : Acts G Stream :=
  (l.streamId a b u g).input.elim (pure 0) fun y => gLow y.1 (key :: y.2)
def twinOf (s s' : Stream) (n : Fin (2 ^ 21)) : Twin := ((s.draw Moulin.P n : Fp), (s'.draw q n : Fq))
def arcAt (key : Bytes) (a b : Party G) : Acts G PairStreams := (fun v u => v.getD (uses.idxOf u) 0) <$> uses.mapM fun u =>
  twinOf <$> oneAt l key a b u false <*> oneAt l key a b u true
abbrev Flight (G : Setup) := Link G × (Party G → Parts G) × ByteBlame.View G × Broadcast G
def took (i : Party G) (y : Flight G) : Bool → Party G → Vals :=
  let li := { y.1 with party := i }; li.received ((li.cut y.2.2.1.common (y.2.2.1.own i)).getD ⟨[], []⟩)
def handedTo (t : Task G) (i : Party G) : Bool → Party G → Vals := h.zipIdx.foldl (fun x y => t.receives y.2 x (took i y.1)) 0
def ownOn (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) (got : Bool → Party G → Vals) : Acts G (PartyState G) := do
  let arcs ← (l.task.partners i).mapM fun j => (fun x y => (j, x, y)) <$> arcAt l (keys j) i j <*> arcAt l (keys j) j i
  let d ← seeds.zipIdx.mapM fun y => dithers l i y.2 y.1
  pure ⟨fun j => (arcs.lookup j).getD 0, got, (d.getD · 0)⟩
def ownAt (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) : Acts G (PartyState G) := ownOn l i seeds keys (handedTo h l.task i)
theorem fails_eq (i : Party G) (seeds : List (ℕ × Bytes)) : h.fails l i seeds = onLow (fails l h i seeds) := by
  rw [fails, onLow_anyM]; rfl
theorem dithers_eq (i : Party G) (c : ℕ) (x : Bytes) : ByteBlame.dithers l i c x = onLow (dithers l i c x) := by
  rw [dithers, onLow_ite, onLow_map, onLow_each]; rfl
theorem own_eq (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) : h.own l i seeds keys = onLow (ownAt l h i seeds keys) := by
  simp only [ownAt, ownOn, arcAt, oneAt, onLow_bind, onLow_mapM, onLow_seq, onLow_map, onLow_elim, onLow_pure, ← dithers_eq, ← gAt_eq]; rfl

variable (m : Party G → Parts G)
def seedsOf (i : Party G) : List (ℕ × Bytes) := (l.audited.sort (· ≤ ·)).zip (m i).octets
def seedNames : Acts G (List (Party G)) := (l.task.rounders.sort (· ≤ ·)).filterM fun i => fails l h i (seedsOf l m i)
def seedDithers : Acts G (List (Party G × List (ℕ × Pair))) :=
  (l.task.rounders.sort (· ≤ ·)).mapM fun i => (i, ·) <$> (seedsOf l m i).mapM fun y => (y.1, ·) <$> dithers l i y.1 y.2
theorem seedNames_eq : ((l.task.rounders.sort (· ≤ ·)).filterM fun i => h.fails l i ((l.audited.sort (· ≤ ·)).zip (m i).octets)) =
    onLow (seedNames l h m) := by simp only [seedNames, onLow_filterM, fails_eq]; rfl
theorem seedDithers_eq : ((l.task.rounders.sort (· ≤ ·)).mapM fun i => (i, ·) <$> ((l.audited.sort (· ≤ ·)).zip (m i).octets).mapM
    fun (c, x) => (c, ·) <$> ByteBlame.dithers l i c x) = onLow (seedDithers l m) := by
  simp only [seedDithers, onLow_mapM, onLow_map, dithers_eq]; rfl

variable (t : Task G) (w : Party G → Option Bytes)
def shows (i : Party G) : ℕ := if i ∈ t.rounders then t.candidates else 0
def shown (i : Party G) : List Bytes := pieces (.replicate (shows t i + (t.partners i).length) 64) ((w i).getD [])
def keyAt (i j : Party G) : Bytes := (shown t w i).getD (shows t i + (t.partners i).idxOf j) []
def unbound (i : Party G) : Acts G Bool := do
  let hashes ← (l.task.partners i).mapM fun j => (·.read 0 192) <$>
    gLow "key" (keyAt l.task w i j :: l.sid :: ({ l with party := i }.ends j).map (le 2 ∘ l.task.number))
  (fun b : Bool => decide (b ∨ hashes ≠ h.octets 1 i)) <$> fails l h i (((shown l.task w i).take (shows l.task i)).zipIdx.map .swap)
def unpaired : List (Finset (Party G)) := (t.partyList.product t.partyList).filterMap fun y =>
  if y.1 < y.2 ∧ y.2 ∈ t.partners y.1 ∧ keyAt t w y.1 y.2 ≠ keyAt t w y.2 y.1 then some {y.1, y.2} else none
def Same (i : Party G) (b : Message G) (p : Parts G) : Prop := ∀ x ∈ p, match x.1 with
  | .sum _ f => x.2.take 1 ⊆ [pack f b.sum] | .toCoordinator _ f => x.2.take 1 ⊆ [pack f b.toCoordinator]
  | .deal d => x.2 ⊆ [] ∨ x.2 = (x.1.targets t i).map fun j => pack (dealForm t d) (b.deal d j)
  | .packed n => x.2 = (packing t i n b).map fun y => pack [y.1] y.2
  | .list _ | .echo .. => x.2.take 1 ⊆ [pack (x.1.entry t i) (b.entry i)] | _ => True
def differs (i : Party G) (o : PartyState G) : ℕ := (List.zipWith (fun s y => decide (¬ Same t i (s.body o) (y.2.1 i)))
  (replayed (t.plan.party t i) (h.map (·.2.2.2))) h).tail.findIdx id
def earliest (n : ℕ) (d : List (Party G × ℕ)) : List (Party G) :=
  (d.filter fun x => decide (x.2 + 1 < n ∧ ∀ y ∈ d, x.2 ≤ y.2)).map (·.1)
def replay : Acts G (List (Party G)) := earliest h.length <$> l.task.partyList.mapM fun i =>
  (fun o => (i, differs h l.task i o)) <$> ownAt l h i ((shown l.task w i).take (shows l.task i)) (keyAt l.task w i)
def closing : Acts G (Finding G) := if (ByteBlame.sortMessages l w (Shows l)).Nonempty then pure (ByteBlame.sortMessages l w (Shows l)) else do
  let names ← l.task.partyList.filterM (unbound l h w)
  if names ≠ [] ∨ unpaired l.task w ≠ [] then pure { blamed := names, disputes := unpaired l.task w } else
  (fun y => { blamed := y }) <$> replay l h w

theorem each_pairs {M : Type → Type 1} [Monad M] [LawfulMonad M] : ∀ (n : ℕ) (f : Fin n → M α),
    (fun v => (List.finRange n).map fun i => (i, v i)) <$> each n f = (List.finRange n).mapM fun i => (i, ·) <$> f i
  | 0, _ => by simp [each]
  | n + 1, f => by
    have := each_pairs n fun i => f i.succ
    rw [List.finRange_succ, List.mapM_cons, List.mapM_map, each]
    have e : ((List.finRange n).mapM ((fun i => (i, ·) <$> f i) ∘ Fin.succ)) =
        List.map (Prod.map Fin.succ id) <$> (List.finRange n).mapM fun i => (i, ·) <$> f i.succ := by
      generalize List.finRange n = s
      induction s with
      | nil => simp
      | cons x s ih => simp [List.mapM_cons, ih]
    rw [e, ← this]
    simp [Function.comp_def]
theorem mapM_off {M : Type → Type 1} [Monad M] [LawfulMonad M] (p : α → Bool) (f : α → M γ) (d : γ) : ∀ s : List α,
    List.filter (fun x => p x.1) <$> (s.mapM fun i => (i, ·) <$> if p i then f i else pure d) = (s.filter p).mapM fun i => (i, ·) <$> f i
  | [] => by simp
  | x :: s => by
    have := mapM_off p f d s
    cases e : p x <;> simp [List.mapM_cons, e, ← this]
theorem olds_eq : (List.finRange G.n).filter (fun i => decide (i ∈ t.parties)) = t.partyList :=
  (sort_eq_of ((List.pairwise_lt_finRange _).filter _) (by simp)).symm
theorem each_olds {M : Type → Type 1} [Monad M] [LawfulMonad M] (f : Party G → M α) (d : α) (g : Party G → α → γ) :
    (fun v => t.partyList.map fun i => (i, g i (v i))) <$> (each G.n fun i => if i ∈ t.parties then f i else pure d) =
      t.partyList.mapM fun i => (fun o => (i, g i o)) <$> f i := by
  have e : ∀ s : List (Party G), (s.mapM fun i => (fun o => (i, g i o)) <$> f i) =
      List.map (fun x => (x.1, g x.1 x.2)) <$> s.mapM fun i => (i, ·) <$> f i := fun s => by
    induction s with
    | nil => simp
    | cons x s ih => simp [List.mapM_cons, ih]
  have := mapM_off (fun i => decide (i ∈ t.parties)) f d (List.finRange G.n)
  simp only [decide_eq_true_eq] at this
  rw [e, ← olds_eq, ← this, ← each_pairs, Functor.map_map, Functor.map_map]
  congr 1; funext v
  simp [List.filter_map, Function.comp_def]
theorem earliest_eq (n : ℕ) (d : Party G → ℕ) {k : ∀ i, Decidable (d i + 1 < n ∧ ∀ j ∈ t.parties, d i ≤ d j)} :
    earliest n (t.partyList.map fun i => (i, d i)) = t.partyList.filter fun i => @decide _ (k i) := by
  simp [earliest, List.filter_map, Function.comp_def, Task.partyList]
theorem lift_decide (s : List Prop) : (do let a ← s; pure (@decide a (propDecidable a))) = s.map fun a => @decide a (propDecidable a) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (_ :: ·) ih
theorem unbound_eq (i : Party G) : onLow (unbound l h w i) = (do
    let hashes ← (l.task.partners i).mapM fun j => (·.read 0 192) <$>
      gAt "key" (keyAt l.task w i j :: l.sid :: ({ l with party := i }.ends j).map (le 2 ∘ l.task.number))
    pure ((← h.fails l i (((shown l.task w i).take (shows l.task i)).zipIdx.map .swap)) ∨ hashes ≠ h.octets 1 i)) := by
  simp only [unbound, onLow_bind, onLow_mapM, onLow_map, ← fails_eq, ← gAt_eq, bind_pure_comp]
theorem replay_eq : onLow ((fun y => ({ blamed := y } : Finding G)) <$> replay l h w) =
    (each G.n fun i => if i ∈ l.task.parties then h.own l i ((shown l.task w i).take (shows l.task i)) (keyAt l.task w i) else pure ⟨0, 0, 0⟩) >>= fun o =>
      pure { blamed := l.task.partyList.filter fun i => differs h l.task i (o i) + 1 < h.length ∧
        ∀ j ∈ l.task.parties, differs h l.task i (o i) ≤ differs h l.task j (o j) } := by
  simp only [replay, onLow_map, own_eq, ← each_olds l.task _ (⟨0, 0, 0⟩ : PartyState G), onLow_each, onLow_ite, onLow_pure, Functor.map_map, bind_pure_comp]
  congr 1; funext o; rw [earliest_eq]
theorem differs_eq (i : Party G) (o : PartyState G) : differs h t i o = List.findIdx id (do
    let a ← (List.zipWith (fun s y => ¬ Same t i (s.body o) (y.2.1 i)) (replayed (t.plan.party t i) (h.map (·.2.2.2))) h).tail
    pure (@decide a (propDecidable a))) := by
  simp only [lift_decide, differs, List.map_tail, List.map_zipWith]; congr; funext s y; congr
theorem ending_eq (c : Party G → ℕ) :
    h.discloseAndReplay l c = ByteBlame.gather l {} false (fun j => .abort (c j)) >>= fun y => onLow (closing l h y.1) := by
  unfold ByteBlame.RoundLog.discloseAndReplay
  dsimp only
  refine bind_congr fun y => ?_
  obtain ⟨w, _⟩ := y
  rw [closing, onLow_ite]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [onLow_bind, onLow_filterM]
  simp only [unbound_eq]
  refine bind_congr fun names => ?_
  rw [onLow_ite, replay_eq]
  simp only [differs_eq]
  rfl
end MoulinMajority.Counted.Cheaters.Ending
