import Freshet.Dealing.Statement.Opened
import Freshet.Dealing.Joint
import Freshet.Proof.Tools.Named
import Freshet.Proof.Views.Made
/-! # The joined bound, paid for opened sessions: the proofs

At a request in a session, the reduction to the views names keys of this session alone. The layers for leaves and for unnumbered tables send requests in the
session of the move that they serve. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Count

variable {G : Setting} {α : Type} {B : Finset ℕ}
/-- The numbers of the keys of a session. -/
def keysOf (κ : Fin G.U) : Finset ℕ := univ.image fun k : Fin G.K => G.offset κ + k.val
theorem keysOf_card (κ : Fin G.U) : #(keysOf κ) ≤ G.K := card_image_le.trans (by simp)

/-! ## Steps that name no key -/
theorem liftV_s (m : VMove G) (h : m.keyName = none := by rfl) : Moves (stray Views.Move.keyName B) (liftV m) 0 :=
  (liftV_le m).mono (by simp [stray_none h])
theorem getL_s : Moves (stray Views.Move.keyName B) (getL : SM G (LState G)) 0 := Moves.map (Moves.get _)
theorem modifyL_s (f : LState G → LState G) : Moves (stray Views.Move.keyName B) (modifyL f) 0 := Moves.modify ..
theorem draw_s (p : PMF α) : Moves (stray Views.Move.keyName B) (draw p : SM G α) 0 := Moves.sample ..
theorem ownRead_s (z : Point G) : Moves (stray Views.Move.keyName B) (ownRead z) 0 := Moves.fn fun sm => by
  simp only [ownRead]; split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
theorem ownWrite_s (z : Point G) (v : z.Ans) : Moves (stray Views.Move.keyName B) (ownWrite z v) 0 := modifyL_s _
theorem hidV_s (i : HidIdx G) : Moves (stray Views.Move.keyName B) (hidV i) 0 := draw_s _
theorem ask_s (z : Point G) : Moves (stray Views.Move.keyName B) (ask z) 0 := by
  cases z
  case h x => exact liftV_s (.hash x)
  case g z => exact liftV_s (.oracle z)
  case coins => exact Moves.bind0 getL_s fun _ => Moves.pure ..
  all_goals exact ownRead_s _
theorem runO_s (p : O G α) : Moves (stray Views.Move.keyName B) (runO p) 0 :=
  ⟨fun sm => Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (fun z s => (ask_s z).out s) (Prog.Calls.none p 0) sm⟩
theorem syncV_s (κ : Fin G.U) : Moves (stray Views.Move.keyName B) (syncV κ) 0 := modifyL_s _
theorem ensureRowsV_s (κ : Fin G.U) (i : Party G) : Moves (stray Views.Move.keyName B) (ensureRowsV κ i) 0 := by
  unfold ensureRowsV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureAllRowsV_s (κ : Fin G.U) : Moves (stray Views.Move.keyName B) (ensureAllRowsV κ) 0 := by
  unfold ensureAllRowsV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureRowsV_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureLotV_s (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : Moves (stray Views.Move.keyName B) (ensureLotV κ A i a) 0 := by
  unfold ensureLotV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureMasterV_s (κ : Fin G.U) (A : Mat) (i : Party G) : Moves (stray Views.Move.keyName B) (ensureMasterV κ A i) 0 := by
  unfold ensureMasterV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureLotV_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem drawHoldingV_s  : Moves (stray Views.Move.keyName B) (drawHoldingV : SM G (Holding G)) 0 := by
  unfold drawHoldingV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem drawSentV_s (κ : Fin G.U) (l : Party G) : Moves (stray Views.Move.keyName B) (drawSentV κ l) 0 := by
  unfold drawSentV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact drawHoldingV_s
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem showSpareV_s (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G) (acc : Party G → Lot G → Option (Pair × Op × Op)) : Moves (stray Views.Move.keyName B) (showSpareV κ a i b acc) 0 := by
  unfold showSpareV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureLotV_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem markTarget_s (κ : Fin G.U) (e : Party G × Lot G) : Moves (stray Views.Move.keyName B) (markTarget κ e) 0 := by
  unfold markTarget
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensurePlacesV_s (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : Moves (stray Views.Move.keyName B) (ensurePlacesV κ a π w) 0 := by
  unfold ensurePlacesV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureLotV_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem nonceOne_s (κ : Fin G.U) (π : Plan G) (v : Fin G.V) (x : Pad G.b × (G.C → Share G)) : Moves (stray Views.Move.keyName B) (nonceOne κ π v x) 0 := by
  unfold nonceOne
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact markTarget_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem nonceKey_s (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : Moves (stray Views.Move.keyName B) (nonceKey κ π k) 0 := by
  unfold nonceKey
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | exact nonceOne_s ..
    | exact liftV_s (.table ..)
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem runAct_s (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (x : Ask G) : Moves (stray Views.Move.keyName B) (runAct a κ l x) 0 := by
  unfold runAct
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact syncV_s ..
    | with_reducible exact runO_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureDealtV_s (κ : Fin G.U) (v : Fin G.V) : Moves (stray Views.Move.keyName B) (ensureDealtV κ v) 0 := by
  unfold ensureDealtV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | exact liftV_s (.deal ..)
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureSessionV_s (κ : Fin G.U) : Moves (stray Views.Move.keyName B) (ensureSessionV κ) 0 := by
  unfold ensureSessionV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureAllRowsV_s ..
    | with_reducible exact ensureDealtV_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem afterTable_s (κ : Fin G.U) (l : Party G) (ex : Bytes) : Moves (stray Views.Move.keyName B) (afterTable κ l ex) 0 := by
  unfold afterTable
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | exact liftV_s (.entry ..)
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem simNotarize_s (κ : Fin G.U) (l : Party G) (v : Fin G.V) (M : Bytes) : Moves (stray Views.Move.keyName B) (simNotarize κ l v M) 0 := by
  unfold simNotarize
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureSessionV_s ..
    | with_reducible exact syncV_s ..
    | exact liftV_s (.notarize ..)
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only

/-! ## Steps that name keys of their session -/
section
variable {κ : Fin G.U} (hB : keysOf κ ⊆ B)
include hB
theorem key_s (k : Fin G.K) (r : ZMod 512) (o : Vec 6 Fq) :
    Moves (stray Views.Move.keyName B) (liftV (G := G) (.key (G.offset κ + k) r o)) 0 :=
  Moves.lift (Prog.Calls.call_zero (stray_mem (name := Views.Move.keyName) (i := G.offset κ + k) rfl (hB (mem_image_of_mem _ (mem_univ k)))) 0)
theorem keyOne_s (a : Rho × Mat) (π : Plan G) (k : Fin G.K) : Moves (stray Views.Move.keyName B) (keyOne a κ π k) 0 := by
  unfold keyOne
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact markTarget_s ..
    | with_reducible exact ensurePlacesV_s ..
    | exact key_s hB ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureKeyed_s (a : Rho × Mat) : Moves (stray Views.Move.keyName B) (ensureKeyed a κ) 0 := by
  unfold ensureKeyed
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact keyOne_s hB ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem ensureTabled_s (a : Rho × Mat) : Moves (stray Views.Move.keyName B) (ensureTabled a κ) 0 := by
  unfold ensureTabled
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureKeyed_s hB ..
    | with_reducible exact nonceKey_s ..
    | with_reducible exact ensurePlacesV_s ..
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem simFinalize_s (a : Rho × Mat) (l : Party G) (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G))
    (chks : Party G → Fin 32 → Fin 256) : Moves (stray Views.Move.keyName B) (simFinalize a κ l v M φ listed chks) 0 := by
  unfold simFinalize
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
    | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
    | with_reducible exact hidV_s _ | with_reducible exact ask_s _
    | with_reducible exact ensureSessionV_s ..
    | with_reducible exact syncV_s ..
    | with_reducible exact ensureTabled_s hB ..
    | exact liftV_s (.finalize ..)
    | with_reducible exact Moves.digest (k := 0) (fun x => ask_s (.h x)) _ _
    | with_reducible exact Moves.challengeOf (k := 0) (fun x => ask_s (.h x)) _ _
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
    | intro _ | split | dsimp only
theorem simAct_s (a : Rho × Mat) (l : Party G) (x : Ask G) : Moves (stray Views.Move.keyName B) (simAct a κ l x) 0 := by
  cases x
  case notarize v M => exact simNotarize_s κ l v M
  case finalize v M φ listed chks => exact simFinalize_s hB a l v M φ listed chks
  all_goals
    unfold simAct; dsimp only
    repeat' first
      | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.modify ..
      | with_reducible exact getL_s | with_reducible exact modifyL_s _ | with_reducible exact draw_s _ | with_reducible exact ownWrite_s ..
      | with_reducible exact hidV_s _ | with_reducible exact ask_s _
      | with_reducible exact ensureSessionV_s ..
      | with_reducible exact ensureKeyed_s hB ..
      | with_reducible exact ensureTabled_s hB ..
      | with_reducible exact drawSentV_s ..
      | with_reducible exact showSpareV_s ..
      | with_reducible exact ensureMasterV_s ..
      | with_reducible exact runAct_s ..
      | with_reducible exact afterTable_s ..
      | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
      | with_reducible apply Moves.foldlM | with_reducible apply Moves.ite | with_reducible apply Moves.dite
      | intro _ | split | dsimp only
end
theorem simHost_s (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (sm : Sim G) :
    (simHost a sk x sm).Calls (stray Views.Move.keyName (x.session.toFinset.biUnion keysOf)) 0 := by
  cases x with
  | call z =>
    simp only [simHost]
    split
    · exact Prog.Calls.pure _ _
    · exact Prog.Calls.ite ((ask_s _).out sm).map (Prog.Calls.pure _ _)
    · exact ((ask_s _).out sm).map
  | submit κ i sub => exact Prog.Calls.pure _ _
  | ask κ l x => exact Prog.Calls.ite (Prog.Calls.pure _ _) ((simAct_s (by simp [Move.session]) a l x).out sm)
  | sign i m => exact Prog.Calls.ite (hashes_none (fun _ => stray_none rfl) _).map (Prog.Calls.pure _ _)
theorem naming_s (x : VMove G) (names : Bytes → ℕ) : (naming x names).Calls (stray Views.Move.keyName x.keyName.toFinset) 0 := by
  have none : ∀ {B : Finset ℕ} (m : VMove G), m.keyName = none → (vcall m).Calls (stray Views.Move.keyName B) 0 := fun m h =>
    Prog.Calls.call_zero (stray_none h) 0
  cases x
  case oracle z => cases z <;> exact (none _ rfl).map
  case entry i j extra ents =>
    exact Prog.Calls.ite (calls0_bind (none _ rfl) fun _ => Prog.Calls.ite (none _ rfl).map.map (Prog.Calls.pure _ _)) (Prog.Calls.pure _ _)
  case key κ r o => exact (Prog.Calls.call_zero (stray_mem (name := Views.Move.keyName) (i := κ) rfl (by simp [Views.Move.keyName])) 0).map
  all_goals exact (none _ rfl).map

/-- **The reduction to the views names at most `K` keys for each opened session.** -/
theorem toViews_names (𝒜 : Adversary G) {m : ℕ} (h : ∀ i, NamesAtMost Move.session m (𝒜 i) ∅) (a : Rho × Mat) :
    NamesAtMost Views.Move.keyName (G.K * m) (toViews 𝒜 a) ∅ := by
  refine (NamesAtMost.serve_same naming_s ?_ _).map _
  refine NamesAtMost.after (calls0_each fun _ => hashes_none (fun _ => stray_none rfl) _) fun k => ?_
  exact NamesAtMost.andThen (fun _ => Prog.Calls.pure _ _) _ (Nat.zero_le _)
    (NamesAtMost.serve keysOf keysOf_card (simHost_s a _) (h _) _)
theorem toViews_entries (𝒜 : Adversary G) {qh qm : ℕ} (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh)
    (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) (a : Rho × Mat) : (toViews 𝒜 a).Calls Views.Move.isEntry (G.K * qm) := by
  refine behind_le (o' := Views.Move.isEntry) (fun _ e => e) (fun _ _ e => e) (fun _ _ _ _ _ => le_rfl)
    ((playing_off (eG := 0) (eV := 0) (eE := 1) ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ 𝒜 h1 h2 a).mono (le_of_eq (by ring)))
  rotate_right
  · cases m <;> simp [Views.Move.isEntry, isEntry, loud]
  all_goals intros; simp [Views.Move.isEntry]

theorem unforgeableOpened : UnforgeableOpened := by
  intro G w hG hw W eS μ e δ hfit he hnear hδ 𝒜 m qh qm hm h1 h2
  refine (Joint.simulates G hG 𝒜 qh qm h1 h2).trans ?_
  unfold boundOpened perKeyLate Setting.coreCalls
  rw [add_right_comm, add_assoc (forged 𝒜 + _)]
  obtain ⟨cH, cG, cV⟩ := counts G w hw 𝒜 qh qm h1 h2
  obtain ⟨r, calls⟩ := Views.reducesMade G.views _ _ _ _ _ hG.2.1 (toViews_names 𝒜 hm) cG cV (toViews_entries 𝒜 h1 h2)
  refine add_le_add le_rfl (r.trans (add_le_add ?_ (le_of_eq (congrArg _ ?_))))
  · exact sum_le_sum fun n _ => Core.Late.bound_core _ W eS μ e δ hfit he hnear hδ _ _ (calls _ cH n)
  · show qh + (G.K + 2) * qm + (2 * G.N + 8) * qm + G.K * qm = _
    ring
theorem openedCalls : OpenedCalls := by
  intro G w hw W 𝒜 qh qm h1 h2 n a t
  obtain ⟨cH, -, cV⟩ := counts G w hw 𝒜 qh qm h1 h2
  exact Core.Late.calls_core _ W _ _ (Views.toNth_calls n _ _ _ cH cV) a t
theorem opensMet : OpensMet := fun G 𝒜 i => ⟨by simpa using NamesAtMost.all (name := Move.session) (𝒜 i) ∅,
  fun qm h => NamesAtMost.of_calls (fun x e => by cases x <;> simp_all [Move.isHash, Move.session]) _ _ h (by simp)⟩

/-! ## The layers above -/
theorem toBase_names (𝒜 : Showing.Adversary G) {m : ℕ} (h : ∀ i, NamesAtMost Showing.Move.session m (𝒜 i) ∅) (i) :
    NamesAtMost Move.session m (Showing.toBase 𝒜 i) ∅ := by
  refine (NamesAtMost.serve_same (fun x n => ((Showing.moves_plays x).out n).mono ?_) (h i) _).map _
  cases x <;> simp [stray, Showing.Move.session, Move.session]
theorem toNumbered_names (𝒜 : Showing.Adversary G) {m : ℕ} (h : ∀ i, NamesAtMost Showing.Move.session m (𝒜 i) ∅) (i) :
    NamesAtMost Showing.Move.session m (Unnumbered.toNumbered 𝒜 i) ∅ := by
  refine (NamesAtMost.serve_same (fun x nt => ?_) (h i) _).map _
  have same : ∀ x : Showing.Move G, (call x : Unnumbered.Lower G _).Calls (stray Showing.Move.session x.session.toFinset) 0 :=
    fun x => Prog.Calls.call_zero (by simp [stray]) 0
  rcases x with (z | _ | ⟨κ, l, y⟩ | _) | _ | _ | _ | _ <;> try exact (same _).map
  · rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact (same _).map
    cases z <;> exact (Prog.Calls.call_zero (stray_none rfl) 0).map
  · refine calls0_bind (same _) fun r => Prog.Calls.ite (Prog.Calls.map ?_) (Prog.Calls.pure _ _)
    exact Unnumbered.after_calls (k := 0) κ l y nt fun _ => Prog.Calls.call_zero (stray_none rfl) 0
theorem Unnumbered.unforgeableOpened : Unnumbered.UnforgeableOpened := by
  intro G w hG hw W eS μ e δ hW he hI hδ 𝒜 m qh qm hm hh hq
  obtain ⟨a1, a2, a3⟩ := Unnumbered.reduces G 𝒜 qh qm hh hq
  obtain ⟨b1, b2, b3⟩ := Showing.reduces G hG.1 _ _ qm a2 a3
  have := Dealing.unforgeableOpened G w hG hw W eS μ e δ hW he hI hδ _ m _ qm (toBase_names _ (toNumbered_names 𝒜 hm)) b2 b3
  have := a1 Ending.Forged
  have := b1 Ending.Forged
  unfold Unnumbered.added
  linarith
end Freshet.Dealing
