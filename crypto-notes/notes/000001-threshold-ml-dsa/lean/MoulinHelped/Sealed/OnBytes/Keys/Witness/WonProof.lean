import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresRun
import MoulinHelped.Sealed.OnBytes.Keys.Witness.WonStatement
import MoulinHelped.Sealed.OnBytes.Witness.Wins
/-! # A run on bytes that wins the goal on forgery: proofs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Run (eval_mem)
/-- The goal is met on one path of the game on bytes, and not through a ciphertext with two secrets. -/
def WonOnBytes : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : List (Party G × Bid)) (a : Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  Fits G (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
  ∃ y ∈ (fixed (tableAt g f e 0) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support,
    ¬ RealKem.Twice K T.wire (asRead y.2) ∧ fixed (tableAt g f e 0) ((forged a (RealKem.plain (asRead y.2))).via (T.oracle (fun _ => []) [])) = .pure True
/-- A signature that passes on each message under each key, since the matrix is 0 and H is constant. -/
def blank (key : KeyInfo) : Sig := let r : Row := Class.c32.row
  Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
theorem won : WonOnBytes := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, -, h⟩ := stands_at ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 32 le_rfl
  obtain ⟨_, a, -, -, mem, -⟩ := tb 0
  obtain ⟨bu, ca, st, tw, -⟩ := (h 0).ends
  refine ⟨Tri, site, kem, S.g, f, e, l, ⟨S.key, [], blank S.key⟩, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, tri_fits, _, mem _, tw, ?_⟩
  have no : ¬ Excused (seen (after (tableAt S.g f e 0) l start)) S.key [] := by
    rintro ⟨k, s, ts, sk, -, -, -, sub, big, app⟩
    obtain ⟨j, hj⟩ : s.Nonempty := card_pos.1 (big ▸ (by decide : 0 < 2))
    obtain ⟨i, -, run, o, n, m⟩ := app j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
    cases ((h 0).marks _ _ _ _ _ m).1
  have acc : fixed Chain.table (KeyOnly.accepts hash 55 (S.key.pk 0) [] (blank S.key)) = .pure True := MoulinHelped.Witness.More.accepted_zero S.key _ [] _ fun _ => rfl
  show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
  rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table _ fun z => by exact congrArg PMF.pure (congrFun ok.table z)]
  erw [acc]
  rw [PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, st, no, bu, ca⟩)
theorem support' {G : Setup} (o : (z : Octet G) → Octet.Ans G z) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | x
  · exact OnBytes.octet_support (fun z => o (.inl z)) z
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- The chance of the goal on bytes is above 0, with no credit for a ciphertext with two secrets. -/
theorem won_chance : ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (A : Threshold.Adversary (onBytes T K G) Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
    Fits G (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
    0 < (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
      (fun a g => (forged a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) [])) A := by
  obtain ⟨G, T, K, g, f, e, l, a, ok, sz, fl, ft, y, my, -, w⟩ := won
  refine ⟨G, T, K, fun _ => (fun _ => a) <$> sending T K l, ok, sz, fl, ft, ?_⟩
  rw [Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (support' (tableAt g f e 0)) (MoulinHelped.Witness.walk_of_mem_fixed (tableAt g f e 0) _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [Hop.fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, Hop.fixed_bind] at my ⊢
    obtain ⟨s, ms, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨s, ms, ?_⟩
    dsimp only at my ⊢
    rw [MoulinHelped.Threshold.serve_map', Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · rw [w]; exact (PMF.mem_support_pure_iff ..).2 rfl
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
namespace MoulinHelped.Sealed.OnBytes.Keys
open Classical Finset MoulinMajority Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinHelped.Sessions (holding types)
variable {G : Setup} {W : Wire G}
theorem level_four (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) (bad : ∀ j, w.Corrupt j ↔ j ∈ G.corrupt) (e : Excused w key msg) :
    ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4 := by
  obtain ⟨k, S, ts, s, -, p, p', a, b, c⟩ := e
  have hon (h) (j : Party G) : (model W).Honest w h j ↔ j ∉ G.corrupt := by
    simp [Model.Honest, Log.Party, model, Model.static, bad]
  refine ⟨k, s, Prod.ext p p', ⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩, ⟨rfl, rfl⟩, ?_, fun j m u => c j (mem_sdiff.2 ⟨m, (hon _ j).1 u⟩), by simp⟩
  refine b.ge.trans (card_le_card fun j m => mem_filter.2 ⟨?_, ?_⟩)
  · have := a m; simp [Setup.members] at this; simp [holding, this]
  · by_cases x : j ∈ G.corrupt
    · exact .inr fun u => (hon _ j).1 u x
    · exact .inl (c j (mem_sdiff.2 ⟨m, x⟩))
end MoulinHelped.Sealed.OnBytes.Keys
