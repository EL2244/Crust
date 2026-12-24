import Refine.PingoHelped.Statement.Whole
import Refine.PingoHelped.Proof.Store
import Pingo.Witness.Proper
/-! # A store that passed the check gives keys -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo

section
variable {k k' : Keyed} (hx : k'.x = k.x) (hi : k'.i = k.i) (h1 : k'.sid = k.sid) (h2 : k'.salt = k.salt) (hs : ∀ H ∈ k'.held, k'.seed H = k.seed H)
theorem bit_up {H G i : ℕ} (e : H &&& G = G) (hG : G.testBit i) : H.testBit i := by
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hG; exact hG.1
include hx hi h1 hs
theorem root_same (G : ℕ) (hG : G.testBit k.i) : k'.root G = k.root G := by
  unfold Keyed.root
  rw [h1, hx, List.flatMap_congr fun H hH => hs H ?_]
  obtain ⟨a, b⟩ := List.mem_filter.1 hH
  rw [Keyed.held, hx, hi]
  exact List.mem_filter.2 ⟨a, bit_up (of_decide_eq_true b) hG⟩
include h2
theorem piece_same (G : ℕ) (hG : G.testBit k.i) : k'.pieceFlow G = k.pieceFlow G ∧ k'.piece G = k.piece G := by
  have : k'.pieceFlow G = k.pieceFlow G := by unfold Keyed.pieceFlow Keyed.flow; rw [root_same hx hi h1 hs G hG, hx, h2]
  exact ⟨this, by unfold Keyed.piece; rw [this, hx]⟩
theorem noise_same (v) (G : ℕ) (hG : G.testBit k.i) : k'.noise v G = k.noise v G := by
  unfold Keyed.noise Keyed.flow; rw [root_same hx hi h1 hs G hG, h2]
/-- Draws and the key check read the held seeds alone. -/
theorem held_only : (k.Ends → k'.Ends) ∧ (k.Good → k'.Good) ∧ ∀ A, k'.kappa A = k.kappa A := by
  have mine : k'.mine = k.mine := by unfold Keyed.mine; rw [hx, hi]
  have groups (s) : k'.groups s = k.groups s := by unfold Keyed.groups; rw [hx, hi]
  have piece := piece_same hx hi h1 h2 hs
  have noise := noise_same hx hi h1 h2 hs
  refine ⟨fun g => ?_, fun g => ?_, fun A => ?_⟩
  · unfold Keyed.Ends
    rw [hx, mine]
    intro s G hG
    rw [(piece G (List.mem_filter.1 hG).2).1]; exact g s G hG
  · unfold Keyed.Good
    simp only [hx, mine, groups]
    refine ⟨fun G hG => ?_, fun e he G hG => ?_⟩
    · rw [(piece G (List.mem_filter.1 hG).2).2]; exact g.1 G hG
    · rw [noise _ G (List.mem_filter.1 hG).2]; exact g.2 e he G hG
  have s : k'.share A = k.share A := by
    unfold Keyed.share
    rw [hx, mine, List.map_congr_left fun G hG => ?_]
    rw [(piece G (List.mem_filter.1 hG).2).2]
  have est (v G) (hG : G.testBit k.i) : k'.estimate v G = k.estimate v G := by
    unfold Keyed.estimate
    rw [noise v G hG, hx, List.map_congr_left fun H hH => ?_]
    rw [(piece H (bit_up (of_decide_eq_true (List.mem_filter.1 hH).2) hG)).2]
  have a : k'.known A = k.known A := by
    unfold Keyed.known
    simp only [hx, groups]
    rw [List.flatMap_congr fun e _ => List.map_congr_left fun G hG => ?_]
    rw [est _ G (List.mem_filter.1 hG).2]
  have r : k'.rest A = k.rest A := by funext j t; unfold Keyed.rest; rw [s, a, hx]
  unfold Keyed.kappa; rw [r, hx]
end

/-- Each row with few signers has a family whose places count from 1. -/
theorem some_family (r : Coin.Row) (h : r.T ≤ 17) : ∃ Γ : Family, Counts Γ.places ∧ r = Γ.row :=
  let Γ := Pingo.Witness.zeroKey (ρ := Coin.rows[0]) (List.getElem_mem _)
  ⟨{ Γ with
      row := r
      places := counting r.T (h.trans_lt (by norm_num [prime]))
      deal := Γ.deal.map fun d => (d.1, d.2.1, fun _ _ => d.2.2 (0 : Fin 5) ∅) }, fun _ => rfl, rfl⟩

theorem then_keys : ThenKeys := fun hw s y k k' set active st ho hx hi h1 h2 hs en gd g5 ad mem => by
  obtain ⟨a, b, c⟩ := held_only hx hi h1 h2 hs
  have bd := bounds_of (online_row ho).1
  obtain ⟨Γ, hπ, hr⟩ := some_family k'.x.row bd.T.2.1
  have hv := st.group.1.plan.2
  rw [← hx] at ad
  rw [← hi] at mem
  obtain ⟨S, j, e1, e2, run⟩ := (stores hw s y k' set active st).2 Γ hπ hr ho ad mem
  obtain ⟨S', e3, hK⟩ := placed_map hv hr ad
  obtain rfl : S = S' := Function.Embedding.ext fun p => Fin.ext (congrFun (List.ofFn_injective (e1.trans e3.symm)) p)
  rw [if_pos (a en)] at run
  obtain ⟨r, e, h⟩ := spec_imp_exists run
  have pass (n) (hn : n < (signerOf k' (Fips204.real.h y.pk 64) S j).turns) (act : Γ.Active n j) :
      (k'.kappa (word ((Γ.actives n).map S))).isOk := by
    have cb := St.can_be hv hr (hr ▸ bd) ad (signerOf k' (Fips204.real.h y.pk 64) S j) rfl (hK _ rfl rfl).2 n hn
    have bit : (word ((Γ.actives n).map S)).testBit k'.i := e2 ▸ (Sto.team_bit S j n).2 act
    obtain ⟨B, hB, eB⟩ := (covers k' hv st.party.2).2 _ cb bit
    rw [show k'.kappa (word ((Γ.actives n).map S)) = k'.kappa B by unfold Keyed.kappa; exact congrArg _ eB, c]
    exact g5 B (hx ▸ hi ▸ hB)
  obtain ⟨z, rfl, -⟩ := (if_pos ⟨b gd, pass⟩).mp h
  exact ⟨z, e⟩

end Refine.PingoHelped
