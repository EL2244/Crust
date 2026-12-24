import Common.OracleGames.Proof.AlikeLaw
import Rime.Mldsa87.Proof.Identity.Std
import Rime.Mldsa87.Witness.IdentityStatement
open Common.Hop Rime.Mldsa87.Identity
noncomputable section
namespace Rime.Mldsa87.Witness.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool.Hyb
open Rime.Identity (unformat scheme hedged GivesUp strip)
open scoped ENNReal
theorem formats : Formats := fun _ M h => unformat_format M h
theorem winnable : Winnable := by
  unfold Winnable
  rw [hedged_val]
  have e (x : Key) : val (Identity.asked (opened.gen x).2) (fun a => beats (opened.gen x).1 (out (L := opened) () a))
      (pure (some (([], []), ()))) [] = 1 := by
    rw [val_pure]; unfold beats; simp [out, unformat_format _ (show ([] : Bytes).length < 256 by decide)]
  simp only [_root_.Rime.Tool.Hyb.avg_const]
  rw [e 0]; rfl
theorem meets : Meets := ⟨fun x ctx M _ => by simp [opened], fun _ _ _ _ _ _ => rfl⟩
theorem avg_zero : avg (unif Key) (fun r => if r = 0 then 1 else 0) = 1 / 2 ^ 256 := by
  unfold avg
  rw [tsum_eq_single 0 fun r h => by simp [h]]
  show (unif Key) 0 * (if (0 : Key) = 0 then 1 else 0) = _
  rw [if_pos rfl, mul_one, PMF.uniformOfFintype_apply]
  simp [Fintype.card_fin]
  norm_num
theorem control : Control := by
  refine ⟨fun x ctx M _ => by simp [leaky], fun vk => ⟨⟨by decide, fun _ => trivial⟩, fun s y e => ?_, le_rfl, fun _ => trivial⟩, ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact show 0 < 256 by decide
  · rw [euf_val]
    have e (x : Key) : val (fun c l => .pure (Identity.given (leaky.gen x).2 c l)) (won (leaky.gen x).1) (namer (leaky.gen x).1) [] = 1 := by
      show val _ _ (Prog.ask _ fun s => .ret _) [] = 1
      rw [_root_.Rime.Tool.Hyb.val_ask, avg_pure, _root_.Rime.Tool.Hyb.val_ret]
      simp [Identity.given, won, leaky, indB]
    simp only [e, _root_.Rime.Tool.Hyb.avg_const, ENNReal.toReal_one]
  · rw [hedged_val]
    have e (x : Key) : val (Identity.asked (leaky.gen x).2) (fun a => beats (leaky.gen x).1 (out (L := leaky) none a)) (namer (leaky.gen x).1) [] ≤ 1 / 2 ^ 256 := by
      show val _ _ (Prog.ask _ fun s => .ret _) [] ≤ _
      rw [_root_.Rime.Tool.Hyb.val_ask, asked_avg _ _ _ (by decide), ← avg_zero]
      refine avg_mono _ fun r => ?_
      rw [_root_.Rime.Tool.Hyb.val_ret]
      by_cases h : r = 0
      · simp only [h, if_true]; unfold beats; split_ifs <;> simp
      · simp only [leaky, h, if_false, Option.map_some, out, Option.elim]
        unfold beats; simp
    refine (ENNReal.toReal_mono (by simp) ((avg_mono _ e).trans (_root_.Rime.Tool.Hyb.avg_const _ _).le)).trans ?_
    simp
theorem named : Named := fun G T j gid f h => by
  have a := (h fun _ => none).calls_iff (o := fun c => decide (c ≠ Call.away j (.ack gid 0))) 0
  have l : Law.Calls (fun c => decide (c ≠ Call.away (T := T) j (.ack gid 0)))
      ((fun _ => f) <$> call (Call.away (T := T) j (.ack gid 0)) : Prog (Call T) Call.Reply (Forgery G)) 0 :=
    ⟨by simp, fun _ => trivial⟩
  have r := (a.1 l) (fun _ => 1) (by simp [PMF.support_uniformOfFintype])
  have ne : (fun _ : Fin 32 => (1 : Fin 256)) ≠ 0 := fun e => by simpa using congrFun e 0
  change Law.Calls _ (Prog.ask (Call.away j (.ack gid fun _ => 1)) _) 0 at r
  have r1 := r.1
  simp [ne] at r1
theorem claims : Claims := ⟨formats, winnable, meets, control, named⟩
end Rime.Mldsa87.Witness.Identity
