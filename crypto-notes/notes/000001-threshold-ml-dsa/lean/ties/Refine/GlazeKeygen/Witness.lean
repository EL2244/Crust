import Refine.GlazeKeygen.Witness.Started
import Refine.GlazeKeygen.Witness.Keyed
/-! # Witnesses and controls -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take done need orElse within num run_bind run_need run_take run_pure run_map run_done run_within)
open Refine.Pingo.Witness (Eats)
open List (replicate)

theorem eaten {β δ : Type} {p : P β} {f : β → P δ} {m v} (h : Eats p m v) (s : Bytes) : ((p >>= f) (m ++ s)).run = (f v s).run := by
  rw [run_bind, h]; rfl
theorem stops {β : Type} {c : Prop} {e} (h : ¬ c) (f : Unit → P β) (s : Bytes) : ((need c e >>= f) s).run = some (.error e) := by
  rw [run_bind, run_need, if_neg h]; rfl
theorem passes_on {β δ : Type} {p : P β} {e s} (h : (p s).run = some (.error e)) (f : β → P δ) : ((p >>= f) s).run = some (.error e) := by
  rw [run_bind, h]; rfl
theorem maps_on {β δ : Type} {p : P β} {e s} (h : (p s).run = some (.error e)) (f : β → δ) : ((f <$> p) s).run = some (.error e) := by
  rw [run_map, h]; rfl
theorem ended {β : Type} (f : Unit → P β) : ((done >>= f) []).run = (f () []).run := by rw [run_bind, run_done, if_pos rfl]; rfl
theorem bites : Bites := by
  intro C r a b la
  refine ⟨fun hr ne => ?_, fun hr lb ne => ?_, fun hr eq lb ne => ?_, fun hr pos lb ne => ?_⟩
  · have l : (r.list (a ++ b)).run = some (.error .Refused) := (eaten (Eats.take la) b).trans (stops ne ..)
    rw [Run.reply, if_pos (by omega)]
    refine maps_on ?_ _
    rcases hr with hr | hr
    · rw [if_pos hr]; exact passes_on l _
    · rw [if_neg (by omega), if_neg (by omega)]; exact passes_on l _
  · rw [Run.reply, if_pos (by omega), if_neg (by omega), if_pos hr]
    refine maps_on ((eaten (Eats.take la) b).trans ?_) _
    rw [← List.append_nil b]
    exact (eaten (Eats.take lb) []).trans ((ended _).trans (stops (fun h => ne h.2) ..))
  · rw [Run.reply, if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have l : Eats r.list a a := (Eats.take la).bind1 ((Eats.need eq).bind0 (.pure _))
    refine maps_on ((eaten l b).trans ?_) _
    rw [← List.append_nil b]
    exact (eaten (Eats.take lb) []).trans ((ended _).trans (stops ne ..))
  · rw [Run.reply, if_neg (by omega)]
    refine maps_on (passes_on (passes_on ?_ _) _) _
    obtain ⟨n, en⟩ : ∃ n, r.s.c.N = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
    rw [en, List.range_succ_eq_map, List.mapM_cons]
    refine passes_on ?_ _
    rw [← List.take_append_drop r.s.opening b]
    exact (eaten (Eats.take (List.length_take_of_le lb)) _).trans (stops ne ..)

end Refine.GlazeKeygen
