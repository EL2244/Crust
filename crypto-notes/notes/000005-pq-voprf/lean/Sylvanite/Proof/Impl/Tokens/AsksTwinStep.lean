import Sylvanite.Proof.Impl.Tokens.AsksTwinDefs
/-!
Lemmas for one step of the model on related positions and events: time records are `Small` and decode to times, and
the `recent` filter unfolds and stays below 2^64.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Visits.Twin
open Client Impl Impl.Tok Impl.Tok.Cl Tok.Ind

theorem small_of {x d} (h : Rec.readTimes x = some d) : Small x := by
  obtain ⟨rfl, -⟩ | ⟨k, rfl⟩ := (Rec.readTimes_iff ..).1 h
  · exact Nat.zero_le _
  · exact (Rec.length_encTimes k).trans (by norm_num)

theorem toTimes_bytes {x d} (h : Rec.readTimes x = some d) : (Event.bytes x : Ev).toTimes L = .ok (x, d) := by
  have : x.length ≤ maxRecord := (small_of h).trans (by norm_num [maxRecord])
  simp only [Event.toTimes, Event.toBytes, this, if_true, h, Option.elim]

theorem recent_cons (e l t) : recent (e :: l) t = if t - (if e - t ≤ 3600 then e else t) < 86400 then
    (if e - t ≤ 3600 then e else t) :: recent l t else recent l t := by
  simp only [recent, List.map_cons, List.filter_cons, decide_eq_true_eq]

theorem recent_lt {l t} (k : Rec.TimesOk l) (h : t < 2 ^ 64) : ∀ e ∈ recent l t, e < 2 ^ 64 := fun e m => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1
  split
  exacts [k.2 x hx, h]

end Sylvanite.Tok.Visits.Twin
