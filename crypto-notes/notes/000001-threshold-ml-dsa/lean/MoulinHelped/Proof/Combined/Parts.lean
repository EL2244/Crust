import MoulinHelped.Proof.Combined.CountLow
import MoulinHelped.Proof.Combined.Levels
import MoulinHelped.Proof.Combined.Low
import MoulinHelped.Proof.Combined.Print
import MoulinHelped.Proof.Combined.SplitAll
import MoulinHelped.Proof.Combined.Union
namespace MoulinHelped.OnBytes
theorem lasts : Lasts := fun _ => ⟨drawless_lost, drawless_told, fun level g o s => lost_split g o s level,
  fun level g o s => told_split g o s level⟩
theorem claims_of (met : Met) (watched : Watched) (names : LowNames) (finds : LowFinds) : Claims :=
  ⟨fun level => held_of (fun _ => small_tested) met split counted union probeLow watched
    (low_all (fun _ => small_tested) union lasts lowKeys names finds level), printed, front_of met⟩
end MoulinHelped.OnBytes
