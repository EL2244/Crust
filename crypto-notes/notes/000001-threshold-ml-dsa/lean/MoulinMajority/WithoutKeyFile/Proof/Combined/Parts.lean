import MoulinMajority.WithoutKeyFile.Proof.Combined.CountLow
import MoulinMajority.WithoutKeyFile.Proof.Combined.Levels
import MoulinMajority.WithoutKeyFile.Proof.Combined.Low
import MoulinMajority.WithoutKeyFile.Proof.Combined.Print
import MoulinMajority.WithoutKeyFile.Proof.Combined.SplitAll
import MoulinMajority.WithoutKeyFile.Proof.Combined.Union
namespace MoulinMajority.WithoutKeyFile.OnBytes
theorem lasts : Lasts := fun _ => ⟨drawless_lost, drawless_told, fun level g o s => lost_split g o s level,
  fun level g o s => told_split g o s level⟩
theorem claims_of (met : Met) (watched : Watched) (names : LowNames) (finds : LowFinds) : Claims :=
  ⟨fun level => held_of (fun _ => small_tested) met split counted union probeLow watched
    (low_all (fun _ => small_tested) union lasts lowKeys names finds level), printed, front_of met⟩
end MoulinMajority.WithoutKeyFile.OnBytes
