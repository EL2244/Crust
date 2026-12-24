import RobustTables.ReadsOn.Proof
import RobustTables.MainRequests
namespace RobustTables.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of MainRequests.byRequests
end RobustTables.ReadsOn.Main
