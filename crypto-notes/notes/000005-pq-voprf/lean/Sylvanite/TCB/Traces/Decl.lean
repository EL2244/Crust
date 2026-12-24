import Meta.Decl
import Sylvanite.TCB.Traces.Core
/-! Call depth and the declassified values of the entry points of the core. -/
open sylvanite_core
set_option maxHeartbeats 0
set_option maxRecDepth 100000
declass 8 keygen.generate keygen.validate keygen.shorten keygen.load_short server.load_sk server.load_ek server.put_ek
  server.blind_evaluate server.evaluate client.blind client.finalize params_ctx.Ctx.new suites.suite
  server_check.verify api.derive_seed api.PublicKey.validate_any api.PublicKey.validate api.PublicKey.shorten
  api.PublicKey.from_short api.PublicKey.blind api.PublicKey.finalize api.PublicKey.finalize_one api.Session.erase
  api.Server.generate api.Server.from_seed api.Server.from_seed_expecting api.Server.load api.Server.public_key
  api.Server.to_bytes api.Server.check_public_key api.Server.blind_evaluate api.Server.evaluate
  api.Server.evaluation_key api.Evaluator.load api.Evaluator.evaluate api.Evaluator.verify
