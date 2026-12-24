import Meta.Decl
import Sylvanite.TCB.Traces.Decl
import Sylvanite.Spec.Traced.Passwords
import Sylvanite.Spec.Traced.TokensOprf
import Sylvanite.Spec.Traced.Bridge
/-! Call depth and the declassified values of the entry points of the applications. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
open sylvanite_pw
declass 32 harden.serve harden.enrol harden.rekey harden.verify harden.enrolled harden.verified
end
section
open sylvanite_tokens
declass 8 mac.mac mac.check origin.offer origin.check machine.start machine.step issuer.plan issuer.reply
  spent.insert spent.load_log auth.read_credential mirror.first mirror.next
declass 64 serve.answer serve.admit engine.new engine.begin engine.resume engine.inner
end
section
open sylvanite_bridge
declass 64 ops.free ops.shape ops.validate ops.blind ops.finalize ops.generate ops.server ops.blind_evaluate
  ops.evaluator ops.evaluate
end
