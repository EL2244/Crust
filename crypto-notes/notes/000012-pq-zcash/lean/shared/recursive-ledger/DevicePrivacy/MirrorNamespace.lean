import Lean
/-! The same statements over another proof device. mirror makes every imported LedgerRules declaration also readable under the second namespace (an alias, no constant). -/
-- declares the root of the second namespace
namespace DevicePrivacy
end DevicePrivacy
open Lean Elab Command in
elab "mirror" : command => modifyEnv fun env => Id.run do
  let mut e := env
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`LedgerRules).isPrefixOf m then for c in d.constNames do
      if (`LedgerRules).isPrefixOf c && !c.isInternal && (getAliases e (`DevicePrivacy ++ c) false).isEmpty then
        e := (addAlias e (`DevicePrivacy ++ c) c).registerNamespace (`DevicePrivacy ++ c.getPrefix)
  return e
