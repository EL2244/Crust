import Gyre.Party.Statement.Wire
/-! # The stored form of a share

A party stores the fields of a share and then their digest, under a kind that no message uses. This digest reads secrets and is never sent, so the
games do not compute it: they keep the share itself. The oracles are any functions here, so no claim bounds the chance that damaged bytes pass the
test, and an older whole form of the same share always passes it. -/
namespace Gyre.Party
/-- The bytes that a party stores for a share. -/
def Share.stored (O : Oracles) (s : Share) : Common.Bytes := s.bytes ++ O.digest 26 s.bytes
end Gyre.Party
