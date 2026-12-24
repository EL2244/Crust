import Aggregate.Inner.Statement.Errors
/-! # Parameters of the inner proof for unregistered keys

This module fixes the parameters of the
inner proof for unregistered keys in its
three size classes, nu = 6, 8 and 10
(section 5 of
specs/unregistered-keys.md). The
definitions are `any6` for nu = 6, `any8`
for nu = 8 and `any10` for nu = 10. -/

namespace Aggregate.Iop.Inner.Any

/-- The parameters of the inner proof for unregistered keys in one size class: `any6`, `any8` and `any10` serve nu = 6, 8
and 10. The values that the verifier uses are those of section 5 of specs/unregistered-keys.md, among them six nonces
of 17, 21, 13, 16, 13 and 22 bits and KB = 36. The agreements and multiplicities of the two groups and the two levels
serve only the bounds on round errors. -/
def any6 : Pins :=
  ⟨6, 10, 20, 19, 4, 17, 21, 13, 16, 13, 22, 36, 2 ^ 59, 13, 13, ⟨7, 16, 4, 272225⟩, ⟨7, 12, 6, 36041⟩,
    104, 13, 72, 5, [⟨4, 6, 72, 34812, 8⟩, ⟨4, 8, 52, 8499, 13⟩], [16, 12, 13]⟩

@[inherit_doc any6] def any8 : Pins :=
  ⟨8, 10, 25, 19, 4, 17, 21, 13, 16, 13, 22, 36, 2 ^ 59, 14, 13, ⟨7, 18, 4, 1101003⟩, ⟨7, 13, 6, 72086⟩,
    104, 10, 72, 5, [⟨5, 6, 72, 70993, 6⟩, ⟨4, 8, 52, 17195, 10⟩], [18, 14, 14]⟩

@[inherit_doc any6] def any10 : Pins :=
  ⟨10, 10, 34, 17, 5, 17, 21, 13, 16, 13, 22, 36, 2 ^ 59, 15, 14, ⟨7, 20, 4, 4543828⟩, ⟨7, 15, 6, 294908⟩,
    104, 6, 72, 4, [⟨5, 7, 64, 432509, 3⟩, ⟨5, 10, 44, 76440, 3⟩], [23, 17, 17]⟩

end Aggregate.Iop.Inner.Any
