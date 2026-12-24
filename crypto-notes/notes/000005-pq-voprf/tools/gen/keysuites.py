#!/usr/bin/env python3
"""Writes lean/Sylvanite/Spec/Lemmas/Math/Protocol/KeySuites.lean for the suites of params/suites.json."""
from put import J, put
o = []
for s in J['suites']:
    n = s['name']; S = f'suite_{n}'; G = f'Privacy.c{n}.Good'
    o.append(f'''set_option maxRecDepth 4000 in
theorem {n}_keyDetermined : {S}.KeyDetermined {G} where
  cert _ h := Privacy.good_{n} (P := {n}) ▸ Math.PkCert.KeyCert.Test.good keyFits_{n} h
  unique _ _ _ hK h g :=
    haveI : Nonempty (Fin {n}.m) := ⟨⟨0, by decide⟩⟩
    Params.key_unique_K1s (P := {n}) hK h g (by
      rw [show Neg.nsq {n}.t = _ from nsq_t{s['d']}]; unfold Params.KeyNoWrap; decide +kernel)
''')
put('\n'.join(o), "Spec/Lemmas/Math/Protocol/KeySuites")
