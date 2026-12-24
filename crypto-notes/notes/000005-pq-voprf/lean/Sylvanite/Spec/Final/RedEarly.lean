import Sylvanite.Spec.Final.Simulator
/-! Keys that are generated before the game starts and announced when they are asked for. -/
namespace Sylvanite.Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak)

/-- The result of KeyGen. -/
abbrev Minted := Leak × Option (S.SK × Bytes)

/-- KeyGen on a fresh seed. -/
noncomputable def make : Comp Q R S.Minted := Comp.coin S.seed >>= S.keyGen

/-- `u` keys from independent seeds. -/
noncomputable def keys : ℕ → Comp Q R (List S.Minted)
  | 0 => pure []
  | n + 1 => do let ks ← keys n; let k ← S.make; pure (ks ++ [k])

/-- The servers, except that key number `n` is `ks n` if that is given. -/
noncomputable def preset (ks : ℕ → Option S.Minted) :
    ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers)
  | .key src, s => do
    let (seed, s') ← S.newSeed src s
    let some seed := seed | pure (([], none), { s' with keys := s'.keys ++ [none] })
    let (l, k) ← (ks s.keys.length).elim (S.keyGen seed) pure
    pure (([l], k.map fun k => (k.2, S.ref k.1)), { s' with keys := s'.keys ++ [k] })
  | q, s => S.servers q s

end Sylvanite.Final.Scheme
