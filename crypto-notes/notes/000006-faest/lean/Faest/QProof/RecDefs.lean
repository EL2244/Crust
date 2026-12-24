import Faest.QProof.Defs
/-! Interface of the recording theorem. -/
namespace Faest
variable {m d : Nat} {α : Type}

/-- Queries with a flag: `true` marks a free query, whose point is ignored afterwards. -/
abbrev FRO (m : Nat) : Sig := ⟨Query × Bool, fun _ => BitVec m⟩

def QProg.erase (p : QProg (FRO m) m d α) : QProg (RO m) m d α :=
  p.lift fun q : Query × Bool => Prog.ask (S := RO m) q.1

/-- `Q` holds at every leaf reached under `H`, with the log of the classical queries. -/
def QProg.AllLog (H : Fn m) : QProg (RO m) m d α → Cache m → (α → Cache m → Prop) → Prop
  | .pure a, c, Q => Q a c
  | .unif _ k, c, Q => ∀ i, AllLog H (k i) c Q
  | .query q k, c, Q => AllLog H (k (H q)) ((q, H q) :: c) Q
  | .gate _ _ k, c, Q => AllLog H k c Q
  | .measure _ k, c, Q => ∀ r, AllLog H (k r) c Q
  | .qquery _ _ _ k, c, Q => AllLog H k c Q

/-- The same with flags: `c` logs the counted queries, `ign` the points of the free ones. -/
def QProg.AllLogF (H : Fn m) :
    QProg (FRO m) m d α → Cache m → List Query → (α → Cache m → List Query → Prop) → Prop
  | .pure a, c, ign, Q => Q a c ign
  | .unif _ k, c, ign, Q => ∀ i, AllLogF H (k i) c ign Q
  | .query q k, c, ign, Q =>
    if q.2 then AllLogF H (k (H q.1)) c (q.1 :: ign) Q else AllLogF H (k (H q.1)) ((q.1, H q.1) :: c) ign Q
  | .gate _ _ k, c, ign, Q => AllLogF H k c ign Q
  | .measure _ k, c, ign, Q => ∀ r, AllLogF H (k r) c ign Q
  | .qquery _ _ _ k, c, ign, Q => AllLogF H k c ign Q

/-- A monotone property of databases over the oracles `tags`. -/
structure RecP (tags : List Tag) (P : Fn m → Cache m → Prop) (n : Nat) (δ : Tag → Rat) : Prop where
  off : ∀ H H' c, (∀ q : Query, q.tag ∉ tags → H q = H' q) → P H c → P H' c
  mono : ∀ H (c c' : Cache m), (∀ e ∈ c, e.1.tag ∈ tags → e ∈ c') → P H c → P H c'
  nil : ∀ H, ¬ P H []
  step : ∀ H (c : Cache m) (x : Query), x.tag ∈ tags → (c.map (·.1)).Nodup → (∀ e ∈ c, e.1.tag ∈ tags) →
    c.length ≤ n → x ∉ c.map (·.1) → ¬ P H c → avg (fun a => ind (P H ((x, a) :: c))) ≤ δ x.tag

end Faest
