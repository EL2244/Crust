import SeedEngine.Statement.Honest
import SeedEngine.Proof.Game.Spread
/-! The view of an honest batch, and what its parties send. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable (p hid) in
/-- The streams that a party reads. -/
def tab (j : G.H) : G.Table := if j ∈ G.corrupt then p.known else hid.mix p.known

variable (p hid) in
/-- The values under a name. -/
def vals (rid : G.Dg) : G.World := ⟨p.hand ((hid.mix p.known).src rid), (hid.mix p.known).side rid⟩

variable (p hid) in
/-- The entry of a party for round `k`. -/
def entryAt (rid : G.Dg) (a : G.Replies) (j : G.H) (k : ℕ) : G.Entry :=
  if k = 1 then p.first j (p.prog.early j (Program.held j ((hid.mix p.known).src rid)))
  else p.entry j k (p.prog.pub (p.prog.before k a))

variable (p hid) in
/-- The message of a target for the round after the view, with the coins `z` of its tree. -/
def msgOf (ν : G.H → G.Dg) (v : G.View) (a : G.Replies) (j : G.H) (z : ℕ → G.K.Λ) : G.Msg :=
  (p.live ν j v).message (tab p hid j) j (entryAt p hid v.rid a j (v.len + 1)) z

variable (p hid) in
/-- The view holds the replies `a` of honest code, and true replies at the places of the link and the check. -/
structure Along (v : G.View) (a : G.Replies) : Prop where
  replies : p.prog.replies v.seen = p.prog.before (v.len + 1) (p.prog.inView a)
  follows : p.Follows ((hid.mix p.known).src v.rid) a v.len
  real : ∀ y, (∀ x, y ≠ .prog x) → p.prog.when y ≠ 0 → p.prog.when y ≤ v.len →
    p.prog.reply v.seen y = actual p.prog (vals p hid v.rid) p.priv v.seen (coinsOf p.prog v.seen y) y

variable (p) in
/-- The sums of the messages for the round after the view. -/
abbrev sums (v : G.View) (a : G.Replies) (o : G.H → G.Sent) : G.Msg := p.gather (p.prog.pub (p.prog.before (v.len + 1) a)) o

variable (p) in
/-- The replies with those of the round after the view. -/
abbrev more (v : G.View) (a : G.Replies) (o : G.H → G.Sent) : G.Replies := fun x =>
  if p.prog.round x = v.len + 1 then sums p v a o (.prog x) else a x

variable (p) in
/-- The private replies of a target. -/
def gotOf (a : G.Replies) (w : G.H) : (x : G.Place) → Option (G.kind (G.sort x)).V := fun x =>
  if p.prog.target x = some w then some (a x) else none

end SeedEngine.Proof.Honest
