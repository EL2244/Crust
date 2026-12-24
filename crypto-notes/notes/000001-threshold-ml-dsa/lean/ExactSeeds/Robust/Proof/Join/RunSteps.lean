import ExactSeeds.Robust.Proof.Join.RunDefs
/-! # The order of acts, branch by branch, for any side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common
open Engine (closes speaks takes)
open Robust.Proof (chalOf challenges_eq)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q τ : Type} {R : Q → Type} {pk : Online.Key} {S : G.Side ρ Q R τ} {m : G.Mem ρ} {i : G.H}
  {n : ℕ} {u : G.Sight} {last : Robust.Answer ρ} {root : G.Dg} {x x' : τ} {y : G.Packet}

/-- The memory after a round that a party has sent. -/
def noted (t : Vec 6 Fq) (m : G.Mem ρ) (i : G.H) (n : ℕ) (u : G.Sight) (y : G.Packet) (keep : Prop) (l : List G.Said) : G.Mem ρ :=
  { m.put u.au i n (if u.Goes t ∧ keep then some u else none) with trail := update m.trail i (l ++ [⟨n, u, y, none⟩]) }
/-- The sent rounds with the entry that has shown. -/
def opened (l : List G.Said) (n : ℕ) (u : G.Sight) (z : G.Shown) : List G.Said :=
  l.map fun w => if w.n = n ∧ w.u.au = u.au ∧ w.u.round + 1 = u.round then { w with entry := some z.1 } else w
/-- The positions of the attempts that the reply closes for an audit. -/
def shut (t : Vec 6 Fq) (r : Request Γ) (u : G.Sight) (e : G.Msg) (v : G.Sight) : List ℕ :=
  (List.range r.attempts.length).filter fun a => u.Ends t ∧ r.Refuses (v.hints t) u.view (u.said t e) a
/-- The memory with their entries. -/
def shutting (t : Vec 6 Fq) (m : G.Mem ρ) (i : G.H) (r : Request Γ) (u : G.Sight) (e : G.Msg) (v : G.Sight) : G.Mem ρ :=
  { m with ended := update m.ended i ((shut t r u e v).map (fun a => (⟨r, u.view ++ [u.said t e], a⟩, v.g, v.seen a)) ++ m.ended i) }

section Speaks
variable (e : S.sends m i u last x = pure (y, x))
include e
theorem speaks_shows (q : u.Reveals pk.2) {z} (e' : S.reveals i u.prev root x = pure (some z, x')) :
    speaks pk S m i n u last root x = pure (.revealed z, noted pk.2 m i n u y True (opened (m.trail i) n u z), x') := by
  simp only [speaks, e, e', pure_bind, if_pos q]
  rfl
theorem speaks_shut (q : u.Reveals pk.2) (e' : S.reveals i u.prev root x = pure (none, x')) :
    speaks pk S m i n u last root x = closes S m i u.au n x' := by
  simp only [speaks, e, e', pure_bind, if_pos q]
theorem speaks_sends (q : ¬ u.Reveals pk.2) : speaks pk S m i n u last root x =
    (fun r => (.sent y r.1, noted pk.2 m i n u y (u.check pk.2 ≠ none → r.1 ≠ none) (m.trail i), r.2)) <$>
      (u.check pk.2).elim (pure (none, x)) (S.commits m i u · x) := by
  simp only [speaks, e, pure_bind, if_neg q]
  rfl
end Speaks

variable {o : (z : G.Hash) → Prog Q R z.Ans} {H : Bytes → Out} {e : G.Msg} {ro : Option G.Dg}
theorem takes_audit {hash ys} (q : u.task = .audit ys) : takes o hash pk S m i n u e ro x =
    o (.chain (u.round + 1) u.g (u.keep pk.2 e)) >>= fun y : G.Dg × G.Coins =>
      let v := u.next pk.2 (u.keep pk.2 e) (fun _ => ([], 0)) y
      if u.Stops pk.2 y.2 then closes S m i u.au n x else
      if v.Reveals pk.2 ∧ ro = none then closes S m i true n x else speaks pk S m i n v .done (ro.getD v.g) x := by
  unfold takes
  simp only [q]
theorem takes_run {r l} (q : u.task = .run r l) {ch} (c : ch = chalOf H pk r (u.view ++ [u.said pk.2 (u.keep pk.2 e)]).head?)
    (f : (u.replies pk.2 (u.keep pk.2 e) ch).foldlM (fun s z => S.rules (.reply i n z) s.2) (.done, x) = pure (last, x')) :
    takes o (fun z => pure (H z)) pk S m i n u e ro x =
    o (.chain (u.round + 1) u.g (u.keep pk.2 e)) >>= fun y : G.Dg × G.Coins =>
      let v := u.next pk.2 (u.keep pk.2 e) ch y
      let m' := shutting pk.2 m i r u (u.keep pk.2 e) v
      if u.Stops pk.2 y.2 then closes S m i u.au n x else
      if v.Reveals pk.2 ∧ ro = none then closes S m i false n x else
      if v.step pk.2 = .stop then pure (.stopped, m'.put false i n none, x') else speaks pk S m' i n v last (ro.getD v.g) x' := by
  subst c
  unfold takes
  simp only [q, challenges_eq pk (H := H) (fun _ => rfl), pure_bind, f]
  rfl
end ExactSeeds.Robust.Join.Proof.Runs
