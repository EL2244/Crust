import MoulinHelped.Witness.Bytes.CtlGateWalk
open MoulinMajority MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G)

def ggImage (r : Report) (A : (Box.Ora.a r.rho).Ans) : Bytes :=
  encode [label "image", pack [(true, 1536)] (ofQ (nth (A.app fun n => (ofQ (nth r.t) n).2)))]
def ggKey (r : Report) (H : Dig) : Bytes := encode [label "key", List.ofFn r.rho, pack [(true, 1536)] (ofQ (nth r.t)), List.ofFn H]
def ggStart (d : Hosts G) (j : Party G) (parts : List Bytes) (r : Report) (roster : Bytes) (xs : List Bytes) :
    Option Bytes → Hosts G
  | none => { d with seen := xs ++ d.seen }
  | some _ => { d with seen := xs ++ d.seen
                       traces := d.traces ++ [{ party := j, parts := parts, r := r, new := roster, makes := false, joins := false }] }

theorem gg_start (j : Party G) (data v K roster seats name T x : Bytes) (d : Hosts G) (r : Report)
    (hp : decodeParts data = some [v, [2], K, roster, seats, name, T, x]) (hr : d.read k (k.host j) roster = some (j, r))
    (h1 : r.committee = roster) (h2 : r.name = name) :
    Approvals.answer k (.inr (.start j data)) d = .ask (.ora (.a r.rho)) fun A => .ask (.fn (.hash (ggImage r A))) fun H₁ =>
      .ask (.fn (.hash (ggKey r H₁))) fun H₂ => if x = List.ofFn H₂ then
        .ask (.start j data) fun y => .ret (y, ggStart d j [v, [2], K, roster, seats, name, T, x] r roster [ggKey r H₁, ggImage r A] y)
      else .ret (none, { d with seen := [ggKey r H₁, ggImage r A] ++ d.seen }) := by
  show starting k j data d = _
  unfold starting
  simp (config := { decide := true }) only [Join.d_bind, gg_get, gg_ret_bind, hp, ite_true, true_or, Approvals.need, gg_pure,
    hr, Option.filter, Option.map, false_and, decide_false, Bool.false_eq_true, if_false]
  unfold Report.keyHash
  simp only [Join.d_bind, Approvals.ora, Approvals.pass, hashed, h1, h2, true_and, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq]
  refine congrArg (Prog.ask _) (funext fun A => congrArg (Prog.ask _) (funext fun H₁ => congrArg (Prog.ask _) (funext fun H₂ => ?_)))
  simp only [gg_ret_bind]
  split_ifs with hx
  · refine congrArg (Prog.ask _) (funext fun y => ?_)
    cases y <;> rfl
  · rfl

variable {L : ℕ} (g : Gt k L)
def ggKeyAt (r : Report) : Bytes :=
  List.ofFn (g (.inr (.inr (.inl (.hash (ggKey r (g (.inr (.inr (.inl (.hash (ggImage r (g (.inr (.inl (.inr (.inr (.a r.rho))))))))))))))))))
theorem gw_start (j : Party G) (data v K roster seats name T x : Bytes) (d : Hosts G) (r : Report)
    (hp : decodeParts data = some [v, [2], K, roster, seats, name, T, x]) (hr : d.read k (k.host j) roster = some (j, r))
    (h1 : r.committee = roster) (h2 : r.name = name) (hx : x = ggKeyAt k g r) {z z' : (game k L).σ} {y : Option Bytes}
    (st : BStep k L g (.start j data) z y z') :
    let A := g (.inr (.inl (.inr (.inr (.a r.rho)))))
    let H₁ := g (.inr (.inr (.inl (.hash (ggImage r A)))))
    Walk k L g (Approvals.answer k (.inr (.start j data)) d) z
      (y, ggStart d j [v, [2], K, roster, seats, name, T, x] r roster [ggKey r H₁, ggImage r A] y) z' := by
  intro A H₁
  rw [gg_start k j data v K roster seats name T x d r hp hr h1 h2]
  refine ⟨_, z, gw_ora k g _ z, _, z, gw_hash k g _ z, _, z, gw_hash k g _ z, ?_⟩
  beta_reduce
  split_ifs with h
  · exact ⟨y, z', st, rfl, rfl⟩
  · exact (h hx).elim
end MoulinHelped.OnBytes.Witness
