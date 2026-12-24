import LedgerRules.SessionHistories
/-! A toy chain with ideal checks: the hypotheses are met; sweep counts the runs that end inexact. -/
namespace LedgerRules.ReadSession.Toy
/-- body = (inputs, change); evidence = block id -/
abbrev Bd := List Nat × List Nat
structure Ch where (rc : List (Nat × Nat)) (bd : List (Nat × Bd)) (id : Nat → Nat)
def lf (c : Ch) (b : Nat) := (c.rc ++ c.bd.flatMap fun y => y.2.2.map (·, y.1)).filter (·.2 < b)
def inF (c : Ch) (b n e : Nat) := c.bd.any fun y => y.1 < b ∧ n ∈ y.2.1 ∧ y.1 / 3 = e
def env (c : Ch) (b : Nat) (beta : Bool) (mu : Mu) (weakOwn := false) (fk := 0) : Env Nat Bd Nat where
  E := 3; b := b; fork := fk; out e := (e + 1) * 3 + 2 ≤ b; chg := (·.2); beta := beta; mu := mu
  ok | .found n t x => (n, t) ∈ c.rc ∧ t < b ∧ x = c.id t | .cred n t x => (n, t) ∈ lf c b ∧ x = c.id t
     | .own n t y x => (t, y) ∈ c.bd ∧ t < b ∧ (weakOwn = true ∨ n ∈ y.1) ∧ x = c.id t
     | .row n e _ => (e + 1) * 3 + 2 ≤ b ∧ inF c b n e = false | .mem n e _ => (e + 1) * 3 + 2 ≤ b ∧ inF c b n e = true | _ => false
def tru (c : Ch) (b : Nat) (hide : List Nat := []) : Need Nat → List (Fact Nat Bd Nat)
  | .disc lo e => (c.rc.filter fun y => lo ≤ y.2 ∧ y.2 / 3 = e ∧ y.2 < b ∧ y.1 ∉ hide).map fun y => .found y.1 y.2 (c.id y.2)
  | .spend n e => (c.bd.filter fun y => y.1 < b ∧ n ∈ y.2.1 ∧ y.1 / 3 = e).map fun y => .own n y.1 y.2 (c.id y.1)
  | .leaf n t => if (n, t) ∈ lf c b then [.cred n t (c.id t)] else []
  | .file n e => if (e + 1) * 3 + 2 ≤ b then [if inF c b n e then .mem n e 0 else .row n e 0] else []
/-- lie 0: void at pass p; 1: omit spend replies from p on; 2: another body; 3: no leaves; 4: no file rows; 5: false facts; 6: spoilt finds -/
def srv (c : Ch) (b lie p : Nat) (hide : List Nat := []) : Srv Nat Bd Nat := ⟨fun τ => lie = 0 ∧ τ = p, fun τ q => if τ < p then tru c b hide q else
  match lie, q with
  | 1, .spend .. | 3, .leaf .. | 4, .file .. => []
  | 2, .spend n e => (c.bd.filter fun y => y.1 / 3 = e ∧ n ∉ y.2.1).map fun y => .own n y.1 y.2 (c.id y.1)
  | 5, .file n e => [.row n e 0, .mem n e 0] | 5, .leaf n t => [.cred n t 99, .cred 77 t (c.id t)]
  | 6, .disc .. => (tru c b hide q).map fun | .found n t _ => .found n t 99 | f => f
  | _, _ => tru c b hide q⟩
-- two inputs (0, 1 -> 2), a chain inside an epoch (2 -> 3 -> 4), a stranger's body, a late note 8 -> 9; c2 forks at height 10
def c1 : Ch := ⟨[(0, 0), (1, 2), (8, 1), (5, 10)], [(4, [0, 1], [2]), (5, [50], []), (6, [2], [3]), (7, [3], [4]), (8, [8], [9]), (11, [4], [6])], id⟩
def c2 : Ch := ⟨[(0, 0), (1, 2), (8, 1), (5, 12), (15, 10)], [(4, [0, 1], [2]), (5, [50], []), (6, [2], [3]), (7, [3], [4]), (8, [8], [9]), (13, [9], [7])],
  fun t => if t < 10 then t else 100 + t⟩
def exact (c : Ch) (v : Env Nat Bd Nat) (z : St Nat Bd Nat) : Bool := let k := creds z.F
  k.all (· ∈ lf c v.b) && (lf c v.b).all fun y => y ∈ k && marked v z.F y.1 == c.bd.any (fun u => u.1 < v.b ∧ y.1 ∈ u.2.1) &&
    (List.range 9).all fun e => !(y.2 / 3 ≤ e && v.out e) || marked v z.F y.1 || (y.1, e) ∈ rows z.F
/-- a lying session (or a lone run of note 8 after a true one) at b on c1, then a true session at 18 on c1 or c2: (runs, not exact). Switches: mu; weakOwn drops the input test of own; nf ignores the fork -/
def sweep (mu : Mu) (weakOwn nf := false) : Nat × Nat := Id.run do
  let mut r := (0, 0)
  for beta in [false, true] do for b in [3, 6, 8, 9, 11, 12] do for lie in [0:7] do for p in [0:40] do for c in [c1, c2] do for ln in [false, true] do
    let v := env c1 b beta mu weakOwn b; let h := if ln then [8] else []
    let s := if ln then lone v (srv c1 b lie p h) 8 1 1 (session v (srv c1 b 9 0 h) {}) else session v (srv c1 b lie p) {}
    let v' := env c 18 beta mu weakOwn (if nf then b else min b 10)
    r := (r.1 + 1, r.2 + (!exact c v' (session v' (srv c 18 9 0 h) s)).toNat)
  r
def wd (c : Ch) (b : Nat) : World Nat Bd := ⟨fun n t => (n, t) ∈ c.rc ∧ t < b, fun n t => ((n, t) ∈ c.rc ∧ t < b) ∧ n ≠ 8,
  fun n t => (n, t) ∈ lf c b, fun n t y => (t, y) ∈ c.bd ∧ t < b ∧ n ∈ y.1⟩
theorem toy_ok : (wd c1 18).Ok (env c1 18 true {}) := by
  have a : ∀ y ∈ c1.bd, (∀ z ∈ lf c1 18, z.1 ∈ y.2.1 → z.2 < y.1) ∧ ∀ z ∈ c1.bd, ∀ n ∈ y.2.1, n ∈ z.2.1 → y = z := by decide
  refine ⟨by decide, ?_, (·.1), ?_, ?_, fun s l => ⟨(a _ s.1).1 _ l s.2.2, s.2.1⟩, fun _ s s' => Prod.mk.inj ((a _ s.1).2 _ s'.1 _ s.2.2 s'.2.2), ?_⟩ <;>
    simp [wd, env, lf, c1] <;> grind
theorem trueLog : (srv c1 18 9 0 [8]).True (env c1 18 true {}) (wd c1 18) := by
  have i : ∀ n e, (wd c1 18).In (env c1 18 true {}) n e ↔ inF c1 18 n e = true := fun n e => by simp [World.In, wd, env, inF, and_assoc]
  refine ⟨fun _ => rfl, fun τ q f m => .inl ?_, fun τ n t lo h l => ⟨t, ?_⟩, fun τ q n t x m => ?_, fun τ n e h => ?_, fun τ n t h => ?_, fun τ n e _ _ h => ?_⟩
  · cases q <;> simp only [srv, tru, Nat.not_lt_zero, ite_false] at m
    · obtain ⟨y, a, rfl⟩ := List.mem_map.1 m; simp at a; simp [fits, env, World.Tr, wd, a]
    · obtain ⟨y, a, rfl⟩ := List.mem_map.1 m; simp at a; simp [fits, env, World.Tr, wd, a]
    · split at m <;> simp at m; subst m; simp [fits, env, World.Tr, wd, *]
    · split at m <;> simp at m; subst m; split <;> simp only [World.Tr, i] <;> simp [fits, env, *] <;> omega
  · simp [srv, tru, env, h.1, h.2, l, show c1.id = id from rfl]
  · cases q <;> simp [srv, tru, wd] at m ⊢ <;> grind
  · simpa [srv, tru, inF] using (i n e).1 h
  · simpa [srv, tru, wd] using h
  · simpa [srv, tru, env] using h
end LedgerRules.ReadSession.Toy
#print axioms LedgerRules.ReadSession.Toy.trueLog
open LedgerRules.ReadSession LedgerRules.ReadSession.Toy in
def main : IO Unit := do
  IO.println s!"all checks on: {sweep {}}"
  for (n, mu) in ([("noMemberDebt", { noMemberDebt := true }), ("noFall", { noFall := true }), ("keepMiss", { keepMiss := true }),
      ("dropFound", { dropFound := true }), ("strictLoad", { strictLoad := true })] : List (String × Mu)) do IO.println s!"{n}: {sweep mu}"
  IO.println s!"weakOwn: {sweep {} (weakOwn := true)}"
  IO.println s!"nf: {sweep {} (nf := true)}"
