import Refine.MoulinMajorityFull.Proof.LocalRuns
open Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup}

structure Stored where (rh keyShare report : Bytes)
def storedAt (X : Tables) (d : Duty G) (key : KeyInfo) (share : Vals) (H : Here G) : Stored :=
  let A := X.ora (.a key.rho)
  let T := MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t))
  let image := List.ofFn (X.hashOf "image" [MoulinMajority.pack [(true, 1536)] (ofQ (nth (A.app (both (nth key.t)).1)))])
  let others := (((G.members (G.committee H.l.party)).sort (· ≤ ·)).filter (· ≠ H.l.party)).flatMap H.keys
  let parts := [text "moulin-m-1", H.l.digest, d.committee, MoulinMajority.le 1 d.point, List.ofFn key.rho, T, image, d.origin,
    MoulinMajority.pack [(false, 2944)] share, MoulinMajority.pack [(true, 1280)] share, others]
  let close := List.ofFn (X.hashOf "record" [H.l.digest, encode parts])
  let rh := List.ofFn (X.hashOf "cohort" [d.committee])
  ⟨rh, encode (parts ++ [close]), encode [rh, H.l.digest, List.ofFn key.rho, T, text "moulin-m-1", d.origin]⟩

private theorem prog_ask_bind {Q α β : Type} {R : Q → Type} (x : Q) (k : R x → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.ask x k >>= f) = Prog.ask x fun r => k r >>= f := rfl
private theorem prog_ret_bind {Q α β : Type} {R : Q → Type} (a : α) (f : α → Prog Q R β) : (Prog.ret a >>= f) = f a := rfl
private theorem prog_ite_bind {Q α β : Type} {R : Q → Type} (p : Prop) [Decidable p] (a b : Prog Q R α) (f : α → Prog Q R β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by split <;> rfl

theorem store_exec (X : Tables) (d : Duty G) (key : KeyInfo) (share : Vals) (H : Here G) (l : Line) :
    exec X ((store d key share).run H).run l = (let s := storedAt X d key share H
      match l.lacks (fix 64 s.rh) with
      | (some (.lacks b), l₁) => if b then (match l₁.create (fix 64 s.rh) s.keyShare with
        | (some (.create c), l₂) => if c then (.ok (.ok ((), { H with report := s.report })), l₂) else (.ok (.error .disk), l₂)
        | (_, l₂) => (.stop, l₂)) else (.ok (.error .disk), l₁)
      | (_, l₁) => (.stop, l₁)) := by
  simp only [store, storedAt, hashAt, lift, need, query, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    ExceptT.run_bind, ExceptT.lift, ExceptT.run_mk, Tables.hashOf, ExceptT.run_pure, map_eq_pure_bind,
    prog_ask_bind, prog_ret_bind, pure_bind, apply_ite ExceptT.run, ExceptT.run_throw, prog_ite_bind]
  simp only [exec, Tables.call]
  rcases l.lacks (fix 64 (List.ofFn (X.fn (Fun.hash (encode [label "cohort", d.committee]))))) with ⟨_ | (_ | _ | b | _ | _ | _), l₁⟩
  all_goals try rfl
  cases b
  · rfl
  · simp only [if_true, exec]
    rcases l₁.create _ _ with ⟨_ | (_ | _ | _ | c | _ | _), l₂⟩
    all_goals try rfl
    cases c <;> rfl

end Refine.MoulinMajorityFull
