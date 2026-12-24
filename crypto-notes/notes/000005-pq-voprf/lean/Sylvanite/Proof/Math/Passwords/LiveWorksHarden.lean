import Sylvanite.Proof.Math.Passwords.LiveWorksKit
import Sylvanite.Proof.Math.Passwords.WorksHarden
import Sylvanite.Proof.Math.Passwords.HardenStrayInv
/-!
Lemmas for the hardening stories with carried state: a parsed message has at most two requests, and `verify` sends a
message of at most one request and records a single state.
-/
namespace Sylvanite.Pw.Harden.Carry
open Final Login Limit Lock
variable {K St SK : Type} {shape : Bytes → Option Shape} {r : Rate} {rates : Rate × Rate} {tenant account : Bytes}
  {keys : List (Key SK)} {w : Web K} {L : Limit.Ledger} {q : Quota} {t : ℕ × ℕ} {τ u σ a₀ a₁ b₀ b₁ : ℕ}

/-- The message has at most `n` requests. -/
def Few (n : ℕ) (m : Bytes) : Prop := ∀ x, readMsg.all m = .ok x → x.2.2.length ≤ n

theorem few_two (m) : Few 2 m := fun x h => by
  simp only [Parser.all_eq_ok, readMsg, Parser.bind_eq_ok, Parser.pure_apply, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, -, _, _, -, l, _, e, rfl, rfl⟩ := h
  have := (requests_eq_ok.1 e).2.2
  dsimp only; omega

theorem verify_post (pw e) : Post (fun o => Few 1 o.1 ∧ ∃ p k s, o.2.1.states = [(p, s.resp)] ∧ shape k = some s)
    (verify shape w account pw (some e) : Party K St SK _) := by
  refine .skip fun _ => (Twin.lift _).step fun x hx => .skip fun y => Twin.step (P := fun o => Few 1 o.1 ∧
    ∃ p k s, o.2.states = [(p, s.resp)] ∧ shape k = some s) ?_ fun _ h => .pure ⟨rfl, h⟩
  refine .skip fun k => .skip fun tg => (Twin.lift _).step fun z hz => ?_
  simp only [List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil, ask, bind_assoc, pure_bind]
  refine (Twin.need ..).step fun s hs => .skip fun _ => .skip fun ⟨req, st⟩ => (Twin.check ..).step fun _ l =>
    .pure ⟨rfl, fun o ho => ?_, st, _, s, rfl, hs⟩
  have parse : readMsg.all (x.handle ++ z ++ ([req].map put32).flatten) = .ok (x.handle, x.kref, [req]) := by
    rw [Parser.all_eq_ok, readMsg, List.append_assoc, Parser.bind_of_ok (take_append (Stray.read_handle hx) _),
      Parser.bind_of_ok (field8_eq_ok.2 ⟨z, hz, rfl⟩),
      Parser.bind_of_ok (requests_eq_ok.2 ⟨by simpa using l, (List.append_nil _).symm, by simp⟩)]
    rfl
  cases parse.symm.trans ho
  exact le_rfl

end Sylvanite.Pw.Harden.Carry
