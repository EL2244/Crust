import Caller.WitnessB
import Lang.Notation
/-! Control: tests that let each request pass without the values for the operator do not decide as stated, and under them a phase is begun
that has no approval. No theorem uses this. -/
namespace Threshold.Caller.Control
open Skel Lang Lang.Notation Moulin CCode Witness Classical

proc lax (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[1];
  a[0] := 2;
  reply(a); stop;
}
def broken (tests : Test → Lang.Proc) : Test → Lang.Proc | .request => lax | e => tests e
/-- A machine that answers each call. -/
def answering : Machine XQ Store := ⟨fun _ _ => ([], []), (·.1), fun _ _ _ => .ret [.reply [1] []]⟩
theorem lax_says (tests : Test → Lang.Proc) (x : Args) : says (broken tests) .request x = ([2], []) := by
  have : ∀ O a b c d e f, lax.Gives O [a, b, c, d, e, f] (· = [.reply [2] []]) := fun O a b c d e f => by vc_start; vc; rfl
  have e : marks keccakOracle lax [x.pub, [], x.inp, x.msg, x.priv, x.coins] = [.reply [2] []] :=
    Proc.Gives.marks (P := (· = [.reply [2] []])) rfl (this _ _ _ _ _ _ _)
  exact congrArg (fun l => (replies l).headD ([], [])) e
theorem begun : ∃ f, Strings begin f := ⟨_, strings (cases_ok begin (by simp))⟩
theorem refused (tests : Test → Lang.Proc) : ¬ Decides (broken tests) := fun D => by
  obtain ⟨f, s⟩ := begun
  have h := (says_head D (e := .request) (kept (cases_ok begin (by simp)) s).bytes.2.1 (c := 2) (by decide)).2 (by rw [lax_says]; rfl)
  rw [lax_says] at h
  have k := (request_calls h s.asked.1.head.1).2.2.2
  split at k
  · have := congrArg List.length k; simp [length_sha3] at this
  · rcases k with k | k <;> cases k
theorem unapproved {tests : Test → Lang.Proc} (D : Decides tests) : Logged world [] ∧
    ∃ f r, serve (broken tests) answering W (world, []) (.frame f) = .ret r ∧ ¬ Logged r.2.1 r.2.2 := by
  obtain ⟨f, s⟩ := begun
  have h := cases_ok begin (by simp)
  have k := kept h s
  have a : (says (broken tests) .frame f.framed).1.head? = some 5 := ordered D h s (by decide) (five ⟨rfl, rfl, rfl⟩)
  obtain ⟨M, o⟩ : ∃ M : Octets, f.order (broken tests) W world = .call .begin (0 :: 0 :: M) [(f.who, [], M.nat)] := by
    simp only [Frame.order, a, lax_says, s.who.2.2.2.1]; exact ⟨_, rfl⟩
  refine ⟨nofun, f, ?_⟩
  simp only [serve, k, honest h s, not_true_eq_false, if_false, o, s.who.2.2.1]
  refine ⟨_, rfl, fun l => ?_⟩
  obtain ⟨N, -, m⟩ := l ((1, 0), Moulin.asked f.inp.nat, (Witness.task.msg.drop (EK + 64)).take PK, Octets.nat (0 :: 0 :: M))
    (by simp only; rw [if_pos ⟨.inl trivial, rfl, _, List.mem_cons_self, nofun⟩]; exact List.mem_cons_self) (show 0 ∈ Moulin.asked f.inp.nat by rw [s.inp]; decide)
  have := congrArg (·.2.1.length) (List.mem_singleton.1 m)
  simp [length_sha3] at this
end Threshold.Caller.Control
