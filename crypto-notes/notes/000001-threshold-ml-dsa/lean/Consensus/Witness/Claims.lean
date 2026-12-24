import Consensus.Witness.Control
import Consensus.Proof.Claimed
/-! Runs with claims on the toy suite: true claims pass a turn, and false claims fork with no signature at all. -/
noncomputable section
namespace Consensus.Witness.Claims
open Common Claimed Control

/-- Each move met its rule at its time. -/
def Kept (G : Setting) (log : Moves) : Prop := ∀ m r early, (m, r) :: early <:+ log → Claimed.Allowed G early m
def moveB (log : Moves) : Move → Bool
  | .inl c => allowedB real (view log) 2 b0 c
  | .inr c => decide (c.term.Fits toy ∧ (Did (view log) (.launch c.term.turn) ∨ ∃ T, Accepted (view log) T c.term.turn) ∧
      c.members.Pairwise (· < ·) ∧ (∀ j ∈ c.members, j < c.term.size) ∧
      EnoughV real (chain 2 b0) (view log) c.term c.header c.reason)
def keptB : Moves → Bool
  | [] => true
  | x :: early => moveB early x.1 && keptB early
theorem kept : ∀ {log}, keptB log = true → Kept (chain 2 b0) log
  | [], _ => by intro _ _ _ s; simp at s
  | x :: rest, h => by
    intro m r early s
    simp only [keptB, Bool.and_eq_true] at h
    rcases List.suffix_cons_iff.1 s with e | s
    · cases e
      rcases m with c | c
      · exact (allowed_real ..).mp (allowed h.1)
      · obtain ⟨a, b, e, f, g⟩ := of_decide_eq_true h.1
        refine ⟨a, b, e, f, ?_⟩
        generalize c.reason = why at g ⊢
        cases why <;> exact g
    · exact kept h.2 m r early s
theorem not_broken {G : Setting} {log : Moves} (hk : Kept G log) (hc : Clean (lenient G) (view log)) : ¬ Broken G log := by
  rintro ⟨c, r, early, a, j, hj, i, ⟨m, m1, m2⟩, b, e⟩
  have s : (Move.read (.inr c), r) :: view early <:+ view log := a.map fun x : Move × Option Bytes => (x.1.read, x.2)
  have sh : KeyCall.shown m.key (message (S G) c.term j (c.subject G)) [] ∈ (Move.read (.inr c)).shows (lenient G) := by
    rw [shows_lenient]
    simp only [Move.read, Call.shows, lists_claim, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      List.mem_map, Function.comp]
    exact ⟨j, hj, by simp [m1]⟩
  rcases hc _ _ _ s _ _ _ sh (Bool.or_true _) i m2 b with ⟨T, k, u, g, x, y⟩ | y
  · exact e T k u g y x.symm
  · obtain ⟨r', t, y⟩ := did_iff.1 y
    obtain ⟨mv, t', y', z, rfl⟩ := of_view y
    have := hk _ _ _ (y'.trans ((List.suffix_cons _ _).trans a))
    rcases mv with c' | c'
    · cases z; exact this.2 (message_shaped ..)
    · cases z

def lift (l : Log) : Moves := l.map fun x => (.inl x.1, x.2)
def claims (c : Claim) : Moves := [(.inr c, none)]

/-- A turn is finalized and attested, and a party takes it on a claim of each kind. -/
def honest : Moves := List.reverse (lift (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 z1) ++
  claims ⟨T0, z1, some (0, 1, 0), [0, 1, 2]⟩ ++ lift (attests T0 0 [0, 1, 2] z1) ++ claims ⟨T0, z1, none, [0, 1, 2]⟩)
theorem trueClaims : Kept (chain 2 b0) honest ∧ ¬ Broken (chain 2 b0) honest ∧ Trusted (view honest) z1 ∧
    Strict (view honest) z1 := by
  have k : Kept (chain 2 b0) honest := kept (by decide +kernel)
  exact ⟨k, not_broken k (clean_real .. ▸ clean (v := real) (by decide +kernel)),
    .few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (v := real) (by decide +kernel)),
    .turn (T := T0) (c := [(0, []), (1, []), (2, [])]) (.genesis (by decide +kernel)) (by decide +kernel) (by decide)⟩

/-- Two claims on rival headers, which nobody has signed. -/
def forged : Moves := List.reverse (lift (draws 4 ++ [(.launch b0, none)]) ++
  claims ⟨T0, b1, some (0, 1, 0), [0, 1, 2]⟩ ++ claims ⟨T0, b1', some (0, 1, 0), [0, 1, 2]⟩)
/-- Control: with no collision and no signature shown, false claims give a fork. So the bound needs its last term. -/
theorem falseClaims : Kept (chain 2 b0) forged ∧ Apart (chain 2 b0) (view forged) ∧
    (∀ c r, (.inl c, r) ∈ forged → c.shows (chain 2 b0) = []) ∧ Forked (chain 2 b0) (view forged) := by
  refine ⟨kept (by decide +kernel), apart inputs (by decide +kernel), ?_, ?_⟩
  · intro c r h
    have : c = .draw ∨ c = .launch b0 := by
      simp only [forged, lift, claims, draws, List.mem_reverse, List.mem_append, List.mem_map, List.mem_singleton,
        Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at h
      obtain ⟨x, hx | hx, rfl, -⟩ := h
      · obtain ⟨_, _, rfl⟩ := hx; exact .inl rfl
      · subst hx; exact .inr rfl
    rcases this with rfl | rfl <;> rfl
  · obtain ⟨x, y, a, b, c⟩ := forked (v := real) (G := chain 2 b0) (log := view forged) (x := b1) (y := b1')
      (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
      (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)
    exact ⟨x, y, (trusted_real ..).1 a, (trusted_real ..).1 b, c⟩

end Consensus.Witness.Claims
