import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.BoundSessions.Proof.Sessions.ShareInvSpec
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {G : Group (Gs ρ W)} {s : State ρ W}
theorem Under.content (h : Under g G s) (A : s.kept.Apart) {i a c i' a' c'} (o : (i, a, c) ∈ s.kept.opened)
    (o' : (i', a', c') ∈ s.kept.opened) (e : c.ssid = c'.ssid) :
    c.S = c'.S ∧ c.mu = c'.mu ∧ c.sum = c'.sum ∧ ∀ j ∈ c.S.1, c.commits j = c'.commits j := by
  have := A _ (h.opened _ _ _ o).2.2.2.2.2.1 _ (h.opened _ _ _ o').2.2.2.2.2.1 e
  obtain ⟨S, mu, ct, cms, sealed, hds⟩ := c; obtain ⟨S', mu', ct', cms', sealed', hds'⟩ := c'
  simp only [Low.s.injEq, Masked.Point.session.injEq, true_and] at this
  obtain ⟨rfl, rfl, q, rfl, -⟩ := this
  exact ⟨rfl, rfl, rfl, fun j hj => congrFun (eq_of_heq q) ⟨j, hj⟩⟩
theorem Under.token (h : Under g G s) (A : s.kept.Apart) {i a c i' a' c'} (o : (i, a, c) ∈ s.kept.opened)
    (o' : (i', a', c') ∈ s.kept.opened) (e : a.cm = a'.cm) : i = i' ∧ a = a' ∧ c = c' := by
  have := A _ (h.opened _ _ _ o).1 _ (h.opened _ _ _ o').1 e
  simpa using List.inj_on_of_nodup_map h.openedOnce o o' (Low.tok.inj this)
theorem Under.once (h : Under g G s) (A : s.kept.Apart) {i a c a' c'} (o : (i, a, c) ∈ s.kept.opened)
    (o' : (i, a', c') ∈ s.kept.opened) (e : c.ssid = c'.ssid) : a = a' ∧ c = c' := by
  obtain ⟨-, -, m, -, q, -⟩ := h.opened _ _ _ o
  exact (h.token A o o' (q.symm.trans (((h.content A o o' e).2.2.2 i m).trans (h.opened _ _ _ o').2.2.2.2.1))).2
theorem Under.pad (h : Under g G s) (A : s.kept.Apart) {j d p p'} (a : Source g G s.kept j d p) (b : Source g G s.kept j d p') :
    p = p' := by
  rcases a with ⟨a, c, o, rfl, rfl⟩ | ⟨sd, m, rfl⟩ <;> rcases b with ⟨a', c', o', e, rfl⟩ | ⟨sd', m', rfl⟩
  · rw [(h.token A o o' e.symm).2.1]
  · cases A _ (h.opened _ _ _ o).1 _ m' rfl
  · cases A _ (h.opened _ _ _ o').1 _ m e
  · rfl
theorem Under.corrupt (h : Under g G s) {j d p} (hj : j ∈ W.C) (a : Source g G s.kept j d p) : p = g (.pad G.gid j d) :=
  a.elim (fun ⟨_, _, o, _⟩ => ((h.opened _ _ _ o).2.2.2.1 hj).elim) fun ⟨_, _, e⟩ => e
theorem Under.pads (h : Under g G s) (A : s.kept.Apart) {i a c o i' a' c' o'} (x : (i, a, c, o) ∈ s.kept.signed)
    (x' : (i', a', c', o') ∈ s.kept.signed) (e : c.ssid = c'.ssid) : o = o' := by
  obtain ⟨a1, a2, a3⟩ := h.signed _ _ _ _ x; obtain ⟨b1, b2, b3⟩ := h.signed _ _ _ _ x'
  obtain ⟨S, -, -, q⟩ := h.content A a1 b1 e
  funext j
  by_cases hj : j ∈ c.S.1
  · exact h.pad A (a3 j hj) (q j hj ▸ b3 j (S ▸ hj))
  · rw [a2 j hj, b2 j (S ▸ hj)]
end Rime.BoundSessions.Share
