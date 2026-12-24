import Graupel.Flat.Proof.Agree.Send
import Graupel.Flat.Proof.Agree.Add
import Graupel.Flat.Proof.Agree.Lots
/-! # Flat Graupel, from pads to sums: facts that the four sending steps share -/
noncomputable section
namespace Graupel.Flat.Agree
open Classical Finset Function Common
variable {E : Evaluator} {G : Ground E} {w w' : World E} {s : Record E} {j k : Party} {S S₀ S' : Story E} {m : Masked}
  {c : Context} {τ : Name} {p : Masked → Pads} {x : Place E} {h : Held}

theorem Story.of_fixed (e : S.phase = .fixed x) : S.rank = 1 ∧ S.x = x := by
  unfold phase at e; split at e <;> cases e; exact ⟨‹_›, rfl⟩
theorem Story.of_opened {f μ W} (e : S.phase = .opened x f μ W) : S.rank = 2 ∧ S.x = x ∧ S.first.view = f ∧ S.μ = μ ∧ S.W = W := by
  unfold phase at e; split at e <;> cases e; exact ⟨‹_›, rfl, rfl, rfl, rfl⟩
theorem Story.of_told {f g μ r o} (e : S.phase = .told x f g μ r o) :
    S.rank = 3 ∧ S.x = x ∧ S.first.view = f ∧ S.second.view = g ∧ S.μ = μ ∧ S.r = r ∧ S.o = o := by
  unfold phase at e; split at e <;> cases e; exact ⟨‹_›, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem World.send_sent (f : Masked → Context) (v : (m : Masked) → m.Pad) (m₀ : Masked) (q m c k) :
    (w.send j x m₀ (f m₀) (v m₀) q).sent m c k =
      if m = m₀ ∧ c = f m ∧ k = j then some (x.string, v m + m.read q) else w.sent m c k := by
  by_cases e : m = m₀
  · subst e
    by_cases e' : c = f m
    · subst e'; by_cases d : k = j <;> simp [send, d]
    · simp [send, e']
  · simp [send, e]
theorem World.send_memo (f : Masked → Context) (m₀ : Masked) (v q m c P k) :
    (w.send j x m₀ (f m₀) v q).memo ((m, c), P) k =
      if m = m₀ ∧ c = f m ∧ P = x.signers ∧ k = j then some q else w.memo ((m, c), P) k := by
  by_cases e : m = m₀ ∧ c = f m ∧ P = x.signers
  · obtain ⟨rfl, rfl, rfl⟩ := e; by_cases d : k = j <;> simp [send, d]
  · rw [if_neg fun v => e ⟨v.1, v.2.1, v.2.2.1⟩]
    refine congrFun (update_of_ne (fun v => e ?_) _ _) k
    cases v; exact ⟨rfl, rfl, rfl⟩
theorem twice {α β γ : Type} {i : DecidableEq α} {i' : DecidableEq β} (f : α → β → γ) (a b v a' b') :
    @update _ _ i f a (@update _ _ i' (f a) b v) a' b' = if a' = a ∧ b' = b then v else f a' b' := by
  by_cases d : a' = a
  · subst d; by_cases e : b' = b <;> simp [e]
  · simp [d]
namespace Ground
theorem Inv.story (z : G.Inv w) {P} (e : w.log.phase j τ = P) (n : P ≠ .new) : ∃ S, w.story j τ = some S ∧ S.phase = P := by
  rw [z.padded.phase] at e
  rcases u : w.story j τ with _ | S <;> rw [u] at e
  exacts [(n e.symm).elim, ⟨S, rfl, e⟩]
theorem Inv.unborn (z : G.Inv w) (e : w.log.phase j τ = .new) : w.story j τ = none := by
  rw [z.padded.phase] at e
  rcases u : w.story j τ with _ | S
  · rfl
  · rw [u, Option.elim, Story.phase] at e; split at e <;> cases e
/-- A later step of a party that has a story. -/
theorem Inv.next (z : G.Inv w) (u : w.story j S₀.x.name = some S₀) (v : G.Ext S₀ S) (g : w.log.Grows s)
    (l : s.listed = w.log.listed) (l' : s.lot = w.log.lot) (good : G.Good s j S₀ → G.Good s j S) : G.Next w s j S :=
  ⟨z, fun _ e => Option.some.inj (u.symm.trans (v.x ▸ e)) ▸ v, fun e => by simp [v.x, u] at e,
    good ((z.padded.good _ _ _ u).2.mono g (l' ▸ rfl)), g, l, fun _ _ _ _ _ e => l' ▸ e⟩
/-- At the last honest message on an input, each honest signer has a story with that input and with its place in h. -/
theorem Next.each (z : G.Next w s j S) (r : m.rank = S.rank) (l : G.Last w j S.x m (S.ctx m)) (own : S.x = G.member h j)
    (all : ∀ k S', w.story k S.x.name = some S' → G.Matches w k S' h) (o : k ∈ h.x.signers \ G.C) :
    ∃ S', G.Good s k S' ∧ S'.x = G.member h k ∧ m.rank ≤ S'.rank ∧ S'.ctx m = S.ctx m := by
  by_cases d : k = j
  · exact d ▸ ⟨S, z.good, own, r.le, rfl⟩
  · obtain ⟨S', -, a, b, c, -⟩ := z.peer r.le (l k (mem_erase.2 ⟨d, by rwa [own]⟩))
    exact ⟨S', (z.other a).2, (all k S' a).1, b, c⟩
namespace Sends
variable (z : G.Sends w w' j S p)
include z
theorem ahead (e : w'.story k S.x.name = some S') (r : S.rank < m.rank) (r' : m.rank ≤ S'.rank) :
    ¬ G.Full w' m (S'.ctx m) S'.x.signers := fun u => by
  obtain ⟨n, g⟩ := z.now e
  obtain ⟨y, v⟩ := Option.isSome_iff_exists.1 (u j ((g.same z.toNext.apart z.good n).2.2.1 ▸ z.good.mem))
  obtain ⟨τ, S'', -, a, b, c, -⟩ := z.padded.sent _ _ _ _ v
  obtain ⟨rfl, g'⟩ := z.now a
  rw [← g.name z.toNext.apart g' r' b c, n, z.mine] at a
  cases a; omega
theorem rematched (u : w.story j S.x.name = some S₀) (all : ∀ k S', w.story k S.x.name = some S' → G.Matches w k S' h)
    (e : w'.story k S.x.name = some S') : G.Matches w' k S' h := by
  rcases z.cases e with ⟨rfl, -, rfl⟩ | ⟨-, e⟩
  · have := z.matched (all _ _ u); unfold Matches at this ⊢; rwa [(z.old _ u).x]
  · exact z.matched (all _ _ e)
/-- A step at which the stage below moves to Y. -/
theorem moved {Y} (st : w'.t.stage = (w.t.put S.x.name Y).stage) (n : Y ≠ .new)
    (near : ∀ k S', w'.story k S.x.name = some S' → G.Staged w' k S' Y)
    (used : w'.t.used = w.t.used ∨ w.t.stage S.x.name = .new ∧ G.Agreed w S.t S.L ∧
      w'.t.used = (w.base S.t S.L + S.x.name.2 / 7, S.x.name.2.position) :: w.t.used)
    (closed : ∀ m ∈ w'.t.closed, m ∈ w.t.closed ∨ ∀ k ∈ insert j (S.x.signers \ G.C), (k, S.x.signers, m) ∈ w'.closed)
    (l : List PrfCall) (read : w'.read = l ++ w.read) (once : l.Nodup)
    (cells : ∀ z ∈ l, ∃ k u m, m.rank = S.rank ∧ z = noiseCell k u m (S.ctx m) ∧ G.Last w j S.x m (S.ctx m)) : G.Boxed w' :=
  have e : w'.t.stage S.x.name = Y := (congrFun st _).trans (update_self ..)
  z.boxed (fun _ d => (congrFun st _).trans (update_of_ne d ..)) (e ▸ near) (fun _ => e ▸ n)
    (used.imp_right fun u => ⟨u.1, e ▸ n, u.2⟩) closed l read once cells
end Sends
end Ground
end Graupel.Flat.Agree
