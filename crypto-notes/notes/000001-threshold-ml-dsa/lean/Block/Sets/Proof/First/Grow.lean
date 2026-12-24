import Block.Proof.First.Grow
import Block.Sets.Statement
import Block.Sets.Proof.First.Ops
/-! # New sessions leave the lift of the old ones as it was -/
noncomputable section
namespace Block.Sets.Middle
open Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

structure Grows (b : Prep) (u : Secrets) (b' : Prep) (u' : Secrets) : Prop where
  named : ∀ sid x, b.named sid = some x → b'.named sid = some x
  drawn : ∀ sid f, b.drawn sid = some f → b'.drawn sid = some f ∧ u'.keying sid = u.keying sid ∧ u'.batch sid = u.batch sid ∧
    u'.y sid = u.y sid
  s : u'.s = u.s
  fetched : b.fetched ⊆ b'.fetched
variable {g : Table} {bad : ℕ → Prop} {u u' u'' : Secrets} {b b' b'' : Prep} {i sid : ℕ} {m : Machine} {B : Board rounds} {t : Task}
theorem Grows.refl : Grows b u b u := ⟨fun _ _ => id, fun _ _ h => ⟨h, rfl, rfl, rfl⟩, rfl, Set.Subset.rfl⟩
theorem Grows.trans (G : Grows b u b' u') (G' : Grows b' u' b'' u'') : Grows b u b'' u'' :=
  ⟨fun s x h => G'.named s x (G.named s x h), fun s f h => let ⟨a, x, y, z⟩ := G.drawn s f h; let ⟨a', x', y', z'⟩ := G'.drawn s f a
    ⟨a', x'.trans x, y'.trans y, z'.trans z⟩, G'.s.trans G.s, G.fetched.trans G'.fetched⟩
namespace Grows
variable (G : Grows b u b' u')
include G
theorem some {sid} (h : (b.drawn sid).isSome) : (b'.drawn sid).isSome := by
  obtain ⟨f, d⟩ := Option.isSome_iff_exists.1 h; rw [(G.drawn _ _ d).1]; rfl
theorem keying {sid} (h : (b.drawn sid).isSome) : u'.keying sid = u.keying sid :=
  let ⟨_, d⟩ := Option.isSome_iff_exists.1 h; (G.drawn _ _ d).2.1
theorem old (h : ∀ o ∈ t.old, (b.drawn o).isSome) : oldOf u' t = oldOf u t := by
  unfold oldOf
  cases e : t.old with
  | none => rfl
  | some o => exact G.keying (h o e)
variable (P : PrepFacts bad u b)
include P
theorem lift (h : (b.drawn sid).isSome) : lift bad u' (taskOf b' sid) sid = lift bad u (taskOf b sid) sid := by
  obtain ⟨f, d⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, N, n, o, -⟩ := P.drawn _ _ d
  obtain ⟨-, x, y, -⟩ := G.drawn _ _ d
  have : tot u' t sid = tot u t sid := by cases t <;> simp only [tot, x, y, G.s]
  funext j f
  simp only [Middle.lift, taskOf_eq n, taskOf_eq (G.named _ _ n), this]
  unfold moves; rw [G.old o]
theorem gap {a : rounds.At} (l : Live b a) : gap g bad u' b' a.1 = gap g bad u b a.1 ∧ gapCheck g bad u' a.1 = gapCheck g bad u a.1 := by
  obtain ⟨⟨-, N, n⟩, h, at'⟩ := l
  obtain ⟨f, d⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, N', n', o, -⟩ := P.drawn _ _ d
  cases n.symm.trans n'
  obtain ⟨d', x, y, z⟩ := G.drawn _ _ d
  have ld : ∀ at' L, lead bad b' ⟨a.1.sid, a.1.task, at', L⟩ = lead bad b ⟨a.1.sid, a.1.task, at', L⟩ := fun _ _ => by
    simp only [lead, d, d']
  have tr (v) : truthOn g bad u' b' a.1 v = truthOn g bad u b a.1 v := by
    obtain ⟨⟨sid, t, att, L⟩, S⟩ := a
    cases e : t.old with
    | some o' => simp only [truthOn, truth, challenge, x, y, z, G.s, ld, e, Option.getD_some, G.keying (o o' e)] at *
    | none =>
      obtain rfl : att = none := by cases att; exacts [rfl, by simp [e] at at']
      cases t <;> try cases e
      simp only at x
      simp only [truthOn, truth, x, G.s]
      split <;> first | contradiction | simp only [Task.gen, if_true]
  refine ⟨funext fun j => funext fun v => ?_, funext fun j => ?_⟩
  · simp only [Middle.gap, gapLoad, G.old o, tr]
  · simp only [gapCheck, truthCheck, x, y, G.s]
theorem board (F : BoardFacts b B) : upBoard g bad u' b' B = upBoard g bad u b B := by
  simp only [upBoard, Board.mk.injEq, and_true]
  constructor <;> funext a j
  · cases e : B.sent a j with
    | none => rfl
    | some x => rw [(G.gap P (F.sent a j (e ▸ rfl))).1]
  · cases e : B.vowed a j with
    | none => rw [Option.map_none, Option.map_none]
    | some x => rw [(G.gap (g := g) P (F.vowed a j (e ▸ rfl))).2]
omit P in
theorem live {a} (l : Live b a) : Live b' a := ⟨⟨l.1.1, l.1.2.imp fun _ => G.named _ _⟩, G.some l.2.1, l.2.2⟩
omit P in
theorem boardFacts (F : BoardFacts b B) : BoardFacts b' B := ⟨fun a j h => G.live (F.sent a j h), fun a j h => G.live (F.vowed a j h), F.counted⟩
omit P in
theorem has {o c} (h : Has b i m o c) : Has b' i m o c :=
  let ⟨x, a, f, t, N, n, r⟩ := h; ⟨x, a, G.fetched f, t, N, G.named _ _ n, r⟩
omit P in
theorem part (p : Part b i m sid t) : Part b' i m sid t :=
  ⟨G.fetched p.1, p.2.1.imp fun _ => G.named _ _, p.2.2.1, fun o e => G.has (p.2.2.2 o e)⟩
theorem runOk {r} (p : RunOk g b i m r) : RunOk g b' i m r := by
  cases r with
  | keying => exact ⟨G.part p.1, p.2⟩
  | joining => exact ⟨p.1, fun l => ⟨G.fetched (p.2 l).1, (p.2 l).2.imp fun _ => G.named _ _⟩⟩
  | batch => exact ⟨G.part p.1, p.2⟩
  | online =>
    refine ⟨G.fetched p.1, fun c e W e' t N n => ?_⟩
    obtain ⟨f, d⟩ := Option.isSome_iff_exists.1 (P.fetched _ _ _ p.1)
    obtain ⟨t', N', n', -⟩ := P.drawn _ _ d
    cases n.symm.trans (G.named _ _ n')
    exact p.2 c e W e' _ _ n'
  | gathering => trivial
variable (same : ∀ sid new, (i, sid, new) ∈ b'.fetched → (i, sid, new) ∈ b.fetched)
include same
theorem machine : upMachine bad u' b' i m = upMachine bad u b i m := by
  unfold upMachine; congr 1; funext sid new
  by_cases h : (i, sid, new) ∈ b.fetched
  · rw [if_pos h, if_pos (G.fetched h), G.lift P (P.fetched _ _ _ h)]
  · rw [if_neg h, if_neg fun h' => h (same _ _ h')]
theorem facts (M : Facts g b i m) : Facts g b' i m := by
  refine ⟨fun sid new f h d => ?_, fun o x e => G.has (M.stored o x e), fun s l e => ⟨G.part (M.loaded s l e).1, (M.loaded s l e).2⟩,
    fun n r e => G.runOk P (M.runs n r e)⟩
  obtain ⟨f', d'⟩ := Option.isSome_iff_exists.1 (P.fetched _ _ _ (same _ _ h))
  cases d.symm.trans (G.drawn _ _ d').1
  exact M.got _ _ _ (same _ _ h) d'
end Grows
end Block.Sets.Middle
