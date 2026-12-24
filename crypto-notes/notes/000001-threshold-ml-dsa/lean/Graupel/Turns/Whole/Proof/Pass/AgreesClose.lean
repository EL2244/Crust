import Graupel.Turns.Whole.Proof.Name
import Graupel.Turns.Whole.Proof.Pass.AgreesOver
open Common.Hop Graupel.Proof
/-! # Graupel with tokens: the lock of an attempt, above the layer guard -/
noncomputable section
namespace Graupel.Turns.Whole.Pass.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Up (Seeds Ls position)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Whole.Wide.Tokens (Ground World Memory Late At Content imitating op names)
open Graupel.Proof.Two.Whole.Wide.Tokens.Ground (same_try)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
open Graupel.Release.Above (Over)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}

theorem mem_freed {R : Rosters S} {κ T} {L : List (Closing S)} {mu} : mu ∈ freed R κ T L ↔ ∃ c ∈ L, (∀ k ∈ c.W.task.hon R, ∃ d ∈ L,
    d.a.party = k ∧ d.lock T = c.lock T ∧ d.Holds κ T) ∧ c.W.mu = mu := by
  simp only [freed, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
theorem freed_cons {R : Rosters S} {κ T} {L : List (Closing S)} (c) : freed R κ T L ⊆ freed R κ T (c :: L) := fun _ m =>
  let ⟨d, a, b, e⟩ := mem_freed.1 m
  mem_freed.2 ⟨d, .tail _ a, fun k u => let ⟨d', a', b'⟩ := b k u; ⟨d', .tail _ a', b'⟩, e⟩
theorem note_some {l : Late C S} {x y a u k} :
    ((l.note x a u).sent y k).isSome ↔ (l.sent y k).isSome ∨ y = x ∧ k = a.party := by
  by_cases e : y = x <;> by_cases e' : k = a.party <;> simp [Wide.Tokens.Late.note, e, e']

variable {G : Ground C S} {s : Memory S} {w : World C S} {a : At S} {W : Content S} {ρ : Seeds} {o : Up.Pick} {ls : Ls} {l' : Fin P4}
  {n : ℕ} {i : Fin 56} {L : List (Closing S)}
/-- The last honest member to send on an input of the lock finds the attempt below, after its sum for v. -/
theorem told_below (z : G.Inv s w) (T : s.tries a.run a.i = .told a W ρ o) (l : w.Last G.R (a.onLock G.T W ρ o ls l') a.party) :
    G.Full w W a.i ∧ ∃ h, w.t.stage (W.rid G.N, a.i) = .told h ∧ G.Matches w W a.i h := by
  obtain ⟨-, -, sh, st, tl⟩ := show G.Trying s w a.run a.i (.told ..) from T ▸ z.ran.tries ..
  have hold := z.holds sh
  have low {n} (l : 5 < n) : (s.tries a.run a.i).rank < n := by rw [T]; exact l
  have f (k) (u : k ∈ W.hon G.R) : w.content W.toFixed a.i k = some W ∧ (w.sent (a.onL G.T W ρ o) k).isSome := by
    by_cases t : k = a.party
    · exact t ▸ ⟨sh.2.1, tl⟩
    · obtain ⟨_, _, _, -, -, b', o', _, h1, h2, -, h3, -, h4⟩ := z.other l (mem_erase.2 ⟨t, u⟩)
      obtain ⟨rfl, rfl⟩ := same_try sh h1 rfl st h2
      exact ⟨h1.2.1, by rw [Wide.Tokens.At.onL, (Wide.Tokens.Input.lock.inj h3).2.2.2.2.1]; exact h4⟩
  have := z.boxed.staged W a.i ⟨_, (z.ran.coined hold).1.1⟩ fun k u => (f k u).1
  rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | h | _ <;> rw [e] at this
  exacts [this.elim, (this.2 _ _ fun k u => (f k u).2).elim, ⟨fun k u => (f k u).1, h, rfl, this.1⟩,
    (z.not_all hold (low (by decide)) this.2).elim,
    this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold (low (by decide)) u).elim]
theorem Ties.close (z : G.Inv s w) {γ} (t : Ties G L w.toLate (γ, (G.right w).2))
    (T : s.tries n i = .told a W ρ o) (hl : ls i = some l') :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧ Ties G (⟨a, W, ρ, o, ls, l'⟩ :: L) t'.1.2 t'.2)
      (op (.close a W ρ o ls l')) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  obtain ⟨rfl, rfl, sh, st, -⟩ := show G.Trying s w n i (.told ..) from T ▸ z.ran.tries n i
  have hon : a.party ∈ W.hon G.R := (z.ran.coined (z.holds sh)).1.1
  set c : Closing S := ⟨a, W, ρ, o, ls, l'⟩
  have signed (u) (W' r ls' i ct d k) (v : ((w.note (c.lock G.T) a u).sent (.lock W' r ls' i ct d) k).isSome) :
      ∃ e ∈ c :: L, e.a.party = k ∧ e.lock G.T = .lock W' r ls' i ct d ∧ e.W.block e.a.i = some e.a.b ∧ e.ls e.a.i = some e.l' := by
    rcases note_some.1 v with v | ⟨e, rfl⟩
    · exact let ⟨d, m, p⟩ := t.signed _ _ _ _ _ _ _ v; ⟨d, .tail _ m, p⟩
    · exact ⟨c, .head _, rfl, e.symm, sh.1, hl⟩
  refine over_op G ?_
  rw [imitating, show w.e = G.e from z.stored.1]
  refine .map ?_
  by_cases last : w.Last G.R (a.onLock G.T W ρ o ls l') a.party
  swap
  · rw [if_neg last]
    exact .sample _ fun _ => ⟨rfl, t.follows, signed _, t.named, fun _ v => freed_cons c (t.freed v)⟩
  rw [if_pos last]
  obtain ⟨full, h, told, m⟩ := told_below z T last
  have seen : γ.2.live (W.rid G.N, a.i) = some (bare G.top G.κ h) := t.follows.mirror.live _ h (.inr told)
  have err : γ.2.e = G.e := t.follows.mirror.e
  refine .map ((over_ask (.sum (.close (W.rid G.N, a.i) l') _ _) t.follows).mono ?_)
  rintro y s' ⟨-, f, e⟩
  rcases y with _ | y
  · exact ⟨rfl, f, signed _, e ▸ t.named, e ▸ fun _ v => freed_cons c (t.freed v)⟩
  simp only [Seen.next, seen, Option.elim] at e
  split_ifs at e with frees
  swap; · exact ⟨rfl, f, signed _, e ▸ t.named, e ▸ fun _ v => freed_cons c (t.freed v)⟩
  refine ⟨rfl, f, signed _, e ▸ t.named, e ▸ fun mu v => ?_⟩
  rcases List.mem_cons.1 v with rfl | v
  swap; · exact freed_cons c (t.freed v)
  obtain ⟨W', v1, v2, v3, v4⟩ := t.named _ _ seen
  obtain rfl := z.full names v3 full v2 ⟨_, hon⟩ v1
  rw [Seen.Frees, err] at frees
  have holds (k) (u : k ∈ W'.hon G.R) : Release.Holds S G.κ G.T k (S.eval G.T h.α) (position a.i) h.c l' :=
    m.2.2.1 ▸ frees k (by rw [bare, m.1, m.2.2.2.2.2.2.2.1]; exact u)
  have block : a.b = S.eval G.T h.α := Option.some.inj (sh.1.symm.trans m.2.2.2.1)
  obtain rfl : o = (h.name, h.c) := Option.some.inj (st.same m.2.2.2.2.1)
  have mine : c.Holds G.κ G.T := by rw [Closing.Holds, show c.a.b = _ from block]; exact holds _ hon
  refine mem_freed.2 ⟨c, .head _, fun k u => ?_, v4.symm⟩
  by_cases e : k = a.party
  · exact ⟨c, .head _, e.symm, rfl, mine⟩
  obtain ⟨⟨⟨r, k, i', b, f⟩, W₁, ρ₁, o₁, ls₁, l₁⟩, md, rfl, eq, blk, val⟩ := t.signed _ _ _ _ _ _ _ (last k (mem_erase.2 ⟨e, u⟩))
  obtain ⟨rfl, rfl, rfl, rfl, ct, -⟩ := Wide.Tokens.Input.lock.inj eq
  obtain rfl : l₁ = l' := Option.some.inj (val.symm.trans hl)
  obtain rfl : b = S.eval G.T h.α := Option.some.inj (blk.symm.trans m.2.2.2.1)
  exact ⟨_, .tail _ md, rfl, eq, (congrArg (fun y => Release.nearest P4 (S.coef (S.phase G.κ y) 0)) ct).trans mine.1, (holds k u).2⟩
end Graupel.Turns.Whole.Pass.Above
