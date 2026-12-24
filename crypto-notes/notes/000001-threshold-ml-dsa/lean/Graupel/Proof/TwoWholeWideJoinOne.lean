import Graupel.Proof.TwoWholeWideJoinGrow
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Listed handle seals)
export Graupel (Party)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s s' : Memory S} {w w' : World C S}
  {B : Fixed S} {a : At S} {i : Fin 56} {j k : Graupel.Party} {r n : ℕ}
  {U : Task} {x : Input S} {h₀ : Option (Commit.Handle (seals C E))}

theorem Ran.coined (h : G.Ran s w) (e : s.Holds r j B) : G.Coined w r j B.task B.seals ∧ G.Evaluated w B := by
  have := h.runs r
  rcases e with e | ⟨x, e⟩ <;> rw [e] at this
  exacts [this, this.1]
theorem Inv.one (h : G.Inv s w) {r' B'} (e : s.Holds r j B) (e' : s.Holds r' j B') (u : B.seals j = B'.seals j) : r = r' := by
  obtain ⟨-, -, -, x, c, y, a, b, d⟩ := (h.ran.coined e).1
  obtain ⟨-, -, -, x', c', y', a', b', d'⟩ := (h.ran.coined e').1
  obtain rfl : c = c' := Option.some.inj (b.symm.trans (u.trans b'))
  obtain rfl := h.sealed.apart.2 x x' c (by rw [d]; rfl) (by rw [d']; rfl)
  unfold handle at a a'; split_ifs at a a'
  exact congrArg (·.2.val) (Option.some.inj (a.trans a'.symm))
theorem holds_same {k' B'} (e : s.Holds r k B) (e' : s.Holds r k' B') : k = k' ∧ B = B' := by
  rcases e with e | ⟨x, e⟩ <;> rcases e' with e' | ⟨x', e'⟩ <;> simp_all
theorem Inv.not_all (h : G.Inv s w) (e : s.Holds r j B) (l : (s.tries r i).rank < n) : ¬ s.All G.R B i n := fun a => by
  obtain ⟨r', u, v⟩ := a j (h.ran.coined e).1.1
  obtain rfl := h.one e u rfl; omega
theorem Inv.unsent (h : G.Inv s w) (e : s.Holds r j x.batch) (l : (s.tries r x.i).rank < x.rank) : w.sent x j = none := by
  rcases u : w.sent x j with _ | ⟨r', y⟩
  · rfl
  · obtain ⟨-, -, a, b, -⟩ := h.padded.sent _ _ _ _ u
    obtain rfl := h.one e a rfl; omega
theorem Inv.due (h : G.Inv s w) (e : s.Holds r j x.batch) (l : (s.tries r x.i).rank < x.rank) : w.Due G.R x j :=
  ⟨(h.ran.coined e).1.1, h.padded.memo _ _ (h.unsent e l), fun k => by
    rcases u : w.sent x k with _ | ⟨r', y⟩
    · simp [h.padded.memo _ _ u]
    · obtain ⟨-, -, -, -, v, a, -⟩ := h.padded.sent _ _ _ _ u; simp [a]⟩

theorem Inv.one_set (h : G.Inv s w) {B' m} (o : (B.hon G.R).Nonempty) (t : B.task = B'.task) (l : B.seals = B'.seals)
    (a : s.All G.R B i n) (a' : s.All G.R B' i m) : B = B' := by
  obtain ⟨k, u⟩ := o
  obtain ⟨r, e, -⟩ := a k u
  obtain ⟨r', e', -⟩ := a' k (by simpa only [Fixed.hon, ← t] using u)
  obtain rfl := h.one e e' (l ▸ rfl)
  exact (holds_same e e').2
theorem same_list {B' i'} (c : ¬ Clash G.N (.w B i) (.w B' i')) (e : B.sid G.N = B'.sid G.N) :
    B.task = B'.task ∧ B.seals = B'.seals := by
  have h (a) (ha : a ∈ (Input.w B i).hashed G.N) (b) (hb : b ∈ (Input.w B' i').hashed G.N) (u : G.N.hash a = G.N.hash b) :
      a = b := by_contra fun v => c ⟨a, ha, b, hb, v, u⟩
  obtain ⟨e₁, e₂, -, -⟩ := HashIn.sid.inj (h (B.sidIn G.N) (.tail _ (.head _)) (B'.sidIn G.N) (.tail _ (.head _)) e)
  exact ⟨HashIn.task.inj (h _ (.head _) _ (.head _) e₁), e₂⟩
theorem Inv.one_sid (h : G.Inv s w) {B' m} (o : (B.hon G.R).Nonempty) (c : ¬ Clash G.N (.w B i) (.w B' i))
    (e : B.sid G.N = B'.sid G.N) (a : s.All G.R B i n) (a' : s.All G.R B' i m) : B = B' :=
  h.one_set o (same_list c e).1 (same_list c e).2 a a'

theorem share_eq {y} (h : w.Has U k y) : w.share U k = y := by
  rw [World.share, Held.stored, show w.disks.disk _ _ _ = _ from h]; rfl
theorem Inv.has (h : G.Inv s w) (e : s.Holds r j B) : w.Has B.task j (w.share B.task j) :=
  let ⟨_, u⟩ := (h.ran.coined e).1.2.1.2; share_eq u ▸ u

theorem Inv.clean_coin (z : G.Inv s w) (e : (s.run r).task = some U) (b : k ∈ G.R.bad U.target) (h y) :
    w.lots.stage h ≠ .opened (G.coin U k) y := fun o => by
  obtain ⟨r', U', a, d, m⟩ := z.sealed.honest _ _ _ o
  obtain rfl := z.ran.tasks _ _ _ _ e a d
  exact (mem_sdiff.1 m).2 b
theorem Inv.clean_w (nm : Names) (z : G.Inv s w) (c : ∀ y ∈ w.asked, ¬ Clash G.N (.w B i) y) (b : k ∈ G.R.bad B.task.target) (h y) :
    w.lots.stage h ≠ .opened (.w (B.rid G.N) i k) y := fun o => by
  obtain ⟨B', d, a, m⟩ := z.sealed.honest _ _ _ o
  rcases nm E S G.N (.w B i) (.w B' i) (by simp only [Input.name, d]) with t | t
  · cases t; exact (mem_sdiff.1 m).2 b
  · exact c _ a t
end Graupel.Proof.Two.Whole.Wide.Ground
