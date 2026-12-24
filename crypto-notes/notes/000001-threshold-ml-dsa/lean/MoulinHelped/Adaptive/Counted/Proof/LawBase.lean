import MoulinHelped.Adaptive.Counted.Proof.Stored
import MoulinHelped.Adaptive.Proof.SaneBase
import Common.Tools.Prog
/-! # Notes against the book: two programs of one shape, and what ties their states -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {Q α β γ δ : Type} {A : Q → Type}

/-- The two programs make the same draws and calls, and their results meet R. -/
inductive Par (R : α → β → Prop) : Prog Q A α → Prog Q A β → Prop
  | ret {a b} : R a b → Par R (.ret a) (.ret b)
  | draw {ι : Type} (p : PMF ι) {f f'} : (∀ x, Par R (f x) (f' x)) → Par R (.draw p f) (.draw p f')
  | ask (x : Q) {f f'} : (∀ y, Par R (f y) (f' y)) → Par R (.ask x f) (.ask x f')
theorem Par.bind {R : α → β → Prop} {R' : γ → δ → Prop} {p : Prog Q A α} {q : Prog Q A β} {f f'} (h : Par R p q)
    (u : ∀ a b, R a b → Par R' (f a) (f' b)) : Par R' (p >>= f) (q >>= f') := by
  induction h with
  | ret r => exact u _ _ r
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Par.eq {p q : Prog Q A α} (h : Par Eq p q) : p = q := by
  induction h with
  | ret r => rw [r]
  | draw p _ ih => rw [funext ih]
  | ask x _ ih => rw [funext ih]
theorem Par.then {R : β → γ → Prop} (p : Prog Q A α) {f g} (h : ∀ a, Par R (f a) (g a)) : Par R (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact h a
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Par.maps {R : β → γ → Prop} (p : Prog Q A α) {f : α → β} {g : α → γ} (h : ∀ a, R (f a) (g a)) : Par R (f <$> p) (g <$> p) :=
  .then p fun a => .ret (h a)

/-- From notes and a book that meet P, the program p on the notes and the program q over the book give one value, and states that meet P'. -/
def Mirrors (P : Notes G → Book G → Prop) (p : Sims G α) (q : Over G α) (P' : α → Notes G → Book G → Prop) : Prop :=
  ∀ n b, P n b → Par (fun x y => x.1 = y.1 ∧ P' x.1 x.2 y.2) (p n) (q.serve Book.answer b)
section
variable {P : Notes G → Book G → Prop} {P' : α → Notes G → Book G → Prop} {P'' : β → Notes G → Book G → Prop} {p : Sims G α} {q : Over G α}
theorem Mirrors.bind {f : α → Sims G β} {g : α → Over G β} (h : Mirrors P p q P') (u : ∀ a, Mirrors (P' a) (f a) (g a) P'') :
    Mirrors P (p >>= f) (q >>= g) P'' := fun n b e => by
  rw [serve_seq]
  exact (h n b e).bind fun x y r => r.1 ▸ u x.1 x.2 y.2 r.2
theorem Mirrors.pure {a : α} (h : ∀ n b, P n b → P' a n b) : Mirrors P (pure a) (pure a) P' := fun n b e => .ret ⟨rfl, h n b e⟩
theorem Mirrors.map (f : α → β) (h : Mirrors P p q fun a => P'' (f a)) : Mirrors P (f <$> p) (f <$> q) P'' := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun _ => .pure fun _ _ => id
theorem serve_up (p : OverIdeal α) (b : Book G) : (up p).serve Book.answer b = (·, b) <$> p := by
  rw [up, serve_via]
  simp only [serve_call]
  exact (serve_still call p b).trans (by rw [via_self])
theorem Mirrors.up (p : OverIdeal α) : Mirrors P (fun n => (·, n) <$> p) (up p) fun _ => P := fun n b e => by
  rw [serve_up]
  exact .maps p fun _ => ⟨rfl, e⟩
end

/-- The sessions with streams, oldest first. -/
def names (T : List (SessionId G × Table G)) : List (SessionId G) := T.reverse.map (·.1)
/-- The draws r for rounds of four, with 0 at the places that u marks as spent. -/
def spent (u : Party G × Fin 32 × Fin 4 → Bool × Bool) (r : Party G → Fin 32 → Fin 4 → Spare G) : Party G → Fin 32 → Fin 4 → Spare G := fun j a k =>
  (if (u (j, a, k)).1 then 0 else (r j a k).1, if (u (j, a, k)).2 then 0 else (r j a k).2.1, if (u (j, a, k)).1 then 0 else (r j a k).2.2)
/-- The book and the tables y hold what the notes hold, where T lists the streams and C the sessions that have passed their commit point. -/
structure Fits (y : Side G) (T : List (SessionId G × Table G)) (C : List (SessionId G × (Party G → OutputShares))) (n : Notes G) (b : Book G) : Prop where
  nodup : (names T).Nodup
  count : n.coins.length = T.length
  coins : ∀ (k : ℕ) I, (names T)[k]? = some I → ∃ ω π, b.coins.lookup I = some ω ∧ T.lookup I = some π ∧
    n.coins[k]? = some { ω with T := π, round := spent (fun p => y.used ((C.map (·.1)).idxOf I, p)) ω.round }
  marks : ∀ no, b.marks no = n.moved[no]?.map ({ · with k := 0 })
  passed : n.moved.length = C.length
  moved : ∀ (no : ℕ) I v, C[no]? = some I → n.moved[no]? = some v → (names T)[v.k]? = some I.1 ∧ v.crew = I.1.1.holders
  once : (C.map (·.1)).Nodup
  clean : ∀ no, C.length ≤ no → ∀ p, y.used (no, p) = (false, false)
  masks : n.masks = y.masks
  sums : n.sums = y.sums
  sent : n.sent = y.sent
  extra : n.extra = y.extra
/-- The same at the state z, whose runs have tasks that pass the tests. -/
def Good (y : Side G) (z : Stand G) (n : Notes G) (b : Book G) : Prop := Fits y z.w.tables z.w.committed n b ∧ ∀ x ∈ begun z, x.2.Ok

theorem rid_task {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem mem_keys [BEq α] [LawfulBEq α] {l : List (α × β)} {x : α} : x ∈ l.map (·.1) ↔ (l.lookup x).isSome := by
  simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, @eq_comm _ x]
theorem mem_names {T : List (SessionId G × Table G)} {I} : I ∈ names T ↔ (T.lookup I).isSome := by
  rw [names, List.map_reverse, List.mem_reverse, mem_keys]
theorem index_of {w : World G} {d : Transcript G} {I} (e : d.sid = some I) (m : I ∈ names w.tables) :
    ∃ k, w.index d = some k ∧ (names w.tables)[k]? = some I := by
  obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 m)
  obtain ⟨l, v, -⟩ := List.idxOf?_eq_some_iff.1 u
  exact ⟨k, by rw [World.index, e]; exact u, (List.getElem?_eq_getElem l).trans (congrArg some v)⟩
/-- What holds of each result of one of the two programs may be added to the tie. -/
theorem Par.left {R : α → β → Prop} {S : α → Prop} {p : Prog Q A α} {q : Prog Q A β} (h : Par R p q) (u : Sure S p) : Par (fun a b => R a b ∧ S a) p q := by
  obtain ⟨p, rfl⟩ := u
  induction p generalizing q with
  | ret a => cases h with | ret r => exact .ret ⟨r, a.2⟩
  | draw p k ih => cases h with | draw _ r => exact .draw p fun x => ih x (r x)
  | ask x k ih => cases h with | ask _ r => exact .ask x fun y => ih y (r y)
theorem Par.symm {R : α → β → Prop} {p : Prog Q A α} {q : Prog Q A β} (h : Par R p q) : Par (fun b a => R a b) q p := by
  induction h with
  | ret r => exact .ret r
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Par.mono {R R' : α → β → Prop} {p : Prog Q A α} {q : Prog Q A β} (h : Par R p q) (u : ∀ a b, R a b → R' a b) : Par R' p q := by
  rw [← bind_pure p, ← bind_pure q]
  exact h.bind fun a b r => .ret (u a b r)
theorem Par.right {R : α → β × Book G → Prop} {S : β → Prop} {p : OverIdeal α} {q : Over G β} {b} (h : Par R p (q.serve Book.answer b)) (u : Sure S q) :
    Par (fun a r => R a r ∧ S r.1) p (q.serve Book.answer b) := by
  obtain ⟨q, rfl⟩ := u
  refine (h.symm.left (S := fun r => S r.1) ?_).symm
  rw [serve_map]
  exact (Sure.any _).map fun r _ => r.1.2
end MoulinHelped.Adaptive.Stored
