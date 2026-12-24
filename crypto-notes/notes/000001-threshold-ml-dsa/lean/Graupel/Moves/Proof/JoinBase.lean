import Graupel.Moves.Proof.JoinRuns
/-! # Across resharing, the join: tables, hosts, and the answers of the game on sums -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Sums (Family Kind Tries)
variable {E : Evaluator} {L : Line} {α β : Type}

/-- The hash, the keys, the values of resharing and one table for all oracles. The left game reads its fresh coins where the
game on sums reads the coin's oracle, and junk stands for that oracle on the left, where no step reads it. -/
structure Scene (E : Evaluator) (L : Line) where
  (F : Primitives E) (keys : Up.Keys engine) (ρ : Deal.Record L × Deal.Stock L) (g : (z : Table' L) → z.Ans) (junk : Bytes → Digest)
/-- The table of the left game. -/
def seen (g : (z : Table' L) → z.Ans) (junk : Bytes → Digest) : (z : Table' L) → z.Ans
  | .top (.inl (.inr (.tau x))) => junk x
  | .fresh k => g (.top (.inl (.inr (.tau (point k)))))
  | z => g z
def lowT (g : (z : Table' L) → z.Ans) : (z : Sums.Cell L) → z.Ans
  | .inl z => g (.top z) | .inr (.inl z) => g (.place z) | .inr (.inr z) => g (.deal z)
def ownT (g : (z : Table' L) → z.Ans) : (z : Cell L) → z.Ans
  | .seal z => g (.own z) | .gate z => g (.gate z) | .pad c z => g (.pad c z) | .coin z => g (.coin z)
/-- Programs of the left game. -/
abbrev Above (L : Line) := Prog (Empty ⊕ Table' L) (Two Nothing Table'.Ans)
namespace Scene
export Graupel.Falls.Wide.Scene (sum_ite)
variable (G : Scene E L)
def P : Setting E := ⟨G.F, .above G.keys.table⟩
def κ : Dealt L := (G.keys, G.ρ.2.share)
def top (z : Top) : z.Ans engine := G.g (.top z)
def coins (z : Place L) : z.Ans := G.g (.place z)
def left : (y : Empty ⊕ Table' L) → Two Nothing Table'.Ans y | .inl e => e.elim | .inr z => seen G.g G.junk z
def low : (z : Sums.Cell L) → z.Ans := lowT G.g
def own : (z : Cell L) → z.Ans := ownT G.g
/-- The state of the game on sums, beside the keys. -/
abbrev Low (L : Line) := Tries L (Vec 5 Fq) × Deal.Stock L × List Bytes
def real := Sums.real E G.P.T G.keys.x' (fun z => call (R := Sums.Cell.Ans (L := L)) (Sum.inl z)) (fun z => call (Sum.inr (Sum.inl z)))
  fun z => call (Sum.inr (Sum.inr z))
def sums (x : Sums.Call L) (t : Low L) : PMF (x.Reply × Low L) := fixed G.low (G.real.serve E G.P.T x t)
def right := Up.beside G.own G.sums
abbrev U := onTable G.left
abbrev R (t : Low L) := onHost G.right t
theorem left_top (z) (h : Plain z) : G.U.run (table (.top z)) (G.top z) := by
  rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
theorem left_read (z) : G.U.run (table (.place z)) (G.coins z) := rfl
theorem right_cell (t z) : (G.R t).run (cell z) (G.own z) := lawWith_call ..
theorem below_law (x t) : lawWith G.right (below x) t = G.sums x t := lawWith_call ..
theorem right_top (t z) : (G.R t).run (Wide.top z) (G.top z) := G.below_law ..
theorem right_look {t : Low L} {z : Place L} (h : z.j ∈ t.1.deal.fallen z.c) : (G.R t).run (looked z) (G.coins z) :=
  (G.R t).map (a := some _) _ ((G.below_law ..).trans (by rw [sums, Sums.Code.serve, if_pos h]; rfl))

/-! ## The sums as values -/
variable {k : Kind}
def noisy (y : Family L k) (j : Party) : Fin k.n → ℤ :=
  fun i => smudge E k.noise k.m (y.part j (G.κ.2 (y.c, j)) i) (k.coins.symm (G.coins (y.place j)) i)
def total (y : Family L k) (H : Finset Party) : Fin k.n → ℤ := ∑ j ∈ H, G.noisy y j
abbrev S := onTable G.low
theorem low_top (z) (_ : Plain z) : G.S.run (G.real.up z) (G.top z) := rfl
theorem low_read (z : Place L) : G.S.run (call (Sum.inr (Sum.inl z))) (G.coins z) := rfl
theorem run_total (y : Family L k) (H) : G.S.run (Sums.total E G.ρ.2.share (fun z => call (Sum.inr (Sum.inl z))) y H) (G.total y H) :=
  G.S.same (G.S.map _ (G.S.each fun j => G.S.ite (x := G.noisy y j) (fun _ => rfl) fun _ => G.S.ret 0)) (sum_ite ..)
variable {G} {t : Low L} {t' : Tries L (Vec 5 Fq)}
theorem law_more {pre : Bytes} {nb : Fin 8} (h : t.1.blocks.length + nb < caps.blocks) : G.sums (.more pre nb) t =
    (unif Digest).bind fun u => let c := G.top (.inl (.inr (.tau (pre ++ List.ofFn u ++ []))))
      .pure (some c, { t.1 with blocks := t.1.blocks ++ List.ofFn fun b : Fin (nb + 1) => streamsV G.top c (b.castLE nb.2) }, t.2) := by
  rw [sums, Sums.Code.serve, if_pos h]
  exact congrArg _ (funext fun u => G.S.map _ (run_streams G.low_top ..))
/-- The summed nonce, and what the attempt keeps. -/
def nonce (G : Scene E L) (x : Sums.Moment L) (b : E.Block) (H : Finset Party) : Pair :=
  (G.total (x.wide E G.P.T b) H, G.total (x.narrow E G.P.T b) H)
def kept (G : Scene E L) (x : Sums.Moment L) (s : Streams) (H : Finset Party) : Option (Sums.Kept L (Vec 5 Fq)) :=
  let y := G.nonce x (E.eval G.P.T s) H; let mu := digestV G.top G.P.T.pk x.m
  (steerV G.top G.P.T.A mu (roundTo 14 (Common.image G.P.T.A y + x.uo) + x.sh)).map fun o => ⟨x, mu, s, o.1, o.2, modq y.1⟩
section
variable (st : t.2.1 = G.ρ.2)
include st
theorem law_moment {x : Sums.Moment L} {s : Streams} (e : t.1.blocks[x.no]? = some s)
    (e' : t.1.take (x.S \ t.1.deal.fallen x.c)
      [(x.wide E G.P.T (E.eval G.P.T s)).place, (x.narrow E G.P.T (E.eval G.P.T s)).place] = some t')
    (h : ¬ t.1.opened x.τ ∧ (x.no, Attempt.position x.τ.2) ∉ t.1.used ∧ t.1.used.length < caps.tries ∧ L.t x.c ≤ #x.S ∧
      E.passes (E.eval G.P.T s) ∧ ∀ j ∈ x.S \ t.1.deal.fallen x.c, t.1.deal.held (x.c, j)) :
    G.sums (.moment x) t = .pure (some (Common.image G.P.T.A (G.nonce x (E.eval G.P.T s) (x.S \ t.1.deal.fallen x.c))), { t' with
      used := (x.no, Attempt.position x.τ.2) :: t.1.used, opened := update t.1.opened x.τ true
      mus := digestV G.top G.P.T.pk x.m :: t.1.mus
      kept := update t.1.kept x.τ (G.kept x s (x.S \ t.1.deal.fallen x.c)) }, t.2) := by
  obtain ⟨t, _, l⟩ := t; cases st; dsimp only at e e' h
  simp only [sums, Sums.Code.serve, e, e', if_pos h]
  exact G.S.seq (G.S.seq (G.run_total ..) (G.S.seq (G.run_total ..) (G.S.ret _)))
    (G.S.seq (run_digest G.low_top ..) (G.S.seq (run_steer G.low_top ..) (G.S.ret _)))
theorem law_tell {τ h j x} (e : t.1.kept τ = some h)
    (e' : t.1.take (h.x.S \ t.1.deal.fallen h.x.c) [(h.value E G.P.T j x).place] = some t') (n : ¬ t.1.told τ) :
    G.sums (.tell τ j x) t = .pure (some (G.total (h.value E G.P.T j x) (h.x.S \ t.1.deal.fallen h.x.c) 0 : ValueShare),
      { t' with told := update t.1.told τ true }, t.2) := by
  obtain ⟨t, _, l⟩ := t; cases st; dsimp only at e e' n
  simp only [sums, Sums.Code.serve, e, e', if_pos n]
  exact G.S.map _ (G.S.map _ (G.run_total ..))
theorem law_seal {τ h x keys} (e : t.1.kept τ = some h) (n : t.1.sealed τ = none)
    (e' : t.1.take (h.x.S \ t.1.deal.fallen h.x.c) [(h.response G.P.T x).place, h.string keys] = some t') :
    G.sums (.seal τ x keys) t = .pure (some (raised h.y + Up.fine (G.total (h.response G.P.T x) (h.x.S \ t.1.deal.fallen h.x.c)) +
      ∑ j ∈ h.x.S \ t.1.deal.fallen h.x.c, maskV G.top h.x.τ j (G.coins (h.string keys j))),
      { t' with sealed := update t.1.sealed τ (some keys) }, t.2) := by
  obtain ⟨t, _, l⟩ := t; cases st; dsimp only at e e' n
  simp only [sums, Sums.Code.serve, e, n, e']
  refine G.S.same (G.S.map _ (G.S.seq (G.run_total ..) (G.S.seq (G.S.each fun j => G.S.ite
    (fun _ => G.S.seq (G.low_read _) (run_mask G.low_top ..)) fun _ => G.S.ret 0) (G.S.ret _)))) ?_
  simp only [sum_ite]
theorem law_lock {τ h j l' x keys} (e : t.1.kept τ = some h) (s : t.1.sealed τ = some keys)
    (e' : t.1.take (h.x.S \ t.1.deal.fallen h.x.c) [(h.lock E G.P.T j l' 0 x).place] = some t') (n : ¬ t.1.locked τ) :
    let H := h.x.S \ t.1.deal.fallen h.x.c
    G.sums (.lock τ j l' x) t = .pure (some fun π => if π.val < lockPlaces #h.x.S then
      (G.total (h.lock E G.P.T j l' (matricesV G.top τ h.name l') x) H π : ZMod (2 ^ 11)) +
        (∑ k ∈ H, encodeString h.x.S k (G.coins (h.string keys k)) π : ℕ) else 0, { t' with locked := update t.1.locked τ true }, t.2.1,
      if ∀ k ∈ H, Falls.Sums.Holds E G.P.T G.keys.x' k (E.eval G.P.T h.α) h.x.τ.2 h.c l' then h.mu :: t.2.2 else t.2.2) := by
  obtain ⟨t, _, l⟩ := t; cases st; dsimp only at e s e' n
  simp only [sums, Sums.Code.serve, e, s, e', if_pos n]
  refine G.S.seq (run_matrices G.low_top ..) (G.S.same (G.S.map _ (G.S.seq (G.run_total ..) (G.S.seq (G.S.each fun k =>
    G.S.ite (fun _ => G.low_read _) fun _ => G.S.ret 0) (G.S.ret _)))) ?_)
  refine congrArg (fun f => (some f, _)) (funext fun π => ?_)
  exact if_congr Iff.rfl (congrArg _ (congrArg _ (sum_congr rfl fun k u => by simp only [if_pos u]))) rfl
theorem law_fall {i} (h : t.1.deal.Falls i) :
    G.sums (.fall i) t = .pure (some (G.κ.2 i), { t.1 with deal := t.1.deal.fall i }, t.2) := by
  obtain ⟨t, _, l⟩ := t; cases st
  rw [sums, Sums.Code.serve, if_pos h]; rfl
end
theorem take_eq {t : Tries L (Vec 5 Fq)} {H f} (h : ∀ p ∈ f, ∀ j ∈ H, p j ∉ t.taken) :
    t.take H f = some { t with taken := (f.flatMap fun p => H.toList.map p) ++ t.taken } := by
  refine if_pos fun z u => ?_
  obtain ⟨p, a, u⟩ := List.mem_flatMap.1 u; obtain ⟨j, b, rfl⟩ := List.mem_map.1 u
  exact h p a j (mem_toList.1 b)

/-! ## The judgement -/
/-- The left program on the table is simulated by the right program from the state t below. -/
def J (G : Scene E L) (t : Low L) (p : Above L α) (p' : Below L β) (post : α → β → Low L → Prop) : Prop :=
  Sim (fun a b => post a b.1 b.2) (fixed G.left p) (lawWith G.right p' t)
variable {w : Low L} {α' β' : Type} {p : Above L α} {p' : Below L β} {f : α → Above L α'} {f' : β → Below L β'}
  {post : α' → β' → Low L → Prop}
theorem J.ret {a : α'} {b : β'} (h : post a b w) : G.J w (pure a) (pure b) post := Sim.pure h
theorem J.bind {mid} (h : G.J w p p' mid) (k : ∀ a b w', mid a b w' → G.J w' (f a) (f' b) post) : G.J w (p >>= f) (p' >>= f') post := by
  unfold J; rw [fixed_bind, lawWith_seq]; exact Sim.bind h fun a b m => k a b.1 b.2 m
theorem J.map {mid} {f : α → α'} {f' : β → β'} (h : G.J w p p' mid) (k : ∀ a b w', mid a b w' → post (f a) (f' b) w') :
    G.J w (f <$> p) (f' <$> p') post := h.bind fun a b w' m => .ret (k a b w' m)
theorem J.left {a} {q : Below L β'} (h : G.U.run p a) (k : G.J w (f a) q post) : G.J w (p >>= f) q post := by
  unfold J; rw [fixed_bind, h, PMF.pure_bind]; exact k
theorem J.right {b w' q} (h : lawWith G.right p' w = .pure (b, w')) (k : G.J w' q (f' b) post) : G.J w q (p' >>= f') post := by
  unfold J; rw [lawWith_seq, h, PMF.pure_bind]; exact k
theorem J.both {a b} {post : α → β → Low L → Prop} (h : G.U.run p a) (h' : (G.R w).run p' b) (k : post a b w) : G.J w p p' post := by
  unfold J; rw [h, h']; exact Sim.pure k
theorem J.draw (d : PMF α) {f' : α → Below L β'} (k : ∀ a, G.J w (f a) (f' a) post) : G.J w (sample d >>= f) (sample d >>= f') post :=
  Sim.draw d fun a _ => k a
theorem J.shift [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (k : ∀ a, G.J w (f a) (f' (e a)) post) :
    G.J w (sample (unif α) >>= f) (sample (unif β) >>= f') post := Sim.equiv e k
theorem J.lost {post : α → β → Low L → Prop} {q : α → Prop} (h : Leaves q p) (k : ∀ a, q a → ∀ b w', post a b w') : G.J w p p' post :=
  Sim.all fun a u _ _ => k a (fixed_leaves h a u) ..
/-- The same code on both sides, where the left one reads the table and the right one its private oracles. -/
theorem J.shared {Z : Type} {V : Z → Type} {r : (z : Z) → Above L (V z)} {r' : (z : Z) → Below L (V z)}
    (e : (z : Z) → V z) (h : ∀ z, G.U.run (r z) (e z)) (h' : ∀ z, (G.R w).run (r' z) (e z)) (q : Prog Z V α) :
    G.J w (q.via r) (q.via r') fun a b w' => a ∈ (fixed e q).support ∧ a = b ∧ w' = w := by
  induction q with
  | ret a => exact .ret ⟨(PMF.mem_support_pure_iff ..).2 rfl, rfl, rfl⟩
  | draw d k ih =>
    exact Sim.draw d fun a u => (ih a).mono fun _ _ m => ⟨(PMF.mem_support_bind_iff ..).2 ⟨a, u, m.1⟩, m.2⟩
  | ask z k ih => exact .left (h z) (.right (h' z) (ih _))
theorem J.mapLeft {q : Below L β} {f : α → α'} {post : α' → β → Low L → Prop}
    (h : G.J w p q fun a b w => post (f a) b w) : G.J w (f <$> p) q post := by
  have := h.map (f := f) (f' := id) (post := post) fun _ _ _ => id
  rwa [id_map] at this
theorem J.mono {mid post : α → β → Low L → Prop} (h : G.J w p p' mid) (k : ∀ a b w, mid a b w → post a b w) : G.J w p p' post :=
  Sim.mono h fun _ _ => k _ _ _
theorem J.sample (d : PMF α) : G.J w (sample d) (sample d) fun a b t' => a = b ∧ t' = w := Sim.draw d fun _ _ => Sim.pure ⟨rfl, rfl⟩
theorem J.ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {q} {q' : Below L β} {post : α → β → Low L → Prop} (e : c' ↔ c)
    (h : c → G.J w p p' post) (h' : ¬ c → G.J w q q' post) : G.J w (if c then p else q) (if c' then p' else q') post := by
  by_cases d : c
  · rw [if_pos d, if_pos (e.2 d)]; exact h d
  · rw [if_neg d, if_neg (mt e.1 d)]; exact h' d
end Scene
end Graupel.Reshare.Moves.Wide
