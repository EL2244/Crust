import Graupel.Adaptive.Whole.Proof.JoinRuns
import Graupel.Adaptive.Whole.Proof.MemoryGood
/-! # The join: tables, hosts, and the answers of the game on sums -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Sums (Family Kind Tries)
variable {E : Evaluator} {α β : Type}

/-- The input of the coin's oracle below, for a list and a piece. -/
def point (k : (Digest × ByParty Digest) × Digest) : Bytes := coinPrefix k.1.1 k.1.2 ++ List.ofFn k.2 ++ []
theorem point_inj : Injective point := by
  rintro ⟨⟨t, L⟩, u⟩ ⟨⟨t', L'⟩, u'⟩ h
  simp only [point, coinPrefix, List.append_nil, List.append_assoc] at h
  obtain ⟨a, h⟩ := List.append_inj h (by simp)
  let f (L : ByParty Digest) (j : Party) : Bytes := (L j).elim (0 :: List.ofFn (0 : Digest)) fun c => 1 :: List.ofFn c
  have len (L j) : (f L j).length = 65 := by unfold f; cases L j <;> simp
  have all (l : List Party) (x y : Bytes) (h : l.flatMap (f L) ++ x = l.flatMap (f L') ++ y) : (∀ j ∈ l, L j = L' j) ∧ x = y := by
    induction l with
    | nil => exact ⟨nofun, h⟩
    | cons j l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨b, h⟩ := List.append_inj h (by rw [len, len])
      refine ⟨List.forall_mem_cons.2 ⟨?_, (ih h).1⟩, (ih h).2⟩
      unfold f at b
      cases e : L j <;> cases e' : L' j <;> simp only [e, e', Option.elim, List.cons.injEq, List.ofFn_inj] at b ⊢
      exacts [absurd b.1 (by decide), absurd b.1 (by decide), b.2 ▸ rfl]
  obtain ⟨b, c⟩ := all _ _ _ h
  rw [List.ofFn_injective a, List.ofFn_injective c, funext fun j => b j (List.mem_finRange j)]
theorem fixed_leaves {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {q : α → Prop} {p : Prog Z V α} (h : Leaves q p) :
    ∀ a ∈ (fixed g p).support, q a := by
  induction p with
  | ret a => intro b u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact h
  | draw d k ih => intro b u; obtain ⟨c, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih c (h c) b u
  | ask z k ih => exact ih _ (h _)
/-- The setting, the dealt keys and one table for all oracles. The left game reads its fresh coins where the game on sums
reads the coin's oracle, and junk stands for that oracle on the left, where no step reads it. -/
structure Scene (E : Evaluator) where (F : Primitives E) (n N : ℕ) (κ : Dealt) (g : (z : Table') → z.Ans) (junk : Bytes → Digest)
/-- The table of the left game. -/
def seen (g : (z : Table') → z.Ans) (junk : Bytes → Digest) : (z : Table') → z.Ans
  | .top (.inl (.inr (.tau x))) => junk x
  | .fresh k => g (.top (.inl (.inr (.tau (point k)))))
  | z => g z
namespace Scene
variable (G : Scene E)
def P : Setting E := ⟨G.F, G.n, G.N, .above G.κ.1.table⟩
def top (z : Top) : z.Ans engine := G.g (.top z)
def coins (z : Place) : z.Ans := G.g (.place z)
def left : (y : Empty ⊕ Table') → Two Nothing Table'.Ans y | .inl e => e.elim | .inr z => seen G.g G.junk z
def low : (z : Sums.Cell) → z.Ans | .inl z => G.top z | .inr z => G.coins z
def own : (z : Cell) → z.Ans | .seal z => G.g (.own z) | .gate z => G.g (.gate z) | .pad z => G.g (.pad z) | .coin z => G.g (.coin z) | .prf k x => G.g (.prf k x)
/-- The state of the game on sums, beside the keys. -/
abbrev Low := Tries (Vec 5 Fq) × List Bytes
def real := Sums.real E G.P.T G.κ.2 (fun z => call (R := Sums.Cell.Ans) (Sum.inr z)) G.κ.1.x' fun z => call (Sum.inl z)
def sums (x : Sums.Call) (t : Low) : PMF (x.Reply × Low) := fixed G.low (G.real.serve E G.P.T G.n x t)
def right := Up.beside G.own G.sums
abbrev L := onTable G.left
abbrev R (t : Low) := onHost G.right t
theorem left_top (z) (h : Plain z) : G.L.run (table (.top z)) (G.top z) := by
  rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
theorem left_read (z) : G.L.run (table (.place z)) (G.coins z) := rfl
theorem right_cell (t z) : (G.R t).run (cell z) (G.own z) := lawWith_call ..
theorem below_law (x t) : lawWith G.right (below x) t = G.sums x t := lawWith_call ..
theorem right_top (t z) : (G.R t).run (Wide.top z) (G.top z) := G.below_law ..
theorem right_look {t : Low} {z : Place} (h : z.j ∈ t.1.fallen) : (G.R t).run (looked z) (G.coins z) :=
  (G.R t).map (a := some _) _ ((G.below_law ..).trans (by rw [sums, Sums.Code.serve, if_pos h]; rfl))

/-! ## The sums as values -/
variable {k : Kind}
def noisy (y : Family k) (j : Party) : Fin k.n → ℤ :=
  fun i => smudge E k.noise k.m (y.part j (G.κ.2 j) i) (k.coins.symm (G.coins (y.place j)) i)
def total (y : Family k) (H : Finset Party) : Fin k.n → ℤ := ∑ j ∈ H, G.noisy y j
abbrev S := onTable G.low
theorem low_top (z) (_ : Plain z) : G.S.run (G.real.up z) (G.top z) := rfl
theorem low_read (z : Place) : G.S.run (call (Sum.inr z)) (G.coins z) := rfl
theorem sum_ite {M : Type} [AddCommMonoid M] (H : Finset Party) (f : Party → M) : ∑ j, (if j ∈ H then f j else 0) = ∑ j ∈ H, f j := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
theorem run_total (y : Family k) (H) : G.S.run (Sums.total E G.κ.2 (fun z => call (Sum.inr z)) y H) (G.total y H) :=
  G.S.same (G.S.map _ (G.S.each fun j => G.S.ite (x := G.noisy y j) (fun _ => rfl) fun _ => G.S.ret 0)) (sum_ite ..)
variable {G} {t t' : Tries (Vec 5 Fq)} {l : List Bytes}
theorem law_more {pre : Bytes} {nb : Fin 8} (h : t.blocks.length + nb < caps.blocks) : G.sums (.more pre nb) (t, l) =
    (unif Digest).bind fun u => let c := G.top (.inl (.inr (.tau (pre ++ List.ofFn u ++ []))))
      .pure (some c, { t with blocks := t.blocks ++ List.ofFn fun b : Fin (nb + 1) => streamsV G.top c (b.castLE nb.2) }, l) := by
  rw [sums, Sums.Code.serve, if_pos h]
  exact congrArg _ (funext fun u => G.S.map _ (run_streams G.low_top ..))
/-- The summed nonce, and what the attempt keeps. -/
def nonce (G : Scene E) (x : Sums.Moment) (b : E.Block) (H : Finset Party) : Pair :=
  (G.total (x.wide E G.P.T b) H, G.total (x.narrow E G.P.T b) H)
def kept (G : Scene E) (x : Sums.Moment) (s : Streams) (H : Finset Party) : Option (Sums.Kept (Vec 5 Fq)) :=
  let y := G.nonce x (E.eval G.P.T s) H; let mu := digestV G.top G.P.T.pk x.m
  (steerV G.top G.P.T.A mu (roundTo 14 (Common.image G.P.T.A y + x.uo) + x.sh)).map fun o => ⟨x, mu, s, o.1, o.2, modq y.1⟩
theorem law_moment {x : Sums.Moment} {s : Streams} (e : t.blocks[x.no]? = some s)
    (e' : t.take (x.S \ t.fallen) [(x.wide E G.P.T (E.eval G.P.T s)).place, (x.narrow E G.P.T (E.eval G.P.T s)).place] = some t')
    (h : ¬ t.opened x.τ ∧ (x.no, Attempt.position x.τ.2) ∉ t.used ∧ t.used.length < caps.tries ∧ G.n ≤ #x.S ∧ E.passes (E.eval G.P.T s)) :
    G.sums (.moment x) (t, l) = .pure (some (Common.image G.P.T.A (G.nonce x (E.eval G.P.T s) (x.S \ t.fallen))), { t' with
      used := (x.no, Attempt.position x.τ.2) :: t.used, opened := update t.opened x.τ true, mus := digestV G.top G.P.T.pk x.m :: t.mus
      kept := update t.kept x.τ (G.kept x s (x.S \ t.fallen)) }, l) := by
  simp only [sums, Sums.Code.serve, e, e', if_pos h]
  exact G.S.seq (G.S.seq (G.run_total ..) (G.S.seq (G.run_total ..) (G.S.ret _)))
    (G.S.seq (run_digest G.low_top ..) (G.S.seq (run_steer G.low_top ..) (G.S.ret _)))
theorem law_tell {τ h j x} (e : t.kept τ = some h) (e' : t.take (h.x.S \ t.fallen) [(h.value E G.P.T j x).place] = some t') (n : ¬ t.told τ) :
    G.sums (.tell τ j x) (t, l) = .pure (some (G.total (h.value E G.P.T j x) (h.x.S \ t.fallen) 0 : ValueShare),
      { t' with told := update t.told τ true }, l) := by
  simp only [sums, Sums.Code.serve, e, e', if_pos n]
  exact G.S.map _ (G.S.map _ (G.run_total ..))
theorem law_seal {τ h x keys} (e : t.kept τ = some h) (n : t.sealed τ = none)
    (e' : t.take (h.x.S \ t.fallen) [(h.response G.P.T x).place, h.string keys] = some t') :
    G.sums (.seal τ x keys) (t, l) = .pure (some (raised h.y + Up.fine (G.total (h.response G.P.T x) (h.x.S \ t.fallen)) +
      ∑ j ∈ h.x.S \ t.fallen, maskV G.top h.x.τ j (G.coins (h.string keys j))), { t' with sealed := update t.sealed τ (some keys) }, l) := by
  simp only [sums, Sums.Code.serve, e, n, e']
  refine G.S.same (G.S.map _ (G.S.seq (G.run_total ..) (G.S.seq (G.S.each fun j => G.S.ite
    (fun _ => G.S.seq (G.low_read _) (run_mask G.low_top ..)) fun _ => G.S.ret 0) (G.S.ret _)))) ?_
  simp only [sum_ite]
theorem law_lock {τ h j l' x keys} (e : t.kept τ = some h) (s : t.sealed τ = some keys)
    (e' : t.take (h.x.S \ t.fallen) [(h.lock E G.P.T j l' 0 x).place] = some t') (n : ¬ t.locked τ) :
    let H := h.x.S \ t.fallen
    G.sums (.lock τ j l' x) (t, l) = .pure (some fun π => if π.val < lockPlaces #h.x.S then
      (G.total (h.lock E G.P.T j l' (matricesV G.top τ h.name l') x) H π : ZMod (2 ^ 11)) +
        (∑ k ∈ H, encodeString h.x.S k (G.coins (h.string keys k)) π : ℕ) else 0, { t' with locked := update t.locked τ true },
      if ∀ k ∈ H, Sums.Holds E G.P.T G.κ.1.x' k (E.eval G.P.T h.α) h.x.τ.2 h.c l' then h.mu :: l else l) := by
  simp only [sums, Sums.Code.serve, e, s, e', if_pos n]
  refine G.S.seq (run_matrices G.low_top ..) (G.S.same (G.S.map _ (G.S.seq (G.run_total ..) (G.S.seq (G.S.each fun k =>
    G.S.ite (fun _ => G.low_read _) fun _ => G.S.ret 0) (G.S.ret _)))) ?_)
  refine congrArg (fun f => (some f, _)) (funext fun π => ?_)
  exact if_congr Iff.rfl (congrArg _ (congrArg _ (sum_congr rfl fun k u => by simp only [if_pos u]))) rfl
theorem law_fall {i} (h : i ∉ t.fallen ∧ #t.fallen + 1 < G.n) :
    G.sums (.fall i) (t, l) = .pure (some (G.κ.2 i), { t with fallen := insert i t.fallen }, l) := by
  rw [sums, Sums.Code.serve, if_pos h]; rfl
theorem take_eq {H f} (h : ∀ p ∈ f, ∀ j ∈ H, p j ∉ t.taken) :
    t.take H f = some { t with taken := (f.flatMap fun p => H.toList.map p) ++ t.taken } := by
  refine if_pos fun z u => ?_
  obtain ⟨p, a, u⟩ := List.mem_flatMap.1 u; obtain ⟨j, b, rfl⟩ := List.mem_map.1 u
  exact h p a j (mem_toList.1 b)

/-! ## The judgement -/
/-- The left program on the table is simulated by the right program from the state t below. -/
def J (G : Scene E) (t : Low) (p : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) α) (p' : Below β) (post : α → β → Low → Prop) : Prop :=
  Sim (fun a b => post a b.1 b.2) (fixed G.left p) (lawWith G.right p' t)
variable {w : Low} {α' β' : Type} {p : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) α} {p' : Below β}
  {f : α → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) α'} {f' : β → Below β'} {post : α' → β' → Low → Prop}
theorem J.ret {a : α'} {b : β'} (h : post a b w) : G.J w (pure a) (pure b) post := Sim.pure h
theorem J.bind {mid} (h : G.J w p p' mid) (k : ∀ a b w', mid a b w' → G.J w' (f a) (f' b) post) : G.J w (p >>= f) (p' >>= f') post := by
  unfold J; rw [fixed_bind, lawWith_seq]; exact Sim.bind h fun a b m => k a b.1 b.2 m
theorem J.map {mid} {f : α → α'} {f' : β → β'} (h : G.J w p p' mid) (k : ∀ a b w', mid a b w' → post (f a) (f' b) w') :
    G.J w (f <$> p) (f' <$> p') post := h.bind fun a b w' m => .ret (k a b w' m)
theorem J.left {a} {q : Below β'} (h : G.L.run p a) (k : G.J w (f a) q post) : G.J w (p >>= f) q post := by
  unfold J; rw [fixed_bind, h, PMF.pure_bind]; exact k
theorem J.right {b w' q} (h : lawWith G.right p' w = .pure (b, w')) (k : G.J w' q (f' b) post) : G.J w q (p' >>= f') post := by
  unfold J; rw [lawWith_seq, h, PMF.pure_bind]; exact k
theorem J.both {a b} {post : α → β → Low → Prop} (h : G.L.run p a) (h' : (G.R w).run p' b) (k : post a b w) : G.J w p p' post := by
  unfold J; rw [h, h']; exact Sim.pure k
theorem J.draw (d : PMF α) {f' : α → Below β'} (k : ∀ a, G.J w (f a) (f' a) post) : G.J w (sample d >>= f) (sample d >>= f') post :=
  Sim.draw d fun a _ => k a
theorem J.shift [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (k : ∀ a, G.J w (f a) (f' (e a)) post) :
    G.J w (sample (unif α) >>= f) (sample (unif β) >>= f') post := Sim.equiv e k
theorem J.lost {post : α → β → Low → Prop} {q : α → Prop} (h : Leaves q p) (k : ∀ a, q a → ∀ b w', post a b w') : G.J w p p' post :=
  Sim.all fun a u b _ => k a (fixed_leaves h a u) ..
/-- The same code on both sides, where the left one reads the table and the right one its private oracles. -/
theorem J.shared {Z : Type} {V : Z → Type} {r : (z : Z) → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (V z)} {r' : (z : Z) → Below (V z)}
    (e : (z : Z) → V z) (h : ∀ z, G.L.run (r z) (e z)) (h' : ∀ z, (G.R w).run (r' z) (e z)) (q : Prog Z V α) :
    G.J w (q.via r) (q.via r') fun a b w' => a ∈ (fixed e q).support ∧ a = b ∧ w' = w := by
  induction q with
  | ret a => exact .ret ⟨(PMF.mem_support_pure_iff ..).2 rfl, rfl, rfl⟩
  | draw d k ih =>
    exact Sim.draw d fun a u => (ih a).mono fun _ _ m => ⟨(PMF.mem_support_bind_iff ..).2 ⟨a, u, m.1⟩, m.2⟩
  | ask z k ih => exact .left (h z) (.right (h' z) (ih _))
end Scene
end Graupel.Falls.Wide
