import Refine.Yedoma.Statement.Points
import Refine.Yedoma.Proof.Basics
import Refine.Mldsa.Proof.Scalar
/-! # Loops that write or append one word a turn, and residues as numbers -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust Refine.Yedoma.Points
open Common (q)
variable {σ : Type}

/-- A loop that writes place i at turn i, and reads there the first value. -/
theorem set_loop (val : σ → List U32) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (f : ℕ → ℕ) (b : Usize) (x : σ)
    (hb : b.val = (val x).length)
    (hs : ∀ (i : Usize) it it' y (h : i.val < (val x).length) (h' : i.val < (val y).length), nextOf it = ok (some i, it') →
      (val y)[i.val] = (val x)[i.val] →
      body (it, y) ⦃ r => ∃ y', r = cont (it', y') ∧ ∃ v : U32, val y' = (val y).set i.val v ∧ v.val = f i.val ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨0#usize, b⟩, x) ⦃ r => nats (val r) = (List.range (val x).length).map f ⦄ := by
  refine index_loop body (fun k y => (val y).length = (val x).length ∧ (∀ j (h : j < (val y).length), j < k → (val y)[j].val = f j) ∧
    ∀ j (h : j < (val y).length) (h' : j < (val x).length), k ≤ j → (val y)[j] = (val x)[j]) _ _ b x (by simp)
    ⟨rfl, fun j _ h => by simp at h, fun _ _ _ _ => rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' y (by omega) (by omega) e (h2 _ _ _ le_rfl)) ?_
    rintro _ ⟨y', rfl, v, hv, hf⟩
    refine ⟨y', rfl, by simp [hv, h0], fun j h hj => ?_, fun j h h' hj => ?_⟩
    · simp only [hv, List.getElem_set]
      split
      · next c => rw [← c]; exact hf
      · exact h1 j _ (by omega)
    · simp only [hv, List.getElem_set, if_neg (show i.val ≠ j by omega)]
      exact h2 j _ _ (by omega)
  · rintro it it' y e ⟨h0, h1, -⟩
    refine spec_mono (hd it it' y e) fun _ h => ⟨y, h, ?_⟩
    refine List.ext_getElem (by simp [nats, h0]) fun j h h' => ?_
    simp only [nats, List.getElem_map, List.getElem_range]
    exact h1 j _ (by simp at h'; omega)

/-- A loop that appends one word a turn. -/
theorem push_loop (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32))) (f : ℕ → ℕ)
    (b : Usize) (x : alloc.vec.Vec U32) {n : ℕ} (hb : b.val = n)
    (hs : ∀ (i : Usize) it it' (y : alloc.vec.Vec U32), i.val < n → nextOf it = ok (some i, it') → y.val.length = x.val.length + i.val →
      body (it, y) ⦃ r => ∃ y', r = cont (it', y') ∧ ∃ v : U32, y'.val = y.val ++ [v] ∧ v.val = f i.val ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨0#usize, b⟩, x) ⦃ r => nats r.val = nats x.val ++ (List.range n).map f ⦄ := by
  subst hb
  refine index_loop body (fun k y => nats y.val = nats x.val ++ (List.range k).map f) _ _ b x (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e h
    refine spec_mono (hs i it it' y hi e (by simpa [nats] using congrArg List.length h)) ?_
    rintro _ ⟨y', rfl, v, hv, hf⟩
    refine ⟨y', rfl, ?_⟩
    rw [hv, List.range_succ, List.map_append, ← List.append_assoc, ← h]
    simp [nats, hf]
  · exact fun it it' y e h => spec_mono (hd it it' y e) fun _ r => ⟨y, r, h⟩

theorem of_cast {r n : ℕ} (h : r < Fips204.q) (e : (r : Fips204.Fq) = n) : r = n % q := by
  have := (ZMod.natCast_eq_natCast_iff' r n _).1 e
  rwa [Nat.mod_eq_of_lt h] at this
theorem ring_add (a b : U32) (ha : a.val < q) (hb : b.val < q) : mldsa.ring.add a b ⦃ r => r.val = (a.val + b.val) % q ⦄ :=
  spec_mono (Mldsa.add_spec a b ha hb) fun _ h => of_cast h.1 (by rw [h.2]; simp)
theorem ring_mul (a b : U32) (ha : a.val < q) (hb : b.val < q) : mldsa.ring.mul a b ⦃ r => r.val = a.val * b.val % q ⦄ :=
  spec_mono (Mldsa.mul_spec a b ha hb) fun _ h => of_cast h.1 (by rw [h.2]; simp)
theorem ring_sub (a b : U32) (ha : a.val < q) (hb : b.val < q) : mldsa.ring.sub a b ⦃ r => r.val = (a.val + q - b.val) % q ⦄ :=
  spec_mono (Mldsa.sub_spec a b ha hb) fun _ h => of_cast h.1 (by
    rw [h.2, Nat.cast_sub (by omega), Nat.cast_add, show ((q : ℕ) : Fips204.Fq) = 0 from ZMod.natCast_self _]; ring)
theorem q_pos : 0 < q := by decide
theorem q_eq : q = 8380417 := rfl

theorem given_eq {α : Type} {p : Prop} {a b : α} : given p a = some b ↔ p ∧ a = b := by
  unfold given; split <;> simp [*]
theorem under_nats {m : ℕ} {l : List U32} (h : Under m (nats l)) (i : ℕ) (hi : i < l.length) : l[i].val < m :=
  h _ (List.mem_map_of_mem (List.getElem_mem hi))
@[simp] theorem nats_length (l : List U32) : (nats l).length = l.length := by simp [nats]
theorem nats_get (l : List U32) (i : ℕ) (hi : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, hi]
/-- A list by its entries. -/
theorem as_range (l : List ℕ) : l = (List.range l.length).map (l[·]!) :=
  List.ext_getElem (by simp) fun j h _ => by simp [h]
theorem mapM_some {α β : Type} [Inhabited α] [Inhabited β] {g : α → Option β} {l : List α} {m : List β} (h : l.mapM g = some m) :
    m.length = l.length ∧ ∀ i < l.length, g l[i]! = some m[i]! := by
  induction l generalizing m with
  | nil => simp at h; subst h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, m', hm, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hm
    refine ⟨by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using h2 i (by simpa using hi)

end Refine.Yedoma.Proof.Batch
