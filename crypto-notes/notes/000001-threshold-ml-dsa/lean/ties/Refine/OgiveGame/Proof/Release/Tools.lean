import Refine.OgiveGame.Proof.Release.Stock
import Refine.OgiveGame.Proof.Claim
/-! # Strings of bits, choice, and the value of a step of the front -/
noncomputable section
namespace Refine.Ogive.Play.Release
open Classical Function Common
open Common.Hop
open Rust (le number)
open _root_.Ogive (Hash Bits Ora Code)
variable {n : ℕ} {α β σ Q : Type}

theorem bits_length (x : Bits n) : (bits x).length = (n + 7) / 8 := by simp [bits]
theorem bits_at (x : Bits n) (e : ℕ) : bitAt (bits x) e = if h : e < n then decide (x ⟨e, h⟩ = 1) else false := by
  rw [bits, bitAt_bitString]
  split
  · rw [List.getD_eq_getElem _ _ (by simpa)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]
theorem bits_inj {x y : Bits n} (h : bits x = bits y) : x = y := funext fun e => by
  have := congrArg (bitAt · e) h
  simp only [bits_at, e.2, dif_pos, Fin.eta, decide_eq_decide] at this
  rcases Scores.two_cases (x e) with a | a <;> rcases Scores.two_cases (y e) with b | b <;> simp_all
theorem bits_of {b : Bytes} (h : 8 * b.length = n) : ∃ x : Bits n, b = bits x :=
  ⟨fun e => if bitAt b e then 1 else 0, bits_ext (by rw [bits_length]; omega) fun e => by
    rw [bits_at]
    split
    · cases bitAt b e <;> simp
    · exact bitAt_high b (by omega)⟩
theorem bitAt_xor {a b : Bytes} (h : a.length = b.length) (e : ℕ) : bitAt (xor a b) e = (bitAt a e ^^ bitAt b e) := by
  by_cases c : e / 8 < a.length
  · have k (x y : Fin 256) : (x.val ^^^ y.val) % 256 = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
    rw [bitAt, bitAt, bitAt, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ c, List.getD_eq_getElem _ _ (h ▸ c)]
    simp [xor, k]
  · rw [bitAt_high _ (by simp; omega), bitAt_high _ (by omega), bitAt_high _ (by omega)]; rfl
theorem bits_add (x y : Bits n) : xor (bits x) (bits y) = bits (x + y) :=
  bits_ext (by simp [bits_length]) fun e => by
    rw [bitAt_xor (by simp [bits_length]), bits_at, bits_at, bits_at]
    split
    · rename_i h
      rw [Pi.add_apply]
      rcases Scores.two_cases (x ⟨e, h⟩) with a | a <;> rcases Scores.two_cases (y ⟨e, h⟩) with b | b <;> rw [a, b] <;> decide
    · rfl
theorem anyOf_some {p : α → Prop} {x} (h : anyOf p = some x) : p x := by
  unfold anyOf at h
  split at h
  · rename_i c; exact Option.some.inj h ▸ c.choose_spec
  · cases h
theorem anyOf_none {p : α → Prop} (h : anyOf p = none) (x) : ¬ p x := fun c => by
  rw [anyOf, dif_pos ⟨x, c⟩] at h; cases h
theorem hashOf_bits (d : Hash) : hashOf (bits d) = d := by
  cases e : anyOf (bits · = bits d : Hash → Prop) with
  | none => exact absurd rfl (anyOf_none e d)
  | some x => rw [hashOf, e]; exact bits_inj (anyOf_some (p := (bits · = bits d)) e)
/-- A byte and the rest, from place 16 on. -/
theorem head_byte {b rest : Bytes} {k : ℕ} (hk : k < 2 ^ 8) (h : b.drop 16 = le 1 k ++ rest) : num b 16 1 = k ∧ b.drop 17 = rest := by
  refine ⟨?_, ?_⟩
  · rw [num, Fips204.part, h, List.take_left' (Rust.le_length ..), Rust.number_le]; omega
  · rw [show 17 = 16 + 1 from rfl, ← List.drop_drop, h, List.drop_left' (Rust.le_length ..)]
theorem split_byte {b : Bytes} (h : 17 ≤ b.length) : num b 16 1 < 2 ^ 8 ∧ b.drop 16 = le 1 (num b 16 1) ++ b.drop 17 := by
  refine ⟨num_lt b 16 1, ?_⟩
  rw [num, Fips204.part, List.drop_eq_getElem_cons (by omega : 16 < b.length)]
  generalize b[16] = x
  simp [number, le]

variable {f : Shape} {Y : Setup f} {R : Q → Type} (g : Y.Tables) (h : (x : Ora f Y.Γ ⊕ Q) → σ → Code f Y.Γ (Two Ora.Reply R x × σ))
/-- The value of a program of the front on the model's answers. -/
def ev (p : Below Y R α) (s : σ) : α × σ := eval g (p.serve h s)
theorem ev_pure (a : α) (s : σ) : ev g h (pure a) s = (a, s) := rfl
theorem ev_send (x : Q) (s : σ) : ev g h (send x) s = eval g (h (.inr x) s) := by
  show eval g (h (.inr x) s >>= fun r => pure (r.1, r.2)) = _
  rw [eval_bind]; rfl
theorem ev_bind (p : Below Y R α) (k : α → Below Y R β) (s : σ) : ev g h (p >>= k) s = ev g h (k (ev g h p s).1) (ev g h p s).2 := by
  show ev g h (p.bind k) s = _
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih _ _
  | ask z k' ih =>
    have e : ev g h (.ask z k') s = ev g h (k' (eval g (h z s)).1) (eval g (h z s)).2 := eval_bind g (h z s) _
    rw [e]
    exact (eval_bind g (h z s) _).trans (ih _ _)
/-- A move whose reply is written with no further call. -/
theorem ev_reply (N : Keeper) (x : Q) (r : R x → Option α) (next : α → Bytes × Keeper) (s : σ) (p : Below Y R (Option α))
    (e : ev g h p s = (r (eval g (h (.inr x) s)).1, (eval g (h (.inr x) s)).2)) :
    ev g h (onReply N p fun y => pure (next y)) s = ((r (eval g (h (.inr x) s)).1).elim (none, N) fun y => (some (next y).1, (next y).2),
      (eval g (h (.inr x) s)).2) := by
  rw [onReply, ev_bind, e]
  cases r _ <;> rfl
/-- The notes name the same list. -/
theorem takeOut_bare (l : List Listing) (id : Bytes) :
    takeOut (l.map bareL) (·.id = id) = (takeOut l (·.id = id)).map fun x => (bareL x.1, x.2.map bareL) := by
  simp only [takeOut, List.find?_map, Option.map_map, List.eraseP_map]; rfl
theorem bare_free (K : Keeper) (l : Listing) (m : ℕ) : { bare K with free := (bare K).free ++ (bareL l).attempts.drop m } =
    bare { K with free := K.free ++ l.attempts.drop m } := by simp only [bare, bareL, List.map_append, List.map_drop]
theorem pool_bare (K : Keeper) (id : Bytes) : (bare K).pool id = K.pool id := by
  simp only [Keeper.pool, bare, List.findIdx?_map]; rfl
end Refine.Ogive.Play.Release
