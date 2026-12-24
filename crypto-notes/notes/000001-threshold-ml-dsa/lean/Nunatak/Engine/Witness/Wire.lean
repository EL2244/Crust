import Nunatak.Engine.Proof.Wire.Step
/-! # Witnesses for the link as bytes

A code exists for every field and tag. With fixed functions for the oracles and the pads, the bytes of a body pass at the other
end of its link and give that body, so honest runs go through. And as a control, if the MAC ignores what it reads, a network
that knows a body changes its bytes into those of any other body of the same length, and the other end takes it: the MAC is
what the claim rests on. -/
noncomputable section
namespace Nunatak.Engine.Wire.Witness
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ}

/-! ## A code -/
theorem length_foldl {α β : Type} (f : List α → β → α) (l : List β) (acc : List α) :
    (l.foldl (fun acc o => acc ++ [f acc o]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons o l ih => simp [ih]; omega
/-- An honest signer's next body holds at most 31 halves. -/
theorem next_short (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (fun b => b.halves.length ≤ 31) (I.nextBody P st) := by
  have tot : I.total ≤ 31 := by unfold Inputs.total Inputs.nonceOpenings; split <;> omega
  have short : ∀ (p : ℕ → Bool) (f : List (Opening .commit) → ℕ → Opening .commit),
      (((List.range I.total).filter p).foldl (fun acc o => acc ++ [f acc o]) []).length ≤ 31 := fun p f => by
    rw [length_foldl]; have := List.length_filter_le p (List.range I.total); simp at this ⊢; omega
  unfold Inputs.nextBody
  refine leaves_any _ fun gs => leaves_any _ fun first => leaves_any _ fun level => ?_
  exact leaves_ite (fun _ => leaves_any _ fun _ => short _ _) fun _ => short _ _
/-- A body with at most 31 halves, as a value of a finite type. -/
abbrev Packed (F : Field₂) := Option (F.E × FinalPair F) × Fin 32 × (Fin 31 → Opening .commit) × Option (F.E × F.E) ×
  Option (LevelVals F) × Option B32
def pack (b : Body F) : Packed F :=
  (b.first, ⟨b.halves.length % 32, Nat.mod_lt _ (by norm_num)⟩, fun i => b.halves.getD i 0, b.coin, b.level, b.fin)
theorem pack_inj {b b' : Body F} (h : b.halves.length ≤ 31) (h' : b'.halves.length ≤ 31) (e : pack b = pack b') : b = b' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := b
  obtain ⟨b1, b2, b3, b4, b5⟩ := b'
  simp only [pack, Prod.mk.injEq, Fin.mk.injEq] at e h h'
  obtain ⟨rfl, e2, e3, rfl, rfl, rfl⟩ := e
  have l : a2.length = b2.length := by omega
  have : a2 = b2 := List.ext_getElem l fun i h1 h2 => by
    have := congrFun e3 ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  rw [this]
instance : Fintype (Packed F) := inferInstance
theorem into_bytes (α : Type) [Fintype α] [Nonempty α] : ∃ N, 0 < N ∧ Nonempty (α ↪ (Fin N → Fin 256)) :=
  ⟨Fintype.card α, Fintype.card_pos, Embedding.nonempty_of_card_le (by
    simpa using (Nat.lt_pow_self (by norm_num : 1 < 256)).le)⟩
/-- **A code exists**, for every field of the checks and every tag on `η`. -/
theorem code_exists (F : Field₂) (M : EtaMac) : ∃ L, Nonempty (Code F M L) := by
  obtain ⟨N, pos, ⟨e⟩⟩ := into_bytes (Packed F)
  obtain ⟨d⟩ : Nonempty (B64 ↪ (Fin 64 → Fin 256)) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      show 256 = 2 ^ 8 from rfl, ← pow_mul])
  let enc : Body F → Bytes := fun b => List.ofFn (e (pack b))
  refine ⟨N + 32, ⟨⟨fun _ _ _ => enc, fun _ _ _ x => if h : ∃ b, b.halves.length ≤ 31 ∧ enc b = x then some h.choose else none,
    fun g => List.ofFn (d g), fun g g' h => d.injective (List.ofFn_injective h), by simp, fun _ _ _ => dif_neg ?_,
    fun I P st _ => leaves_mono (next_short I P st) fun b hb => ⟨?_, by simp [enc], by simp [enc]⟩⟩⟩⟩
  · rintro ⟨b, -, h⟩
    have := congrArg List.length h; simp [enc] at this; omega
  · have h : ∃ b', b'.halves.length ≤ 31 ∧ enc b' = enc b := ⟨b, hb, rfl⟩
    exact (dif_pos h).trans (congrArg some (pack_inj h.choose_spec.1 hb (e.injective (List.ofFn_injective h.choose_spec.2))))

/-! ## The two ends of a link, with fixed functions -/
variable (C : Code F M L) (H : (y : Hash) → y.Reply) (k : B32) (P : Sid → Signer → Fin 1025 → Fin L → Fin 256)
/-- The bytes that carry `m` with the tag `t` on the link `v`. -/
def carry (v : View F) (m : Bytes) (t : Tag) : Bytes :=
  addPad (m ++ List.ofFn t) (P (H (.name v.sid (C.transcript v))) v.me (toIndex v.mine.length))
/-- The link `w` is the other end of `v`, and has taken all that `v` sent. -/
structure Ends (v w : View F) : Prop where
  (sid : w.sid = v.sid) (plan : w.plan = v.plan) (me : w.me = 1 - v.me) (gs : w.gs = v.gs) (mine : w.mine = v.theirs)
  (theirs : w.theirs = v.mine) (count : v.mine.length < 1024)
theorem unwrap_carry {v w : View F} (e : Ends v w) (m : Bytes) (t : Tag) (fit : m.length + 32 ≤ L) :
    unwrap (Q := Empty) (R := fun _ => Unit) C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) w (carry C H P v m t) =
      pure (if t = H (.mac k v.me (C.transcript v ++ m)) then C.dec v.plan v.me (placeAfter v.mine) m else none) := by
  have l : (m ++ List.ofFn t).length = m.length + 32 := by simp
  have l' : (carry C H P v m t).length = m.length + 32 := by rw [carry, length_addPad (by omega), l]
  have me : 1 - w.me = v.me := by rw [e.me, sub_sub_cancel]
  unfold unwrap
  rw [if_pos ⟨e.theirs ▸ e.count, by omega, by omega⟩, l', transcript_mirror C e.plan e.me e.gs e.mine e.theirs, me, e.sid, e.theirs,
    e.plan]
  simp only [pure_bind]
  rw [carry, addPad_addPad (l ▸ fit), Nat.add_sub_cancel, List.take_left' rfl, List.drop_left' rfl]
  simp only [List.ofFn_inj]
/-- **An honest body passes.** The bytes that wrap a body which decodes to itself and fits give that body at the other end. -/
theorem round_trip {v w : View F} (e : Ends v w) (b : Body F)
    (dec : C.dec v.plan v.me (placeAfter v.mine) (C.enc v.plan v.me (placeAfter v.mine) b) = some b)
    (fit : (C.enc v.plan v.me (placeAfter v.mine) b).length + 32 ≤ L) :
    (wrap (Q := Empty) (R := fun _ => Unit) C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) v b >>=
      unwrap C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) w) = pure (some b) :=
  (unwrap_carry C H k P e _ _ fit).trans (by rw [if_pos rfl, dec])
/-- The network's change: the sum of two plain bodies, added to the bytes. -/
def change (x m m' : Bytes) : Bytes := List.zipWith (· ^^^ ·) x (List.zipWith (· ^^^ ·) m m' ++ List.replicate 32 0)
theorem change_carry (v : View F) {m m' : Bytes} (t : Tag) (h : m'.length = m.length) (fit : m.length + 32 ≤ L) :
    change (carry C H P v m t) m m' = carry C H P v m' t := by
  refine List.ext_getElem (by simp [change, carry, addPad, h]) fun i h1 h2 => Fin.ext ?_
  simp only [change, carry, addPad, List.getElem_zipWith, List.getElem_append, List.length_zipWith, h, min_self, xor_val]
  split
  · simp only [List.getElem_zipWith, xor_val]
    rw [Nat.xor_comm (m[i]).val, Nat.xor_assoc, Nat.xor_xor_cancel_left, Nat.xor_comm]
  · rw [List.getElem_replicate]; simp
/-- **The control.** If the MAC is one constant, the changed bytes of one body pass as another body of the same length. -/
theorem forged {v w : View F} (e : Ends v w) (t : Tag) (const : ∀ k i x, H (.mac k i x) = t) (b b' : Body F)
    (len : (C.enc v.plan v.me (placeAfter v.mine) b').length = (C.enc v.plan v.me (placeAfter v.mine) b).length)
    (dec : C.dec v.plan v.me (placeAfter v.mine) (C.enc v.plan v.me (placeAfter v.mine) b') = some b')
    (fit : (C.enc v.plan v.me (placeAfter v.mine) b).length + 32 ≤ L) :
    (wrap (Q := Empty) (R := fun _ => Unit) C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) v b >>= fun x =>
      unwrap C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) w
        (change x (C.enc v.plan v.me (placeAfter v.mine) b) (C.enc v.plan v.me (placeAfter v.mine) b'))) = pure (some b') := by
  have wr : wrap (Q := Empty) (R := fun _ => Unit) C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) v b =
      pure (carry C H P v _ (H (.mac k v.me (C.transcript v ++ C.enc v.plan v.me (placeAfter v.mine) b)))) := rfl
  rw [wr, pure_bind]
  rw [change_carry C H P v _ len fit, unwrap_carry C H k P e _ _ (len ▸ fit), const, const, if_pos rfl, dec]
end Nunatak.Engine.Wire.Witness
