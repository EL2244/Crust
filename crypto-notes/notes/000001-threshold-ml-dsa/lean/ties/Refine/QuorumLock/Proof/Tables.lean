import Refine.QuorumLock.Proof.Basics
/-! # Outside calls that read the tables of the hiding game -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Function
open quorum_lock (Params Ext)

theorem extend_meets {α β γ : Type} (f : α → β) (g : α → γ) (e : β → γ) (Q : γ → Prop) (hg : ∀ a, Q (g a)) (he : ∀ b, Q (e b))
    (b : β) : Q (extend f g e b) := by
  classical
  rw [extend_def]; split
  exacts [hg _, he _]

/-- Outside calls that play given functions. -/
theorem exists_calls {F : Type} [Field F] (U : F) {p : Params} (v : Valid p) (H : Hashes F)
    (ht : ∀ d s i j y, (H.tag d s i j y).length = p.tag.val) (hp : ∀ d s i y, (H.pad d s i y).length = p.payload.val)
    (c : alloc.vec.Vec Elem) (a : Digest → Std.Array Elem 5#usize) :
    ∃ X : Ext, Plays U X p H ∧ (∀ s i n, X.hash_coefficients s i n = ok c) ∧ ∀ d, X.hash_multipliers d = ok (a d) := by
  have := v.payload; have := v.tag
  exact ⟨{ hash_coefficients := fun _ _ _ => ok c
           hash_digest := fun i m => ok (H.digest i m.val)
           hash_multipliers := fun d => ok (a d)
           hash_salt := fun s i d x => ok (H.salt s i.val d x.val)
           hash_tag := fun d s i j a _ => ok (.from (H.tag d s i.val j.val (elem U a)) (by rw [ht]; scalar_tac))
           hash_check := fun d s i a => ok (H.check d s i.val (elem U a))
           hash_pad := fun d s i a _ => ok (.from (H.pad d s i.val (elem U a)) (by rw [hp]; scalar_tac)) },
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun d s i j a _ => (spec_ok _).2 (by simp [ht]), fun _ _ _ _ _ => rfl,
      fun d s i a _ => (spec_ok _).2 (by simp [hp])⟩, fun _ _ _ => rfl, fun _ => rfl⟩

variable {P : _root_.QuorumLock.Params}

/-- All strings of a reading have one length. -/
theorem Reading.one_length (R : Reading P) (a b : P.Payload) : (R.string a).length = (R.string b).length := by
  have le : ∀ a b : P.Payload, (R.string a).length ≤ (R.string b).length := fun a b => by
    have := congrArg List.length (R.add (a - b) b)
    rw [sub_add_cancel] at this
    rw [this]; simp [xor]
  exact le_antisymm (le a b) (le b a)

theorem Reading.Fills.unique {R : Reading P} {p : Params} {x x' y} (hx : R.string.Injective) (h : R.Fills p x y)
    (h' : R.Fills p x' y) : x = x' := by
  obtain ⟨-, k, e⟩ := h
  obtain ⟨-, k', e'⟩ := h'
  have := R.one_length x x'
  rw [e, e', List.length_append, List.length_append, List.length_replicate, List.length_replicate] at this
  exact hx (by rw [e, e', show k = k' by omega])

theorem tables_play' : TablesPlay := by
  intro P U R p D v hK ⟨hi, hs, ha, hx, hlen, onto⟩
  refine ⟨fun w => ?_, fun msg S hS => ?_⟩
  swap
  · have : Nonempty (P.Slot × P.Msg) := ⟨R.names (.repeat _ 0#u8)⟩
    exact ⟨_, hS.leftInvOn_invFunOn⟩
  have := v.tag
  choose word hw hw' using onto
  have hn : Injective fun i => R.index i + 1 := fun i j h => hi (Nat.succ_injective h)
  let at₁ := Prod.map R.salt fun i => R.index i + 1
  let at₂ (t : {t : (P.Seed × P.Party) × P.Payload × List U8 // R.Fills p t.2.1 t.2.2}) :=
    (R.seed t.1.1.1, R.index t.1.1.2 + 1, t.1.2.2)
  have i₁ : Injective at₁ := ha.prodMap hn
  have i₂ : Injective at₂ := by
    rintro ⟨⟨⟨σ, i⟩, x, y⟩, h⟩ ⟨⟨⟨σ', i'⟩, x', y'⟩, h'⟩ e
    obtain ⟨e1, e2, rfl⟩ : R.seed σ = R.seed σ' ∧ R.index i + 1 = R.index i' + 1 ∧ y = y' := by simpa [at₂] using e
    obtain rfl := hs e1
    obtain rfl := hn e2
    obtain rfl : x = x' := h.unique hx h'
    rfl
  let table (k : P.Kind) (d : Digest) (s : Salt) (i : ℕ) (y : P.F) : List U8 :=
    extend at₁ (fun t => R.entry w d t.1 t.2 k y) (fun _ => R.string 0) (s, i)
  let Long (l : List U8) := 32 ≤ l.length ∧ p.payload.val ≤ l.length
  have len : ∀ k d s i y, Long (table k d s i y) := fun k d s i y =>
    extend_meets _ _ _ Long (fun _ => hlen _) (fun _ => hlen _) _
  have read : ∀ k d σ i y, table k d (R.salt σ) (R.index i + 1) y = R.entry w d σ i k y :=
    fun k d σ i y => i₁.extend_apply _ _ (σ, i)
  let H : Hashes P.F :=
    { digest := D
      salt := fun σ i d x => extend at₂
        (fun t => R.salt (w.T (.inl ((R.names d).1, t.1.1.1, t.1.1.2, (R.names d).2, t.1.2.1))).1) (fun _ => R.salt default) (σ, i, x)
      tag := fun d s i j y =>
        (extend (fun j => R.index j + 1) (fun j => table (.inl j) d s i y) (fun _ => R.string 0) j).take p.tag.val
      check := fun d s i y => .from ((table (.inr (.inl ())) d s i y).take 24) (by have := (len (.inr (.inl ())) d s i y).1; simp; omega)
      pad := fun d s i y => (table (.inr (.inr ())) d s i y).take p.payload.val }
  obtain ⟨X, h1, -, h2⟩ := exists_calls U v H
    (fun d s i j y => List.length_take_of_le (this.trans (extend_meets _ _ _ Long (fun _ => len ..) (fun _ => hlen _) _).1))
    (fun d s i y => List.length_take_of_le (len ..).2) (.new _)
    fun d => .from (List.ofFn fun k : Fin 5 => word (if h : k.val < P.K then w.H (R.names d) ⟨k, h⟩ else 0)) (by simp)
  refine ⟨X, H, h1, rfl, fun d => ⟨?_, fun σ i x y h => by dsimp only [H]; exact i₂.extend_apply _ _ ⟨((σ, i), x, y), h⟩,
    fun σ i j y => ?_,
    fun σ i y => ?_, fun σ i y => congrArg _ (read ..)⟩⟩
  · rw [Mults, h2, spec_ok]
    intro k
    have hk : k.val < 5 := by omega
    rw [getElem!_pos _ k.val (by simpa using hk)]
    simp only [Std.Array.from_val, List.getElem_ofFn, hw, hw', dif_pos k.isLt, true_and]
  · simp only [H, hn.extend_apply, read]
  · simp only [H, Std.Array.from_val, read]

end Refine.QuorumLock
