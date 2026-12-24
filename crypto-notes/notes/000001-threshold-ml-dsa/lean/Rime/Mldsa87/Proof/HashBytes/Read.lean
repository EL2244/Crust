import Rime.Mldsa87.Proof.HashBytes.One
import Rime.Mldsa87.Proof.HashBytes.Plan
import Rime.Mldsa87.Proof.HashBytes.ReadShape
open Common
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G}
theorem headed_frame {k : ℕ} (hk : k < 71) {p : List Bytes} (hp : p ≠ []) : Headed (frame (head k) p) :=
  ⟨by
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hp
    simp only [frame_eq, List.flatMap_cons, List.length_append, (heads_apart k hk).1, le64_length]; omega,
  head k, List.mem_append_left _ (by
    rw [head, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < heads.length from hk)]; exact List.getElem_mem _),
    by rw [frame_eq, ← (heads_apart k hk).1, List.take_left]⟩
theorem input_long (w : Wire G) (hp : w.pre.length ≤ 16) {x : Point G} (h : Sized x) : 64 < (input w x).length := by
  have e (s : String) : (ascii s).length = s.length := by simp [ascii, String.length_toList]
  have f (s : String) (y : Bytes) (p : List Bytes) (l : s.length ≤ 64) : 64 < (frame s (y :: p)).length := by
    simp only [frame, List.flatMap_cons, List.length_append, e, List.length_replicate, le64_length]; omega
  cases x <;> first
    | exact h.elim
    | exact f _ _ _ (by decide)
    | exact f _ _ _ (by rw [String.length_append]; exact (Nat.add_le_add_right hp _).trans (by decide))
theorem headed_key {w : Wire G} (hp : w.pre.length ≤ 16) {x : Point G} (h : Sized x) {k : ℕ} (hk : k < 71) {p : List Bytes}
    (e : input w x = frame (head k) p) : Headed (input w x) := by
  refine e ▸ headed_frame hk ?_
  rintro rfl
  have := input_long w hp h
  rw [e, frame_eq, List.flatMap_nil, List.append_nil, (heads_apart k hk).1] at this; omega
theorem sound_of (C : Coding T) (one : Set.InjOn (Sum.elim (input C.w) C.input)
      {x | Sum.elim Sized C.sized x ∧ (Sum.elim (input C.w) C.input x).length < 2 ^ 64})
    (key : ∀ x, Sized x → Headed (input C.w x)) (session : ∀ x, Headed (C.input x))
    (big : 100 + 5888 * (pieceSets G).length + 32 * G.width ≤ C.L) (out : 256 ≤ C.L)
    (packs : ∀ x, Packs (T.law x) (C.read · x) (C.pack x) C.L) (count : ∀ x, Countable (T.A x)) : C.Sound := by
  have all (z : Ora T) (h : ∀ rho, z ≠ .a rho) : Packs z.law (C.reading · z) (C.packing z) C.L := by
    cases z with
    | h x => exact packs_pt big x
    | a rho => exact absurd rfl (h rho)
    | s x => exact packs x
    | f y => exact packs_one out
  refine ⟨?_, ?_, fun z a r h => (all z h).back _ a (at_fill ((all z h).short a) r), fun z a h => (all z h).short a,
    fun z h => (all z h).law, count⟩
  · rintro (x | _ | x | _) hx (y | _ | y | _) hy e <;> try first | exact hx.elim | exact hy.elim
    · exact congrArg _ (Sum.inl.inj (one (x₁ := .inl x) (x₂ := .inl y) hx hy e))
    · exact absurd (one (x₁ := .inl x) (x₂ := .inr y) hx hy e) nofun
    · exact absurd (one (x₁ := .inr x) (x₂ := .inl y) hx hy e) nofun
    · exact congrArg _ (Sum.inr.inj (one (x₁ := .inr x) (x₂ := .inr y) hx hy e))
  · rintro (x | _ | x | _) hx
    exacts [key x hx.1, hx.elim, session x, hx.elim]
theorem sound_from (C : Coding T) (f : C.w.Fits) (hn : G.n ≤ 8) (hp : C.w.pre.length ≤ 16) {b : ℕ} (hb : 16 ≤ b) (ok : ℕ → Prop)
    (key : ∀ x, Sized x → (no b x < 71 ∧ ¬ ok (no b x)) ∧ ∃ p, input C.w x = frame (head (no b x)) p) (ns : T.P → ℕ)
    (session : ∀ x, (ns x < 71 ∧ ok (ns x)) ∧ ∃ p, p ≠ [] ∧ C.input x = frame (head (ns x)) p)
    (inj : ∀ x y, C.sized x → C.sized y → ns x = ns y → (C.input x).length < 2 ^ 64 → C.input x = C.input y → x = y)
    (big : 256 + 5888 * (pieceSets G).length + 32 * G.width ≤ C.L)
    (packs : ∀ x, Packs (T.law x) (C.read · x) (C.pack x) C.L) (count : ∀ x, Countable (T.A x)) : C.Sound := by
  refine sound_of C ?_ (fun x s => ?_) (fun x => ?_) (by omega) (by omega) packs count
  · rintro (x | x) ⟨sx, lx⟩ (y | y) ⟨sy, -⟩ e
    · obtain ⟨a, p, u⟩ := key x sx; obtain ⟨c, q, v⟩ := key y sy
      rw [key_inj f hn b hb sx sy (same_head a.1 c.1 (u.symm.trans (e.trans v))) lx e]
    · obtain ⟨a, p, u⟩ := key x sx; obtain ⟨c, q, -, v⟩ := session y
      exact (a.2 (same_head a.1 c.1 (u.symm.trans (e.trans v)) ▸ c.2)).elim
    · obtain ⟨a, p, -, u⟩ := session x; obtain ⟨c, q, v⟩ := key y sy
      exact (c.2 (same_head a.1 c.1 (u.symm.trans (e.trans v)) ▸ a.2)).elim
    · obtain ⟨a, p, -, u⟩ := session x; obtain ⟨c, q, -, v⟩ := session y
      rw [inj x y sx sy (same_head a.1 c.1 (u.symm.trans (e.trans v))) lx e]
  · obtain ⟨a, p, u⟩ := key x s; exact headed_key hp s a.1 u
  · obtain ⟨a, p, n, u⟩ := session x; exact u ▸ headed_frame a.1 n
end Rime.Mldsa87.Whole
