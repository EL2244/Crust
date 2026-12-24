import Refine.OgiveGame.Proof.Readable.Points
/-! # Functions that read a table exist -/
noncomputable section
namespace Refine.Ogive.Play.Reading
open Classical Finset Function Common
open Rust (le number fix le_length)
open Refine.Mldsa (read)
open _root_.Ogive (Keyed Bits Hash)
variable {f : Shape} {Y : Setup f}

/-- The cell reads F under the name of the key of i and l, at this purpose, counter and label. -/
inductive Keys : Keyed Y.Γ → Y.Party → Y.Party → ℕ → ℕ → Hash → Prop
  | tag i x : Keys (.tag i x) i i TAG 0 x
  | pool G x i l : G = {i, l} → Keys (.pool G x) i l POOL 0 x
  | gate l m x c : c = l.val + 1 → Keys (.gate l m x) l m GATE c x
  | «seal» l m x c : c = l.val + 1 → Keys (.seal l m x) l m SEAL c x
  | link l m x c : c = l.val + 1 → Keys (.link l m x) l m LINK c x
theorem name_inj (fit : Y.Fit) {i l i' l' : Y.Party} (h : keyName (i + 1) (l + 1) = keyName (i' + 1) (l' + 1)) :
    i = i' ∧ l = l' ∨ i = l' ∧ l = i' := by
  have := fit.small; have : i.val < Y.N := i.2; have : l.val < Y.N := l.2; have : i'.val < Y.N := i'.2; have : l'.val < Y.N := l'.2
  obtain ⟨h, -⟩ := List.append_inj h (by simp)
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  rw [two_inj (by omega) (by omega)] at a b
  simp only [Fin.ext_iff]
  omega
theorem Keys.one (fit : Y.Fit) {z z' : Keyed Y.Γ} {i l i' l' u c x} (h : Keys z i l u c x) (h' : Keys z' i' l' u c x)
    (e : keyName (i + 1) (l + 1) = keyName (i' + 1) (l' + 1)) : z = z' := by
  have k := name_inj fit e
  cases h <;> cases h' <;> subst_vars
  · rw [k.elim (·.1) (·.1)]
  · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, by rw [pair_comm]]
  all_goals
    obtain rfl : i = i' := Fin.ext (by omega)
    rw [k.elim (·.2) fun k => k.2.trans k.1]
/-- The bytes of the value of a cell. -/
def value : (z : Keyed Y.Γ) → z.Ans → Bytes
  | .tag .., v | .gate .., v => bits (n := 384) v
  | .pool .., v | .seal .., v | .link .., v | .common .., v => bits (n := 256) v
  | .mask .., _ | .number .., _ | .piece .., _ => []
theorem some_prf (fit : Y.Fit) (c : (z : Keyed Y.Γ) → z.Ans) : ∃ F : Rime.Prf, ∀ z i l u k x, Keys z i l u k x →
    F (fix 32 (keyName (i + 1) (l + 1))) u k (fix 64 (bits x)) = fix 136 (value z (c z)) := by
  let P (key u k lab) (y : Keyed Y.Γ × Y.Party × Y.Party × Hash) : Prop :=
    Keys y.1 y.2.1 y.2.2.1 u k y.2.2.2 ∧ key = fix 32 (keyName (y.2.1 + 1) (y.2.2.1 + 1)) ∧ lab = fix 64 (bits y.2.2.2)
  refine ⟨fun key u k lab => if e : ∃ y, P key u k lab y then fix 136 (value e.choose.1 (c e.choose.1)) else 0, fun z i l u k x o => ?_⟩
  have e : ∃ y, P (fix 32 (keyName (i + 1) (l + 1))) u k (fix 64 (bits x)) y := ⟨(z, i, l, x), o, rfl, rfl⟩
  simp only [dif_pos e]
  obtain ⟨a, b, d⟩ := e.choose_spec
  have fx {n} {s t : Bytes} (hs : s.length = n) (ht : t.length = n) (h : fix n s = fix n t) : s = t := by
    rw [← Rust.ofFn_fix n s hs, h, Rust.ofFn_fix n t ht]
  have ex : x = e.choose.2.2.2 := bits_inj.1 (fx (n := 64) (bits_length _) (bits_length _) d)
  rw [← ex] at a
  rw [a.one fit o (fx (keyName_length ..) (keyName_length ..) b).symm]
theorem cut {m k : ℕ} {x : Rime.Block} {v : Bits m} (h : x = fix 136 (bits v)) (e : (m + 7) / 8 = k := by rfl) (l : k ≤ 136 := by decide) :
    (List.ofFn x).take k = bits v := by
  have := (bits_length v).trans e
  subst h
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn]; omega) fun i _ h2 => ?_
  rw [List.getElem_take, List.getElem_ofFn, fix, List.getD_eq_getElem _ _ h2]
/-- A hash and F, with idle signatures and no KEM. -/
def fns (h : Bytes → Stream) (F : Rime.Prf) : Fns :=
  ⟨h, ⟨F, fun _ => false, fun _ _ => 0, fun _ _ _ _ => none, fun _ _ _ _ => false, fun _ _ => 0, fun _ => false,
    fun _ _ => (fun _ => 0, fun _ => 0), fun _ _ _ => 0⟩, fun _ _ _ => 0⟩
theorem readable_of (hR : Rows) (hD : Draws) (hC : Covers) : Readable := fun f Y fit => by
  have (g : Y.Tables) (n : ℕ) : ∃ φ, Drawn g → Reads φ n g := by
    by_cases hg : Drawn g
    swap; · exact ⟨fns (fun _ _ => 0) fun _ _ _ _ _ => 0, fun h => absurd h hg⟩
    choose X hX using fun z => points hR hD hC fit n z (g (.inr (.inl z))) (hg (.inr (.inl z)))
    obtain ⟨h, hh⟩ := some_hash (Owns (Y := Y) n) (Owns.short fit) (Owns.one fit) fun
      | .inl z => X z
      | .inr y => fun _ _ => flowOf (bits (n := 256) (g (.inr (.inr (.common y.1 y.2)))))
    obtain ⟨F, hF⟩ := some_prf fit fun z => g (.inr (.inr z))
    refine ⟨fns h F, fun _ => ⟨fun z => hX z _ fun t F p o => hh _ t F p o, fun z => ?_⟩⟩
    cases z with
    | tag i x => exact cut (hF _ _ _ _ _ _ (.tag i x) :)
    | pool G x => exact fun i l _ e => cut (hF _ _ _ _ _ _ (.pool G x i l e) :)
    | gate l m x => exact cut (hF _ _ _ _ _ _ (.gate l m x _ rfl) :)
    | «seal» l m x => exact cut (hF _ _ _ _ _ _ (.seal l m x _ rfl) :)
    | link l m x => exact cut (hF _ _ _ _ _ _ (.link l m x _ rfl) :)
    | common G x => exact plain (hh _ _ _ _ (.common G x _ _ rfl rfl) :)
    | _ => trivial
  choose φ hφ using this
  exact ⟨φ, fun g n => hφ g n⟩
end Refine.Ogive.Play.Reading
