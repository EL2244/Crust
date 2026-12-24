import Refine.Seed.Proof.SessionTop.RareLocalA

/-! # What a few cells of a random table fix -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells
open Classical
open _root_.Refine.Seed.SessionTop.Proof.Cells (Ask Dec withVals withVals_agree withVals_eq)
variable {I D X β : Type} {n m : ℕ} {P Q : (I → D) → (I → D) → Prop}

/-- A rule that reads n cells at most fixes P: each table h' that agrees with h on the cells read has P h h'. -/
def Knows (n : ℕ) (P : (I → D) → (I → D) → Prop) : Prop :=
  ∃ t : Ask I D, t.Deep n ∧ ∀ h h', (∀ a ∈ t.cells h, h' a = h a) → P h h'

theorem Knows.mono (k : Knows n P) (e : ∀ h h', P h h' → Q h h') : Knows n Q :=
  let ⟨t, a, b⟩ := k; ⟨t, a, fun h h' c => e h h' (b h h' c)⟩
theorem Knows.le (k : Knows n P) (e : n ≤ m) : Knows m P := let ⟨t, a, b⟩ := k; ⟨t, a.mono e, b⟩
theorem Knows.of {f : (I → D) → β} (d : Dec Set.univ n f) : Knows n fun h h' => f h' = f h :=
  let ⟨t, a, b⟩ := d; ⟨t, a, fun h h' c => b h trivial h' trivial c⟩
theorem Knows.dec {f : (I → D) → β} (k : Knows n P) (e : ∀ h h', P h h' → f h' = f h) : Dec Set.univ n f :=
  let ⟨t, a, b⟩ := k; ⟨t, a, fun h _ h' _ c => e h h' (b h h' c)⟩
theorem Knows.free (e : ∀ h h', P h h') : Knows n P := ⟨.nil, trivial, fun h h' _ => e h h'⟩

theorem trace_dec (t : Ask I D) (d : t.Deep n) : Dec Set.univ n fun h => withVals h (t.cells h) :=
  ⟨t, d, fun h _ h' _ c => by dsimp only; rw [t.same c]; exact withVals_eq c⟩
theorem trace_agree {t : Ask I D} {h h' : I → D} (e : withVals h' (t.cells h') = withVals h (t.cells h)) :
    ∀ a ∈ t.cells h, h' a = h a := by
  have : t.cells h' = t.cells h := by simpa [withVals, Function.comp_def] using congrArg (List.map Prod.fst) e
  rw [this] at e
  exact withVals_agree e

/-- Goes on from a value that P fixes. -/
theorem Knows.bind (k : Knows n P) (a : (I → D) → X) (e : ∀ h h', P h h' → a h' = a h)
    {Q : X → (I → D) → (I → D) → Prop} (g : ∀ h, Knows m (Q (a h))) :
    Knows (n + m) fun h h' => P h h' ∧ Q (a h) h h' := by
  obtain ⟨t, d, b⟩ := k
  have : ∀ x, ∃ u : Ask I D, u.Deep m ∧ ((∃ h, a h = x) → ∀ h h', (∀ c ∈ u.cells h, h' c = h c) → Q x h h') := fun x => by
    by_cases c : ∃ h, a h = x
    · obtain ⟨h, rfl⟩ := c
      obtain ⟨u, d', b'⟩ := g h
      exact ⟨u, d', fun _ => b'⟩
    · exact ⟨.nil, trivial, fun c' => absurd c' c⟩
  choose u du bu using this
  refine (Knows.of ((trace_dec t d).next a (fun x h => withVals h ((u x).cells h))
    (fun h h' w => e h h' (b h h' (trace_agree w))) fun h => trace_dec _ (du _))).mono fun h h' w => ?_
  obtain ⟨w1, w2⟩ := Prod.mk.inj w
  have p := b h h' (trace_agree w1)
  rw [e h h' p] at w2
  exact ⟨p, bu _ ⟨h, rfl⟩ h h' (trace_agree w2)⟩
theorem Knows.and (k : Knows n P) (g : Knows m Q) : Knows (n + m) fun h h' => P h h' ∧ Q h h' :=
  k.bind (fun _ => ()) (fun _ _ _ => rfl) (Q := fun _ => Q) fun _ => g
theorem Knows.next (k : Knows n P) (a : (I → D) → X) (e : ∀ h h', P h h' → a h' = a h) (g : X → (I → D) → β)
    (d : ∀ h, Dec Set.univ m (g (a h))) : Knows (n + m) fun h h' => P h h' ∧ g (a h') h' = g (a h) h :=
  (k.bind a e (Q := fun x h h' => g x h' = g x h) fun h => .of (d h)).mono fun h h' w =>
    ⟨w.1, by rw [e h h' w.1]; exact w.2⟩
theorem Knows.cells (L : List I) (hl : L.length ≤ n) : Knows n fun h h' : I → D => ∀ a ∈ L, h' a = h a :=
  (Knows.of (Dec.cells (L := fun _ => L) (fun _ _ _ _ => rfl) fun _ _ => hl)).mono fun _ _ w => withVals_agree w
/-- Reads cells that P names. -/
theorem Knows.read (k : Knows n P) (L : (I → D) → List I) (e : ∀ h h', P h h' → L h' = L h)
    (hl : ∀ h, (L h).length ≤ m) : Knows (n + m) fun h h' => P h h' ∧ L h' = L h ∧ ∀ a ∈ L h, h' a = h a :=
  (k.bind L e (Q := fun L h h' => ∀ a ∈ L, h' a = h a) fun h => .cells _ (hl h)).mono fun h h' w =>
    ⟨w.1, e h h' w.1, w.2⟩

end Refine.Seed.BatchTop.Proof.Cells
