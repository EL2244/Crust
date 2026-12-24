import Model.AK.Stmt
import Model.SB.DFull
/-! The store with names gives up only at won or at a clash of ciphertexts. -/
namespace E2E.AK.Sp
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {α : Type} {G : α → OSt K → Rat} {B : Rat} {s : NSt K} {o : OSt K}

noncomputable def kstep (K : Kem1) (nk cm : Nat) : Step (OSt K) (OQ K) (OA K) := (kemO K nk cm).step
def Bd (nk cm : Nat) (G : α → OSt K → Rat) (B : Rat) (T : NP K α) (o : OSt K) : Prop :=
  ∀ t, (T.run (off (kstep K nk cm)) (t, o)).E (fun r => G r.1 r.2.2) ≤ B
theorem bd_ret {x : α} (h : G x o ≤ B) : Bd nk cm G B (.ret x) o := fun t => by simp only [Prog.run, E_pure]; exact h
theorem bd_fail (hB : 0 ≤ B) : Bd nk cm G B Prog.fail o := fun t => by rw [E_run_fail]; exact hB
theorem bd_sask (hB : 0 ≤ B) {q} {f : Big → NP K α} (h : ∀ b, Bd nk cm G B (f b) o) : Bd nk cm G B (sask q f) o := fun t => by
  cases q <;> simp only [sask, Prog.run, E_bind, off, E_pure]
  · exact h _ t
  · exact h _ t
  · split
    · rw [E_pure]; exact h _ t
    · rw [E_map]; exact E_le_const _ hB fun x _ => h x _
theorem kask_eq (q) (f : OA K → NP K α) (t) : ((kask q f).run (off (kstep K nk cm)) (t, o)).E (fun r => G r.1 r.2.2) =
    (kstep K nk cm o q).E fun y => ((f y.1).run (off (kstep K nk cm)) (t, y.2)).E fun r => G r.1 r.2.2 := by
  simp only [kask, Prog.run, E_bind, off, E_map]
def Sm (s : NSt K) (o : OSt K) (s' : NSt K) (o' : OSt K) : Prop := s'.made = s.made ∧ s'.decd = s.decd ∧ o'.k = o.k
theorem Sm.trans {s' s'' : NSt K} {o' o'' : OSt K} (a : Sm s o s' o') (b : Sm s' o' s'' o'') : Sm s o s'' o'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩
section
variable (hB : 0 ≤ B) {halt : NP K α} (hh : ∀ o, o.won = true → Bd nk cm G B halt o)
include hB
theorem bd_mark {k v} {f : NSt K → NP K α} (h : ∀ s', Sm s o s' o → Bd nk cm G B (f s') o) : Bd nk cm G B (mark s k v f) o :=
  bd_sask hB fun _ => bd_sask hB fun _ => h _ ⟨rfl, rfl, rfl⟩
theorem bd_born {n} {f : NSt K → NP K α} (h : Bd nk cm G B (f s) o) : Bd nk cm G B (born s n f) o := bd_sask hB fun _ => bd_sask hB fun _ => h
theorem bd_plain {c} {f : NSt K → Big → NP K α} (h : ∀ s' x, Sm s o s' o → Bd nk cm G B (f s' x) o) : Bd nk cm G B (plainN s c f) o := by
  unfold plainN; split
  · exact bd_sask hB fun _ => bd_sask hB fun _ => bd_sask hB fun _ => h _ _ ⟨rfl, rfl, rfl⟩
  · exact bd_sask hB fun _ => h _ _ ⟨rfl, rfl, rfl⟩
theorem bd_whole {n c} {f : Big → NP K α} (h : ∀ x, Bd nk cm G B (f x) o) : Bd nk cm G B (wholeN s n c f) o := by
  unfold wholeN; split
  · exact bd_sask hB fun _ => h _
  · refine bd_sask hB fun _ => ?_
    split
    · exact bd_sask hB fun _ => h _
    · exact h _
theorem bd_show (l : List (Slot K)) : ∀ {f : Bytes → NP K α}, (∀ x, Bd nk cm G B (f x) o) → Bd nk cm G B (showAll l f) o := by
  induction l with
  | nil => exact fun h => h _
  | cons a l ih => exact fun h => bd_sask hB fun _ => ih fun _ => h _
theorem bd_label {f : NSt K → NP K α} (l : List (KN K)) : ∀ {s}, (∀ s', Sm s o s' o → Bd nk cm G B (f s') o) → Bd nk cm G B (labelAll l s f) o := by
  induction l with
  | nil => exact fun h => h _ ⟨rfl, rfl, rfl⟩
  | cons a l ih =>
    intro s h; unfold labelAll; split
    · refine bd_show hB _ fun _ => ?_
      split
      · exact bd_fail hB
      · exact ih h
    · exact ih h
include hh
theorem bd_call {c} {f : NSt K → Big → NP K α} (h : ∀ s' o' x, Sm s o s' o' → Bd nk cm G B (f s' x) o') : Bd nk cm G B (callN halt s c f) o := by
  unfold callN; split
  · exact bd_plain hB fun _ => h _ _
  · split
    · split
      · exact bd_whole hB fun _ => h _ _ _ ⟨rfl, rfl, rfl⟩
      · exact bd_mark hB fun _ a => bd_plain hB fun _ _ b => h _ _ _ (a.trans b)
    · split
      · rename_i v _ _ _ ct _ _ _ _ _
        intro t; rw [kask_eq]
        show (Dist.pure _).E _ ≤ _
        rw [E_pure]
        by_cases w : ∃ e ∈ o.shut, e.ct = ct ∧ bytesOf e.k = v
        · rw [if_pos w]; exact hh _ rfl t
        · rw [if_neg w]; exact bd_plain (o := { o with tests := (ct, v) :: o.tests }) hB (fun s' x a => h s' _ x a) t
      · exact bd_sask hB fun _ => h _ _ _ ⟨rfl, rfl, rfl⟩
    · exact bd_plain hB fun _ => h _ _
theorem bd_at {a c} {f : NSt K → Big → NP K α} (h : ∀ s' o' x, Sm s o s' o' → Bd nk cm G B (f s' x) o') : Bd nk cm G B (atN halt s a c f) o := by
  unfold atN; split
  · exact bd_call hB hh h
  · exact bd_sask hB fun _ => h _ _ _ ⟨rfl, rfl, rfl⟩
theorem bd_half {a c} {f : NSt K → Bytes → NP K α} (h : ∀ s' o' x, Sm s o s' o' → Bd nk cm G B (f s' x) o') : Bd nk cm G B (halfN halt s a c f) o := by
  unfold halfN; split
  · exact bd_sask hB fun _ => h _ _ _ ⟨rfl, rfl, rfl⟩
  · exact bd_call hB hh fun _ _ _ => h _ _ _
theorem bd_tags {th i w} (l : List (Id × Nat)) : ∀ {s o} {f : NSt K → List Bytes → NP K α},
    (∀ s' o' x, Sm s o s' o' → Bd nk cm G B (f s' x) o') → Bd nk cm G B (tagsN halt th i w l s f) o := by
  induction l with
  | nil => exact fun h => h _ _ _ ⟨rfl, rfl, rfl⟩
  | cons a l ih => exact fun h => bd_at hB hh fun _ _ _ a => ih fun _ _ _ b => h _ _ _ (a.trans b)
end

/-- Keys are generated, and m is within the counts of ciphertexts. -/
def KI (nk cm m : Nat) (k : RO.KSt K.toKem) : Prop := (∀ p x, k.keys p = some x → K.gen.Supp x) ∧ (∀ p, k.cnt p ≤ cm) ∧ k.nk ≤ nk ∧
  ∃ ps : List Party, ps.length = k.nk ∧ (∀ p x, k.keys p = some x → p ∈ ps) ∧ m ≤ (ps.map k.cnt).sum
theorem KI.key {m} {k : RO.KSt K.toKem} (H : KI nk cm m k) {p y} (hy : (D.wk nk k p).Supp y) : KI nk cm m y.1 ∧ y.1.keys p = some y.2 := by
  unfold D.wk withKey at hy; split at hy
  · rename_i x hx; rw [supp_pure hy]; exact ⟨H, hx⟩
  · split at hy
    · obtain ⟨w, hw, _⟩ := hy; simp [Dist.zero] at hw
    · obtain ⟨x, sx, hy⟩ := supp_bind hy
      rw [supp_pure hy]
      obtain ⟨a, b, c, ps, c1, c2, c3⟩ := H
      refine ⟨⟨fun p' x' z => ?_, b, by show k.nk + 1 ≤ nk; omega, p :: ps, by simp [c1], fun p' x' z => ?_,
        by simp only [List.map_cons, List.sum_cons]; omega⟩, by simp [E2E.upd]⟩ <;> simp only [E2E.upd] at z <;> split at z
      · exact Option.some.inj z ▸ sx
      · exact a p' x' z
      · rename_i w; exact w ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (c2 p' x' z)
theorem KI.bump {m} {k : RO.KSt K.toKem} (H : KI nk cm m k) {p x} (hx : k.keys p = some x) (hc : ¬ cm ≤ k.cnt p) :
    KI nk cm (m + 1) { k with cnt := upd k.cnt p (k.cnt p + 1) } ∧ m + 1 ≤ nk * cm := by
  obtain ⟨a, b, c, ps, c1, c2, c3⟩ := H
  have b1 := D.sum_bump k.cnt p ps
  rw [if_pos (c2 p _ hx)] at b1
  have c6 : ∀ p', upd k.cnt p (k.cnt p + 1) p' ≤ cm := fun p' => by have := b p'; simp only [E2E.upd]; split <;> omega
  have b2 := D.sum_cap c6 ps
  have b3 : ps.length * cm ≤ nk * cm := Nat.mul_le_mul_right _ (by omega)
  exact ⟨⟨a, c6, c, ps, c1, c2, by show _ ≤ (ps.map (upd _ _ _)).sum; omega⟩, by omega⟩
theorem bd_key (hB : 0 ≤ B) {m} (H : KI nk cm m o.k) {q p} {f : OA K → NP K α} {g : RO.KSt K.toKem → K.EK × K.DK → OA K × OSt K}
    (e : kstep K nk cm o q = withKey K.toKem nk o.k p fun t x => .pure (g t x))
    (h : ∀ t x, KI nk cm m t → Bd nk cm G B (f (g t x).1) (g t x).2) : Bd nk cm G B (kask q f) o := fun t => by
  rw [kask_eq, e, D.E_withKey]
  exact E_le_const _ hB fun y hy => by rw [E_pure]; exact h _ _ (H.key hy).1 t
theorem bd_ek (hB : 0 ≤ B) {m} (H : KI nk cm m o.k) {p} {f : OA K → NP K α}
    (h : ∀ e o', KI nk cm m o'.k → Bd nk cm G B (f (.ek e)) o') : Bd nk cm G B (kask (.ek p) f) o :=
  bd_key (p := p) (g := fun t x => (.ek x.1, { o with k := t })) hB H (by simp only [kstep, kemO]) fun _ _ k => h _ _ k
theorem bd_dec (hB : 0 ≤ B) {m} (H : KI nk cm m o.k) {p c} {f : OA K → NP K α}
    (h : ∀ a o', KI nk cm m o'.k → Bd nk cm G B (f a) o') : Bd nk cm G B (kask (.dec p c) f) o :=
  bd_key (p := p) (g := fun t x => (if ∃ e ∈ o.shut, e.p = p ∧ e.ct = c then .ok else .key (K.dec x.2 c), { o with k := t })) hB H
    (by simp only [kstep, kemO]) fun _ _ k => h _ _ k
theorem bd_corruption (hB : 0 ≤ B) {m} (H : KI nk cm m o.k) {p c} {f : OA K → NP K α}
    (h : ∀ a o', KI nk cm m o'.k → Bd nk cm G B (f a) o') : Bd nk cm G B (kask (.corruption p c) f) o :=
  bd_key (p := p) (g := fun t x => let z := o.shut.partition fun e => e.p = p ∨ e.ct ∈ c
    (.opened x.1 x.2 z.1, { o with k := t, shut := z.2, corrupted := p :: o.corrupted })) hB H (by simp only [kstep, kemO]) fun _ _ k => h _ _ k

end E2E.AK.Sp
