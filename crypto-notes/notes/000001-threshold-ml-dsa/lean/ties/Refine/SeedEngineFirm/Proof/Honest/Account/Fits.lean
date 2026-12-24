import Refine.SeedEngineFirm.Proof.Honest.Account.Shapes
import Refine.SeedEngineFirm.Proof.Honest.Fit.Seeds
/-! # The terms of honest holders lie on polynomials -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngineFirm.Proof.Account Polynomial
variable {R : Type} [CommRing R] {t : keys.Terms} {A : ℕ}

/-- The members of A, and values of them on a polynomial of degree f. -/
abbrev In (A : ℕ) := {l // l ∈ members A}
def curve (x : ℕ → R) (f A : ℕ) (a : In A → R) : Prop := ∃ g : R[X], g.natDegree ≤ f ∧ ∀ l : In A, g.eval (x l) = a l
theorem lin_curve (x : ℕ → R) (f A : ℕ) : Lin (curve x f A) where
  zero := ⟨0, by simp, by simp⟩
  add := fun ⟨g, a, b⟩ ⟨h, c, d⟩ => ⟨g + h, natDegree_add_le_of_degree_le a c, fun l => by rw [eval_add, b, d]⟩
  mul := fun c _ ⟨g, a, b⟩ => ⟨C c * g, (natDegree_C_mul_le ..).trans a, fun l => by rw [eval_mul, eval_C, b]⟩
theorem lin_const (x : ℕ → R) (f A : ℕ) : Lin (curve x f A) ∧ ∀ c, curve x f A fun _ => c := ⟨lin_curve .., fun c => ⟨C c, by simp, by simp⟩⟩
theorem curve_map {R' : Type} [CommRing R'] (φ : R →+* R') {x f a} (h : curve x f A a) : curve (φ <| x ·) f A (φ <| a ·) :=
  let ⟨g, a, b⟩ := h; ⟨g.map φ, natDegree_map_le.trans a, fun l => by rw [eval_map, eval₂_hom, b]⟩
theorem onCurve_iff {x : ℕ → R} {f n y} : SeedEngineFirm.OnCurve x f n A y ↔ ∀ i < n, curve x f A fun l => (y l).getD i 0 := by
  simp only [SeedEngineFirm.OnCurve, curve, Subtype.forall]
def curves (t : keys.Terms) (A : ℕ) : Six fun R => (In A → R) → Prop := let f := t.f.val; let m := degreeOf t
  ⟨curve (pointE m) f A, curve (inF <| pointQ ·) f A, curve (inP <| pointS ·) f A, curve (pointZ m 17) f A, curve (pointZ m 22) f A,
    curve (Large.inSix <| Large.pointP ·) f A⟩
theorem mods_curves : Mods (curve pointS t.f.val A) (curves t A) := ⟨lin_curve .., by
  dsimp only [Both, curves]; exact ⟨lin_curve .., lin_curve .., lin_curve .., lin_curve .., lin_curve .., lin_curve ..⟩, fun _ h => curve_map (AdjoinRoot.of _) h⟩
/-- M holds the values that fit in a ring of accounts. -/
structure Sees (t : keys.Terms) (A : ℕ) (C : Checks R) (ring : Ring) (M : (In A → R) → Prop) : Prop where
  lin : Lin M ∧ ∀ c, M fun _ => c
  lie : ∀ {n y}, Lie t ring n A y ↔ ∀ i < n, M fun l => (C.values (y l)).getD i 0
  wide : ∀ {n y}, Lie t (widened ring) n A y → ∀ i < n, M fun l => (C.values (y l)).getD i 0
theorem narrow (h : Valid t) {n : ℕ} {k : Usize} (h1 : 1 ≤ n) (le : n ≤ k.val) {c y} (e : Lie t (.L k) c A y) (i) (hi : i < c) :
    curve (pointZ (degreeOf t) n) t.f.val A fun l => ((y l).ls n).getD i 0 := by
  have := curve_map (down le) (onCurve_iff.1 e i hi)
  convert this using 2 with j l
  · rw [pointZ, pointZ, digits_map, down_zeta (degree_of h).1 h1]
  · rw [← List.getD_map _ _ (down le), map_zero]
    cases y l <;> simp [Vec.ls, Function.comp_def, down_readAt]
theorem sees (h : Valid t) (A : ℕ) {γ : Type → Type} (y : Six γ) : Both (fun C i M _ => Sees t A C accountRings[i]! M) (curves t A) y := by
  dsimp only [Both, curves]
  exact ⟨⟨lin_const .., onCurve_iff, onCurve_iff.1⟩, ⟨lin_const .., onCurve_iff, onCurve_iff.1⟩, ⟨lin_const .., onCurve_iff, onCurve_iff.1⟩,
    ⟨lin_const .., onCurve_iff, narrow h (by omega) (by simp)⟩, ⟨lin_const .., onCurve_iff, narrow h (by omega) (by simp)⟩,
    ⟨lin_const .., onCurve_iff, onCurve_iff.1⟩⟩
theorem hands_same {p} (h : Hands t A p) {a l} (ha : a ∈ members A) (hl : l ∈ members A) : Same (p a).book (p l).book :=
  same_of (h.books a ha).1 (h.books l hl).1 (h.books a ha).2.1 (h.books l hl).2.1 ((h.books a ha).2.2 l hl)
theorem hands_in {p} (h : Hands t A p) {a} (ha : a ∈ members A) : BookIn (curve pointS t.f.val A) (curves t A) fun l : In A => (p l).book :=
  have e (i hi n) := h.fit i hi (n + 1) a ha
  book_in (fun l => hands_same h ha l.2) (fun n => onCurve_iff.1 (e 3 (by omega) n) n (by omega))
    ⟨fun n => onCurve_iff.1 (e 0 (by omega) n) n (by omega), fun n => onCurve_iff.1 (e 1 (by omega) n) n (by omega),
      fun n => onCurve_iff.1 (e 2 (by omega) n) n (by omega), fun n => onCurve_iff.1 (e 4 (by omega) n) n (by omega),
      fun n => onCurve_iff.1 (e 5 (by omega) n) n (by omega), fun n => onCurve_iff.1 (e 6 (by omega) n) n (by omega)⟩

/-! ## Masks and veils -/
theorem combine_has {ι : Type} {r} (h : Served r) (c) (I : Finset ι) (w y) : (combine (widened r) c I w y).Has (widened r) c := by
  cases r <;> first | exact ⟨rfl, (List.length_map _).trans List.length_range⟩ | exact two_has _ ((List.length_map _).trans List.length_range) | simp [Served] at h
theorem fresh_has (aes k label nm F) {asks : List (Ring × ℕ)} {i : ℕ} {r c} (e : asks[i]! = (r, c)) (h : Served r) :
    c = 0 ∧ freshOf aes k label nm F asks i = .none ∨ (freshOf aes k label nm F asks i).Has (widened r) c := by
  simp only [freshOf, e]
  split_ifs with z
  exacts [.inl ⟨z, rfl⟩, .inr (combine_has h ..)]
/-- The masks that ring number i takes. -/
def count (s : Shape) (i : ℕ) : ℕ := s.at' i s.blocks[i]!.length + if s.blocks[i]! = [] then 0 else 1
theorem ask_at (s : Shape) {i : ℕ} (hi : i < 6) : s.asks[1 + i]! = (accountRings[i]!, count s i) := by interval_cases i <;> rfl
theorem mask_length {C : Checks R} {i} (hi : i < 6) (c : Carry C accountRings[i]!) (aes k j st) (s : Shape) :
    (C.values (maskOf aes k j st s.asks (1 + i))).length = count s i := by
  obtain ⟨z, e⟩ | e := fresh_has aes k "seed-engine/firm-acct" (digest "seed-engine/firm-acct-name" (le 1 j ++ st)) (fun _ => True) (ask_at s hi) c.mem.2
  exacts [by rw [maskOf, e, c.zero.1, z]; rfl, c.wide e]
theorem short_length (aes k j st) (s : Shape) : (maskOf aes k j st s.asks 0).ss.length = s.inputs[0]! := by
  obtain ⟨z, e⟩ | e := fresh_has aes k "seed-engine/firm-acct" (digest "seed-engine/firm-acct-name" (le 1 j ++ st)) (fun _ => True)
    (asks := s.asks) (i := 0) rfl ⟨nofun, nofun⟩
  exacts [by rw [maskOf, e, z]; rfl, e.2]

/-- The term of Δ at the holder of k, on its masks. -/
def terms (κ : Luck) (s : Shape) (aes : Cipher) (k : keys.Keys) (j : ℕ) (st : Bytes) (y : Book) (x : ℕ → Vec) : Six fun R => R :=
  let μ := maskOf aes k j st s.asks
  gaps κ s (y.enter (μ 0).ss (sixOf fun i => μ (1 + i))) (s.last μ) (s.kept μ) x false
theorem Both.and {β γ : Type → Type} {P Q : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → γ R → Prop} {x y} (h : Both P x y) (h' : Both Q x y) :
    Both (fun C i p q => P C i p q ∧ Q C i p q) x y :=
  ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ⟨h.2.2.1, h'.2.2.1⟩, ⟨h.2.2.2.1, h'.2.2.2.1⟩, ⟨h.2.2.2.2.1, h'.2.2.2.2.1⟩, h.2.2.2.2.2, h'.2.2.2.2.2⟩
theorem terms_fit (h : Valid t) {setup seed k} (O : OneSetup t setup seed A k) {p} (H : Hands t A p) {a} (ha : a ∈ members A) {s} (hs : Shaped s (p a).book)
    (κ aes j st x) : Both (fun _ _ M a => M fun l => a l) (curves t A) (fam fun l => terms κ s aes (k l) j st (p l).book x) := by
  have : Nonempty (In A) := ⟨⟨a, ha⟩⟩
  have lie (i r c) (e : s.asks[i]! = (r, c)) (hr : Served r) : Lie t (widened r) c A fun l => maskOf aes (k l) j st s.asks i := by
    simpa only [e, maskOf] using Fit.fresh_fit aes h O _ _ _ s.asks i (by rwa [e]) A _ fun l hl => .inl ⟨hl, rfl⟩
  have masks : Both (fun C i M _ => Lin M ∧ Each M fun l : In A => C.values (maskOf aes (k l) j st s.asks (1 + i))) (curves t A) (curves t A) :=
    (sees h A _).imp fun C i M _ hi c v => ⟨v.lin.1, .of_getD _ 0 (fun _ => mask_length hi c ..) (v.wide (lie _ _ _ (ask_at s hi) c.mem.2))⟩
  have inputs := masks.imp (Q := fun C i M _ => ∀ n < s.inputs[1 + i]!, M fun l : In A => (C.values (maskOf aes (k l) j st s.asks (1 + i))).getD n 0)
    fun _ _ _ _ _ _ e n _ => e.2.getD e.1.zero n
  refine ((hands_in H ha).enter mods_curves (n := fun i => s.inputs[1 + i]!) (e := fun l => sixOf fun i => maskOf aes (k l) j st s.asks (1 + i))
    (.of_getD _ 0 (fun _ => short_length ..) (onCurve_iff.1 (lie 0 _ _ rfl ⟨nofun, nofun⟩)))
    (fun l => (hs.same (hands_same H ha l.2)).inputs.2.imp fun _ _ _ _ _ _ e => e.le)
    inputs).gaps mods_curves κ s x (masks.imp fun C i M _ _ c e => ?_) (masks.imp fun C i M _ _ c e n _ b => ?_)
    (masks.imp fun _ _ _ _ _ _ e _ => e.1.zero)
  · unfold Shape.last
    split_ifs
    · simpa [c.zero.1] using e.1.zero
    · simpa only [c.lanes] using ((e.2.drop _).take _).getD e.1.zero 0
  · simpa only [Shape.kept, c.lanes] using ((e.2.drop _).take _).getD e.1.zero b

/-! ## Answers -/
theorem Carry.sum {C : Checks R} {ring} (c : Carry C ring) (a : R) {u v : Vec} (hu : u.Has ring 1) (hv : v.Has (widened ring) 1) :
    ((C.wrap [a]).add u).add v = C.wrap [a + (C.values u).getD 0 0 + (C.values v).getD 0 0] := by
  obtain ⟨x, e1⟩ := List.length_eq_one_iff.1 (c.read hu).2
  obtain ⟨y, e2⟩ := List.length_eq_one_iff.1 (c.wide hv)
  rw [c.add _ _ (by simp [e1]), c.add _ _ (by simp [e2]), e1, e2]; rfl
theorem Both.vec {β : Type → Type} {ι : Type} {M : Six β} {a : ι → Six fun R => R} {Q : ℕ → (ι → Vec) → Prop}
    (h : Both (fun C i _ a => Q i fun l => C.wrap [a l]) M (fam a)) (i) (hi : i < 6) : Q i fun l => vecAt (a l) i := by
  interval_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
theorem sum_has (a : Six fun R => R) {i} (hi : i < 6) {u v : Vec} (hu : u.Has accountRings[i]! 1) (hv : v.Has (widened accountRings[i]!) 1) :
    (((vecAt a i).add u).add v).Has accountRings[i]! 1 :=
  Both.vec (ι := Unit) (M := units) (a := fun _ => a) (Q := fun i y => u.Has accountRings[i]! 1 → v.Has (widened accountRings[i]!) 1 →
    (((y ()).add u).add v).Has accountRings[i]! 1) (Both.all _ _ fun C i _ a _ c hu hv => by rw [c.sum _ hu hv]; exact c.has [_]) i hi hu hv
theorem sums_lie (h : Valid t) {T : ℕ → Six fun R => R} (hT : Both (fun _ _ M a => M fun l => a l) (curves t A) (fam T)) {i} (hi : i < 6) {u : Vec}
    (hu : u.Has accountRings[i]! 1) {v : ℕ → Vec} (hv : Lie t (widened accountRings[i]!) 1 A v) (has : ∀ l ∈ members A, (v l).Has (widened accountRings[i]!) 1) :
    Lie t accountRings[i]! 1 A fun l => ((vecAt (T l) i).add u).add (v l) := by
  refine Both.vec (M := curves t A) (a := T) (Q := fun i y => u.Has accountRings[i]! 1 → Lie t (widened accountRings[i]!) 1 A v →
    (∀ l ∈ members A, (v l).Has (widened accountRings[i]!) 1) → Lie t accountRings[i]! 1 A fun l => ((y l).add u).add (v l))
    ((Both.and hT (sees h A _)).imp fun C i M a _ c e hu hv has => e.2.lie.2 fun n hn => ?_) i hi hu hv has
  obtain rfl : n = 0 := by omega
  simp only [fun l : In A => c.sum (a l) hu (has l l.2), c.back, List.getD_cons_zero]
  exact e.2.lin.1.add (e.2.lin.1.add e.1 (e.2.lin.2 _)) (e.2.wide hv 0 hn)

end Refine.SeedEngineFirm.Honest.Account
