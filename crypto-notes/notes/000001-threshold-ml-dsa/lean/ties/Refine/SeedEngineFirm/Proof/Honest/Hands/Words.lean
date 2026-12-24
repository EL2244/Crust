import Refine.SeedEngineFirm.Proof.Honest.Hands.Books
import Refine.SeedEngineFirm.Proof.Honest.Fit
import Refine.SeedEngineFirm.Proof.Sheet.Word
import Refine.SeedEngineFirm.Proof.Plans.OnFirm
/-! # Weighted words fit, and rows with no place -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof.Sheet
variable {ι R : Type} [CommRing R] {t : keys.Terms} {A : ℕ}

theorem each_total {M : (ι → R) → Prop} {y : ι → List R} (h : Each M y) (L : Lin M) : M fun l => (y l).sum := by
  simpa using h.sum L (f := fun _ a => a) fun _ c => c
/-- Points read in fewer bits fit. -/
theorem curve_down (h : Valid t) {n k : ℕ} (h1 : 1 ≤ n) (le : n ≤ k) {a : In A → Lam k} (e : curve (pointZ (degreeOf t) k) t.f.val A a) :
    curve (pointZ (degreeOf t) n) t.f.val A fun l => readAt (genL n) (a l) := by
  convert curve_map (down le) e using 2 with j l
  · rw [pointZ, pointZ, digits_map, down_zeta (degree_of h).1 h1]
  · rw [down_eq]
theorem each_down (h : Valid t) {n k : ℕ} (h1 : 1 ≤ n) (le : n ≤ k) {v : In A → Vec} (e : Each (curve (pointZ (degreeOf t) k) t.f.val A) fun l => (v l).ls k) :
    Each (curve (pointZ (degreeOf t) n) t.f.val A) fun l => (v l).ls n := by
  convert e.map (f := fun _ => readAt (genL n)) fun _ => curve_down h h1 le using 2 with l
  cases v l <;> simp [Vec.ls, Function.comp_def, ← down_eq le, down_readAt]
/-- Whole values from coefficients that fit. -/
theorem curve_joined {p : ℕ} [Fact p.Prime] (φ : ZMod p →+* R) (z : R) {x f} {y : In A → List (ZMod p)} (h : Each (curve x f A) y) (a n : ℕ) :
    curve (φ <| x ·) f A fun l => (((((y l).map ZMod.val).drop a).take n).mapIdx fun i (u : ℕ) => (u : R) * z ^ i).sum := by
  convert each_total (each_mapIdx ((h.drop a).take n) (f := fun _ i u => φ u * z ^ i) fun i _ c =>
    (lin_curve ..).right (curve_map φ c) _) (lin_curve ..) using 3 with l
  rw [← List.map_drop, ← List.map_take]
  exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx, List.getElem_map]; rw [← map_natCast φ, ZMod.natCast_zmod_val]
theorem each_join {M : (ι → R) → Prop} {y : ι → List R} (h : Each M y) (L : Lin M) (c n : ℕ) (z : R) (g : ℕ → ℕ → ℕ) :
    Each M fun l => (List.range c).map fun i => ∑ a ∈ Finset.range n, z ^ a * (y l).getD (g i a) 0 :=
  Each.map_const _ fun _ _ => L.sum _ fun _ _ => L.mul _ (h.getD L.zero _)
theorem weighed_has (ring : Ring) (hr : Commits ring) (c U j : ℕ) (w : Vec) : (weighedWord t ring c U j w).Has ring c := by
  rcases hr with rfl | rfl | rfl | ⟨n, rfl, -⟩
  · exact ⟨rfl, by simp [weighedWord, narrowed, wholeOf, Vec.scale, Vec.ks]⟩
  · exact ⟨rfl, by simp [weighedWord, narrowed, wholeOf, wholeF, Vec.scale, Vec.fs]⟩
  · exact ⟨rfl, by simp [weighedWord, narrowed, wholeOf, pList, Vec.scale, Vec.ts]⟩
  · exact two_has _ (by simp [wholeOf, Vec.scale, Vec.ls])
theorem weighed_lie (h : Valid t) {ring : Ring} (hr : Commits ring) {n} {w : ℕ → Vec} (lie : Lie t (unitRing (classOf ring)) n A w)
    (has : ∀ l ∈ members A, (w l).Has (unitRing (classOf ring)) n) (c U j c' : ℕ) : Lie t ring c' A fun l => weighedWord t ring c U j (w l) := by
  rcases hr with rfl | rfl | rfl | ⟨k, rfl, h1, h2⟩ <;> refine on_each ?_ c' <;> have e := each_on lie fun l hl => (has l hl).2
  · exact (each_join e (lin_curve ..) ..).map fun _ => (lin_curve ..).mul _
  · exact (Each.map_const _ fun i _ => curve_joined (AdjoinRoot.of _) genF e _ _).map fun _ => (lin_curve ..).mul _
  · exact (Each.map_const _ fun i _ => curve_joined (AdjoinRoot.of _) genP e _ _).map fun _ => (lin_curve ..).mul _
  · simp only [weighedWord, narrowed, Vec.ls_two]
    refine each_down h h1 h2 ?_
    simp only [wholeOf, Vec.scale, Vec.ls_two]
    exact (each_join e (lin_curve ..) ..).map fun _ => (lin_curve ..).mul _
theorem word_has (aes k label U) (asks : List firm.words.Ask) (i j : ℕ) : (wordOf aes k label U asks i j).Has (askRing asks[i]!) asks[i]!.count.val := by
  simp only [wordOf, askRing]
  cases asks[i]!.«class» <;> first | exact ⟨rfl, (List.length_map _).trans List.length_range⟩ | exact two_has _ ((List.length_map _).trans List.length_range)

theorem plain_rows {ring n} {v : ℕ → Vec} {p : ℕ → Page} {y : ℕ → Book} (H : Hands t A p) (lie : Lie t ring n A v)
    (h : ∀ l ∈ members A, (∃ d, AreRows (degreeOf t) ring n d (v l)) ∧ plainRows ring (v l) (p l).book = some (y l) ∧ entries (y l) < 2 ^ 30) :
    Hands t A fun l => { p l with book := y l } := by
  rcases (members A).eq_empty_or_nonempty with e | ⟨a, ha⟩
  · exact ⟨by simp [e], by simp [e]⟩
  have B := hands_in H ha
  have go {R T : Type} [CommRing R] {C : Field R T} {get set see put} (S : Shelf C get set see put) (u : ℕ → List R)
      (e : ∀ l ∈ members A, y l = put (p l).book (rowsOn (see (p l).book) (u l)))
      (b : BookIn (curve pointS t.f.val A) (curves t A) fun l : In A => put (p l).book (rowsOn (see (p l).book) (u l))) :
      Hands t A fun l => { p l with book := y l } := by
    refine hands_of (fun l hl => ?_) ((funext fun l : In A => e l l.2) ▸ b) fun l i => ?_
    · obtain ⟨o, c, -⟩ := H.books l hl
      have z := (h l hl).2.2
      dsimp only
      rw [e l hl] at z ⊢
      exact ⟨S.good o (longer_rows ..) z, S.closes c _ (closed_rows (fine (S.ok o)) (S.closed c) _)⟩
    · dsimp only
      rw [e l l.2, e i i.2, (S.parts ..).2.2.1, (S.parts ..).2.2.1, hands_shorts H]
  have e (l) (hl : l ∈ members A) := (h l hl).2.1.symm
  have has (l) (hl : l ∈ members A) (k : ∀ n, ring ≠ .Z n) (k' : ∀ n, ring ≠ .L n) (k'' : ring ≠ .Bit) : (v l).Has ring n := by
    obtain ⟨d, r⟩ := (h l hl).1
    cases ring <;> first | exact (r.1.has r.2 (.inr k)).2 | exact absurd rfl (k' _) | exact absurd rfl k''
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b⟩ := B
  cases ring
  case Bit =>
    exact go shelfK _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨rows_on a1 (each_on lie fun l hl => by
      obtain ⟨_, _, -, -, k⟩ := (h l hl).1; simp [k, Vec.ks]), a2, a3, a4, a5, a6⟩, ‹_›, ‹_›, ‹_›⟩
  case K => exact go shelfK _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨rows_on a1 (each_on lie fun l hl => (has l hl nofun nofun nofun).2), a2, a3, a4, a5, a6⟩, ‹_›, ‹_›, ‹_›⟩
  case F => exact go shelfF _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, rows_on a2 (each_on lie fun l hl => (has l hl nofun nofun nofun).2), a3, a4, a5, a6⟩, ‹_›, ‹_›, ‹_›⟩
  case Residue =>
    exact go shelfF _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, rows_on a2 ((each_on lie fun l hl => (has l hl nofun nofun nofun).2).map
      fun _ => curve_map (AdjoinRoot.of _)), a3, a4, a5, a6⟩, ‹_›, ‹_›, ‹_›⟩
  case P26 => exact go shelfP _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, a2, rows_on a3 (each_on lie fun l hl => (has l hl nofun nofun nofun).2), a4, a5, a6⟩, ‹_›, ‹_›, ‹_›⟩
  case Short =>
    exact go shelfP _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, a2, rows_on a3 ((each_on lie fun l hl => (has l hl nofun nofun nofun).2).map
      fun _ => curve_map (AdjoinRoot.of _)), a4, a5, a6⟩, ‹_›, ‹_›, ‹_›⟩
  case Large6 => exact go shelfG _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, a2, a3, a4, a5, rows_on a6 (each_on lie fun l hl => (has l hl nofun nofun nofun).2)⟩, ‹_›, ‹_›, ‹_›⟩
  case Large =>
    exact go shelfG _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, a2, a3, a4, a5, rows_on a6 ((each_on lie fun l hl => (has l hl nofun nofun nofun).2).map
      fun _ => curve_map (AdjoinRoot.of _))⟩, ‹_›, ‹_›, ‹_›⟩
  case L k =>
    have k22 : k.val = 22 := by by_contra c; simpa [plainRows, c] using e a ha
    obtain rfl : k = 22#usize := UScalar.eq_of_val_eq k22
    exact go shelfB _ (fun l hl => Option.some.inj (e l hl)) ⟨⟨a1, a2, a3, a4, rows_on a5 (each_on lie fun l hl => by
      obtain ⟨_, _, -, k1, k2⟩ := (h l hl).1; simp [k2, k1]), a6⟩, ‹_›, ‹_›, ‹_›⟩
  all_goals exact nomatch e a ha
theorem plain_fits : PlainFits := ⟨fun _ _ _ _ _ _ _ _ _ => plain_rows, fun aes t setup seed A k label U rings h O hU few len five i hi j hj => by
  have r (a) (m : a ∈ rings) := five_commits (five a m)
  have at' : (rings.map fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1))[i]! = askFor rings[i]! (wordCount (degreeOf t) rings[i]! 1) (0, 1) := by
    simp [hi]
  have ok : AsksOk t U (rings.map fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1)) := by
    refine ⟨hU, lt_of_le_of_lt (List.sum_le_card_nsmul _ 264 fun x hx => ?_) (by simp [cap]; omega), fun a ha => ?_⟩
    · simp only [List.map_map, List.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      have := count_le h a
      simp only [Function.comp, askFor, Build.word_val (show wordCount (degreeOf t) a 1 < 2 ^ 32 by omega)]; omega
    · obtain ⟨a, m, rfl⟩ := List.mem_map.1 ha
      have := h.2.2.2.2.1
      exact ⟨(ask_whole h (r a m)).2, by simp [askSpan, askFor, Build.word_val]; omega⟩
  have lie := (SeedEngineFirm.Proof.wordsCancel aes t setup seed A k label U _ h O ok i (by simpa using hi)).1 j hj
  have has := fun l => word_has aes (k l) label U (rings.map fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1)) i j
  rw [at', askRing, Plans.classNo_ask] at lie has
  exact weighed_lie h (r _ (by simp [hi])) lie (fun l _ => has l) ..⟩

end Refine.SeedEngineFirm.Honest.Hold
