import Rime.Counted.Proof.Samplers.Bounded
import Rime.Counted.Proof.Samplers.DrawValue
import Rime.Proof.Figures.Samp
open Cost Rime.Constants
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ} {ρ : Row}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
open Rime.Lemmas.Sampler
def words (X : Strings) (i : Fin 64) (j : Fin 170) : ℕ := packed (X ⟨5 * i + j / 34, by omega⟩) / 2 ^ (32 * (j.val % 34)) % 2 ^ 32
theorem bits_words {X : Strings} {i : Fin 64} (h : table (sized 33) (words X i) w) : bitsAt (X.bit i) w := fun p l => by
  refine ⟨_, Nat.mod_lt _ (by norm_num), (h ⟨p / 32, by omega⟩).1, ?_⟩
  have b := pack_byte (y := List.ofFn (X ⟨5 * i + p / 8 / 136, by omega⟩)) (k := p / 8 % 136) (by rw [List.length_ofFn]; omega)
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn] at b
  rw [Strings.bit, dif_pos ⟨i.2, l⟩, ← b]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show p % 32 < 32 by omega, show p % 8 < 8 by omega, decide_true, Bool.true_and,
    show p / 32 / 34 = p / 8 / 136 by omega]
  unfold packed; congr 1; omega
theorem words_made : Made 300 fun c => ∀ E (X : Strings) (i : Fin 64) u w, table (sized 1090) X u → sized 8 i w → Ev E (pair u w) (X.bit i) bitsAt c 440000 :=
  ⟨_, fun E X i u w p p' => by
    have : Has _ X u := ⟨p⟩; have : Has _ i w := ⟨p'⟩
    have H := Ev.tab (E := E) (v := pair u w) (f := words X i) fun j =>
      have : Ev E (pair (pair u w) j.w) (⟨5 * i + j.a / 34, by omega⟩ : Fin 320) (sized 10) _ _ :=
        ((inferInstance : Ev E _ (5 * i.val + j.a.val / 34) (sized _) _ _).tight (size_lt.2 (by omega))).fin rfl
      (inferInstance : Ev E (pair (pair u w) j.w) (packed (X ⟨5 * i + j.a / 34, by omega⟩) / 2 ^ (32 * (j.a.val % 34)) % 2 ^ 32) (sized _) _ _)
    exact (H.as fun _ => bits_words).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def values (X : Strings) (b₁ b₂ : Blk) (i : Fin 64) (g : Fin 44) : ℤ × Bool := value (X.bit i) b₁ b₂ g
def tied (V : Fin 44 → ℤ × Bool) : List (Fin 44) := ((List.finRange 44).filter fun g => (V g).2).take 3
def rough (X : ℕ → Bool) (b₁ b₂ : Blk) (l : List (Fin 44)) (g : Fin 44) : ℤ × Bool := valueAt X b₁ b₂ g (if g ∈ l then loOf X g else 0)
def roughs (X : Strings) (b₁ b₂ : Blk) (i : Fin 64) : Fin 44 → ℤ × Bool := rough (X.bit i) b₁ b₂ (tied (rough (X.bit i) b₁ b₂ []))
theorem take_three (l : List α) : List.zipWith (fun (_ : ℕ) g => g) [0, 0, 0] l = l.take 3 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
theorem tie_at (X b₁ b₂ g a b) : (valueAt X b₁ b₂ g a).2 = (valueAt X b₁ b₂ g b).2 := rfl
theorem valueAt_untied {X b₁ b₂ g lo} (l : lo < 2 ^ 60) (h : (valueAt X b₁ b₂ g 0).2 = false) : valueAt X b₁ b₂ g lo = valueAt X b₁ b₂ g 0 :=
  valueBy_untied l h
attribute [local irreducible] valueAt
theorem tied_made : Made 500 fun c => ∀ E V w, table (both (sized 30) (sized 2)) V w → Ev E w (tied V) (many (sized (wd 44)) 3) c 16000 :=
  ⟨_, fun E V w p => have : Has _ V w := ⟨p⟩
    ((Ev.zipWith (f := fun (_ : ℕ) g => g) (inferInstance : Ev E w [0, 0, 0] (many (sized _) _) _ _)
      (inferInstance : Ev E w ((List.finRange 44).filter fun g => (V g).2) (many (sized _) _) _ _) fun z => (ev_snd z.ok).comp fun _ e => ev_snd' e.2).as
      fun _ e => by rw [tied, ← take_three]; exact e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem row_made : Made 4400 fun c => ∀ k E (X : ℕ → Bool) b₁ b₂ u t, Both b₁ b₂ k → bitsAt X u → given b₁ b₂ k t →
    Ev E (pair u t) (rough X b₁ b₂ (tied (rough X b₁ b₂ []))) (table (both (sized 30) (sized 2))) c (1118000 + 13630 * k) :=
  ⟨_, fun k E X b₁ b₂ u t h p q => by
    have A := Ev.tab (E := E) (v := pair u t) (f := rough X b₁ b₂ []) fun g =>
      Ev.comp (e := ()) (r := fun _ s => s = pair (pair (pair u t) g.w) (num 0)) (c := .pair .id (.num 0)) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸
        valueAt_made.spec k E X b₁ b₂ g.a 0 u g.w t (num 0) h p q ⟨g.ok.1, Nat.le_of_lt_succ g.a.2⟩ ⟨rfl, by decide⟩
    have A' : Ev E (pair u t) (rough X b₁ b₂ []) (fun V w => table (both (sized 30) (sized 2)) V w ∧ V = rough X b₁ b₂ []) _ _ := A.as fun _ e => ⟨e, rfl⟩
    have H := A'.beside (f := fun V => rough X b₁ b₂ (tied V)) fun z => ((ev_snd z.ok.1).comp (tied_made.spec E z.a)).walk (s₁ := table (both (sized 30) (sized 2))) (m'' := 67650 + 290 * k)
        (c'' := ap .put (.comp .snd .fst) (.pair .snd (.comp valueAt_made.code (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd)
          (.comp lo_made.code (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) .snd))))))
        (fun d => table (both (sized 30) (sized 2)) (rough X b₁ b₂ d)) (ev_snd z.ok.1) (fun _ e => z.ok.2 ▸ e) (fun d y _ _ w s e g => by
          have G : Ev E (pair (pair (pair (pair u t) z.w) s) w) y.val (upto 43) .snd 1 := ev_snd ⟨e.1, Nat.le_of_lt_succ y.2⟩
          have L := (⟨_, 7, rfl, p, le_rfl⟩ : Ev E (pair (pair (pair (pair u t) z.w) s) w) X bitsAt (.comp .fst (.comp .fst (.comp .fst .fst))) 7).via G
            (lo_made.spec E X y)
          have U : Ev E (pair (pair (pair (pair u t) z.w) s) w) () (fun _ x => x = pair (pair u t) w) (.pair (.comp .fst (.comp .fst .fst)) .snd) 7 :=
            ⟨_, _, rfl, rfl, le_rfl⟩
          have Y := U.via L fun _ b e' g' => e' ▸ valueAt_made.spec k E X b₁ b₂ y _ u w t b h p q ⟨e.1, Nat.le_of_lt_succ y.2⟩ g'
          refine ((Ev.soFar g).op .put (k := 16) (r'' := fun _ => table (both (sized 30) (sized 2)) (rough X b₁ b₂ (d ++ [y]))) ((ev_snd e).two Y) fun a _ ha ⟨_, b, e₁, g₁, g₂⟩ => ⟨?_, ?_⟩).le (by omega)
          · intro i
            change both _ _ _ ((a.put _ _).get _)
            rw [e₁]; simp only [fst, snd]; rw [g₁.1, get_put]; split_ifs with e₂
            · rw [Inj.out e₂, rough, if_pos (by simp)]; exact g₂
            · have : i ≠ y := fun e₃ => e₂ (e₃ ▸ rfl)
              have := ha i; simpa only [rough, List.mem_append, List.mem_singleton, ‹i ≠ y›, or_false] using this
          · rw [e₁]; exact (Nat.mul_le_mul_left 2 g₁.2).trans (by decide +kernel)) fun _ => id
    exact H.le (by simp only [wd_eq, show Nat.size 44 = 6 ∧ Nat.size 3 = 2 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem roughs_made : Made 4800 fun c => ∀ k E (X : Strings) b₁ b₂ u t, Both b₁ b₂ k → table (sized 1090) X u → given b₁ b₂ k t →
    Ev E (pair u t) (roughs X b₁ b₂) (table (table (both (sized 30) (sized 2)))) c (99720000 + 872320 * k) :=
  ⟨_, fun k E X b₁ b₂ u t h p q => by
    have H := Ev.tab (E := E) (v := pair u t) (f := roughs X b₁ b₂) fun i =>
      ((⟨_, 3, rfl, p, le_rfl⟩ : Ev E (pair (pair u t) i.w) X (table (sized 1090)) (.comp .fst .fst) 3).via
        (ev_snd (sized_le (by decide +kernel) i.ok)) (words_made.spec E X i.a)).via
        (⟨_, 3, rfl, q, le_rfl⟩ : Ev E (pair (pair u t) i.w) () (fun _ => given b₁ b₂ k) (.comp .snd .fst) 3) fun a b => row_made.spec k E _ b₁ b₂ a b h
    exact H.le (by simp only [wd_eq, show Nat.size 64 = 7 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
def gathered (V : Fin 64 → Fin 44 → ℤ × Bool) (k : ℕ) : ℤ := (V (.ofNat 64 k) (.ofNat 44 (4 * (k / 2 ^ 8) + k % 2 ^ 8 / 2 ^ 6))).1
def gatherAll (V : Fin 64 → Fin 44 → ℤ × Bool) : Option Pair :=
  if ∃ i, 4 ≤ #{g | (V i g).2 = true} then none else some (fun k => gathered V k, fun k => gathered V (1280 + k))
theorem getD_range (f : ℕ → ℤ) (h : k < n) : ((List.range n).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
theorem count_range (f : ℕ → Bool) : ((List.range n).filter f).length = #{g : Fin n | f g = true} := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext g; simp
theorem blk_m (a b : ℕ) : (blk a b).m = ladder a b := rfl
attribute [local irreducible] value blk
theorem samp_values (v₁ v₂ : ℕ × ℕ) (X : Strings) : gaussianSample v₁ v₂ X = gatherAll (values X (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)) := by
  have t (i : Fin 64) : ties (X.bit i) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = #{g | (values X (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) i g).2 = true} := by
    exact count_range fun g => (value (X.bit i) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) g).2
  have g (k : ℕ) (h : k < 2816) : (sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).1.getD k 0 = gathered (values X (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)) k := by
    rw [sampleVec, getD_range _ h, gathered, values, Fin.val_ofNat, Fin.val_ofNat, show k % 256 % 64 = k % 64 by omega,
      show (4 * (k / 2 ^ 8) + k % 2 ^ 8 / 2 ^ 6) % 44 = 4 * (k / 256) + k % 256 / 64 by omega]
  have v : (sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).2 = true ↔ ∃ i, 4 ≤ #{g | (values X (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) i g).2 = true} := by
    simp only [sampleVec, List.any_eq_true, List.mem_range, decide_eq_true_eq, ← t]
    exact ⟨fun ⟨i, l, e⟩ => ⟨⟨i, l⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩
  rw [gaussianSample, gatherAll]
  refine if_congr v rfl (congrArg some (Prod.ext (funext fun k => g _ (by omega)) (funext fun k => g _ (by omega))))
theorem gathered_made : Made 200 fun c => ∀ E V (k : ℕ) u w, table (table (both (sized 30) (sized 2))) V u → sized 13 k w →
    Ev E (pair u w) (gathered V k) (sized 30) c 480 :=
  ⟨_, fun E V k u w p p' => have : Has _ V u := ⟨p⟩; have : Has _ k w := ⟨p'⟩
    Ev.le (by unfold gathered; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gather_made : Made 900 fun c => ∀ b E V w, table (table (both (sized 30) (sized 2))) V w → (∀ i g, |(V i g).1| < 2 ^ b) →
    Ev E w (gatherAll V) (maybe (pairs b)) c 2100000 :=
  ⟨_, fun b E V w p s => by
    have : Has _ V w := ⟨p⟩
    have A := Ev.down (E := E) (v := w) (f := fun k : Fin (5 * 256) => gathered V k) fun i => (ev_fst p).via
      (ev_snd (x := i.a.val) ⟨i.ok.1, sized_le (b := 13) (by decide +kernel) i.ok |>.2⟩) (gathered_made.spec E V _)
    have B := Ev.down (E := E) (v := w) (f := fun k : Fin (6 * 256) => gathered V (1280 + k)) fun i => (ev_fst p).via
      ((inferInstance : Ev E (pair w i.w) (1280 + i.a.val) (sized _) _ _).tight (b := 13) (size_lt.2 (by omega))) (gathered_made.spec E V _)
    refine ((inferInstance : Ev E w (∃ i, 4 ≤ #{g | (V i g).2 = true}) (sized 2) _ _).branch (e := gatherAll V) (r := maybe (pairs b)) (fun _ => test_zero)
      (fun e => evNone.as fun _ t => by rw [gatherAll, if_pos e]; exact t) fun e => (Ev.codes A B).tag 1 fun _ t => by
        rw [gatherAll, if_neg e]; exact holds_some ⟨t, fun _ => s _ _, fun _ => s _ _⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gather_roughs (X : Strings) (b₁ b₂ : Blk) : gatherAll (roughs X b₁ b₂) = gatherAll (values X b₁ b₂) := by
  have t (i g) : (roughs X b₁ b₂ i g).2 = (values X b₁ b₂ i g).2 := by rw [values, value_at]; exact tie_at ..
  have t' (i : Fin 64) (g) : (rough (X.bit i) b₁ b₂ [] g).2 = (values X b₁ b₂ i g).2 := by rw [values, value_at]; exact tie_at ..
  by_cases h : ∃ i, 4 ≤ #{g | (values X b₁ b₂ i g).2 = true}
  · rw [gatherAll, gatherAll, if_pos h, if_pos (by simpa only [t] using h)]
  · congr 1; funext i g
    have l : ((List.finRange 44).filter fun g => (rough (X.bit i) b₁ b₂ [] g).2).length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      refine (card_le_card fun g => ?_).trans (Nat.le_of_lt_succ (not_le.1 (not_exists.1 h i)))
      exact fun e => mem_filter.2 ⟨mem_univ _, (t' i g).symm.trans (List.mem_filter.1 (List.mem_toFinset.1 e)).2⟩
    rw [roughs, rough, tied, List.take_of_length_le l, values, value_at]
    split_ifs with e
    · rfl
    · refine (valueAt_untied (lo_lt ..) ?_).symm
      rw [List.mem_filter] at e; exact Bool.eq_false_iff.2 fun e' => e ⟨List.mem_finRange g, e'⟩
theorem samp_made (v₁ v₂ : ℕ × ℕ) (k : ℕ) : Made (61900 + 28 * k) fun c => ∀ b, Both (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) k →
    (∀ B ∈ [blk v₁.1 v₁.2, blk v₂.1 v₂.2], 255 * 2 ^ B.m.length + total B < 2 ^ b) → ∀ E (X : Strings),
    Ev E (code X) (gaussianSample v₁ v₂ X) (maybe (pairs b)) c (102000000 + 872400 * k) :=
  ⟨_, fun b h l E X => by
    have T : Ev E (code X) X (table (sized 1090)) _ _ := Ev.load (r := sized 1090) (ev_id (listed_code (fun y => ⟨rfl, Small.out y⟩) X)) fun z => ev_id z.ok
    have F := Ev.beside' ((facts_made _ 2289 20 k).spec h.one (by decide) (by decide) E (code X))
      ((facts_made _ (2269 + 20 * (blk v₁.1 v₁.2).m.sum) 24 k).spec h.two (by have := h.room; omega) le_rfl E (code X))
    rw [samp_values, ← gather_roughs]
    exact ((T.via F fun u t => roughs_made.spec k E X _ _ u t h).comp fun w p => gather_made.spec b E _ w p fun _ _ => abs_valueAt h l ..).le
      (by simp only [wd_eq, show Nat.size 320 = 9 by decide +kernel]; omega),
    Sized.out.trans (by simp only [sz, show Nat.size 320 = 9 by decide +kernel]; omega)⟩
theorem good {v : ℕ × ℕ} (h : InRange v) (l : (ladder v.1 v.2).length ≤ 12) (s : (ladder v.1 v.2).sum ≤ k)
    (t : wsum (ladW (ladder v.1 v.2)) (fun _ => true) 0 < 2 ^ 16) : Good (blk v.1 v.2) k := by
  obtain ⟨thr, al, e, -, -, c, -⟩ := alias_exact _ (WAll.weightsOK_all v.1 v.2 h.1 h.2.1 h.2.2)
  have : blk v.1 v.2 = ⟨ladder v.1 v.2, thr, al⟩ := by unfold blk; rw [e]; rfl
  rw [this]; exact ⟨c, l, s, t⟩
def Flat : PieceDist → Prop | .gauss a b => ladder a 256 = [] ∧ ladder b 256 = [] | .uniform => True
instance : ∀ d, Decidable (Flat d) | .gauss a b => inferInstanceAs (Decidable (ladder a 256 = [] ∧ ladder b 256 = [])) | .uniform => isTrue trivial
theorem ladders : ∀ ρ ∈ Rime.rows, Flat ρ.dist ∧ ∀ l ∈ [ladder (32 * ρ.V) 1, ladder ρ.V 1],
    l.length ≤ 12 ∧ l.sum ≤ 72 ∧ wsum (ladW l) (fun _ => true) 0 < 2 ^ 16 := by decide +kernel
theorem both_piece (h : ρ ∈ Rime.rows) {a b : ℕ} (e : ρ.dist = .gauss a b) : Both (blk a 256) (blk b 256) 0 ∧
    ∀ B ∈ [blk a 256, blk b 256], 255 * 2 ^ B.m.length + total B < 2 ^ 9 := by
  have f : FitsDist (.gauss a b) := e ▸ (fits_rows ρ h).2
  have l : Flat (.gauss a b) := e ▸ (ladders ρ h).1
  refine ⟨⟨good f.2.1 (by simp [l.1]) (by simp [l.1]) (by simp [l.1, ladW, wsum]), good f.2.2 (by simp [l.2]) (by simp [l.2]) (by simp [l.2, ladW, wsum]),
    by decide, by simp only [blk_m]; exact f.1⟩, fun B e => ?_⟩
  have : B.m = [] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at e; rcases e with rfl | rfl; exacts [(blk_m ..).trans l.1, (blk_m ..).trans l.2]
  simp [total, this, ladW, wsum]
theorem both_nonce (h : ρ ∈ Rime.rows) : Both (blk (32 * ρ.V) 1) (blk ρ.V 1) 72 ∧
    ∀ B ∈ [blk (32 * ρ.V) 1, blk ρ.V 1], 255 * 2 ^ B.m.length + total B < 2 ^ 22 := by
  have f := (fits_rows ρ h).1; have l := (ladders ρ h).2
  have a := l _ List.mem_cons_self; have b := l _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have g₁ := good f.2.1 a.1 a.2.1 a.2.2; have g₂ := good f.2.2 b.1 b.2.1 b.2.2
  refine ⟨⟨g₁, g₂, by decide, by simp only [blk_m]; exact f.1⟩, fun B e => ?_⟩
  have g : Good B 72 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at e; rcases e with rfl | rfl; exacts [g₁, g₂]
  have := g.total; have := Nat.pow_le_pow_right two_pos g.levels; omega
end Samplers
open Rime.Counted.Samplers
theorem piece_made (ρ : Row) : Made 61900 fun c => ρ ∈ Rime.rows → ∀ E (X : Strings),
    Ev E (code X) (ρ.dist.draw X) (maybe (pairs 9)) c 102000000 := by
  cases d : ρ.dist with
  | gauss a b => exact ⟨_, fun h => (samp_made (a, 256) (b, 256) 0).spec 9 (both_piece h d).1 (both_piece h d).2, Sized.out.trans (by decide)⟩
  | uniform => exact ⟨_, fun _ => bounded_made.spec, Sized.out.trans (by decide)⟩
theorem nonce_made (ρ : Row) : Made 64000 fun c => ρ ∈ Rime.rows → ∀ E (X : Strings),
    Ev E (code X) (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X) (maybe (pairs 22)) c 164812800 :=
  ⟨_, fun h => (samp_made (32 * ρ.V, 1) (ρ.V, 1) 72).spec 22 (both_nonce h).1 (both_nonce h).2, Sized.out.trans (by decide)⟩
end Rime.Counted
