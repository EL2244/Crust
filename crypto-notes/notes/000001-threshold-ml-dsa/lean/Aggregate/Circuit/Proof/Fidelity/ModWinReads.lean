import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Aggregate.Circuit.Proof.Fidelity.OuterPartPins
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Outer.Proof.Scheme.Top
open Aggregate.Iop.ClaimFold Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Scheme

open Classical Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Placement Aggregate.Iop.Compile
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Fidelity.Shown (System)
open Aggregate.Iop.Fidelity.Shown.End (el_words entrySum_cast)
open Aggregate.Iop.KeyLists (bitWords wd)
open Aggregate.Iop.Mod.Compiled (own pinOf)
open Aggregate.Iop.Mod.Scheme (Fixed sysOf statement payload accWords nv shape AccTrue)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

def dimsAt (b : Cls) (coms : ℕ) (pre : List ℕ) : Dims :=
  ⟨(shape b).lc - (shape b).ln, 2 ^ (shape b).ln / 64, innerCount b, coms, 36 + 4 * Scheme.nv b, pre⟩

noncomputable def digestAt {Nw : ℕ} (F : Scheme.Fixed Nw) (com : Words Nw) (nm : Names) (c : ℕ) : List Word :=
  List.ofFn (F.dig (saltOf com) (code (nm c).2))

theorem room (b : Cls) (h : Scheme.table.lookup b.val ≠ none) :
    36 + 4 * Scheme.nv b + innerCount b * ((shape b).lc - (shape b).ln + 2 ^ (shape b).ln / 64 + 7) ≤
      2 ^ (pinOf Compiled.own b).ly.sl := by
  have t : ∀ x ∈ Scheme.table, ∀ b : Cls, b.val = x.1 →
      36 + 4 * Scheme.nv b + innerCount b * ((shape b).lc - (shape b).ln + 2 ^ (shape b).ln / 64 + 7) ≤
        2 ^ (pinOf Compiled.own b).ly.sl := by
    intro x hx b hb
    simp only [Scheme.table, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [Scheme.nv, pinOf, Compiled.own, shape, innerCount, Scheme.table, hb]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hy
  exact t (b.val, y) (by simp [e]) b rfl

theorem reads {Nw : ℕ} (F : Scheme.Fixed Nw) (com : Words Nw) (b : Cls) (nm : Names) (acc : ℕ → Word)
    (coms : ℕ) (pre : List ℕ) (σ : ℕ → K) (hb : Scheme.table.lookup b.val ≠ none)
    (m : ∀ i < 2 ^ (pinOf Compiled.own b).ly.sl, σ (stmt i) = (inK (Scheme.statement F com b nm acc)).getD i 0)
    (D : Dims) (hD : D = dimsAt b coms pre) :
    said σ 2 7 = inK (List.ofFn (F.key b)) ∧
    said σ 9 7 = inK ((List.range 7).map fun i => com.at (1 + i)) ∧ said σ 16 7 = inK (saltOf com) ∧
    ∀ c < D.k, digitsOf σ D c =
        (List.range D.height).map (fun l => if (nm c).1.t.testBit l then 1 else 0) ∧
      Fidelity.bitsOf σ D c = inK (bitWords (nm c).1.bm D.words) ∧
      digestOf σ D c = inK (digestAt F com nm c) := by
  obtain ⟨dig, hdig⟩ : ∃ dig : ℕ → List Word, dig = fun c =>
    (List.range D.height).map fun l => KeyLists.wd ((nm c).1.t.testBit l).toNat := ⟨_, rfl⟩
  have ld : ∀ c, (dig c).length = D.height := fun c => by simp [hdig]
  have lb : ∀ c, (bitWords (nm c).1.bm D.words).length = D.words := fun c => by simp [bitWords]
  have lg : ∀ c, (digestAt F com nm c).length = 7 := fun c => by simp [digestAt]
  obtain ⟨s1, s2⟩ := flatMap_split (fun c => dig c ++ bitWords (nm c).1.bm D.words ++ digestAt F com nm c)
    D.shown (fun c => by simp [ld, lb, lg, Dims.shown, add_assoc]) D.k
  obtain ⟨ac, hac⟩ : ∃ ac, ac = Scheme.accWords b acc := ⟨_, rfl⟩
  have la : ac.length + 32 = D.payload := by rw [hac, length_accWords, hD]; simp only [dimsAt]; omega
  obtain ⟨pay, hpay⟩ : ∃ pay, pay = (List.range D.k).flatMap
    fun c => dig c ++ bitWords (nm c).1.bm D.words ++ digestAt F com nm c := ⟨_, rfl⟩
  have e : Scheme.statement F com b nm acc = [1, 65535] ++ List.ofFn (F.key b) ++
      (List.range 7).map (fun i => com.at (1 + i)) ++ saltOf com ++ List.replicate 9 0 ++ ac ++ pay := by
    rw [hac, hpay, hdig, hD]; rfl
  rw [← hpay] at s1 s2
  have hr : D.payload + D.k * D.shown ≤ 2 ^ (pinOf Compiled.own b).ly.sl := by rw [hD]; exact room b hb
  have ls : (saltOf com).length = 7 := by simp [saltOf]
  have lk : (List.ofFn (F.key b)).length = 7 := by simp
  have lr : ((List.range 7).map fun i => com.at (1 + i)).length = 7 := by simp
  rw [e] at m
  generalize List.ofFn (F.key b) = ky at *
  generalize ((List.range 7).map fun i => com.at (1 + i)) = rt at *
  generalize saltOf com = sa at *
  obtain ⟨head, hh⟩ : ∃ head, head = [1, 65535] ++ ky ++ rt ++ sa ++ List.replicate 9 0 ++ ac := ⟨_, rfl⟩
  have lh : head.length = D.payload := by simp [hh, lk, lr, ls]; omega
  rw [← hh] at m
  have read : ∀ u v w : List Word, head ++ pay = u ++ v ++ w →
      ∀ a n, u.length = a → v.length = n → said σ a n = inK v := fun u v w h a n ha hm =>
    said_of (u := inK u) (w := inK w) (by rw [h]; simp [inK])
      (by rw [inK, List.length_map, List.length_append, lh, s1]; exact hr) m (by simpa [inK] using ha)
      (by simpa [inK] using hm)
  refine ⟨read [1, 65535] ky (rt ++ sa ++ List.replicate 9 0 ++ ac ++ pay)
      (by simp only [hh, List.append_assoc]) _ _ rfl lk,
    read ([1, 65535] ++ ky) rt (sa ++ List.replicate 9 0 ++ ac ++ pay)
      (by simp only [hh, List.append_assoc]) _ _ (by simp [lk]) lr,
    read ([1, 65535] ++ ky ++ rt) sa (List.replicate 9 0 ++ ac ++ pay)
      (by simp only [hh, List.append_assoc]) _ _ (by simp [lk, lr]) ls, fun c hc => ?_⟩
  obtain ⟨u, w, hu, hw⟩ := s2 c hc
  refine ⟨(read (head ++ u) (dig c) (bitWords (nm c).1.bm D.words ++ digestAt F com nm c ++ w)
      (by simp only [hw, List.append_assoc]) _ _ (by simp [lh, hu]) (ld c)).trans ?_,
    read (head ++ u ++ dig c) _ (digestAt F com nm c ++ w)
      (by simp only [hw, List.append_assoc]) _ _ (by simp [lh, hu, ld, add_assoc]) (lb c),
    read (head ++ u ++ dig c ++ bitWords (nm c).1.bm D.words) _ w
      (by simp only [hw, List.append_assoc]) _ _ (by simp [lh, hu, ld, lb, add_assoc]) (lg c)⟩
  simp [hdig, inK, Function.comp_def, word_bit]

variable {Nw : ℕ} {β : Type}

theorem acc_true (F : Scheme.Fixed Nw) (b : Cls) (y : System β) (st : List Word) (σ : ℕ → K) (u)
    (x : Names) (h1 : y.pinned.MU = (pinOf Compiled.own b).MU) (h2 : y.pinned.M = (pinOf Compiled.own b).M)
    (hk : ∀ P : ℕ → E4, (Scheme.sysOf F b []).tab P =
      entrySum y.pinned.MU y.pinned.M y.pinned.key fun i => P i)
    (m : ∀ i < 36 + 4 * Scheme.nv b, σ (stmt i) = Fields.word (st.getD i 0).val) (h : Scheme.AccTrue F b st x) :
    let a := Fold.acc (Shown.unit u) embAlg σ (y.pinned.MU + y.pinned.M + 6)
    entrySum y.pinned.MU y.pinned.M y.pinned.key a.1 +
      entrySum y.pinned.MU y.pinned.M
        (mtEntries (shape b).ln (innerCount b) fun c => Scheme.word (x c).2) a.1 = a.2 := by
  have hn : y.pinned.MU + y.pinned.M + 6 = Scheme.nv b := by rw [h1, h2, Scheme.nv]
  have el : ∀ i ≤ Scheme.nv b, Fold.el (Shown.unit u) embAlg ((List.range 4).map fun l => σ (stmt (32 + 4 * i + l))) =
      F.e4 fun l => st.getD (32 + 4 * i + l) 0 := fun i hi => by
    rw [List.map_congr_left fun l hl => m _ (by have := List.mem_range.1 hl; omega), F.low4]
    exact el_words u fun l => (st.getD (32 + 4 * i + l) 0).val
  obtain ⟨P, hP⟩ : ∃ P : ℕ → E4, P = fun k => F.e4 fun l => st.getD (32 + 4 * (Scheme.nv b - 1 - k) + l) 0 :=
    ⟨_, rfl⟩
  have e1 : (Fold.acc (Shown.unit u) embAlg σ (y.pinned.MU + y.pinned.M + 6)).1 =
      fun k : Fin (y.pinned.MU + y.pinned.M + 6) => P k := by
    funext k
    rw [hP, ← hn]
    exact el _ (by omega)
  have e2 : (Fold.acc (Shown.unit u) embAlg σ (y.pinned.MU + y.pinned.M + 6)).2 =
      F.e4 fun l => st.getD (32 + 4 * Scheme.nv b + l) 0 := by
    rw [← hn]; exact el _ hn.le
  intro a
  show entrySum _ _ _ (Fold.acc _ _ _ _).1 + entrySum _ _ _ (Fold.acc _ _ _ _).1 =
    (Fold.acc _ _ _ _).2
  rw [e1, e2, ← hk P, entrySum_cast h1 h2 _ P, hP]
  exact h

end Aggregate.Iop.Mod.Fidelity.End
