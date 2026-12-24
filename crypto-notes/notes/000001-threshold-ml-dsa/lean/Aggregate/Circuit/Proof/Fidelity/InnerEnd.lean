import Aggregate.Circuit.Proof.Fidelity.InnerWords
open Aggregate.Iop.ClaimFold Aggregate.Iop.Entries Aggregate.Iop.KeyLists

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown.End

open Aggregate.Iop.Oracle Aggregate.Iop.Placement Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Events Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

theorem lists_salt {X s tag ch rs} (h : Lists X s tag ch rs) : ch.start.salt = s := by
  induction h with
  | first => rfl
  | next => assumption

theorem step4_facts {e : Entries.Entry} {s : Entries.Shape} {n : ℕ} (hs : s.Holds n) (h : e.Step4 s n) :
    e.t < 2 ^ (s.lc - s.ln) ∧ ∀ o ∈ e.bm, o < 2 ^ s.ln := by
  obtain ⟨h1, h2, -, -⟩ := h
  have hH : s.H ≤ 2 ^ s.ln := by
    unfold Shape.H; split_ifs; exacts [Nat.sub_le _ _, le_rfl]
  refine ⟨?_, fun o ho => lt_of_lt_of_le (h2 o ho) ((min_le_left _ _).trans hH)⟩
  have a : s.H * e.t < n := by
    have := (lt_min_iff.1 h1).2; omega
  exact lt_of_mul_lt_mul_left (a.trans_le hs.2.2) (Nat.zero_le _)

variable {Nw : ℕ} {β : Type}

theorem acc_true (F : Fixed Nw) (b : Cls) (y : System β) (st : List Word) (σ : ℕ → K) (u)
    (mt : List (ClaimFold.Entry E4)) (h1 : y.pinned.MU = (pinOf b).MU) (h2 : y.pinned.M = (pinOf b).M)
    (hk : ∀ P : ℕ → E4, (sysOf F b []).tab P =
      entrySum y.pinned.MU y.pinned.M y.pinned.key fun i => P i)
    (m : ∀ i < 36 + 4 * nv b, σ (stmt i) = Fields.word (st.getD i 0).val) (h : AccTrue F b st mt) :
    let a := Fold.acc (unit u) embAlg σ (y.pinned.MU + y.pinned.M + 6)
    entrySum y.pinned.MU y.pinned.M y.pinned.key a.1 +
      entrySum y.pinned.MU y.pinned.M mt a.1 = a.2 := by
  have hn : y.pinned.MU + y.pinned.M + 6 = nv b := by rw [h1, h2, nv]
  have el : ∀ i ≤ nv b, Fold.el (unit u) embAlg ((List.range 4).map fun l => σ (stmt (32 + 4 * i + l))) =
      F.e4 fun l => st.getD (32 + 4 * i + l) 0 := fun i hi => by
    rw [List.map_congr_left fun l hl => m _ (by have := List.mem_range.1 hl; omega), F.low4]
    exact el_words u fun l => (st.getD (32 + 4 * i + l) 0).val
  obtain ⟨P, hP⟩ : ∃ P : ℕ → E4, P = fun k => F.e4 fun l => st.getD (32 + 4 * (nv b - 1 - k) + l) 0 :=
    ⟨_, rfl⟩
  have e1 : (Fold.acc (unit u) embAlg σ (y.pinned.MU + y.pinned.M + 6)).1 =
      fun k : Fin (y.pinned.MU + y.pinned.M + 6) => P k := by
    funext k
    rw [hP, ← hn]
    exact el _ (by omega)
  have e2 : (Fold.acc (unit u) embAlg σ (y.pinned.MU + y.pinned.M + 6)).2 =
      F.e4 fun l => st.getD (32 + 4 * nv b + l) 0 := by
    rw [← hn]; exact el _ hn.le
  intro a
  show entrySum _ _ _ (Fold.acc _ _ _ _).1 + entrySum _ _ _ (Fold.acc _ _ _ _).1 =
    (Fold.acc _ _ _ _).2
  rw [e1, e2, ← hk P, entrySum_cast h1 h2 mt P, hP]
  exact h

theorem digested_clear (p : Play β) {l k x a} (hl : p.y.whole.1.1[p.c]? = some l)
    (ha : p.y.kind.clearAt k x = some a) : p.digested.l.clear k x =
      BitVec.ofNat 64 (Ran.num ((p.y.ran (unit p.u) p.σ l.left).clear.getD a 0)) := by
  simp only [Play.digested, hl, Ran.Class.head, Head.on, ha, Option.map_some, Option.elim_some]

theorem unit_limbs : unit limbs.U = limbs := rfl

theorem inner_clear (F : Fixed Nw) (z : KeyLists.Bundle (KeyLists.each F)) (c k x : ℕ) :
    (z.inner c).clear k x = bitsOfK (z.W (F.clear z.cls c k x)) := by
  unfold KeyLists.Bundle.inner KeyLists.each
  dsimp only
  rw [clearOf]

theorem clear_of {F : Fixed Nw} {z : KeyLists.Bundle (KeyLists.each F)} {y : System β} {R pl} {c : ℕ}
    (H : Hosts F z.cls y R pl) (p : Play β) (h1 : p.y = y) (h2 : p.c = c) (h3 : p.u = limbs.U)
    (h4 : p.σ = asg (sysOf F z.cls []) pl z.W) {l} (hl : l ∈ p.y.whole.1.1[p.c]?) (k : ℕ)
    (hk : k < 16) (x : ℕ)
    (h : y.kind.clearAt k x ≠ none) : p.digested.l.clear k x = (z.inner c).clear k x := by
  subst h1 h2
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
  rw [digested_clear p hl ha, bits_num, inner_clear, ← H.clear z.W p.c l hl k hk x a ha, h3, h4, unit_limbs]

end Aggregate.Iop.Fidelity.Shown.End
