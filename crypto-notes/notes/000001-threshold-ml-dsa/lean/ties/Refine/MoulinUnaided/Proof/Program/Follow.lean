import Refine.MoulinUnaided.Proof.Program.Forms
import Refine.MoulinUnaided.Proof.Program.Staged
/-! # From stages under each view to the model's rounds

Replies come one round at a time, while a view fixes them all. So the state of the code is followed under every view
that fits the replies so far. The model's own view, with 0 for all that has not come, is one of them. -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.Moulin.Engine (Form Var)

theorem spec_all {α ι : Type} {m : Result α} {P : ι → Prop} {Q : ι → α → Prop} {i₀} (h₀ : P i₀) (h : ∀ i, P i → m ⦃ Q i ⦄) :
    m ⦃ x => ∀ i, P i → Q i x ⦄ := by
  obtain ⟨y, rfl, -⟩ := spec_imp_exists (h i₀ h₀)
  exact (spec_ok _).2 fun i hi => (spec_ok _).1 (h i hi)

variable {V : View} {m n : ℕ}
theorem before_succ (hn : 4 ≤ n) : before V (n + 1) = before V n ++ round V n := by
  rw [before, before, show n + 1 - 4 = (n - 4) + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show 4 + (n - 4) = n by omega]
theorem before_low (hn : n ≤ 4) : before V n = [] := by rw [before, show n - 4 = 0 by omega]; rfl
theorem before_prefix (h : m ≤ n) : before V m <+: before V n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n _ ih =>
    by_cases h4 : 4 ≤ n
    · exact before_succ h4 ▸ ih.trans (List.prefix_append _ _)
    · rw [before_low (n := n + 1) (by omega)]; rwa [before_low (n := n) (by omega)] at ih
theorem mem_before (hk : V.k.Valid) {x : Lab} : x ∈ before V n ↔ V.Shows x ∧ x.round V.k < n := by
  simp only [before, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, hx⟩
    obtain ⟨s, e⟩ := (mem_round hk h1 x).1 hx
    exact ⟨s, by omega⟩
  · rintro ⟨s, lt⟩
    have := (MoulinUnaided.Proof.Names.flight_le s).1
    exact ⟨_, ⟨this, by omega⟩, (mem_round hk this x).2 ⟨s, rfl⟩⟩
theorem prefix_at {α : Type} {l l' : List α} (h : l <+: l') {j : ℕ} {a} (e : l[j]? = some a) : l'[j]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

variable {V₀ : View} {s s₀ : Lab → Fp}
theorem round_re (a : ∀ x, x.round V₀.k < m → s₀ x = s x) : round (V₀.re s) m = round (V₀.re s₀) m := by
  unfold round
  dsimp only
  split
  · unfold batchRound
    split <;> try rfl
    have e (i) : (V₀.re s).taken i = (V₀.re s₀).taken i := by
      show takenBy s i = takenBy s₀ i
      unfold takenBy
      rw [a (.good (.try i 0)) (show 10 < 11 by omega), a (.good (.try i 1)) (show 10 < 11 by omega)]
    simp only [e]
  all_goals rfl
theorem pass_re (hn : 0 < n) (a : ∀ x, x.round V₀.k < n → s₀ x = s x) : Pass (V₀.re s) (n - 1) ↔ Pass (V₀.re s₀) (n - 1) := by
  refine and_congr (imp_congr_right fun h => ?_) (imp_congr_right fun h => ?_)
  · have e (c) : s (.good c) = s₀ (.good c) := (a (.good c) (show 10 < n by omega)).symm
    simp only [View.Goods, View.goods, e]
  · have e (c) : s (.cube c) = s₀ (.cube c) := (a (.cube c) (show 5 < n by omega)).symm
    simp only [View.Cubes, e]
theorem told_re (a : ∀ x, x.round V₀.k < n → s₀ x = s x) {x} (hx : (V₀.re s₀).Shows x) (hn : x.round V₀.k ≤ n) :
    ev V₀.k ((V₀.re s₀).told x) = ev V₀.k ((V₀.re s).told x) := funext fun σ =>
  (MoulinUnaided.Proof.Names.near_same (V := V₀.re s₀) (φ := LinearMap.proj σ ∘ₗ ev V₀.k) (φ' := LinearMap.proj σ ∘ₗ ev V₀.k) a rfl
    (fun _ => rfl) fun _ => rfl).told hx hn fun _ _ => rfl

variable (V₀) (σ : ℕ → Fp)
/-- The view s and the values vals fit the values hist that have come. -/
structure Fit (hist : List Fp) (x : (Lab → Fp) × (ℕ → Fp)) : Prop where
  told : Told (V₀.re x.1) ⟨x.2, σ⟩
  hist : ∀ i < hist.length, x.2 i = hist.getD i 0
/-- The model's view before round n. -/
structure Now (n : ℕ) (s : Lab → Fp) (hist : List Fp) : Prop where
  len : hist.length = (shownOf V₀.k).length + (before (V₀.re s) n).length
  sq : ∀ x, x.Uses V₀.k → ∃ i, (shownOf V₀.k)[i]? = some (prodAt V₀.k (.sign x)) ∧ hist.getD i 0 = V₀.sq x
  low : ∀ j l, (before (V₀.re s) n)[j]? = some l → hist.getD ((shownOf V₀.k).length + j) 0 = s l
  high : ∀ l, l ∉ before (V₀.re s) n → s l = 0
structure Seen (n : ℕ) (s : Lab → Fp) (seen : List (List (Form × Fp))) : Prop where
  now : Now V₀ n s (seen.flatten.map (·.2))
  len : seen.length + 3 = n
  forms : seen.flatten.map (fun x => evF V₀.k x.1) =
    (shownOf V₀.k).map cell ++ (before (V₀.re s) n).map fun l => ev V₀.k ((V₀.re s).told l)
  supp : ∀ x ∈ seen.flatten, x.1 ∈ supp V₀.k
  last : 4 < n → (seen.getLastD []).map (·.2) = (round (V₀.re s) (n - 1)).map s

variable {V₀ σ} {hist : List Fp} (hk : V₀.k.Valid) (hn : n ≤ V₀.k.last + 1)
include hk hn
theorem Now.fit (a : Now V₀ n s hist) : Fit V₀ σ hist (s, fun i => hist.getD i 0) := by
  have pre : before (V₀.re s) n <+: plan (V₀.re s) := before_prefix hn
  refine ⟨⟨hk, a.sq, fun j l e => ?_, fun l hl => a.high l fun h => hl (pre.subset h)⟩, fun _ _ => rfl⟩
  by_cases hj : j < (before (V₀.re s) n).length
  · refine a.low j l ?_
    have := prefix_at pre (List.getElem?_eq_getElem hj)
    rw [List.getElem?_eq_getElem hj, ← this, e]
  · refine (List.getD_eq_default _ _ (by rw [a.len]; exact Nat.add_le_add_left (by omega) _)).trans (a.high l fun h => ?_).symm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    have lt := (List.getElem?_eq_some_iff.1 hi).1
    have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 (plan_nodup (V := V₀.re s) hk)).1 (e.trans (prefix_at pre hi).symm)
    omega
theorem Now.agree {x} (a : Now V₀ n s₀ hist) (f : Fit V₀ σ hist x) : ∀ m ≤ n,
    (∀ y, y.round V₀.k < m → s₀ y = x.1 y) ∧ before (V₀.re x.1) m = before (V₀.re s₀) m
  | 0, _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | m + 1, hm => by
    obtain ⟨e, b⟩ := a.agree f m (by omega)
    have b' : before (V₀.re x.1) (m + 1) = before (V₀.re s₀) (m + 1) := by
      by_cases h4 : 4 ≤ m
      · rw [before_succ h4, before_succ h4, b, round_re e]
      · rw [before_low (by omega), before_low (by omega)]
    refine ⟨fun y hy => ?_, b'⟩
    by_cases mem : y ∈ before (V₀.re s₀) (m + 1)
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
      have h1 := prefix_at (before_prefix hm) hj
      have h2 := f.told.sh j y (prefix_at (before_prefix (hm.trans hn)) (b' ▸ hj))
      have lt := (List.getElem?_eq_some_iff.1 h1).1
      exact (a.low j y h1).symm.trans ((f.hist _ (by rw [a.len]; omega)).symm.trans h2)
    · rw [a.high y fun h => mem ((mem_before (V := V₀.re s₀) hk).2 ⟨((mem_before (V := V₀.re s₀) hk).1 h).1, hy⟩)]
      exact (f.told.rest y fun h => mem (b' ▸ (mem_before (V := V₀.re x.1) hk).2 ⟨(mem_plan (V := V₀.re x.1) hk y).1 h, hy⟩)).symm
omit hn in
/-- The view and what was seen after one more round. -/
theorem Seen.next {seen} (a : Seen V₀ n s₀ seen) (h4 : 4 ≤ n) (hn : n ≤ V₀.k.last) {v : List Fp}
    (hv : v.length = (round (V₀.re s₀) n).length) :
    Seen V₀ (n + 1) ((V₀.re s₀).hear (round (V₀.re s₀) n) v).sh
      (seen ++ [((round (V₀.re s₀) n).map ((placing V₀.k).form V₀.k ∘ (V₀.re s₀).told)).zip v]) := by
  set l := round (V₀.re s₀) n with hl
  set s₁ := ((V₀.re s₀).hear l v).sh
  have mem {x} : x ∈ l ↔ (V₀.re s₀).Shows x ∧ x.round V₀.k = n := mem_round (V := V₀.re s₀) hk h4 x
  have e (x) (hx : x.round V₀.k < n) : s₀ x = s₁ x := (if_neg fun h => by have := (mem.1 h).2; omega).symm
  have rd {m} (hm : m ≤ n) : round (V₀.re s₁) m = round (V₀.re s₀) m := round_re fun x hx => e x (by omega)
  have b : before (V₀.re s₁) (n + 1) = before (V₀.re s₀) n ++ l := by
    rw [hl, ← before_succ h4]
    refine List.flatMap_congr fun m hm => rd ?_
    have := List.mem_range'_1.1 hm; omega
  have nd : (before (V₀.re s₀) n ++ l).Nodup :=
    (before_succ h4 ▸ before_prefix (V := V₀.re s₀) (Nat.succ_le_succ hn)).sublist.nodup (plan_nodup (V := V₀.re s₀) hk)
  have snd : ((l.map ((placing V₀.k).form V₀.k ∘ (V₀.re s₀).told)).zip v).map (·.2) = v := List.map_snd_zip (by simp [hv])
  have fst : ((l.map ((placing V₀.k).form V₀.k ∘ (V₀.re s₀).told)).zip v).map (·.1) = l.map _ := List.map_fst_zip (by simp [hv])
  have at' {j x} (hj : l[j]? = some x) : s₁ x = v.getD j 0 := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact (if_pos (List.getElem_mem lt)).trans (by rw [nd.of_append_right.idxOf_getElem])
  have len := a.now.len
  refine ⟨⟨?_, fun x hx => ?_, fun j x hj => ?_, fun x hx => ?_⟩, by simp [← a.len], ?_, fun x hx => ?_, fun _ => ?_⟩
  · simp only [List.flatten_append, List.map_append, List.flatten_singleton, snd, List.length_append, len, b, hv]; omega
  · obtain ⟨i, hi, e⟩ := a.now.sq x hx
    have := (List.getElem?_eq_some_iff.1 hi).1
    exact ⟨i, hi, by rw [List.flatten_append, List.map_append, List.getD_append _ _ _ _ (by omega), e]⟩
  · rw [List.flatten_append, List.map_append, List.flatten_singleton, snd]
    rw [b] at hj
    by_cases lt : j < (before (V₀.re s₀) n).length
    · rw [List.getElem?_append_left lt] at hj
      rw [List.getD_append _ _ _ _ (by omega), a.now.low j x hj]
      exact e x ((mem_before (V := V₀.re s₀) hk).1 (List.mem_of_getElem? hj)).2
    · rw [List.getElem?_append_right (by omega)] at hj
      rw [List.getD_append_right _ _ _ _ (by omega), at' hj, len]
      congr 1; omega
  · rw [b, List.mem_append, not_or] at hx
    exact (if_neg hx.2).trans (a.now.high x hx.1)
  · rw [List.flatten_append, List.map_append, a.forms, List.flatten_singleton, b, List.map_append, List.append_assoc]
    refine congrArg _ (congrArg₂ _ ?_ ?_)
    · refine List.map_congr_left fun x hx => ?_
      obtain ⟨h1, h2⟩ := (mem_before (V := V₀.re s₀) hk).1 hx
      exact told_re e h1 h2.le
    · rw [show (fun x : Form × Fp => evF V₀.k x.1) = evF V₀.k ∘ (·.1) from rfl, ← List.map_map, fst, List.map_map]
      refine List.map_congr_left fun x hx => (evF_form hk _).trans (told_re e (mem.1 hx).1 (mem.1 hx).2.le)
  · rw [List.flatten_append, List.mem_append, List.flatten_singleton] at hx
    refine hx.elim (a.supp x) fun hx => ?_
    obtain ⟨y, -, e⟩ := List.mem_map.1 (List.of_mem_zip (a := x.1) (b := x.2) hx).1
    exact e ▸ supp_form hk _
  · rw [List.getLastD_concat, snd, Nat.add_sub_cancel, rd le_rfl, ← hl]
    refine List.ext_getElem (by simp [hv]) fun i h1 h2 => ?_
    rw [List.getElem_map, at' (List.getElem?_eq_getElem _), List.getD_eq_getElem]

omit hk hn in
theorem pass_last (hk : V.k.Valid) : Pass V V.k.last := by
  refine ⟨fun h => ?_, fun h e => ?_⟩
  · revert h; cases V.k <;> simp [Kind.last]
  · rw [e] at h; cases h
omit hn in
theorem follows [Ext] {G : Moulin.Engine.Setup} {T : Type} (h : Holder)
    {stage : T → program.Program → Result (core.result.Result Bool error.Abort × T × program.Program)}
    {why : List (List (Form × Fp)) → error.Abort} {Keeps : T → program.Program → Moulin.Engine.Results → Prop}
    {whyV : View → ℕ → error.Abort} {KeepsV : View → Run → T → program.Program → Prop}
    {Inv : View → Run → ℕ → T → program.Program → Prop} {L : layout.Layout}
    (staged : ∀ s vals, Told (V₀.re s) ⟨vals, baseOf V₀.k h⟩ → Staged (V₀.re s) ⟨vals, baseOf V₀.k h⟩ stage (whyV (V₀.re s))
      (KeepsV (V₀.re s) ⟨vals, baseOf V₀.k h⟩) (Inv (V₀.re s) ⟨vals, baseOf V₀.k h⟩))
    (hwhy : ∀ n s seen, 4 ≤ n → Seen V₀ n s seen → ¬ Pass (V₀.re s) (n - 1) → whyV (V₀.re s) (n - 1) = why seen)
    (hkeeps : ∀ s vals t p, p.layout = L → KeepsV (V₀.re s) ⟨vals, baseOf V₀.k h⟩ t p → Keeps t p ((V₀.re s).outs (placing V₀.k))) :
    ∀ f n s₀ seen t p, n + f = V₀.k.last + 1 → 4 ≤ n → Seen V₀ n s₀ seen →
      (∀ x, Fit V₀ (baseOf V₀.k h) (seen.flatten.map (·.2)) x →
        St (V₀.re x.1) ⟨x.2, baseOf V₀.k h⟩ p (before (V₀.re x.1) n) (before (V₀.re x.1) n).length (2 ^ 26 * n) ∧
          Inv (V₀.re x.1) ⟨x.2, baseOf V₀.k h⟩ n t p) → (4 < n → p.waiting.val = []) → p.layout = L →
      Follows V₀.k h stage why Keeps
        (if Pass (V₀.re s₀) (n - 1) then steps (G := G) (placing V₀.k) none f n (V₀.re s₀) else .done none) seen t p
  | 0, n, s₀, seen, t, p, hf, h4, a, inv, _, lay => by
    obtain rfl : n = V₀.k.last + 1 := hf
    have fit := a.now.fit (σ := baseOf V₀.k h) hk le_rfl
    obtain ⟨st, iv⟩ := inv _ fit
    rw [if_pos (show Pass (V₀.re s₀) (V₀.k.last + 1 - 1) from pass_last (V := V₀.re s₀) hk), steps, Follows]
    refine spec_mono ((staged _ _ fit.told).last t p st iv) fun y ⟨e, ep, kp⟩ => ⟨e, ep ▸ hkeeps _ _ _ _ lay kp, ep ▸ ?_⟩
    refine weighs st.good.toFormed st.oneAt (st.heard.trans st.count.symm) (st.opens.trans a.forms.symm) a.supp fun i => ?_
    exact (List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.2)).trans (List.getElem_map _)
  | f + 1, n, s₀, seen, t, p, hf, h4, a, inv, wait, lay => by
    have hn : n ≤ V₀.k.last := by omega
    have fit := a.now.fit (σ := baseOf V₀.k h) hk (by omega)
    have all := spec_all fit fun x hx => (staged _ _ hx.told).step n t p h4 hn (inv x hx).1 wait (inv x hx).2
    by_cases pass : Pass (V₀.re s₀) (n - 1)
    swap
    · rw [if_neg pass, Follows]
      refine spec_mono all fun y hy => ?_
      have := hy _ fit
      rwa [if_neg pass, hwhy n s₀ seen h4 a pass] at this
    rw [if_pos pass, steps, Follows, order_eq (V := V₀.re s₀) hk h4]
    refine spec_mono all fun y hy => ?_
    have agree {x} (hx : Fit V₀ (baseOf V₀.k h) (seen.flatten.map (·.2)) x) := a.now.agree hk (by omega) hx n le_rfl
    have now {x} (hx : Fit V₀ (baseOf V₀.k h) (seen.flatten.map (·.2)) x) := by
      have := hy x hx
      rw [if_pos ((pass_re (by omega) (agree hx).1).2 pass)] at this
      exact this
    obtain ⟨e, st, -, lay'⟩ := now fit
    refine ⟨e, spec_mono (pending_spec st.good) fun z hz => ?_, fun sums heard hs hl => ?_⟩
    · rw [st.opens, st.heard, before_succ h4, List.map_append, ← List.append_assoc,
        List.drop_left' (by simp), List.map_map] at hz
      rw [List.map_map]
      exact (List.map_congr_left fun l _ => share_form hk h _ : List.map _ _ = List.map _ _) ▸ hz
    rw [List.length_map] at hl
    have a' := a.next hk h4 hn hl
    have snd : (((round (V₀.re s₀) n).map ((placing V₀.k).form V₀.k ∘ (V₀.re s₀).told)).zip heard.v).map (·.2) = heard.v :=
      List.map_snd_zip (by simp [hl])
    have less {x} (hx : Fit V₀ (baseOf V₀.k h) ((seen ++ [((round (V₀.re s₀) n).map
        ((placing V₀.k).form V₀.k ∘ (V₀.re s₀).told)).zip heard.v]).flatten.map (·.2)) x) :
        Fit V₀ (baseOf V₀.k h) (seen.flatten.map (·.2)) x ∧
          ∀ i < heard.v.length, x.2 ((seen.flatten.map (·.2)).length + i) = heard.v.getD i 0 := by
      have := hx.hist
      rw [List.flatten_append, List.map_append, List.flatten_singleton, snd, List.length_append] at this
      exact ⟨⟨hx.told, fun i hi => (this i (by omega)).trans (List.getD_append _ _ _ _ hi)⟩,
        fun i hi => (this _ (by omega)).trans (by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left])⟩
    have fit' := a'.now.fit (σ := baseOf V₀.k h) hk (by omega)
    have recv := spec_all fit' fun x hx => by
      obtain ⟨f1, f2⟩ := less hx
      obtain ⟨-, st, -⟩ := now f1
      have vl : y.2.2.values.val.length = (seen.flatten.map (·.2)).length := by rw [st.heard, a.now.len, (agree f1).2]
      exact receive_spec st.good (n := heard.v.length) (sums := sums)
        (by rw [st.count, st.heard, next, before_succ h4, round_re (agree f1).1, List.length_append, hl]; exact Nat.add_assoc ..)
        ⟨(words_iff.1 hs).1, fun i hi => ((words_iff.1 hs).2 i hi).congr (vl ▸ f2 i hi).symm⟩
    refine spec_mono recv fun p' hp' => ?_
    have ih := follows (G := G) h staged hwhy hkeeps f (n + 1) _ _ y.2.1 p' (by omega) (by omega) a' (fun x hx => ?_)
      (fun _ => (hp' _ fit').2.2.2.2.2.1) ((hp' _ fit').2.1.layout.trans (lay'.trans lay))
    · dsimp only
      split_ifs with c <;> split_ifs at ih with d
      exacts [ih, absurd c.2 d, absurd ⟨fun _ _ h => (nomatch h), d⟩ c, ih]
    obtain ⟨g, l, o, c, v, -, u, z⟩ := hp' x hx
    obtain ⟨-, st, iv, -⟩ := now (less hx).1
    refine ⟨⟨g, l.layout ▸ st.layout, o.trans st.opens, fun b hb => st.used b ?_, v.trans st.count, z ▸ st.size⟩,
      (staged _ _ hx.told).mono _ _ _ _ iv l⟩
    rwa [Used, u] at hb
end Refine.MoulinUnaided.Prog
