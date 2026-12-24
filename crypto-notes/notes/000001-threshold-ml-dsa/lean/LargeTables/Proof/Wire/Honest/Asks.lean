import LargeTables.Proof.Wire.Honest.Release

/-! # Honest runs on messages: opening bodies in order, and the showing -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus Position)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Guide Late Full viewAt numbers dAt cAt zAt PassAt Frame Local marks after split_toList only_call law_each asks_late
  releases_late next_zero)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R}
  {G : Guide p} {sealed : Prop} {sums : List Sums} {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K} {m : p.Party → Mine R} {l : Listing p} {s₀ s : St R}

variable (H g C key G sums V b l) in
/-- A pass shows a short value, and the sums of a refusal do not open the locks to one. -/
def Sizes (sealed : Prop) : Prop := ∀ i : Fin 16, ∀ x ∈ l.positions[i.val]?, let z := zAt H key G V l i; let e := (sums.getD x.attempt 0).1
  IsShort (z + e) ∧ (sealed → ∀ (v : View p) (k : p.Party → R.K), (∀ j ∈ l.signers \ C, k j = ranked (b x.attempt) l.signers j + keyAt g .lock v i j) →
    ¬ IsShort (z + ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j (lockAt g v i j (keyAt g .lock v i j) - lockAt g v i j (k j)) + e))
theorem law_bodies (T : Tally R) (v : View p) (i : Fin 16) (K : Stock R) (c : p.Party → (Terms R × Terms R) × Vec 5 Fq)
    (u : p.Party → (Fin 16 → Terms R × Terms R) × (Fin 16 → Vec 5 Fq)) (hu : ∀ j ∈ v.list.signers \ C, T.msg (.release v) j = u j)
    (hc : ∀ j ∈ v.list.signers \ C, c j = if p.chain then g (.hash (.body v i j (T.wrap v.list.coin j, (List.range i).map fun k => T.next v.list.coin k j))) else 0) :
    let S := v.list.signers; ∃ k₁ k₂ : Terms R, (∀ k, k₁ k = ∑ j ∈ S \ C, (((u j).1 i).1 k - (c j).1.1 k)) ∧ (∀ k, k₂ k = ∑ j ∈ S \ C, (((u j).1 i).2 k - (c j).1.2 k)) ∧
      lawWith (below H g C Q C' key) (T.bodies C v i) K =
        PMF.pure (((k₁, k₂), ∑ j ∈ S \ C, weighted (R := R) S j ((u j).2 i - (c j).2 - lockAt g v i j (k₁ j))), K) := by
  intro S
  let c' (j : p.Party) : (Terms R × Terms R) × Vec 5 Fq :=
    if p.chain then g (.hash (.body v i j (T.wrap v.list.coin j, (List.range i).map fun k => T.next v.list.coin k j))) else 0
  let u' (j : p.Party) : (Fin 16 → Terms R × Terms R) × (Fin 16 → Vec 5 Fq) := T.msg (.release v) j
  let k₁ : Terms R := fun k => ∑ j ∈ S \ C, (((u' j).1 i).1 k - (c' j).1.1 k)
  refine ⟨k₁, fun k => ∑ j ∈ S \ C, (((u' j).1 i).2 k - (c' j).1.2 k), fun k => sum_congr rfl fun j hj => by rw [hc j hj, ← hu j hj],
    fun k => sum_congr rfl fun j hj => by rw [hc j hj, ← hu j hj], ?_⟩
  rw [Tally.bodies, lawWith_seq, law_each (a := c') fun j => by
    simp only [c']; split_ifs
    · exact law_opens ..
    · rfl, PMF.pure_bind, lawWith_seq, law_each (a := fun j => lockAt g v i j (k₁ j)) fun j => law_opens .., PMF.pure_bind,
    sum_congr (s₂ := S \ C) (f := fun j => weighted (R := R) S j ((u j).2 i - (c j).2 - lockAt g v i j (k₁ j))) rfl fun j hj => by rw [hc j hj, ← hu j hj]]
  rfl
variable (H g C key G sealed sums V m l s₀) in
/-- The list has stopped at the pass i. -/
structure Stopped (counts : List ℕ) (i : ℕ) (s : St R) : Prop extends Base C sealed sums V m l s₀ s where
  loc : p.chain → ∀ j ∈ l.signers \ C, Local H key G V l s₀.2.desk.book s.2.desk.book counts j
  le : i < counts.sum ∧ counts.sum ≤ l.positions.length
  drawn : ∀ i < l.positions.length, s.2.desk.shifts (V.coins l.coin, l, i) ≠ none
  lock : ∀ j ∈ l.signers \ C, s.1.lock l.coin i j = keyAt g .lock (home (seen H key G V l counts) i) i j

theorem ask_one (fit : Fits C C' key n V b m l) (sz : Sizes H g C key G sums V b l sealed) {counts asked}
    (h : Phase H g C key G sealed sums V m l s₀ counts asked s) (lt : asked < counts.sum) :
    All H g C C' Q key named G sealed sums (ask (.ask l.coin)) s fun z t => if PassAt H key G V l asked then
      z = some (some (zAt H key G V l asked)) ∧ Stopped H g C key G sealed sums V m l s₀ counts asked t
      else z = some none ∧ Phase H g C key G sealed sums V m l s₀ counts (asked + 1) t := .ask fun r hr good => by
  obtain ⟨T, K⟩ := s
  have hl : asked < l.positions.length := lt.trans_le h.le.1
  obtain ⟨i, rfl⟩ : ∃ i : Fin 16, i.val = asked := ⟨⟨asked, hl.trans_le fit.len.2⟩, rfl⟩
  obtain ⟨re, rel, hm, ms⟩ := h.bodies i lt
  set u := home (seen H key G V l counts) i with hu
  have e := List.getElem?_eq_getElem hl
  have px : position u i = l.positions[i.val] := List.getD_eq_getElem _ _ hl
  simp only [clerk, show T.asked l.coin = _ from h.asked, show T.released l.coin i = _ from re, Option.elim_some, Fin.ofNat_val_eq_self] at hr
  obtain ⟨k₁, k₂, t1, t2, law⟩ := law_bodies (H := H) (Q := Q) (C' := C') (key := key) T u i K (cover' g u i) _ ms fun j hj => by
    rw [cover']; split_ifs with ch
    · rw [bodyAt, show T.wrap u.list.coin j = _ from h.wrap.1 j hj, List.map_congr_left (g := fun k => T.next u.list.coin k j) fun k hk => by
        rw [hm k (List.mem_range.1 hk).le]; exact (h.next ch k (List.mem_range.1 hk) j hj).symm]
      rfl
    · rfl
  have tot (k) (hk : k ∈ l.signers \ C) := fit.release_sum (g := g) key.1.2 (chalsOf H key G V l) (v := u) rfl hl rel hk
  replace t1 (k) (x : k ∈ l.signers \ C) := (t1 k).trans (tot k x).1
  replace t2 (k) (x : k ∈ l.signers \ C) (ch) := (t2 k).trans ((tot k x).2 ch)
  have sh := fit.release_shut (g := g) key.1.2 (chalsOf H key G V l) (v := u) rfl hl rel k₁
  rw [show V.masks (position u i).attempt + modq (scale ((chalsOf H key G V l).getD i 0) key.2.1) = zAt H key G V l i by
    simp [zAt, e, px, chalsOf, List.getD_eq_getElem?_getD, hl]] at sh
  rw [lawWith_seq, law, PMF.pure_bind] at hr
  erw [sh] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  dsimp only at good ⊢
  have pa : PassAt H key G V l i ↔ (V.kits (position u i).kit).Passes (index (u.numbers.getD i 0)) := by
    simp only [PassAt, e, Option.mem_def, Option.some.injEq, exists_eq_left', Vault.Passes, px]
    rw [show u.numbers = numbers H key G V l from rfl]
    simp [numbers, dAt, e, hl, List.getD_eq_getElem?_getD]
  obtain ⟨short, wide⟩ := sz i (position u i) (px ▸ e)
  have ot (k) (hk : k ≠ l.coin) (x : Blank s₀.1 k) := h.other k hk x
  by_cases c : PassAt H key G V l i
  · have k1 (k) (x : k ∈ l.signers \ C) : k₁ k = keyAt g .lock u i k := by rw [t1 k x, bitOf, if_pos (pa.1 c)]; simp
    rw [if_pos c, sum_eq_zero fun j hj => by rw [k1 j hj, sub_self]; funext; simp [weighted], add_zero, if_pos short]
    exact ⟨rfl, ⟨h.vault, h.mine, h.frame, fun k hk x => { ot k hk x with asked := (update_of_ne hk ..).trans (ot k hk x).asked },
      fun x y hy => (List.mem_cons.1 hy).elim (fun e => by subst e; exact fun no => (no (pa.1 c)).elim) (h.safe x y)⟩, fun ch => h.loc (.inl ch), ⟨lt, h.le.1⟩, h.drawn,
      fun j hj => by simp only [update_self]; exact k1 j hj⟩
  · have k1 (k) (x : k ∈ l.signers \ C) : k₁ k = ranked (b (position u i).attempt) l.signers k + keyAt g .lock u i k := by
      rw [t1 k x, bitOf, if_neg (mt pa.2 c), sub_zero, mul_one]
    have no : ¬ IsShort (zAt H key G V l i + ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j (lockAt g u i j (keyAt g .lock u i j) - lockAt g u i j (k₁ j)) +
        (sums.getD (position u i).attempt 0).1) := by
      rcases good.2 with x | x
      · exact wide x u k₁ k1
      · have := x _ List.mem_cons_self
        dsimp only at this
        rw [show K.vault = V from h.vault] at this
        exact this (mt pa.2 c)
    rw [if_neg c, if_neg no]
    refine ⟨rfl, ⟨h.vault, h.mine, h.frame, fun k hk x => { ot k hk x with asked := (update_of_ne hk ..).trans (ot k hk x).asked },
      fun x y hy => (List.mem_cons.1 hy).elim (fun e => by subst e; exact fun _ => no) (h.safe x y)⟩, h.loc, h.le, h.drawn, h.who, h.wrap, h.bodies,
      update_self .., fun ch k hk j hj => ?_⟩
    simp only [update_self]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with x | rfl
    · rw [update_of_ne x.ne]; exact h.next ch k x j hj
    · rw [update_self, t2 j hj ch, bitOf, if_neg (mt pa.2 c)]; simp [hu]

theorem asks_run (fit : Fits C C' key n V b m l) (sz : Sizes H g C key G sums V b l sealed) {counts asked k}
    (h : Phase H g C key G sealed sums V m l s₀ counts asked s) (hn : asked + k = counts.sum) (no : ∀ i < asked, ¬ PassAt H key G V l i) :
    All H g C C' Q key named G sealed sums (asks l.coin k asked) s fun o t =>
      (o = none ∧ Phase H g C key G sealed sums V m l s₀ counts counts.sum t ∧ ∀ i < counts.sum, ¬ PassAt H key G V l i) ∨
      ∃ i, o = some (i, zAt H key G V l i) ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧ Stopped H g C key G sealed sums V m l s₀ counts i t := by
  induction k generalizing asked s with
  | zero => obtain rfl : asked = counts.sum := hn; exact .pure (.inl ⟨rfl, h, no⟩)
  | succ k ih =>
    refine (ask_one fit sz h (by omega)).bind (fun _ => by split; exacts [trivial, asks_late ..]) fun z t i => ?_
    split_ifs at i with c
    · rw [i.1]; exact .pure (.inr ⟨asked, rfl, c, no, i.2⟩)
    · rw [i.1]; exact ih i.2 (by omega) fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (no j) (· ▸ c)
theorem releases_run (fit : Fits C C' key n V b m l) (sz : Sizes H g C key G sums V b l sealed) (hk : s₀.2.desk.book.key = some key.pub)
    (ne : (l.signers \ C).Nonempty) (most : l.positions.length ≤ p.most) (plan : List ℕ) {counts : List ℕ}
    (h : Phase H g C key G sealed sums V m l s₀ counts counts.sum s) (hm : counts.sum + plan.sum = l.positions.length) (no : ∀ i < counts.sum, ¬ PassAt H key G V l i) :
    All H g C C' Q key named G sealed sums (releases (l.signers \ C).toList l.coin (numbers H key G V l) plan counts.sum) s fun o t =>
      (o = none ∧ (∀ i < l.positions.length, ¬ PassAt H key G V l i ∧ t.2.desk.shifts (V.coins l.coin, l, i) ≠ none) ∧ (sealed → Shut sums V t.1.log)) ∨
      ∃ i counts, o = some (i, zAt H key G V l i) ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
        Stopped H g C key G sealed sums V m l s₀ counts i t := by
  have late (k plan i) (x : Option (ℕ × Vec 5 Fq)) : Only Late (match x with
      | some x => pure (some x) | none => releases (l.signers \ C).toList l.coin (numbers H key G V l) plan (i + k) : Adversary p _) := by
    split; exacts [trivial, releases_late ..]
  induction plan generalizing counts s with
  | nil => exact .pure (.inl ⟨rfl, fun i hi => ⟨no i (by simp at hm; omega), h.drawn i hi⟩, h.safe⟩)
  | cons count plan ih =>
    rw [List.sum_cons] at hm
    rw [releases]
    rcases Nat.eq_zero_or_pos count with rfl | h0
    · refine (release_idle fun j _ => next_zero ..).bind (fun _ => Signer.Honest.only_bind (asks_late ..) (late _ _ _)) fun _ t e => ?_
      subst e
      exact ih h (by omega) no
    · have sum : (counts ++ [count]).sum = counts.sum + count := by simp
      refine (release_round fit hk ne most h le_rfl h0 (by omega)).bind (fun _ => Signer.Honest.only_bind (asks_late ..) (late _ _ _)) fun _ t i =>
        (asks_run fit sz i sum.symm no).bind (late _ _ _) fun x u j => ?_
      rcases j with ⟨rfl, j, no⟩ | ⟨k, rfl, b, c, j⟩
      · exact sum ▸ ih j (by omega) no
      · exact .pure (.inr ⟨k, _, rfl, b, c, j⟩)
/-- After a close at step 2 nothing is released. -/
theorem releases_closed (h : Closed C sealed sums V l s₀ s) (D plan i) :
    All H g C C' Q key named G sealed sums (releases (l.signers \ C).toList l.coin D plan i) s fun o t => o = none ∧ t = s := by
  have none' (k i) : All H g C C' Q key named G sealed sums (asks l.coin k i) s fun o t => o = none ∧ t = s := by
    induction k generalizing i with
    | zero => exact .pure ⟨rfl, rfl⟩
    | succ k ih =>
      refine All.bind (M := fun z t => z = none ∧ t = s) (.ask fun r hr _ => ?_) (fun _ => by split; exacts [trivial, asks_late ..])
        fun z t ⟨a, b⟩ => by subst a b; exact ih _
      simp only [clerk, h.2.2.1, Option.elim_none] at hr
      rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
  induction plan generalizing i with
  | nil => exact .pure ⟨rfl, rfl⟩
  | cons count plan ih =>
    rw [releases]
    refine (release_idle fun j hj => by simp only [Book.next, h.2.1 j (mem_toList.1 hj), Option.bind_none]).bind
      (fun _ => Signer.Honest.only_bind (asks_late ..) fun _ => by split; exacts [trivial, releases_late ..]) fun _ t e => ?_
    subst e
    exact (none' _ _).bind (fun _ => by split; exacts [trivial, releases_late ..]) fun z u ⟨a, b⟩ => by subst a b; exact ih _
theorem reclaim_round (fit : Fits C C' key n V b m l) {counts i} (h : Stopped H g C key G sealed sums V m l s₀ counts i s) :
    All H g C C' Q key named G sealed sums ((l.signers \ C).toList.forM fun j => ask (.reclaim j l.coin i)) s fun _ t =>
      Base C sealed sums V m l s₀ t ∧ t.2.desk.shifts = s.2.desk.shifts ∧ (p.chain → ∀ j ∈ l.signers \ C, t.2.desk.book.mark j = after l i (s₀.2.desk.book.mark j)) := by
  refine (All.forM (fun j => show Only Late (ask (.reclaim j l.coin i)) from only_call trivial) (Inv := fun d t => Base C sealed sums V m l s₀ t ∧ t.1 = s.1 ∧
      t.2.desk.shifts = s.2.desk.shifts ∧ ∀ j ∈ l.signers \ C, if j ∈ d then p.chain → t.2.desk.book.mark j = after l i (s₀.2.desk.book.mark j)
        else t.2.desk.book.mark j = s.2.desk.book.mark j ∧ t.2.desk.book.lists j = s.2.desk.book.lists j) _ []
    (fun d j rest t e x => ?_) ⟨h.toBase, rfl, rfl, by simp⟩).mono fun _ t x => ⟨x.1, x.2.2.1, fun ch j hj => by
      have := x.2.2.2 j hj
      simp only [List.nil_append, mem_toList, hj, if_true] at this
      exact this ch⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨T, K⟩ := t
  obtain ⟨ba, ta, sh, mk⟩ := x
  have mj := mk j hj
  rw [if_neg hd] at mj
  refine .ask fun r hr _ => ?_
  simp only [clerk] at hr
  rw [lawWith_map, law_move, below_show, PMF.pure_map] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have other (i' : p.Party) (hi' : i' ∈ l.signers \ C) (c : i' ≠ j) {u : Book p} (e1 : u.mark i' = K.desk.book.mark i') (e2 : u.lists i' = K.desk.book.lists i') :
      if i' ∈ d ++ [j] then p.chain → u.mark i' = after l i (s₀.2.desk.book.mark i') else u.mark i' = s.2.desk.book.mark i' ∧ u.lists i' = s.2.desk.book.lists i' := by
    simpa only [List.mem_append, List.mem_singleton, c, or_false, e1, e2] using mk i' hi'
  have free : Base C sealed sums V m l s₀ (T, Stock.on K (K.desk.book.free j l.coin i) K.desk.shifts) :=
    ⟨ba.vault, ba.mine, ba.frame.marks hj rfl rfl fun i hi => update_of_ne hi .., ba.other, ba.safe⟩
  by_cases ch : p.chain
  · obtain ⟨l1, l2⟩ := h.loc ch j hj
    have ne : counts ≠ [] := by rintro rfl; simpa using h.le.1
    have sw : K.desk.shown j l.coin i = some (home (seen H key G V l counts) i) := by
      rw [Desk.shown, show K.desk.book.lists j = _ from mj.2, l1, Option.bind_some, viewAt_seen ne]; exact if_pos h.le.1
    rw [sw, Option.elim_some, if_pos (by rw [show T = s.1 from ta]; exact h.lock j hj)]
    refine ⟨free, ta, sh, fun i' hi' => ?_⟩
    by_cases c : i' = j
    · subst c
      rw [if_pos (by simp)]
      intro _
      simp only [Stock.on, Book.free, Book.leave, Book.setMarks, update_self, show K.desk.book.mark i' = _ from mj.1, show K.desk.book.lists i' = _ from mj.2, l1, l2]
      funext y; simp only [after, viewAt, Option.mem_def, Option.some.injEq, exists_eq_left']; congr
    · exact other i' hi' c (update_of_ne c ..) (update_of_ne c ..)
  · have last (B : Book p) (e : ∀ i' ≠ j, B.mark i' = K.desk.book.mark i' ∧ B.lists i' = K.desk.book.lists i') (i') (hi' : i' ∈ l.signers \ C) :
        if i' ∈ d ++ [j] then p.chain → B.mark i' = after l i (s₀.2.desk.book.mark i') else B.mark i' = s.2.desk.book.mark i' ∧ B.lists i' = s.2.desk.book.lists i' := by
      by_cases c : i' = j
      · subst c; rw [if_pos (by simp)]; exact fun x => absurd x ch
      · exact other i' hi' c (e i' c).1 (e i' c).2
    cases K.desk.shown j l.coin i with
    | none => exact ⟨ba, ta, sh, last _ fun _ _ => ⟨rfl, rfl⟩⟩
    | some v =>
      rw [Option.elim_some]; split_ifs
      · exact ⟨free, ta, sh, last _ fun _ c => ⟨update_of_ne c .., update_of_ne c ..⟩⟩
      · exact ⟨ba, ta, sh, last _ fun _ _ => ⟨rfl, rfl⟩⟩

end LargeTables.Wire.Calm
