import LargeTables.Proof.Wire.Honest.StockSteps

/-! # Honest runs on messages: the phases of the stock -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly Common.Gauss SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus KeyTest)
open LargeTables.Signer.Honest (Level firstMark split_toList honest_member dev_ne)
open MoulinTables.Honest (mem_indep)
open Moulin (Digits)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R} {w : Prop}
  {M N : Set Item} {mk : Item → Option Mark} {tk : Name → Digits} {done : Set Name} {n : ℕ} {s : St R}

variable (C C' key w) in
/-- The state between two phases, with the items M that were drawn and the items N that all hold. -/
structure Lv (M N : Set Item) (mk : Item → Option Mark) (tk : Name → Digits) (done : Set Name) (n : ℕ) (s : St R) : Prop where
  tally : s.1 = {}
  level : Level C key.pub mk tk M done n s.2.desk.book
  shifts : s.2.desk.shifts = fun _ => none
  shared : s.2.shared
  wires : ∀ y ∉ N, s.2.wires y = none
  committed : ∀ j a, (j, a) ∈ s.2.desk.committed ↔ j ∉ C ∧ a ∈ done
  knows : Knows C C' key w s.2.vault s.2.desk.mine N
  masks : ∀ a, .attempt a ∉ M → s.2.vault.masks a = 0

theorem draw_alike {y : Item} {V : Vault p} {z} (hz : z ∈ (Vault.answer key (drawing y) V).support) (x : Item) (hx : x ≠ y) : Alike V z.2 x := by
  cases y
  · obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hz
    cases x <;> first | rfl | exact ⟨update_of_ne (by rintro rfl; exact hx rfl) .., update_of_ne (by rintro rfl; exact hx rfl) ..⟩
  · obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hz
    cases x <;> first | rfl | exact ⟨rfl, rfl⟩ | exact update_of_ne (by rintro rfl; exact hx rfl) ..
  · obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hz
    cases x <;> first | rfl | exact ⟨rfl, rfl⟩ | exact update_of_ne (by rintro rfl; exact hx rfl) ..
theorem make_step {y : Item} (h : Lv C C' key w M M mk tk done n s) (new : y ∉ M) {W : Vault p → Prop}
    (want : w → ∃ z ∈ (Vault.answer key (drawing y) s.2.vault).support, W z.2) :
    Reach w (lawWith (host H g C Q C' key named 0) (ask (making y)) s) fun r => Lv C C' key w (insert y M) M mk tk done n r.2 ∧ (∀ x ≠ y, Alike s.2.vault r.2.2.vault x) ∧ (w → W r.2.2.vault) := by
  obtain ⟨T, s⟩ := s
  have e : lawWith (host H g C Q C' key named 0) (ask (making y)) (T, s) = (Vault.answer key (drawing y) s.vault).map fun z => ((making y).refuse, T,
      { s with desk := { s.desk with book := { s.desk.book with made := insert y s.desk.book.made } }, vault := z.2 }) := by
    have := law_make (H := H) (g := g) (C := C) (C' := C') (Q := Q) (key := key) y h.level.key (h.level.made ▸ new)
    cases y <;> (rw [law_ask]; simp only [making, clerk]; rw [lawWith_map, law_play, this, PMF.map_comp, PMF.map_comp]; rfl)
  rw [e]
  refine .map ((Reach.of (fun z hz => draw_alike hz) want).mono fun z ⟨a, b⟩ => ⟨⟨h.tally, ?_, h.shifts, h.shared, h.wires, h.committed,
    h.knows.vault fun x hx => a x fun c => new (c ▸ hx), fun x hx => ?_⟩, a, b⟩)
  · exact ⟨h.level.key, h.level.mark, congrArg (insert y) h.level.made, h.level.done, h.level.tries, h.level.called⟩
  · rw [Set.mem_insert_iff, not_or] at hx
    exact (a _ hx.1).2.trans (h.masks x hx.2)

theorem hold_all {y : Item} (h : Lv C C' key w M N mk tk done n s) (hw : (named y).item = y ∧ (named y).Right ∧ Zero (named y)) (hy : y ∈ M) (new : y ∉ N)
    (hm : mk y = none) : Reach w (lawWith (host H g C Q C' key named 0) (Cᶜ.toList.forM fun j => do let _ ← ask (.hold j y)) s) fun r =>
      Lv C C' key w M (insert y N) (update mk y (some (firstMark y))) tk done n r.2 ∧ r.2.2.vault = s.2.vault := by
  let u (d : Named.Drawn R) := (named y).learn C' key.2 s.2.vault d
  refine (Reach.forM (Inv := fun l t => t.1 = {} ∧ t.2.vault = s.2.vault ∧ t.2.shared ∧ t.2.desk.shifts = s.2.desk.shifts ∧
      t.2.desk.committed = s.2.desk.committed ∧ (∀ x ≠ y, t.2.wires x = s.2.wires x) ∧
      (let B := t.2.desk.book; B.key = some key.pub ∧ B.made = M ∧ B.committed = done ∧ B.tries = n ∧ (∀ j, B.called j = ∅) ∧
        ∀ j ∈ Cᶜ, B.took j = tk ∧ B.mark j = if j ∈ l then update mk y (some (firstMark y)) else mk) ∧
      ∃ d, (w → d.1 = 1) ∧ t.2.wires y = (if l = [] then none else some (u d)) ∧
        ∀ j, t.2.desk.mine j = if j ∈ l then u d j (s.2.desk.mine j) else s.2.desk.mine j) _ [] (fun l j rest t e i => ?_)
    ⟨h.tally, rfl, h.shared, rfl, rfl, fun _ _ => rfl, ⟨h.level.key, h.level.made, h.level.done, h.level.tries, h.level.called,
      fun j hj => by simpa [and_comm] using h.level.mark j hj⟩, (1, 0), fun _ => rfl, h.wires y new, by simp⟩).mono
    fun r ⟨a, b, c, d, e, f, ⟨k1, k2, k3, k4, k5, k6⟩, x, x1, _, x3⟩ => ⟨⟨a, ⟨k1, fun j hj => ?_, k2, k3, k4, k5⟩, d.trans h.shifts, c, fun z hz => ?_,
      e ▸ h.committed, ?_, b ▸ h.masks⟩, b⟩
  · obtain ⟨hj, hd, -⟩ := split_toList e
    obtain ⟨T, t⟩ := t
    obtain ⟨a, b, c, d, e, f, ⟨k1, k2, k3, k4, k5, k6⟩, x, x1, x2, x3⟩ := i
    have mj := k6 j hj
    rw [if_neg hd] at mj
    have ok : j ∉ C ∧ y ∈ t.desk.book.made ∧ t.desk.book.mark j y = none := ⟨mem_compl.1 hj, k2 ▸ hy, mj.2 ▸ hm⟩
    refine Reach.seq (M := fun r => _) ?_ fun r i => .pure i
    rw [law_hold hw.1 hw.2.1 ⟨ok.1, c, hw.1.symm ▸ ok.2.1, hw.1.symm ▸ ok.2.2⟩, still_hold k1 ok]
    refine .map ((Reach.of (P := fun _ => True) (P' := fun d => d.1 = 1) (fun _ _ => trivial) fun _ => ⟨(1, 0), PMF.mem_support_uniformOfFintype _, rfl⟩).mono
      fun z hz => ⟨a, b, c, d, e, fun v hv => (update_of_ne hv ..).trans (f v hv), ⟨k1, k2, k3, k4, k5, fun i hi => ⟨(k6 i hi).1, ?_⟩⟩,
        if l = [] then z else x, fun y => by split_ifs; exacts [hz.2 y, x1 y], ?_, fun i => ?_⟩)
    · by_cases c : i = j
      · subst c; simp [Book.setMarks, show t.desk.book.mark i = mk from mj.2]
      · simpa [Book.setMarks, c] using (k6 i hi).2
    · dsimp only at b x2 ⊢
      rw [update_self, x2, b]; split_ifs <;> simp_all [u]
    · dsimp only at b x2 x3 ⊢
      by_cases c : i = j
      · subst c; rw [update_self, x2, x3, b]; split_ifs <;> simp_all [u]
      · rw [update_of_ne c, x3]; by_cases z : l = [] <;> simp [z, c]
  · simpa [mem_compl.1 hj, and_comm] using k6 j hj
  · rw [Set.mem_insert_iff, not_or] at hz
    exact (f z hz.1).trans (h.wires z hz.2)
  · have := h.knows.learn (m' := r.2.2.desk.mine) hw.2.1 hw.2.2 (hw.1.symm ▸ new) x1 fun j hj => by simpa [hj] using x3 j
    rwa [hw.1, ← b] at this

theorem take_all {a : Name} {x : Digits} (h : Lv C C' key w M N mk tk done n s) (ha : a ∈ done) (hm : mk (.attempt a) = some .waits) :
    Reach w (lawWith (host H g C Q C' key named 0) (Cᶜ.toList.forM fun j => do let _ ← ask (.take j a x)) s) fun r =>
      Lv C C' key w M N (update mk (.attempt a) (some .free)) (update tk a x) done n r.2 ∧ r.2.2.vault = s.2.vault := by
  refine (Reach.forM (Inv := fun l t => ∃ B : Book p, t = (s.1, { s.2 with desk := { s.2.desk with book := B } }) ∧ B.key = some key.pub ∧ B.made = M ∧
      B.committed = done ∧ B.tries = n ∧ (∀ j, B.called j = ∅) ∧
      ∀ j ∈ Cᶜ, B.mark j = (if j ∈ l then update mk (.attempt a) (some .free) else mk) ∧ B.took j = if j ∈ l then update tk a x else tk) _ []
    (fun l j rest t e i => ?_) ⟨_, rfl, h.level.key, h.level.made, h.level.done, h.level.tries, h.level.called, fun j hj => by simpa using h.level.mark j hj⟩).mono ?_
  · obtain ⟨hj, hd, -⟩ := split_toList e
    obtain ⟨B, rfl, k1, k2, k3, k4, k5, k6⟩ := i
    have mj := k6 j hj
    rw [if_neg hd, if_neg hd] at mj
    refine Reach.seq (M := fun r => _) ?_ fun r i => .pure i
    rw [law_take (s := { s.2 with desk := { s.2.desk with book := B } }) (k := key.pub) k1 ((h.committed j a).2 ⟨mem_compl.1 hj, ha⟩)
      ⟨(congrFun mj.1 _).trans hm, show a ∈ B.committed from k3 ▸ ha⟩]
    refine .pure ⟨_, rfl, k1, k2, k3, k4, k5, fun i hi => ?_⟩
    by_cases c : i = j
    · subst c; simp [Book.setMarks, mj.1, mj.2]
    · simpa [Book.setMarks, c] using k6 i hi
  · rintro r ⟨B, e, k1, k2, k3, k4, k5, k6⟩
    rw [e]
    exact ⟨⟨h.tally, ⟨k1, fun j hj => by simpa [mem_compl.1 hj] using k6 j hj, k2, k3, k4, k5⟩, h.shifts, h.shared, h.wires, h.committed, h.knows, h.masks⟩, rfl⟩

/-- Each total noise is a sum of noises that vanish off the honest members of the panels. -/
theorem exists_noise (ok : p.Ok) (hC : #C ≤ p.f) (a : Name) (y : Pair) : ∃ z : p.Party → Pair,
    (∀ i, ∑ j ∈ p.wide a i \ C, (z j).1 i = y.1 i) ∧ (∀ i, ∑ j ∈ p.narrow a i \ C, (z j).2 i = y.2 i) ∧
    ∀ j (m : Mine R), m.places a ≠ none → z j ∈ (exactNoise p.dev (m.shares j a) 0).support := by
  choose u hu using fun i => honest_member (S := p.wide a i) (((ok.panels a).1 i).symm ▸ ok.sizes.2.1) hC
  choose u' hu' using fun i => honest_member (S := p.narrow a i) (((ok.panels a).2 i).symm ▸ ok.sizes.2.2) hC
  refine ⟨fun j => (fun i => if j = u i then y.1 i else 0, fun i => if j = u' i then y.2 i else 0), fun i => by simp [hu i], fun i => by simp [hu' i], fun j m hm => ?_⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hm
  refine mem_indep (fun i => ?_) fun i => ?_
  · by_cases c : j ∈ p.wide a i
    · simp only [Mine.shares, hx, Option.map_some, if_pos c, Option.elim_some]; exact mem_support_gauss (dev_ne ok).1 _ _
    · simp only [Mine.shares, if_neg c, Option.elim_none]; exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact c (hu i).1))
  · by_cases c : j ∈ p.narrow a i
    · simp only [Mine.shares, hx, Option.map_some, if_pos c, Option.elim_some]; exact mem_support_gauss (dev_ne ok).2 _ _
    · simp only [Mine.shares, if_neg c, Option.elim_none]; exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact c (hu' i).1))
theorem commit_all {a : Name} (ok : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (ne : Cᶜ.Nonempty) (h : Lv C C' key w M N mk tk done n s) (ha : .attempt a ∈ N)
    (new : a ∉ done) (hm : mk (.attempt a) = some .waits) (hn : n < Q) (sp : Split p) (y : Pair) :
    Reach w (lawWith (host H g C Q C' key named 0) (ask (.commit a sp)) s) fun r => Lv C C' key w M N mk tk (insert a done) (n + 1) r.2 ∧ r.2.2.vault = s.2.vault ∧
      (w → r.1 = some (modq y.1 - s.2.vault.masks a, modq y.2 + key.1.2.app (s.2.vault.masks a))) := by
  obtain ⟨T, s⟩ := s
  obtain ⟨z, z1, z2, z3⟩ := exists_noise (R := R) ok ((card_le_card hC).trans hf.le) a y
  obtain ⟨at', _, _, -, -, has⟩ := h.knows.items _ ha
  let t (j : p.Party) : Vec 5 Fq × Vec 6 Fq := (msgOf g C (s.desk.mine j) j [] key.1.2 (z j) (.commit a)).1
  let B : Book p := { s.desk.book with committed := insert a s.desk.book.committed, tries := s.desk.book.tries + 1 }
  rw [law_ask, clerk]
  refine .map (Reach.seq (Reach.mapM (Inv := fun l o u => (w → o = l.map t) ∧ ∃ K, (∀ j b, (j, b) ∈ K ↔ (j, b) ∈ s.desk.committed ∨ j ∈ l ∧ b = a) ∧
      u = { s with desk := { s.desk with book := if l = [] then s.desk.book else B, committed := K } }) _ [] [] (fun l j rest o u e i => ?_)
    ⟨fun _ => rfl, _, by simp, rfl⟩) fun r ⟨i, K, hK, e⟩ => .pure ?_)
  · obtain ⟨hj, hd, -⟩ := split_toList e
    obtain ⟨i, K, hK, rfl⟩ := i
    have old : a ∉ s.desk.book.committed := h.level.done ▸ new
    have wt : Desk.Waits Q { s.desk with book := if l = [] then s.desk.book else B, committed := K } j a := by
      refine ⟨?_, fun c => ((hK j a).1 c).elim (fun c => new ((h.committed j a).1 c).2) fun c => hd c.1, ?_⟩
      · have : s.desk.book.mark j (.attempt a) = some .waits := (congrFun (h.level.mark j hj).1 _).trans hm
        dsimp only; split_ifs <;> exact this
      · dsimp only; split_ifs
        exacts [.inr (h.level.tries ▸ hn), .inl (Set.mem_insert _ _)]
    have mx : Desk.matrix { s.desk with book := if l = [] then s.desk.book else B, committed := K } = key.1.2 := by
      have : s.desk.book.key = some key.pub := h.level.key
      simp only [Desk.matrix]; split_ifs <;> simp only [B, this] <;> rfl
    rw [lawWith_map, law_commit wt, mx]
    refine .map (.map ((Reach.of (P := fun _ => True) (P' := (· = z j)) (fun _ _ => trivial) fun _ => ⟨z j, z3 j _ (Option.ne_none_iff_exists'.2 ⟨_, (has j (mem_compl.1 hj)).1⟩), rfl⟩).mono
      fun x hx => ⟨fun c => by simp [i c, hx.2 c, t], insert (j, a) K, fun j' b => ?_, ?_⟩))
    · simp only [Set.mem_insert_iff, hK, Prod.mk.injEq, List.mem_append, List.mem_singleton]; tauto
    · by_cases c : l = [] <;> simp [Desk.commits, c, old, B]
  · have nn : Cᶜ.toList ≠ [] := by simpa using ne.ne_empty
    simp only [List.nil_append] at i hK e
    rw [e, if_neg nn]
    refine ⟨⟨h.tally, ⟨h.level.key, h.level.mark, h.level.made, congrArg (insert a) h.level.done, congrArg (· + 1) h.level.tries, h.level.called⟩, h.shifts,
      h.shared, h.wires, fun j b => ?_, h.knows, h.masks⟩, rfl, fun c => congrArg some ?_⟩
    · have := h.committed j b
      simp only [hK, mem_toList, mem_compl, Set.mem_insert_iff] at this ⊢; tauto
    · rw [i c, sum_map_toList]
      refine (commit_sum ok hR hC hf key.1.2 a (s.vault.masks a) z fun j hj => (has j hj).2.2.1).trans (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · simp only [← Int.cast_sum, z1, modq, Pi.sub_apply]
      · simp only [← Int.cast_sum, z2, modq, Pi.add_apply]

end LargeTables.Wire.Calm
