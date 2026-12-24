import LargeTables.Proof.Wire.Honest.Steps

/-! # Honest runs on messages: List and Number -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus Position)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Guide Late Full viewAt numbers dAt cAt Frame Ready Listed Local marks split_toList only_call law_each)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R}
  {G : Guide p} {sealed : Prop} {sums : List Sums} {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K} {m : p.Party → Mine R} {l : Listing p} {s₀ s : St R}

/-- The coin of a label of step 2. -/
structure Blank (T : Tally R) (k : Name) : Prop where
  (list : ∀ l : Listing p, l.coin = k → T.who (.list l) = ∅) (number : ∀ v : View p, v.list.coin = k → T.who (.number v) = ∅)
  (released : T.released k = fun _ => none) (asked : T.asked k = 0)
variable (C sealed sums V m l s₀) in
/-- What serving the list leaves alone. -/
structure Base (s : St R) : Prop where
  (vault : s.2.vault = V) (mine : s.2.desk.mine = m) (frame : Frame (l.signers \ C) s₀.2.desk.book s.2.desk.book)
  (other : ∀ k ≠ l.coin, Blank s₀.1 k → Blank s.1 k) (safe : sealed → Shut sums V s.1.log)
theorem matrix_eq {K : Stock R} (h : K.desk.book.key = some key.pub) : K.desk.matrix = key.1.2 := by rw [Desk.matrix, h]; rfl
theorem law_move (x : Turn R) (K : Stock R) : lawWith (below H g C Q C' key) (play x) K = below H g C Q C' key (.inr x) K := lawWith_call ..
theorem law_opens (z : Hash R) (K : Stock R) : lawWith (below H g C Q C' key) (opens z) K = PMF.pure (g (.hash z), K) := (law_move ..).trans (below_hash ..)
theorem Blank.add {T : Tally R} {k : Name} (h : Blank T k) (j : p.Party) (lab : Label p) (u) (a : ∀ l, lab = .list l → l.coin ≠ k)
    (c : ∀ v, lab = .number v → v.list.coin ≠ k) : Blank (T.add j ⟨lab, u⟩) k :=
  ⟨fun l e => (update_of_ne (fun x => a l x.symm e) ..).trans (h.list l e), fun v e => (update_of_ne (fun x => c v x.symm e) ..).trans (h.number v e),
    h.released, h.asked⟩

/-- Step 1. -/
theorem list_round (fit : Fits C C' key n V b m l) (h : Ready key l C s₀.2.desk.book) (base : Base C sealed sums V m l s₀ s₀) (blank : Blank s₀.1 l.coin) :
    All H g C C' Q key named G sealed sums ((l.signers \ C).toList.mapM fun j => ask (.list j l)) s₀ fun o s =>
      Base C sealed sums V m l s₀ s ∧ (∀ j ∈ l.signers \ C, Listed l s₀.2.desk.book s.2.desk.book j) ∧ l.msg ∈ s.2.desk.book.signed ∧
      ((∀ v : View p, v.list.coin = l.coin → s.1.who (.number v) = ∅) ∧ s.1.released l.coin = (fun _ => none) ∧ s.1.asked l.coin = 0) ∧
      (o.getLastD none).join.getD default = V.coins l.coin := by
  let S := l.signers \ C
  refine (All.mapM (fun j => show Only Late (ask (.list j l)) from only_call trivial) (Inv := fun d o s => Base C sealed sums V m l s₀ s ∧ (∀ j ∈ d, Listed l s₀.2.desk.book s.2.desk.book j) ∧
      (∀ j ∉ d, s.2.desk.book.mark j = s₀.2.desk.book.mark j) ∧
      ((∀ v : View p, v.list.coin = l.coin → s.1.who (.number v) = ∅) ∧ s.1.released l.coin = (fun _ => none) ∧ s.1.asked l.coin = 0) ∧
      (∀ j ∈ d, j ∈ s.1.who (.list l) ∧ s.1.msg (.list l) j = msgOf g C (m j) j [] key.1.2 0 (.list l)) ∧
      ((∀ j ∈ S, j ∈ d) → l.msg ∈ s.2.desk.book.signed ∧ (o.getLastD none).join.getD default = V.coins l.coin)) S.toList [] [] (fun d j rest o t e i => ?_)
    ⟨base, by simp, fun _ _ => rfl, ⟨blank.number, blank.released, blank.asked⟩, by simp, fun a => absurd (a _ h.some.choose_spec) (by simp)⟩).mono
    fun o s i => ⟨i.1, fun j hj => i.2.1 j (mem_toList.2 hj), (i.2.2.2.2.2 fun j hj => mem_toList.2 hj).1, i.2.2.2.1,
      by simpa using (i.2.2.2.2.2 fun j hj => mem_toList.2 hj).2⟩
  obtain ⟨hj, hd, hr, mem, -⟩ := split_toList e
  obtain ⟨T, K⟩ := t
  obtain ⟨ba, loc, rest', bl, ms, -⟩ := i
  have mk : K.desk.book.mark j = s₀.2.desk.book.mark j := rest' j hd
  obtain ⟨f2, f3⟩ := h.free j hj
  have hk : K.desk.book.key = some key.pub := ba.frame.key.trans h.key
  refine .ask fun r hr' _ => ?_
  simp only [clerk] at hr'
  obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr'
  obtain rfl := mem_lawWith_pure.1 hr'
  rw [law_move, below_list] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  simp only [Book.step, hk, Book.act] at hz
  rw [if_pos ⟨h.form.1, (mem_sdiff.1 hj).1, h.form.2.1, h.form.2.2.1, h.form.2.2.2, mk ▸ f2, ba.frame.took ▸ f3⟩] at hz
  set B' := (K.desk.book.setMarks j _).send j l.coin { view := { list := l } } with hB
  have loc' : ∀ i ∈ d ++ [j], Listed l s₀.2.desk.book B' i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · have e : i ≠ j := fun e => hd (e ▸ hi)
      simpa only [Listed, hB, Book.send, Book.setMarks, update_of_ne e] using loc i hi
    · obtain rfl := List.mem_singleton.1 hi
      exact ⟨by simp [hB, Book.send], by simp only [hB, Book.send, Book.setMarks, update_self, mk]; rfl, by simp [hB, Book.send]⟩
  obtain ⟨a, B'', e1, e2, sg⟩ : ∃ a B'', z.1 = (some a, B'') ∧ (B''.key = B'.key ∧ B''.took = B'.took ∧ B''.mark = B'.mark ∧ B''.lists = B'.lists ∧
      B''.called = B'.called) ∧ ((∀ i ∈ S, i ∈ d ++ [j]) → l.msg ∈ B''.signed) := by
    split_ifs at hz with ag
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hz
      exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => by simp⟩
    · rw [mem_lawWith_pure.1 hz]
      exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun a => absurd (fun i hi => (loc' i (a i hi)).2.2) ag⟩
  have mx : (Stock.on K B'' z.2).desk.matrix = key.1.2 := matrix_eq (e2.1.trans hk)
  simp only [e1, Option.map_some, Option.elim_some, mx, show K.desk.mine = m from ba.mine]
  set T' := T.add j ⟨.list l, msgOf g C (m j) j [] key.1.2 0 (.list l)⟩ with hT
  have ms' : ∀ i ∈ d ++ [j], i ∈ T'.who (.list l) ∧ T'.msg (.list l) i = msgOf g C (m i) i [] key.1.2 0 (.list l) := fun i hi => by
    simp only [hT, Tally.add, update_self]
    rcases List.mem_append.1 hi with hi | hi
    · have e : i ≠ j := fun e => hd (e ▸ hi)
      exact ⟨mem_insert_of_mem (ms i hi).1, (update_of_ne e ..).trans (ms i hi).2⟩
    · obtain rfl := List.mem_singleton.1 hi
      exact ⟨mem_insert_self .., update_self ..⟩
  refine ⟨⟨ba.vault, ba.mine, ba.frame.marks hj e2.1 e2.2.1 fun i hi => (congrFun e2.2.2.1 i).trans (update_of_ne hi ..), fun k hk h => (ba.other k hk h).add _ _ _
      (fun _ e => by cases e; exact hk.symm) nofun, ba.safe⟩, fun i hi => by simpa only [Listed, Stock.on, e2] using loc' i hi, fun i hi => ?_,
    ⟨fun v e => (update_of_ne (by simp) ..).trans (bl.1 v e), bl.2⟩, ms', fun all => ⟨sg all, ?_⟩⟩
  · simp only [List.mem_append, List.mem_singleton, not_or] at hi
    exact (congrFun e2.2.2.1 i).trans ((update_of_ne hi.2 ..).trans (rest' i hi.1))
  · rw [List.getLastD_concat, if_pos (show l.signers \ C ⊆ T'.who (.list l) from fun i hi => (ms' i (all i hi)).1), Tally.sum, sum_congr rfl fun i hi => congrArg Prod.fst (ms' i (all i hi)).2, fit.list_sum]
    simp

variable (H key G V l) in
/-- A view of step 3. -/
def seen (counts : List ℕ) : View p := ⟨l, some (V.coins l.coin), numbers H key G V l, counts⟩
variable (H g C key G sealed sums V m l s₀) in
/-- The state between two requests of step 3. -/
structure Phase (counts : List ℕ) (done : ℕ) (s : St R) : Prop extends Base C sealed sums V m l s₀ s where
  loc : p.chain ∨ counts = [] → ∀ j ∈ l.signers \ C, Local H key G V l s₀.2.desk.book s.2.desk.book counts j
  le : counts.sum ≤ l.positions.length ∧ (counts ≠ [] → 0 < counts.sum)
  drawn : ∀ i < l.positions.length, s.2.desk.shifts (V.coins l.coin, l, i) ≠ none
  who : ∀ v : View p, v.list.coin = l.coin → s.1.who (.number v) = if v = viewAt H key G V l [] then l.signers \ C else ∅
  wrap : (∀ k ∈ l.signers \ C, s.1.wrap l.coin k = keyAt g .wrap (viewAt H key G V l []) 0 k) ∧
    s.1.under l.coin = wrapped g C m (chalsOf H key G V l) (viewAt H key G V l [])
  bodies : ∀ i < counts.sum, let u := home (seen H key G V l counts) i
    s.1.released l.coin i = some u ∧ Released u i ∧ (∀ k ≤ i, home u k = home (seen H key G V l counts) k) ∧
      ∀ j ∈ l.signers \ C, s.1.msg (.release u) j = msgOf g C (m j) j (chalsOf H key G V l) key.1.2 0 (.release u)
  asked : s.1.asked l.coin = done
  next : p.chain → ∀ k < done, ∀ j ∈ l.signers \ C, s.1.next l.coin k j = keyAt g .next (home (seen H key G V l counts) k) k j
theorem true_number {v : View p} (hv : v.list = l) {i : ℕ} (hi : i < l.positions.length) :
    trueNumber key V (chalsOf H key G V l) v i = (numbers H key G V l).getD i 0 := by
  simp [trueNumber, numbers, dAt, chalsOf, position, hv, hi, List.getD_eq_getElem?_getD]
theorem law_unwrap (T : Tally R) (v : View p) (K : Stock R) (y : p.Party → Numbers R × Terms R)
    (hy : ∀ k, y k = if k ∈ v.list.signers \ C then ((T.msg (.number v) k).2 : Numbers R × Terms R) -
      g (.hash (.wrap v k ((T.sum C (.number v) v.list.signers : Terms R) k))) else 0) :
    lawWith (below H g C Q C' key) (T.unwrap C v) K = PMF.pure (((List.finRange 16).take v.list.positions.length |>.map fun i =>
      ((R.long.tr (R.long.extend (keepers v.list.signers) (fun l => (y l).1 i) (R.long.slots.a R.base))).val : Long),
      { T with wrap := update T.wrap v.list.coin (T.sum C (.number v) v.list.signers), under := update T.under v.list.coin y }), K) := by
  rw [Tally.unwrap, lawWith_seq, law_each (a := y) fun k => by
    rw [hy]; split_ifs
    · rw [lawWith_map, law_opens, PMF.pure_map]
    · rfl, PMF.pure_bind]
  rfl

variable (l) in
/-- The signer holds the list after step 1. -/
def Holds (B₀ B : Book p) (j : p.Party) : Prop := B.lists j l.coin = some { view := { list := l } } ∧ B.mark j = marks l (B₀.mark j)
/-- Step 2, where each position has a pick. -/
theorem number_round (fit : Fits C C' key n V b m l) (hk : s₀.2.desk.book.key = some key.pub) (ne : (l.signers \ C).Nonempty) (full : Full H key G V l)
    (base : Base C sealed sums V m l s₀ s) (loc : ∀ j ∈ l.signers \ C, Holds l s₀.2.desk.book s.2.desk.book j)
    (bl : (∀ v : View p, v.list.coin = l.coin → s.1.who (.number v) = ∅) ∧ s.1.released l.coin = (fun _ => none) ∧ s.1.asked l.coin = 0) :
    All H g C C' Q key named G sealed sums ((l.signers \ C).toList.mapM fun j => ask (.number j l.coin (V.coins l.coin))) s fun o t =>
      Phase H g C key G sealed sums V m l s₀ [] 0 t ∧ ((o.getLastD none).bind (·.2)).getD [] = numbers H key G V l := by
  let S := l.signers \ C; let v₀ := viewAt H key G V l []; let c := chalsOf H key G V l
  refine (All.mapM (fun j => show Only Late (ask (.number j l.coin (V.coins l.coin))) from only_call trivial) (Inv := fun d o t => Base C sealed sums V m l s₀ t ∧
      (∀ j ∈ S, if j ∈ d then Local H key G V l s₀.2.desk.book t.2.desk.book [] j else Holds l s₀.2.desk.book t.2.desk.book j) ∧
      (d ≠ [] → ∀ i < l.positions.length, t.2.desk.shifts (V.coins l.coin, l, i) ≠ none) ∧
      (∀ v : View p, v.list.coin = l.coin → t.1.who (.number v) = if v = v₀ then d.toFinset else ∅) ∧ t.1.asked l.coin = 0 ∧
      (∀ j ∈ d, t.1.msg (.number v₀) j = msgOf g C (m j) j c key.1.2 0 (.number v₀)) ∧
      ((∀ j ∈ S, j ∈ d) → ((∀ k ∈ S, t.1.wrap l.coin k = keyAt g .wrap v₀ 0 k) ∧ t.1.under l.coin = wrapped g C m c v₀) ∧
        ((o.getLastD none).bind (·.2)).getD [] = numbers H key G V l))
    S.toList [] [] (fun d j rest o t e i => ?_) ⟨base, fun j hj => by simpa using loc j hj, by simp, fun v e => by simp [bl.1 v e], bl.2.2, by simp,
      fun a => absurd (a _ ne.choose_spec) (by simp)⟩).mono fun o t i => ?_
  swap
  · obtain ⟨a, b, c, d, e, -, f⟩ := i
    obtain ⟨f1, f2⟩ := f fun j hj => by simpa using hj
    exact ⟨⟨a, fun _ j hj => by have := b j hj; rwa [if_pos (by simpa [S] using hj)] at this, by simp, c (by simpa [S] using ne.ne_empty),
      fun v h => by simpa using d v h, f1, by simp, e, by simp⟩, by simpa using f2⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨T, K⟩ := t
  obtain ⟨ba, lo, -, wh, ak, ms, -⟩ := i
  have lj := lo j hj
  rw [if_neg hd] at lj
  refine .ask fun r hr good => ?_
  simp only [clerk] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have kept : Agrees G y.2.desk.shifts := by
    refine good.1.back (run_keeps (P := LateTurn) (K := Kept) .refl (fun _ _ _ => .trans) (fun x s hx => (below_step x s hx).1) ?_ _ r hr).grows
    exact ((clerk_late (C := C) (named := named) (e := 0) (x := .inr (.number j l.coin (V.coins l.coin))) trivial T).1.2 y.1)
  rw [law_move, below_number] at hy
  obtain ⟨⟨⟨a, B'⟩, U⟩, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have st := number_mem (ba.frame.key.trans hk) lj.1 hz kept
  rw [if_pos full] at st
  obtain ⟨dr, ⟨D, rfl⟩, sd⟩ := st
  have mx : (Stock.on K B' U).desk.matrix = key.1.2 := matrix_eq (sd.key.trans (ba.frame.key.trans hk))
  simp only [Option.map_some, mx, show K.desk.mine = m from ba.mine] at hr
  set T' := T.add j ⟨.number v₀, msgOf g C (m j) j c key.1.2 0 (.number v₀)⟩ with hT
  have ms' : ∀ i ∈ d ++ [j], T'.msg (.number v₀) i = msgOf g C (m i) i c key.1.2 0 (.number v₀) := fun i hi => by
    simp only [hT, Tally.add, update_self]
    rcases List.mem_append.1 hi with hi | hi
    · exact (update_of_ne (fun e : i = j => hd (e ▸ hi)) ..).trans (ms i hi)
    · obtain rfl := List.mem_singleton.1 hi; exact update_self ..
  have wh' : ∀ v : View p, v.list.coin = l.coin → T'.who (.number v) = if v = v₀ then (d ++ [j]).toFinset else ∅ := fun v e => by
    by_cases x : v = v₀
    · subst x; simp only [hT, Tally.add, update_self, show T.who _ = _ from wh _ e, if_true]; ext; simp [or_comm]
    · simp only [hT, Tally.add, if_neg x]; rw [update_of_ne (by simpa using x), wh v e, if_neg x]
  have lo' : ∀ i ∈ S, if i ∈ d ++ [j] then Local H key G V l s₀.2.desk.book B' [] i else Holds l s₀.2.desk.book B' i := fun i hi => by
    by_cases e : i = j
    · subst e; rw [if_pos (by simp)]; exact ⟨by rw [sd.lists]; simp [chalsOf], sd.mark ▸ lj.2⟩
    · have := lo i hi
      simp only [List.mem_append, List.mem_singleton, e, or_false]
      split_ifs at this ⊢
      · exact ⟨by rw [sd.lists, update_of_ne e]; exact this.1, sd.mark ▸ this.2⟩
      · exact ⟨by rw [sd.lists, update_of_ne e]; exact this.1, sd.mark ▸ this.2⟩
  have fr : Frame S s₀.2.desk.book B' := ba.frame.marks hj sd.key sd.took fun i _ => congrFun sd.mark i
  have ot (k) (hk : k ≠ l.coin) (h : Blank s₀.1 k) : Blank T' k := (ba.other k hk h).add _ _ _ nofun fun _ e => by cases e; exact hk.symm
  split_ifs at hr with all
  · have all' : ∀ i ∈ S, i ∈ d ++ [j] := fun i hi => by have := all hi; rw [wh' _ rfl, if_pos rfl] at this; exact List.mem_toFinset.1 this
    have ks (k) (hk : k ∈ S) : (T'.sum C (.number v₀) l.signers : Terms R) k = keyAt g .wrap v₀ 0 k := by
      rw [Tally.sum, sum_congr rfl fun i hi => congrArg Prod.fst (ms' i (all' i hi))]; exact fit.number_sum _ _ rfl rfl hk
    rw [lawWith_map, law_unwrap T' v₀ _ (wrapped g C m c v₀) fun k => by
      rw [wrapped]; split_ifs with x
      · rw [show (T'.sum C (.number v₀) v₀.list.signers : Terms R) k = _ from ks k x, ms' k (all' k x), number_shut]
      · rfl, PMF.pure_map] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨⟨ba.vault, ba.mine, fr, fun k hk h => { ot k hk h with }, ba.safe⟩, lo', fun _ => dr, wh', ak, ms', fun _ => ⟨⟨fun k hk => ?_, update_self ..⟩, ?_⟩⟩
    · exact (congrFun (update_self ..) k).trans (ks k hk)
    · simp only [List.getLastD_concat, Option.bind_some, Option.getD_some]
      have len := fit.len.2
      refine List.ext_getElem (by simp [numbers, v₀, viewAt]; omega) fun i h1 h2 => ?_
      have hi : i < l.positions.length := by simpa [numbers] using h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
      refine (fit.read_number c (v := v₀) rfl (by simpa using hi)).trans ((true_number (l := l) (v := v₀) rfl (by simpa using hi)).trans ?_)
      simp [List.getD_eq_getElem?_getD, h2]
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨⟨ba.vault, ba.mine, fr, ot, ba.safe⟩, lo', fun _ => dr, wh', ak, ms', fun a => absurd (fun i hi => by
      rw [wh' _ rfl, if_pos rfl]; exact List.mem_toFinset.2 (a i hi)) all⟩

variable (C sealed sums V l s₀) in
/-- All signers have closed the list at step 2. -/
def Closed (s : St R) : Prop := s.2.desk.book.key = s₀.2.desk.book.key ∧ (∀ j ∈ l.signers \ C, s.2.desk.book.lists j l.coin = none) ∧
  s.1.released l.coin = (fun _ => none) ∧ (sealed → Shut sums V s.1.log)
/-- Step 2, where some position has no pick. -/
theorem number_closed (hk : s₀.2.desk.book.key = some key.pub) (bad : ¬ Full H key G V l) (base : Base C sealed sums V m l s₀ s)
    (loc : ∀ j ∈ l.signers \ C, Holds l s₀.2.desk.book s.2.desk.book j) (bl : s.1.released l.coin = fun _ => none) (ne : (l.signers \ C).Nonempty) :
    All H g C C' Q key named G sealed sums ((l.signers \ C).toList.mapM fun j => ask (.number j l.coin (V.coins l.coin))) s fun _ t =>
      Closed C sealed sums V l s₀ t ∧ ∀ i < l.positions.length, t.2.desk.shifts (V.coins l.coin, l, i) ≠ none := by
  refine (All.mapM (fun j => show Only Late (ask (.number j l.coin (V.coins l.coin))) from only_call trivial) (Inv := fun d _ t => t.1 = s.1 ∧
    t.2.desk.book.key = s₀.2.desk.book.key ∧ (∀ j ∈ l.signers \ C, t.2.desk.book.lists j l.coin = if j ∈ d then none else some { view := { list := l } }) ∧
    (d ≠ [] → ∀ i < l.positions.length, t.2.desk.shifts (V.coins l.coin, l, i) ≠ none))
    _ [] [] (fun d j rest o t e i => ?_) ⟨rfl, base.frame.key, fun j hj => by simpa using (loc j hj).1, fun x => (x rfl).elim⟩).mono
      fun o t i => ⟨⟨i.2.1, fun j hj => by simpa [hj, -mem_sdiff] using i.2.2.1 j hj, i.1 ▸ bl, i.1 ▸ base.safe⟩,
        i.2.2.2 (by rw [List.nil_append]; exact toList_eq_nil.not.2 ne.ne_empty)⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨T, K⟩ := t
  obtain ⟨ta, k, lo, -⟩ := i
  refine .ask fun r hr good => ?_
  simp only [clerk] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have kept : Agrees G y.2.desk.shifts := by
    refine good.1.back (run_keeps (P := LateTurn) (K := Kept) .refl (fun _ _ _ => .trans) (fun x s hx => (below_step x s hx).1) ?_ _ r hr).grows
    exact ((clerk_late (C := C) (named := named) (e := 0) (x := .inr (.number j l.coin (V.coins l.coin))) trivial T).1.2 y.1)
  rw [law_move, below_number] at hy
  obtain ⟨⟨⟨a, B'⟩, U⟩, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have st := number_mem (k.trans hk) ((lo j hj).trans (if_neg hd)) hz kept
  rw [if_neg bad] at st
  obtain ⟨st, dr⟩ := st
  cases st
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨ta, k, fun i hi => ?_, fun _ => dr⟩
  by_cases e : i = j
  · subst e; simp [Book.leave, Stock.on]
  · simpa only [List.mem_append, List.mem_singleton, e, or_false, Book.leave, Stock.on, update_of_ne e] using lo i hi

end LargeTables.Wire.Calm
