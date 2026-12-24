import Seed.Witness.SessionPlays
/-! # A log that shows two records, and two rules that stop it

The committee is D with one more party x. The party y of D does not get the dealing of x. The parties of D read the
statements of D and count D. The party x reads all statements but that of y and counts all. Then y gets T echoes.  -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {g : Variant Y w} {rule : w.Rule} {real : Bool} {z : w.Draws Y} {σ : w.State} {D : Finset F} {s : S}
  {x y : F}

variable (proc D x y) in
def twoLogs (k : Held w → w.Adversary Y α) : w.Adversary Y α :=
  opening proc (insert x D) (fun j => if j = y then D else insert x D)
    (stage proc (insert x D) (fun j => if j = x then (insert x D).erase y else D)
      (stage proc D (fun _ => D) (stage proc {y} (fun _ => D) k)))
variable (w proc D s x y) in
structure Setting : Prop where
  team : Team w proc (insert x D) s
  all : p.committee s = insert x D
  card : #D = p.T s
  x_not : x ∉ D
  y_mem : y ∈ D

theorem twoLogs_runs (hw : w.Ok N B ε η) (h : Setting w proc D s x y) : ∃ σ a m, Net proc (insert x D) σ a m ∧
    Has z (proc x) (m x) (runOf' w proc (insert x D) s) (insert x D) (insert x D) ∧ (m x).last = some .echo ∧
    (m x).joins = joinsOf w proc (insert x D) ∧ (m y).joins = joinsOf w proc (insert x D) ∧
    (∃ b, a x = some (.echoed (echoedAt z (runOf' w proc (insert x D) s) (insert x D) (m x).files), .echo, b)) ∧
    (m y).passed ∧ (m y).counted x = none ∧ ∀ (k : Held w → w.Adversary Y α) o,
      Runs (g.host rule real z) (k a) σ o → Runs (g.host rule real z) (twoLogs proc D x y k) {} o := by
  set M := insert x D
  set r := runOf' w proc M s
  obtain ⟨ht, hall, hc, hx, hy⟩ := h
  have hM : M ⊆ w.membersOf r := ht.members.ge
  have hD : D ⊆ M := subset_insert _ _
  have xy : x ≠ y := fun e => hx (e ▸ hy)
  have pt := fun j hj => (ht.proc j hj).2
  let a (j : F) := if j = y then D else M
  let T (j : F) := if j = x then M.erase y else D
  let C (j : F) := if j = x then M else D
  have ha : ∀ j, a j ⊆ M := fun j => by simp only [a]; split_ifs; exacts [hD, Subset.refl _]
  have hT : ∀ j, T j ⊆ M := fun j => by simp only [T]; split_ifs; exacts [erase_subset _ _, hD]
  have cy : #(M.erase y) = p.T s := by rw [card_erase_of_mem (hD hy), card_insert_of_notMem hx, hc]; rfl
  have pos : 0 < p.T s := hc ▸ card_pos.2 ⟨y, hy⟩
  obtain ⟨σ0, n0, -, r0⟩ := opening_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) hw ht
    (a := a) fun j _ => ha j
  have st := fun j hj => answer_step (z := z) hw (ht.in hj (m := stated proc z M s a j) rfl) rfl (As := a j)
    (D := C j) (by rw [pt j hj]; rfl) rfl ((ha j).trans hM) ((hT j).trans hM) (a := a)
    (x := deliver (each M (statements proc z M s a)) (T j) j) (body_each (hT j) _ j)
    (fun i => by
      by_cases e : j = x
      · subst e
        simp only [C, T, a, if_true, if_neg xy]
        refine ⟨fun hi => ⟨hi, cy.ge.trans (card_le_card fun b hb => mem_filter.2 ⟨hb, ?_⟩)⟩, (·.1)⟩
        rwa [if_neg (ne_of_mem_erase hb)]
      · simp only [C, T, if_neg e]
        refine ⟨fun hi => ⟨by simp only [a]; split_ifs; exacts [hi, hD hi], hc.ge.trans (card_le_card fun b hb =>
          mem_filter.2 ⟨hb, by simp only [a]; split_ifs; exacts [hi, hD hi]⟩)⟩, fun hi => by_contra fun hi' => ?_⟩
        have : {b ∈ D | i ∈ a b} ⊆ D.erase y := fun b hb => mem_erase.2 ⟨fun e => by
          have := (mem_filter.1 hb).2
          simp only [a, if_pos e] at this
          exact hi' this, (mem_filter.1 hb).1⟩
        have h1 := card_le_card this
        have h2 : p.T s ≤ _ := hi.2
        rw [card_erase_of_mem hy] at h1
        omega)
    (by simp only [C]; split_ifs; exacts [ht.many, hc.ge])
  let m1 (l : Step) (L : F → Option (File p w.τ)) (b : Bool) (j : F) : Member p w.τ := { stated proc z M s a j with
    tally := tallyOf (a j) (T j) a, counted := countedOf z r (C j), last := some l, files := L, passed := b }
  have has : ∀ l L b, ∀ j ∈ M, Has z (proc j) (m1 l L b j) r (a j) (C j) := fun l L b j hj => by
    obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (st j hj).1
    exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
  have cD : ∀ j ∈ D, C j = D := fun j hj => if_neg fun e : j = x => hx (e ▸ hj)
  have miss : p.committee r.1 \ D ≠ ∅ := ne_empty_of_mem (mem_sdiff.2 ⟨hall ▸ mem_insert_self x D, hx⟩)
  let y1 (j : F) : Post p w.τ := if j = x then
    (.echoed (echoedAt z r M fun _ => none), .echo, fun _ => none, fun _ => none) else
    (.counted (countedAt z r D), .file (fileAt z r D j), fun _ => none, fun _ => none)
  obtain ⟨σ1, n1, -, r1⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) ht n0 (T := T)
    (fun j _ => hT j) (m' := fun j => m1 (if j = x then .echo else .file) (fun _ => none) false j) (y := y1)
    (each_off _) (fun j hj => (st j hj).2.trans (by
      by_cases e : j = x
      · subst e
        simp only [y1, m1, C, if_true]
        exact if_pos (by rw [show p.committee r.1 = M from hall]; exact sdiff_self)
      · simp only [y1, m1, C, if_neg e]
        rw [if_neg miss, pt j hj]
        rfl))
    fun j hj i _ b e => ⟨by
      rw [each_on e]
      exact congrArg Ctx.run (ht.in hj (m := stated proc z M s a j) rfl).run.symm, .inr rfl⟩
  have nx : ∀ j ∈ D, j ≠ x := fun j hj e => hx (e ▸ hj)
  obtain ⟨σ2, n2, -, r2⟩ := stage_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) ht.proc ht.sub n1
    (L := D) (T := fun _ => D) hD (fun _ _ => hD) (m' := m1 .echo (listedOf z r D D) false)
    (y := fun _ => (.echoed (echoedAt z r D (listedOf z r D D)), .echo, fun _ => none, fun _ => none))
    (fun j hj => by
      have := has .file (fun _ => none) false j (hD hj)
      rw [cD j hj] at this
      rw [if_neg (nx j hj)]
      exact echo_step hw this rfl (hD.trans hM) ((hw.quorum s).1.trans hc.ge) fun b => by
        rw [body_each hD]
        split_ifs with hb
        · simp only [y1, if_neg (nx b hb)]
        · rfl)
    fun j hj i hi b e => ⟨by
      have := (has .file (fun _ => none) false j (hD hj)).countedCtx
      rw [cD j hj] at this
      rw [each_on e, if_neg (nx j hj)]
      simp only [y1, if_neg (nx i hi), ← this]
      rfl, .inr rfl⟩
  have hy' := has .echo (listedOf z r D D) false y (hD hy)
  rw [cD y hy] at hy'
  obtain ⟨σ3, n3, -, r3⟩ := stage_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) ht.proc ht.sub n2
    (L := {y}) (T := fun _ => D) (singleton_subset_iff.2 (hD hy)) (fun _ _ => hD)
    (m' := m1 .coin (listedOf z r D D) true) (y := fun _ => (.echoed (echoedAt z r D (listedOf z r D D)),
      .coin (some (coinAt z r D (w.point (proc y)))), fun _ => none, fun _ => none))
    (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      rw [if_pos hy]
      exact coin_step hy' rfl (hD.trans hM) hc.ge fun b hb => by simp [deliver, hb])
    fun j hj i hi b e => by
      obtain rfl := mem_singleton.1 hj
      rw [if_pos hi] at e
      rw [if_pos hy, ← Option.some.inj e, hy'.ctx (.inl rfl)]
      exact ⟨rfl, .inr rfl⟩
  have hx' := has .echo (fun _ => none) false x (mem_insert_self _ _)
  simp only [a, C, if_true, if_neg xy] at hx'
  refine ⟨σ3, _, _, n3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k o e => r0 _ o (r1 _ o (r2 _ o (r3 k o e)))⟩ <;>
    simp only [mem_singleton, xy, hx, if_false, if_true, m1]
  · exact hx'
  · rfl
  · rfl
  · exact ⟨(fun _ => none, fun _ => none), by simp only [each, y1, M, mem_insert_self, if_true]⟩
  · simp [countedOf, C, xy.symm, hx]

theorem twoRecords_of (h : Setting w proc D s x y) (e1 : (σ.mem (proc x)).joins = joinsOf w proc (insert x D))
    (e2 : (σ.mem (proc y)).joins = joinsOf w proc (insert x D)) (e3 : ∀ j ∈ insert x D, proc j ∉ σ.book.exposed)
    (e4 : (σ.mem (proc x)).passed) (e5 : (σ.mem (proc y)).passed) (e6 : ((σ.mem (proc x)).counted x).isSome)
    (e7 : (σ.mem (proc y)).counted x = none) : TwoRecords σ := by
  have px := h.team.proc x (mem_insert_self _ _)
  have py := h.team.proc y (mem_insert_of_mem h.y_mem)
  refine ⟨proc x, proc y, px.1.trans py.1.symm, e1.trans e2.symm, ?_, e4, e5, fun e => ?_⟩
  · rw [e1, px.1, exposedIn_team h.team e3]; exact Nat.zero_le _
  · rw [(Prod.mk.inj e).1, e7] at e6; cases e6

/-! ## No echo -/
variable (Y w) in
/-- A member shows its point of the coin with no T echoes. -/
def noEcho : Variant Y w where
  rd e m x := if m.last = some .echo then plain { m with last := some .coin, passed := true }
      (.echoed (echoCtx w.plan e m))
      (.coin (if Whole e m then some (∑ i ∈ dealers e m, ((Session.share m i).getD 0).2) else none))
    else round w.plan e m x
  cnt := Counts
  rd_ext e m x o h := by
    split_ifs with hl
    all_goals first | exact h | skip
    all_goals
      simp only [Session.round, hl, coin] at h
      split_ifs at h
      exact h
  cnt_ext _ _ _ _ _ h := h
/-- With no echo, two records stand on every draw, and nobody is corrupt. -/
theorem needs_echo (hw : w.Ok N B ε η) (h : Setting w proc D s x y) :
    (noEcho Y w).play rule real (twoLogs proc D x y fun _ => .ask (.round (proc x) fun _ => none) fun _ => .ret ())
      (fun _ _ σ => TwoRecords σ) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  obtain ⟨σ, a, m, hn, h1, h2, h3, h4, -, h6, h7, hr⟩ := twoLogs_runs (α := Unit) (g := noEcho Y w) (rule := rule)
    (real := real) (z := z) hw h
  have mx := hn.mem x (mem_insert_self _ _)
  have my := hn.mem y (mem_insert_of_mem h.y_mem)
  have ne : proc y ≠ proc x := fun e => h.x_not (((h.team.proc x (mem_insert_self _ _)).2.symm.trans
    ((congrArg w.point e).symm.trans (h.team.proc y (mem_insert_of_mem h.y_mem)).2)) ▸ h.y_mem)
  refine ⟨(_, _), hr _ _ (Runs.ask (Runs.ret ..)), iff_true_intro ?_⟩
  simp only [Variant.host, Variant.out, hn.book, noEcho, mx, h2, notMem_empty, not_false_eq_true, true_or, and_self,
    if_true, plain]
  refine twoRecords_of h ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [put, Function.update_of_ne ne, my, h3, h4, h6, h7, hn.book, h1.counted, countedOf]

/-! ## Posts under long-term keys -/
variable (Y w) in
/-- Each post of a corrupt party counts, also if it was corrupted after its erasure. -/
def longKeys : Variant Y w where
  rd := round w.plan
  cnt z σ π j b := Counts z σ π j b ∨ p.party (w.attempt π) j ∈ σ.book.corrupt
  rd_ext _ _ _ _ h := h
  cnt_ext _ _ _ _ _ h := .inl h
variable (proc s) in
/-- The parties of the list erase, and are then corrupted. -/
def seize : List F → w.Adversary Y α → w.Adversary Y α
  | [], k => k
  | j :: L, k => .ask (.erase (proc j) true) fun _ => .ask (.corrupt (p.party s j)) fun _ => seize L k
theorem seize_runs {M : Finset F} (h : Team w proc M s) (hi : Set.InjOn (p.party s) M) :
    ∀ (L : List F) (b : w.Book), b.seedTests = ∅ → b.tailTests = ∅ → (∀ j ∈ L, j ∈ M) → ∃ b' : w.Book,
      (∀ a, a ∈ b'.corrupt ↔ a ∈ b.corrupt ∨ ∃ j ∈ L, p.party s j = a) ∧
      (∀ π ∈ b'.wiped, π ∈ b.wiped ∨ ∃ j ∈ L, π = proc j) ∧ (∀ i ∈ M, proc i ∈ b'.exposed → proc i ∈ b.exposed) ∧
      ∀ (k : w.Adversary Y α) o, Runs (g.host rule real z) k { σ with book := b' } o →
        Runs (g.host rule real z) (seize proc s L k) { σ with book := b } o
  | [], b, _, _, _ => ⟨b, by simp, by simp, fun _ _ h => h, fun _ _ h => h⟩
  | j :: L, b, h1, h2, hL => by
    obtain ⟨b', a1, a2, a3, hr⟩ := seize_runs h hi L ((b.move (.erase (proc j) true)).move (.corrupt (p.party s j)))
      h1 h2 fun i hi => hL i (by simp [hi])
    refine ⟨b', fun a => ?_, fun π hπ => ?_, fun i hi' e => ?_, fun k o e => Runs.ask (Runs.ask ?_)⟩
    · rw [a1]
      simp only [Book.move, mem_insert, List.mem_cons, exists_eq_or_imp]
      tauto
    · have := a2 π hπ
      simp only [Book.move, mem_insert, List.mem_cons, exists_eq_or_imp] at this ⊢
      tauto
    · refine (mem_union.1 (a3 i hi' e)).resolve_right fun c => ?_
      obtain ⟨c1, c2⟩ := mem_filter.1 c
      rw [(h.proc i hi').1, (h.proc i hi').2] at c2
      exact mem_compl.1 c1 (hi hi' (hL j (by simp)) c2 ▸ mem_insert_self _ _)
    · simp only [Variant.host, step]
      rw [step_free (x := .erase (proc j) true) h1 h2,
        step_free (b := b.move (.erase (proc j) true)) (x := .corrupt (p.party s j)) h1 h2]
      exact hr k o e
/-- If posts count under long-term keys, two records stand on every draw, and nobody is exposed: the parties of D but y
erase, are corrupted, and echo the record of x. -/
theorem needs_session_keys (hw : w.Ok N B ε η) (h : Setting w proc D s x y)
    (hi : Set.InjOn (p.party s) (p.committee s)) :
    (longKeys Y w).play rule real (twoLogs proc D x y fun _ => seize proc s (D.erase y).toList
      (.ask (.round (proc x) fun b => if b ∈ (insert x D).erase y then some (.echo, none, none) else none) fun _ =>
        .ret ())) (fun _ _ σ => TwoRecords σ) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  obtain ⟨σ, a, m, hn, h1, h2, h3, h4, ⟨c, h5⟩, h6, h7, hr⟩ := twoLogs_runs (α := Unit) (g := longKeys Y w)
    (rule := rule) (real := real) (z := z) hw h
  rw [h.all] at hi
  obtain ⟨b, a1, a2, a3, r2⟩ := seize_runs (α := Unit) (g := longKeys Y w) (rule := rule) (real := real) (z := z)
    (σ := σ) h.team hi (D.erase y).toList σ.book (by rw [hn.book]) (by rw [hn.book])
    fun j hj => mem_insert_of_mem (mem_of_mem_erase (mem_toList.1 hj))
  simp only [hn.book, notMem_empty, false_or, mem_toList, imp_false] at a1 a2 a3
  have xM := mem_insert_self x D
  have yM := mem_insert_of_mem (b := x) h.y_mem
  have px := h.team.proc x xM
  have mx := hn.mem x xM
  have my := hn.mem y yM
  have ne : ∀ j ∈ D, proc j ≠ proc x := fun j hj e => h.x_not ((px.2.symm.trans
    ((congrArg w.point e).symm.trans (h.team.proc j (mem_insert_of_mem hj)).2)) ▸ hj)
  have cy : p.T s ≤ #((insert x D).erase y) := by
    rw [card_erase_of_mem yM, card_insert_of_notMem h.x_not, h.card]; rfl
  have ho := coin_step (Bs := (insert x D).erase y) h1 h2 ((erase_subset _ _).trans h.team.members.ge) cy
    (x := fun j => (if j ∈ (insert x D).erase y then some (.echo, none, none) else none : Option _).filter
      fun y => (longKeys Y w).cnt z { σ with book := b } (proc x) j y.1) fun j hj => by
      rw [if_pos hj, Option.filter_some, if_pos (decide_eq_true ?_)]
      · rfl
      · rcases mem_insert.1 (mem_of_mem_erase hj) with rfl | hj'
        · refine .inl ?_
          simp only [Counts, mx, h2, h3, joinsOf, if_pos xM, Option.some.injEq, reduceCtorEq, if_false]
          refine ⟨_, rfl, fun ρ e => .inr ?_⟩
          obtain rfl : proc j = ρ := Sum.inl.inj e
          exact ⟨px.2, h1.ctx (.inl h2) ▸ hn.log j _ h5⟩
        · exact .inr ((a1 _).2 ⟨j, mem_erase.2 ⟨ne_of_mem_erase hj, hj'⟩, by rw [px.1]⟩)
  rw [← mx] at ho
  have ho' := Eq.trans (a := (longKeys Y w).out z { σ with book := b } (proc x)
      fun j => if j ∈ (insert x D).erase y then some (.echo, none, none) else none) (by
    refine if_pos ⟨fun e => ?_, .inl fun e => ?_⟩
    · obtain ⟨j, hj, e⟩ := (a1 _).1 e
      rw [px.1, px.2] at e
      exact h.x_not (hi (mem_insert_of_mem (mem_of_mem_erase hj)) xM e ▸ mem_of_mem_erase hj)
    · obtain ⟨j, hj, e⟩ := a2 _ e
      exact ne j (mem_of_mem_erase hj) e.symm) ho
  refine ⟨(_, _), hr _ _ (r2 _ _ (Runs.ask (Runs.ret ..))), iff_true_intro ?_⟩
  simp only [Variant.host, ho']
  refine twoRecords_of h ?_ ?_ a3 ?_ ?_ ?_ ?_ <;>
    simp [put, Function.update_of_ne (ne y h.y_mem), mx, my, h3, h4, h6, h7, h1.counted, countedOf]
end Seed.Witness.Session
