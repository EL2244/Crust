import Aggregate.Inner.Proof.Verifier.Reg
import Aggregate.Inner.Proof.Verifier.Top
import Aggregate.Inner.Statement.GameBase
import Aggregate.Outer.Proof.Opening.Local
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Open

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fields (K E4)

namespace TreeProof

section Bind
variable {A B C : Type}

theorem bind_assoc (q : A → Prot B) (r : B → Prot C) :
    ∀ p : Prot A, (p.bind q).bind r = p.bind fun a => (q a).bind r
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Prot.send M) (funext fun m => bind_assoc q r (k m))
  | .chal D μ k => congrArg (Prot.chal D μ) (funext fun c => bind_assoc q r (k c))

theorem ret_bind (a : A) (q : A → Prot B) : (ret a).bind q = q a := rfl

theorem map_bind (p : Prot A) (f : A → B) (r : B → Prot C) :
    (p.map f).bind r = p.bind fun a => r (f a) := bind_assoc _ r p

theorem ground_bind (g : ℕ) (D : Type) [Fintype D] [Nonempty D] (k : D → Prot A) (q : A → Prot B) :
    (ground g D k).bind q = ground g D fun d => (k d).bind q :=
  congrArg (Prot.chal _ _) (funext fun _ => Local.check_bind _ _ q)

theorem queries_bind (g t : ℕ) (k : (ℕ → ℕ) → E4 → Prot A) (q : A → Prot B) :
    (queries g t k).bind q = queries g t fun fld gq => (k fld gq).bind q := ground_bind _ _ _ q

theorem rounds_bind (low : ℕ) (k : E4 → (ℕ → E4) → E4 → Prot A) (q : A → Prot B) :
    ∀ (m : ℕ) (h : E4) (pt : ℕ → E4) (x : E4),
      (Open.rounds low m h pt x k).bind q = Open.rounds low m h pt x fun h pt x => (k h pt x).bind q
  | 0, _, _, _ => rfl
  | m + 1, _, _, _ => congrArg (Prot.send _) (funext fun _ =>
      congrArg (Prot.chal _ _) (funext fun _ => rounds_bind low k q m _ _ _))

end Bind

section Rel
variable {S A : Type} {o : Prop} {κ : ENNReal} {good : S → Prop}

def Rel (o : Prop) (κ : ENNReal) (good : S → Prop) (p p' : Prot S) : Prop :=
  (Doomed κ good p → Doomed κ good p') ∧ (o → Doomed κ good p' → Doomed κ good p)

theorem Rel.refl (p : Prot S) : Rel o κ good p p := ⟨id, fun _ => id⟩

theorem Rel.of_eq {p p' q q' : Prot S} (e : p = q) (e' : p' = q') (h : Rel o κ good q q') :
    Rel o κ good p p' := e ▸ e' ▸ h

theorem Rel.send {M : Type} {k k' : M → Prot S} (h : ∀ m, Rel o κ good (k m) (k' m)) :
    Rel o κ good (.send M k) (.send M k') :=
  ⟨fun d m => (h m).1 (d m), fun ho d m => (h m).2 ho (d m)⟩

theorem Rel.chal {C : Type} {μ : PMF C} {k k' : C → Prot S} (h : ∀ c, Rel o κ good (k c) (k' c)) :
    Rel o κ good (.chal C μ k) (.chal C μ k') :=
  ⟨fun d => doomed_chal_of_bad _ d fun c hc => (h c).1 (not_not.1 hc),
    fun ho d => doomed_chal_of_bad _ d fun c hc => (h c).2 ho (not_not.1 hc)⟩

theorem Rel.check {b : Prop} {i i' : Decidable b} {k k' : Prot S} (h : Rel o κ good k k') :
    Rel o κ good (@Prot.check _ b i k) (@Prot.check _ b i' k') := by
  by_cases hb : b
  · simpa only [Prot.check, if_pos hb] using h
  · simpa only [Prot.check, if_neg hb] using Rel.refl _

theorem Rel.bind {q q' : A → Prot S} (h : ∀ a, Rel o κ good (q a) (q' a)) :
    ∀ p : Prot A, Rel o κ good (p.bind q) (p.bind q')
  | .done none => Rel.refl _
  | .done (some a) => h a
  | .send _ k => Rel.send fun m => Rel.bind h (k m)
  | .chal _ _ k => Rel.chal fun c => Rel.bind h (k c)

theorem Rel.commit {M B : Type} {k : M → Prot S} {k' : B × Unit → Prot S} (f : B → M)
    (h : ∀ b, Rel o κ good (k (f b)) (k' (b, ()))) (onto : o → ∀ m, ∃ b, k (f b) = k m) :
    Rel o κ good (.send M k) (.send (B × Unit) k') :=
  ⟨fun d b => (h b.1).1 (d _), fun ho d m => by
    obtain ⟨b, e⟩ := onto ho m
    exact e ▸ (h b).2 ho (d _)⟩

theorem Rel.ground {g : ℕ} {D : Type} [Fintype D] [Nonempty D] {k k' : D → Prot S}
    (h : ∀ d, Rel o κ good (k d) (k' d)) : Rel o κ good (Iop.ground g D k) (Iop.ground g D k') :=
  Rel.chal fun c => Rel.check (h c.2)

theorem Rel.queries {g t : ℕ} {k k' : (ℕ → ℕ) → E4 → Prot S}
    (h : ∀ fld gq, Rel o κ good (k fld gq) (k' fld gq)) :
    Rel o κ good (Open.queries g t k) (Open.queries g t k') := Rel.ground fun _ => h _ _

theorem Rel.rounds {low : ℕ} {k k' : E4 → (ℕ → E4) → E4 → Prot S}
    (hk : ∀ h pt x, Rel o κ good (k h pt x) (k' h pt x)) :
    ∀ (m : ℕ) (h : E4) (pt : ℕ → E4) (x : E4),
      Rel o κ good (Open.rounds low m h pt x k) (Open.rounds low m h pt x k')
  | 0, _, _, _ => hk _ _ _
  | m + 1, _, _, _ => Rel.send fun _ => Rel.chal fun _ => Rel.rounds hk m _ _ _

end Rel

variable {Row S : Type} [Inhabited Row] {wd : Row → ℕ → K} {e4 : (Fin 4 → K) → E4}

def whole (ws : ℕ → ℕ → Row) (R : RunQ Row) : Open.Run E4 := R.on (ws R.a) (ws R.b)

def Like (R' R₀ : Open.Run E4) (q₀ : ℕ) (fld : ℕ → ℕ) : Prop :=
  R'.h = R₀.h ∧ R'.w = R₀.w ∧ R'.code = R₀.code ∧
    ∀ t gq, rowsClaim R' t q₀ fld gq = rowsClaim R₀ t q₀ fld gq

theorem opened_tree (ws : ℕ → ℕ → Row) (R : RunQ Row) (q₀ : ℕ) (fld : ℕ → ℕ)
    (k : Open.Run E4 → Iop Row S) :
    ∃ R', Like R' (whole ws R) q₀ fld ∧ (R.opened q₀ fld k).tree ws = (k R').tree ws := by
  refine ⟨_, ⟨?_, ?_, ?_, fun t gq => ?_⟩, rfl⟩
  · rfl
  · rfl
  · rfl
  · refine sum_congr rfl fun i hi => ?_
    have h : ∃ j : Fin R.code.queries,
        R.code.pos j (fld (q₀ + j)) = R.code.pos i (fld (q₀ + i)) := ⟨⟨i, mem_range.1 hi⟩, rfl⟩
    simp only [whole, RunQ.on, dif_pos h, h.choose_spec]

theorem after_none {R' R : Open.Run E4} {fld : ℕ → ℕ} (h : Like R' R 0 fld) (zj gq : E4) :
    afterQueries cm R' none zj fld gq = afterQueries cm R none zj fld gq := by
  simp only [afterQueries, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem after_some {R' R G' G : Open.Run E4} {fld : ℕ → ℕ} (h : Like R' R 0 fld)
    (g : Like G' G R.code.queries fld) (zj gq : E4) :
    afterQueries cm R' (some G') zj fld gq = afterQueries cm R (some G) zj fld gq := by
  simp only [afterQueries, h.1, h.2.1, h.2.2.1, h.2.2.2, g.1, g.2.1, g.2.2.1, g.2.2.2]

omit [Inhabited Row] in
theorem joining_whole (ws : ℕ → ℕ → Row) (R : RunQ Row) (G : Option (RunQ Row)) :
    joining (whole ws R) (G.map (whole ws)) =
      (G.filter fun g => g.code.n = R.code.n).map (whole ws) := by
  cases G with
  | none => rfl
  | some g => by_cases h : g.code.n = R.code.n <;> simp [joining, Option.filter, whole, RunQ.on, h]

theorem joins_bare (ws : ℕ → ℕ → Row) (R : RunQ Row) (G : Option (RunQ Row)) :
    (joining R.bare (G.map RunQ.bare)).isSome = (joining (whole ws R) (G.map (whole ws))).isSome := by
  cases G with
  | none => rfl
  | some g =>
    by_cases h : g.code.n = R.code.n <;> simp [joining, Option.filter, whole, RunQ.bare, RunQ.on, h]

theorem total_bare (ws : ℕ → ℕ → Row) (R : RunQ Row) (G : Option (RunQ Row)) :
    total R.bare (G.map RunQ.bare) = total (whole ws R) (G.map (whole ws)) := by
  unfold total
  rw [joins_bare ws]
  rfl

theorem count_bare (ws : ℕ → ℕ → Row) (R : RunQ Row) (G : Option (RunQ Row)) :
    count R.bare (G.map RunQ.bare) = count (whole ws R) (G.map (whole ws)) := by
  cases G with
  | none => rfl
  | some g =>
    by_cases h : g.code.n = R.code.n <;>
      simp [count, joining, Option.filter, whole, RunQ.bare, RunQ.on, h]

theorem allowed_bare (ws : ℕ → ℕ → Row) (R : RunQ Row) (G : Option (RunQ Row)) :
    Allowed R.bare (G.map RunQ.bare) = Allowed (whole ws R) (G.map (whole ws)) := by
  funext low pt
  unfold Allowed
  rw [joins_bare ws, total_bare ws]

theorem queried_tree (ws : ℕ → ℕ → Row) (g : ℕ) (R : RunQ Row) (G : Option (RunQ Row)) (zj : E4)
    (k : E4 × ((ℕ → E4) → E4) → E4 → Iop Row S) :
    (queried g R G zj k).tree ws = queries g (count (whole ws R) (G.map (whole ws))) fun fld gq =>
      (k (afterQueries cm (whole ws R) (joining (whole ws R) (G.map (whole ws))) zj fld gq)
        gq).tree ws := by
  rw [queried, Local.tree_after, queries_bind, count_bare ws, joining_whole]
  refine congrArg _ (funext fun fld => funext fun gq => ?_)
  obtain ⟨R', hR, e⟩ := opened_tree ws R 0 fld fun R' =>
    match G.filter fun g => g.code.n = R.code.n with
    | none => k (afterQueries cm R' none zj fld gq) gq
    | some g => g.opened R.code.queries fld fun g' =>
        k (afterQueries cm R' (some g') zj fld gq) gq
  refine e.trans ?_
  cases G.filter fun g => g.code.n = R.code.n with
  | none => exact congrArg (fun s => (k s gq).tree ws) (after_none hR zj gq)
  | some g =>
    obtain ⟨g', hg, e'⟩ := opened_tree ws g R.code.queries fld fun g' =>
      k (afterQueries cm R' (some g') zj fld gq) gq
    exact e'.trans (congrArg (fun s => (k s gq).tree ws) (after_some hR hg zj gq))

def Onto (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) : Prop :=
  (∀ f : ℕ → K, ∃ r, ∀ i < 128, wd r i = f i) ∧ Function.Surjective e4

omit [Inhabited Row] in
theorem exists_elements (h : Onto wd e4) (a : ℕ → E4) :
    ∃ r, ∀ j < 32, element wd e4 r j = a j := by
  choose g hg using h.2
  obtain ⟨r, hr⟩ := h.1 fun i => g (a (i / 4)) ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨r, fun j hj => ?_⟩
  rw [element, ← hg (a j)]
  refine congrArg e4 (funext fun i => ?_)
  have hi := i.2
  rw [hr _ (by omega)]
  have e1 : (4 * j + i) / 4 = j := by omega
  have e2 : (4 * j + i) % 4 = i := by omega
  simp only [e1, e2]

theorem rank_lt {ids : Finset ℕ} {c c' : ℕ} (hc : c ∈ ids) (h : c < c') :
    #{x ∈ ids | x < c} < #{x ∈ ids | x < c'} := by
  refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans h⟩
  · exact lt_irrefl c (mem_filter.1 (hs (mem_filter.2 ⟨hc, h⟩))).2

omit [Inhabited Row] in
theorem exists_columns (h : Onto wd e4) {ids : Finset ℕ} (hi : ids ⊆ range 128) (a : ℕ → K) :
    ∃ r, ∀ c ∈ ids, column wd ids r c = a c := by
  obtain ⟨r, hr⟩ := h.1 fun i =>
    if h : ∃ c ∈ ids, #{x ∈ ids | x < c} = i then a h.choose else 0
  refine ⟨r, fun c hc => ?_⟩
  have hle : #{x ∈ ids | x < c} ≤ c := by
    simpa using card_le_card (s := {x ∈ ids | x < c}) (t := range c)
      fun x hx => mem_range.2 (mem_filter.1 hx).2
  have hx : ∃ c' ∈ ids, #{x ∈ ids | x < c'} = #{x ∈ ids | x < c} := ⟨c, hc, rfl⟩
  rw [column, hr _ (hle.trans_lt (mem_range.1 (hi hc))), dif_pos hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  rcases lt_trichotomy hx.choose c with hlt | he | hlt
  · exact absurd h2 (rank_lt h1 hlt).ne
  · rw [he]
  · exact absurd h2 (rank_lt hc hlt).ne'

variable {κ : ENNReal} {good : S → Prop}

omit [Inhabited Row] in
theorem whole_update {ws : ℕ → ℕ → Row} {n : ℕ} (b : ℕ → Row) {R : RunQ Row}
    (h : R.a < n ∧ R.b < n) : whole (Function.update ws n b) R = whole ws R := by
  rw [whole, whole, Function.update_of_ne h.1.ne, Function.update_of_ne h.2.ne]

theorem rel_boundaries (pow : ℕ → ℕ) (out : S) : ∀ (lvs : List Open.Level) (l : ℕ) (R : RunQ Row)
    (G : Option (RunQ Row)) (zj : E4) (ws : ℕ → ℕ → Row), (∀ lv ∈ lvs, lv.fold ≤ 5) →
    R.a < 4 + l ∧ R.b < 4 + l → (∀ g ∈ G, g.a < 4 + l ∧ g.b < 4 + l) →
    Rel (Onto wd e4) κ good
      ((boundaries cm pow l lvs (whole ws R) (G.map (whole ws)) zj).bind fun _ => ret out)
      ((boundariesQ wd e4 pow out l lvs R G zj).tree ws)
  | [], l, R, G, zj, ws, _, _, _ => by
    rw [boundaries, boundariesQ]
    refine Rel.send fun fin => ?_
    rw [queried_tree, queries_bind, total_bare ws, allowed_bare ws]
    simp only [Local.tree_after]
    exact Rel.refl _
  | lv :: rest, l, R, G, zj, ws, hf, hR, hG => by
    rw [boundaries, boundariesQ]
    refine Rel.commit (fun b x => element wd e4 (b x)) (fun b => ?_) fun ho next => ?_
    · have eR := whole_update (ws := ws) b hR
      have eG : G.map (whole (Function.update ws (4 + l) b)) = G.map (whole ws) := by
        cases G with
        | none => rfl
        | some g => exact congrArg some (whole_update b (hG g rfl))
      rw [Local.tree_after]
      refine Rel.chal fun zd => Rel.send fun vd => ?_
      refine Rel.of_eq (queries_bind _ _ _ _) ((ret_bind _ _).trans (queried_tree _ _ _ _ _ _)) ?_
      simp only [eR, eG, total_bare ws, allowed_bare ws, joins_bare ws]
      refine Rel.queries fun fld gq => ?_
      rw [Local.tree_after, rounds_bind, rounds_bind]
      refine Rel.rounds (fun h pt zj' => ?_) _ _ _ _
      rw [Local.check_bind, Local.check_bind]
      have ih := fun R' G' => rel_boundaries pow out rest (l + 1) R' G' zj'
        (Function.update ws (4 + l) b) fun x hx => hf x (List.mem_cons_of_mem _ hx)
      refine Rel.check (Rel.of_eq (congrArg₂
        (fun x y => (boundaries cm pow (l + 1) rest x y zj').bind _) ?_ ?_)
        (ret_bind _ _) (ih _ _ ?_ ?_))
      · simp only [whole, RunQ.on, Function.update_self]
      · split
        · rfl
        · exact eG.symm
      · exact ⟨by show 4 + l < _; omega, by show 4 + l < _; omega⟩
      · intro g hg
        split at hg
        · cases hg
        · have := hG g hg
          omega
    · choose b hb using fun x => exists_elements ho (next x)
      refine ⟨b, ?_⟩
      have e : ∀ x p, Open.ext lv.fold (element wd e4 (b x)) p = Open.ext lv.fold (next x) p := fun x p =>
        sum_congr rfl fun j hj => by
          rw [hb x j ((mem_range.1 hj).trans_le
            (Nat.pow_le_pow_right two_pos (hf lv List.mem_cons_self)))]
      simp only [e]

omit [Inhabited Row] in
theorem rel_switch {o : Prop} {ws : ℕ → ℕ → Row} {c : Open.Code} {kappa : ℕ} {ids : Finset ℕ}
    {a b : ℕ} {f : Row → Row → ℕ → K} {pr pc : ℕ → E4} {sl : Fin 64 → E4}
    {k : Open.Run E4 → E4 → Prot Unit} {q : Unit → Prot S} {k' : RunQ Row × E4 → Prot S}
    (h : ∀ R : RunQ Row, R.a = a → R.b = b → ∀ x,
      Rel o κ good ((k (whole ws R) x).bind q) (k' (R, x))) :
    Rel o κ good
      ((switch β c kappa ids (fun x => f (ws a x) (ws b x)) pr pc sl k).bind q)
      ((switchQ c kappa ids a b f pr pc sl).bind k') := by
  refine Rel.chal fun ch => ?_
  rw [rounds_bind, rounds_bind]
  refine Rel.rounds (fun h' pt x => Rel.of_eq rfl (ret_bind _ _) ?_) _ _ _ _
  exact h ⟨h', _, c, a, b, fun ra rb =>
    ∑ col ∈ ids, eqv kappa (drop c.n pt) col * algebraMap K E4 (f ra rb col)⟩ rfl rfl x

theorem rel_opening (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (c : PointClaim E4)
    (cs : Fin 9 → Claim E4) (out : S) (ws : ℕ → ℕ → Row) (hf : ∀ lv ∈ P.levels, lv.fold ≤ 5) :
    Rel (Onto wd e4) κ good
      ((opening β cm P (fun x => column wd P.ids₀ (ws 1 x))
        (joinWords ids₂ (fun x => column wd ids₂ (ws 2 x)) fun x => column wd ids₃ (ws 3 x))
        c cs).bind fun _ => ret out)
      ((openingQ wd e4 P ids₂ ids₃ c cs out).tree ws) := by
  rw [opening, openingQ, Local.tree_after]
  refine Rel.send fun sl₀ => ?_
  rw [Local.check_bind, Local.check_bind]
  refine Rel.check (rel_switch (f := fun r _ => column wd P.ids₀ r) fun R ha hb u => ?_)
  rw [Local.tree_after, rounds_bind, rounds_bind]
  refine Rel.rounds (fun h pt _ => Rel.send fun sl₁ => ?_) _ _ _ _
  rw [Local.check_bind, Local.check_bind]
  refine Rel.check (rel_switch (f := fun r₂ r₃ col =>
    if col ∈ ids₂ then column wd ids₂ r₂ col else column wd ids₃ r₃ col) fun G ga gb zj => ?_)
  refine rel_boundaries P.pow out P.levels 0 R (some G) zj ws hf (by omega) fun g hg => ?_
  cases hg
  omega

theorem opening_congr (P : Open.Pins) (f₀ : Tab K) {f f' : Tab K}
    (h : ∀ x, ∀ c ∈ P.ids₁, f x c = f' x c) :
    opening (E := E4) β cm P f₀ f = opening β cm P f₀ f' := by
  have e : ∀ (w : ℕ → E4) x, ∑ col ∈ P.ids₁, w col * algebraMap K E4 (f x col) =
      ∑ col ∈ P.ids₁, w col * algebraMap K E4 (f' x col) := fun w x =>
    sum_congr rfl fun c hc => by rw [h x c hc]
  have s : switch (E := E4) (S := Unit) β P.c₁ P.g₁.kappa P.ids₁ f =
      switch β P.c₁ P.g₁.kappa P.ids₁ f' := by
    funext pr pc sl k
    simp only [switch, e]
  funext c cs
  simp only [opening, s]

theorem getD_mem {A : Type} {P : A → Prop} {l : List A} {d : A} (h : ∀ x ∈ l, P x) (hd : P d)
    (q : ℕ) : P (l.getD q d) := by
  by_cases hq : q < l.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact h _ (List.getElem_mem hq)
  · rw [List.getD_eq_default _ _ (not_lt.1 hq)]
    exact hd

attribute [local irreducible] positions

theorem query_mem {t capLog : ℕ} (hc : capLog ≤ 13) (wd : Query t capLog → Fin (2 ^ 64)) (q : ℕ) :
    (queryList t capLog wd).getD q 0 ∈ positions := by
  refine getD_mem (P := fun x => x ∈ positions) (fun x hx => ?_) ?_ q
  · simp only [queryList, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨f, -, y, -, rfl⟩ := hx
    refine queryAt_mem (by omega) (y.2.trans_le ?_) _
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · simp only [positions, mem_product, mem_range]
    exact ⟨by norm_num, by norm_num⟩

theorem pin_facts {P : Inner.Pins} (h : P ∈ [pins8, pins10, pins12]) :
    P.capLog ≤ 13 ∧ P.g₁.kappa = 7 ∧ ∀ lv ∈ P.levels, lv.fold ≤ 5 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [pins8, pins10, pins12]

theorem front_eq {T : Type} (Z : Statement) (t₀ : Items K) (q : Items K → Prot T) :
    (Z.parts.frontB t₀).bind q = (frontB β Z.front Z.l t₀).bind q := rfl

noncomputable def tailQ (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (Z : Statement) (p : ℕ → E4)
    (v : E4) (s₂ : Claim E4) (items : Items K) : Iop Row (List (Leaving E4)) :=
  .commit 3 Unit fun _ => .after (sampled Z.pins.g₁ 1) fun s₃ =>
  .after ((Z.parts.machine items).bind fun m => Z.parts.link1.bind fun l₁ =>
    (Z.parts.boolean m.link0 l₁ p v).map fun o => (m, o)) fun o =>
  openingQ wd e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ o.2.1
    (Parts.nine s₂ s₃ o.1) (o.2.2 :: List.ofFn o.1.wires)

noncomputable def itemsQ (wd : Row → ℕ → K) (l : Decode.InnerStmt) (n t : ℕ) (rows : Fin t → Row)
    (t₀ : Items K) (mu : Fin 9 → K) (qs : List (ℕ × ℕ)) (s : Inner.Rounds K) (fu : Read K 2 2) :
    Items K := fun π i =>
  if h : 5 * n + 278 ≤ i ∧ i - (5 * n + 278) < t then half wd n π (rows ⟨_, h.2⟩)
  else packB β l n t t₀ mu qs s fu π i

noncomputable def midQ (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (Z : Statement) (p : ℕ → E4)
    (v : E4) (t₀ : Items K) : Iop Row (List (Leaving E4)) :=
  .commit 2 Unit fun _ => .after (sampled Z.pins.g₁ 0) fun s₂ =>
  .after (ground Z.pins.gReg
    ((Query Z.pins.t Z.pins.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) fun d =>
  .read 0 Z.pins.t
    (fun q => index Z.pins.capLog ((queryList Z.pins.t Z.pins.capLog d.1).getD q 0)) fun rows =>
  .after ((roundsTree Z.pins.gRound 2 2 (Z.pins.n + 6) 0).bind fun s =>
    send (Read K 2 2) fun fu => ret (itemsQ wd Z.l Z.pins.n Z.pins.t rows t₀ d.2
      (queryList Z.pins.t Z.pins.capLog d.1) s fu)) (tailQ wd e4 Z p v s₂)

theorem innerQ_eq (Z : Statement) : innerQ wd e4 Z =
    .after (draw (Fin (Z.pins.n + 13) → E4) fun p₁ => send E4 fun v₁ =>
      Z.parts.frontA.map fun t₀ => (point p₁, v₁, t₀)) fun a => midQ wd e4 Z a.1 a.2.1 a.2.2 := rfl

omit [Inhabited Row] in
theorem itemsQ_eq {l l' : Decode.InnerStmt} {n t : ℕ} {rows : Fin t → Row} {qs : List (ℕ × ℕ)}
    (h : ∀ q π w, half wd n π (rows q) w = leafItem β l n π (qs.getD q 0) w) (t₀ : Items K)
    (mu : Fin 9 → K) (s : Inner.Rounds K) (fu : Read K 2 2) :
    itemsQ wd l' n t rows t₀ mu qs s fu = packB β l n t t₀ mu qs s fu := by
  funext π i
  unfold itemsQ packB itemsA
  by_cases hi : 5 * n + 278 ≤ i ∧ i - (5 * n + 278) < t
  · rw [dif_pos hi, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact funext (h _ π)
  · rw [dif_neg hi]
    by_cases h1 : i < 5 * n + 277
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : i = 5 * n + 277
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      · have h3 : ¬ i < 5 * n + 278 + t := by omega
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]

variable {h : Head} {ρ : MessageClaim.MsgList} {R : ℕ → ℕ → ℕ → ℕ → ℤ} {ws : ℕ → ℕ → Row}
  {out : List (Leaving E4) → Prop}

theorem ids_sub (hZ : (h.on ρ R).Fits) : h.M.ids₂ ∪ h.M.ids₃ ⊆ range 128 := by
  have := Top.union_sub hZ
  rw [(pin_facts hZ.1).2.1] at this
  exact this

theorem parts_eq : (h.on ρ 0).parts.machine = (h.on ρ R).parts.machine ∧
    (h.on ρ 0).parts.link1 = (h.on ρ R).parts.link1 ∧
    (h.on ρ 0).parts.boolean = (h.on ρ R).parts.boolean ∧
    (h.on ρ 0).parts.frontA = (h.on ρ R).parts.frontA := ⟨rfl, rfl, rfl, rfl⟩

theorem opening_eq : (h.on ρ R).parts.opening =
    opening β cm (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) := rfl

theorem rel_tail (hZ : (h.on ρ R).Fits) (p : ℕ → E4) (v : E4) (s₂ : Claim E4) (items : Items K) :
    Rel (Onto wd e4) κ out ((h.on ρ R).parts.tail3 (fun x => column wd h.ids₁ (ws 1 x))
      (fun x => column wd h.M.ids₂ (ws 2 x)) p v s₂ items)
      ((tailQ wd e4 (h.on ρ 0) p v s₂ items).tree ws) := by
  rw [Parts.tail3, tailQ]
  refine Rel.commit (fun b x => column wd h.M.ids₃ (b x)) (fun b₃ => ?_) fun ho f₃ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₃ => Rel.send fun v₃ => Rel.of_eq rfl (ret_bind _ _) ?_
    rw [Parts.tailM, Local.tree_after, bind_assoc, (parts_eq (R := R)).1,
      (parts_eq (R := R)).2.1, (parts_eq (R := R)).2.2.1]
    refine Rel.bind (fun m => ?_) _
    rw [bind_assoc]
    refine Rel.bind (fun l₁ => ?_) _
    rw [map_bind, Parts.tailB, opening_eq]
    refine Rel.bind (fun o => ?_) _
    have := rel_opening (wd := wd) (e4 := e4) (κ := κ) (good := out)
      (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) h.M.ids₂ h.M.ids₃ o.1
      (Parts.nine s₂ (sample h.pins.g₁ 1 (point p₃) v₃) m) (o.2 :: List.ofFn m.wires)
      (Function.update ws 3 b₃) fun lv hl => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        exact (pin_facts hZ.1).2.2 x hx
    rw [Function.update_self, Function.update_of_ne (by norm_num : 2 ≠ 3),
      Function.update_of_ne (by norm_num : 1 ≠ 3)] at this
    exact this
  · choose b hb using fun x => exists_columns ho (subset_union_right.trans (ids_sub hZ)) (f₃ x)
    refine ⟨b, ?_⟩
    have e : ∀ f₀ f₂, (h.on ρ R).parts.opening f₀
        (joinWords (h.on ρ R).parts.ids₂ f₂ fun x => column wd h.M.ids₃ (b x)) =
        (h.on ρ R).parts.opening f₀ (joinWords (h.on ρ R).parts.ids₂ f₂ f₃) := fun f₀ f₂ =>
      opening_congr _ f₀ fun x c hc => by
        unfold joinWords
        split
        · rfl
        · exact hb x c ((mem_union.1 hc).resolve_left ‹_›)
    unfold Parts.tailM Parts.tailB
    simp only [e]

theorem rel_mid (hZ : (h.on ρ R).Fits) (h0 : IsC0 wd (h.on ρ R) (ws 0)) (p : ℕ → E4) (v : E4)
    (t₀ : Items K) :
    Rel (Onto wd e4) κ out ((h.on ρ R).parts.tail2 (fun x => column wd h.ids₁ (ws 1 x)) p v t₀)
      ((midQ wd e4 (h.on ρ 0) p v t₀).tree ws) := by
  rw [Parts.tail2, midQ]
  refine Rel.commit (fun b x => column wd h.M.ids₂ (b x)) (fun b₂ => ?_) fun ho f₂ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₂ => Rel.send fun v₂ => Rel.of_eq (front_eq _ t₀ _) (ret_bind _ _) ?_
    rw [frontB, ground_bind, Local.tree_after, Local.ground_bind]
    refine Rel.ground fun d => ?_
    rw [Iop.tree, Local.tree_after, bind_assoc, bind_assoc]
    refine Rel.bind (fun s => Rel.send fun fu => Rel.of_eq (ret_bind _ _) (ret_bind _ _) ?_) _
    have hq := fun q : ℕ => h0 _ (query_mem (t := h.pins.t) (pin_facts hZ.1).1 d.1 q)
    rw [Function.update_of_ne (by norm_num : 0 ≠ 2),
      itemsQ_eq (l := (h.on ρ R).l)]
    swap
    · exact fun q => hq q
    have := fun items => rel_tail (wd := wd) (e4 := e4) (κ := κ) (out := out)
      (ws := Function.update ws 2 b₂) hZ p v (sample h.pins.g₁ 0 (point p₂) v₂) items
    rw [Function.update_self, Function.update_of_ne (by norm_num : 1 ≠ 2)] at this
    exact this _
  · choose b hb using fun x => exists_columns ho (subset_union_left.trans (ids_sub hZ)) (f₂ x)
    refine ⟨b, ?_⟩
    have e : joinWords (h.on ρ R).parts.ids₂ (fun x => column wd h.M.ids₂ (b x)) =
        joinWords (h.on ρ R).parts.ids₂ f₂ := by
      funext f₃ x c
      unfold joinWords
      split
      · exact hb x c ‹_›
      · rfl
    unfold Parts.tail3
    simp only [e]

theorem rel_leaf (hZ : (h.on ρ R).Fits) (h0 : IsC0 wd (h.on ρ R) (ws 0)) :
    Rel (Onto wd e4) κ out ((h.on ρ R).parts.tree fun x => column wd h.ids₁ (ws 1 x))
      ((innerQ wd e4 (h.on ρ 0)).tree ws) := by
  rw [Parts.tree_eq, innerQ_eq, Local.tree_after, (parts_eq (R := R)).2.2.2]
  refine Rel.chal fun p₁ => Rel.send fun v₁ => Rel.of_eq rfl (map_bind _ _ _) ?_
  exact Rel.bind (fun t₀ => rel_mid hZ h0 _ v₁ t₀) _

end TreeProof

theorem inner_tree : InnerTreeStmt := fun _ _ _ _ _ _ _ _ _ _ hZ h0 =>
  ⟨(TreeProof.rel_leaf hZ.1 h0).1, fun h1 h2 => (TreeProof.rel_leaf hZ.1 h0).2 ⟨h1, h2⟩⟩

end Aggregate.Iop.InnerGame
