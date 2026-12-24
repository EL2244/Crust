import Aggregate.Built.Proof.Inner
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Built Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields

/-! # A collision among the challenger's calls is a collision on the permutation -/

noncomputable section
namespace Aggregate.Built
open Classical Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.Oracle
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Transcript (enter capOut bufOut ivFs cv hashT)
open Aggregate.Iop.Fidelity.Shown (sorts wide fill Lists)
open Aggregate.Iop.Fidelity.Built (asked value)
open Aggregate.Iop.Fields (K)
open Aggregate.Iop.WalkGame (lastMsg)

theorem wd_eq : limbs.wd = Fields.word := rfl
attribute [local irreducible] limbs capOut bufOut call Fields.word

abbrev In := List K × List K
/-- The events of Target on a set of inputs and a set of starting states. -/
def Hit (I : In → Prop) (S : List K → Prop) : Prop :=
  (∃ x, I x ∧ ∃ y, I y ∧ x ≠ y ∧ (bufOut limbs x.1 x.2 = bufOut limbs y.1 y.2 ∨ capOut limbs x.1 x.2 = capOut limbs y.1 y.2)) ∨
  ∃ x, I x ∧ S (capOut limbs x.1 x.2)

theorem back {I S c c'} (hc : S c) (hc' : S c') : ∀ (bs bs' : List (List K)), (∀ x ∈ sponge c bs, I x) →
    (∀ x ∈ sponge c' bs', I x) → enter limbs c bs = enter limbs c' bs' → Hit I S ∨ (c = c' ∧ bs = bs')
  | [], [], _, _, h => .inr ⟨h, rfl⟩
  | [], _ :: _, _, b, h => .inl (.inr ⟨_, b _ List.mem_cons_self, (congrArg S h).mp hc⟩)
  | _ :: _, [], a, _, h => .inl (.inr ⟨_, a _ List.mem_cons_self, (congrArg S h).mpr hc'⟩)
  | w :: o, w' :: o', a, b, h => by
    by_cases e : (w, enter limbs c o) = (w', enter limbs c' o')
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact (back hc hc' o o' (fun x hx => a x (List.mem_cons_of_mem _ hx)) (fun x hx => b x (List.mem_cons_of_mem _ hx))
        e2).imp_right fun r => ⟨r.1, by rw [e1, r.2]⟩
    · exact .inl (.inl ⟨_, a _ List.mem_cons_self, _, b _ List.mem_cons_self, e, .inr h⟩)

theorem back_buf {I S c c'} (hc : S c) (hc' : S c') {w w' o o'} (a : ∀ x ∈ sponge c (w :: o), I x)
    (b : ∀ x ∈ sponge c' (w' :: o'), I x) (h : bufOut limbs w (enter limbs c o) = bufOut limbs w' (enter limbs c' o')) :
    Hit I S ∨ (c = c' ∧ w :: o = w' :: o') := by
  by_cases e : (w, enter limbs c o) = (w', enter limbs c' o')
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact (back hc hc' o o' (fun x hx => a x (List.mem_cons_of_mem _ hx)) (fun x hx => b x (List.mem_cons_of_mem _ hx))
      e2).imp_right fun r => ⟨r.1, by rw [e1, r.2]⟩
  · exact .inl (.inl ⟨_, a _ List.mem_cons_self, _, b _ List.mem_cons_self, e, .inl h⟩)

theorem enter_append (c : List K) (a b : List (List K)) : enter limbs c (a ++ b) = enter limbs (enter limbs c b) a := by
  induction a with
  | nil => rfl
  | cons w a ih => simp only [List.cons_append, enter, ih]
theorem sponge_append (c : List K) (a b : List (List K)) :
    sponge c (a ++ b) = sponge (enter limbs c b) a ++ sponge c b := by
  induction a with
  | nil => rfl
  | cons w a ih => simp only [List.cons_append, sponge, ih, enter_append]

/-! ## Hash inputs -/
/-- The blocks of n + 1 calls on m, the last one first. -/
def cuts (n : ℕ) (m : List K) : List (List K) := (List.range (n + 1)).reverse.map fun i => fill ((m.drop (16 * i)).take 16)
theorem cuts_succ (n : ℕ) (m : List K) : cuts (n + 1) m = cuts n (m.drop 16) ++ [fill (m.take 16)] := by
  rw [cuts, List.range_succ_eq_map, List.reverse_cons, List.map_append, ← List.map_reverse, List.map_map, cuts]
  simp only [Function.comp_def, List.drop_drop, List.map_cons, List.map_nil, Nat.mul_zero, List.drop_zero]
  congr 1
  exact List.map_congr_left fun i _ => by rw [show 16 + 16 * i = 16 * (i + 1) by ring]
theorem getD_fill (m : List K) (i : ℕ) (hi : i < 16) : (fill (m.take 16)).getD i 0 = m.getD i 0 := by
  simp only [fill, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_take, hi, if_true,
    List.getElem?_replicate]
  split_ifs with a b
  · rfl
  · rw [List.getElem?_eq_none (by simp at a; omega)]; rfl
  · rw [List.getElem?_eq_none (by simp at a; omega)]
theorem call_fill (m : List K) (f : ℕ → K) : call limbs (fill (m.take 16)) f = call limbs m f := by
  unfold call; congr 1; funext i; split_ifs with a <;> first | exact getD_fill m i a | rfl
theorem chain_cuts : ∀ (n : ℕ) (m c : List K), ∃ w o, cuts n m = w :: o ∧
    chain limbs n m (fun l => c.getD l 0) = call limbs w fun l => (enter limbs c o).getD l 0
  | 0, m, c => ⟨fill (m.take 16), [], rfl, (call_fill m _).symm⟩
  | n + 1, m, c => by
    obtain ⟨w, o, e, h⟩ := chain_cuts n (m.drop 16) (capOut limbs (fill (m.take 16)) c)
    refine ⟨w, o ++ [fill (m.take 16)], by rw [cuts_succ, e]; rfl, ?_⟩
    rw [enter_append, chain]
    refine (chain_congr _ _ _ _ fun l hl => ?_).trans h
    have := call_fill (m.take 16) fun i => c.getD i 0
    rw [List.take_take, min_self] at this
    rw [← this]
    simp [capOut, hl]
theorem cuts_inj : ∀ (n : ℕ) {m m' : List K}, m.length = m'.length → m.length ≤ 16 * (n + 1) → cuts n m = cuts n m' → m = m'
  | 0, m, m', h, l, e => by
    have e : fill (m.take 16) = fill (m'.take 16) := by simpa [cuts] using e
    rw [List.take_of_length_le l, List.take_of_length_le (h ▸ l), fill, fill] at e
    exact (List.append_inj e h).1
  | n + 1, m, m', h, l, e => by
    rw [cuts_succ, cuts_succ] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    have a := cuts_inj n (by simp [h]) (by simp; omega) e1
    have b := (List.append_inj (List.cons.inj e2).1 (by simp [h])).1
    rw [← List.take_append_drop 16 m, ← List.take_append_drop 16 m', a, b]
theorem cuts_first (n : ℕ) (a : K) (m : List K) : ((cuts n (a :: m)).getLastD []).getD 0 0 = a := by
  cases n with
  | zero => simp [cuts, fill]
  | succ n => rw [cuts_succ]; simp [fill]

theorem opening_get (f : ℕ → K) (x : K) (k : ℕ) (hk : k < 8) :
    ((List.range 6).map f ++ [x, f 6]).getD k 0 = if k < 6 then f k else if k = 6 then x else f 6 := by
  interval_cases k <;> rfl
theorem opening_inj {f g : ℕ → K} {x y : K} (h : (List.range 6).map f ++ [x, f 6] = (List.range 6).map g ++ [y, g 6]) :
    (∀ i < 7, f i = g i) ∧ x = y := by
  have at' := fun i => congrArg (fun x : List K => x.getD i 0) h
  refine ⟨fun i hi => ?_, at' 6⟩
  interval_cases i
  exacts [at' 0, at' 1, at' 2, at' 3, at' 4, at' 5, at' 7]

theorem hash_digest (s l w) : ∃ b o, blocks (.hash s l w) = b :: o ∧
    bufOut limbs b (enter limbs (opening (.hash s l w)) o) = (List.range 7).map (hashT limbs (wide s) l.2 l.1 w.1) := by
  obtain ⟨b, o, e, h⟩ := chain_cuts (((if l.2.val = 0x29 then Fields.word w.1.length :: w.1 else w.1).length - 1) / 16)
    (if l.2.val = 0x29 then Fields.word w.1.length :: w.1 else w.1) (opening (.hash s l w))
  refine ⟨b, o, e, ?_⟩
  unfold bufOut
  refine List.map_congr_left fun i _ => ?_
  rw [← h, hashT, wd_eq]
  refine congrFun (chain_congr _ _ _ _ fun k hk => ?_) _
  rw [opening]
  exact opening_get _ _ k hk

theorem wide_inj {s s' : sorts.Salt} (h : ∀ i < 7, wide s i = wide s' i) : s = s' := funext fun i => by
  simpa [wide, i.2] using h i i.2

theorem hash_same {s s' l w w'} (h1 : opening (.hash s l w) = opening (.hash s' l w'))
    (h2 : blocks (.hash s l w) = blocks (.hash s' l w')) : (Cell.hash s l w : Input) = .hash s' l w' := by
  rw [opening, opening] at h1
  obtain ⟨low, six⟩ := opening_inj h1
  have hs : s = s' := wide_inj low
  have a := w.2
  have a' := w'.2
  have d := l.2.2
  have len : w.1.length = w'.1.length := by
    by_cases r : l.2.val = 0x29
    · simp only [blocks, if_pos r] at h2
      have := (cuts_first _ _ _).symm.trans ((congrArg (fun x => (x.getLastD []).getD 0 0) h2).trans (cuts_first _ _ _))
      exact word_injOn (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by omega) this
    · rw [if_neg r, if_neg r] at six
      have := word_injOn (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by omega) (add_left_cancel six)
      omega
  have : (if l.2.val = 0x29 then Fields.word w.1.length :: w.1 else w.1) =
      if l.2.val = 0x29 then Fields.word w'.1.length :: w'.1 else w'.1 := by
    have L : (if l.2.val = 0x29 then Fields.word w.1.length :: w.1 else w.1).length =
        (if l.2.val = 0x29 then Fields.word w'.1.length :: w'.1 else w'.1).length := by split_ifs <;> simp [len]
    refine cuts_inj (((if l.2.val = 0x29 then Fields.word w.1.length :: w.1 else w.1).length - 1) / 16) L (by omega) ?_
    refine Eq.trans h2 ?_
    rw [L]; rfl
  rw [hs]
  congr 1
  refine Subtype.ext ?_
  split_ifs at this
  · exact (List.cons.inj this).2
  · exact this

/-! ## Rounds -/
/-- All blocks of a chain, the last one first. -/
def flat : Chain sorts → List (List K)
  | .first st => st.msg.1
  | .next ch _ m => m.1 ++ flat ch

theorem unroll {s tag ch rs} (h : Shown.Lists limbs s tag ch rs) :
    enter limbs (ivFs limbs (wide s) tag) (flat ch) = Transcript.cv limbs (ivFs limbs (wide s) tag) rs ∧
    (∃ m, Chain.first ⟨s, tag, m⟩ ∈ ch.prefixes) ∧ ∀ p ∈ ch.prefixes,
      enter limbs (opening p.last) (blocks p.last) = enter limbs (ivFs limbs (wide s) tag) (flat p) ∧
      ∀ x ∈ sponge (ivFs limbs (wide s) tag) (flat p), ∃ q ∈ ch.prefixes, x ∈ sponge (opening q.last) (blocks q.last) := by
  induction h with
  | first m r e =>
    refine ⟨by rw [flat, e, (Shown.enter_fill _ _).1]; rfl, ⟨m, List.mem_cons_self⟩, ?_⟩
    intro p hp
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨rfl, fun x hx => ⟨_, List.mem_cons_self, hx⟩⟩
  | @next ch older k m r _ hk e ih =>
    obtain ⟨i1, ⟨m₀, i2⟩, i3⟩ := ih
    have self : ch ∈ ch.prefixes := by cases ch <;> exact List.mem_cons_self
    refine ⟨by rw [flat, enter_append, i1, e, (Shown.enter_fill _ _).1]; rfl, ⟨m₀, List.mem_cons_of_mem _ i2⟩, ?_⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨by rw [flat, enter_append, i1, ← hk]; rfl, fun x hx => ?_⟩
      rw [flat, sponge_append, i1, ← hk] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨_, List.mem_cons_self, hx⟩
      · obtain ⟨q, hq, hx⟩ := (i3 ch self).2 x hx
        exact ⟨q, List.mem_cons_of_mem _ hq, hx⟩
    · exact ⟨(i3 p hp).1, fun x hx => let ⟨q, hq, hx⟩ := (i3 p hp).2 x hx; ⟨q, List.mem_cons_of_mem _ hq, hx⟩⟩

theorem flat_le : ∀ (ch : Chain sorts), ∀ p ∈ ch.prefixes, (flat p).length ≤ (flat ch).length
  | .first _, p, hp => by rw [List.mem_singleton.1 hp]
  | .next ch k m, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_rfl
    · have := flat_le ch p hp
      simp only [flat, List.length_append]; omega
theorem flat_inj : ∀ (ch : Chain sorts), (∀ c ∈ ch.prefixes, (lastMsg c).1 ≠ []) →
    ∀ p ∈ ch.prefixes, ∀ q ∈ ch.prefixes, flat p = flat q → p = q
  | .first _, _, p, hp, q, hq, _ => by rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]
  | .next ch k m, h, p, hp, q, hq, e => by
    have pos : 0 < m.1.length := List.length_pos_iff.2 (h _ List.mem_cons_self)
    have lt : ∀ r ∈ ch.prefixes, flat r ≠ flat (.next ch k m) := fun r hr e => by
      have a := flat_le ch r hr
      have b := congrArg List.length e
      simp only [flat, List.length_append] at b; omega
    rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · exact (lt q hq e.symm).elim
    · exact (lt p hp e).elim
    · exact flat_inj ch (fun c hc => h c (List.mem_cons_of_mem _ hc)) p hp q hq e

theorem round_cv (p : Chain sorts) : List.ofFn (Built.value limbs p.last).1 = enter limbs (opening p.last) (blocks p.last) := by
  cases p <;> exact Built.ofFn_getDP (Built.enter_length (by first | exact Built.iv_length _ _ | simp) _)

/-- Hash inputs and the rounds of two chains under different tags. -/
theorem target_of {A : List Input} {s t t' a b ra rb} (ha : Shown.Lists limbs s t a ra) (hb : Shown.Lists limbs s t' b rb)
    (ht : t ≠ t') (solid : ∀ c ∈ a.prefixes ++ b.prefixes, (lastMsg c).1 ≠ [])
    (mem : ∀ c ∈ a.prefixes ++ b.prefixes, c.last ∈ A)
    (kinds : ∀ c ∈ A, (∃ s l w, c = .hash s l w) ∨ ∃ p ∈ a.prefixes ++ b.prefixes, c = p.last)
    {x y} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (lab : (Shown.base doms).system.label x = (Shown.base doms).system.label y)
    (key : (Shown.base doms).system.key x (Built.value limbs x) = (Shown.base doms).system.key y (Built.value limbs y)) :
    Target A := by
  let I (z : In) := z ∈ A.flatMap fun c => sponge (opening c) (blocks c)
  let S (v : List K) := ∃ c ∈ A, (∀ k m, c ≠ .step k m) ∧ v = opening c
  change Hit I S
  have own : ∀ c ∈ A, ∀ z ∈ sponge (opening c) (blocks c), I z := fun c hc z hz => List.mem_flatMap.2 ⟨c, hc, hz⟩
  have round : ∀ {u ch rs}, Shown.Lists limbs s u ch rs → (∀ c ∈ ch.prefixes, c.last ∈ A) → ∀ p ∈ ch.prefixes,
      S (ivFs limbs (wide s) u) ∧ (∀ z ∈ sponge (ivFs limbs (wide s) u) (flat p), I z) ∧
      List.ofFn (Built.value limbs p.last).1 = enter limbs (ivFs limbs (wide s) u) (flat p) := fun h m p hp => by
    obtain ⟨-, ⟨m₀, h0⟩, h3⟩ := unroll h
    exact ⟨⟨_, m _ h0, fun _ _ a => (nomatch a), rfl⟩, fun z hz => let ⟨q, hq, hz⟩ := (h3 p hp).2 z hz
      own _ (m q hq) z hz, (round_cv p).trans (h3 p hp).1⟩
  have ma := fun c hc => mem c (List.mem_append_left _ hc)
  have mb := fun c hc => mem c (List.mem_append_right _ hc)
  have tags : ∀ {u u'}, ivFs limbs (wide s) u = ivFs limbs (wide s) u' → u = u' := fun h =>
    add_right_cancel (congrArg (fun l : List K => l.getD 6 0) h)
  rcases kinds x hx with ⟨s₁, l₁, w₁, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases kinds y hy with ⟨s₂, l₂, w₂, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain rfl : l₁ = l₂ := Option.some.inj lab
    obtain ⟨b₁, o₁, e₁, d₁⟩ := hash_digest s₁ l₁ w₁
    obtain ⟨b₂, o₂, e₂, d₂⟩ := hash_digest s₂ l₁ w₂
    have dig : ∀ i : Fin 7, hashT limbs (wide s₁) l₁.2 l₁.1 w₁.1 i = hashT limbs (wide s₂) l₁.2 l₁.1 w₂.1 i := fun i =>
      (if_pos i.2).symm.trans ((congrFun (Sum.inl.inj key) i).trans (if_pos i.2))
    refine (back_buf (S := S) ⟨_, hx, fun _ _ a => (nomatch a), rfl⟩ ⟨_, hy, fun _ _ a => (nomatch a), rfl⟩
      (e₁ ▸ own _ hx) (e₂ ▸ own _ hy) ?_).resolve_right fun r => ne (hash_same r.1 (by rw [e₁, e₂, r.2]))
    rw [d₁, d₂]
    exact List.map_congr_left fun i hi => dig ⟨i, List.mem_range.1 hi⟩
  · cases q <;> cases lab
  · cases p <;> cases lab
  · have cvs : List.ofFn (Built.value limbs p.last).1 = List.ofFn (Built.value limbs q.last).1 := by
      cases p <;> cases q <;> exact congrArg _ (Sum.inr.inj key)
    have go : ∀ {u u' c c' r r'}, Shown.Lists limbs s u c r → Shown.Lists limbs s u' c' r' → (∀ z ∈ c.prefixes, z.last ∈ A) →
        (∀ z ∈ c'.prefixes, z.last ∈ A) → p ∈ c.prefixes → q ∈ c'.prefixes → Hit I S ∨ (u = u' ∧ flat p = flat q) :=
      fun h h' m m' hp hq => by
        obtain ⟨a1, a2, a3⟩ := round h m p hp
        obtain ⟨b1, b2, b3⟩ := round h' m' q hq
        exact (back a1 b1 _ _ a2 b2 (a3.symm.trans (cvs.trans b3))).imp_right fun r => ⟨tags r.1, r.2⟩
    rcases List.mem_append.1 hp with hp | hp <;> rcases List.mem_append.1 hq with hq | hq
    · exact (go ha ha ma ma hp hq).resolve_right fun r => ne (congrArg _
        (flat_inj a (fun c hc => solid c (List.mem_append_left _ hc)) p hp q hq r.2))
    · exact (go ha hb ma mb hp hq).resolve_right fun r => ht r.1
    · exact (go hb ha mb ma hp hq).resolve_right fun r => ht r.1.symm
    · exact (go hb hb mb mb hp hq).resolve_right fun r => ne (congrArg _
        (flat_inj b (fun c hc => solid c (List.mem_append_right _ hc)) p hp q hq r.2))

theorem linked {s tag ch rs} (h : Shown.Lists limbs s tag ch rs) {q k m} (hq : Chain.next q k m ∈ ch.prefixes) :
    q ∈ ch.prefixes ∧ (Built.value limbs q.last).1 = k := by
  induction h with
  | first m r e => cases List.mem_singleton.1 hq
  | @next ch older k' m' r h hk e ih =>
    have self : ch ∈ ch.prefixes := by cases ch <;> exact List.mem_cons_self
    rcases List.mem_cons.1 hq with e | hq
    · cases e
      exact ⟨List.mem_cons_of_mem _ self, List.ofFn_injective (by
        rw [round_cv, ((unroll h).2.2 _ self).1, (unroll h).1, hk])⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hq).1, (ih hq).2⟩

theorem Proof.roots : Roots := by
  refine ⟨fun s A ⟨_, _, _, _, _, _, ha, hb, ht, h1, h2⟩ ⟨x, y, u, u', ne, d1, d2, lab, key'⟩ => ?_,
    fun s A k m hm bad ⟨_, _, a, b, _, _, ha, hb, _, h1, h2⟩ => ?_,
    fun s s' A l w hm ne ⟨_, _, _, _, _, _, _, _, _, _, h2⟩ => ?_⟩
  · obtain ⟨a1, rfl⟩ := asked_some d1
    obtain ⟨a2, rfl⟩ := asked_some d2
    exact target_of ha hb ht (fun c hc => (h1 c hc).1) (fun c hc => (h1 c hc).2)
      (fun c hc => (h2 c hc).imp_left fun ⟨l, w, e, _⟩ => ⟨s, l, w, e⟩) a1 a2 ne lab key'
  · rcases h2 _ hm with ⟨_, _, e, -⟩ | ⟨p, hp, e⟩
    · cases e
    cases p with
    | first st => cases e
    | next q k' m' =>
      cases e
      have l : q ∈ a.prefixes ++ b.prefixes ∧ (Built.value limbs q.last).1 = k := (List.mem_append.1 hp).elim
        (fun h => (linked ha h).imp_left (List.mem_append_left _)) fun h => (linked hb h).imp_left (List.mem_append_right _)
      rcases bad with bad | bad
      · exact (h1 _ hp).1 bad
      · rcases bad _ (h1 q l.1).2 with ⟨_, _, _, e⟩ | e
        · cases q <;> cases e
        · exact e l.2
  · rcases h2 _ hm with ⟨_, _, e, -⟩ | ⟨p, -, e⟩
    · exact ne (Cell.hash.inj e).1
    · cases p <;> cases e

theorem rooted {F₀ file P sol b S} (H : Premises F₀ file P) (h : (form (fixed F₀ file P sol) b S).Held) (y)
    (hy' : Candidate.Passes y h) :
    Rooted (Built.saltOf y.sub.salt) (challenge F₀ file P sol h.table y.sub y.wit y.pair) := by
  obtain ⟨hP, hk, -⟩ := H
  obtain ⟨o, w, e⟩ := y
  obtain ⟨⟨_, htaken⟩, hrel, hmem⟩ := hy'
  dsimp only at htaken hrel hmem
  have hl := htaken.1
  have hfit : S.fits h.salt (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hrel; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) h.table) w := by
    have := hrel; simp only [form, if_pos hfit] at this; exact this
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨-, hlt, -⟩ := leaf_spec _ h.table o hl hr hp
  obtain ⟨p, hn, -, -, hy, -, hu, hcall, -, -, -, ⟨l, hl', -, -, ⟨la, -⟩, lb, ag⟩, solid⟩ := native_spec hP hk hl hr hlt
  have ok := (systems_ok (names F₀) file P hP hk).1
  have hys : p.y ∈ pinnedSystems F₀ file := List.mem_filterMap.2 ⟨_, KeyTable.mem_bytes hr.2.2.1.1, hy⟩
  obtain ⟨-, -, t1, t2, -⟩ := (ok.systems _ hys).2.2.2.1
  have unit : Shown.unit p.u = limbs := by rw [hu]; rfl
  rw [unit, hcall] at la lb
  have hall : challenge F₀ file P sol h.table o w (key o.list j, m) =
      calls F₀ file P sol h.table o.list o.salt (End.playCells p.toPlay) :=
    congrArg (fun r : Option (Iop.Mod.Fidelity.Play Pinned.Rest) => calls F₀ file P sol h.table o.list o.salt
      (r.elim [] fun p => End.playCells p.toPlay)) hn
  change Rooted (Built.saltOf o.salt) (challenge F₀ file P sol h.table o w (key o.list j, m))
  rw [hall]
  refine ⟨_, _, _, _, _, _, la, lb, fun a => t2 (word_injOn (show _ < 2 ^ 64 by omega)
    (show _ < 2 ^ 64 by norm_num) a), fun c hc => ⟨solid c hc, let ⟨_, hv, _⟩ := ag c hc; (asked_some hv).1⟩,
    fun c hc => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hc) with hc | hc
  · left
    simp only [End.regCells, treeCells, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨t, -, hc⟩ | ⟨_, -, _, -, rfl⟩
    · generalize (End.regCall limbs _ _ _ _).com t = z at hc
      cases z with
      | none => cases hc
      | some z =>
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨_, _, rfl, .head _⟩
        · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
          exact ⟨_, _, rfl, .tail _ (.head _)⟩
    · exact ⟨_, _, rfl, .head _⟩
  · rw [End.playCells, Option.mem_def.1 hl', Option.elim_some] at hc
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap, hcall] at hc
    rcases hc with (⟨_, -, rfl⟩ | ⟨q, hq, rfl⟩) | (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩
    all_goals first
      | exact .inl ⟨_, _, rfl, .head _⟩ | exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩ | exact .inr ⟨q, List.mem_append.2 hq, rfl⟩

theorem Proof.realTarget : RealTarget := fun F₀ file P sol b S H h y hy hc =>
  roots.1 _ _ (rooted H h y hy) ((clash_iff _).2 (by simpa only [Layers.Collides, layers] using hc))

theorem Proof.chained : Chained := fun _ _ _ _ _ _ H h y hy => rooted H h y hy

end Aggregate.Built
