import Aggregate.Built.Proof.Target
import Aggregate.Unregistered.Proof.Circuit
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Built.Any Aggregate.Iop.Fidelity.Shown.Any Aggregate.Iop.Fields

/-! # A collision among the challenger's calls is a collision on the permutation -/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Form
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Transcript (enter capOut bufOut ivFs cv hashT)
open Aggregate.Iop.Fidelity.Shown (wide fill)
open Aggregate.Iop.Fidelity.Shown.Any
open Aggregate.Iop.Fidelity.Built.Any
open Aggregate.Iop.Fidelity.Pinned.Any (doms system bytes Passed address clearAddr Rest pinned_ok hosts has_of)
open Aggregate.Iop.Mod.Compiled (kindOf)
open Aggregate.Iop.Fields (K)
open Aggregate.Iop.WalkGame (lastMsg)

open Aggregate.Built (wd_eq In sponge back back_buf enter_append sponge_append cuts chain_cuts cuts_inj cuts_first wide_inj)
open Aggregate.Iop.Fidelity.Built (ofFn_getDP enter_length iv_length)

theorem unit_eq : Shown.unit limbs.U = limbs := rfl
attribute [local irreducible] limbs capOut bufOut call Fields.word System.whole

/-! ## Hash inputs -/

/-- The words that a hash cell absorbs. -/
def absorbed (l : sorts.Lab) (w : sorts.Ws) : List K :=
  if counted l.2.val then Fields.word w.2.1.1.length :: w.2.1.1 else w.2.1.1

theorem hash_digest (l : sorts.Lab) (w : sorts.Ws) : ∃ b o, blocks (.hash () l w) = b :: o ∧
    bufOut limbs b (enter limbs (opening (.hash () l w)) o) = (List.range 7).map (hashA limbs w.1 l.2 l.1 w.2.1.1) := by
  obtain ⟨b, o, e, h⟩ := chain_cuts (((absorbed l w).length - 1) / 16) (absorbed l w) (opening (.hash () l w))
  refine ⟨b, o, e, ?_⟩
  unfold bufOut
  refine List.map_congr_left fun i _ => ?_
  rw [← h]
  unfold hashA
  by_cases c2 : l.2.val = 0x2a
  · rw [if_pos c2]
    have ca : absorbed l w = Fields.word w.2.1.1.length :: w.2.1.1 := if_pos (.inr c2)
    rw [ca, List.length_cons, Nat.add_sub_cancel, wd_eq]
    refine congrFun (chain_congr _ _ _ _ fun k hk => ?_) _
    interval_cases k <;> simp [opening, counted, c2, Shown.wide]
  · rw [if_neg c2, hashT, wd_eq]
    by_cases c9 : l.2.val = 0x29
    · have ca : absorbed l w = Fields.word w.2.1.1.length :: w.2.1.1 := if_pos (.inl c9)
      rw [if_pos c9, ca]
      refine congrFun (chain_congr _ _ _ _ fun k hk => ?_) _
      interval_cases k <;> simp [opening, counted, c9]
    · have ca : absorbed l w = w.2.1.1 := if_neg (by unfold counted; omega)
      rw [if_neg c9, ca]
      refine congrFun (chain_congr _ _ _ _ fun k hk => ?_) _
      interval_cases k <;> simp [opening, counted, c9, c2]

theorem blocks_hash (l : sorts.Lab) (w : sorts.Ws) : blocks (.hash () l w) = cuts (((absorbed l w).length - 1) / 16) (absorbed l w) := rfl

theorem hash_same {l w w'} (hw : w.2.2.1 = []) (hw' : w'.2.2.1 = []) (h1 : opening (.hash () l w) = opening (.hash () l w'))
    (h2 : blocks (.hash () l w) = blocks (.hash () l w')) : (Cell.hash () l w : Input) = .hash () l w' := by
  have at' := fun i => congrArg (fun x : List K => x.getD i 0) h1
  have hs : w.1 = w'.1 := wide_inj fun i hi => by
    interval_cases i
    exacts [at' 0, at' 1, at' 2, at' 3, at' 4, at' 5, at' 7]
  have a := w.2.1.2
  have a' := w'.2.1.2
  have len : w.2.1.1.length = w'.2.1.1.length := by
    by_cases r : counted l.2.val
    · rw [blocks_hash, blocks_hash] at h2
      have e1 : absorbed l w = Fields.word w.2.1.1.length :: w.2.1.1 := if_pos r
      have e2 : absorbed l w' = Fields.word w'.2.1.1.length :: w'.2.1.1 := if_pos r
      rw [e1, e2] at h2
      have := (cuts_first _ _ _).symm.trans ((congrArg (fun x => (x.getLastD []).getD 0 0) h2).trans (cuts_first _ _ _))
      exact word_injOn (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by omega) this
    · have : l.1 + Fields.word (l.2.val * 2 ^ 16 + (if counted l.2.val then 0 else w.2.1.1.length) * 2 ^ 40) =
          l.1 + Fields.word (l.2.val * 2 ^ 16 + (if counted l.2.val then 0 else w'.2.1.1.length) * 2 ^ 40) := at' 6
      rw [if_neg r, if_neg r] at this
      have d := l.2.2
      have := word_injOn (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by omega) (add_left_cancel this)
      omega
  have : absorbed l w = absorbed l w' := by
    have L : (absorbed l w).length = (absorbed l w').length := by unfold absorbed; split_ifs <;> simp [len]
    refine cuts_inj (((absorbed l w).length - 1) / 16) L (by omega) ?_
    rw [blocks_hash, blocks_hash, L] at h2
    rw [← L] at h2
    exact h2
  have ww : w.2.1.1 = w'.2.1.1 := by
    unfold absorbed at this
    split_ifs at this
    · exact (List.cons.inj this).2
    · exact this
  obtain ⟨s, ⟨x, hx⟩, ⟨e, he⟩⟩ := w
  obtain ⟨s', ⟨x', hx'⟩, ⟨e', he'⟩⟩ := w'
  dsimp only at hs ww hw hw'
  subst hs ww hw hw'
  rfl

/-! ## Rounds -/

/-- All blocks of a chain, the last one first. -/
def flat : Chain sorts → List (List K)
  | .first st => st.msg.2.1
  | .next ch _ m => m.2.1 ++ flat ch

theorem unroll {s tag ch rs} (h : Shown.Any.Lists limbs s tag ch rs) :
    enter limbs (ivFs limbs (wide s) tag) (flat ch) = cv limbs (ivFs limbs (wide s) tag) rs ∧
    (∃ m, Chain.first (T := sorts) ⟨(), tag, s, m⟩ ∈ ch.prefixes) ∧ ∀ p ∈ ch.prefixes,
      enter limbs (opening p.last) (blocks p.last) = enter limbs (ivFs limbs (wide s) tag) (flat p) ∧
      ∀ x ∈ sponge (ivFs limbs (wide s) tag) (flat p), ∃ q ∈ ch.prefixes, x ∈ sponge (opening q.last) (blocks q.last) := by
  induction h with
  | first m r e =>
    refine ⟨by rw [flat]; show enter limbs _ m.1 = _; rw [e, (Shown.enter_fill _ _).1]; rfl, ⟨m, List.mem_cons_self⟩, ?_⟩
    intro p hp
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨rfl, fun x hx => ⟨_, List.mem_cons_self, hx⟩⟩
  | @next ch older k m r _ hk e ih =>
    obtain ⟨i1, ⟨m₀, i2⟩, i3⟩ := ih
    have self : ch ∈ ch.prefixes := by cases ch <;> exact List.mem_cons_self
    refine ⟨by rw [flat, enter_append, i1]; show enter limbs _ m.1 = _; rw [e, (Shown.enter_fill _ _).1]; rfl,
      ⟨m₀, List.mem_cons_of_mem _ i2⟩, ?_⟩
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
theorem flat_inj : ∀ (ch : Chain sorts), (∀ c ∈ ch.prefixes, (lastMsg c).2.1 ≠ []) →
    ∀ p ∈ ch.prefixes, ∀ q ∈ ch.prefixes, flat p = flat q → p = q
  | .first _, _, p, hp, q, hq, _ => by rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]
  | .next ch k m, h, p, hp, q, hq, e => by
    have pos : 0 < m.2.1.length := List.length_pos_iff.2 (h _ List.mem_cons_self)
    have lt : ∀ r ∈ ch.prefixes, flat r ≠ flat (.next ch k m) := fun r hr e => by
      have a := flat_le ch r hr
      have b := congrArg List.length e
      simp only [flat, List.length_append] at b; omega
    rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · exact (lt q hq e.symm).elim
    · exact (lt p hp e).elim
    · exact flat_inj ch (fun c hc => h c (List.mem_cons_of_mem _ hc)) p hp q hq e

theorem round_cv (p : Chain sorts) : List.ofFn (Built.Any.value limbs p.last).1 = enter limbs (opening p.last) (blocks p.last) := by
  cases p <;> exact ofFn_getDP (enter_length (by first | exact iv_length _ _ | simp) _)

theorem lists_solid {s tag ch rs} (h : Shown.Any.Lists limbs s tag ch rs) (hr : ∀ r ∈ rs, r ≠ []) :
    ∀ c ∈ ch.prefixes, (lastMsg c).2.1 ≠ [] := by
  induction h with
  | first m r e => simpa [Chain.prefixes, lastMsg, e] using hr
  | next k m r _ _ e ih =>
    rw [List.forall_mem_cons] at hr
    exact List.forall_mem_cons.2 ⟨by simpa [lastMsg, e] using hr.1, ih hr.2⟩

/-- Hash inputs and the rounds of two chains under different tags. -/
theorem target_of {A : List Input} {s s' t t' a b ra rb} (ha : Shown.Any.Lists limbs s t a ra) (hb : Shown.Any.Lists limbs s' t' b rb)
    (ht : t ≠ t') (solid : ∀ c ∈ a.prefixes ++ b.prefixes, (lastMsg c).2.1 ≠ [])
    (mem : ∀ c ∈ a.prefixes ++ b.prefixes, c.last ∈ A)
    (kinds : ∀ c ∈ A, (∃ l w, c = .hash () l w ∧ w.2.2.1 = []) ∨ ∃ p ∈ a.prefixes ++ b.prefixes, c = p.last)
    {x y} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (lab : (base doms).system.label x = (base doms).system.label y)
    (key : (base doms).system.key x (Built.Any.value limbs x) = (base doms).system.key y (Built.Any.value limbs y)) :
    Target A := by
  let I (z : In) := z ∈ A.flatMap fun c => sponge (opening c) (blocks c)
  let S (v : List K) := ∃ c ∈ A, (∀ k m, c ≠ .step k m) ∧ v = opening c
  change Built.Hit I S
  have own : ∀ c ∈ A, ∀ z ∈ sponge (opening c) (blocks c), I z := fun c hc z hz => List.mem_flatMap.2 ⟨c, hc, hz⟩
  have round : ∀ {σ u ch rs}, Shown.Any.Lists limbs σ u ch rs → (∀ c ∈ ch.prefixes, c.last ∈ A) → ∀ p ∈ ch.prefixes,
      S (ivFs limbs (wide σ) u) ∧ (∀ z ∈ sponge (ivFs limbs (wide σ) u) (flat p), I z) ∧
      List.ofFn (Built.Any.value limbs p.last).1 = enter limbs (ivFs limbs (wide σ) u) (flat p) := fun h m p hp => by
    obtain ⟨-, ⟨m₀, h0⟩, h3⟩ := unroll h
    exact ⟨⟨_, m _ h0, fun _ _ a => (nomatch a), rfl⟩, fun z hz => let ⟨q, hq, hz⟩ := (h3 p hp).2 z hz
      own _ (m q hq) z hz, (round_cv p).trans (h3 p hp).1⟩
  have ma := fun c hc => mem c (List.mem_append_left _ hc)
  have mb := fun c hc => mem c (List.mem_append_right _ hc)
  have tags : ∀ {σ σ' u u'}, ivFs limbs (wide σ) u = ivFs limbs (wide σ') u' → u = u' := fun h =>
    add_right_cancel (congrArg (fun l : List K => l.getD 6 0) h)
  rcases kinds x hx with ⟨l₁, w₁, rfl, e₁'⟩ | ⟨p, hp, rfl⟩ <;> rcases kinds y hy with ⟨l₂, w₂, rfl, e₂'⟩ | ⟨q, hq, rfl⟩
  · obtain rfl : l₁ = l₂ := Option.some.inj lab
    obtain ⟨b₁, o₁, e₁, d₁⟩ := hash_digest l₁ w₁
    obtain ⟨b₂, o₂, e₂, d₂⟩ := hash_digest l₁ w₂
    have dig : ∀ i : Fin 7, hashA limbs w₁.1 l₁.2 l₁.1 w₁.2.1.1 i = hashA limbs w₂.1 l₁.2 l₁.1 w₂.2.1.1 i := fun i =>
      (if_pos i.2).symm.trans ((congrFun (Sum.inl.inj key) i).trans (if_pos i.2))
    refine (back_buf (S := S) ⟨_, hx, fun _ _ a => (nomatch a), rfl⟩ ⟨_, hy, fun _ _ a => (nomatch a), rfl⟩
      (e₁ ▸ own _ hx) (e₂ ▸ own _ hy) ?_).resolve_right fun r => ne (hash_same e₁' e₂' r.1 (by rw [e₁, e₂, r.2]))
    rw [d₁, d₂]
    exact List.map_congr_left fun i hi => dig ⟨i, List.mem_range.1 hi⟩
  · cases q <;> cases lab
  · cases p <;> cases lab
  · have cvs : List.ofFn (Built.Any.value limbs p.last).1 = List.ofFn (Built.Any.value limbs q.last).1 := by
      cases p <;> cases q <;> exact congrArg _ (Sum.inr.inj key)
    have go : ∀ {σ σ' u u' c c' r r'}, Shown.Any.Lists limbs σ u c r → Shown.Any.Lists limbs σ' u' c' r' → (∀ z ∈ c.prefixes, z.last ∈ A) →
        (∀ z ∈ c'.prefixes, z.last ∈ A) → p ∈ c.prefixes → q ∈ c'.prefixes → Built.Hit I S ∨ (u = u' ∧ flat p = flat q) :=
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

theorem plain_cells {β} {p : Play β} {s L} (h : p.list p.c = entriesOf limbs s L) : ∀ c ∈ playCells p,
    (∃ l w, c = .hash () l w ∧ w.2.2.1 = []) ∨ ∃ q ∈ p.inner.prefixes ++ p.fold.prefixes, c = q.last := by
  have entry : ∀ x ∈ entriesOf limbs s L, x.1.2.2.1 = [] ∧ x.2.1 = s := fun x hx => by
    obtain ⟨e, -, hx⟩ := List.mem_filterMap.1 hx
    split_ifs at hx
    obtain rfl := Option.some.inj hx
    exact ⟨rfl, rfl⟩
  intro c hc
  rw [playCells, h] at hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · refine .inl ⟨_, _, rfl, if_pos fun t ht => ?_⟩
        have all : ∀ t ∈ (entriesOf limbs s L).map Prod.snd, t.1 = s := fun t ht => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht; exact (entry x hx).2
        generalize (entriesOf limbs s L).map Prod.snd = ρ at ht all
        cases ρ with
        | nil => cases ht
        | cons a ρ => exact (all t ht).trans (all a List.mem_cons_self).symm
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
        exact .inl ⟨_, _, rfl, (entry x hx).1⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
      exact .inr ⟨q, List.mem_append_right _ hq, rfl⟩
  · generalize (p.y.whole p.ts).1.1[p.c]? = r at hc
    rcases r with _ | l
    · cases hc
    · simp only [Option.elim_some, List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap] at hc
      rcases hc with rfl | ⟨q, hq, rfl⟩ | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩
      · exact .inl ⟨_, _, rfl, rfl⟩
      · exact .inr ⟨q, List.mem_append_left _ hq, rfl⟩
      · exact .inl ⟨_, _, rfl, rfl⟩
      · exact .inl ⟨_, _, rfl, rfl⟩

theorem plain_table {ts a b n} : ∀ c ∈ tableCells limbs ts a b n, ∃ l w, c = .hash () l w ∧ w.2.2.1 = [] := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨_, _, rfl, rfl⟩
  · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨_, _, rfl, rfl⟩

theorem Proof.roots : Roots := by
  refine ⟨fun s s' z A ⟨_, _, _, _, _, _, ha, hb, ht, h1, h2⟩ ⟨x, y, u, u', ne, d1, d2, lab, key'⟩ => ?_,
    fun s s' z A l w hm n1 n2 ⟨_, _, _, _, _, _, _, _, _, _, h2⟩ => ?_⟩
  · obtain ⟨a1, rfl⟩ := asked_some d1
    obtain ⟨a2, rfl⟩ := asked_some d2
    exact target_of ha hb ht (fun c hc => (h1 c hc).1) (fun c hc => (h1 c hc).2)
      (fun c hc => (h2 c hc).imp_left fun ⟨l, w, e, a, _⟩ => ⟨l, w, e, a⟩) a1 a2 ne lab key'
  · rcases h2 _ hm with ⟨_, _, e, -, a⟩ | ⟨p, -, e⟩
    · obtain ⟨-, -, rfl⟩ := Cell.hash.inj e
      exact a.elim n1 n2
    · cases p <;> cases e

theorem cell_plain {s tag dom w l x} (hd : dom < 2 ^ 24) (h : (.hash () l x : Input) = cell s tag dom w) :
    x.2.2.1 = [] ∧ x.1 = s ∧ l.2.val = dom := by
  obtain ⟨-, rfl, rfl⟩ := Cell.hash.inj h
  exact ⟨rfl, rfl, Nat.mod_eq_of_lt hd⟩

theorem last_ne (q : Chain sorts) (l x) : (.hash () l x : Input) ≠ q.last := by cases q <;> exact fun h => nomatch h

theorem Proof.plain : Plain := by
  intro ts key file P T o w e l x he hx
  have reg (n) : let a := PinsTie.Any.regLeaf n; let b := PinsTie.Any.regNode n
      (a < 2 ^ 24 ∧ a ∉ [1, 2, 0x2a, 0x2b]) ∧ b < 2 ^ 24 ∧ b ∉ [1, 2, 0x2a, 0x2b] := by
    simp only [PinsTie.Any.regLeaf, PinsTie.Any.regNode, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have one {s tag dom v} (hd : dom < 2 ^ 24) (h : (.hash () l x : Input) = cell s tag dom v)
      (hs : s = if dom ∈ [1, 2, 0x2a, 0x2b] then saltIn (salted (o.salt (o.leaf e))) else Shown.Any.saltOf ts) :
      x.2.2.1 = [] ∧ x.1 = if l.2.val ∈ [1, 2, 0x2a, 0x2b] then saltIn (salted (o.salt (o.leaf e)))
        else Shown.Any.saltOf ts := by
    obtain ⟨a, b, c⟩ := cell_plain hd h
    exact ⟨a, by rw [b, c, hs]⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hx) with hc | hc
  · rcases List.mem_cons.1 hc with h | hc
    · exact one (by norm_num) h (if_neg (by decide)).symm
    · obtain ⟨rest, -, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨_, -, h⟩ := List.mem_map.1 hc
      refine one (dom_lt _ _) h.symm (if_neg ?_).symm
      unfold Tree.dom
      split_ifs
      exacts [(reg _).1.2, (reg _).2.2]
  · unfold innerProof native at hc
    rcases hy : system (names key) file o.cls.val with _ | y
    · rw [hy] at hc; cases hc
    simp only [hy, Option.map_some, Option.elim_some] at hc
    obtain ⟨r, hk⟩ : ∃ r : PinsTie.Any.Row, y.kind = Pinned.Any.kind r := by
      simp only [system, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
      obtain ⟨_, -, r, -, _, -, _, -, rfl⟩ := hy
      exact ⟨r, rfl⟩
    obtain ⟨⟨e1, -, -, -, e5, e6, e7, -⟩, -⟩ := play_fields (ts := ts) y 0 0 0 0 ((o.list (o.leaf e)).map record)
      (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id)) (fun v => w (address P o.cls v)) (o.leaf e)
    generalize Built.Any.play ts y 0 0 _ _ _ _ _ = p at *
    generalize saltIn (salted (o.salt (o.leaf e))) = s at *
    have entry : ∀ z ∈ entriesOf limbs s ((o.list (o.leaf e)).map record), (∃ v, z.1 = Shown.Any.salted s v) ∧
        z.2.1 = s := fun z hz => by
      obtain ⟨_, -, hz⟩ := List.mem_filterMap.1 hz
      split_ifs at hz
      obtain rfl := Option.some.inj hz
      exact ⟨⟨_, rfl⟩, rfl⟩
    have hρ : (entriesOf limbs s ((o.list (o.leaf e)).map record)).map Prod.snd ≠ [] := fun h => he (by
      have := congrArg List.length h
      rw [List.length_map, entries_length (fun z hz => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; exact Fips204.h_length _ _), List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this)
    rw [playCells, e6, e7, e1, hk] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_cons.1 hc with h | hc
        · obtain ⟨-, rfl, rfl⟩ := Cell.hash.inj h
          have all : ∀ t ∈ (entriesOf limbs s ((o.list (o.leaf e)).map record)).map Prod.snd, t.1 = s := fun t ht => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht; exact (entry z hz).2
          generalize (entriesOf limbs s ((o.list (o.leaf e)).map record)).map Prod.snd = ρ at all hρ
          rcases ρ with _ | ⟨a, ρ⟩
          · exact (hρ rfl).elim
          · exact ⟨if_pos fun t ht => (all t ht).trans (all a List.mem_cons_self).symm,
              (all a List.mem_cons_self).trans (if_pos (by decide +kernel)).symm⟩
        · obtain ⟨z, hz, h⟩ := List.mem_map.1 hc
          obtain ⟨v, hv⟩ := (entry z hz).1
          rw [hv] at h
          exact one (tag := 1) (dom := 0x2b) (by norm_num) h.symm (if_pos (by decide)).symm
      · obtain ⟨q, -, h⟩ := List.mem_map.1 hc
        exact (last_ne q _ _ h.symm).elim
    · generalize (y.whole p.ts).1.1[p.c]? = z at hc
      rcases z with _ | z
      · cases hc
      simp only [Option.elim_some, List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap, e5] at hc
      have dom (t : ℕ) : let d := (Pinned.Any.kind r).cls.doms t; ∀ a ∈ [d.1, d.2], a < 2 ^ 24 ∧
          (if t = 0 then Shown.Any.saltOf ts else s) = if a ∈ [1, 2, 0x2a, 0x2b] then s else Shown.Any.saltOf ts := by
        by_cases t0 : t = 0
        · simp only [Ran.Any.Class.doms, if_pos t0, List.forall_mem_cons]
          exact ⟨⟨(reg _).1.1, (if_neg (reg _).1.2).symm⟩, ⟨(reg _).2.1, (if_neg (reg _).2.2).symm⟩, by simp⟩
        · simp only [Ran.Any.Class.doms, if_neg t0, List.forall_mem_cons]
          exact ⟨⟨show 1 < _ by norm_num, (if_pos (show 1 ∈ _ by decide)).symm⟩,
            ⟨show 2 < _ by norm_num, (if_pos (show 2 ∈ _ by decide)).symm⟩, by simp⟩
      rcases hc with h | ⟨q, -, h⟩ | ⟨u, -, h | ⟨_, -, h⟩⟩
      · exact one (by norm_num) h (if_neg (by decide)).symm
      · exact (last_ne q _ _ h.symm).elim
      · exact one (dom u.tree _ (by simp)).1 h (dom u.tree _ (by simp)).2
      · exact one (dom u.tree _ (by simp)).1 h.symm (dom u.tree _ (by simp)).2

theorem rooted {ts key file P b S} (H : Premises ts key file P) (h : (form (fixed ts key file P) b S).Held) (z)
    (hz : Form.Candidate.Passes z h) : let o : Sub := z.sub
    Rooted (saltIn (salted (o.salt (o.leaf z.pair)))) (saltIn (salted o.id)) (Shown.Any.saltOf ts)
      (challenge ts key file P h.table o z.wit z.pair) := by
  obtain ⟨o, w, e⟩ := z
  obtain ⟨⟨_, _, ho⟩, hrel, hmem⟩ := hz
  change Sub at o
  change Common.Bytes × Common.Bytes at e
  dsimp only at ho hrel hmem
  obtain ⟨-, kd, hkd, hw⟩ := witness_of hrel
  have hc := (leaf_spec ho hmem).1
  have filled : o.list (o.leaf e) ≠ [] := List.ne_nil_of_mem (leaf_spec ho hmem).2
  have ok := (pinned_ok ts _ file P H.2.1 H.2.2.2).1
  have hb := (byte_facts o.cls ho.2.2.2.1).1
  obtain ⟨y, hy, nat⟩ := native_spec H h.table ho hkd hw hc
  have hy := Option.mem_def.1 hy
  obtain ⟨y₀, x₀, pin, L₀, has⟩ := has_of (names key) H.2.1 hb
  obtain ⟨⟨e1, e2, -, -, e5, e6, e7, -⟩, -, -, -, q4⟩ := play_fields (ts := ts) y (upperAt h.table) (lowerAt h.table) 0 0
    ((o.list (o.leaf e)).map record) (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id))
    (fun v => w (address P o.cls v)) (o.leaf e)
  have nat := nat _ rfl _ rfl
  have e8 : (Built.Any.play ts y (upperAt h.table) (lowerAt h.table) ((o.list (o.leaf e)).map record)
      (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id)) (fun v => w (address P o.cls v))
      (o.leaf e)).foldSalt = saltIn (salted o.id) := rfl
  have hr : native ts key file P 0 0 o w (o.leaf e) = some (Built.Any.play ts y 0 0 ((o.list (o.leaf e)).map record)
      (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id)) (fun v => w (address P o.cls v)) (o.leaf e)) := by
    unfold native; rw [hy]; rfl
  generalize Built.Any.play ts y (upperAt h.table) (lowerAt h.table) _ _ _ _ _ = p at *
  generalize Built.Any.play ts y 0 0 _ _ _ _ _ = r at *
  obtain ⟨-, hR, -, ⟨l, hl, -, ⟨la, aa, -⟩, lb, ab⟩, -⟩ := nat
  have short : Short p l := short_of has (e5 ▸ H.2.2.1 _ hb) (e1.trans (Option.some.inj (hy.symm.trans has.system))) hl
  have sa := short.log.1
  have sb := short.fold.1
  rw [e2, unit_eq] at la lb aa ab sa sb
  obtain ⟨-, -, t1, t2, -⟩ := (ok.systems _ hR.system.1).2.2.2.1
  have hall : challenge ts key file P h.table o w e = calls ts h.table (slots o.cls) (playCells p) := by
    unfold challenge innerProof
    simp only [hr, Option.elim_some, q4]
  change Rooted (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id)) (Shown.Any.saltOf ts)
    (challenge ts key file P h.table o w e)
  have salts := fun l x => Proof.plain ts key file P h.table o w e l x filled
  rw [hall] at salts ⊢
  refine ⟨_, _, _, _, _, _, e7 ▸ la, e8 ▸ lb, fun a => t2 (word_injOn (show _ < 2 ^ 64 by omega)
    (show _ < 2 ^ 64 by norm_num) a), fun c hc => ⟨(List.mem_append.1 hc).elim (lists_solid la sa c) (lists_solid lb sb c),
      let ⟨_, hv, _⟩ := (List.mem_append.1 hc).elim (aa c) (ab c); (asked_some hv).1⟩, fun c hc => ?_⟩
  refine ((List.mem_append.1 (List.mem_of_mem_take hc)).elim (fun hc => .inl (plain_table c hc)) (plain_cells e6 c)).imp_left
    fun ⟨l, x, e, a⟩ => ⟨l, x, e, a, ?_⟩
  rw [(salts l x (e ▸ hc)).2]
  split_ifs <;> simp

theorem Proof.realTarget : RealTarget := fun ts key file P b S H h y hy hc =>
  roots.1 _ _ _ _ (rooted H h y hy) ((clash_iff _).2 (by simpa only [Form.Layers.Collides, layers] using hc))

theorem Proof.chained : Chained := fun _ _ _ _ _ _ H h y hy => rooted H h y hy

end Aggregate.Unregistered
