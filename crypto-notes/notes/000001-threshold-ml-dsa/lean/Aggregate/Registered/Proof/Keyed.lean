import Aggregate.Outer.Proof.Compile
import Aggregate.Registered.Statement.Keyed

/-! # Compilation with two keys: the proof -/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop Aggregate.Iop.Chains Aggregate.Iop.Compile Function
open Compressed (DB)
variable {T : Sorts} (G : Game T)

/-- The key of a label. -/
def keyOf (k n : T.CV) : Label → Option (T.CV ⊕ T.CV)
  | .keys => none
  | .pos p => some (if p.tree = 0 then .inr n else .inl k)
  | .round _ _ => some (.inl k)
theorem twoKeys_eq (k n : T.CV) (c : Cell T) : twoKeys k n c = (keyOf k n c.label, c) := by cases c <;> rfl
/-- The key of the labels that a cell points to. -/
def toward : Option (T.CV ⊕ T.CV) × Cell T → Label → Option (T.CV ⊕ T.CV)
  | (some (.inl k), .round c _ _ m) => keyOf k ((G.V c).kd m)
  | (a, _) => fun _ => a
/-- All copies as one family of chains. -/
def both : SysFR (Option (T.CV ⊕ T.CV) × Cell T) T.Val where
  Label := Option (T.CV ⊕ T.CV) × Label
  Key := G.system.Key
  Ch := T.CV × Chain T
  label c := (c.1, c.2.label)
  key c := G.key c.2
  lkind p := G.system.lkind p.2
  field c p := if p.1 = toward G c p.2 then G.field c.2 p.2 else none
  last ch := (some (.inl ch.1), ch.2.last)
  rd D ch := let φ := twoKeys ch.1 ((G.V ch.2.cls).kd ch.2.start.msg); φ '' G.system.rd (D ∘ φ) ch.2
  bad D ch := G.bad (D ∘ twoKeys ch.1 ((G.V ch.2.cls).kd ch.2.start.msg)) ch.2

variable {G} {k n : T.CV} {D : DB (Option (T.CV ⊕ T.CV) × Cell T) T.Val}
theorem two_inj : Injective (twoKeys k n) := fun a b h => by
  rw [twoKeys_eq, twoKeys_eq] at h; exact congrArg Prod.snd h
theorem two_last (ch : Chain T) : twoKeys k n ch.last = (some (.inl k), ch.last) := by cases ch <;> rfl
theorem two_put (c u) : D.put (twoKeys k n c) u ∘ twoKeys k n = DB.put (D ∘ twoKeys k n) c u := funext fun x => by
  simp only [comp, DB.put, update_apply, two_inj.eq_iff]
theorem two_drop (c) : D.drop (twoKeys k n c) ∘ twoKeys k n = DB.drop (D ∘ twoKeys k n) c := funext fun x => by
  simp only [comp, DB.drop, update_apply, two_inj.eq_iff]
theorem two_other {j} (h : ∀ c, twoKeys k n c ≠ j) : D.drop j ∘ twoKeys k n = D ∘ twoKeys k n := funext fun x => by
  simp only [comp, DB.drop, update_apply, h x, if_false]
theorem st_both (h : G.system.sys.ST (D ∘ twoKeys k n)) : (both G).sys.ST D := by
  obtain ⟨c, c', u, u', h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, u, u', fun e => h1 (two_inj e), h2, h3, ?_, ?_⟩ <;> rw [twoKeys_eq, twoKeys_eq]
  · exact Prod.ext (congrArg (keyOf k n) h4) h4
  · exact h5
theorem linked_two {n' : T.CV} : ∀ {ch : Chain T}, G.Linked (D ∘ twoKeys k n) ch → G.Linked (D ∘ twoKeys k n') ch
  | .first _ _, _ => trivial
  | .next ch _ _ _, ⟨h1, h2, u, h3, h4⟩ => ⟨linked_two h1, h2, u, by rw [comp, two_last] at h3 ⊢; exact h3, h4⟩
theorem first_cell {E : DB (Cell T) T.Val} {c v m} : ∀ {ch : Chain T}, G.Linked E ch → Cell.round c 0 v m ∈ ch.cells →
    c = ch.cls ∧ m = ch.start.msg
  | .first _ _, _, h => by obtain ⟨rfl, -, -, rfl⟩ := Cell.round.inj (List.mem_singleton.1 h); exact ⟨rfl, rfl⟩
  | .next ch _ _ _, ⟨h1, h2, _⟩, h => by
    rcases List.mem_cons.1 h with e | e
    · obtain ⟨-, rfl, -⟩ := Cell.round.inj e; simp at h2
    · exact first_cell (ch := ch) h1 e
theorem cells_round : ∀ {ch : Chain T} {c}, c ∈ ch.cells → ∃ b i v m, c = .round b i v m
  | .first _ _, _, h => ⟨_, _, _, _, List.mem_singleton.1 h⟩
  | .next ch _ _ _, _, h => (List.mem_cons.1 h).elim (fun e => ⟨_, _, _, _, e⟩) (cells_round (ch := ch))

theorem meets_both [Fintype T.Val] [Fintype T.Y] {N : NumsFR} (hR : Rules G N) (hN : N.Ok)
    (h0 : ∀ b, ∀ i ∈ (G.V b).commits 0, i = 0) : MeetsFR (both G) N := by
  have hM := (root_step T G N hR hN).1
  refine ⟨fun j k => hM.keys j.2 k, fun c => ?_, fun c => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have sub (P : LKind → Prop) : {p | (both G).field c p ≠ none ∧ P ((both G).lkind p)} ⊆
        (fun p => (toward G c p, p)) '' {p | G.system.field c.2 p ≠ none ∧ P (G.system.lkind p)} := by
      rintro ⟨a, p⟩ ⟨h1, h2⟩
      by_cases ha : a = toward G c p
      · exact ⟨p, ⟨fun e => h1 ((if_pos ha).trans e), h2⟩, by rw [ha]⟩
      · exact absurd (if_neg ha) h1
    exact ⟨((Set.encard_le_encard (sub (· = .digest))).trans (Set.encard_image_le _ _)).trans (hM.fields c.2).1,
      ((Set.encard_le_encard (sub (· ≠ .digest))).trans (Set.encard_image_le _ _)).trans (hM.fields c.2).2⟩
  · exact ite_eq_right_iff.2 fun _ => hM.own c.2
  · rintro D ⟨k, ch⟩ hb
    obtain ⟨h1, h2, h3⟩ := hM.inside _ ch hb
    exact ⟨⟨_, h1, two_last ch⟩, h2, by rintro _ ⟨c, hc, rfl⟩; exact h3 c hc⟩
  · rintro D ⟨k, ch⟩ j hst hj
    by_cases h : ∃ c, twoKeys k ((G.V ch.cls).kd ch.start.msg) c = j
    · obtain ⟨c, rfl⟩ := h
      obtain ⟨h1, h2⟩ := hM.lemmaL _ ch c (mt st_both hst) fun hc => hj ⟨c, hc, rfl⟩
      simp only [both, two_drop, h2, and_true]
      exact h1
    · simp only [both, two_other (not_exists.1 h), and_self]
  · intro D j hj
    by_cases h : ∃ u ch, (both G).sys.Edge D j u ch ∧ (both G).sys.last ch = j
    swap
    · exact (chance_none fun u hu => h ⟨u, hu⟩).le.trans hN.1
    obtain ⟨u₀, ⟨k, ch₀⟩, e₀, rfl⟩ := h
    have link : ∀ u ch n, ch.last = ch₀.last → (both G).sys.Edge D (some (.inl k), ch₀.last) u (k, ch) →
        G.Linked (D ∘ twoKeys k n) ch := fun u ch n e ⟨_, ⟨l, hr, _⟩, _⟩ => by
      obtain ⟨v, m, hm⟩ := ch.last_round_acc
      have := hr.1
      rw [← e, ← two_last (n := (G.V ch.cls).kd ch.start.msg), two_put, hm] at this
      exact linked_two (this.of_put_acc le_rfl)
    set n := (G.V ch₀.cls).kd ch₀.start.msg
    have e0 : (D ∘ twoKeys k n) ch₀.last = none := by rw [comp, two_last]; exact hj
    have st : ¬ G.system.sys.ST (D ∘ twoKeys k n) := fun s => e₀.1 (st_both (k := k) (n := n) (by
      show G.system.sys.ST (D.put (some (.inl k), ch₀.last) u₀ ∘ _)
      rw [← two_last (n := n), two_put]
      exact Game.st_mono_acc (fun c v hc => (Game.put_of_ne_acc (fun e => by rw [e, e0] at hc; cases hc) _).trans hc) s))
    refine le_trans (chance_le' ?_) (hM.last (D ∘ twoKeys k n) ch₀.last e0)
    rintro u ⟨⟨k', ch⟩, h1, h2⟩
    obtain ⟨rfl, e⟩ : k' = k ∧ ch.last = ch₀.last :=
      ⟨Sum.inl.inj (Option.some.inj (congrArg Prod.fst h2)), congrArg Prod.snd h2⟩
    obtain rfl := (root_unique T G _ st).1 ch ch₀ (link u ch n e h1) (link u₀ ch₀ n rfl e₀) e
    obtain ⟨a, b, c, hc, d⟩ := h1
    replace d : twoKeys k' n c = (some (.inl k'), ch.last) := d
    change ¬ (both G).sys.ST (D.put (some (.inl k'), ch.last) u) at a
    change G.bad (D.put (some (.inl k'), ch.last) u ∘ _) ch at b
    change c ∈ G.system.rd (D.put (some (.inl k'), ch.last) u ∘ _) ch at hc
    rw [← two_last (n := n)] at a b hc d
    rw [two_put] at b hc
    exact ⟨ch, ⟨fun s => a (st_both (two_put ch.last u ▸ s)), b, two_inj d ▸ hc⟩, rfl⟩
  · rintro D ⟨k, ch⟩ _ u hst hb ⟨c, hc, rfl⟩ hl hu
    set n := (G.V ch.cls).kd ch.start.msg
    have fin : ∀ c₀, (D ∘ twoKeys k n) c₀ ≠ none → G.field c₀ c.label = some (G.key c u) →
        (∀ b v m, c₀ = .round b 0 v m → (∃ p, c.label = .pos p) → (G.V b).kd m = n) → ∃ c', D c' ≠ none ∧
        (both G).field c' ((both G).label (twoKeys k n c)) = some ((both G).key (twoKeys k n c) u) := fun c₀ h1 h2 h3 => by
      refine ⟨_, h1, ?_⟩
      rw [twoKeys_eq k n c]
      refine (if_pos (?_ : keyOf k n c.label = toward G (twoKeys k n c₀) c.label)).trans (by rw [twoKeys_eq]; exact h2)
      rcases c₀ with _ | ⟨q, a, b⟩ | _ | ⟨b, i, v, m⟩ <;> rcases e : c.label with p | _ | _ <;> rw [e] at h2 <;>
        simp only [Game.field, reduceCtorEq, ite_eq_iff, and_false, or_false, false_or] at h2 <;> try rfl
      · simp only [twoKeys, toward, keyOf, h2.1.1]
        split <;> rfl
      · by_cases t : p.tree = 0
        · obtain rfl := h0 b i (t ▸ h2.1.1)
          simp only [twoKeys, toward, h3 b v m rfl ⟨p, e⟩]
        · simp [twoKeys, toward, keyOf, t]
    cases hc with
    | own hc =>
      obtain ⟨c₀, h1, h2⟩ := hM.held _ ch c u (mt st_both hst) hb (.own hc) (fun e => hl (e ▸ two_last ch)) hu
      obtain ⟨_, _, _, _, rfl⟩ := cells_round hc
      exact fin c₀ h1 h2 fun _ _ _ _ ⟨_, e⟩ => nomatch e
    | @down c' _ u' hr _ hu' hf =>
      obtain rfl : u' = u := Option.some.inj (hu'.symm.trans hu)
      refine fin c' ((hM.inside _ ch hb).2.2 c' hr) hf ?_
      rintro b v m rfl -
      obtain ⟨l, hy, -⟩ := hb
      cases hr with
      | own h => obtain ⟨rfl, rfl⟩ := first_cell hy.1 h; rfl
      | down _ h => exact h.elim
  · rintro D ⟨k, ch⟩ hst hb _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ e
    rw [twoKeys_eq, twoKeys_eq] at e
    exact congrArg _ (hM.labels _ ch (mt st_both hst) hb hc hc' (congrArg Prod.snd e))
  · rintro D ⟨k, ch⟩ hst hb
    exact (Set.encard_image_le _ _).trans (hM.size _ ch (mt st_both hst) hb)
  · rintro E ⟨k, ch⟩ j hst hb hj
    by_cases h : ∃ c, twoKeys k ((G.V ch.cls).kd ch.start.msg) c = j
    · obtain ⟨c, rfl⟩ := h
      refine le_trans (chance_le' ?_) ((hM.removal _ ch c (mt st_both hst) hb hj).trans_eq (by rw [twoKeys_eq]; rfl))
      rintro u ⟨h1, c', hc', e⟩
      rw [two_inj e, two_put] at hc'
      exact ⟨fun hs => h1 (st_both (two_put c u ▸ hs)), hc'⟩
    · refine (chance_none fun u hu => h ?_).le.trans ?_
      · obtain ⟨-, c, -, e⟩ := hu
        exact ⟨c, e⟩
      · split_ifs
        · exact hN.2.1.trans hN.2.2.1
        · exact le_rfl

theorem compileTwo : CompileTwo := by
  intro T _ _ _ _ _ G N Stmt X c hR hN h0 hX
  refine Proof.compile_chains _ _ (both G) N _ X c (meets_both hR hN h0) hN ⟨hX.1, fun x π R D h1 hw h2 => ?_⟩
  by_contra hp
  obtain ⟨k, n, h | ⟨r, ha, rfl, hf⟩⟩ := hX.2 x π R D h1 hw h2
  · exact hp (.inl (st_both h))
  · refine hf (Game.finds_of_start root_unique hR (fun s => hp (.inl (st_both s))) (fun ch e hb => hp (.inr
      ⟨fun s => hp (.inl s), (k, ch), ?_⟩)) (ha.mono_acc fun c v h => hw _ v h))
    have : ch.cls = r.chain.cls := (Chain.cls_of_mem_prefixes_acc ch.start_mem_prefixes_acc).symm.trans
      (e ▸ Chain.cls_of_mem_prefixes_acc r.chain.start_mem_prefixes_acc)
    show G.bad (D ∘ twoKeys k ((G.V ch.cls).kd ch.start.msg)) ch
    rwa [this, e]

end Aggregate.Outer
