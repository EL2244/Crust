import Gyre.Adaptive.Proof.Took
/-! # The invariant that needs no algebra -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {F : Finset (Party p)} {s s' : State p}

/-- Nobody is corrupt at the start, and `F` holds all parties that fall. -/
structure Bound (F : Finset (Party p)) : Prop where (ok : p.Ok) (none : p.C = ∅) (card : #F ≤ p.f)
theorem Bound.said (hF : Bound F) {sid y j} (h : s.valid sid y j) : (j, sid, y) ∈ s.said := h.2.resolve_left (by simp [hF.none])
theorem Bound.outside (hF : Bound F) {sid} {y : Party p → Statement p} (h : 2 * p.f + 1 ≤ #{i | s.valid sid (y i) i}) :
    ∃ i, i ∉ F ∧ (i, sid, y i) ∈ s.said := by
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (s := F) (t := {i | s.valid sid (y i) i}) (by have := hF.card; omega)
  exact ⟨i, hi', hF.said (mem_filter.1 hi).2⟩
structure Basic (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (F : Finset (Party p)) (s : State p) : Prop where
  honest : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → n < p.procs ∧
    (x.members = none → x.view = []) ∧ ∀ M, x.members = some M → s.member (x.task, M) x.party = some x ∧ M x.party = some n ∧
      p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task
  tested : ∀ sid j x, s.member sid j = some x → x.view ≠ [] → ∃ D h V, x.view = .dealt D h :: V ∧ j ∈ D ∧ p.T ≤ #D ∧
    ∀ i, if i ∈ D then (sid.2 i).isSome ∧ ∃ k ∈ h i, (i ∈ F ∧ ∃ v ∈ k.points, j ∈ passing sid.2 k v) ∨
      (∃ y ∈ s.member sid i, y.own = some k) ∧ k = header (rowsOf sid) (ω.of ((sid.2 i).getD 0)) k.gamma else h i = none
  said : ∀ j sid y, (j, sid, y) ∈ s.said → j ∈ F ∨ Says Γ H E ω s j sid y
  echoed : ∀ sid j x V, s.member sid j = some x → V ++ [.echoed] <+: x.view → p.T ≤ s.count sid (.vouch V)
  shown : ∀ sid j x V o, s.member sid j = some x → V ++ [.shown o] <+: x.view → ∃ P : List (Poly p), o = P.map (· 0) ∧
    2 * p.f + 1 ≤ #{i | s.valid sid (.shares V (P.map (·.at i))) i}
  fits : ∀ sid j x V e, s.member sid j = some x → V ≠ [] → V ++ [e] <+: x.view → (skeleton Γ H E sid V).1.front.1 = e.kind
  sized : ∀ sid j x V o, s.member sid j = some x → V ++ [.sums o] <+: x.view →
    o.length = (skeleton Γ H E sid V).1.front.2.1.length
  stored : ∀ j name v, (j, name, v) ∈ s.disk → name.members ∈ s.born ∧
    ∃ x, s.member (.keygen, name.members) j = some x ∧ x.view = name.view ∧
      (node Γ H E ω s (.keygen, name.members) j name.view).1 = .store name.rho name.t v
  holds : ∀ x ∈ s.procs, ∀ name w B, x.task = .sign name w B → (s.stored x.party name).isSome
  first : (s.first.map fun y => (y.1, y.2.1)).Nodup ∧ ∀ sid V k, (sid, V, k) ∈ s.first →
    (skeleton Γ H E sid V).2 = true ∧ k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, Says Γ H E ω s j sid (.shares V v)
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → j ∉ F → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → p.T ≤ s.count sid .vote
theorem Procs.member (P : Procs Γ H E ω F s) {n x M} (hA : Acts s n x M) : s.member (x.task, M) x.party = some x :=
  member_iff.2 ⟨n, ((P.honest n x hA.proc).2.2.2.2.2 M hA.joined).1, hA.proc, rfl, rfl, hA.joined⟩
theorem Procs.holds (P : Procs Γ H E ω F s) {sid j x} (h : s.member sid j = some x) :
    ∀ name w B, sid.1 = .sign name w B → (s.stored j name).isSome := by
  obtain ⟨n, a, b, c, d, e⟩ := member_iff.1 h
  intro name w B ht
  exact c ▸ (P.honest n x b).2.2.2.2.1 name w B (d.trans ht)
theorem Procs.took' (P : Procs Γ H E ω F s) {sid j x V e} (h : s.member sid j = some x) (hV : V ++ [e] <+: x.view) :
    Took Γ H E ω F s sid j V e := by
  obtain ⟨n, a, -, rfl, d⟩ := member_acts h
  exact d ▸ P.took n x _ a V e hV

theorem says_mono (P : Procs Γ H E ω F s) (e : Extends s s') {j sid y} (h : Says Γ H E ω s j sid y) : Says Γ H E ω s' j sid y := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨x', hx', g⟩ := e.member hx
  refine ⟨x', hx', ?_⟩
  cases y with
  | vouch V => exact ⟨h.1.trans g.2.2.2.1, h.2⟩
  | shares V v => exact ⟨h.1.trans g.2.2.2.1, h.2.1, by rw [e.node (P.holds hx)]; exact h.2.2⟩
  | vote => exact ⟨(g.2.2.2.2 h.1).1, by rw [(g.2.2.2.2 h.1).2]; exact h.2⟩
structure Logs (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (F : Finset (Party p)) (s : State p) : Prop where
  said : ∀ j sid y, (j, sid, y) ∈ s.said → j ∈ F ∨ Says Γ H E ω s j sid y
  stored : ∀ j name v, (j, name, v) ∈ s.disk → name.members ∈ s.born ∧
    ∃ x, s.member (.keygen, name.members) j = some x ∧ x.view = name.view ∧
      (node Γ H E ω s (.keygen, name.members) j name.view).1 = .store name.rho name.t v
  nodup : (s.first.map fun y => (y.1, y.2.1)).Nodup
  first : ∀ sid V k, (sid, V, k) ∈ s.first → (skeleton Γ H E sid V).2 = true ∧
    k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, Says Γ H E ω s j sid (.shares V v)
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → j ∉ F → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → p.T ≤ s.count sid .vote

/-- A new statement, with what it says in the old state, but for a vote. -/
theorem Change.said (K : Skel p Γ H E) (P : Procs Γ H E ω F s) (h : Change Γ H E ω F s s') {j sid y} (hy : (j, sid, y) ∈ s'.said) :
    (j, sid, y) ∈ s.said ∨ j ∈ F ∨ Says Γ H E ω s' j sid y ∧
      ∀ V v, y = .shares V v → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s'.first := by
  have e := h.extends
  have sh : ∀ {n x M v c l}, Acts s n x M → node Γ H E ω s (x.task, M) x.party x.view = (c, l) → c.front.1 ∈ ({3, 4} : Set ℕ) →
      v = c.front.2.1 → Says Γ H E ω s' x.party (x.task, M) (.shares x.view v) := fun hA hn h1 h2 =>
    says_mono P e ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ _, hn]; exact h1, by rw [hn]; exact h2⟩
  have op : ∀ {x : Proc p} {M c}, node Γ H E ω s (x.task, M) x.party x.view = (c, false) →
      (skeleton Γ H E (x.task, M) x.view).2 ≠ true := fun hn => by rw [K.locked ω s _ _, hn]; simp
  cases h with
  | say j' sid' y' hj _ =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy; exact .inr (.inl hj)
    · exact .inl hy
  | vote n x M hA h1 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      refine .inr <| .inr ⟨⟨{ x with halted := true }, ?_, rfl, by rw [K.locked ω s _ x.party]; exact h1⟩, by simp⟩
      refine member_iff.2 ⟨n, ((P.honest n x hA.proc).2.2.2.2.2 M hA.joined).1, ?_, rfl, rfl, hA.joined⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hA.proc).1
    · exact .inl hy
  | vouch n x M k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr <| .inr ⟨says_mono P e ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ x.party, h2]; rfl⟩, by simp⟩
    · exact .inl hy
  | showOpen n x M v note k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr <| .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ hl; exact absurd hl (op h2)⟩
    · exact .inl hy
  | tellOpen n x M v k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr <| .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ hl; exact absurd hl (op h2)⟩
    · exact .inl hy
  | showLocked n x M v note k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr <| .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
    · exact .inl hy
  | tellLocked n x M v k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr <| .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
    · exact .inl hy
  | _ => exact .inl hy
theorem Change.first (K : Skel p Γ H E) (P : Procs Γ H E ω F s) (h : Change Γ H E ω F s s') {sid V k} (hy : (sid, V, k) ∈ s'.first) :
    (sid, V, k) ∈ s.first ∨ (skeleton Γ H E sid V).2 = true ∧ k = (skeleton Γ H E sid V).1.front.2.2.length ∧
      ∃ j v, Says Γ H E ω s' j sid (.shares V v) := by
  have e := h.extends
  cases h with
  | showLocked n x M v note k hA h1 h2 =>
    refine (mem_mark hy).imp id fun h => ?_
    cases h
    exact ⟨by rw [K.locked ω s _ x.party, h2], by rw [K.note ω s _ x.party, h2]; rfl, _, v, says_mono P e
      ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ _, h2]; simp [Plan.front], by rw [h2]; rfl⟩⟩
  | tellLocked n x M v k hA h1 h2 =>
    refine (mem_mark hy).imp id fun h => ?_
    cases h
    exact ⟨by rw [K.locked ω s _ x.party, h2], by rw [K.note ω s _ x.party, h2]; rfl, _, v, says_mono P e
      ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ _, h2]; simp [Plan.front], by rw [h2]; rfl⟩⟩
  | _ => exact .inl hy
theorem Logs.change (hF : Bound F) (K : Skel p Γ H E) (P : Procs Γ H E ω F s) (L : Logs Γ H E ω F s) (h : Change Γ H E ω F s s') :
    Logs Γ H E ω F s' := by
  have e := h.extends
  refine ⟨fun j sid y hy => ((h.said K P hy).elim (fun o => (L.said _ _ _ o).imp id (says_mono P e)) (·.imp id (·.1))), ?_, ?_, ?_, ?_, ?_⟩
  · have old : ∀ j name v, (j, name, v) ∈ s.disk → name.members ∈ s'.born ∧
        ∃ x, s'.member (.keygen, name.members) j = some x ∧ x.view = name.view ∧
          (node Γ H E ω s' (.keygen, name.members) j name.view).1 = .store name.rho name.t v := by
      intro j name v hd
      obtain ⟨a, x, hx, b, c⟩ := L.stored j name v hd
      obtain ⟨x', hx', g⟩ := e.member hx
      refine ⟨e.born a, x', hx', ?_, by rw [e.node (by simp)]; exact c⟩
      obtain ⟨n, hA, hn, hj, hs⟩ := member_acts hx
      obtain ⟨n', hA', hn', -, -⟩ := member_acts hx'
      obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
      cases h.moved hA'.proc with
      | old hy => cases hA.proc.symm.trans hy; exact b
      | fresh => cases hA'.joined
      | dealt hy h1 => cases hA.proc.symm.trans hy; exact b
      | halted hy => cases hA.proc.symm.trans hy; exact b
      | stepped hB h1 ht =>
        cases hA.proc.symm.trans hB.proc
        cases hA.joined.symm.trans hB.joined
        rw [hs, hj, b] at ht
        exact (ht.not_store c).elim
    intro j name v hd
    cases h with
    | store n x M Q v' note k rho t s1 hA h1 h2 h3 h4 =>
      rcases List.mem_append.1 hd with hd | hd
      · exact old _ _ _ hd
      · cases List.mem_singleton.1 hd
        obtain ⟨ht, hl⟩ := store_locked Γ H E ω s _ _ _ h2 h4
        dsimp only at ht
        obtain ⟨i, hi, hsaid⟩ := hF.outside h3.many
        obtain ⟨k', hk'⟩ := L.released _ _ _ _ hsaid hi (by rw [K.locked ω s _ x.party]; exact hl)
        have hne : x.view ≠ [] := fun h0 => by rw [h0] at h2; cases h2
        rw [ht] at hk' h2
        refine ⟨e.born (mem_born.2 ⟨_, _, hk'⟩), { x with view := x.view ++ [.shown (Q.map (· 0))] }, ?_, rfl, ?_⟩
        · refine member_iff.2 ⟨n, ((P.honest n x hA.proc).2.2.2.2.2 M hA.joined).1, ?_, rfl, ht, hA.joined⟩
          exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hA.proc).1
        · rw [e.node (by simp), node_snoc hne, h2, Plan.after_eq]
          simp only [Plan.pre, h4, Plan.settle]
    | _ => exact old _ _ _ hd
  · cases h with
    | showLocked => exact nodup_mark L.nodup
    | tellLocked => exact nodup_mark L.nodup
    | _ => exact L.nodup
  · intro sid V k hy
    refine (h.first K P hy).elim (fun o => ?_) id
    obtain ⟨a, b, j, v, c⟩ := L.first _ _ _ o
    exact ⟨a, b, j, v, says_mono P e c⟩
  · intro j sid V v hy hj hl
    rcases h.said K P hy with o | o | o
    · exact (L.released _ _ _ _ o hj hl).imp fun k hk => e.first.subset hk
    · exact absurd o hj
    · exact o.2 V v rfl hl
  · intro j sid hy
    have old : (j, sid) ∈ s.disclosed → p.T ≤ s'.count sid .vote := fun o => (L.disclosed _ _ o).trans (e.count _ _)
    cases h with
    | disclose n x M hA h1 h2 =>
      rcases List.mem_cons.1 hy with hy | hy
      · cases hy; exact h2
      · exact old hy
    | _ => exact old hy
theorem basic_of (hF : Bound F) (K : Skel p Γ H E) (P : Procs Γ H E ω F s) (L : Logs Γ H E ω F s) : Basic Γ H E ω F s where
  honest n x hx := by
    obtain ⟨a, b, c, -, -, g⟩ := P.honest n x hx
    exact ⟨b, c, fun M hM => ⟨P.member ⟨hx, hM⟩, g M hM⟩⟩
  tested sid j x hx hV := by
    rcases hv : x.view with _ | ⟨e, V⟩
    · exact absurd hv hV
    have ht : Took Γ H E ω F s sid j [] e := P.took' hx (by rw [hv]; simp)
    cases e
    case dealt D h =>
      refine ⟨D, h, V, rfl, ht.2.1, ht.2.2.1, fun i => ?_⟩
      have := ht.2.2.2 i
      obtain ⟨n, hA, hn, hj, hs⟩ := member_acts hx
      obtain ⟨a, -, -, -, -, g⟩ := P.honest n x hA.proc
      by_cases hi : i ∈ D
      · rw [if_pos hi] at this ⊢
        obtain ⟨b, k, hk, c, d⟩ := this
        refine ⟨b, k, hk, ?_⟩
        rcases c with ⟨hi, c⟩ | ⟨y, hy, y2⟩
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 c
          refine .inl ⟨hi, v, hv, mem_filter.2 ⟨mem_univ _, by simp [hF.none], by rw [hn]; rfl, ?_⟩⟩
          have hk' : h i = some k := hk
          simpa only [pointsOf, hk', Option.bind_some, hv] using d
        · obtain ⟨m, hm, hy', -, z2, y1⟩ := member_iff.1 hy
          refine .inr ⟨⟨y, hy, y2⟩, ?_⟩
          have := (P.honest m y hy').2.2.2.1 _ y1 k y2
          rw [z2] at this; rw [hm]; exact this
      · rw [if_neg hi] at this ⊢; exact this
    all_goals simp [Took, node] at ht
  said := L.said
  echoed sid j x V hx hV := (P.took' hx hV).2.2
  shown sid j x V o hx hV := by
    obtain ⟨v, note, k, Q, -, b, c⟩ := P.took' hx hV
    exact ⟨Q, c, b.many⟩
  fits sid j x V e hx h0 hV := by
    have ht := P.took' hx hV
    rw [K.kind ω s sid j]
    cases e <;> simp only [Took] at ht
    case dealt => exact absurd ht.1 h0
    case sums => obtain ⟨_, _, a, -⟩ := ht; rw [a]; rfl
    case coin => obtain ⟨_, a⟩ := ht; rw [a]; rfl
    case echoed => obtain ⟨⟨_, a⟩, -⟩ := ht; rw [a]; rfl
    case shown => obtain ⟨_, _, _, _, a, -⟩ := ht; rw [a]; rfl
    case told => obtain ⟨_, _, a⟩ := ht; rw [a]; rfl
    case message => obtain ⟨_, a⟩ := ht; rw [a]; rfl
  sized sid j x V o hx hV := by
    obtain ⟨v, k, a, b⟩ := P.took' hx hV
    rw [K.length ω s sid j, a]; exact b
  stored := L.stored
  holds x hx := by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    exact (P.honest n x hn).2.2.2.2.1
  first := ⟨L.nodup, L.first⟩
  released := L.released
  disclosed := L.disclosed
/-- The states that a run can reach if only parties of `F` fall. -/
abbrev Later (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (F : Finset (Party p)) : State p → State p → Prop :=
  Relation.ReflTransGen (Change Γ H E ω F)
abbrev Reached (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (F : Finset (Party p)) (s : State p) : Prop :=
  Later Γ H E ω F ⟨[], [], [], [], []⟩ s
theorem Later.extends (h : Later Γ H E ω F s s') : Extends s s' := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans h.extends
theorem Reached.procs (h : Reached Γ H E ω F s) : Procs Γ H E ω F s := by
  induction h with
  | refl => exact ⟨by simp, fun n x M hA => by cases hA.proc⟩
  | tail _ h ih => exact ih.change h
theorem Reached.listed (h : Reached Γ H E ω F s) : ∀ j sid y, (j, sid, y) ∈ s.said → (sid.2 j).isSome := by
  induction h with
  | refl => simp
  | @tail b _ a c ih =>
    have own {n x M} (hA : Acts b n x M) : (M x.party).isSome := by
      rw [(((Reached.procs a).honest n x hA.proc).2.2.2.2.2 M hA.joined).1]; rfl
    intro j sid y hy
    cases c with
    | say _ _ _ _ hl => rcases List.mem_cons.1 hy with e | e; exacts [by cases e; exact hl, ih _ _ _ e]
    | vote _ _ _ hA | vouch _ _ _ _ hA | showOpen _ _ _ _ _ _ hA | showLocked _ _ _ _ _ _ hA | tellOpen _ _ _ _ _ hA
    | tellLocked _ _ _ _ _ hA => rcases List.mem_cons.1 hy with e | e; exacts [by cases e; exact own hA, ih _ _ _ e]
    | _ => exact ih _ _ _ hy
theorem Reached.basic (hF : Bound F) (K : Skel p Γ H E) (h : Reached Γ H E ω F s) : Basic Γ H E ω F s := by
  have : Procs Γ H E ω F s ∧ Logs Γ H E ω F s := by
    induction h with
    | refl => exact ⟨⟨by simp, fun n x M hA => by cases hA.proc⟩, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | tail _ h ih => exact ⟨ih.1.change h, ih.2.change hF K ih.1 h⟩
  exact basic_of hF K this.1 this.2
end Gyre.Adaptive
