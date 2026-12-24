import Gyre.Engine.Proof.Took
/-! # The invariant that needs no algebra -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s s' : State p}

/-- The skeleton is the image of every member's place in its program. -/
def Skel (p : Setup) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) : Prop := ∀ (ω : Coins p) s sid j V,
  skeleton Γ H E sid V = ((node Γ H E ω s sid j V).1.map fun _ => (), (node Γ H E ω s sid j V).2)
theorem skel_of_natural (hN : Natural) (G : Γ.Good) : Skel p Γ H E := by
  intro ω s sid j V
  rcases V with _ | ⟨e, V⟩
  · rfl
  cases e
  case dealt D h =>
    unfold skeleton node
    dsimp only
    let φ : Fq →ₐ[Fq] PUnit := ⟨⟨⟨⟨fun _ => (), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
    have := (hN p Γ G H E (size sid D) sid.1).1 Fq PUnit φ
      (match sid.1 with | .sign name .. => (s.stored j name).getD 0 | _ => 0) (tape D fun i => pointsOf ω sid.2 h i j)
    have e : programIn Γ H E (size sid D) (0 : Vec 5 PUnit) 0 sid.1 = _ := this
    rw [e, Plan.run_map]
    rcases sid with ⟨_ | _, M⟩ <;> rfl
  all_goals rfl
theorem Skel.kind (K : Skel p Γ H E) (ω : Coins p) (s sid j V) :
    (skeleton Γ H E sid V).1.front.1 = (node Γ H E ω s sid j V).1.front.1 := by rw [K ω s sid j V, Plan.front_map]
theorem Skel.note (K : Skel p Γ H E) (ω : Coins p) (s sid j V) :
    (skeleton Γ H E sid V).1.front.2.2 = (node Γ H E ω s sid j V).1.front.2.2 := by rw [K ω s sid j V, Plan.front_map]
theorem Skel.length (K : Skel p Γ H E) (ω : Coins p) (s sid j V) :
    (skeleton Γ H E sid V).1.front.2.1.length = (node Γ H E ω s sid j V).1.front.2.1.length := by
  rw [K ω s sid j V, Plan.front_map]; simp
theorem Skel.locked (K : Skel p Γ H E) (ω : Coins p) (s sid j V) :
    (skeleton Γ H E sid V).2 = (node Γ H E ω s sid j V).2 := by rw [K ω s sid j V]

theorem Procs.member (P : Procs Γ H E ω s) {n x M} (hA : Acts s n x M) : s.member (x.task, M) x.party = some x :=
  member_iff.2 ⟨n, ((P.honest n x hA.proc).2.2.2.2.2 M hA.joined).1, hA.proc, rfl, rfl, hA.joined⟩
theorem member_acts {sid j x} (h : s.member sid j = some x) :
    ∃ n, Acts s n x sid.2 ∧ sid.2 j = some n ∧ x.party = j ∧ (x.task, sid.2) = sid := by
  obtain ⟨n, a, b, c, d, e⟩ := member_iff.1 h
  exact ⟨n, ⟨b, e⟩, a, c, by rw [d]⟩
theorem Procs.holds (P : Procs Γ H E ω s) {sid j x} (h : s.member sid j = some x) :
    ∀ name w B, sid.1 = .sign name w B → (s.stored j name).isSome := by
  obtain ⟨n, a, b, c, d, e⟩ := member_iff.1 h
  intro name w B ht
  exact c ▸ (P.honest n x b).2.2.2.2.1 name w B (d.trans ht)
theorem Procs.took' (P : Procs Γ H E ω s) {sid j x V e} (h : s.member sid j = some x) (hV : V ++ [e] <+: x.view) :
    Took Γ H E ω s sid j V e := by
  obtain ⟨n, a, -, rfl, d⟩ := member_acts h
  exact d ▸ P.took n x _ a V e hV

/-- The content of a statement. -/
def Says (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s : State p) (j : Party p) (sid : Sid p)
    (y : Statement p) : Prop := ∃ x, s.member sid j = some x ∧ match y with
  | .vouch V => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 = 2
  | .shares V v => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ) ∧
      v = (node Γ H E ω s sid j V).1.front.2.1
  | .vote => x.halted ∧ (skeleton Γ H E sid x.view).2 = false
theorem Says.mono (P : Procs Γ H E ω s) (e : Extends s s') {j sid y} (h : Says Γ H E ω s j sid y) : Says Γ H E ω s' j sid y := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨x', hx', g⟩ := e.member hx
  refine ⟨x', hx', ?_⟩
  cases y with
  | vouch V => exact ⟨h.1.trans g.2.2.2.1, h.2⟩
  | shares V v => exact ⟨h.1.trans g.2.2.2.1, h.2.1, by rw [e.node (P.holds hx)]; exact h.2.2⟩
  | vote => exact ⟨(g.2.2.2.2 h.1).1, by rw [(g.2.2.2.2 h.1).2]; exact h.2⟩
structure Logs (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s : State p) : Prop where
  said : ∀ j sid y, (j, sid, y) ∈ s.said → Says Γ H E ω s j sid y
  stored : ∀ j name v, (j, name, v) ∈ s.disk → name.members ∈ s.born ∧
    ∃ x, s.member (.keygen, name.members) j = some x ∧ x.view = name.view ∧
      (node Γ H E ω s (.keygen, name.members) j name.view).1 = .store name.rho name.t v
  nodup : (s.first.map fun y => (y.1, y.2.1)).Nodup
  first : ∀ sid V k, (sid, V, k) ∈ s.first → (skeleton Γ H E sid V).2 = true ∧
    k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, (j, sid, .shares V v) ∈ s.said
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → p.T ≤ s.count sid .vote

theorem mem_mark {sid V k y} (h : y ∈ (s.mark sid V k).first) : y ∈ s.first ∨ y = (sid, V, k) := by
  unfold State.mark at h
  dsimp only at h
  split at h
  · exact .inl h
  · exact (List.mem_cons.1 h).symm
theorem mark_has (s : State p) (sid V k) : ∃ k', (sid, V, k') ∈ (s.mark sid V k).first := by
  unfold State.mark
  dsimp only
  split
  · assumption
  · exact ⟨k, List.mem_cons_self⟩
theorem nodup_mark {sid V k} (h : (s.first.map fun y => (y.1, y.2.1)).Nodup) :
    ((s.mark sid V k).first.map fun y => (y.1, y.2.1)).Nodup := by
  unfold State.mark
  dsimp only
  split
  · exact h
  · rename_i hn
    refine List.nodup_cons.2 ⟨fun hm => hn ?_, h⟩
    obtain ⟨⟨a, b, c⟩, h1, h2⟩ := List.mem_map.1 hm
    cases h2
    exact ⟨c, h1⟩
/-- A new statement, with what it says in the old state, but for a vote. -/
theorem Change.said (K : Skel p Γ H E) (P : Procs Γ H E ω s) (h : Change Γ H E ω s s') {j sid y} (hy : (j, sid, y) ∈ s'.said) :
    (j, sid, y) ∈ s.said ∨ Says Γ H E ω s' j sid y ∧
      ∀ V v, y = .shares V v → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s'.first := by
  have e := h.extends
  have sh : ∀ {n x M v c l}, Acts s n x M → node Γ H E ω s (x.task, M) x.party x.view = (c, l) → c.front.1 ∈ ({3, 4} : Set ℕ) →
      v = c.front.2.1 → Says Γ H E ω s' x.party (x.task, M) (.shares x.view v) := fun hA hn h1 h2 =>
    Says.mono P e ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ _, hn]; exact h1, by rw [hn]; exact h2⟩
  have op : ∀ {x : Proc p} {M c}, node Γ H E ω s (x.task, M) x.party x.view = (c, false) →
      (skeleton Γ H E (x.task, M) x.view).2 ≠ true := fun hn => by rw [K.locked ω s _ _, hn]; simp
  cases h with
  | vote n x M hA h1 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      refine .inr ⟨⟨{ x with halted := true }, ?_, rfl, by rw [K.locked ω s _ x.party]; exact h1⟩, by simp⟩
      refine member_iff.2 ⟨n, ((P.honest n x hA.proc).2.2.2.2.2 M hA.joined).1, ?_, rfl, rfl, hA.joined⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hA.proc).1
    · exact .inl hy
  | vouch n x M k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨Says.mono P e ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ x.party, h2]; rfl⟩, by simp⟩
    · exact .inl hy
  | showOpen n x M v note k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ hl; exact absurd hl (op h2)⟩
    · exact .inl hy
  | tellOpen n x M v k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ hl; exact absurd hl (op h2)⟩
    · exact .inl hy
  | showLocked n x M v note k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
    · exact .inl hy
  | tellLocked n x M v k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl, by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
    · exact .inl hy
  | _ => exact .inl hy
theorem Change.first (K : Skel p Γ H E) (h : Change Γ H E ω s s') {sid V k} (hy : (sid, V, k) ∈ s'.first) :
    (sid, V, k) ∈ s.first ∨ (skeleton Γ H E sid V).2 = true ∧ k = (skeleton Γ H E sid V).1.front.2.2.length ∧
      ∃ j v, (j, sid, .shares V v) ∈ s'.said := by
  cases h with
  | showLocked n x M v note k hA h1 h2 =>
    refine (mem_mark hy).imp id fun h => ?_
    cases h
    exact ⟨by rw [K.locked ω s _ x.party, h2], by rw [K.note ω s _ x.party, h2]; rfl, _, _, List.mem_cons_self⟩
  | tellLocked n x M v k hA h1 h2 =>
    refine (mem_mark hy).imp id fun h => ?_
    cases h
    exact ⟨by rw [K.locked ω s _ x.party, h2], by rw [K.note ω s _ x.party, h2]; rfl, _, _, List.mem_cons_self⟩
  | _ => exact .inl hy
theorem node_snoc {sid : Sid p} {j V} (hV : V ≠ []) (e : Event p) :
    (node Γ H E ω s sid j (V ++ [e])).1 = ((node Γ H E ω s sid j V).1.after e).1 := by
  rcases V with _ | ⟨a, V⟩
  · exact absurd rfl hV
  cases a
  case dealt D h => simp only [node, List.cons_append, Plan.run_snoc]
  all_goals simp only [node, List.cons_append, Plan.stop_after]
theorem Logs.change (K : Skel p Γ H E) (P : Procs Γ H E ω s) (L : Logs Γ H E ω s) (h : Change Γ H E ω s s') :
    Logs Γ H E ω s' := by
  have e := h.extends
  refine ⟨fun j sid y hy => ((h.said K P hy).elim (fun o => (L.said _ _ _ o).mono P e) (·.1)), ?_, ?_, ?_, ?_, ?_⟩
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
        have hsaid := h3.own.2.resolve_left (P.honest n x hA.proc).1
        obtain ⟨k', hk'⟩ := L.released _ _ _ _ hsaid (by rw [K.locked ω s _ x.party]; exact hl)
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
    refine (h.first K hy).elim (fun o => ?_) id
    obtain ⟨a, b, j, v, c⟩ := L.first _ _ _ o
    exact ⟨a, b, j, v, e.said.subset c⟩
  · intro j sid V v hy hl
    rcases h.said K P hy with o | o
    · exact (L.released _ _ _ _ o hl).imp fun k hk => e.first.subset hk
    · exact o.2 V v rfl hl
  · intro j sid hy
    have old : (j, sid) ∈ s.disclosed → p.T ≤ s'.count sid .vote := fun o => (L.disclosed _ _ o).trans (e.count _ _)
    cases h with
    | disclose n x M hA h1 h2 =>
      rcases List.mem_cons.1 hy with hy | hy
      · cases hy; exact h2
      · exact old hy
    | _ => exact old hy
theorem Reached.both (K : Skel p Γ H E) (h : Reached Γ H E ω s) : Procs Γ H E ω s ∧ Logs Γ H E ω s := by
  induction h with
  | refl => exact ⟨⟨by simp, fun n x M hA => by cases hA.proc⟩, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | tail _ h ih => exact ⟨ih.1.change (change_of_next _ _ _ _ h), ih.2.change K ih.1 (change_of_next _ _ _ _ h)⟩

theorem basic_of (K : Skel p Γ H E) (P : Procs Γ H E ω s) (L : Logs Γ H E ω s) : Basic Γ H E ω s where
  honest n x hx := by
    obtain ⟨a, b, c, -, -, g⟩ := P.honest n x hx
    exact ⟨a, b, c, fun M hM => ⟨P.member ⟨hx, hM⟩, g M hM⟩⟩
  tested sid j x hx hV := by
    rcases hv : x.view with _ | ⟨e, V⟩
    · exact absurd hv hV
    have ht : Took Γ H E ω s sid j [] e := P.took' hx (by rw [hv]; simp)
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
        by_cases hC : i ∈ p.C
        · rw [if_pos hC] at c ⊢
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 c
          refine ⟨v, hv, mem_filter.2 ⟨mem_univ _, hj ▸ a, by rw [hn]; rfl, ?_⟩⟩
          have hk' : h i = some k := hk
          simpa only [pointsOf, hk', Option.bind_some, hv] using d
        · rw [if_neg hC] at c ⊢
          obtain ⟨m, hm, y, hy, y1, y2⟩ := c
          obtain ⟨y', hy', z1, z2⟩ := (g _ hA.joined).2.2.2 i hC m hm
          cases (show s.procs[m]? = some y from hy).symm.trans hy'
          have hm' : sid.2 i = some m := hm
          refine ⟨⟨y, member_iff.2 ⟨m, hm, hy, z1, z2.trans (congrArg Prod.fst hs), y1⟩, y2⟩, ?_⟩
          rw [hm']
          have := (P.honest m y hy).2.2.2.1 _ y1 k y2
          rwa [z2, hs] at this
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
theorem reaches_of (hN : Natural) : Reaches := fun _ _ G _ _ _ _ =>
  ⟨fun _ _ h => ⟨h.extends, h.extends.lucky⟩, fun _ h =>
    have K := skel_of_natural hN G
    basic_of K (h.both K).1 (h.both K).2⟩
end Gyre.Engine
