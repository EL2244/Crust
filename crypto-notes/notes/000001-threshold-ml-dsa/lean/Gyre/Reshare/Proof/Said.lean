import Gyre.Engine.Proof.Said
import Gyre.Reshare.Proof.Took
import Gyre.Engine.Proof.Natural
/-! # The invariant that needs no algebra -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s s' : State p}

/-- The skeleton is the image of every member's place in its program. -/
def Skel (p : Setup) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) : Prop := ∀ (ω : Coins p) s sid j V,
  skeleton Γ H E sid V = ((node Γ H E ω s sid j V).1.map fun _ => (), (node Γ H E ω s sid j V).2)
theorem program_forget (G : Γ.Good) (n : ℕ) (a : Vec 5 Fq) (τ : ℕ → Fq) (k : Kind p) :
    program Γ H E n (0 : Vec 5 PUnit) 0 k = (program Γ H E n a τ k).map fun _ => () := by
  cases k with
  | keygen c => exact programIn_map (p := p) (forget Fq) G H E n a τ .keygen
  | sign name w B => exact programIn_map (p := p) (forget Fq) G H E n a τ (.sign ⟨fun _ => none, [], name.key.1, name.key.2⟩ w B)
  | reshare old new =>
    unfold program
    dsimp only
    split
    · simp only [Plan.map]
      congr 4
      refine List.ext_getElem ?_ fun _ _ _ => rfl
      rw [List.length_map, List.length_flatMap, List.length_flatMap]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      rw [gift, gift, List.length_ofFn, List.length_ofFn]
    · rfl
theorem skel (G : Γ.Good) : Skel p Γ H E := by
  intro ω s sid j V
  rcases V with _ | ⟨e, V⟩
  · rfl
  cases e
  case dealt D h =>
    unfold skeleton node
    dsimp only
    rw [program_forget G, Plan.run_map]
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
    ∀ m ∈ sid.1.name, (s.stored j m).isSome := by
  obtain ⟨n, a, b, c, d, e⟩ := member_iff.1 h
  intro m ht
  exact c ▸ (P.honest n x b).2.2.2.2.1 m (d ▸ ht)
theorem Procs.took' (P : Procs Γ H E ω s) {sid j x V e} (h : s.member sid j = some x) (hV : V ++ [e] <+: x.view) :
    Took Γ H E ω s sid j V e := by
  obtain ⟨n, a, -, rfl, d⟩ := member_acts h
  exact d ▸ P.took n x _ a V e hV

/-- The content of a statement. -/
def Says (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s : State p) (j : Party p) (sid : Sid p)
    (y : Statement p) : Prop := ∃ x, s.member sid j = some x ∧ match y with
  | .vouch V => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 = 2
  | .shares V v => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ) ∧
      if sid.1.kind matches .reshare .. then v = [] else v = (node Γ H E ω s sid j V).1.front.2.1
  | .vote => x.halted ∧ (skeleton Γ H E sid x.view).2 = false
theorem Says.mono (P : Procs Γ H E ω s) (e : Extends s s') {j sid y} (h : Says Γ H E ω s j sid y) : Says Γ H E ω s' j sid y := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨x', hx', g⟩ := e.member hx
  refine ⟨x', hx', ?_⟩
  cases y with
  | vouch V => exact ⟨h.1.trans g.2.2.2.1, h.2⟩
  | shares V v => exact ⟨h.1.trans g.2.2.2.1, h.2.1, by rw [e.node (P.holds hx)]; exact h.2.2⟩
  | vote => exact ⟨(g.2.2.2.2 h.1).1, by rw [(g.2.2.2.2 h.1).2]; exact h.2⟩
/-- How a share came onto the disk. -/
def Kept (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s : State p) (j : Party p) (v : Vec 5 Fq) (name : Name p) : Prop :=
  match name with
  | .born _ _ _ V rho t => name.sid ∈ s.born ∧ ∃ x, s.member name.sid j = some x ∧ x.view = V ∧
      (node Γ H E ω s name.sid j V).1 = .store rho t v
  | .moved old new _ _ V => j ∉ p.C ∧ j ∈ new.members ∧ name.sid.1.Ok ∧
      ∃ (J : Finset (Party p)) (P : Fin (5 * 256) → Poly p), J ⊆ old.com.members ∧ 2 * old.com.f + 1 ≤ #J ∧
        (∀ i ∈ J, i ∈ p.C ∨ (i, name.sid, .shares V []) ∈ s.said) ∧ (∀ k, old.com.cut (P k) = P k) ∧
        (∀ k, ∀ i ∈ J, i ∉ p.C → old.com.at (P k) i = (slice (node Γ H E ω s name.sid i V).1.sent j).getD k 0) ∧
        v = fun k => P k 0
theorem Task.Plain.says {x : Task p} (h : x.Plain) {a b : Prop} (hb : b) : if x.kind matches .reshare .. then a else b := by
  rcases hk : x.kind with _ | _ | ⟨o, n⟩
  · simpa using hb
  · simpa using hb
  · exact absurd hk (h o n)
structure Logs (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s : State p) : Prop where
  said : ∀ j sid y, (j, sid, y) ∈ s.said → Says Γ H E ω s j sid y
  stored : ∀ j name v, (j, name, v) ∈ s.disk → Kept Γ H E ω s j v name
  nodup : (s.first.map fun y => (y.1, y.2.1)).Nodup
  first : ∀ sid V k, (sid, V, k) ∈ s.first → (skeleton Γ H E sid V).2 = true ∧
    k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, (j, sid, .shares V v) ∈ s.said
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → sid.1.com.T ≤ s.count sid .vote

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
      v = c.front.2.1 → x.task.Plain → Says Γ H E ω s' x.party (x.task, M) (.shares x.view v) := fun hA hn h1 h2 h3 =>
    Says.mono P e ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ _, hn]; exact h1, h3.says (by rw [hn]; exact h2)⟩
  have pl : ∀ {x : Proc p} {M v note k l}, node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, l) → x.task.Plain :=
    fun {x M _ _ _ _} hn old new hk => (reshare_node Γ H E ω s (x.task, M) x.party x.view hk).1 (by rw [hn]; rfl)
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
  | give n x M v k old new hA h1 hk h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨Says.mono P e ⟨_, P.member hA, List.prefix_rfl, by rw [K.kind ω s _ x.party, h2]; simp [Plan.front], by simp [hk]⟩,
        by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
    · exact .inl hy
  | showOpen n x M v note k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl (pl h2), by rintro _ _ ⟨⟩ hl; exact absurd hl (op h2)⟩
    · exact .inl hy
  | tellOpen n x M v k hA h1 h3 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl h3, by rintro _ _ ⟨⟩ hl; exact absurd hl (op h2)⟩
    · exact .inl hy
  | showLocked n x M v note k hA h1 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl (pl h2), by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
    · exact .inl hy
  | tellLocked n x M v k hA h1 h3 h2 =>
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
      exact .inr ⟨sh hA h2 (by simp [Plan.front]) rfl h3, by rintro _ _ ⟨⟩ _; exact mark_has ..⟩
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
  | give n x M v k old new hA h1 hk h2 =>
    refine (mem_mark hy).imp id fun h => ?_
    cases h
    exact ⟨by rw [K.locked ω s _ x.party]; exact (reshare_node Γ H E ω s (x.task, M) x.party x.view hk).2 (by rw [h2]; rfl),
      by rw [K.note ω s _ x.party, h2]; rfl, _, _, List.mem_cons_self⟩
  | tellLocked n x M v k hA h1 _ h2 =>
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
  · have nd : ∀ {sid V i}, i ∉ p.C → i ∈ p.C ∨ (i, sid, .shares V []) ∈ s.said → node Γ H E ω s' sid i V = node Γ H E ω s sid i V :=
      fun hi hv => by
        obtain ⟨x, hx, -⟩ := L.said _ _ _ (hv.resolve_left hi)
        exact e.node (P.holds hx) _
    have old : ∀ j name v, (j, name, v) ∈ s.disk → Kept Γ H E ω s' j v name := by
      intro j name v hd
      have hK := L.stored j name v hd
      cases name
      case moved =>
        obtain ⟨a, b, c, J, Q, e1, e2, e3, e4, e5, e6⟩ := hK
        exact ⟨a, b, c, J, Q, e1, e2, fun i hi => (e3 i hi).imp id fun m => e.said.subset m, e4,
          fun k i hi hC => by rw [nd hC (e3 i hi)]; exact e5 k i hi hC, e6⟩
      obtain ⟨a, x, hx, b, c⟩ := hK
      obtain ⟨x', hx', g⟩ := e.member hx
      refine ⟨e.born a, x', hx', ?_, by rw [e.node (by simp [Name.sid, Task.name])]; exact c⟩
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
        obtain ⟨⟨c, ht⟩, hl⟩ := store_locked Γ H E ω s _ _ _ h2 h4
        dsimp only at ht
        have hsaid := h3.own.2.resolve_left (P.honest n x hA.proc).1
        obtain ⟨k', hk'⟩ := L.released _ _ _ _ hsaid (by rw [K.locked ω s _ x.party]; exact hl)
        have hne : x.view ≠ [] := fun h0 => by rw [h0] at h2; cases h2
        have hs : (Name.born x.task.com x.task.rows M (x.view ++ [.shown (Q.map (· 0))]) rho t).sid = (x.task, M) := by
          rcases x with ⟨_, ⟨_, _⟩, _⟩
          cases ht
          rfl
        unfold Kept
        dsimp only
        rw [hs]
        refine ⟨e.born (mem_born.2 ⟨⟨c, ht⟩, _, _, hk'⟩), { x with view := x.view ++ [.shown (Q.map (· 0))] }, ?_, rfl, ?_⟩
        · refine member_iff.2 ⟨n, ((P.honest n x hA.proc).2.2.2.2.2 M hA.joined).1, ?_, rfl, rfl, hA.joined⟩
          exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hA.proc).1
        · rw [e.node (by simp [Task.name, ht]), node_snoc hne, h2, Plan.after_eq]
          simp only [Plan.pre, h4, Plan.settle]
    | receive j' sid V J w o new hR =>
      rcases List.mem_append.1 hd with hd | hd
      · exact old _ _ _ hd
      · cases List.mem_singleton.1 hd
        have hs : (Name.moved o new sid.1.rows sid.2 V).sid = sid := by
          have := hR.kind
          rcases sid with ⟨⟨_, _⟩, _⟩
          cases this
          rfl
        have hf := epsilon_spec hR.fit
        unfold Kept
        dsimp only
        rw [hs]
        refine ⟨hR.honest, hR.member, hR.ok, J, _, hR.sub, hR.card, hR.valid,
          fun k => (hf k).1, fun k i hi hC => ?_, rfl⟩
        rw [nd hC (hR.valid i hi), (hf k).2 i hi, if_neg hC]
    | _ => exact old _ _ _ hd
  · cases h with
    | showLocked => exact nodup_mark L.nodup
    | give => exact nodup_mark L.nodup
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
    have old : (j, sid) ∈ s.disclosed → sid.1.com.T ≤ s'.count sid .vote := fun o => (L.disclosed _ _ o).trans (e.count _ _)
    cases h with
    | disclose n x M hA h1 h2 =>
      rcases List.mem_cons.1 hy with hy | hy
      · cases hy; exact h2
      · exact old hy
    | _ => exact old hy
theorem Reached.both (K : Skel p Γ H E) (h : Reached Γ H E ω s) : Procs Γ H E ω s ∧ Logs Γ H E ω s := by
  induction h with
  | refl => exact ⟨⟨by simp [State.empty], by simp [State.empty], fun n x M hA => by cases hA.proc⟩, by constructor <;> simp [State.empty]⟩
  | tail _ h ih => exact ⟨ih.1.change (change_of_next _ _ _ _ h), ih.2.change K ih.1 (change_of_next _ _ _ _ h)⟩

theorem basic_of (K : Skel p Γ H E) (P : Procs Γ H E ω s) (L : Logs Γ H E ω s) : Basic Γ H E ω s where
  honest n x hx := by
    obtain ⟨a, b, c, -, -, g⟩ := P.honest n x hx
    exact ⟨a, b, (P.ok n x hx).1, (P.ok n x hx).2, c, fun M hM => ⟨P.member ⟨hx, hM⟩, g M hM⟩⟩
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
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 c.1
          refine ⟨c.2, v, hv, mem_filter.2 ⟨mem_univ _, hj ▸ a, by rw [hn]; rfl, ?_⟩⟩
          have hk' : h i = some k := hk
          simpa only [pointsOf, hk', Option.bind_some, hv] using d
        · rw [if_neg hC] at c ⊢
          obtain ⟨m, hm, y, hy, y1, y2⟩ := c
          obtain ⟨y', hy', z1, z2⟩ := (g _ hA.joined).2.2.2.2 i hC m hm
          cases (show s.procs[m]? = some y from hy).symm.trans hy'
          have hm' : sid.2 i = some m := hm
          refine ⟨⟨y, member_iff.2 ⟨m, hm, hy, z1, z2.trans (congrArg Prod.fst hs), y1⟩, y2⟩, ?_⟩
          rw [hm']
          have := (P.honest m y hy).2.2.2.1 _ y1 k y2
          rwa [z2, hs, show x.task = sid.1 from congrArg Prod.fst hs] at this
      · rw [if_neg hi] at this ⊢; exact this
    all_goals simp [Took, node] at ht
  said := L.said
  echoed sid j x V hx hV := (P.took' hx hV).2.2
  shown sid j x V o hx hV := by
    obtain ⟨v, note, k, Q, -, b, c⟩ := P.took' hx hV
    exact ⟨Q, c, b.cut, b.many⟩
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
  stored j name v h := by have := L.stored j name v h; cases name <;> exact this
  holds x hx := by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    exact (P.honest n x hn).2.2.2.2.1
  first := ⟨L.nodup, L.first⟩
  released := L.released
  disclosed := L.disclosed
theorem reaches : Reaches := fun _ _ G _ _ _ =>
  ⟨fun _ _ h => ⟨h.extends, h.extends.lucky⟩, fun _ h => basic_of (skel G) (h.both (skel G)).1 (h.both (skel G)).2⟩
end Gyre.Reshare
