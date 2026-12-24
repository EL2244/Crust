import Common.Tools.Prog
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Whole.Committees.KeyEarlyNotes
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Ring
open Classical Finset Function
variable {G : Setup} {T : Kinds} {N : Hosts G}

structure Look (G : Setup) (T : Kinds) where
  (born : ℕ → Option (Party G × Moulin.Engine.Task G)) (rid : ℕ → Option T.Sid) (gates : ℕ → Option (Moulin.Engine.Task G))
def Look.Is (m : Look G T) (c : ℕ) (j : Party G) (t : Moulin.Engine.Task G) (r : T.Sid) : Prop := m.born c = some (j, t) ∧ m.rid c = some r
inductive Went (m : Look G T) : Option (Aim G T) → Done T → Look G T → Prop
  | still {a done} : done ≠ .started → (∀ no, done ≠ .gated no) → (∀ b ∈ a, ∀ r l, b.step = .first r l → ∀ n d y, done ≠ .echo n d y) →
      Went m a done m
  | started {b} : b.step = .start → m.rid b.run = none →
      Went m (some b) .started { m with born := update m.born b.run (some (b.seat, b.task)) }
  | first {b r l n d y} : b.step = .first r l → m.rid b.run = none → (∀ c t, ¬ m.Is c b.seat t r) →
      Went m (some b) (.echo n d y) { m with rid := update m.rid b.run (some r) }
  | gated {b d y no} : b.step = .test (.inl .final) d y → m.gates no = none →
      Went m (some b) (.gated no) { m with gates := update m.gates no (some b.task) }
def Clean (v : Vault N T) (h : ℕ) : Prop := ∃ x, v.keys[h]? = some (false, x)
def Agreed (u : Notes N T) (v : Vault N T) (w : T.Sid ⊕ ℕ) (P : Finset (Party G)) : Prop :=
  ∀ a ∈ P, (u.rings (w, a)).isSome ∧ ∀ b ∈ P.erase a, v.key (u.key w a b) = v.key (u.key w b a) ∧ Clean v (u.key w a b)
def Hosted (host : Party G → Option (Host N)) (s : Use N) : Prop := (host s.sender).isSome ∧ host s.receiver = some s.slot.1
def More (v v' : Vault N T) : Prop := v.keys <+: v'.keys ∧ v'.host = v.host
theorem More.refl (v : Vault N T) : More v v := ⟨List.prefix_rfl, rfl⟩
theorem More.trans {v v' v'' : Vault N T} (h : More v v') (h' : More v' v'') : More v v'' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
structure Inv (u : Notes N T) (m : Look G T) (v : Vault N T) : Prop where
  rid : u.rid = m.rid
  own : ∀ c j t, m.born c = some (j, t) → ∀ i ∉ G.C, Keyed t j i → ∃ s, u.own c i = some (.inl s) ∧ Hosted u.host s
  ring : ∀ r j, (u.rings (.inl r, j)).isSome ↔ ∃ c t, m.Is c j t r
  clean : ∀ c j t r, m.Is c j t r → ∀ i ∉ G.C, Keyed t j i → Clean v (u.key (.inl r) j i)
  records : ∀ no, ∀ t ∈ m.gates no, Agreed u v (.inr no) (t.new \ G.C)
  fresh : ∀ no a, m.gates no = none → u.rings (.inr no, a) = none
  host : u.host = v.host
variable {u u' : Notes N T} {m : Look G T} {v v' : Vault N T} {w w' : T.Sid ⊕ ℕ} {P : Finset (Party G)}

theorem Clean.more {h} (hc : Clean v h) (hp : More v v') : Clean v' h ∧ v'.key h = v.key h := by
  obtain ⟨x, hx⟩ := hc
  have hl := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨l, e⟩ := hp.1
  have e' : v'.keys[h]? = v.keys[h]? := by rw [← e, List.getElem?_append_left hl]
  exact ⟨⟨x, e'.trans hx⟩, by simp only [Vault.key, List.getD_eq_getElem?_getD, e']⟩
theorem Agreed.more (h : Agreed u v w P) (hp : More v v') : Agreed u v' w P := fun a ha => ⟨(h a ha).1, fun b hb => by
  obtain ⟨e, c⟩ := (h a ha).2 b hb
  have c' := ((h b (mem_of_mem_erase hb)).2 a (mem_erase.2 ⟨(ne_of_mem_erase hb).symm, ha⟩)).2
  exact ⟨by rw [(c.more hp).2, (c'.more hp).2, e], (c.more hp).1⟩⟩
theorem Inv.more (h : Inv u m v) (hp : More v v') : Inv u m v' :=
  { h with
    clean := fun c j t r hc i hi hk => ((h.clean c j t r hc i hi hk).more hp).1, records := fun no t ht => (h.records no t ht).more hp
    host := h.host.trans hp.2.symm }
theorem Agreed.congr (h : Agreed u v w P) (e : ∀ a ∈ P, u'.rings (w', a) = u.rings (w, a)) : Agreed u' v w' P := fun a ha => by
  have key {a} (ha : a ∈ P) (b) : u'.key w' a b = u.key w a b := by simp only [Notes.key, e a ha]
  exact ⟨e a ha ▸ (h a ha).1, fun b hb => by rw [key ha, key (mem_of_mem_erase hb)]; exact (h a ha).2 b hb⟩

theorem Inv.dropped (h : Inv u m v) (l : List ℕ) : Inv { u with out := l } m v := { h with }
theorem Inv.started (h : Inv u m v) {c j t own used} (hn : m.rid c = none)
    (ho : ∀ i ∉ G.C, Keyed t j i → ∃ s, own i = some (.inl s) ∧ Hosted u.host s) :
    Inv { u with own := update u.own c own, used := used } { m with born := update m.born c (some (j, t)) } v := by
  have is : Look.Is { m with born := update m.born c (some (j, t)) } = m.Is := by
    funext c' j' t' r
    by_cases e : c' = c
    · subst e; simp [Look.Is, hn]
    · simp only [Look.Is, update_of_ne e]
  refine { h with ring := is ▸ h.ring, clean := is ▸ h.clean, own := fun c' j' t' hc => ?_ }
  by_cases e : c' = c
  · subst e
    cases (update_self ..).symm.trans hc
    simpa only [update_self] using ho
  · simpa only [update_of_ne e] using h.own c' j' t' ((update_of_ne e ..).symm.trans hc)
theorem Inv.first (h : Inv u m v) {c j t r} {ring : Party G → ℕ} (hb : m.born c = some (j, t)) (hn : m.rid c = none)
    (new : ∀ c t, ¬ m.Is c j t r) (hr : ∀ i ∉ G.C, Keyed t j i → Clean v (ring i)) :
    Inv { u.keep (.inl r) (update (fun _ => none) j (some ring)) with rid := update u.rid c (some r) }
      { m with rid := update m.rid c (some r) } v := by
  have is {c' j' t' r'} : Look.Is { m with rid := update m.rid c (some r) } c' j' t' r' ↔
      m.Is c' j' t' r' ∨ c' = c ∧ j' = j ∧ t' = t ∧ r' = r := by
    by_cases e : c' = c
    · subst e; simp [Look.Is, hn, hb, and_assoc, eq_comm]
    · simp [Look.Is, e]
  have none' : u.rings (.inl r, j) = none := Option.not_isSome_iff_eq_none.1 fun e => let ⟨c, t, hc⟩ := (h.ring r j).1 e; new c t hc
  generalize hu : ({ u.keep (.inl r) (update (fun _ => none) j (some ring)) with
    rid := update u.rid c (some r) } : Notes N T) = u'
  have mine : u'.rings (.inl r, j) = some ring := by rw [← hu]; simp [Notes.keep, none']
  have other {y} (hy : y ≠ (.inl r, j)) : u'.rings y = u.rings y := by
    rw [← hu]
    obtain ⟨w, i⟩ := y
    by_cases e : w = .inl r
    · subst e
      have : i ≠ j := by rintro rfl; exact hy rfl
      simp [Notes.keep, this]
    · exact Notes.keep_ne e
  refine ⟨by rw [← hu, h.rid], by rw [← hu]; exact h.own, fun r' j' => ?_, fun c' j' t' r' hc i hi hk => ?_,
    fun no t ht => (h.records no t ht).congr fun a _ => other nofun, fun no a hl => (other (y := (.inr no, a)) nofun).trans (h.fresh no a hl),
    by rw [← hu]; exact h.host⟩
  · by_cases e : ((.inl r', j') : (T.Sid ⊕ ℕ) × Party G) = (.inl r, j)
    · cases e; exact ⟨fun _ => ⟨c, t, is.2 (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩, fun _ => by rw [mine]; rfl⟩
    · rw [other e, h.ring]
      exact ⟨fun ⟨c, t, hc⟩ => ⟨c, t, is.2 (.inl hc)⟩, fun ⟨c, t, hc⟩ =>
        ⟨c, t, (is.1 hc).resolve_right fun ⟨_, e1, _, e2⟩ => e (by rw [e1, e2])⟩⟩
  · obtain hc | ⟨-, rfl, rfl, rfl⟩ := is.1 hc
    · rw [Notes.key_congr (other fun e => by cases e; exact new _ _ hc)]
      exact h.clean _ _ _ _ hc i hi hk
    · rw [Notes.key, mine]; exact hr i hi hk
theorem Inv.gated (h : Inv u m v) {t : Moulin.Engine.Task G} {r n} (hn : m.gates n = none) (ha : Agreed u v (.inl r) (t.new \ G.C)) :
    Inv (u.keep (.inr n) fun i => if i ∈ t.new then u.rings (.inl r, i) else none) { m with gates := update m.gates n (some t) } v := by
  have run (r' a) : (u.keep (.inr n) fun i => if i ∈ t.new then u.rings (.inl r, i) else none).rings (.inl r', a) =
    u.rings (.inl r', a) := Notes.keep_ne nofun
  refine { h with
    ring := fun r' j => run r' j ▸ h.ring r' j, clean := fun c j t' r' hc i => ?_
    records := fun no t' ht => ?_, fresh := fun no a hl => ?_ }
  · rw [Notes.key_congr (run r' j)]; exact h.clean c j t' r' hc i
  · by_cases e : no = n
    · subst e
      cases (update_self ..).symm.trans ht
      exact ha.congr fun a ha => (Notes.keep_none (h.fresh _ a hn)).trans (if_pos (mem_sdiff.1 ha).1)
    · exact (h.records no t' ((update_of_ne e ..).symm.trans ht)).congr fun a _ => Notes.keep_ne fun e' => e (Sum.inr.inj e')
  · have e : no ≠ n := by rintro rfl; cases (update_self ..).symm.trans hl
    exact (Notes.keep_ne fun e' => e (Sum.inr.inj e')).trans (h.fresh no a ((update_of_ne e ..).symm.trans hl))
theorem Inv.seated (h : Inv u m v) (k : Party G → Option (Host N)) :
    Inv { u with host := fun j => (u.host j).or (k j) } m { v with host := fun j => (v.host j).or (k j) } :=
  { h with
    host := by dsimp only; rw [h.host]
    own := fun c j t hc i hi hk => by
      obtain ⟨s, e, h1, h2⟩ := h.own c j t hc i hi hk
      obtain ⟨b, h1⟩ := Option.isSome_iff_exists.1 h1
      exact ⟨s, e, by simp [h1], by simp [h2]⟩ }
theorem Inv.agreed (h : Inv u m v) {t : Moulin.Engine.Task G} {r} (hc : ∀ a ∈ t.new \ G.C, ∃ c, m.Is c a t r)
    (he : ∀ a b, a < b → a ∈ t.new \ G.C → b ∈ t.new \ G.C → Clean v (u.key (.inl r) a b) → Clean v (u.key (.inl r) b a) →
      v.key (u.key (.inl r) a b) = v.key (u.key (.inl r) b a)) : Agreed u v (.inl r) (t.new \ G.C) := by
  have clean {a b} (ha : a ∈ t.new \ G.C) (hb : b ∈ t.new \ G.C) (ne : b ≠ a) : Clean v (u.key (.inl r) a b) :=
    let ⟨c, hc⟩ := hc a ha
    h.clean c a t r hc b (mem_sdiff.1 hb).2 ⟨ne, mem_union_right _ (mem_sdiff.1 hb).1, .inl (mem_sdiff.1 hb).1⟩
  refine fun a ha => ⟨let ⟨c, hc⟩ := hc a ha; (h.ring r a).2 ⟨c, t, hc⟩, fun b hb => ?_⟩
  obtain ⟨ne, hb⟩ := mem_erase.1 hb
  refine ⟨?_, clean ha hb ne⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  exacts [(he b a lt hb ha (clean hb ha ne.symm) (clean ha hb ne)).symm, he a b lt ha hb (clean ha hb ne) (clean hb ha ne.symm)]
end MoulinUnaided.Whole.Pairwise.OnHosts.Ring
