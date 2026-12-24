import MoulinUnaided.Proof.Shared.LinkWitMoves
open Moulin.Engine MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open MoulinUnaided.Whole.KeyStore (Source)
variable {G : Setup} (D : Finset (Fin 256)) (gate : ℕ → ℕ)
abbrev Ledger (G : Setup) := Whole.CrsLayer.Book G (ComKeys G)
def moment : Source → ℕ | .string _ n => n | _ => 0
def Fit (v : Ledger G) (t : Moulin.Engine.Task G) : Prop := ∃ x ∈ v.source D gate t, moment x = 0
def Track (v : Ledger G) (c : ℕ) (a : Run G) (es : List (Option Echo)) : Prop := a.party ∈ a.dg.1.old →
  (∃ l l', es = l ++ some .two :: l' ∧ l'.length = 3 ∧ some .two ∉ l') ∨ some .two ∉ es ∧ ∃ i, i + es.length = 3 ∧
    ∃ r ∈ a.dg.2[i]?, v.totals.lookup c = some (∑ j ∈ a.dg.1.old, piece (r.aux j))
structure Fine (v : Ledger G) (c : ℕ) (a : Run G) : Prop where
  live : ∀ e k, a.wait = some (e, k) → a.kept = none ∧ ∃ es, (∀ r, ∃ Post, Obeys (a.party ∈ a.dg.1.old) (k r).run es Post) ∧
    Once es ∧ (∀ n, some n ∈ es → (v.notes.kept.lookup (c, number n)).isSome) ∧
    (a.party ∈ a.dg.1.old → (v.totals.lookup c).isSome ∨ e = some .two ∨ some .two ∈ es) ∧ Track v c a (e :: es)
  ring : a.wait.isSome ∨ a.kept.isSome ∨ a.dg.2 ≠ [] → ∃ x ∈ v.source D gate a.dg.1, moment x = 0 ∧ v.rings.lookup c = some ⟨x, 0, 0, 0⟩
  total : a.kept.isSome → a.party ∈ a.dg.1.old → (v.totals.lookup c).isSome
  sum : a.kept.isSome → Track v c a []
def Lead (l : List (Run G)) (c : ℕ) : Prop := ∃ a ∈ l[c]?, a.Leads
def Twice (l : List (Run G)) : Prop := ∃ c c', c ≠ c' ∧ Lead l c ∧ Lead l c'
def Noted (l : List (Run G)) (v : Ledger G) (t : Moulin.Engine.Task G) (x : Option (ℕ × Piece × ℕ)) : Prop := ∃ c n : ℕ, ∃ a ∈ l[c]?,
  a.dg.1 = t ∧ a.kept.isSome ∧ a.Leads ∧ (x = t.to.bind fun r => (v.totals.lookup c).map (r, ·, n)) ∧ (n = 0 ∨ Twice l)
structure Sound (l : List (Run G)) (v : Ledger G) (ts : List (Moulin.Engine.Task G)) : Prop where
  runs : ∀ (c : ℕ) (a : Run G), l[c]? = some a → Fine D gate v c a
  leads : v.leads ≤ l.countP fun a => a.Leads ∧ a.dg.1.to.isSome
  moments : ∀ c ∈ v.moments, Lead l c
  gates : List.Forall₂ (Noted l v) ts v.gates
variable {D gate} {l l' : List (Run G)} {v v' : Ledger G} {ts : List (Moulin.Engine.Task G)} {c : ℕ} {a a' : Run G} {t : Moulin.Engine.Task G}
theorem source_grows (h : v.gates <+: v'.gates) {x} (hx : x ∈ v.source D gate t) : x ∈ v'.source D gate t := by
  have held (home no : ℕ) (hx : x ∈ (v.gates[gate no]?.join.filter (·.1 = home)).map fun y => Source.string y.2.1 y.2.2) :
      x ∈ (v'.gates[gate no]?.join.filter (·.1 = home)).map fun y => Source.string y.2.1 y.2.2 := by
    obtain ⟨r, e⟩ := h
    rcases hg : v.gates[gate no]? with _ | y
    · rw [hg] at hx; cases hx
    · rwa [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1]
  obtain ⟨_ | _ | _⟩ := t
  · exact hx
  · exact held _ _ hx
  · simp only [Book.source] at hx ⊢
    split at hx
    · rw [if_pos ‹_›]; exact held _ _ hx
    · cases hx
theorem Fine.keep (h : Fine D gate v c a) (h1 : ∀ n, v'.notes.kept.lookup (c, n) = v.notes.kept.lookup (c, n))
    (h2 : v'.rings.lookup c = v.rings.lookup c) (h3 : v'.totals.lookup c = v.totals.lookup c) (h4 : v.gates <+: v'.gates) :
    Fine D gate v' c a :=
  ⟨fun e k hw => by simpa only [h1, h3, Track] using h.live e k hw,
    fun hw => (h.ring hw).imp fun _ h => ⟨source_grows h4 h.1, h.2.1, h2 ▸ h.2.2⟩, h3 ▸ h.total,
    by simpa only [h3, Track] using h.sum⟩
def Stays (l l' : List (Run G)) : Prop := ∀ (c : ℕ) (a : Run G), l[c]? = some a → ∃ a' : Run G, a' ∈ l'[c]? ∧ (a.Leads → a'.Leads) ∧ (a.kept.isSome → a' = a)
theorem Lead.stays (h : Lead l c) (s : Stays l l') : Lead l' c :=
  let ⟨a, ha, p⟩ := h; let ⟨a', ha', q, _⟩ := s c a ha; ⟨a', ha', q p⟩
theorem kept_stays (h : List.Forall₂ (Noted l v) ts v.gates) (s : Stays l l')
    (e : ∀ (c : ℕ) (a : Run G), l[c]? = some a → a.kept.isSome → v'.totals.lookup c = v.totals.lookup c) : List.Forall₂ (Noted l' v') ts v.gates :=
  h.imp fun _ _ ⟨c, n, a, ha, h1, h2, h3, h4, h5⟩ => by
    obtain ⟨a', ha', -, q⟩ := s c a ha
    obtain rfl := q h2
    exact ⟨c, n, a', ha', h1, h2, h3, e c _ ha h2 ▸ h4, h5.imp_right fun ⟨c, c', ne, p, p'⟩ => ⟨c, c', ne, p.stays s, p'.stays s⟩⟩
structure Near (c : ℕ) (p : Prop) (v v' : Ledger G) : Prop where
  kept : ∀ c' ≠ c, ∀ n, v'.notes.kept.lookup (c', n) = v.notes.kept.lookup (c', n)
  totals : ∀ c' ≠ c, v'.totals.lookup c' = v.totals.lookup c'
  same : v'.rings = v.rings ∧ v'.gates = v.gates ∧ v'.leads = v.leads
  moments : ∀ c' ∈ v'.moments, c' ∈ v.moments ∨ c' = c ∧ p
theorem Near.refl {p} : Near c p v v := ⟨fun _ _ _ => rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, fun _ => .inl⟩
theorem Sound.set (S : Sound D gate l v ts) (ha : l[c]? = some a) (hk : a.kept = none) (e1 : a'.party = a.party)
    (e2 : a'.dg.1 = a.dg.1) (f : Fine D gate v' c a') (n : Near c a.Leads v v') : Sound D gate (l.set c a') v' ts := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have ld : a'.Leads ↔ a.Leads := by rw [Run.Leads, Run.Leads, e1, e2]
  have s : Stays l (l.set c a') := fun c' b hb => by
    by_cases e : c = c'
    · subst e
      cases ha.symm.trans hb
      exact ⟨a', List.getElem?_set_self lt, ld.2, by simp [hk]⟩
    · exact ⟨b, (List.getElem?_set_ne e).trans hb, id, fun _ => rfl⟩
  refine ⟨fun c' b hb => ?_, ?_, fun c' h => (n.moments c' h).elim (fun h => (S.moments c' h).stays s)
    fun h => by rw [h.1]; exact ⟨a', List.getElem?_set_self lt, ld.2 h.2⟩, n.same.2.1 ▸ kept_stays S.gates s fun c' b hb h => n.totals c' ?_⟩
  · by_cases e : c = c'
    · subst e
      cases (List.getElem?_set_self lt).symm.trans hb
      exact f
    · exact (S.runs c' b ((List.getElem?_set_ne e).symm.trans hb)).keep (n.kept c' (Ne.symm e)) (by rw [n.same.1])
        (n.totals c' (Ne.symm e)) (n.same.2.1 ▸ List.prefix_rfl)
  · have := List.countP_set (p := fun a : Run G => a.Leads ∧ a.dg.1.to.isSome) (a := a') lt
    rw [(List.getElem?_eq_some_iff.1 ha).2] at this
    have le : (if decide (a.Leads ∧ a.dg.1.to.isSome) then 1 else 0) ≤ l.countP fun a => a.Leads ∧ a.dg.1.to.isSome := by
      split
      · exact List.countP_pos_iff.2 ⟨a, List.mem_of_getElem? ha, ‹_›⟩
      · exact Nat.zero_le _
    rw [this, n.same.2.2, e2, show decide (a'.Leads ∧ a.dg.1.to.isSome) = decide (a.Leads ∧ a.dg.1.to.isSome) by rw [decide_eq_decide, ld], Nat.sub_add_cancel le]
    exact S.leads
  · rintro rfl
    cases ha.symm.trans hb
    simp [hk] at h
theorem Sound.push (S : Sound D gate l v ts) (f : Fine D gate v' l.length a')
    (h1 : ∀ c ≠ l.length, (∀ n, v'.notes.kept.lookup (c, n) = v.notes.kept.lookup (c, n)) ∧ v'.rings.lookup c = v.rings.lookup c)
    (h2 : v'.totals = v.totals ∧ v'.gates = v.gates ∧ v'.moments = v.moments)
    (h3 : v'.leads ≤ v.leads + if a'.Leads ∧ a'.dg.1.to.isSome then 1 else 0) : Sound D gate (l ++ [a']) v' ts := by
  have s : Stays l (l ++ [a']) := fun c b hb =>
    ⟨b, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1).trans hb, id, fun _ => rfl⟩
  refine ⟨fun c b hb => ?_, ?_, fun c h => (S.moments c (h2.2.2 ▸ h)).stays s, h2.2.1 ▸ kept_stays S.gates s fun _ _ _ _ => by rw [h2.1]⟩
  · by_cases e : c = l.length
    · subst e
      cases List.getElem?_concat_length.symm.trans hb
      exact f
    · have lt : c < l.length := by
        have := (List.getElem?_eq_some_iff.1 hb).1
        rw [List.length_append, List.length_singleton] at this
        omega
      exact (S.runs c b ((List.getElem?_append_left lt).symm.trans hb)).keep (h1 c e).1 (h1 c e).2 (by rw [h2.1])
        (h2.2.1 ▸ List.prefix_rfl)
  · rw [List.countP_append, List.countP_singleton]
    simp only [decide_eq_true_eq]
    exact h3.trans (Nat.add_le_add_right S.leads _)
theorem Sound.pass (S : Sound D gate l v ts) (ha : l[c]? = some a) (hk : a.kept.isSome) (hl : a.Leads) :
    Sound D gate l { v with gates := v.gates ++ [a.dg.1.to.bind fun r => (v.totals.lookup c).map fun s => (r, s, v.moments.idxOf c)] }
      (ts ++ [a.dg.1]) := by
  refine ⟨fun c b hb => (S.runs c b hb).keep (fun _ => rfl) rfl rfl (List.prefix_append _ _), S.leads, S.moments,
    List.rel_append S.gates (.cons ⟨c, _, a, ha, rfl, hk, hl, rfl, ?_⟩ .nil)⟩
  rcases hm : v.moments with _ | ⟨x, m⟩
  · exact .inl rfl
  by_cases e : x = c
  · exact .inl (e ▸ List.idxOf_cons_self)
  · exact .inr ⟨x, c, e, S.moments x (hm ▸ List.mem_cons_self), a, ha, hl⟩
def land (a : Run G) : Halt G → Run G | .inl none => { a with wait := none } | r => landed a r
theorem put_runs (w : World G) (r : Halt G) : (put w c a r).runs = w.runs.set c (land a r) := by
  rcases r with (_ | _) | _ <;> rfl
theorem land_seat (r : Halt G) : (land a r).party = a.party ∧ (land a r).dg = a.dg := by
  rcases r with (_ | _) | _ <;> exact ⟨rfl, rfl⟩
theorem fine_land {r : Halt G} {es Post} (hk : a.kept = none) (h : Stop.Obeys (a.party ∈ a.dg.1.old) r es Post) (o : Once es)
    (h1 : ∀ e es', es = e :: es' → ∀ n, some n ∈ es' → (v.notes.kept.lookup (c, number n)).isSome)
    (h2 : a.party ∈ a.dg.1.old → (v.totals.lookup c).isSome ∨ some .two ∈ es)
    (h3 : r ≠ .inl none ∨ a.dg.2 ≠ [] → ∃ x ∈ v.source D gate a.dg.1, moment x = 0 ∧ v.rings.lookup c = some ⟨x, 0, 0, 0⟩)
    (h4 : r ≠ .inl none → Track v c a es) : Fine D gate v c (land a r) := by
  rcases r with (_ | b) | ⟨m, k⟩
  · exact ⟨nofun, fun x => h3 (.inr (by simpa [land, hk] using x)), by simp [land, hk], by simp [land, hk]⟩
  · exact ⟨nofun, fun _ => h3 (.inl nofun), fun _ ho => (h2 ho).resolve_right (by simp [(h b rfl).1]), fun _ => (h b rfl).1 ▸ h4 nofun⟩
  · obtain ⟨es', rfl, -, h⟩ := h
    refine ⟨fun e k' hw => ?_, fun _ => h3 (.inl nofun), fun x => absurd (hk ▸ x : (none : Option _).isSome) nofun,
      fun x => absurd (hk ▸ x : (none : Option _).isSome) nofun⟩
    cases hw
    refine ⟨hk, es', fun r => ⟨_, h r⟩, o.sublist ((List.sublist_cons_self _ _).filterMap _), h1 _ _ rfl,
      fun ho => (h2 ho).imp_right fun x => (List.mem_cons.1 x).imp_left Eq.symm, h4 nofun⟩
end MoulinUnaided.Engine.Shared.Carry
