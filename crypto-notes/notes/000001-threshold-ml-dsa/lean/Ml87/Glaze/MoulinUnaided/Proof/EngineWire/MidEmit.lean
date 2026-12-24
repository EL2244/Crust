import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidKeep
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidOps
-- A copy of `MoulinUnaided.Proof.EngineWire.MidEmit`, cut to what is used here, with no constant changed.
/-! # The invariant after a start and after a reply -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {Γ : Suite G} {L : Limits} {x x' : Core Γ} {c n k : ℕ} {a b : Run G} {m : Seen G} {T : Option (Tag G)}

theorem Moved.recoin (M : Moved a b n k m T) (lead y) : Moved a b n k m (T.map (recoin lead y)) where
  party := M.party
  dg := M.dg
  quiet h := by rw [M.quiet h]; rfl
  tag t h := by obtain ⟨t, h', rfl⟩ := Option.mem_map.1 h; exact M.tag t h'
  wait e f w := let ⟨k', a1, a2, a3, a4, a5⟩ := M.wait e f w
    ⟨k', a1, a2, fun t h => by obtain ⟨t, h', rfl⟩ := Option.mem_map.1 h; exact a3 t h', a4, fun e' h =>
      ⟨(a5 e' h).1, (a5 e' h).2.1, fun s => let ⟨t, h, e⟩ := (a5 e' h).2.2 s; ⟨_, Option.mem_map_of_mem _ h, e⟩⟩⟩
  kept h := ⟨(M.kept h).1, let ⟨t, h, e⟩ := (M.kept h).2; ⟨_, Option.mem_map_of_mem _ h, e⟩⟩
theorem mem_logged {l : List (Tag G)} {τ} : τ ∈ T.toList ++ l ↔ τ ∈ T ∨ τ ∈ l := by simp
theorem Mine.unique {c' i i'} {τ : Tag G} (h : Mine c i τ) (h' : Mine c' i' τ) : c = c' := by
  have := h.2.2; rw [← h.1, h'.1, h'.2.2] at this; cases this; rfl

theorem Inv.start (I : Inv L x) (nil : a.dg.2 = []) (ok : a.dg.1.Ok) (mem : a.party ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C)
    (cap : a.Leads → a.dg.1.to.isSome → cnt x.runs x.runs.length < L.tries) (M : Moved a b 0 0 m T) (y) :
    Inv L { x with runs := x.runs ++ [b], tags := T.toList ++ x.tags, own := update x.own x.runs.length y } := by
  have fin (t) (h : t ∈ T) : t.echo = .final := by_contra fun e => ((M.tag t h).2.2.2.1 e).2.1 rfl
  have tnil (t) (h : t ∈ T) : t.dg.2 = [] := (M.tag t h).2.1 ▸ nil
  have old (c : ℕ) (a) (r : x.runs[c]? = some a) : (x.runs ++ [b])[c]? = some a := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 r).1, r]
  have sub (τ) (h : τ ∈ x.tags) : τ ∈ T.toList ++ x.tags := mem_logged.2 (.inr h)
  have back (τ) (h : τ ∈ T.toList ++ x.tags) (e : τ.echo ≠ .final) : τ ∈ x.tags := (mem_logged.1 h).resolve_left fun h => e (fin τ h)
  have near {S d} (h : Near (T.toList ++ x.tags) S .four d) : Near x.tags S .four d := fun j hj =>
    let ⟨τ, m, r⟩ := h j hj; ⟨τ, back τ m (by simp [r.2.1]), r⟩
  have bnil : b.dg.2 = [] := M.dg ▸ nil
  refine ⟨fun c a' r => ?_, fun c le => I.fresh c (by simp at le; omega), fun τ h => ?_, fun τ h τ' h' p e f nm =>
    I.uniq τ (back τ h f) τ' (back τ' h' (e ▸ f)) p e f nm, fun e i j v y h => ?_, fun n i j y h => ?_, fun n e i k h => ?_,
    I.pending, fun n e i c r h l => ?_, fun d g h => ⟨(I.fours d g h).1.mono sub, (I.fours d g h).2⟩, I.seeded, fun p z h => ?_⟩
  · rcases lt_or_ge c x.runs.length with lt | le
    · rw [List.getElem?_append_left lt] at r
      exact (I.runs c a' r).mono (cnt_append lt.le) rfl (by simp) sub
        (fun τ h y => (mem_logged.1 h).resolve_left fun h => y.2.1 (tnil τ h)) (update_of_ne lt.ne ..) (fun _ v h => ⟨v, h, rfl⟩) rfl
    obtain rfl : c = x.runs.length := le_antisymm (by have := (List.getElem?_eq_some_iff.1 r).1; simp at this; omega) le
    obtain rfl : b = a' := by simpa using r
    have no := I.fresh _ le_rfl
    refine ⟨M.dg ▸ ok, M.dg ▸ M.party ▸ mem, fun l e => ?_, fun h => absurd bnil h, fun ns e => by simp [no] at e,
      fun _ => by simp [Suite.Filled, bnil], fun e f w => ?_, fun h => ⟨(M.kept h).1, ?_⟩, by simp [bnil], fun _ ns e => by simp [no] at e,
      fun h => absurd bnil h⟩
    · rw [cnt_append le_rfl]; exact cap (by simpa [Run.Leads, M.dg, M.party] using l) (M.dg ▸ e)
    · obtain ⟨k', -, a2, -, a4, a5⟩ := M.wait e f w
      refine ⟨k', by rw [bnil, M.dg]; exact a2, fun τ h y => ?_, bnil ▸ a4, fun e' h => absurd rfl (a5 e' h).2.1⟩
      obtain ⟨c, a, r, -, -, -, -, y'⟩ := I.owner ((mem_logged.1 h).resolve_left fun h => y.2.1 (tnil τ h)) y.2.1
      exact absurd (List.getElem?_eq_some_iff.1 r).1 (by rw [y'.unique y]; exact lt_irrefl _)
    · obtain ⟨t, h, e⟩ := (M.kept h).2
      exact ⟨t, mem_logged.2 (.inl h), (M.tag t h).1.trans M.party.symm, e, (M.tag t h).2.1.trans M.dg.symm⟩
  · rcases mem_logged.1 h with h | h
    · have f := fin τ h
      exact ⟨fun _ => f, fun e => absurd (tnil τ h) e, fun _ => by simp [Suite.Filled, tnil τ h], by simp [f], by simp [f], by simp [f], by simp [f]⟩
    · exact (I.tags τ h).mono (fun c a r => ⟨a, old c a r, rfl, fun _ => rfl⟩) (fun _ => id) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
        (fun e c n => cnt_append (I.lt h (by simp [e]) n).le) fun e n => (I.tags τ h).four e (near n)
  · obtain ⟨τ, m, r⟩ := I.table e i j v y h; exact ⟨τ, sub τ m, r⟩
  · obtain ⟨τ, m, r⟩ := I.sealed n i j y h; exact ⟨τ, sub τ m, r⟩
  · obtain ⟨τ, m, r⟩ := I.opened n e i k h; exact ⟨τ, sub τ m, r⟩
  · obtain ⟨τ, m, r⟩ := I.shown n e i c r h l; exact ⟨τ, sub τ m, r⟩
  · obtain ⟨c, b', r, l, e, eq, τ, m, y⟩ := I.rows p z h
    exact ⟨c, b', old c b' r, l, e, by rw [cnt_append (List.getElem?_eq_some_iff.1 r).1.le]; exact eq, τ, sub τ m, y⟩

/-- Run `c` took a reply and holds the digest of `a`. -/
structure Pre (x : Core Γ) (c k : ℕ) (a : Run G) : Prop where
  was : ∃ a₀, x.runs[c]? = some a₀ ∧ a.party = a₀.party ∧ a.dg.1 = a₀.dg.1 ∧ (a₀.dg.2 ≠ [] → a.dg.rid = a₀.dg.rid)
  ne : a.dg.2 ≠ []
  named : ∃ ns, x.nonces c = some ns ∧ nameOf a.dg = (a.dg.1, ns)
  filled : a.party ∈ a.dg.1.old → Γ.Filled a.dg
  rank : ∀ τ ∈ x.tags, Mine c a.party τ → Echo.rank τ.echo ≤ k
  past : 2 ≤ a.dg.2.length → Near x.tags (a.dg.1.old ∪ a.dg.1.new) .one a.dg.rid
  vows : ∀ e ≠ Echo.final, a.party ∈ e.pieces a.dg.1 →
    ∃ v, x.vowed ((nameOf a.dg, e), a.party) = some v ∧ Γ.plan.list (nameOf a.dg, e) a.dg a.party = v.1
theorem Pre.facts (P : Pre x c k a) (I : Inv L x) : a.dg.1.Ok ∧ a.party ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C ∧
    (nameOf a.dg).2 a.party = .inl c ∧ (a.Leads → a.dg.1.to.isSome → cnt x.runs c < L.tries) := by
  obtain ⟨a₀, r, p, t, -⟩ := P.was
  obtain ⟨ns, n, nm⟩ := P.named
  have R := I.runs c a₀ r
  exact ⟨t ▸ R.ok, t ▸ p ▸ R.mem, by rw [nm, p]; exact (R.nonce ns n).1, fun l e => R.cap (by simpa [Run.Leads, p, t] using l) (t ▸ e)⟩
/-- No earlier tag of this run carries an echo of a higher rank. -/
theorem Pre.new (P : Pre x c k a) (I : Inv L x) {e : Echo} (he : k < Echo.rank e) (f : e ≠ .final) {τ} (h : τ ∈ x.tags)
    (p : τ.party = a.party) (nm : nameOf τ.dg = nameOf a.dg) : τ.echo ≠ e := fun c =>
  absurd (P.rank τ h ⟨p, I.ne h (c ▸ f), nm ▸ (P.facts I).2.2.1⟩) (by rw [c]; omega)
theorem view_four (d : Digest G) : view .four d = d.near := if_pos rfl
theorem list_near {n : Name G} {d : Digest G} {j} (h : j ∈ d.1.new) (e) : Γ.plan.list (n, e) d.near j = Γ.plan.list (n, e) d j := by
  simp only [Suite.plan, aux_near h]
theorem list_rid {n : Name G} {d d' : Digest G} (h : d.rid = d'.rid) (e j) : Γ.plan.list (n, e) d j = Γ.plan.list (n, e) d' j := by
  simp only [Suite.plan, last_of_rid h]
/-- The opening of toss 4 is the last one just when all honest receivers have echoed. -/
theorem Pre.last (P : Pre x c k a) (I : Inv L x) (hG : G.Ok) {t : Tag G} (ht : t.party = a.party ∧ t.echo = .four ∧ t.dg = a.dg)
    (hi : a.party ∈ a.dg.1.new) {z : Tosses.State Γ.plan} (hz : z.vowed = x.vowed ∧ z.opened = x.opened) {c₀ o}
    (hv : x.vowed ((nameOf a.dg, .four), a.party) = some (c₀, o)) :
    Tosses.IsLast z (nameOf a.dg, .four) a.party a.dg.near c₀ ↔ Near (t :: x.tags) a.dg.1.new .four a.dg := by
  have ok := (P.facts I).1
  have late {j} : j ∈ Γ.plan.late (nameOf a.dg, .four) ↔ j ∈ a.dg.1.new \ G.C := by rw [mem_late hG ok, mem_sdiff, if_pos rfl]; rfl
  unfold Tosses.IsLast
  rw [hz.1, hz.2]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · by_cases e : j = a.party
    · exact ⟨t, by simp, ht.1.trans e.symm, ht.2.1, by rw [ht.2.2]⟩
    · have := h j (late.2 hj)
      rw [if_neg e] at this
      obtain ⟨τ, m, p, e, -, -, v⟩ := I.opened _ _ _ _ this.1
      exact ⟨τ, by simp [m], p, e, view_four _ ▸ v⟩
  · split_ifs with e
    · obtain ⟨v, h1, h2⟩ := P.vows .four nofun hi
      rw [hv] at h1; cases h1
      rw [e, list_near hi, h2]
    obtain ⟨τ, m, p, e', nr⟩ := h j (late.1 hj)
    have m : τ ∈ x.tags := (List.mem_cons.1 m).resolve_left fun c => e (p.symm.trans (c ▸ ht.1))
    have nm := name_of_near nr
    have jn : j ∈ τ.dg.1.new := task_of_near nr ▸ (mem_sdiff.1 (late.1 hj)).1
    have := (I.tags τ m).opened (by simp [e']) (by rw [e', nm, p]; exact hj)
    rw [e', nm, p] at this
    refine ⟨this.trans (congrArg some ((view_four _).trans nr)), ?_⟩
    obtain ⟨c', a', r, p', rid, nm', ne, -⟩ := I.owner m (I.ne m (by simp [e']))
    obtain ⟨v, h1, h2⟩ := (I.runs c' a' r).vows₁ ne .four nofun (by rw [p', p, ← task_of_name nm']; exact jn)
    rw [← nm', nm, p', p] at h1 h2
    rw [h1, ← nr, list_near jn, list_rid rid, h2]; rfl
end MoulinUnaided.EngineWire
