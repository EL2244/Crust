import Model.AS.Tied
/-! From the ideal world to the real stored shares. -/
namespace E2E.AS
open MM Fields Classical Skel E2E E2E.RO E2E.SK E2E.AR E2E.AX
open E2E.SKC (RConsistent Wrote)
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem disk_was (H : RInv c s x σ z) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) : DiskWas c σ z p d := by
  refine (H.inv.disk p d hd).elim (·.2) fun ⟨P, ρ, d', co, a1, a2, _, a3, _, _, _, _, _, _, a4, g1, g2, g4, g3⟩ => ?_
  obtain ⟨⟨t, n⟩, ht, en⟩ := Option.map_eq_some_iff.1 a4
  have no : ¬ Old P := by
    rcases co.shape with q | q | q
    · omega
    · exact absurd a1 q.2.2.1
    · exact q.2.2.2.2.1
  have ep : partyI c σ ρ.rid P = holderOf c.cap σ p (some d.name) := by
    have : (if P.i.val < 128 then (if P.hd.kind = .keygen then σ.num ρ.rid else idxOf σ.names P.name) else σ.num ρ.rid) = σ.num ρ.rid := by
      split
      · rw [if_pos (Classical.byContradiction fun q => no ⟨q, ‹_›⟩)]
      · rfl
    unfold partyI Sh.rid holderOf; dsimp only
    rw [hdI_party, this, ← co.static.party, a3]
    simp only [idxOf, ht, Option.map_some, Option.getD_some, ← en]
  exact ⟨by rw [ht]; rfl, d', ep ▸ g1, g2, g4, ep ▸ g3⟩
theorem name_at (H : RInv c s x σ z) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) :
    NameAt c s x σ z d.name (termOf σ.names (some d.name)) (idxOf σ.names (some d.name)) := by
  obtain ⟨⟨t, n⟩, ht⟩ := Option.isSome_iff_exists.1 (disk_was H hd).1
  simp only [termOf, idxOf, ht, Option.map_some, Option.getD_some]
  exact H.inv.names _ _ _ ht
theorem disk_at (H : RInv c s x σ z) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) : ∃ d' r,
    z.w.1.disk (code c.cap p.1 (idxOf σ.names (some d.name)), p.2) = some d' ∧ d'.name = termOf σ.names (some d.name) ∧ d'.key = d.key ∧
    z.w.2.1.disk (code c.cap p.1 (idxOf σ.names (some d.name)), p.2) = d.share ∧ d'.name.root = some r ∧ r ∈ z.w.1.runs :=
  let ⟨_, d', a, b, e, f⟩ := disk_was H hd
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, r, g, h⟩ := name_at H hd
  ⟨d', r, a, b, e, f, b ▸ g, h⟩
/-- The run that wrote the stored share. Under a resharing, a party that is not corrupted holds the old name. -/
theorem rec_at (H : RInv c s x σ z) (L : Link c.U s x.1) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) : ∃ hd' rid nl l,
    N.Tab x.1 (.rid hd' d.old nl) rid ∧ idxOf σ.names (some d.name) = σ.num rid ∧
    termOf σ.names (some d.name) = .at (σ.rid c.cap hd' d.old rid).hd (termOf σ.names d.old) (fun _ => σ.num rid) l ∧
    (∀ r, Wrote s r d.name ↔ r = rid) ∧ .wrote hd' p d.key ∈ s.log ∧
    if hd'.kind = .keygen then d.old = none else ∃ q, ¬ Cor c.U q ∧ ∃ e ∈ s.disk q, some e.name = d.old := by
  obtain ⟨rid, hd', nm, nl, l, a1, a2, nb, -, a3, a4, ⟨_, cm, -, la⟩, -⟩ := name_at H hd
  have fr : SKC.From x.1 hd' rid d.name := ⟨⟨_, _, tab_of a1⟩, desc_chainB a2⟩
  obtain ⟨_, _, i, n, nl', b1, b2, b3, ok, b4⟩ := L.disk p d hd
  obtain ⟨rfl, rfl⟩ := (L.tag _ _ _ _ _ b1).inj L.inv fr
  cases L.inv.pinj _ _ _ (tab_of a1) b3
  refine ⟨_, _, _, l, b3, a3, a3 ▸ a4, fun r => ⟨fun ⟨_, _, _, u⟩ => ((L.tag _ _ _ _ _ u).inj L.inv fr).1, fun e => e ▸ ⟨_, _, _, b1⟩⟩, b2, ?_⟩
  split
  · exact b4 ‹_›
  rename_i nk
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ (hon_ne ok)
  have la := la.2.2.2.2
  split at la
  · contradiction
  · contradiction
  obtain ⟨Q, _, ρ, ⟨⟨_, rg⟩, -⟩, rfl, rfl, -⟩ := la.1.1 j hj
  obtain ⟨_, co⟩ := rg.sent.core'
  obtain ⟨⟨_, f⟩, -⟩ := from_core H co
  obtain ⟨e1, e2, -⟩ := PCall.rid.inj (L.inv.pinj _ _ _ f b3)
  have ld := co.static.load
  rw [if_pos (show Old Q from ⟨e1 ▸ nk, ok.S_old _ (List.mem_filter.1 hj).1⟩)] at ld
  obtain ⟨e, m, u, -⟩ := ld
  exact ⟨Q.p, by unfold Cor; rw [co.static.slot.2]; nofun, e, m, u.trans e2⟩
theorem cons_of (H : RInv c s x σ z) (L : Link c.U s x.1) (h : Consistent c.W c.E z.w.1 z.w.2.1) : RConsistent c.U c.E s ∧ Lasting c.U s := by
  obtain ⟨⟨r1, r2, r3⟩, all⟩ := h
  have key : ∀ p p', ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p',
      (termOf σ.names (some d.name)).root = (termOf σ.names (some d'.name)).root → d.key = d'.key := fun p p' d hd d' hd' e => by
    obtain ⟨a, _, a1, a2, a3, -⟩ := disk_at H hd
    obtain ⟨b, _, b1, b2, b3, -⟩ := disk_at H hd'
    obtain ⟨n, r, u1, u2, u3⟩ := r1 _ a a1
    obtain ⟨n', r', v1, v2, v3⟩ := r1 _ b b1
    rw [a2, e, ← b2, v1] at u1; cases u1
    have : n = n' := (List.getElem?_inj (List.getElem?_eq_some_iff.1 u2).1 r2).1 (u2.trans v2.symm)
    subst this
    rw [← a3, ← b3]; exact r3 n _ _ u3 v3
  have old : ∀ p, ∀ d ∈ s.disk p, ∀ y, d.old = some y → (termOf σ.names (some d.name)).root = (termOf σ.names (some y)).root ∧
      ∃ q, ¬ Cor c.U q ∧ ∃ e ∈ s.disk q, e.name = y := fun p d hd y hy => by
    obtain ⟨hd', rid, _, _, -, -, a, -, -, b⟩ := rec_at H L hd
    split at b
    · rw [hy] at b; cases b
    · rename_i nk
      rw [a, Name.root, if_neg (show ¬ (σ.rid c.cap hd' d.old rid).hd.kind = .keygen from nk), hy]
      exact ⟨rfl, let ⟨q, b1, e, b2, b3⟩ := b; ⟨q, b1, e, b2, Option.some.inj (b3.trans hy)⟩⟩
  have born : ∀ (t : Name) p, ∀ d ∈ s.disk p, termOf σ.names (some d.name) = t → RBorn s d.key := fun t => by
    induction t with
    | nil => intro p d hd e; obtain ⟨_, _, _, _, -, -, q, -⟩ := rec_at H L hd; rw [q] at e; cases e
    | «at» _ _ _ _ ih =>
      intro p d hd e
      obtain ⟨hd', _, _, _, -, -, q, -, w, b⟩ := rec_at H L hd
      split at b
      · exact ⟨hd', p, w, ‹_›⟩
      · obtain ⟨p', -, d', m, u⟩ := b
        rw [q] at e; injection e with _ e
        exact key _ _ d hd d' m (old p d hd _ u.symm).1 ▸ ih p' d' m (u ▸ e)
  have run : ∀ p p', ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p', (d.name = d'.name ∨ ∃ rid, Wrote s rid d.name ∧ Wrote s rid d'.name) →
      (termOf σ.names (some d.name)).root = (termOf σ.names (some d'.name)).root ∧ d.old = d'.old ∧
      idxOf σ.names (some d.name) = idxOf σ.names (some d'.name) := fun p p' d hd d' hd' e => by
    obtain ⟨_, r, _, _, a1, a5, a6, a7, -⟩ := rec_at H L hd
    obtain ⟨_, r', _, _, b1, b5, b6, b7, -⟩ := rec_at H L hd'
    obtain rfl : r = r' := e.elim (fun e => (b7 _).1 (e ▸ (a7 _).2 rfl)) fun ⟨_, u, v⟩ => ((a7 _).1 u).symm.trans ((b7 _).1 v)
    obtain ⟨e1, e2, -⟩ := PCall.rid.inj (L.inv.pinj _ _ _ a1 b1)
    refine ⟨?_, e2, by rw [a5, b5]⟩
    rw [a6, b6, e1, e2]; rfl
  refine ⟨⟨⟨fun p d hd => ⟨let ⟨_, r, _, _, _, u, _⟩ := L.disk p d hd; ⟨r, _, _, _, u⟩, born _ p d hd rfl⟩, fun p d hd y hy => ?_,
    fun p p' d hd d' hd' e => ?_⟩, ?_⟩, fun p d hd y hy => (old p d hd y hy).2⟩
  · obtain ⟨a, p', -, d', m, rfl⟩ := old p d hd y hy
    exact ⟨p', d', m, rfl, (key _ _ d hd d' m a).symm⟩
  · have r := run p p' d hd d' hd' e
    refine ⟨key p p' d hd d' hd' r.1, r.2.1, fun q => ?_⟩
    subst q
    obtain ⟨_, _, _, _, _, a4, -⟩ := disk_at H hd
    obtain ⟨_, _, _, _, _, b4, -⟩ := disk_at H hd'
    rw [← a4, ← b4, r.2.2]
  let X : Y → Nat → Int := fun y => match (termOf σ.names (some y)).root with | some r => choose (all r) | none => fun _ => 0
  refine ⟨X, fun p d hd => ⟨fun y hy => ?_, fun p' d' hd' rid u v => ?_⟩, fun p y hm => ?_⟩
  · show (match (termOf σ.names (some d.name)).root with | some r => choose (all r) | none => _) =
      match (termOf σ.names (some y)).root with | some r => choose (all r) | none => _
    rw [(old p d hd y hy).1]
  · show (match (termOf σ.names (some d.name)).root with | some r => choose (all r) | none => _) =
      match (termOf σ.names (some d'.name)).root with | some r => choose (all r) | none => _
    rw [(run p p' d hd d' hd' (.inr ⟨rid, u, v⟩)).1]
  obtain ⟨⟨d, hd, rfl⟩, mk⟩ := H.inv.marks p y hm
  obtain ⟨a, r, a1, a2, a3, _, a5, -⟩ := disk_at H hd
  have ex : X d.name = choose (all r) := by
    show (match (termOf σ.names (some d.name)).root with | some r => choose (all r) | none => _) = _
    rw [← a2, a5]
  obtain ⟨-, f2, f3, f4, f5⟩ := choose_spec (all r) _ a mk a1 a5
  have wc : c.W.com (code c.cap p.1 (idxOf σ.names (some d.name))) = c.U.com p.1 := wide_com _ (H.inv.toInv0.idx_le _)
  have wg : c.W.good (code c.cap p.1 (idxOf σ.names (some d.name))) = c.U.good p.1 := by unfold Setup.good; rw [wc]
  dsimp only at f2
  rw [wc, wg] at f2
  rw [ex]
  refine ⟨f3, f4, d.key, _, a3 ▸ f5, f2, ⟨d, hd, rfl⟩, fun i _ e he en => ⟨key _ _ e he d hd (by rw [en]), ?_⟩⟩
  obtain ⟨_, _, _, _, _, b4, -⟩ := disk_at H he
  rw [en] at b4
  exact congrArg Vec.sec b4.symm

end E2E.AS
