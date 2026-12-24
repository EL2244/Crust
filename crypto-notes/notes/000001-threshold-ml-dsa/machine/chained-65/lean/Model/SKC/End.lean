import Model.SKC.Defs
import Model.SKC.Rids
import Model.SKC.Link
namespace E2E.SKC
open MM Fields Classical Skel E2E E2E.RO E2E.SR
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

def Tied1 (U : Setup) (s : World) (lb : Lb) (lk : TP → Option Big) : Prop :=
  ∀ P ∈ s.procs, ∀ n ns cs, P.run = some (n, ns) → P.hd.kind = .keygen → P.cs = some cs → 24 ≤ cs.length →
    ∃ (y : Y) (bs : List Big), lb n = some y ∧ bs.length = 49 ∧ (∀ (l : Nat) b, bs[l]? = some b → lk (y, sdAt U P cs, l) = some b) ∧
      (cs.getD 23 .nil).word = .tie (bs.map fun b => tab 2816 fun n => ((b.byte n % 16 : Nat) : Int) - 8)
theorem Tied1.mono {U s lb} {lk lk' : TP → Option Big} (h : Tied1 U s lb lk) (g : ∀ p b, lk p = some b → lk' p = some b) :
    Tied1 U s lb lk' := fun P hP n ns cs a b d e =>
  let ⟨y, bs, f1, f2, f3, f4⟩ := h P hP n ns cs a b d e; ⟨y, bs, f1, f2, fun l v q => g _ _ (f3 l v q), f4⟩
theorem Tied1.rows {U s lb} {tb : Table TP Big} {tt : TieTab} (h : Tied1 U s lb (look tb)) (r : Rows tb tt) : Tied U s lb tt := by
  intro P hP n ns cs a b d e
  obtain ⟨y, bs, f1, f2, f3, f4⟩ := h P hP n ns cs a b d e
  have at' : ∀ l (hl : l < 49), look tb (y, sdAt U P cs, l) = some (bs[l]'(f2 ▸ hl)) := fun l hl => f3 l _ (List.getElem?_eq_getElem _)
  obtain ⟨V, v1, v2⟩ := r y (sdAt U P cs) fun l hl => by rw [at' l hl]; rfl
  refine ⟨y, V, f1, v1, f4.trans (congrArg _ ?_)⟩
  refine List.ext_getElem (by simp [VB.rows, f2]) fun l h1 h2 => ?_
  have hl : l < 49 := by simpa [f2] using h1
  simp only [VB.rows, List.getElem_map, List.getElem_finRange, tab]
  refine List.ext_getElem (by simp) fun m g1 g2 => ?_
  have hm : m < 2816 := by simpa using g1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  rw [← v2 ⟨l, hl⟩ _ (at' l hl) ⟨m, hm⟩]; rfl

theorem wordAt {U rid hd cs th} (h : Chain x U rid hd cs th) : ∀ (n : Nat) a, cs[n]? = some a → WordAt x U rid hd n a := by
  induction h with
  | first _ _ _ w => intro n a e; cases n <;> simp at e; exact e ▸ w
  | @view cs _ _ _ _ w _ ih =>
    intro n a e
    by_cases l : n < cs.length
    · exact ih n a (List.getElem?_append_left l ▸ e)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt l)] at e
      have : n = cs.length := by
        have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
      subst this; simp at e; exact e ▸ w
theorem partySlot (H : RInv c s x σ z) {P' : Proc} (hP : P' ∈ z.w.1.procs) {n ns} (hr : P'.run = some (n, ns)) (hk : P'.hd.kind = .keygen) :
    ∃ P m ρ, Top c s x σ P m ρ ∧ n = σ.num ρ.rid ∧ Cur c s x σ z P ρ.rid P' := by
  have I := H.inv.toInv0
  obtain ⟨h, e⟩ := List.mem_iff_getElem?.1 hP
  obtain ⟨rid, e1⟩ := I.iproc h P' e
  obtain ⟨Q, P'', tw, qi, e2, al, src⟩ := I.hs _ _ _ e1
  cases e.symm.trans e2
  have nb : rid ∉ σ.burnt := fun b => by
    obtain ⟨_, Q', tw', kb, _⟩ := I.burnt rid b
    obtain ⟨A, _, _, a1, _, a2, a3⟩ := I.two_core tw
    obtain ⟨B, _, _, b1, _, b2, b3⟩ := I.two_core tw'
    have := (a1.same_rid I.sound b1 (a2.trans b2.symm)).1
    have k1 : Q.hd.kind = .keygen := by rw [al.2.1] at hk; exact hk
    rw [a3] at k1; rw [b3] at kb
    have k1 : A.hd.kind = .keygen := k1
    have kb : B.hd.kind = .batch := kb
    rw [this, kb] at k1; cases k1
  obtain ⟨P₀, m₀, ρ₀, o, ox, r1, r2⟩ := src.resolve_left nb
  obtain ⟨P, m, ρ, T, t1, t2⟩ := o.to_top ox
  have er : ρ.rid = rid := t1.trans r1
  obtain ⟨_, P₁, g1, cu⟩ := I.top P m ρ T (er ▸ nb)
  have : σ.proc ρ.rid P.i = h := by unfold Sh.proc; rw [er, t2, r2, e1]; rfl
  rw [this, e] at g1; cases g1
  have := al.2.2.2.2.2.1; rw [hr] at this; cases this
  exact ⟨P, m, ρ, T, by rw [er], cu⟩
theorem num_at (H : RInv c s x σ z) {y : Y} (h : y ∈ s.rids) : s.rids[σ.num y]? = some y := by
  unfold Sh.num; rw [H.inv.rids]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)]; exact congrArg _ (List.getElem_idxOf _)
theorem tied_of (H : RInv c s x σ z) {lb : Lb} (hl : ∀ n y, s.rids[n]? = some y → lb n = some y) :
    Tied1 c.W z.w.1 lb fun p => look z.x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) := by
  intro P' hP n ns cs a b d e
  have I := H.inv.toInv0
  obtain ⟨P, m, ρ, T, en, cu⟩ := partySlot H hP a b
  obtain ⟨hs, rg⟩ := T.1.1
  obtain ⟨u, co⟩ := rg.sent.core'
  have sy := I.says co
  have kg : P.hd.kind = .keygen := by rw [cu.alike.2.1] at b; exact b
  have at23 : 24 ≤ (csOf P).length ∧ cs.getD 23 .nil = (csOf P).getD 23 .nil := by
    by_cases f : (ρ.rid, P.i) ∈ σ.fin
    · obtain ⟨cm, _, g, _⟩ := cu.last f
      obtain ⟨_, Q, m', ρ', T', q1, q2, q3, _⟩ := I.fin _ _ f
      have le := T.2.2 Q m' ρ' T'.1 T'.2.1 q1 q2
      obtain ⟨_, rg'⟩ := T'.1.1
      obtain ⟨_, co'⟩ := rg'.sent.core'
      have eh := (co'.same_rid I.sound co q1).1
      have l27 : lastRound (c.U.par Q.hd) = 27 := by rw [eh]; unfold lastRound; rw [show (c.U.par P.hd).kind = .keygen from kg]
      have := sy.round
      rw [d] at g; cases g
      exact ⟨by omega, by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]⟩
    · have g := (cu.live f).2.1
      rw [d] at g
      have : csOf P = cs := by unfold csOf; rw [← g]; rfl
      rw [this]; exact ⟨e, rfl⟩
  have ch := sy.chain (fun q => by rw [q] at at23; exact absurd at23.1 (by decide))
  rw [if_neg T.2.1] at ch
  have w := wordAt ch 23 _ (List.getElem?_eq_getElem (by omega))
  unfold WordAt at w
  rw [if_neg (fun q => by rw [kg] at q; cases q.1), if_pos ⟨kg, rfl⟩] at w
  obtain ⟨bs, w1, w2, w3⟩ := w
  have eg : (csOf P).getD 23 .nil = (csOf P)[23]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨ρ.rid, bs, hl _ _ (en ▸ num_at H sy.rid.2.1), w1, fun l v q => ?_, by rw [at23.2, eg]; exact w3⟩
  have ep : c.W.par P'.hd = c.U.par P.hd := by rw [cu.alike.2.1]; exact I.par_eq sy.rid.2.1
  unfold sdAt; dsimp only
  rw [ep, at23.2, eg, I.same.rest]
  exact (bx_filter (fun k => !hidC k) rfl).trans (w2 l v q)
theorem not_fixed {s₀ : RWorld K} (H : RInv c s x σ z) (N : Named s₀) (hl : s.log = s₀.log) {y : Y} (hr : s.rids = s₀.rids ++ [y]) :
    ¬ Fixed z.w.1 s₀.rids.length := by
  rintro ⟨P', hP, ns, cs, a, b, -⟩
  obtain ⟨P, m, ρ, T, en, -⟩ := partySlot H hP a b
  obtain ⟨hs, rg⟩ := T.1.1
  have old : ρ.rid ∈ s₀.rids := N.2 _ _ _ _ _ (hl ▸ rg.sent.log)
  have : σ.num ρ.rid < s₀.rids.length := by
    unfold Sh.num; rw [H.inv.rids, hr, List.idxOf_append, if_pos old]; exact List.idxOf_lt_length_of_mem old
  omega

theorem disk_at (H : RInv c s x σ z) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) : ∃ d' r,
    z.w.1.disk (code c.cap p.1 (idxOf σ.names (some d.name)), p.2) = some d' ∧ d'.name = termOf σ.names (some d.name) ∧ d'.key = d.key ∧
    z.w.2.1.disk (code c.cap p.1 (idxOf σ.names (some d.name)), p.2) = d.share ∧ d'.name.root = some r ∧
    ∀ y, d.old = some y → (termOf σ.names (some y)).root = some r := by
  obtain ⟨P, ρ, d', co, a1, a2, _, a3, a5, a6, _, _, _, _, a4, g1, g2, g4, g3⟩ := H.inv.disk _ d hd
  obtain ⟨⟨t, n⟩, ht, en⟩ := Option.map_eq_some_iff.1 a4
  obtain ⟨Q, ρ', cq, _, _, b1, _, _, _, b2, _, r', e1, e2⟩ := H.inv.names _ _ _ ht
  have no : ¬ Old P := by
    rcases co.shape with q | q | q
    · omega
    · exact absurd a1 q.2.2.1
    · exact q.2.2.2.2.1
  have ep : partyI c σ ρ.rid P = (code c.cap p.1 (idxOf σ.names (some d.name)), p.2) := by
    have : (if P.i.val < 128 then (if P.hd.kind = .keygen then σ.num ρ.rid else idxOf σ.names P.name) else σ.num ρ.rid) = σ.num ρ.rid := by
      split
      · rw [if_pos (Classical.byContradiction fun q => no ⟨q, ‹_›⟩)]
      · rfl
    unfold partyI Sh.rid; dsimp only
    rw [hdI_party, this, ← co.static.party, a3]
    simp only [idxOf, ht, Option.map_some, Option.getD_some, ← en]
  have et : d'.name = t := by rw [g2]; simp only [termOf, ht, Option.map_some, Option.getD_some]
  refine ⟨d', r', ep ▸ g1, g2, g4, ep ▸ g3, et ▸ e1, fun y hy => ?_⟩
  have sm := cq.same_th H.inv.sound co (b1.trans a5.symm)
  have nk : ¬ Q.hd.kind = .keygen := fun k => by
    have ad := cq.static.admit.2.2.2
    rw [k] at ad
    have := ad.2.2.2.1; rw [sm.2.2.1, a6, hy] at this; cases this
  rw [b2] at e1; unfold Name.root at e1
  rw [if_neg (show ¬ (σ.rid c.cap Q.hd Q.name ρ'.rid).hd.kind = .keygen from nk), sm.2.2.1, a6, hy] at e1
  exact e1
theorem rec_at (H : RInv c s x σ z) (L : Link s x.1) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) : ∃ P ρ, Core c s x P {} ρ ∧
    ρ.x = none ∧ 3 ≤ P.round ∧ P.name = d.old ∧ P.key = some d.key ∧ idxOf σ.names (some d.name) = σ.num ρ.rid ∧
    (∃ cs, termOf σ.names (some d.name) =
      .at (σ.rid c.cap P.hd P.name ρ.rid).hd (termOf σ.names P.name) (fun _ => σ.num ρ.rid) cs) ∧
    ∀ hd' rid i n, .tagged hd' rid i n d.name ∈ s.log → rid = ρ.rid ∧ hd' = P.hd := by
  obtain ⟨P, ρ, d', co, a1, a2, _, a3, a5, a6, a7, _, _, _, a4, -⟩ := H.inv.disk _ d hd
  obtain ⟨⟨t, n⟩, ht, en⟩ := Option.map_eq_some_iff.1 a4
  obtain ⟨Q, ρ', cq, _, _, b1, _, b3, _, b2, -⟩ := H.inv.names _ _ _ ht
  have sm := cq.same_th H.inv.sound co (b1.trans a5.symm)
  refine ⟨P, ρ, co, a1, a2, a6, a7, by simp only [idxOf, ht, Option.map_some, Option.getD_some, ← en], ⟨csOf Q, ?_⟩,
    fun hd' rid i m q => (L.tag _ _ _ _ _ q).inj L.inv (a5 ▸ from_core H co)⟩
  simp only [termOf, ht, Option.map_some, Option.getD_some]
  rw [b2, b3, sm.1, sm.2.1, sm.2.2.1]; rfl
theorem old_at (H : RInv c s x σ z) {P ρ} {k : Key} (co : Core c s x P {} ρ) (hx : ρ.x = none) (hr : 3 ≤ P.round) (hk : P.key = some k)
    (nk : P.hd.kind ≠ .keygen) : ∃ p', ∃ d' ∈ s.disk p', some d'.name = P.name ∧ d'.key = k := by
  have I := H.inv.toInv0
  have kr : P.hd.kind = .reshare ∧ P.hd.kh = some k := by
    generalize eu : ({} : Msg) = u at co
    cases co with
    | first _ _ _ _ _ _ _ _ _ e => rw [e] at hr; exact absurd (show 3 ≤ 2 from hr) (by decide)
    | storedK _ a _ _ _ _ _ _ e => rw [e] at nk; exact absurd a nk
    | storedR _ _ _ a b _ _ e => rw [e] at hk ⊢; cases hk; exact ⟨a, b⟩
    | _ => cases hx
  have r7 : P.round = 7 := by
    rcases co.shape with q | q | q
    · omega
    · exact absurd hx q.2.2.1
    · rw [q.1]; unfold lastRound; rw [show (c.U.par P.hd).kind = .reshare from kr.1]
  obtain ⟨P0, _, _, _, _, _, c0, g0, _, _, eh, en, _, _, _, _, _, er⟩ := co.before hr
  obtain ⟨sl, op⟩ := g0.sum.resolve_left (by omega)
  have St := c0.static
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ (hon_ne St.ok)
  obtain ⟨j1, j2⟩ := List.mem_filter.1 hj
  have lt : j.val < 128 := by obtain ⟨b, _, rfl⟩ := List.mem_map.1 (j1 : j ∈ List.map oldId _); exact b.isLt
  have fin : ∀ {Q : RProc K}, Static c s x Q → Q.i = j → Q.hd = P0.hd → Q.name = P0.name →
      ∃ p', ∃ d' ∈ s.disk p', some d'.name = P.name ∧ d'.key = k := fun {Q} sq a b d => by
    have := sq.load
    rw [if_pos (show Old Q from ⟨by rw [b, eh]; exact nk, a ▸ lt⟩)] at this
    obtain ⟨d', m, u, v, -⟩ := this
    exact ⟨_, d', m, by rw [u, d, en], by rw [b, eh, kr.2] at v; exact (Option.some.inj v).symm⟩
  by_cases e : j = P0.i
  · exact fin St e.symm rfl rfl
  · have := I.partners c0 (SealedAt.allTags I.sound sl op) j (by
      rw [peers_eq (fun q => by omega) (fun q => by rw [eh, kr.1] at q; cases q.1)]
      exact List.mem_filter.2 ⟨List.mem_append_left _ j1, by simpa using e⟩)
    rw [if_neg (by simpa using j2)] at this
    obtain ⟨Q, _, _, _, kn, q1, q2, _⟩ := this
    obtain ⟨_, cq⟩ := (kn.elim (·.sent) fun g => nomatch g.1).core'
    have sm := cq.same_th I.sound c0 q2
    exact fin cq.static q1 sm.2.1 sm.2.2.1
theorem born_at (H : RInv c s x σ z) (L : Link s x.1) : ∀ (t : Name) p, ∀ d ∈ s.disk p, termOf σ.names (some d.name) = t → RBorn s d.key := by
  intro t
  induction t with
  | nil => intro p d hd e; obtain ⟨_, _, _, _, _, _, _, _, ⟨_, q⟩, -⟩ := rec_at H L hd; rw [q] at e; cases e
  | «at» _ old _ _ ih =>
    intro p d hd e
    obtain ⟨P, ρ, co, a1, a2, _, a4, _, ⟨_, q⟩, lk⟩ := rec_at H L hd
    by_cases k : P.hd.kind = .keygen
    · obtain ⟨hd', _, _, _, u, v⟩ := L.disk p d hd
      exact ⟨hd', p, v, (lk _ _ _ _ u).2 ▸ k⟩
    · obtain ⟨p', d', m, u, v⟩ := old_at H co a1 a2 a4 k
      rw [q] at e; injection e with _ e
      exact v ▸ ih p' d' m (u ▸ e)
theorem cons_of (H : RInv c s x σ z) (L : Link s x.1) (h : Consistent c.W c.E z.w.1 z.w.2.1) : RConsistent c.U c.E s := by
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
  have run : ∀ p p', ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p', (d.name = d'.name ∨ ∃ rid, Wrote s rid d.name ∧ Wrote s rid d'.name) →
      (termOf σ.names (some d.name)).root = (termOf σ.names (some d'.name)).root ∧ d.old = d'.old ∧
      idxOf σ.names (some d.name) = idxOf σ.names (some d'.name) := fun p p' d hd d' hd' e => by
    obtain ⟨P, ρ, co, _, _, a3, _, a5, ⟨_, a6⟩, a7⟩ := rec_at H L hd
    obtain ⟨Q, ρ', cq, _, _, b3, _, b5, ⟨_, b6⟩, b7⟩ := rec_at H L hd'
    have er : ρ.rid = ρ'.rid := by
      rcases e with e | ⟨_, ⟨_, _, _, u⟩, _, _, _, v⟩
      · obtain ⟨_, _, _, _, u, _⟩ := L.disk p d hd
        exact (a7 _ _ _ _ u).1.symm.trans (b7 _ _ _ _ (e ▸ u)).1
      · exact (a7 _ _ _ _ u).1.symm.trans (b7 _ _ _ _ v).1
    have sm := co.same_rid H.inv.sound cq er
    refine ⟨?_, by rw [← a3, ← b3, sm.2.1], by rw [a5, b5, er]⟩
    rw [a6, b6, er, sm.1, sm.2.1]; rfl
  refine ⟨⟨fun p d hd => ⟨let ⟨_, r, _, _, u, _⟩ := L.disk p d hd; ⟨r, _, _, _, u⟩, born_at H L _ p d hd rfl⟩, fun p d hd y hy => ?_,
    fun p p' d hd d' hd' e => ?_⟩, ?_⟩
  · obtain ⟨P, ρ, co, a1, a2, a3, a4, -⟩ := rec_at H L hd
    obtain ⟨p', d', m, u, v⟩ := old_at H co a1 a2 a4 fun k => by
      have ad := co.static.admit.2.2.2
      rw [k] at ad
      have := ad.2.2.2.1; rw [a3, hy] at this; cases this
    exact ⟨p', d', m, by rw [a3, hy] at u; exact Option.some.inj u, v⟩
  · have r := run p p' d hd d' hd' e
    refine ⟨key p p' d hd d' hd' r.1, r.2.1, fun q => ?_⟩
    subst q
    obtain ⟨_, _, _, _, _, a4, -⟩ := disk_at H hd
    obtain ⟨_, _, _, _, _, b4, -⟩ := disk_at H hd'
    rw [← a4, ← b4, r.2.2]
  let X : Y → Nat → Int := fun y => match (termOf σ.names (some y)).root with | some r => choose (all r) | none => fun _ => 0
  refine ⟨X, fun p d hd => ⟨fun y hy => ?_, fun p' d' hd' rid u v => ?_⟩, fun p y hm => ?_⟩
  · obtain ⟨a, r, _, a2, _, _, a5, a6⟩ := disk_at H hd
    show (match (termOf σ.names (some d.name)).root with | some r => choose (all r) | none => _) =
      match (termOf σ.names (some y)).root with | some r => choose (all r) | none => _
    rw [← a2, a5, a6 y hy]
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

end E2E.SKC
