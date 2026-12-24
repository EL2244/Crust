import Model.PE.OutK
import Model.TR.LocalA
namespace E2E.TR
set_option linter.unusedSectionVars false
open E2E E2E.RO in
theorem labels' : laneLabels.Nodup ∧ padLabels.Nodup ∧ (∀ l ∈ laneLabels, ∀ l' ∈ padLabels, l ≠ l') ∧
    (∀ l ∈ laneLabels, l ≠ Lab.late) ∧ ∀ l ∈ padLabels, l ≠ Lab.late := by decide +kernel
open E2E E2E.RO in
theorem labelsL : laneLabels.Nodup ∧ padLabels.Nodup ∧ (∀ l ∈ laneLabels, l ∉ padLabels) ∧ Lab.late ∉ laneLabels ∧
    Lab.late ∉ padLabels :=
  ⟨labels'.1, labels'.2.1, fun l h h' => labels'.2.2.1 l h l h' rfl, fun h => labels'.2.2.2.1 _ h rfl,
    fun h => labels'.2.2.2.2 _ h rfl⟩
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
attribute [local irreducible] keygen keygenShape
variable {R : Par} {i : Id}

def lanesL (i j : Id) : List (Lab × Id × Id) :=
  (laneLabels.flatMap fun l => [(l, i, j), (l, j, i)]) ++ padLabels.map fun l => (l, lo i j, hi i j)
theorem fcalls_snd (pk : Id → Nat) (rk : List (Id × Nat)) : (fcalls R i pk rk).map (·.2) =
    (rk.map (·.1)).flatMap (lanesL i) ++
      if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (Lab.late, lo i j, hi i j) else [] := by
  unfold fcalls lanesL
  rw [List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  split
  · rw [List.map_map]; rfl
  · rfl
theorem mem_lanes {j : Id} {l : Lab} {a b : Id} : (l, a, b) ∈ lanesL i j ↔
    (l ∈ laneLabels ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i))) ∨ (l ∈ padLabels ∧ a = lo i j ∧ b = hi i j) := by
  unfold lanesL
  rw [List.mem_append, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (⟨l', h, e⟩ | ⟨l', h, e⟩)
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e
      rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact .inl ⟨h, .inl e⟩
      · exact .inl ⟨h, .inr e⟩
    · cases e; exact .inr ⟨h, rfl, rfl⟩
  · rintro (⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, rfl, rfl⟩)
    · exact .inl ⟨l, h, List.mem_cons_self⟩
    · exact .inl ⟨l, h, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact .inr ⟨l, h, rfl⟩
theorem used_iff (pk : Id → Nat) (rk : List (Id × Nat)) (h : rk.map (·.1) = partners R i) (l : Lab) (a b : Id) :
    Used R i l a b ↔ ∃ e ∈ fcalls R i pk rk, e.2 = (l, a, b) := by
  rw [← List.mem_map (f := fun e : Nat × Lab × Id × Id => e.2), fcalls_snd, h, List.mem_append, List.mem_flatMap]
  unfold Used
  refine or_congr (exists_congr fun j => and_congr_right fun _ => mem_lanes.symm) ?_
  constructor
  · rintro ⟨rfl, h1, j, hj, ne, rfl, rfl⟩
    rw [if_pos h1]
    exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using ne⟩, rfl⟩
  · intro m
    split at m
    · rename_i c
      obtain ⟨j, hj, e⟩ := List.mem_map.1 m
      cases e
      exact ⟨rfl, c, j, (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2, rfl, rfl⟩
    · exact nomatch m
def otherL (i : Id) (x : Lab × Id × Id) : Id := if x.2.1 = i then x.2.2 else x.2.1
theorem other_lohi {j : Id} (ne : j ≠ i) (l : Lab) : otherL i (l, lo i j, hi i j) = j := by
  rcases lohiL i j with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [otherL, e1, e2, ne]
theorem other_lanes {j : Id} (ne : j ≠ i) {x : Lab × Id × Id} (h : x ∈ lanesL i j) : otherL i x = j := by
  obtain ⟨l, a, b⟩ := x
  rcases mem_lanes.1 h with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, rfl, rfl⟩
  · simp [otherL]
  · simp [otherL, ne]
  · exact other_lohi ne l
theorem lanes_nodup {j : Id} (ne : j ≠ i) : (lanesL i j).Nodup := by
  unfold lanesL
  refine List.nodup_append.2 ⟨List.pairwise_flatMap.2 ⟨fun l _ => ?_, labelsL.1.imp fun {l l'} h x hx y hy e => ?_⟩,
    List.pairwise_map.2 (labelsL.2.1.imp fun h e => h (Prod.mk.inj e).1), fun x hx y hy e => ?_⟩
  · simp [ne, Ne.symm ne]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact h (Prod.mk.inj e).1
  · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact labelsL.2.2.1 l hl ((Prod.mk.inj e).1 ▸ hl')
theorem fcalls_nodup (ok : R.Ok) (pk : Id → Nat) (rk : List (Id × Nat)) (h : rk.map (·.1) = partners R i) :
    ((fcalls R i pk rk).map (·.2)).Nodup := by
  rw [fcalls_snd, h]
  refine List.nodup_append.2 ⟨List.pairwise_flatMap.2 ⟨fun j hj => lanes_nodup (partner_neL hj), ?_⟩, ?_, fun x hx y hy e => ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {j j'} hj hj' ne x hx y hy e => ne ?_) (partners_nodupL ok)
    rw [← other_lanes (partner_neL hj) hx, ← other_lanes (partner_neL hj') hy, e]
  · split
    · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {j j'} hj hj' ne e => ne ?_)
        ((nodup_of_ltL ok.S_sorted).filter _))
      rw [← other_lohi (i := i) (j := j) (by simpa using (List.mem_filter.1 hj).2) .late,
        ← other_lohi (i := i) (j := j') (by simpa using (List.mem_filter.1 hj').2) .late, e]
    · exact List.nodup_nil
  · obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
    split at hy
    · obtain ⟨j', _, rfl⟩ := List.mem_map.1 hy
      subst e
      rcases mem_lanes.1 hx with ⟨h, _⟩ | ⟨h, _⟩
      · exact labelsL.2.2.2.1 h
      · exact labelsL.2.2.2.2 h
    · exact nomatch hy

theorem alone_lst : (alone R i).lst = R.lst := rfl
theorem alone_stop : (alone R i).stop = R.stop := rfl
theorem alone_kind : (alone R i).kind = R.kind := rfl
theorem alone_keeps : (alone R i).keeps = R.keeps := rfl
theorem alone_Form : (alone R i).Form = R.Form := rfl
theorem alone_test : (alone R i).test = R.test := rfl
theorem alone_task : (alone R i).task = R.task := rfl
theorem alone_D : (alone R i).D = R.D := rfl
theorem alone_S : (alone R i).S = R.S := rfl
theorem alone_kap : (alone R i).kap = R.kap := rfl
theorem alone_places : (alone R i).places = R.places := rfl
theorem alone_wtP : (alone R i).wt ptP = R.wt ptP := rfl
theorem alone_wtQ : (alone R i).wt ptQ = R.wt ptQ := rfl
theorem alone_rounded : (alone R i).rounded = R.rounded := rfl
theorem alone_pDraw : (alone R i).pDraw = R.pDraw := rfl
theorem alone_live : (alone R i).live = R.live := rfl
theorem alone_pDeal : (alone R i).pDeal = R.pDeal := rfl
theorem alone_onS : (alone R i).onS = R.onS := rfl
theorem alone_onW : (alone R i).onW = R.onW := rfl
theorem alone_onQ : (alone R i).onQ = R.onQ := rfl
theorem alone_zAt : (alone R i).zAt = R.zAt := rfl
theorem alone_xAt : (alone R i).xAt = R.xAt := rfl
theorem alone_xsP : (alone R i).xsP = R.xsP := rfl
theorem alone_opening : (alone R i).opening = R.opening := rfl
theorem alone_gives : (alone R i).gives = R.gives := by
  funext v j tr; unfold Par.gives; simp only [alone_opening, alone_onS, alone_zAt, alone_live, alone_task]
theorem alone_rowP {F : Type} [Field F] : (alone R i).rowP (F := F) = R.rowP := rfl
theorem alone_foldTerm : (alone R i).foldTerm = R.foldTerm := rfl
theorem alone_gateP : (alone R i).gateP = R.gateP := rfl
theorem alone_candP : (alone R i).candP = R.candP := rfl
theorem alone_inX : (alone R i).inX = R.inX := rfl
theorem alone_xNo : (alone R i).xNo = R.xNo := rfl
theorem alone_nP : (alone R i).nP = R.nP := rfl
theorem alone_T : (alone R i).T = R.T := rfl
theorem alone_K : (alone R i).K = R.K := rfl
theorem alone_priv : (alone R i).priv = R.priv := rfl
theorem alone_lay (cs : List Common) : ((alone R i).lay cs).P = (R.lay cs).P ∧ ((alone R i).lay cs).Φ = (R.lay cs).Φ ∧
    ((alone R i).lay cs).γ = (R.lay cs).γ ∧ ((alone R i).lay cs).ς = (R.lay cs).ς ∧ ((alone R i).lay cs).γ1 = (R.lay cs).γ1 ∧
    ((alone R i).lay cs).C.uval = (R.lay cs).C.uval ∧ ((alone R i).lay cs).ncA = (R.lay cs).ncA ∧
    ((alone R i).lay cs).tdA = (R.lay cs).tdA := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem alone_sendP : (alone R i).sendP = R.sendP := by
  funext v j tr; unfold Par.sendP
  rw [alone_D, alone_S]
  simp only [alone_lay, alone_pDeal, alone_onS, alone_onW, alone_onQ, alone_gives, alone_places, alone_wtP, alone_wtQ,
    alone_rounded, alone_xsP, alone_rowP, alone_xAt, alone_pDraw, alone_foldTerm, alone_gateP]
  simp only [alone_task]
  all_goals rfl
theorem alone_outP : (alone R i).outP = R.outP := by
  funext cs b u; unfold Par.outP
  rw [alone_candP, alone_inX, alone_xNo, alone_K]
  simp only [alone_lay, alone_live, alone_kap]
  rw [alone_task]
theorem alone_sendKB : (alone R i).sendKB = R.sendKB := rfl
theorem alone_sendR : (alone R i).sendR = R.sendR := rfl
theorem alone_send : (alone R i).send = R.send := by
  funext v key j tr; unfold Par.send; rw [alone_sendP, alone_sendKB, alone_sendR]; rfl
theorem alone_zp : (alone R i).zp = R.zp := rfl
theorem alone_pair : (alone R i).pair = R.pair := rfl
theorem alone_plc : (alone R i).plc = R.plc := rfl
theorem alone_shP : (alone R i).shP = R.shP := rfl
theorem alone_shQ : (alone R i).shQ = R.shQ := rfl
theorem alone_outK : (alone R i).outK = R.outK := by
  funext cs s u; exact PE.outK_congr (by rw [alone_zp]) (by rw [alone_plc]) s u
theorem alone_out : (alone R i).out = R.out := by
  funext v j tr; unfold Par.out; rw [alone_outK, alone_shP, alone_shQ, alone_kind, alone_outP, alone_onW, alone_onQ, alone_priv]
theorem alone_conv : (alone R i).conv = R.conv := rfl
theorem alone_newTags : (alone R i).newTags = R.newTags := rfl
theorem alone_valid (tags : List Tag) (J : Join) (tr : List Reply) (x : Reply) (nm : Tn) {j : Id} (ne : j ≠ i) :
    (alone R i).Valid tags J i tr x nm j ↔ x.prv.ok j = true :=
  ⟨fun h => h.1, fun h => ⟨h, .inl (decide_eq_true ne)⟩⟩
theorem alone_false (tags : List Tag) (J : Join) (tr : List Reply) (x : Reply) :
    (alone R i).falseTags tags J i tr x = (alone R i).falseTags [] J0 i tr x := by
  unfold Par.falseTags
  split
  · split
    · refine List.filter_congr fun j _ => ?_
      by_cases ne : j = i
      · simp [ne]
      · simp only [alone_valid _ _ _ _ _ ne]
    · rfl
  · rfl

theorem step_alone (ω : Om) (t : RunSt) (J : Join) (x : Reply) (hJ : t.join i = some J)
    (hd : t.dead i = false) (hr : (t.tr i).length < R.stop i) :
    (alone R i).step ω t (.reply i x) =
      match verdict R i (t.tr i) (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent x with
      | .drop => (.quiet, { t with dead := upd t.dead i true })
      | .complain j => (if R.kind = .batch then .complaint j else .quiet, { t with dead := upd t.dead i true })
      | .ok _ => (alone R i).emit ω t J i (t.tr i ++ [x]) := by
  have eq : ((alone R i).Form i (t.tr i).length x ∧ (alone R i).Own ω J i (t.tr i) x) = (R.Form i (t.tr i).length x ∧
      ∀ L, R.lst (t.tr i).length = some L → i ∈ L.snd → x.com.ents i = (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent) := by
    unfold Par.Own; rw [alone_Form, alone_lst, alone_send]
  have et : (alone R i).test ((t.tr i).map (·.com)) x.com = R.test ((t.tr i).map (·.com)) x.com := by rw [alone_test]
  unfold Par.step verdict
  simp only [hJ]
  rw [if_neg (show ¬ (t.dead i = true ∨ (alone R i).stop i ≤ (t.tr i).length) by rw [hd, alone_stop]; simp; omega), alone_false]
  by_cases c : R.Form i (t.tr i).length x ∧ ∀ L, R.lst (t.tr i).length = some L → i ∈ L.snd →
      x.com.ents i = (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent
  · have c' : (alone R i).Form i (t.tr i).length x ∧ (alone R i).Own ω J i (t.tr i) x := eq.mpr c
    rw [if_neg (not_not_intro c'), if_neg (not_not_intro c)]
    cases (alone R i).falseTags [] J0 i (t.tr i) x with
    | cons j l => rfl
    | nil =>
      dsimp only
      by_cases ts : R.test ((t.tr i).map (·.com)) x.com
      · have ts' : (alone R i).test ((t.tr i).map (·.com)) x.com := et.mpr ts
        rw [if_pos ts, if_pos ts']
      · have ts' : ¬ (alone R i).test ((t.tr i).map (·.com)) x.com := fun z => ts (et.mp z)
        rw [if_neg ts, if_neg ts']
  · have c' : ¬ ((alone R i).Form i (t.tr i).length x ∧ (alone R i).Own ω J i (t.tr i) x) := fun z => c (eq.mp z)
    rw [if_pos c, if_pos c']
theorem step_run (ω : Om) (t : RunSt) (J : Join) (x : Reply) (e : Id → Vec) (hJ : t.join i = some J) (hd : t.dead i = false)
    (hr : (t.tr i).length < R.stop i) (hv : verdict R i (t.tr i) (R.send (view R.C ω i J) J.key i (t.tr i)).ent x = .ok e)
    (ht : ∀ nm snd rcv len, R.lst (t.tr i).length = some ⟨some nm, snd, rcv, len⟩ → i ∈ rcv → ∀ j ∈ snd, j ≠ i → x.prv.ok j = true →
      R.C j = false → J.link j = true ∧ (⟨nm, j, i, (t.tr i).map (·.com), x.com.ents j⟩ : Tag) ∈ t.tags) :
    R.step ω t (.reply i x) = R.emit ω t J i (t.tr i ++ [x]) := by
  unfold verdict at hv
  split at hv
  · cases hv
  rename_i c
  split at hv
  · cases hv
  rename_i fa
  split at hv
  case isFalse => cases hv
  rename_i ts
  have fr : R.falseTags t.tags J i (t.tr i) x = [] := by
    unfold Par.falseTags at fa ⊢
    rw [alone_lst] at fa
    split
    · rename_i nm snd rcv len el
      rw [el] at fa
      dsimp only at fa
      split
      · rename_i hi
        rw [if_pos hi] at fa
        refine List.filter_eq_nil_iff.2 fun j hj h => ?_
        have h := _root_.of_decide_eq_true h
        have ok : x.prv.ok j = true := byContradiction fun n =>
          List.filter_eq_nil_iff.1 fa j hj (decide_eq_true ⟨h.1, fun v => n v.1⟩)
        refine h.2 ⟨ok, ?_⟩
        cases hc : R.C j
        · exact .inr (ht nm snd rcv len el hi j hj h.1 ok hc)
        · exact .inl rfl
      · rfl
    · rfl
  unfold Par.step
  simp only [hJ]
  have c' : ¬ ¬ (R.Form i (t.tr i).length x ∧ R.Own ω J i (t.tr i) x) := c
  rw [if_neg (show ¬ (t.dead i = true ∨ R.stop i ≤ (t.tr i).length) by rw [hd]; simp; omega), if_neg c', fr]
  exact if_pos ts
theorem verdict_ok {tr : List Reply} {last : Vec} {x : Reply} {e : Id → Vec} (h : verdict R i tr last x = .ok e) :
    R.Form i tr.length x ∧ (∀ L, R.lst tr.length = some L → i ∈ L.snd → x.com.ents i = last) ∧
      (alone R i).falseTags [] J0 i tr x = [] ∧ R.test (tr.map (·.com)) x.com ∧ e = x.com.ents := by
  unfold verdict at h
  split at h
  · cases h
  rename_i c
  split at h
  · cases h
  rename_i fa
  split at h
  case isFalse => cases h
  rename_i ts
  have c := Classical.not_not.1 c
  cases h; exact ⟨c.1, c.2, fa, ts, rfl⟩
theorem verdict_bit {tr : List Reply} {last : Vec} {x : Reply} {e : Id → Vec} (h : verdict R i tr last x = .ok e) {nm snd rcv len}
    (el : R.lst tr.length = some ⟨some nm, snd, rcv, len⟩) (hi : i ∈ rcv) {j : Id} (hj : j ∈ snd) (ne : j ≠ i) : x.prv.ok j = true := by
  have fa := (verdict_ok h).2.2.1
  unfold Par.falseTags at fa
  rw [alone_lst, el] at fa
  dsimp only at fa
  rw [if_pos hi] at fa
  exact byContradiction fun n => List.filter_eq_nil_iff.1 fa j hj (decide_eq_true ⟨ne, fun v => n v.1⟩)
theorem step_alone_inv (ω : Om) (t : RunSt) (x : Reply) (h : ((alone R i).step ω t (.reply i x)).1 ≠ .quiet)
    (h' : ∀ j, ((alone R i).step ω t (.reply i x)).1 ≠ .complaint j) :
    ∃ J, t.join i = some J ∧ t.dead i = false ∧ (t.tr i).length < R.stop i ∧
      verdict R i (t.tr i) (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent x = .ok x.com.ents ∧
      (alone R i).step ω t (.reply i x) = (alone R i).emit ω t J i (t.tr i ++ [x]) := by
  cases hJ : t.join i with
  | none => exact absurd (by unfold Par.step; simp only [hJ]) h
  | some J =>
    by_cases c : t.dead i = true ∨ (alone R i).stop i ≤ (t.tr i).length
    · exact absurd (by unfold Par.step; simp only [hJ]; rw [if_pos c]) h
    have hd : t.dead i = false := by cases e : t.dead i; rfl; exact absurd (.inl e) c
    have hr : (t.tr i).length < R.stop i := Nat.lt_of_not_le fun e => c (.inr e)
    have e : (alone R i).step ω t (.reply i x) =
        match verdict R i (t.tr i) (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent x with
        | .drop => (.quiet, { t with dead := upd t.dead i true })
        | .complain j => (if R.kind = .batch then .complaint j else .quiet, { t with dead := upd t.dead i true })
        | .ok _ => (alone R i).emit ω t J i (t.tr i ++ [x]) := step_alone ω t J x hJ hd hr
    cases v : verdict R i (t.tr i) (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent x with
    | drop => rw [v] at e; exact absurd (by rw [e]) h
    | complain j =>
      rw [v] at e; dsimp only at e
      by_cases k : R.kind = .batch
      · rw [if_pos k] at e; exact absurd (by rw [e]) (h' j)
      · rw [if_neg k] at e; exact absurd (by rw [e]) h
    | ok en => rw [v] at e; exact ⟨J, rfl, hd, hr, by rw [← (verdict_ok v).2.2.2.2]; exact v, e⟩

end E2E.TR
