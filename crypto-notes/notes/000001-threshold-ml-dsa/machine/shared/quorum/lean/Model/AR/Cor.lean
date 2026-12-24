import Model.AR.CorA
import Model.AR.IdC
import Model.AR.Twin
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {p : Party}

theorem party_cases (hd : Head) (j : Id) : (j.val < 128 ∧ (partyAt hd j).1 = hd.desc ∧ j = oldId (partyAt hd j).2) ∨
    (128 ≤ j.val ∧ (partyAt hd j).1 = hd.newDesc ∧ j = newId (partyAt hd j).2) := by
  unfold partyAt; split
  · exact .inl ⟨‹_›, rfl, rfl⟩
  · exact .inr ⟨by omega, rfl, Fin.ext (by simp only [newId]; omega)⟩
theorem party_old (hd : Head) (i : Fin 128) : partyAt hd (oldId i) = (hd.desc, i) := dif_pos i.isLt
theorem party_new (hd : Head) (i : Fin 128) : partyAt hd (newId i) = (hd.newDesc, i) := by
  unfold partyAt; rw [dif_neg (by simp only [newId]; omega)]; simp [newId]
theorem mem_placesOf {U : Setup} {D i} {W : World} {n : Nat} {j : Id} :
    (n, j) ∈ AL.placesOf U D i W ↔ ∃ r, W.runs[n]? = some r ∧ AL.Hits U D i (partyAt r.hd j) := by
  unfold AL.placesOf; rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨r, m⟩, h, q⟩
    have e := List.mem_zipIdx_iff_getElem?.1 h
    rcases List.mem_append.1 q with q | q <;> split at q <;> first | (cases q; done) | skip
    all_goals rename_i a; cases List.mem_singleton.1 q
    · exact ⟨r, e, by rw [party_old]; exact a⟩
    · exact ⟨r, e, by rw [party_new]; exact a⟩
  · rintro ⟨r, e, a⟩
    refine ⟨(r, n), List.mem_zipIdx_iff_getElem?.2 e, List.mem_append.2 ?_⟩
    have a2 : (partyAt r.hd j).2 = i := a.1
    rcases party_cases r.hd j with ⟨_, -, q⟩ | ⟨_, -, q⟩ <;> rw [a2] at q <;> subst q
    · rw [party_old] at a; exact .inl (by rw [if_pos a]; exact List.mem_cons_self)
    · rw [party_new] at a; exact .inr (by rw [if_pos a]; exact List.mem_cons_self)
theorem hits_code (ca : c.U.Can p) {q : Party} {n : Nat} (h : n ≤ c.cap.run) :
    AL.Hits (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 (code c.cap q.1 n, q.2) ↔ q = p := by
  unfold AL.Hits Setup.Can; dsimp only
  rw [code_div h, wide_com _ h]
  exact ⟨fun a => Prod.ext a.2.1 a.1, fun e => by subst e; exact ⟨rfl, rfl, ca⟩⟩
theorem add_C {U : Setup} (ca : U.Can p) (hd : Head) (j : Id) : ((U.add p).par hd).C j = ((U.par hd).C j || decide (partyAt hd j = p)) := by
  rw [C_eq, C_eq]
  generalize partyAt hd j = q
  simp only [Setup.add, Setup.addOn, Setup.recor, Cmt.bad]
  by_cases e : q = p
  · subst e; simp [ca, ca.1]
  · have : ¬ (q.2 = p.2 ∧ q.1 = p.1 ∧ U.Can (q.1, p.2)) := fun a => e (Prod.ext a.2.1 a.1)
    simp only [this, e, decide_false, Bool.or_false]; rfl
theorem place_old {U : Setup} {hd : Head} {j : Id} (k : hd.kind ≠ .reshare) (m : j ∈ (U.par hd).places) : j.val < 128 := by
  simp only [Par.places, Setup.par, if_neg k, List.mem_append, List.mem_map] at m
  rcases m with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact a.isLt
/-- The ideal party of a stored share, and its line in the log. -/
theorem Inv0.holder (I : Inv0 c cur s x σ z) {d : RDisk} (h : DiskOk c s x σ z p d) :
    DiskWas c σ z p d ∧ ∃ n k, .wrote n (holderOf c.cap σ p (some d.name)) k ∈ z.w.1.log := by
  obtain ⟨P, ρ, d', co, a1, a2, _, a3, _, _, _, fn, _, _, a4, g1, g2, g4, g3⟩ := h
  obtain ⟨⟨t, n⟩, ht, en⟩ := Option.map_eq_some_iff.1 a4
  have no : P.hd.kind ≠ .batch ∧ ¬ Old P := by
    rcases co.shape with q | q | q
    · omega
    · exact absurd a1 q.2.2.1
    · exact ⟨q.2.2.1, q.2.2.2.2.1⟩
  have ep : partyI c σ ρ.rid P = holderOf c.cap σ p (some d.name) := by
    have : (if P.i.val < 128 then (if P.hd.kind = .keygen then σ.num ρ.rid else idxOf σ.names P.name) else σ.num ρ.rid) = σ.num ρ.rid := by
      split
      · rw [if_pos (Classical.byContradiction fun q => no.2 ⟨q, ‹_›⟩)]
      · rfl
    unfold partyI Sh.rid holderOf; dsimp only
    rw [hdI_party, this, ← co.static.party, a3]
    simp only [idxOf, ht, Option.map_some, Option.getD_some, ← en]
  refine ⟨⟨by rw [ht]; rfl, d', ep ▸ g1, g2, g4, ep ▸ g3⟩, ?_⟩
  obtain ⟨nb, Q, m, ρ', tp, e1, e2, -⟩ := I.fin _ _ fn
  obtain ⟨-, P', -, cu⟩ := I.top Q m ρ' tp (e1 ▸ nb)
  obtain ⟨_, rg⟩ := tp.1.1
  obtain ⟨_, cq⟩ := rg.sent.core'
  have sm := cq.same_rid I.sound co e1
  obtain ⟨cm, -, -, -, la⟩ := cu.last (by rw [e1, e2]; exact fn)
  rw [if_neg (sm.1 ▸ no.1)] at la
  obtain ⟨-, ⟨_, -, -, -, -, w⟩, -⟩ := la
  have : P'.p = partyI c σ ρ.rid P := by rw [cu.alike.1]; unfold partyI; rw [sm.1, sm.2.1, e1, e2]
  exact ⟨_, _, ep ▸ this ▸ w⟩

theorem stCor (K : Kem1) : StCor K := fun c p s x σ z H ca => by
  have I := H.inv.toInv0
  have lt : ∀ {n j}, (n, j) ∈ AL.placesOf (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 z.w.1 → n < s.rids.length := fun m =>
    let ⟨_, e, _⟩ := mem_placesOf.1 m; I.runs.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  refine ⟨(PF.mass_map _ _).trans (expo_mass _ _ fun a m => ?_), fun r hr => ?_⟩
  · have l := lt (n := a.1) (j := a.2) m
    obtain ⟨_, _, _, _, _, _, -, -, e⟩ := I.ridok _ (List.getElem_mem l)
    have : σ.num s.rids[a.1] = a.1 := by unfold Sh.num; rw [I.rids]; exact I.runs.2.2.2.1.idxOf_getElem _ l
    exact ⟨_, this ▸ e⟩
  obtain ⟨u, hu, rfl⟩ := supp_map hr
  obtain ⟨h1, h2, h3⟩ := expo_run _ _ u hu
  refine ⟨rfl, ⟨rfl, rfl, h1, fun n q => h2 n fun j m => by have := lt m; omega⟩, fun rid hd name nl ω q t hs hr e => ?_, fun d hd => ?_⟩
  · obtain ⟨hd', name', nl', _, _, _, hs', ra, -⟩ := I.ridok rid hr
    cases hs'.inj I.sound hs
    have mem : ∀ j, (σ.num rid, j) ∈ AL.placesOf (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 z.w.1 ↔ partyAt hd j = p := fun j => by
      have b : (if j.val < 128 then (if hd.kind = .keygen then σ.num rid else idxOf σ.names name) else σ.num rid) ≤ c.cap.run := by
        have := I.num_le hr; have := I.idx_le name
        split
        · split <;> assumption
        · assumption
      rw [mem_placesOf, ← hits_code ca b, ← hdI_party]
      exact ⟨fun ⟨_, a, b⟩ => by rw [ra.2.1] at a; cases a; exact b, fun b => ⟨_, ra.2.1, b⟩⟩
    obtain ⟨g1, g2⟩ := h3 _ _ _ _ _ e
    have ep : (c.U.add p).par hd = { c.U.par hd with
        C := fun j => (c.U.par hd).C j || decide ((σ.num rid, j) ∈ AL.placesOf (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 z.w.1) } := by
      exact congrArg (fun g => ({ c.U.par hd with C := g } : Par)) (funext fun j => (add_C ca hd j).trans (by simp only [mem]))
    refine ⟨ep ▸ g1, fun e v j b1 b2 b3 b4 b5 _ b7 => g2 e v j b1 b2 (fun a m => ?_) b4 ((mem j).2 b5) ?_⟩
    · have ma := List.mem_filter.1 (b3 a m); have mj := List.mem_filter.1 (b3 j b4)
      refine ⟨by simpa using ma.2, fun y => ?_⟩
      have y := ((mem a).1 y).trans b5.symm
      have k : hd.desc = hd.newDesc → hd.kind ≠ .reshare := fun a b => b7 b a
      rcases party_cases hd a with ⟨_, a2, a3⟩ | ⟨_, a2, a3⟩ <;> rcases party_cases hd j with ⟨_, j2, j3⟩ | ⟨_, j2, j3⟩
      · rw [a3, y, ← j3]
      · have := place_old (k (by rw [← a2, y, j2])) mj.1; omega
      · have := place_old (k (by rw [← j2, ← y, a2])) ma.1; omega
      · rw [a3, y, ← j3]
    · by_cases k : hd.kind = .reshare
      · simp [AD.far, Setup.par, k]
      · have := place_old k (List.mem_filter.1 (b3 j b4)).1
        simp only [AD.far, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inr (by omega)
  · have ok := (I.disk p d hd).resolve_left fun a => by have := a.1; unfold Corrupted AX.Cor at this; rw [ca.2.1] at this; cases this
    obtain ⟨⟨-, _, -, -, -, sh⟩, n, k, w⟩ := I.holder ok
    rw [← sh]
    refine look_zip_map _ (List.mem_filterMap.2 ⟨_, w, if_pos ?_⟩)
    exact (hits_code ca (I.idx_le _)).2 rfl

end E2E.AR
