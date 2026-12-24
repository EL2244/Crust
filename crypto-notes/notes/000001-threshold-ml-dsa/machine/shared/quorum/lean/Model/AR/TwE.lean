import Model.AR.TwD
namespace E2E.AR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {P Q : RProc K}

abbrev FCl := Nat × Lab × Id × Id
def ncalls (b : ISt K) (l : List FCl) : List (KN K × Lab × Id × Id) := l.map fun e => (b.name e.1, e.2)
theorem ncalls_eq (b : ISt K) (R : Par) (i : Id) (pk : Id → Nat) (rk : List (Id × Nat)) : ncalls b (fcalls R i pk rk) =
    (rk.map fun e => (e.1, b.name e.2)).flatMap (fun e => (lanesL i e.1).map fun l => (e.2, l)) ++
      if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (b.name (pk j), Lab.late, lo i j, hi i j) else [] := by
  unfold fcalls lanesL ncalls
  rw [List.map_append, List.map_flatMap, List.flatMap_map]
  refine congr (congrArg _ (congrArg (List.flatMap · rk) (funext fun e => ?_))) ?_
  · simp only [List.map_append, List.map_flatMap, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  · split
    · rw [List.map_map]; rfl
    · rfl
theorem find_snd (k : Lab × Id × Id) : ∀ (l : List FCl) (bs : List Big), ((l.zip bs).find? fun x => x.1.2 = k).map (·.2) =
    (((l.map (·.2)).zip bs).find? fun x => x.1 = k).map (·.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, z :: bs => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    cases decide (a.2 = k)
    · exact find_snd k l bs
    · rfl
theorem mkS_congr {l l' : List FCl} (h : l.map (·.2) = l'.map (·.2)) (bp bq : List Big) : mkS l bp bq = mkS l' bp bq := by
  unfold mkS; simp only [find_snd, h]
theorem Fetched.fn {b : ISt K} {rid : Y} {l l' : List FCl} {k k' : Strm} (e : ncalls b l = ncalls b l') (h : Fetched b rid l k)
    (h' : Fetched b rid l' k') : k = k' := by
  obtain ⟨bp, bq, rfl, a2, a3, a4, a5⟩ := h; obtain ⟨bp', bq', rfl, b2, b3, b4, b5⟩ := h'
  have go : ∀ (m : Bool) (u u' : List Big), u.length = l.length → u'.length = l'.length →
      (∀ e ∈ l.zip u, ans b (b.name e.1.1) (fcall rid m e.1.2.1 e.1.2.2.1 e.1.2.2.2) = some e.2) →
      (∀ e ∈ l'.zip u', ans b (b.name e.1.1) (fcall rid m e.1.2.1 e.1.2.2.1 e.1.2.2.2) = some e.2) → u = u' := fun m u u' h1 h2 h3 h4 =>
    zip_fn (l := ncalls b l) (p := fun e z => ans b e.1 (fcall rid m e.2.1 e.2.2.1 e.2.2.2) = some z)
      (fun e _ _ (a : ans b e.1 _ = _) (a' : ans b e.1 _ = _) => Option.some.inj (a.symm.trans a')) (by simpa [ncalls] using h1) (by rw [e]; simpa [ncalls] using h2)
      (fun z hz => by
        unfold ncalls at hz; rw [List.zip_map_left] at hz
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz; exact h3 v hv)
      fun z hz => by
        rw [e] at hz; unfold ncalls at hz; rw [List.zip_map_left] at hz
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz; exact h4 v hv
  rw [go false _ _ a2 b2 a4 b4, go true _ _ a3 b3 a5 b5]
  refine mkS_congr ?_ _ _
  have := congrArg (List.map fun e : KN K × Lab × Id × Id => e.2) e
  simpa [ncalls, List.map_map, Function.comp_def] using this
theorem pair_lists {α β γ : Type} (f g : α × β → γ) : ∀ {l l' : List (α × β)}, l.map (·.1) = l'.map (·.1) →
    (∀ e ∈ l, ∀ e' ∈ l', e.1 = e'.1 → f e = g e') → l.map (fun e => (e.1, f e)) = l'.map fun e => (e.1, g e)
  | [], [], _, _ => rfl
  | a :: l, a' :: l', h, H => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [List.map_cons, List.map_cons, pair_lists f g h2 fun e he e' he' => H e (List.mem_cons_of_mem _ he) e' (List.mem_cons_of_mem _ he'),
      H a List.mem_cons_self a' List.mem_cons_self h1]
    exact congrArg (fun t => (t, g a') :: _) h1
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
def OneD (c : Cx) (s : RWorld K) (x : SB K) : Prop :=
  ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p, d.name = d'.name → d.key = d'.key ∧ d.share = d'.share ∧ d.old = d'.old ∧
    ∀ j : Id, j.val < (c.U.com p.1).N → j ≠ oldId p.2 → x.1.name (d.pk j) = x.1.name (d'.pk j)
theorem Static.one_draw (so : Sound x) (B : Old P → OneD c s x) (st : Static c s x P) (st' : Static c s x Q) (e1 : P.hd = Q.hd) (e2 : P.name = Q.name)
    (e3 : P.i = Q.i) (e4 : P.nonce = Q.nonce) : P.p = Q.p ∧ (P.share = Q.share ∧ P.old = Q.old) ∧ x.1.name P.sv = x.1.name Q.sv ∧
      (∀ e ∈ P.cts, ∀ e' ∈ Q.cts, e.1 = e'.1 → e.2.1 = e'.2.1 ∧ x.1.name e.2.2 = x.1.name e'.2.2) ∧
      ∀ j ∈ others c.U P, j ∉ keyPlaces (c.U.par P.hd) P.i → x.1.name (P.pk j) = x.1.name (Q.pk j) := by
  have ep : P.p = Q.p := by rw [st.party, st'.party, e1, e3]
  have eo : Old P ↔ Old Q := by unfold Old; rw [e1, e3]
  obtain ⟨per, sd, k, z, _, _, a4, a5, a6, a7⟩ := st.draw
  obtain ⟨per', sd', k', z', _, _, b4, b5, b6, b7⟩ := st'.draw
  obtain ⟨f1, f2, f3⟩ := (so.nonce _ _ _ _ a5).2 _ _ _ _ b5 (a6.trans (e4.trans b6.symm))
  have sv : x.1.name P.sv = x.1.name Q.sv := by rw [a4, b4, f1, f2, f3]
  have ld : Old P → (P.share = Q.share ∧ P.old = Q.old) ∧ ∀ j : Id, j.val < (c.U.com P.p.1).N → j ≠ oldId P.p.2 →
      j ∉ keyPlaces (c.U.par P.hd) P.i → x.1.name (P.pk j) = x.1.name (Q.pk j) := fun o => by
    obtain ⟨d, d1, d2, _, d4, d6, d5⟩ := (twIte.1 st.load).1 o
    obtain ⟨d', g1, g2, _, g4, g6, g5⟩ := (twIte.1 st'.load).1 (eo.1 o)
    obtain ⟨_, t2, t4, t3⟩ := B o _ st.upright d d1 d' (ep ▸ g1) (Option.some.inj (d2.trans (e2.trans g2.symm)))
    exact ⟨⟨by rw [d4, g4, t2, e1, e3], by rw [d6, g6, t4]⟩, fun j a b n => by rw [d5 j n, g5 j (by rw [← e1, ← e3]; exact n), t3 j a b]⟩
  refine ⟨ep, ?_, sv, fun e he e' he' ee => ?_, fun j hj n => ?_⟩
  · by_cases o : Old P
    · exact (ld o).1
    · rw [(twIte.1 st.load).2 o, (twIte.1 st'.load).2 fun q => o (eo.2 q), st.noload o, st'.noload fun q => o (eo.2 q)]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, tg, u1, _, u2⟩ := a7 e he; obtain ⟨_, tg', v1, _, v2⟩ := b7 e' he'
    rw [← e1, ← ee] at v2
    rw [sv, e1, e2, e3, ee] at u1
    have : tg = tg' := by
      rcases u2 with rfl | ⟨_, ek, w1, rfl⟩ <;> rcases v2 with rfl | ⟨_, ek', w2, rfl⟩
      · rfl
      · rcases so.lab.aim _ _ _ _ _ with q | q
        · rw [u1] at q; cases q
        · rw [v1] at q; cases q
      · rcases so.lab.aim _ _ _ _ _ with q | q
        · rw [v1] at q; cases q
        · rw [u1] at q; cases q
      · rw [Option.some.inj (w1.symm.trans w2)]
    rw [this] at u1
    exact Prod.mk.inj (Option.some.inj (u1.symm.trans v1))
  · obtain ⟨o, _, q, j0, rfl, a, b, _⟩ := old_case st hj n
    exact (ld o).2 _ a (fun e => b (Fin.ext (congrArg (fun t : Id => t.val) e))) n
theorem rk_names {rid : Y} {R : Par} {i : Id} {pk pk' : Id → Nat} {rk rk' : List (Id × Nat)} (h : rk.map (·.1) = partners R i)
    (h' : rk'.map (·.1) = partners R i) (a : ∀ e ∈ rk, DerN x (x.1.name (pk e.1)) (.run rid (lo i e.1) (hi i e.1)) (x.1.name e.2))
    (a' : ∀ e ∈ rk', DerN x (x.1.name (pk' e.1)) (.run rid (lo i e.1) (hi i e.1)) (x.1.name e.2))
    (ek : ∀ j ∈ partners R i, x.1.name (pk j) = x.1.name (pk' j)) :
    rk.map (fun e => (e.1, x.1.name e.2)) = rk'.map fun e => (e.1, x.1.name e.2) :=
  pair_lists (fun e => x.1.name e.2) (fun e => x.1.name e.2) (h.trans h'.symm) fun e he e' he' ee => by
    have b := a' e' he'
    rw [← ee, ← ek _ (h ▸ List.mem_map_of_mem he)] at b
    exact (a e he).fn b
theorem Kin.ncalls (k : Kin c.U x.1 P Q) : ncalls x.1 (fcalls (c.U.par P.hd) P.i P.pk P.rk) = ncalls x.1 (fcalls (c.U.par P.hd) P.i Q.pk Q.rk) := by
  rw [ncalls_eq, ncalls_eq, k.rk]
  congr 1
  split
  · exact List.map_congr_left fun j hj => by
      rw [k.pk j (S_others (List.mem_filter.1 hj).1 (by simpa using (List.mem_filter.1 hj).2))]
  · rfl
theorem Seeds.fn {th l l'} (h : Seeds c x P th l) (h' : Seeds c x Q th l') (e1 : P.hd = Q.hd) (e2 : P.i = Q.i)
    (e3 : x.1.name P.sv = x.1.name Q.sv) : l.map x.1.name = l'.map x.1.name := by
  have ln : l.length = l'.length := by rw [h.1, h'.1, e1, e2]
  refine List.ext_getElem (by simpa using ln) fun n a a' => ?_
  simp only [List.length_map] at a a'
  rw [List.getElem_map, List.getElem_map, (h.2 n _ (List.getElem?_eq_getElem a)).2, (h'.2 n _ (List.getElem?_eq_getElem a')).2, e3, e2]
theorem twFirst (so : Sound x) (B : Old P → OneD c s x) (st : Static c s x P) (st' : Static c s x Q) {ns cts rc rid th pk rk ns' cts' rc' rid' pk' rk'}
    (k : KeysUp c x P ns cts rc rid th pk rk) (k' : KeysUp c x Q ns' cts' rc' rid' th pk' rk') (ei : P.i = Q.i) :
    rid = rid' ∧ rc = rc' ∧ P.hd = Q.hd ∧ P.name = Q.name ∧ P.nonce = Q.nonce ∧ P.p = Q.p ∧ (P.share = Q.share ∧ P.old = Q.old) ∧
      x.1.name P.sv = x.1.name Q.sv ∧ (∀ j ∈ others c.U P, x.1.name (pk j) = x.1.name (pk' j)) ∧
      rk.map (fun e => (e.1, x.1.name e.2)) = rk'.map fun e => (e.1, x.1.name e.2) := by
  obtain ⟨rfl, f2, rfl⟩ := PCall.first.inj (k.hth.inj so k'.hth)
  obtain ⟨e1, e2, _⟩ := PCall.rid.inj (k.hrid.inj so k'.hrid)
  rw [← e1] at f2
  have e4 : P.nonce = Q.nonce := by rw [← k.own, ← k'.own, ← ei]; exact List.map_inj_left.1 f2 _ st.place
  obtain ⟨g1, g2, g3, g4, g5⟩ := st.one_draw so B st' e1 e2 ei e4
  have ec : ∀ j ∈ keyPlaces (c.U.par P.hd) P.i, cts j = cts' j := by
    obtain ⟨z, a1, a2⟩ := k.rcpt; obtain ⟨z', b1, b2⟩ := k'.rcpt
    rw [← e1, ← ei] at b2
    have := so.inj _ _ _ _ rfl rfl a1 b1 (Option.some.inj (a2.symm.trans b2))
    have := Part.cts.inj (KCall.rcpt.inj (Call.key.inj this).2).1
    have p1 : P.cts.map (fun e => cts e.1) = (keyPlaces (c.U.par P.hd) P.i).map cts := by rw [← st.cts_places, List.map_map]; rfl
    have p2 : Q.cts.map (fun e => cts' e.1) = (keyPlaces (c.U.par P.hd) P.i).map cts' := by
      rw [e1, ei, ← st'.cts_places, List.map_map]; rfl
    rw [p1, p2] at this; exact List.map_inj_left.1 this
  have ek : ∀ j ∈ others c.U P, x.1.name (pk j) = x.1.name (pk' j) := fun j hj => by
    by_cases n : j ∈ keyPlaces (c.U.par P.hd) P.i
    · have n1 := n; have n2 := n
      rw [← st.cts_places] at n1; rw [e1, ei, ← st'.cts_places] at n2
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 n1; obtain ⟨e', he', ee⟩ := List.mem_map.1 n2
      obtain ⟨tk, a1, a2⟩ := k.new; obtain ⟨tk', b1, b2⟩ := k'.new
      obtain ⟨_, nn, a3, a4⟩ := a2 e he; obtain ⟨_, nn', b3, b4⟩ := b2 e' he'
      obtain ⟨h1, h2⟩ := g4 e he e' he' ee.symm
      rw [← e1, ← e2] at b1; cases a1.fn b1
      rw [ee, ← ec _ n, ← g1] at b3; cases Option.some.inj (a3.2.symm.trans b3.2)
      rw [ee, ← ec _ n, ← h1, ← h2, ← e1, ← ei] at b4; exact a4.fn b4
    · rw [k.old j n, k'.old j (by rw [← e1, ← ei]; exact n)]; exact g5 j hj n
  exact ⟨rfl, rfl, e1, e2, e4, g1, g2, g3, ek, rk_names k.rk_places (by rw [k'.rk_places, e1, ei]) (fun e he => (k.rks e he).2)
    (fun e he => ei ▸ (k'.rks e he).2) fun j hj => ek j (partners_others hj)⟩
theorem twPlanS (k : Kin c.U x.1 P Q) (e : Q.hd = P.hd) (ei : Q.i = P.i) (er : Q.rid = P.rid)
    (rk : P.rk.map (·.1) = partners (c.U.par P.hd) P.i) (alts rid) : planS c.U alts x.1 Q rid = planS c.U alts x.1 P rid := by
  have eq : ∀ T : RProc K, planS c.U alts x.1 T rid = ((ncalls x.1 (fcalls (c.U.par T.hd) T.i T.pk T.rk)).filter fun e => !(c.U.par T.hd).C (otherL T.i e.2)).flatMap
      fun e => [((e.1, fcall rid false e.2.1 e.2.2.1 e.2.2.2), .p (kix alts x.1 T (otherL T.i e.2)) e.2.1 e.2.2.1 e.2.2.2),
        ((e.1, fcall rid true e.2.1 e.2.2.1 e.2.2.2), .q (kix alts x.1 T (otherL T.i e.2)) e.2.1 e.2.2.1 e.2.2.2)] := fun T => by
    unfold planS ncalls; rw [List.filter_map, List.flatMap_map]; rfl
  rw [eq, eq, e, ei, ← k.ncalls]
  have go : ∀ {α β : Type} {f g : α → List β} {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := fun {_ _ f g l} h => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
  refine go fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ha).1
  have o : otherL P.i d.2 ∈ others c.U P := by
    rcases (used_iff P.pk P.rk rk d.2.1 d.2.2.1 d.2.2.2).2 ⟨d, hd, rfl⟩ with ⟨j, hj, q⟩ | ⟨_, _, j, hj, ne, q1, q2⟩
    · rw [other_lanes (partner_neL hj) (mem_lanes.2 q)]; exact partners_others hj
    · rw [show d.2 = (d.2.1, lo P.i j, hi P.i j) by rw [← q1, ← q2], other_lohi ne]; exact S_others hj ne
  have : kix alts x.1 Q (otherL P.i d.2) = kix alts x.1 P (otherL P.i d.2) := by unfold kix; rw [er, ei, k.pk _ o]
  dsimp only; rw [this]

end E2E.AR
