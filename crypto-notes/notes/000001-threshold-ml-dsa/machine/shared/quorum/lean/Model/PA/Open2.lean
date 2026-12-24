import Model.PA.Inv
namespace E2E.PA
open Lean.Grind MM MM.Pg Fields Classical Skel

theorem oldId_inj {a b : Fin 128} (h : oldId a = oldId b) : a = b := Fin.ext (show (oldId a).val = (oldId b).val from congrArg Fin.val h)
theorem mem_parties {c : Cmt} {i : Fin 128} : i ∈ c.parties ↔ i.val < c.N := by simp [Cmt.parties]
theorem parties_sorted (c : Cmt) : c.parties.Pairwise (· < ·) := (List.pairwise_lt_finRange 128).filter _
theorem parties_len {c : Cmt} (h : c.N ≤ 128) : c.N ≤ c.parties.length := by
  have h1 : (List.range c.N).Nodup := List.nodup_range
  have h2 := h1.length_le_of_subset (l₂ := c.parties.map Fin.val) fun k hk =>
    List.mem_map.2 ⟨⟨k, by have := List.mem_range.1 hk; omega⟩, mem_parties.2 (List.mem_range.1 hk), rfl⟩
  simpa using h2
theorem par_C_old (U : Setup) (hd : Head) (i : Fin 128) : (U.par hd).C (oldId i) = (U.com hd.desc).bad i :=
  dif_pos i.isLt
theorem par_C_new (U : Setup) (hd : Head) (i : Fin 128) : (U.par hd).C (newId i) = (U.com hd.newDesc).bad i := by
  have h : ¬ (newId i).val < 128 := by simp [newId]
  show (if h : (newId i).val < 128 then _ else _) = _
  rw [dif_neg h]
  exact congrArg (U.com hd.newDesc).bad (Fin.ext (Nat.add_sub_cancel_left 128 i.val))
theorem exists_old {j : Id} (h : j.val < 128) : ∃ i, j = oldId i := ⟨⟨j.val, h⟩, rfl⟩
theorem exists_new {j : Id} (h : 128 ≤ j.val) : ∃ i, j = newId i :=
  ⟨⟨j.val - 128, by omega⟩, Fin.ext (by simp only [newId]; omega)⟩

theorem cor_len {R : Par} {c : Cmt} {p : Id → Bool} (g : Fin 128 → Id) (hp : ∀ j, p j = true → ∃ i, j = g i)
    (hC : ∀ i, R.C (g i) = c.bad i) :
    (R.cor ((List.finRange 256).filter p)).length ≤ (c.parties.filter c.cor).length := by
  have h1 : (R.cor ((List.finRange 256).filter p)).Nodup :=
    ((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist
  have h2 := h1.length_le_of_subset (l₂ := (c.parties.filter c.cor).map g) fun j hj => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hj
    obtain ⟨i, rfl⟩ := hp j (List.mem_filter.1 a).2
    rw [hC, Cmt.bad, Bool.and_eq_true, decide_eq_true_eq] at b
    exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨mem_parties.2 b.1, b.2⟩, rfl⟩
  simpa using h2

theorem W_prefix (hd : Head) : hd.W <+: hd.S := by
  unfold Head.W; split
  · exact List.take_prefix _ _
  · exact List.prefix_refl _
theorem W_sub {hd : Head} {i : Fin 128} (h : i ∈ hd.W) : i ∈ hd.S := (W_prefix hd).subset h
theorem W_plain {U : Setup} {hd : Head} (h : ¬ (U.par hd).pk) : hd.W = hd.S := if_neg h
theorem not_pk {R : Par} (h : R.kind ≠ .batch) : ¬ R.pk := fun x => h x.1
theorem W_drop (hd : Head) : hd.W ++ hd.S.drop hd.W.length = hd.S := List.prefix_iff_eq_append.1 (W_prefix hd)
theorem places_old (U : Setup) {hd : Head} (h : hd.kind ≠ .reshare) : (U.par hd).places = hd.S.map oldId := by
  have eN : (U.par hd).N = (hd.S.drop hd.W.length).map oldId := if_neg h
  have eS : (U.par hd).S = hd.W.map oldId := rfl
  rw [Par.places, eN, eS, ← List.map_append, W_drop]
theorem W_len {U : Setup} {hd : Head} (H : HeadOk U hd) : (U.com hd.desc).T ≤ hd.W.length := by
  unfold Head.W; split
  · rename_i c
    have := ((H.2.2.2.2.1 c.1).2.2 c.2).2.2
    rw [List.length_take]; omega
  · exact H.2.2.1.1

theorem par_ok {U : Setup} {hd : Head} (H : HeadOk U hd) : (U.par hd).Ok := by
  have h3 := W_len H
  obtain ⟨h1, h2, _, _, h5, _⟩ := H
  obtain ⟨a1, a2, a3, a4⟩ := U.fit hd.desc
  obtain ⟨b1, b2, b3, b4⟩ := U.fit hd.newDesc
  have ef : (U.par hd).f = ((U.com hd.desc).T - 1) / 2 := rfl
  have ef' : (U.par hd).f' = ((U.com hd.newDesc).T - 1) / 2 := rfl
  have eS : (U.par hd).S = hd.W.map oldId := rfl
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, fun hk => ⟨(h5 hk).1, (h5 hk).2.1⟩, fun hk np => ?_, fun hp => ?_, fun hk => ?_⟩
  · rw [eS, List.pairwise_map]; exact h1.sublist (W_prefix hd).sublist
  · intro i hi; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi; exact a.isLt
  · rw [eS, List.length_map]; omega
  · exact Nat.le_trans (cor_len oldId (fun j hj => exists_old (by simpa using hj)) (par_C_old U hd)) a4
  · have eN : (U.par hd).N = (hd.S.drop hd.W.length).map oldId := if_neg hk
    rw [eN, W_plain np, List.drop_length]; rfl
  · have nr : hd.kind ≠ .reshare := by rw [show hd.kind = .batch from hp.1]; decide
    have eN : (U.par hd).N = (hd.S.drop hd.W.length).map oldId := if_neg nr
    obtain ⟨c1, c2, _⟩ := (h5 hp.1).2.2 hp.2
    refine ⟨c1, ?_, ?_, fun i hi => ?_⟩
    · rw [places_old U nr, List.length_map]; exact c2
    · rw [places_old U nr, List.pairwise_map]; exact h1
    · rw [eN] at hi; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi; exact a.isLt
  · have eN : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos hk
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [eN, List.pairwise_map]
      exact (parties_sorted _).imp fun {a b} h => by
        show 128 + a.val < 128 + b.val
        have : a.val < b.val := h
        omega
    · intro i hi; rw [eN] at hi; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi; exact Nat.le_add_right _ _
    · rw [eN, List.length_map]; have := parties_len b3; omega
    · exact Nat.le_trans (cor_len newId (fun j hj => exists_new (by simpa using hj)) (par_C_new U hd)) b4

theorem headOk_of_admit {U : Setup} {s p hd name} (H : Admit U s p hd name) : HeadOk U hd := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨h1, h2, h3, fun hk => ?_, fun hk => ?_, fun hk e => ?_⟩ <;> rw [hk] at h4
  · exact h4.2.1
  · exact h4.2
  · have := h4.2.1; rw [e] at this; exact Nat.lt_irrefl _ this

theorem Static.place {U : Setup} {s : World} {P : Proc} (H : Static U s P) :
    P.i ∈ (U.par P.hd).places ∧ (U.par P.hd).C P.i = false ∧ (P.i ∈ (U.par P.hd).S → P.i.val < 128) ∧
      (¬ (U.par P.hd).pk → P.i.val < 128 → P.i ∈ (U.par P.hd).S) := by
  have old : P.p.1 = P.hd.desc → P.p.2 ∈ P.hd.S → P.i = oldId P.p.2 →
      P.i ∈ (U.par P.hd).places ∧ (U.par P.hd).C P.i = false ∧ (P.i ∈ (U.par P.hd).S → P.i.val < 128) ∧
      (¬ (U.par P.hd).pk → P.i.val < 128 → P.i ∈ (U.par P.hd).S) := fun e m ei => by
    have hS : ¬ (U.par P.hd).pk → P.i ∈ (U.par P.hd).S := fun np => ei ▸ List.mem_map.2 ⟨_, W_plain np ▸ m, rfl⟩
    refine ⟨?_, ?_, fun _ => ei ▸ P.p.2.isLt, fun np _ => hS np⟩
    · by_cases kr : P.hd.kind = .reshare
      · exact List.mem_append_left _ (hS (not_pk (by rw [show (U.par P.hd).kind = .reshare from kr]; decide)))
      · rw [places_old U kr, ei]; exact List.mem_map.2 ⟨_, m, rfl⟩
    · rw [ei, par_C_old, ← e, Cmt.bad, H.hon, Bool.and_false]
  rcases H.role with ⟨hk, e, ei⟩ | ⟨_, hl, ei⟩ | ⟨hk, e, ei⟩
  · exact old e (by rw [H.head.2.2.2.1 hk, mem_parties, ← e]; exact H.lt) ei
  · exact old hl.1 hl.2.1 ei
  · have eN : (U.par P.hd).N = (U.com P.hd.newDesc).parties.map newId := if_pos hk
    have hi : ¬ P.i.val < 128 := by rw [ei]; simp [newId]
    refine ⟨List.mem_append_right _ ?_, ?_, fun hS => absurd ((par_ok H.head).S_old _ hS) hi, fun _ h => absurd h hi⟩
    · rw [eN, ei]; exact List.mem_map.2 ⟨_, mem_parties.2 (e ▸ H.lt), rfl⟩
    · rw [ei, par_C_new, ← e, Cmt.bad, H.hon, Bool.and_false]

theorem down_old {R : Par} (h : R.kind = .keygen) (i : Fin 128) : down R (oldId i) = oldId i := by
  unfold down; rw [h]; rfl
theorem down_new {R : Par} (h : R.kind = .reshare) (i : Fin 128) : down R (newId i) = oldId i := by
  unfold down; rw [if_pos h]
  apply Fin.ext
  have := i.isLt
  simp only [newId, oldId, Fin.val_sub]
  show (256 - 128 + (128 + i.val)) % 256 = i.val
  omega
theorem up_old (i : Fin 128) : oldId i + 128 = newId i := by
  apply Fin.ext
  have := i.isLt
  simp only [newId, oldId, Fin.val_add]
  show (i.val + 128) % 256 = 128 + i.val
  omega

theorem follows {U : Setup} {hd hd' : Head} (H : HeadOk U hd) (H' : HeadOk U hd')
    (e : (hd'.kind = .keygen ∧ hd.desc = hd'.desc) ∨ (hd'.kind = .reshare ∧ hd.desc = hd'.newDesc)) :
    Follows (U.par hd) (U.par hd') := by
  have ek : (U.par hd').kind = hd'.kind := rfl
  unfold Follows
  rcases e with ⟨hk, e⟩ | ⟨hk, e⟩
  · have hn : ¬ (U.par hd').kind = .reshare := by rw [ek, hk]; decide
    simp only [if_neg hn]
    refine ⟨by rw [ek, hk]; decide, congrArg (fun d => (U.com d).f) e, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      refine ⟨oldId a, List.mem_map.2 ⟨a, ?_, rfl⟩, down_old hk a⟩
      rw [W_plain (U := U) (not_pk (by rw [ek, hk]; decide)), H'.2.2.2.1 hk, mem_parties, ← e]; exact H.2.1 a (W_sub ha)
    · obtain ⟨a, rfl⟩ := exists_old hi
      rw [par_C_old, par_C_old, e]
  · have hn : (U.par hd').kind = .reshare := hk
    have eN : (U.par hd').N = (U.com hd'.newDesc).parties.map newId := if_pos hk
    simp only [if_pos hn]
    refine ⟨by rw [hn]; decide, congrArg (fun d => (U.com d).f) e, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      refine ⟨newId a, ?_, down_new hn a⟩
      rw [eN]; exact List.mem_map.2 ⟨a, mem_parties.2 (e ▸ H.2.1 a (W_sub ha)), rfl⟩
    · obtain ⟨a, rfl⟩ := exists_old hi
      rw [up_old, par_C_old, par_C_new, e]

theorem lens_batch {R : Par} (h : R.kind = .batch) : R.lens.length = 8 := by
  unfold Par.lens; rw [if_pos h, List.length_replicate]
theorem lens_keygen {R : Par} (h : R.kind = .keygen) : R.lens.length = 14 := by
  unfold Par.lens; rw [if_neg (by rw [h]; decide), keygen_counts.1]; rfl
theorem stop_keygen {R : Par} (h : R.kind = .keygen) (i : Id) : R.stop i = 22 := by
  have np : ¬ R.pk := not_pk (by rw [h]; decide)
  unfold Par.stop Par.k; rw [if_neg (by rw [h]; decide), if_neg fun x => np x.1, if_neg np, lens_keygen h]
theorem stop_batch {R : Par} (h : R.kind = .batch) {i : Id} (hk : R.keeps i) : R.stop i = R.k + 7 := by
  unfold Par.stop; rw [if_neg (by rw [h]; decide), if_neg hk.2]
theorem k_batch {R : Par} (h : R.kind = .batch) : 9 ≤ R.k ∧ R.k ≤ 10 := by
  unfold Par.k; rw [lens_batch h]; split <;> omega
theorem keeps_S {R : Par} (ok : R.Ok) (h : R.kind ≠ .reshare) {i : Id} (hi : i ∈ R.places) (hk : R.keeps i) : i ∈ R.S := by
  by_cases p : R.pk
  · exact Classical.byContradiction fun c => hk.2 ⟨p, c⟩
  · rwa [Par.places, ok.N_nil h p, List.append_nil] at hi

theorem getD_prefix {c0 cs : List Common} (hp : c0 <+: cs) {n : Nat} (hl : n < c0.length) :
    cs.getD n .nil = c0.getD n .nil := by
  obtain ⟨l, rfl⟩ := hp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
theorem rowOf_append (ns : List Nat) (xs ys : List (Nat → FP)) (h : ns.length ≤ xs.length) :
    rowOf ns (xs ++ ys) = rowOf ns xs := by
  induction ns generalizing xs with
  | nil => funext t; cases xs <;> cases ys <;> rfl
  | cons n ns ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      funext t
      simp only [List.cons_append, rowOf, ih xs (by simpa using h)]
theorem zp_prefix {R : Par} {c0 cs : List Common} (hp : c0 <+: cs) (hl : R.lens.length + 1 ≤ c0.length) : R.zp cs = R.zp c0 := by
  obtain ⟨l, rfl⟩ := hp
  unfold Par.zp
  rw [List.drop_append_of_le_length (by omega), List.map_append, rowOf_append]
  simp only [List.length_map, List.length_drop]; omega
theorem cand_prefix {R : Par} (_h : R.kind = .batch) {c0 cs : List Common} (hp : c0 <+: cs) (hl : 16 ≤ c0.length) :
    R.cand cs = R.cand c0 := by
  funext a
  unfold Par.cand Par.candP Par.opened
  rw [getD_prefix hp (show 9 < c0.length by omega)]
theorem wFull_prefix {R : Par} (_h : R.kind = .batch) {c0 cs : List Common} (hp : c0 <+: cs) (hl : 16 ≤ c0.length) (A wh) :
    wFull A R cs wh = wFull A R c0 wh := by
  funext a m
  unfold wFull wpub
  rw [getD_prefix hp (show 5 < c0.length by omega)]
theorem valid_prefix {R : Par} (h : R.kind = .batch) {c0 cs : List Common} (hp : c0 <+: cs) (hl : 16 ≤ c0.length) :
    R.valid cs = R.valid c0 := by unfold Par.valid; rw [cand_prefix h hp hl]
theorem kits_prefix {R : Par} (h : R.kind = .batch) {c0 cs : List Common} (hp : c0 <+: cs) (hl : 16 ≤ c0.length) (I) :
    R.kits cs I = R.kits c0 I := by unfold Par.kits; rw [valid_prefix h hp hl]
theorem nph_prefix {R : Par} (h : R.kind = .batch) {c0 cs : List Common} (hp : c0 <+: cs) (hl : 16 ≤ c0.length) :
    R.nph cs = R.nph c0 := by unfold Par.nph; rw [valid_prefix h hp hl]
theorem nonces_len (I : List Nat) : (nonces I).length = I.length - 1 := by simp [nonces]
theorem last_mem {I : List Nat} (h : Shape I) : I.getLastD 0 ∈ I := by
  have := h.2.1
  cases I with
  | nil => simp at this
  | cons a l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
theorem kits_len {R : Par} {cs I} (h : Shape I) (p : phNo I < R.nph cs) :
    (R.kits cs I).length = (nonces I).length := by
  have := h.2.2.1; have := nonces_len I
  unfold Par.nph at p
  unfold Par.kits
  rw [List.length_take, List.length_drop]; omega
theorem flatP_len {α : Type} (l : List (α × α)) : (flatP l).length = 2 * l.length := by
  unfold flatP
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
theorem sides_get (ts : List Nat) (j : Nat) :
    (sides ts)[j]? = if j < 2 * ts.length then some (2 * ts.getD (j / 2) 0 + j % 2) else none := by
  unfold sides
  induction ts generalizing j with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons]
    match j with
    | 0 => simp
    | 1 => simp; omega
    | j + 2 =>
      have e : ([2 * t, 2 * t + 1] ++ List.flatMap (fun t => [2 * t, 2 * t + 1]) ts)[j + 2]? =
        (List.flatMap (fun t => [2 * t, 2 * t + 1]) ts)[j]? := rfl
      rw [e, ih, show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega, List.getD_cons_succ, List.length_cons]
      by_cases c : j < 2 * ts.length
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
theorem with_len {I ts : List Nat} {c : List (Sig.NP Int)} (a : ts.length = (nonces I).length) (b : c.length = 2 * (nonces I).length) :
    (withKits I ts c).length = c.length ∧ (withKits I ts c).map (·.2.1) = sides ts ∧
      ∀ (j : Nat) y, c[j]? = some y → ∃ a t, (withKits I ts c)[j]? = some (a, t, y) := by
  unfold withKits
  refine ⟨by rw [List.length_map, List.length_zipIdx], List.ext_getElem? fun j => ?_, fun j y e => ?_⟩
  · rw [sides_get, List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
    by_cases l : j < c.length
    · rw [List.getElem?_eq_getElem l, if_pos (by omega)]; simp
    · rw [List.getElem?_eq_none (by omega), if_neg (by omega)]; rfl
  · exact ⟨_, _, by rw [List.getElem?_map, List.getElem?_zipIdx, e]; rfl⟩
theorem mem_back {I : List Nat} {j c : Nat} (m : c ∈ back I j) : c < 1024 ∧ ∃ a ∈ I.dropLast, c = a + 32 := by
  obtain ⟨m1, m2⟩ := List.mem_filter.1 m
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m1
  exact ⟨by simpa using m2, a, List.mem_of_mem_drop ha, rfl⟩

end E2E.PA
