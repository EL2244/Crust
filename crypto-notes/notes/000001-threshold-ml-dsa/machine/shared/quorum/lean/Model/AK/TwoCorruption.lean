import Model.AK.TwoCorruptionA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem all_two (m : List (Slot K)) (hm : ∀ j ∈ m, Own j) : ∀ {t u} {l : LSt K} {f : Bytes → NP K α} {f' : LSt K → Bytes → XP K β},
    Rel2 g s t u o l y b k → (∀ t' u' lt v, Rel2 g s t' u' o { l with t := lt } y b k →
      W nk cm F (f v) t' u' o ≤ X cd nk cm G (f' { l with t := lt } v) x b k) →
    W nk cm F (showAll m f) t u o ≤ X cd nk cm G (ownAll m l f') x b k := by
  induction m with
  | nil => exact fun R N => N _ _ _ _ R
  | cons j m ih =>
    intro t u l f f' R N
    exact own_two R (hm j List.mem_cons_self) fun t' u' lt z R' _ _ =>
      ih (fun j y => hm j (List.mem_cons_of_mem _ y)) R' fun t'' u'' lt' v R'' => N t'' u'' lt' _ R''
theorem hot_same {s' : NSt K} (h1 : s'.corrupted = s.corrupted) (h2 : s'.opn = s.opn) (n : KN K) : s'.Hot n ↔ s.Hot n := by
  cases n with
  | der n c => exact hot_same h1 h2 n
  | hedge p => simp only [NSt.Hot, h1]
  | pair => simp only [NSt.Hot, NSt.Shut, h2]
  | _ => exact Iff.rfl
theorem hslot_own (hr : ∀ e ∈ s.rows, isBase e.1) (a : KN K) {c} (hc : pairCall c) : Own (s.hslot a c) := by
  unfold NSt.hslot NSt.pslot; split
  · rename_i z; exact .inl (hr _ z)
  · split
    · exact .inl trivial
    · exact hc
theorem Nr.parts_own {w bn} (N : Nr s w g l bn) {n} (hn : n ∈ s.names ∨ ∃ p, n = .hedge p) : ∀ j ∈ s.parts n, Own j := fun j hj => by
  cases n <;> simp only [NSt.parts, List.mem_cons, List.not_mem_nil, or_false] at hj
  · rw [hj]; trivial
  · have := N.tree (hn.resolve_right fun ⟨_, z⟩ => nomatch z)
    rw [hj]; exact .inr ⟨this.1, fun z => D.priv_tree z this.2⟩
  · exact hj.elim (fun e => e ▸ hslot_own N.rows _ trivial) fun e => e ▸ hslot_own N.rows _ trivial
theorem val_cold {n : KN K} (h : isVal n) : ¬ s.Hot n := by cases n <;> first | exact h.elim | exact fun z => z
theorem label_two (hG : ∀ r, 0 ≤ G r) {f : NSt K → NP K α} {f' : LSt K → XP K β}
    (N : ∀ s t u l, Rel2 g s t u o l y b k → W nk cm F (f s) t u o ≤ X cd nk cm G (f' l) x b k) (m : List (KN K)) :
    ∀ (m' : List (KN K)) {s t u l}, Rel2 g s t u o l y b k → m'.length = m.length → (∀ n ∈ m, n ∈ s.names ∨ ∃ p, n = .hedge p) →
    (∀ i, m'.getD i (.val []) = m.getD i (.val []) ∨ (isVal (m'.getD i (.val [])) ∧ isVal (m.getD i (.val [])))) →
    W nk cm F (labelAll m s f) t u o ≤ X cd nk cm G (labelL m' l f') x b k := by
  induction m with
  | nil => intro m' s t u l R e _ _; rw [List.length_eq_zero_iff.1 e]; exact N _ _ _ _ R
  | cons n m ih =>
    intro m' s t u l R e h1 h2
    cases m' with
    | nil => cases e
    | cons n' m' =>
      have go : ∀ {s' t u l}, Rel2 g s' t u o l y b k → s'.names = s.names →
          W nk cm F (labelAll m s' f) t u o ≤ X cd nk cm G (labelL m' l f') x b k := fun R z =>
        ih m' R (Nat.succ.inj e) (fun n w => z ▸ h1 n (List.mem_cons_of_mem _ w)) fun i => h2 (i + 1)
      have hn := h1 n List.mem_cons_self
      have ls := R.nr.lists
      unfold labelAll labelL
      rcases h2 0 with c | c
      · obtain rfl : n' = n := c
        have a1 : l.n.Hot n' ↔ s.Hot n' := hot_same (by rw [ls]) (by rw [ls]) _
        have a2 : l.n.lab = s.lab := by rw [ls]
        have a3 : l.n.parts n' = s.parts n' := by rw [ls]; cases n' <;> rfl
        rw [a2, a3]
        by_cases c : s.Hot n' ∧ look s.lab n' = none
        · rw [if_pos c, if_pos ⟨a1.2 c.1, c.2⟩]
          refine all_two _ (R.nr.parts_own hn) R fun t' u' lt v R' => ?_
          split
          · rw [W_fail]; exact X_nn hG ..
          · rename_i z
            exact go (s' := { s with lab := (n', v) :: s.lab }) { R' with
              tb := { R'.tb with }, km := { R'.km with }, en := { R'.en with }
              nr := { R'.nr with
                lists := by show { l.n with lab := (n', v) :: l.n.lab } = _; rw [ls]
                lab := fun e w => (List.mem_cons.1 w).elim (fun q => by subst q; exact ⟨hn, fun x p q r => z ⟨x, p, q, r⟩⟩) (R'.nr.lab e)
                labv := fun e w => (List.mem_cons.1 w).elim (fun q v => by subst q; exact val_cold v c.1) (R'.nr.labv e) } } rfl
        · rw [if_neg c, if_neg fun z => c ⟨a1.1 z.1, z.2⟩]; exact go R rfl
      · rw [if_neg fun z => val_cold c.2 z.1, if_neg fun z => val_cold c.1 z.1]; exact go R rfl
theorem due_cold {e} (h : e ∈ l.due) : e ∈ l.cold := by
  simp only [LSt.due, List.partition_eq_filter_filter, List.mem_append, List.mem_filter] at h
  rcases h with ((h | h) | h) | h
  · exact h.1.1
  · exact h.1.1.1
  · exact h.1.1.1
  · exact h.1.1.1
theorem Km.ent {w} (M : Km s w o b k) {e} (he : e ∈ k.2) : ∃ a ∈ s.made, a.1 = e.p ∧ a.2.1 = e.ct := by
  have := List.mem_map_of_mem (f := fun e : Made K => (e.p, e.ct)) he
  rw [M.log] at this
  obtain ⟨a, p, q⟩ := List.mem_map.1 this
  exact ⟨a, p, (Prod.mk.inj q).1, (Prod.mk.inj q).2⟩
/-- The ciphertexts that open, as the two sides find them. -/
theorem Km.opens {w} (M : Km s w o b k) (p : Party) (cs : List K.CT) {a} (ha : a ∈ s.made) :
    (o.shut.filter fun e => e.p = p ∨ e.ct ∈ cs).find? (·.ct = a.2.1) =
      if look s.opn a.2.2 = none ∧ (a.1 = p ∨ a.2.1 ∈ cs) then k.2.find? (·.ct = a.2.1) else none := by
  have key : ∀ e ∈ k.2, e.ct = a.2.1 → ((∀ x ∈ s.made, x.2.1 = e.ct → look s.opn x.2.2 = none) ∧ (e.p = p ∨ e.ct ∈ cs) ↔
      look s.opn a.2.2 = none ∧ (a.1 = p ∨ a.2.1 ∈ cs)) := fun e he z => by
    obtain ⟨a', p1, p2, p3⟩ := M.ent he
    obtain rfl := map_once M.uniq p1 ha (p3.trans z)
    rw [p2, p3]
    exact and_congr_left' ⟨fun h => h _ ha p3, fun h x y q => map_once M.uniq y ha (q.trans z) ▸ h⟩
  rw [M.shut, List.find?_filter, List.find?_filter]
  split
  · rename_i c
    refine find_congr fun e he => ?_
    by_cases z : e.ct = a.2.1
    · have := (key e he z).2 c
      simp only [decide_eq_true this.1, decide_eq_true this.2, decide_eq_true z, decide_true, and_self]
    · simp [z]
  · rename_i c
    refine List.find?_eq_none.2 fun e he z => ?_
    simp only [decide_eq_true_eq] at z
    exact c ((key e he z.2.2).1 ⟨z.1, z.2.1⟩)
theorem Km.corruption {w} (M : Km s w o b k) (p : Party) (cs : List K.CT) :
    Km { s with corrupted := p :: s.corrupted, opn := (s.made.filterMap fun x =>
        ((o.shut.filter fun e => e.p = p ∨ e.ct ∈ cs).find? (·.ct = x.2.1)).map (x.2.2, ·)) ++ s.opn } w
      { o with shut := o.shut.filter (not ∘ fun e => decide (e.p = p ∨ e.ct ∈ cs)), corrupted := p :: o.corrupted } b k := by
  refine { M with idx := ⟨M.idx.1, M.idx.2.1, fun e he => (List.mem_append.1 he).elim (fun z => ?_) (M.idx.2.2 e)⟩
                  corrupted := congrArg (p :: ·) M.corrupted, shut := ?_ }
  · obtain ⟨a, h1, h2⟩ := List.mem_filterMap.1 z
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact (M.idx.1 a h1).1
  · dsimp only
    generalize hn : (s.made.filterMap fun x => ((o.shut.filter fun e => e.p = p ∨ e.ct ∈ cs).find? (·.ct = x.2.1)).map (x.2.2, ·)) = nw
    rw [M.shut, List.filter_filter]
    refine List.filter_congr fun e he => ?_
    obtain ⟨a, p1, p2, p3⟩ := M.ent he
    have lk : look nw a.2.2 = none ↔ ¬ (look s.opn a.2.2 = none ∧ (a.1 = p ∨ a.2.1 ∈ cs)) := by
      constructor
      · intro z c
        obtain ⟨e', q⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨e, he, decide_eq_true p3.symm⟩ : (k.2.find? (·.ct = a.2.1)).isSome)
        exact J.look_of_mem (e := (a.2.2, e')) (hn ▸ List.mem_filterMap.2 ⟨a, p1, by rw [M.opens p cs p1, if_pos c, q]; rfl⟩) z
      · refine fun c => Classical.byContradiction fun z => ?_
        obtain ⟨v, q⟩ := look_mem z
        obtain ⟨a', h1, h2⟩ := List.mem_filterMap.1 (hn ▸ q)
        obtain ⟨_, h3, h4⟩ := Option.map_eq_some_iff.1 h2
        obtain rfl := map_once M.idx.2.1 h1 p1 (Prod.mk.inj h4).1
        rw [M.opens p cs p1, if_neg c] at h3; cases h3
    have one : ∀ Q : Nat → Prop, (∀ x ∈ s.made, x.2.1 = e.ct → Q x.2.2) ↔ Q a.2.2 := fun Q =>
      ⟨fun h => h _ p1 p3, fun h x y q => map_once M.uniq y p1 (q.trans p3.symm) ▸ h⟩
    rw [Bool.eq_iff_iff]
    simp only [Function.comp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rw [one fun m => look s.opn m = none, one fun m => look (nw ++ s.opn) m = none, look_append, Option.or_eq_none_iff, lk, p2, p3]
    exact ⟨fun h => ⟨fun z => h.1 z.2, h.2⟩, fun h => ⟨fun z => h.1 ⟨h.2, z⟩, h.2⟩⟩
theorem two_corruption {p} : Step2 (K := K) cd nk cm (.corruption p) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]
  rw [W_kask, X_bind]; unfold corruption0
  rw [X_key]
  simp only [ko, kemO]
  rw [SB.E_withKey, R.km.kst, wk_bare]
  refine E_mono_supp fun r hr => ?_
  have nn : ∀ r : (BAA K × LSt K) × XS K, 0 ≤ X cd nk cm G (sendL r.1.2.due (.ret (r.1.1, r.1.2.sent))) r.2.1 r.2.2.1 r.2.2.2 :=
    fun _ => X_nn C.nn ..
  have R1 := R.keyed hr
  have ls := R.nr.lists
  rw [E_pure, X_log]
  obtain ⟨x', e1, e2⟩ := X_named (cd := cd) (nk := nk) (cm := cm) (l := l) (b := b) (k := (r.1, k.2))
    (x := (.log, .log k.2) :: (.key p, .key r.2.1 r.2.2) :: x)
    (G := fun r : (BAA K × LSt K) × XS K => X cd nk cm G (sendL r.1.2.due (.ret (r.1.1, r.1.2.sent))) r.2.1 r.2.2.1 r.2.2.2) _
  rw [e2]; dsimp only
  rw [W_dt, List.partition_eq_filter_filter]
  refine W_born _ (X_nn nn ..) (label_two (g := base h) (y := baseX x') nn (fun s t u l R => ?_) _ _ ?_ ?_ ?_ ?_)
  · rw [W_ret, X_ret]
    obtain ⟨x2, R2, e⟩ := send_two (cd := cd) (nk := nk) (cm := cm) (G := G) l.due
      (.ret (BAA.opened r.2.1 r.2.2 ((look l.n.lab (.hedge p)).getD []), l.sent)) R fun e y => R.cold e (due_cold y)
    dsimp only
    rw [e, X_ret, show l.n.lab = s.lab by rw [R.nr.lists]]
    exact C.ih _ _ _ _ _ _ _ _ _ { R2 with nr := { R2.nr with }, cold := fun e y => R2.cold e (List.mem_filter.1 y).1 }
  · rw [e1]
    refine { R1 with tb := { R1.tb with }, en := { R1.en with }, km := R1.km.corruption p _, nr := { R1.nr with lists := ?_ } }
    rw [ls]; dsimp only
    congr 2
    rw [List.filterMap_filter]
    refine fm_congr fun a ha => ?_
    rw [R.km.opens p _ ha]
    have : (∃ y ∈ s.encs, Under p y.1.1.1 ∧ y.2.1 = a.2.1) ↔ a.2.1 ∈ s.encs.filterMap fun e => if Under p e.1.1.1 then some e.2.1 else none := by
      simp [List.mem_filterMap]
    simp only [this, decide_eq_true_eq]
    split <;> rfl
  · exact congrArg (· + 1) R.nr.nl_len
  · exact fun n y => (List.mem_cons.1 y).elim (fun z => .inr ⟨p, z⟩) .inl
  · intro i
    cases i with
    | zero => exact .inl rfl
    | succ i => exact R.nr.nl_get i

end E2E.AK
