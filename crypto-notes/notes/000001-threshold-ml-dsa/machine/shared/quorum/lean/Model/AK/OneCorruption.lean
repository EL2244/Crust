import Model.AK.OneCorruptionB
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s : NSt K} {t t' : Tab (Slot K)} {u u' : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K}
  {nk cm : Nat} {cd : Codec} {p : Party} {Φ : BAA K × D.RS K → Rat} {F : BAA K × NSt K → Tab (Slot K) → List (Slot K) → OSt K → Rat}

theorem Ledger.tree (B : Ledger h s κ o) {n c} (y : Nm s (.der n c)) : isTree (.der n c) := by
  have a : KN.der n c ∈ s.names := y.1.elim id fun z => (B.labn _ z).resolve_right nofun
  rcases B.form _ a with z | ⟨_, _, _, z, _⟩ | ⟨_, z | z⟩
  · exact z.elim
  · cases z
  · exact z
  · exact z.elim
abbrev NSt.afterCorruption (s : NSt K) (p : Party) (l : List (Nat × Made K)) (lb : List (KN K × Bytes)) : NSt K := { s.opened p l with lab := lb }
theorem corruption_tail (C : Ctx1 cd h (.corruption p) Φ F) (H : Full1 h s t u κ r o) {x : Big} {hd} (e : K.EK) (d : K.DK) {P : Made K → Bool}
    (hP : ∀ y ∈ s.encs, Under p y.1.1.1 → ∀ m : Made K, m.ct = y.2.1 → P m = true)
    (t1 : ∀ j, t j ≠ none → t' j = t j) (t2 : ∀ j, j ≠ .hedge p → t' j = t j) (hx : t' (.hedge p) = some x) (hu : ∀ j ∈ u, j ∈ u')
    (hh : ∀ q, look hd q = (t' (.hedge q)).map (·.y)) (C1 : Core (s.push (.hedge p)) t' u' κ r.1.ro o) :
    Φ (.opened e d (bytesOf x.y), { r.1 with hedges := hd }, r.2) ≤ V nk cm F
      (labelAll (.hedge p :: s.names) (s.opened p (opensOf s (o.shut.filter P))) fun s => .ret (.opened e d ((look s.lab (.hedge p)).getD []), s))
      t' u' { o with shut := o.shut.filter (not ∘ P), corrupted := p :: o.corrupted } := by
  have B := H.ledger; have W := H.drawn
  generalize hl : opensOf s (o.shut.filter P) = l
  have nw : ∀ y ∈ l, y.2 = κ y.1 ∧ y.2 ∈ o.shut ∧ look s.opn y.1 = none ∧ P y.2 = true ∧ ∃ q ct, (q, ct, y.1) ∈ s.made :=
    fun y z => H.opens_new (by rw [hl]; exact z)
  have st : ∀ {q ct m}, (q, ct, m) ∈ s.made → look (l ++ s.opn) m = none → κ m ∈ o.shut ∧ P (κ m) = false :=
    fun y z => H.stay y (by rw [hl]; exact z)
  have st' : ∀ {q ct m}, (q, ct, m) ∈ s.made → look (l ++ s.opn) m = none → κ m ∈ o.shut.filter (not ∘ P) := fun y z =>
    List.mem_filter.2 ⟨(st y z).1, by simp [(st y z).2]⟩
  have old : ∀ {n}, Nm (s.push (.hedge p)) n → n ≠ .hedge p → Nm s n := fun y z => (nm_of_push y).resolve_right z
  have oldp : ∀ {a b i j cx lo hi}, Nm (s.push (.hedge p)) (.pair a b i j cx lo hi) → Nm s (.pair a b i j cx lo hi) := fun y =>
    old y fun z => by cases z
  have r2 : ∀ n c, t' (.row n c) ≠ none → t (.row n c) ≠ none := fun n c y => by rwa [t2 (.row n c) fun z => by cases z] at y
  have j2 : ∀ n c, t' (.junk n c) ≠ none → t (.junk n c) ≠ none := fun n c y => by rwa [t2 (.junk n c) fun z => by cases z] at y
  have W1 : Wf (s.push (.hedge p)) t' := ⟨fun _ _ _ _ _ _ _ y => W.wf.half _ _ _ _ _ _ _ (oldp y), fun m c y => W.wf.back m c (r2 _ _ y)⟩
  have O : Opens (s.push (.hedge p)) κ o o l := ⟨fun y z => ⟨(nw y z).1, (nw y z).2.1, (nw y z).2.2.1⟩, fun _ y _ => y, ⟨fun _ y => y, rfl⟩,
    fun m m' c y z => by
      obtain ⟨_, _, a, b⟩ := H.row_made y; obtain ⟨_, _, a', b'⟩ := H.row_made z
      exact congrArg (·.2.2) (W.src.uniq _ a _ a' (Option.some.inj (b.symm.trans b')))⟩
  have C2 := C1.toCore0.opened (p := p) W1 O
  have pt : ∀ {n}, Nm s n → (s.opened p l).parts n = s.parts n := fun y => parts_open (p := p) C1.toCore0 W1 O y.push
  have C3 : Core0 ((s.push (.hedge p)).opened p l) t' κ r.1.ro { o with shut := o.shut.filter (not ∘ P), corrupted := p :: o.corrupted } := { C2 with
    rows := fun y z => by
      obtain ⟨m, a, b, c, _⟩ := C2.rows y z
      obtain ⟨_, _, w, _⟩ := H.row_made (m := m) (c := y.2) (by rw [← a]; exact z)
      exact ⟨m, a, b, c, st' w⟩
    shut := fun y z => C2.shut y (List.mem_filter.1 z).1 }
  have he := hot_eq (s := s.opened p l) (s' := (s.push (.hedge p)).opened p l) rfl rfl
  have ce := cold_eq (s := s.opened p l) (s' := (s.push (.hedge p)).opened p l) rfl rfl
  have nl : ∀ {n}, look s.lab n ≠ none → Nm s n := fun y => ⟨.inr y, let ⟨_, z⟩ := look_mem y; (H.core.lab _ z).2.1⟩
  have np : Nm (s.push (.hedge p)) (.hedge p) := ⟨.inl (List.mem_append_right _ List.mem_cons_self), nofun⟩
  refine label_all (s := (s.push (.hedge p)).opened p l) s.names _ C3 (fun n y => (he n).2 (hot_open ((B.hot n (nl y)).1 y)))
    (fun n y _ w => (List.mem_append.1 (y.1.resolve_right fun z => z w)).elim (List.mem_cons_of_mem _) fun z => List.mem_singleton.1 z ▸ List.mem_cons_self)
    (fun n y z => ⟨?_, fun c m w => ?_⟩) fun lb u2 C4 nm ht cu => ?_
  · rcases List.mem_cons.1 y with rfl | y
    · exact np
    · refine Nm.push ⟨.inl y, ?_⟩
      rcases B.form n y with w | ⟨_, _, _, rfl, _⟩ | w
      · cases n <;> first | exact z.elim | exact w.elim
      · exact z.elim
      · exact w.1
  · obtain ⟨tk, i, j, ek, sv, _, _, _, a, b, g, tr, _⟩ := B.cn n c m w
    obtain ⟨m', _, a1, a2, _⟩ := B.encs _ _ _ _ _ a
    obtain rfl : m = m' := KN.base.inj (Prod.mk.inj a1).2
    cases v : look (l ++ s.opn) m with
    | some y => exact v.trans (congrArg some (C3.opn _ (look_at_mem v)))
    | none =>
      obtain ⟨q, q1, q2⟩ := (under_hot tr).1 z
      rcases List.mem_cons.1 q1 with rfl | q1
      · have := hP _ (look_at_mem a) q2 (κ m) rfl; rw [(st a2 v).2] at this; cases this
      · have n1 : Nm s n := ⟨.inl (g ▸ nm_mem b), by
          cases n with
          | hedge q => nofun
          | der n' c' => cases c' <;> first | exact tr.2.elim | exact fun g => by cases g
          | _ => exact tr.elim⟩
        obtain ⟨y, k⟩ := look_mem ((B.hot n n1).2 ((under_hot tr).2 ⟨q, q1, q2⟩))
        have := (H.core.lab _ k).2.2 c m w
        rw [look_append, this] at v; simp at v
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((ht _ np).2 List.mem_cons_self)
    have ey : y = bytesOf x.y := (C4.lab _ (look_at_mem hy)).1.trans ((tv_one (n := .hedge p) nofun rfl hx).trans (bytesOf_y x).symm)
    rw [V_ret]; dsimp only; rw [hy, ey]
    have n1 : ∀ n, Nm (s.afterCorruption p l lb) n ↔ Nm { (s.push (.hedge p)).opened p l with lab := lb } n := fun n => ⟨fun z => z.push (n := .hedge p), fun z =>
      (nm_of_push (s := (s.afterCorruption p l lb)) z).elim id fun w => w ▸ ⟨.inr (by show look lb _ ≠ none; rw [hy]; nofun), nofun⟩⟩
    have n2 : ∀ {n}, Nm (s.afterCorruption p l lb) n → Nm (s.push (.hedge p)) n := fun z => (nm _).1 ((n1 _).1 z)
    have n3 : ∀ {n}, Nm s n → Nm (s.afterCorruption p l lb) n := fun z => (n1 _).2 ((nm _).2 z.push)
    have hS : ∀ n, (s.afterCorruption p l lb).Hot n ↔ (s.opened p l).Hot n := hot_lab lb
    have B' : Ledger ((.corruption p, .opened e d (bytesOf x.y)) :: h) (s.afterCorruption p l lb) κ { o with shut := o.shut.filter (not ∘ P), corrupted := p :: o.corrupted } := { B with
      labn := fun n z => (nm_of_push (n2 ⟨.inr z, let ⟨_, w⟩ := look_mem z; (C4.lab _ w).2.1⟩)).elim
        (fun w => w.1.elim .inl (B.labn n)) fun w => .inr ⟨p, w⟩
      made := fun q ct m z => let ⟨a, b, c, g, _, k⟩ := B.made q ct m z; ⟨a, b, c, g, st' z, k⟩
      shut := fun z w => by
        obtain ⟨w1, w2⟩ := List.mem_filter.1 w
        obtain ⟨m, a, b, c⟩ := B.shut z w1
        refine ⟨m, a, b, (look_append l s.opn m).trans ?_⟩
        rw [c, show look l m = none from Classical.byContradiction fun g => by
          obtain ⟨v, g⟩ := look_mem g
          have k := nw _ g
          rw [show z = v from b.symm.trans k.1.symm] at w2; simp [show P v = true from k.2.2.2.1] at w2]; rfl
      opn := fun z w => (List.mem_append.1 w).elim (fun g => (nw z g).2.2.2.2) (B.opn z)
      hot := fun n z => (ht n (n2 z)).trans ((he n).trans (hS n).symm)
      corrupted := ⟨congrArg (p :: ·) B.corrupted.1, fun q z => (List.mem_cons.1 z).elim (fun w => by rw [w]; exact ⟨_, List.mem_cons_self⟩)
        fun w => let ⟨a, g⟩ := B.corrupted.2 q w; ⟨a, List.mem_cons_of_mem _ g⟩⟩
      pairs := fun _ _ _ _ _ _ _ z => B.pairs _ _ _ _ _ _ _ (oldp (n2 z)) }
    have cd' : ∀ n, Nm (s.afterCorruption p l lb) n → ∀ j ∈ (s.afterCorruption p l lb).parts n, Cold (s.afterCorruption p l lb) j → j ∈ u2 := fun n z j w g => by
      have g := (cold_lab ..).1 g
      by_cases k : n = .hedge p
      · subst k; rw [List.mem_singleton.1 w] at g; exact absurd List.mem_cons_self g
      · exact cu j (hu j (W.cold n (old (n2 z) k) j (pt (old (n2 z) k) ▸ w) (cold_open g))) ((ce j).2 g)
    have wf : Wf (s.afterCorruption p l lb) t' := ⟨fun _ _ _ _ _ _ _ z => let w := W1.half _ _ _ _ _ _ _ (n2 z); ⟨fun g => w.1 (shut_open (p := p) g), fun g => w.2 (shut_open (p := p) g)⟩, W1.back⟩
    have tv' : ∀ {n}, n ∈ s.names ∨ isVal n → tv (s.afterCorruption p l lb) t' κ n = tv s t κ n := fun {n} z => by
      rw [← H.tv_eq t1 z]
      rcases z.elim (B.form n) .inl with w | ⟨m, _, _, rfl, _⟩ | w
      · cases n <;> first | rfl | exact w.elim
      · rfl
      · rw [tv_named w.1, tv_named w.1]
        exact congrArg (sumT t' · zeros64) (pt ⟨.inl (z.resolve_right fun g => by cases n <;> first | exact w.1 rfl | exact g), w.1⟩)
    refine C.ih _ _ (s.afterCorruption p l lb) _ _ κ _ ⟨⟨C4.renamed rfl n1 C4.lab, fun n z w => ?_⟩, B', ⟨wf, ⟨fun c z w => (t2 (.plain (.pub c)) fun g => by cases g).trans (W.src.pub c z w),
      W.src.rows, W.src.uniq⟩, fun n c z => (W.row n c (r2 n c z)).imp id fun w => ⟨n3 w.1, w.2.imp (fun g =>
        (B'.hot n (n3 w.1)).2 ((hS n).2 (hot_open ((B.hot n w.1).1 g)))) id⟩, fun n c z => (W.junk n c (j2 n c z)).imp n3 id,
      fun q z => ?_, cd', fun z w g => cu _ (hu _ (W.rows z w (shut_open (p := p) g))) (.inr g)⟩, fun a b i j cx lo hi m z => ?_, H.τ,
      H.vals.trans (List.map_congr_left fun n z => (tv' (.inl z)).symm), hh, H.cnt, H.kem⟩
    · have c : ¬ (s.afterCorruption p l lb).Hot n := fun g => (B'.hot n z).2 g w
      have : ∃ j ∈ (s.afterCorruption p l lb).parts n, Cold (s.afterCorruption p l lb) j := by
        cases n with
        | hedge q => exact ⟨_, List.mem_cons_self, c⟩
        | der m k => exact ⟨_, List.mem_cons_self, .inl ⟨(B'.tree z).2, (B'.tree z).1, c⟩⟩
        | pair a b i j cx lo hi =>
          have g := wf.half _ _ _ _ _ _ _ z
          by_cases k : (s.afterCorruption p l lb).Shut a
          · exact ⟨_, List.mem_cons_self, by rw [NSt.hslot, if_pos (g.1 k)]; exact .inr k⟩
          · have k' : (s.afterCorruption p l lb).Shut b := Classical.byContradiction fun v => c ⟨k, v⟩
            exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [NSt.hslot, if_pos (g.2 k')]; exact .inr k'⟩
        | _ => exact absurd rfl z.2
      exact let ⟨j, a, b⟩ := this; ⟨j, a, cd' n z j a b, B'.secret b⟩
    · by_cases k : q = p
      · rw [k]; exact (n1 _).2 ((nm _).2 np)
      · exact n3 (W.hedge q (t2 (.hedge q) (fun w => k (Slot.hedge.inj w)) ▸ z))
    · obtain ⟨p1, p2, p3, a1, a2, p4, p5, p6⟩ := H.memo a b i j cx lo hi m z
      exact ⟨p1, p2, p3, a1, a2, by rw [tv' (.inl p1)]; exact p4, by rw [tv' (.inl p2)]; exact p5, by rw [tv' (p3.symm.imp (·.1) id)]; exact p6⟩
theorem step1_corruption (p : Party) : Step1 K (.corruption p) := fun cd nk cm h Φ F s t u κ r o C H => by
  simp only [stepRA, boxRA, boxN]
  rw [V_kask]; simp only [ko, kemO]
  rw [D.E_withKey, D.E_withKey, H.kem, D.wk_kOf]
  refine E_mono_supp fun y hy => ?_
  simp only [E_map, E_pure, List.partition_eq_filter_filter]
  have H' := H.rekeyed hy
  have hP : ∀ z ∈ s.encs, Under p z.1.1.1 → ∀ m : Made K, m.ct = z.2.1 →
      decide (m.p = p ∨ m.ct ∈ s.encs.filterMap fun e => if Under p e.1.1.1 then some e.2.1 else none) = true := fun z a b m c =>
    decide_eq_true (.inr (List.mem_filterMap.2 ⟨z, a, by rw [if_pos b, c]⟩))
  cases g : t (.hedge p) with
  | some x =>
    have a := H.drawn.hedge p (by rw [g]; nofun)
    rw [E_lazy_some (show look r.1.hedges p = some x.y by rw [H.hedges, g]; rfl), V_draw_some (by rw [g]; nofun)]
    exact born_old (C.le _) (corruption_tail C H' _ _ hP (fun _ _ => rfl) (fun _ _ => rfl) g (fun _ z => z) H.hedges (H'.core.pushOld fun _ => a))
  | none =>
    have a : ¬ Nm s (.hedge p) := fun y => (H.core.drawn _ y).2 _ List.mem_cons_self g
    rw [E_lazyY (by rw [H.hedges, g]; rfl), V_draw_none g]
    exact E_mono _ fun x => fresh_born H' g a nofun rfl trivial (fun _ => ⟨nofun, nofun⟩) (H'.core.newHedge g x) (C.le _) fun N =>
      corruption_tail C H' _ _ hP (fun _ => keep g) (fun _ z => setAt_ne _ _ z) (setAt_self ..) (fun _ => List.mem_cons_of_mem _) (hedges_set H p x) N

end E2E.AK
