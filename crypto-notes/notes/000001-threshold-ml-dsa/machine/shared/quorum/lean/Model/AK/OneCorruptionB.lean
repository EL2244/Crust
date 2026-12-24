import Model.AK.OneCorruptionA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {ro : RT K} {o : OSt K}
  {α : Type} {nk cm : Nat} {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}

theorem Core0.renamed {s' : NSt K} (C : Core0 s t κ ro o) (e : s' = { s with names := s'.names, lab := s'.lab }) (nm : ∀ m, Nm s' m ↔ Nm s m)
    (lab : ∀ e ∈ s'.lab, e.2 = tv s t κ e.1 ∧ ncls e.1 ≠ none ∧ ∀ c m, look s.cn (e.1, c) = some m → look s.opn m = some (κ m)) :
    Core0 s' t κ ro o := by
  generalize s'.names = a at e; generalize hb : s'.lab = b at e lab; subst e
  refine { C with
    sec := fun m d y => C.sec m d ((nm m).1 y), out := fun d y => C.out d fun z => y ?_
    inj := fun m m' y z => C.inj m m' ((nm m).1 y) ((nm m').1 z), lab := lab
    ks := fun e y m z => C.ks e y m ((nm m).1 z), drawn := fun m y => C.drawn m ((nm m).1 y)
    both := fun m d => ⟨(C.both m d).1, fun y => (C.both m d).2 ((nm m).1 y)⟩ }
  cases d with
  | pub => exact z
  | key v d => exact z.imp (fun ⟨m, p, q⟩ => ⟨m, (nm m).2 p, q⟩) id
/-- The labels, given on a state with the list of names nl in place of that of s. -/
theorem label_all {x : Rat} {f : NSt K → NP K α} (nl : List (KN K)) (l : List (KN K)) : ∀ {s : NSt K} {u}, Core0 s t κ ro o →
    (∀ n, look s.lab n ≠ none → s.Hot n) → (∀ n, Nm s n → s.Hot n → look s.lab n = none → n ∈ l) →
    (∀ n ∈ l, s.Hot n → Nm s n ∧ ∀ c m, look s.cn (n, c) = some m → look s.opn m = some (κ m)) →
    (∀ lb u', Core0 { s with lab := lb } t κ ro o → (∀ n, Nm { s with lab := lb } n ↔ Nm s n) → (∀ n, Nm s n → (look lb n ≠ none ↔ s.Hot n)) →
      (∀ j ∈ u, Cold s j → j ∈ u') → x ≤ V nk cm F (f { s with names := nl, lab := lb }) t u' o) →
    x ≤ V nk cm F (labelAll l { s with names := nl } f) t u o := by
  induction l with
  | nil =>
    intro s u C h1 h2 _ N
    exact N s.lab u C (fun _ => Iff.rfl) (fun n y => ⟨h1 n, fun z w => nomatch h2 n y z w⟩) fun _ y _ => y
  | cons n l ih =>
    intro s u C h1 h2 h3 N
    have he := hot_eq (s := s) (s' := { s with names := nl }) rfl rfl n
    unfold labelAll; split
    · rename_i c
      have c1 := he.1 c.1
      obtain ⟨hn, hc⟩ := h3 n List.mem_cons_self c1
      obtain ⟨u', a, b⟩ := show_all (nk := nk) (cm := cm) (F := F) (o := o) _ (C.drawn n hn).2 (fun v =>
        if ∃ e ∈ s.ks, ncls n = some e.1 ∧ v = e.2 then Prog.fail else labelAll l { s with names := nl, lab := (n, v) :: s.lab } f) u
      refine Rat.le_trans ?_ (le_of_eq' b.symm)
      rw [← tv_named (κ := κ) hn.2, if_neg fun ⟨e, y, z, w⟩ => C.ks e y n hn z w]
      have nm : ∀ m, Nm { s with lab := (n, tv s t κ n) :: s.lab } m ↔ Nm s m := fun m => by
        unfold Nm; dsimp only; rw [D.look_cons]; split
        · rename_i z; subst z; exact ⟨fun _ => hn, fun _ => ⟨.inr nofun, hn.2⟩⟩
        · exact Iff.rfl
      have lk : ∀ m, look ((n, tv s t κ n) :: s.lab) m = none → m ≠ n ∧ look s.lab m = none := fun m z => by
        rw [D.look_cons] at z; split at z
        · cases z
        · rename_i y; exact ⟨Ne.symm y, z⟩
      refine ih (s := { s with lab := (n, tv s t κ n) :: s.lab }) (C.renamed rfl nm fun e y => (List.mem_cons.1 y).elim
        (fun z => by subst z; exact ⟨rfl, hn.2, hc⟩) (C.lab e)) (fun m y => (hot_lab ..).2 ?_)
        (fun m y z w => (List.mem_cons.1 (h2 m ((nm m).1 y) ((hot_lab ..).1 z) (lk m w).2)).resolve_left (lk m w).1)
        (fun m y z => let w := h3 m (List.mem_cons_of_mem _ y) ((hot_lab ..).1 z); ⟨(nm m).2 w.1, w.2⟩) fun lb w p1 p2 p3 p4 =>
        N lb w p1 (fun m => (p2 m).trans (nm m)) (fun m y => (p3 m ((nm m).2 y)).trans (hot_lab ..)) fun j y z => p4 j (a j y fun g =>
          parts_warm (fun e y => let ⟨m, z, _⟩ := C.rows e y; ⟨m, z⟩) c1 g z) ((cold_lab ..).2 z)
      by_cases z : m = n
      · exact z ▸ c1
      · exact h1 m fun w => y (by show look (_ :: s.lab) m = none; rw [D.look_cons, if_neg (Ne.symm z), w])
    · rename_i c
      exact ih C h1 (fun m y z w => (List.mem_cons.1 (h2 m y z w)).resolve_left fun e => c (by subst e; exact ⟨he.2 z, w⟩))
        (fun m y => h3 m (List.mem_cons_of_mem _ y)) N
theorem look_at_mem {X A : Type} [DecidableEq X] {l : Table X A} {x : X} {v : A} (e : look l x = some v) : (x, v) ∈ l := by
  induction l with
  | nil => cases e
  | cons y l ih =>
    obtain ⟨a, b⟩ := y
    rw [D.look_cons] at e; split at e
    · rename_i z; cases e; exact z ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih e)
variable {p : Party} {l : List (Nat × Made K)}
theorem shut_open {a} (y : (s.opened p l).Shut a) : s.Shut a :=
  let ⟨m, e, z⟩ := y; ⟨m, e, (Option.or_eq_none_iff.1 ((look_append l s.opn m).symm.trans z)).2⟩
theorem hot_open {n : KN K} (y : s.Hot n) : (s.opened p l).Hot n := by
  cases n with
  | der n c => exact hot_open (n := n) y
  | hedge q => exact List.mem_cons_of_mem _ y
  | pair => exact ⟨fun z => y.1 (shut_open z), fun z => y.2 (shut_open z)⟩
  | _ => exact y.elim
theorem cold_open {j} (y : Cold (s.opened p l) j) : Cold s j := by
  cases j <;> first | exact y.elim | skip
  · exact y.imp (fun z => ⟨z.1, z.2.1, fun w => z.2.2 (hot_open w)⟩) shut_open
  · exact fun z => y (List.mem_cons_of_mem _ z)
theorem Full1.row_made (H : Full1 h s t u κ r o) {m c} (y : (KN.base m, c) ∈ s.rows) : ∃ q ct, (q, ct, m) ∈ s.made ∧ ctOf c = some ct := by
  obtain ⟨_, _, e, _⟩ := H.core.rows _ y
  cases c <;> first | cases e | skip
  obtain ⟨tk, _, _, ⟨m', z, w⟩ | ⟨⟨_, z⟩, _⟩⟩ := H.drawn.src.rows _ _ _ _ _ _ y <;> cases z
  exact ⟨_, _, w, rfl⟩
noncomputable def opensOf (s : NSt K) (z : List (Made K)) : List (Nat × Made K) := s.made.filterMap fun x => (z.find? (·.ct = x.2.1)).map (x.2.2, ·)
theorem Full1.opens_new (H : Full1 h s t u κ r o) {P : Made K → Bool} {e} (y : e ∈ opensOf s (o.shut.filter P)) :
    e.2 = κ e.1 ∧ e.2 ∈ o.shut ∧ look s.opn e.1 = none ∧ P e.2 = true ∧ ∃ q ct, (q, ct, e.1) ∈ s.made := by
  obtain ⟨x, x1, x2⟩ := List.mem_filterMap.1 y
  obtain ⟨e', a, rfl⟩ := Option.map_eq_some_iff.1 x2
  have b := List.mem_filter.1 (List.mem_of_find?_eq_some a)
  have c := List.find?_some a; have c := of_decide_eq_true c
  obtain ⟨m, d1, d2, d3⟩ := H.ledger.shut e' b.1
  obtain rfl := H.drawn.src.uniq _ d1 _ x1 c
  exact ⟨d2.symm, b.1, d3, b.2, _, _, d1⟩
theorem Full1.stay (H : Full1 h s t u κ r o) {P : Made K → Bool} {q ct m} (y : (q, ct, m) ∈ s.made)
    (z : look (opensOf s (o.shut.filter P) ++ s.opn) m = none) : κ m ∈ o.shut ∧ P (κ m) = false := by
  have z := Option.or_eq_none_iff.1 ((look_append _ s.opn m).symm.trans z)
  obtain ⟨_, b, _, _, c, _⟩ := H.ledger.made _ _ _ y
  refine ⟨c z.2, Classical.byContradiction fun w => ?_⟩
  cases g : (o.shut.filter P).find? (·.ct = ct) with
  | none => exact List.find?_eq_none.1 g _ (List.mem_filter.2 ⟨c z.2, by simpa using w⟩) (decide_eq_true b)
  | some e => exact J.look_of_mem (e := (m, e)) (List.mem_filterMap.2 ⟨_, y, by simp only [g]; rfl⟩) z.1
theorem wk_keeps {k : D.KS K} {y} (hy : (D.wk nk k p).Supp y) : (∀ q x, k.keys q = some x → y.1.keys q = some x) ∧ y.1.cnt = k.cnt ∧ y.1.made = k.made := by
  unfold D.wk withKey at hy; split at hy
  · rw [supp_pure hy]; exact ⟨fun _ _ z => z, rfl, rfl⟩
  · rename_i hx
    split at hy
    · obtain ⟨w, hw, _⟩ := hy; simp [Dist.zero] at hw
    · obtain ⟨x, _, hy⟩ := supp_bind hy
      rw [supp_pure hy]
      refine ⟨fun q x z => ?_, rfl, rfl⟩
      simp only [E2E.upd]; split
      · rename_i w; rw [w, hx] at z; cases z
      · exact z
theorem Full1.rekeyed (H : Full1 h s t u κ r o) {y} (hy : (D.wk nk o.k p).Supp y) : Full1 h s t u κ (r.1, D.kOf y.1) { o with k := y.1 } :=
  have ⟨a, b, c⟩ := wk_keeps hy
  { H with
    core := { H.core with }
    ledger := { H.ledger with
      made := fun q ct m z => let ⟨p1, p2, p3, ⟨x, p4, p5⟩, p6⟩ := H.ledger.made q ct m z; ⟨p1, p2, p3, ⟨x, a _ _ p4, p5⟩, p6⟩
      encs := fun n tk i j x z => let ⟨m, w, p1, p2, p3, p4⟩ := H.ledger.encs n tk i j x z; ⟨m, w, p1, p2, a _ _ p3, p4⟩
      made0 := c.trans H.ledger.made0 }
    cnt := H.cnt.trans b.symm, kem := rfl }

end E2E.AK
