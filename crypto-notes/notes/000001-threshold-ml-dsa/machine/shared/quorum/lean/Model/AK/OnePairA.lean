import Model.AK.OneExt
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s : NSt K} {t t' : Tab (Slot K)} {u u' : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K}
  {w : KN K} {i j : Id} {cx : Nat ⊕ Y} {lo hi : K.CT}

theorem pr_row (H : Full1 h s t u κ r o) (A : At (base h) s w j cx (if i < j then lo else hi)) {m}
    (y : (KN.base m, KCall.pair i j cx lo hi) ∈ s.rows) : w = .base m := by
  obtain ⟨tk, p, q, z⟩ := A
  obtain ⟨tk', p', _, z'⟩ := H.drawn.src.rows _ _ _ _ _ _ y
  have e := partySlot_eq H.core.toCore0 H.drawn.src p p' q
  rcases z' with ⟨m', g, v⟩ | ⟨⟨_, g⟩, _⟩
  · cases g
    rcases z with ⟨m', rfl, v'⟩ | z
    · exact congrArg (KN.base ·.2.2) (H.drawn.src.uniq _ v' _ v rfl)
    · exact absurd (e ▸ v) (z.2.2 m)
  · cases g
theorem pr_look {X A : Type} [DecidableEq X] {l : Table X A} {x : X} {v : A} (e : look l x = some v) : (x, v) ∈ l := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    rw [D.look_cons] at e; split at e
    · rename_i z; cases e; exact z ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih e)
theorem pr_key (H : Full1 h s t u κ r o) {ct} (A : At (base h) s w j cx ct) (n : ¬ s.Shut w) : s.keyOf w = tv s t κ w := by
  obtain ⟨_, _, _, ⟨m, rfl, _⟩ | ⟨⟨v, rfl⟩, _⟩⟩ := A
  · obtain ⟨e, g⟩ := Option.ne_none_iff_exists'.1 (show look s.opn m ≠ none from fun y => n ⟨m, rfl, y⟩)
    simp only [NSt.keyOf, tv, g, Option.map_some, Option.getD_some]; rw [show e = κ m from H.core.opn _ (pr_look g)]
  · rfl
theorem pr_slot (H : Full1 h s t u κ r o) (A : At (base h) s w j cx (if i < j then lo else hi))
    (sh : s.Shut w → (w, .pair i j cx lo hi) ∈ s.rows) :
    look r.1.ro (.key (tv s t κ w) (.pair i j cx lo hi)) = t (s.hslot w (.pair i j cx lo hi)) := by
  unfold NSt.hslot; split
  · rename_i y; obtain ⟨m, e, _⟩ := H.core.rows _ y
    obtain rfl : w = .base m := e
    exact H.core.half m _ y
  · rename_i y
    have no : ∀ m, (KN.base m, KCall.pair i j cx lo hi) ∉ s.rows := fun m z => y (pr_row H A z ▸ z)
    unfold NSt.pslot
    rw [List.find?_eq_none.2 fun e _ z => no _ (of_decide_eq_true z).2, pr_key H A fun z => y (sh z)]
    exact H.core.out _ fun z => Or.elim z (fun ⟨n, a, b, _⟩ => a.2 b) fun ⟨m, a, _⟩ => no m a
theorem pr_dup {ro c} (C : Core s t u κ ro o) (W : Wf s t) (sh : s.Shut w) (y : (w, c) ∈ s.rows) :
    Core { s with rows := (w, c) :: s.rows } t u κ ro o := by
  have e : ∀ {n}, Nm s n → tv { s with rows := (w, c) :: s.rows } t κ n = tv s t κ n := fun hn => by
    rw [tv_named hn.2, parts_row W sh hn, ← tv_named (κ := κ) hn.2]
  have m : ∀ {x}, x ∈ (w, c) :: s.rows → x ∈ s.rows := fun z => (List.mem_cons.1 z).elim (· ▸ y) id
  refine { C with
    sec := fun n d a b => by rw [e a]; exact C.sec n d a b, half := fun m' d a => C.half m' d (m a), out := fun d z => C.out d fun g => z ?_
    inj := fun n n' a b y z => C.inj n n' a b y (by rwa [e a, e b] at z)
    lab := fun x hx => let z := C.lab x hx; ⟨by rw [e ⟨.inr (J.look_of_mem hx), z.2.1⟩]; exact z.1, z.2⟩
    ks := fun x hx n a b => by rw [e a]; exact C.ks x hx n a b, drawn := fun n a => by rw [parts_row W sh a]; exact C.drawn n a
    rows := fun x hx => C.rows x (m hx), hid := fun n a b => by rw [parts_row W sh a]; exact C.hid n a b }
  cases d with
  | pub => exact g
  | key v d => exact g.imp (fun ⟨n, a, b, z⟩ => ⟨n, a, b, (e a).trans z⟩) fun ⟨m', a, b⟩ => ⟨m', List.mem_cons_of_mem _ a, b⟩
theorem pr_add {ro'} (H : Full1 h s t u κ r o) (sh : s.Shut w) (A : At (base h) s w j cx (if i < j then lo else hi))
    (C : Core { s with rows := (w, .pair i j cx lo hi) :: s.rows } t' u' κ ro' o) (tab : ∀ x, t x ≠ none → t' x = t x)
    (new : ∀ x, t' x = t x ∨ x = .row w (.pair i j cx lo hi)) (hu : ∀ x ∈ u, x ∈ u') (h0 : .row w (.pair i j cx lo hi) ∈ u')
    (hr : ∀ c x, look r.1.ro c = some x → look ro' c = some x) :
    Full1 h { s with rows := (w, .pair i j cx lo hi) :: s.rows } t' u' κ ({ r.1 with ro := ro' }, r.2) o := by
  have B := H.ledger; have W := H.drawn
  have tv' : ∀ {n}, n ∈ s.names ∨ isVal n → tv { s with rows := (w, .pair i j cx lo hi) :: s.rows } t' κ n = tv s t κ n := fun {n} y => by
    rw [← H.tv_eq tab y]
    by_cases c : ncls n = none
    · cases n <;> first | rfl | cases c
    · rw [tv_named c, tv_named c, parts_row W.wf sh ⟨.inl (y.resolve_right fun z => by cases n <;> first | exact c rfl | exact z), c⟩]
  have up : ∀ {x}, x ∈ s.rows → x ∈ (w, KCall.pair i j cx lo hi) :: s.rows := List.mem_cons_of_mem _
  have hg : ∀ p, t' (.hedge p) = t (.hedge p) := fun p => (new _).elim id nofun
  refine ⟨C, { B with hot := fun n y => (B.hot n y).trans (hot_eq (s := s) (s' := { s with rows := (w, .pair i j cx lo hi) :: s.rows }) rfl rfl n).symm },
    ⟨⟨fun a b i j cx lo hi y => (W.wf.half a b i j cx lo hi y).imp (fun f z => up (f z)) fun f z => up (f z), fun m c y => ?_⟩,
    ⟨fun c z y => by rw [tab _ (by rw [W.src.pub c z y]; nofun), W.src.pub c z y], fun a i j cx lo hi y => ?_, W.src.uniq⟩, fun n c y => ?_,
    fun n c y => W.junk n c (by rwa [(new (.junk n c)).resolve_right nofun] at y), fun p y => W.hedge p (hg p ▸ y), fun n y x z g => ?_, fun e y z => ?_⟩,
    fun a b i j cx lo hi m y => ?_, H.τ, H.vals.trans (List.map_congr_left fun n y => (tv' (.inl y)).symm),
    fun p => by rw [hg]; exact H.hedges p, H.cnt, H.kem⟩
  · exact (new (.row (.base m) c)).elim (fun z => up (W.wf.back m c (z ▸ y))) fun z => by cases z; exact List.mem_cons_self
  · exact (List.mem_cons.1 y).elim (fun z => by cases z; exact A) (W.src.rows a i j cx lo hi)
  · exact (new (.row n c)).elim (fun z => W.row n c (z ▸ y)) fun z => by cases z; obtain ⟨m, rfl, _⟩ := sh; exact .inl trivial
  · rw [parts_row W.wf sh y] at z
    exact hu x (W.cold n y x z ((cold_eq (s := s) (s' := { s with rows := (w, .pair i j cx lo hi) :: s.rows }) rfl rfl x).1 g))
  · exact (List.mem_cons.1 y).elim (fun g => g ▸ h0) fun g => hu _ (W.rows e g z)
  · obtain ⟨p1, p2, p3, x, z, p4, p5, p6⟩ := H.memo a b i j cx lo hi m y
    exact ⟨p1, p2, p3, x, z, by rw [tv' (.inl p1)]; exact hr _ _ p4, by rw [tv' (.inl p2)]; exact hr _ _ p5,
      by rw [tv' (p3.symm.imp (·.1) id)]; exact p6⟩
theorem pr_tv {s' : NSt K} {ct} (A : At (base h) s w j cx ct) : tv s' t' κ w = tv s t κ w := by
  obtain ⟨_, _, _, ⟨m, rfl, _⟩ | ⟨⟨v, rfl⟩, _⟩⟩ := A <;> rfl
variable {α : Type} {nk cm : Nat} {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}
theorem pr_half (H : Full1 h s t u κ r o) (A : At (base h) s w j cx (if i < j then lo else hi)) {Φ : Big → RT K → Rat} (h1 : ∀ x r, Φ x r ≤ 1)
    {halt : NP K α} (hs : ∀ t u o, 1 ≤ V nk cm F halt t u o) {f : NSt K → Bytes → NP K α}
    (N : ∀ ks ap rows t' u' ro' o' x v, Full1 h { s with ks := ks, apart := ap, rows := rows } t' u' κ ({ r.1 with ro := ro' }, r.2) o' →
      (∀ e ∈ s.rows, e ∈ rows) → (∀ c x, look r.1.ro c = some x → look ro' c = some x) →
      look ro' (.key (tv s t κ w) (.pair i j cx lo hi)) = some x → (s.Shut w → (w, .pair i j cx lo hi) ∈ rows) → (¬ s.Shut w → v = x.take 64) →
      Φ x ro' ≤ V nk cm F (f { s with ks := ks, apart := ap, rows := rows } v) t' u' o') :
    L r.1.ro (.key (tv s t κ w) (.pair i j cx lo hi)) Φ ≤ V nk cm F (halfN halt s w (.pair i j cx lo hi) f) t u o := by
  unfold halfN; split
  · rename_i sh
    have ⟨m, e, hm⟩ := sh
    subst e
    by_cases y : (KN.base m, KCall.pair i j cx lo hi) ∈ s.rows
    · obtain ⟨_, _, _, d, _⟩ := H.core.rows _ y
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 d
      have l := (H.core.half m _ y).trans hx
      rw [V_draw_some d]
      exact Rat.le_trans (le_of_eq' (L_some l)) (N _ _ _ _ _ _ _ x _ (pr_add H sh A (pr_dup H.core H.drawn.wf sh y) (fun _ _ => rfl) (fun _ => .inl rfl)
        (fun _ z => z) (H.drawn.rows _ y sh) fun _ _ z => z) (fun _ => List.mem_cons_of_mem _) (fun _ _ z => z) l
        (fun _ => List.mem_cons_self) fun z => absurd sh z)
    · have mk : κ m ∈ o.shut ∧ ctOf (.pair i j cx lo hi) = some (κ m).ct := by
        obtain ⟨_, _, _, ⟨m', g, z⟩ | ⟨⟨_, g⟩, _⟩⟩ := A <;> cases g
        obtain ⟨_, a, _, _, b, _⟩ := H.ledger.made _ _ _ z
        exact ⟨b hm, congrArg some a.symm⟩
      have G := H.core.newHalf H.drawn.wf hm mk.1 mk.2 y fun m' z => (KN.base.inj (pr_row H A z)).symm
      have g1 := (G big0).1; have g2 := (G big0).2.1
      rw [V_draw_none g2]
      refine Rat.le_trans (le_of_eq' (L_none g1)) (E_mono _ fun x => N _ _ _ _ _ _ _ x _ (pr_add H sh A (G x).2.2 (fun _ => keep g2) (fun _ => set_or _)
        (fun _ => List.mem_cons_of_mem _) List.mem_cons_self fun _ _ => D.look_keep g1) (fun _ => List.mem_cons_of_mem _)
        (fun _ _ => D.look_keep g1) (by rw [D.look_cons]; exact if_pos rfl) (fun _ => List.mem_cons_self) fun z => absurd sh z)
  · rename_i sh
    rw [pr_key H A sh]
    refine call_sim (X := Plainly) H.core h1 hs fun s' t' u' ro' o' x C E l => ?_
    have G := H.ext C E
    have e := E.st
    generalize s'.ks = ks at e; generalize s'.apart = ap at e; subst e
    exact N ks ap s.rows t' u' ro' o' x _ G (fun _ z => z) E.ro l (fun z => absurd z sh) fun _ => rfl
/-- The push that ends a new pair call, with its entry in the memo. -/
theorem pr_fin (H : Full1 h s t u κ r o) {q a b m} {x y : Big}
    (P : Pushed h { s with memo := (.pair a b i j cx lo hi, m) :: s.memo } t u q (.h s.names.length) m) (C : Core (s.push m) t u κ r.1.ro o)
    (ha : a ∈ s.names) (hb : b ∈ s.names) (hm : isVal m ∨ isPair m) (hx : look r.1.ro (.key (tv s t κ a) (.pair i j cx lo hi)) = some x)
    (hy : look r.1.ro (.key (tv s t κ b) (.pair j i cx lo hi)) = some y) (e : tv s t κ m = xorB (x.take 64) (y.take 64)) {v} (hv : v = tv s t κ m) :
    Full1 ((.q q, .a (.h s.names.length)) :: h) (NSt.push { s with memo := (.pair a b i j cx lo hi, m) :: s.memo } m) t u κ
      ({ r.1 with vals := r.1.vals ++ [v] }, r.2) o := by
  have B := H.ledger; have W := H.drawn
  have B' : Ledger h { s with memo := (.pair a b i j cx lo hi, m) :: s.memo } κ o := { B with
    hot := fun n y => (B.hot n y).trans (hot_eq (s := s) (s' := { s with memo := (.pair a b i j cx lo hi, m) :: s.memo }) rfl rfl n).symm
    pairs := fun a' b' i' j' cx' lo' hi' y => let ⟨p1, p2, p3, p4⟩ := B.pairs a' b' i' j' cx' lo' hi' y
      ⟨p1, p2, p3, by show look (_ :: s.memo) _ ≠ none; rw [D.look_cons]; split; nofun; exact p4⟩ }
  have W' : Drawn h { s with memo := (.pair a b i j cx lo hi, m) :: s.memo } t u := { W with
    wf := ⟨W.wf.half, W.wf.back⟩, src := ⟨W.src.pub, W.src.rows, W.src.uniq⟩
    cold := fun n y x z g => W.cold n y x z ((cold_eq (s := s) (s' := { s with memo := (.pair a b i j cx lo hi, m) :: s.memo }) rfl rfl x).1 g) }
  refine ⟨{ C with }, B'.push rfl rfl P, W'.push rfl rfl P, fun a' b' i' j' cx' lo' hi' m' z => ?_, H.τ,
    by show r.1.vals ++ [v] = (s.names ++ [m]).map _; rw [H.vals, hv, List.map_append]; rfl, H.hedges, H.cnt, H.kem⟩
  replace z : look ((KN.pair a b i j cx lo hi, m) :: s.memo) (.pair a' b' i' j' cx' lo' hi') = some m' := z
  rw [D.look_cons] at z; split at z
  · rename_i g; cases g; cases z
    exact ⟨List.mem_append_left _ ha, List.mem_append_left _ hb, hm.imp id (⟨List.mem_append_right _ List.mem_cons_self, ·⟩), x, y, hx, hy, e⟩
  · obtain ⟨p1, p2, p3, p4⟩ := H.memo _ _ _ _ _ _ _ _ z
    exact ⟨List.mem_append_left _ p1, List.mem_append_left _ p2, p3.imp id (·.imp (List.mem_append_left _) id), p4⟩

end E2E.AK
