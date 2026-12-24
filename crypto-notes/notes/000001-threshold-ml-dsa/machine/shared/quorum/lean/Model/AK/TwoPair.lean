import Model.AK.TwoPairA
import Model.AK.TwoPairB
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem half_two (R : Rel2 g s t u o l y b k) (hG : ∀ r, 0 ≤ G r) {halt : NP K α} (hh : ∀ t u o, W nk cm F halt t u o = 0) {a c} (hc : pairCall c)
    {f : NSt K → Bytes → NP K α} {f' : LSt K → Bytes → XP K β}
    (N : ∀ s' t' u' o' l' z, Rel2 g s' t' u' o' l' y b k → s.name = s'.name → W nk cm F (f s' z) t' u' o' ≤ X cd nk cm G (f' l' z) x b k) :
    W nk cm F (halfN halt s a c f) t u o ≤ X cd nk cm G (halfL l a c f') x b k := by
  have e1 : l.n.Shut a ↔ s.Shut a := by rw [R.nr.lists]; exact Iff.rfl
  have e2 : l.n.keyOf a = s.keyOf a := by rw [R.nr.lists]; cases a <;> rfl
  unfold halfN halfL
  by_cases h : s.Shut a
  · rw [if_pos h, if_pos (e1.2 h), W_dt]
    exact N _ t u o _ _ { R with
      tb := { R.tb with }, km := { R.km with }, en := { R.en with }
      nr := { R.nr with
        lists := by rw [R.nr.lists]
        rows := fun e he => (List.mem_cons.1 he).elim (fun z => by obtain ⟨m, w, _⟩ := h; rw [z, w]; trivial) (R.nr.rows e) } } rfl
  · rw [if_neg h, if_neg fun z => h (e1.1 z), e2]
    exact pcall_two R hG hh hc fun ap t' u' o' lt z R' _ => N _ t' u' o' _ _ R' rfl
variable {a a' : Nat} {i j : Id} {cx : Nat ⊕ Y} {lo hi : K.CT}
theorem Rel2.paired (R : Rel2 g s t u o l y b k) {m y'} (H : Hs ((.pair a a' i j cx lo hi, .h s.names.length) :: g) y')
    (T : Tb (s.push m) t u l.t b.ro b.priv) (hm : isVal m ∨ isPair m) (hv : ∀ v, m = .val v → (.pair, v) ∈ s.ks) :
    Rel2 ((.pair a a' i j cx lo hi, .h s.names.length) :: g) (s.push m) t u o { l with mk' := (s.names.length, m) :: l.mk' } y'
      (b.push (.val (iv t m))) k := by
  refine ⟨R.toRel0.push (.inl rfl) H T (fun kd e => ?_) nofun (fun v _ => hv v) (if_pos (.inr (.inr rfl))).symm (fun _ _ z => ?_)
    fun n e => ?_, R.en.push R.nr.hf.len rfl nofun nofun⟩
  · cases e; exact ⟨hm, by cases m <;> first | exact (if_neg id).symm | exact hm.elim False.elim False.elim⟩
  · rcases car_one z with e | ⟨⟨_, e⟩, _⟩ <;> cases e
  · subst e; exact hm.elim False.elim False.elim
theorem Rel2.memo (R : Rel2 g s t u o l y b k) {h m} (h1 : s.name h = m) (h2 : kindAt g h = some .pair) (n) :
    Rel2 g { s with memo := (n, m) :: s.memo } t u o { l with memo := (n, h, m) :: l.memo } y b k :=
  { R with
    tb := { R.tb with }, km := { R.km with }, en := { R.en with }
    nr := { R.nr with
      memo := fun n' => by
        dsimp only; rw [D.look_cons, D.look_cons]; split
        · exact ⟨rfl, fun z e => by cases e; exact ⟨h1, h2⟩⟩
        · exact R.nr.memo n' } }
theorem Rel2.fin (R : Rel2 g s t u o l y b k) {m y'} (H : Hs ((.pair a a' i j cx lo hi, .h s.names.length) :: g) y')
    (T : Tb (s.push m) t u l.t b.ro b.priv) (hm : isVal m ∨ isPair m) (hv : ∀ v, m = .val v → (.pair, v) ∈ s.ks) (n) :
    Rel2 ((.pair a a' i j cx lo hi, .h s.names.length) :: g) (NSt.push { s with memo := (n, m) :: s.memo } m) t u o
      { l with memo := (n, s.names.length, m) :: l.memo, mk' := (s.names.length, m) :: l.mk' } y' (b.push (.val (iv t m))) k :=
  (R.paired H T hm hv).memo (by simp [NSt.name, NSt.push]) (by
    unfold kindAt; rw [D.makers_cons, ← R.nr.hf.len]; simp [D.isH, BQ.hk]) n
/-- The name of a pair call and its value below. -/
def pname (p q : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) : KN K := if i < j then .pair p q i j cx lo hi else .pair q p j i cx lo hi
theorem pname_pair (p q : KN K) : isPair (pname p q i j cx lo hi) := by unfold pname; split <;> trivial
theorem pname_mem {p q : KN K} {z} : z ∈ NSt.iparts (pname p q i j cx lo hi) ↔ z = .irow p (.pair i j cx lo hi) ∨ z = .irow q (.pair j i cx lo hi) := by
  unfold pname; split <;> simp only [NSt.iparts, List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm
theorem pname_iv {p q : KN K} {z z' : Big} (h : t (.irow p (.pair i j cx lo hi)) = some z) (h' : t (.irow q (.pair j i cx lo hi)) = some z') :
    iv t (pname p q i j cx lo hi) = xorB (z.take 64) (z'.take 64) := by
  unfold pname; split <;> simp only [iv, NSt.iparts, sumT, List.foldr_cons, List.foldr_nil, h, h', tk, xorB_zeros_o (take_length ..)]
  exact xorB_comm ..
theorem X_pair (R : Rel2 g s t u o l (baseX x) b k) (hf : Fair cd g (.pair a a' i j cx lo hi)) (f : Nat → XP K β) :
    X cd nk cm G (lowH (.q (.pair a a' i j cx lo hi)) f) x b k = L b.ro (.key (iv t (s.name a)) (.pair i j cx lo hi)) fun z r =>
      L r (.key (iv t (s.name a')) (.pair j i cx lo hi)) fun z' r' => X cd nk cm G (f s.names.length)
        ((.q (.pair a a' i j cx lo hi), .a (.h s.names.length)) :: x) (ISt.push { b with ro := r' } (.val (xorB (z.take 64) (z'.take 64)))) k := by
  unfold lowH
  rw [X_q (R.hs.fair hf) nofun nofun nofun, R_pair, ← (R.jval hf.2.1 rfl).2, ← (R.jval hf.2.2.1 rfl).2, ← R.nr.len]; rfl
/-- Bytes that equal the key below of the ciphertext are a hit. -/
theorem no_key (R : Rel2 g s t u o l y b k) {n ct} (hn : Carries s n ct)
    (nh : ∀ e, s.made.find? (·.2.1 = ct) = some e → ¬ Try.Hit t u ⟨.ik e.2.2, false, fun _ => boxN.jv n⟩) (p m) (hm : (p, ct, m) ∈ s.made)
    (e : iv t n = iv t (.base m)) : n = .base m := by
  have uq : ∀ e ∈ s.made, e.2.1 = ct → e = (p, ct, m) := fun e he z => by
    have := R.km.uniq
    generalize s.made = md at he hm this
    induction md with
    | nil => cases he
    | cons c md ih =>
      rw [List.map_cons, List.nodup_cons] at this
      rcases List.mem_cons.1 he with v | v <;> rcases List.mem_cons.1 hm with w | w
      · rw [v, w]
      · exact absurd (List.mem_map.2 ⟨_, w, by rw [← v, z]⟩) this.1
      · exact absurd (List.mem_map.2 ⟨_, v, by rw [← w, z]⟩) this.1
      · exact ih v w this.2
  rcases hn with ⟨p', m', rfl, w⟩ | ⟨v, _⟩
  · cases uq _ w rfl; rfl
  · cases n <;> first | exact v.elim | skip
    cases c : s.made.find? (·.2.1 = ct) with
    | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 c _ hm)
    | some d =>
      have q := List.find?_some c
      obtain rfl := uq d (List.mem_of_find?_eq_some c) (of_decide_eq_true q)
      have z := (R.tb.ik m).2 ⟨_, hm, rfl⟩
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 z
      refine absurd ⟨R.tb.hid _ z trivial, fun _ _ => rfl, w, hw, ?_⟩ (nh _ c)
      simp only [iv, hw, tk] at e; exact e.symm
theorem two_pair (a a' : Nat) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) : Step2 cd nk cm (.q (.pair a a' i j cx lo hi)) := fun h F G C s t u o l x b k R => by
  have hf : Fair cd (base h) (.pair a a' i j cx lo hi) := C.fair.1
  have ji : ¬ i < j → j < i := fun w => by have := Fin.val_ne_of_ne hf.1; rw [Fin.lt_def] at w ⊢; omega
  have m1 : (look l.mk' a).getD (.val []) = s.name a := by rw [R.nr.mk', if_pos (.inl hf.2.1)]; rfl
  have m2 : (look l.mk' a').getD (.val []) = s.name a' := by rw [R.nr.mk', if_pos (.inr (.inl hf.2.2.1))]; rfl
  have hh : ∀ t u o, W nk cm F (.ret (.halt, s)) t u o = 0 := fun t u o => by rw [W_ret, C.halt]
  have gh := fun z hz => R.hs.ghost hf s.names.length (z := z) hz
  simp only [boxN, boxL, m1, m2]
  rw [show (if i < j then KN.pair (s.name a) (s.name a') i j cx lo hi else .pair (s.name a') (s.name a) j i cx lo hi) =
    pname (s.name a) (s.name a') i j cx lo hi from rfl]
  obtain ⟨e1, e2⟩ := R.nr.memo (pname (s.name a) (s.name a') i j cx lo hi)
  rw [← e1]
  cases e : look l.memo (pname (s.name a) (s.name a') i j cx lo hi) with
  | some m =>
    obtain ⟨p1, p2⟩ := e2 m e
    have hm : m.2 ∈ s.names := p1 ▸ R.nr.mem p2
    have P := fun y' H => R.paired (a := a) (a' := a') (i := i) (j := j) (cx := cx) (lo := lo) (hi := hi) (y' := y') H (R.tb.old fun _ => hm)
      (p1 ▸ R.nr.hf.shape m.1 _ p2) fun v w => R.nr.pv m.1 v p2 (p1.trans w)
    simp only [Option.map_some, NSt.give, W_ret]
    split
    · rename_i q
      have d := (R.tb.drawn _ (q ▸ hm)).2
      have d1 := d _ (pname_mem.2 (.inl rfl)); have d2 := d _ (pname_mem.2 (.inr rfl))
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 d1
      obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 d2
      rw [X_pair R hf, L_some ((R.tb.half _ _ d1).1.trans hz), L_some ((R.tb.half _ _ d2).1.trans hz'), X_ret, ← pname_iv hz hz', ← q]
      exact C.ih _ _ _ _ _ _ _ _ _ (P _ (R.hs.both hf nofun))
    · rw [X_dup (R.hs.kind p2), X_ret, R.nr.len, (R.jval p2 rfl).1, p1]
      exact C.ih _ _ _ _ _ _ _ _ _ (P _ (gh _ (.inr ⟨_, rfl⟩)))
  | none =>
    simp only [Option.map_none]
    refine half_two R C.nn hh (c := .pair i j cx lo hi) trivial fun s1 t u o l z R n1 => half_two R C.nn hh (c := .pair j i cx lo hi) trivial fun s t u o l z' R n2 => ?_
    rw [n1, n2]
    have gh := fun z hz => R.hs.ghost hf s.names.length (z := z) hz
    have s1 : ∀ n, l.n.Shut n ↔ s.Shut n := fun n => by rw [R.nr.lists]; exact Iff.rfl
    have lb : l.n.lab = s.lab := by rw [R.nr.lists]
    have nn := fun T x b k => X_nn (cd := cd) (nk := nk) (cm := cm) C.nn T x b k
    by_cases q : s.Shut (s.name a) ∨ s.Shut (s.name a')
    · rw [if_pos (q.imp (s1 _).2 (s1 _).2)]
      rw [if_pos q]
      refine W_probe _ _ (nn ..) fun nh => ?_
      have c1 := (R.nr.car a _ (.inl hf.2.2.2.1)).2
      have c2 := (R.nr.car a' _ (.inr hf.2.2.2.2)).2
      have ct2 : ctOf (KCall.pair j i cx lo hi) = some (if i < j then hi else lo) := by
        show some (if j < i then lo else hi) = _
        by_cases w : i < j
        · rw [if_pos w, if_neg (Fin.lt_asymm w)]
        · rw [if_neg w, if_pos (ji w)]
      have k1 := no_key R c1 fun e he => nh _ (List.mem_flatMap.2 ⟨_, by split <;> simp, List.mem_flatMap.2 ⟨e, Option.mem_toList.2 he, List.mem_cons_self⟩⟩)
      have k2 := no_key R c2 fun e he => nh _ (List.mem_flatMap.2 ⟨_, by split <;> simp,
        List.mem_flatMap.2 ⟨e, Option.mem_toList.2 he, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)
      rw [X_pair R hf]
      refine irow_two R rfl c1 k1 fun t1 u1 r1 w R1 _ hw st => ?_
      rw [← st _ c2.leaf]
      refine irow_two R1 ct2 c2 (fun p m v r => k2 p m v (by rwa [st _ c2.leaf, st (.base m) (.inr trivial)] at r)) fun t2 u2 r2 w' R2 g2 hw' _ => ?_
      have hw := (g2 _ (by rw [hw]; nofun)).trans hw
      have hd : ∀ z ∈ NSt.iparts (pname (s.name a) (s.name a') i j cx lo hi), t2 z ≠ none := fun z v =>
        (pname_mem.1 v).elim (fun r => by rw [r]; exact hw ▸ nofun) fun r => by rw [r]; exact hw' ▸ nofun
      have fin := fun T => C.ih (.a (.h s.names.length)) _ _ _ _ _ ((.q (.pair a a' i j cx lo hi), .a (.h s.names.length)) :: x) _ _
        (R2.fin (m := pname (s.name a) (s.name a') i j cx lo hi) (R2.hs.both hf nofun) T (.inr (pname_pair _ _))
          (fun v r => (r ▸ pname_pair _ _ : isPair (.val v)).elim)
          (pname (s.name a) (s.name a') i j cx lo hi))
      rw [X_ret, ← pname_iv hw hw']
      unfold pname at hd fin ⊢
      by_cases v : i < j
      · simp only [if_pos v] at hd fin ⊢
        exact born_two R2.tb v hd (C.nn _) fun T => by rw [NSt.give, W_ret]; exact fin T
      · simp only [if_neg v] at hd fin ⊢
        exact born_two R2.tb (ji v) hd (C.nn _) fun T => by rw [NSt.give, W_ret]; exact fin T
    · rw [if_neg fun r : l.n.Shut _ ∨ l.n.Shut _ => q (r.imp (s1 _).1 (s1 _).1), lb]
      rw [if_neg q]
      cases c : s.lab.find? fun e => e.2 = xorB z z' ∧ ncls e.1 = some .pair with
      | some d =>
        have v := List.find?_some c; have v := (of_decide_eq_true v).2
        have pd : isPair d.1 := by
          generalize d.1 = n at v
          cases n with
          | pair => trivial
          | der _ c' => cases c' <;> cases v
          | _ => cases v
        have hm : d.1 ∈ s.names := (R.nr.lab d (List.mem_of_find?_eq_some c)).1.resolve_right fun ⟨_, r⟩ => (r ▸ pd : isPair (.hedge _))
        obtain ⟨p1, p2⟩ := R.nr.idx hm (by rw [v]; nofun)
        rw [v] at p2
        obtain ⟨x', r1, r2⟩ := X_named (cd := cd) (nk := nk) (cm := cm) (G := G) (l := l) (x := x) (b := b) (k := k) fun n => lowH (.dup (n.idxOf d.1)) fun h =>
          .ret (.a (.h h), { l with memo := (pname (s.name a) (s.name a') i j cx lo hi, h, d.1) :: l.memo, mk' := (h, d.1) :: l.mk' })
        dsimp only
        rw [r2, X_dup (r1 ▸ R.hs.kind p2), X_ret, R.nr.len, (R.jval p2 rfl).1, p1, NSt.give, W_ret]
        exact C.ih _ _ _ _ _ _ _ _ _ (R.fin (Hs.ghost (r1 ▸ R.hs) hf _ (.inr ⟨_, rfl⟩)) (R.tb.old fun _ => hm) (.inr pd)
          (fun _ r => (r ▸ pd : isPair (.val _)).elim) _)
      | none =>
        dsimp only
        rw [X_give, X_ret, R.nr.len]
        exact mark_two R c (C.nn _) fun R' => by
          rw [NSt.give, W_ret]
          exact C.ih _ _ _ _ _ _ _ _ _ (R'.fin (m := .val (xorB z z')) (gh _ (.inl ⟨_, rfl⟩)) (R'.tb.old False.elim) (.inl trivial)
            (fun _ r => by cases r; exact List.mem_cons_self) _)

end E2E.AK
