import Model.AK.OnePairA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K}
  {a b : KN K} {i j : Id} {cx : Nat ⊕ Y} {lo hi : K.CT} {x y : Big} {nk cm : Nat} {cd : Codec} {Φ : BAA K × D.RS K → Rat}
  {F : BAA K × NSt K → Tab (Slot K) → List (Slot K) → OSt K → Rat}

def pr_call : Slot K → Option (KCall K) | .row _ c => some c | .plain (.key _ c) => some c | _ => none
theorem pr_callOf (w c) : pr_call (s.hslot w c) = some c := by
  unfold NSt.hslot NSt.pslot; split
  · rfl
  · split <;> rfl
/-- Both halves of a new pair are read. -/
structure Halves (h : HA K) (s : NSt K) (t : Tab (Slot K)) (κ : Nat → Made K) (ro : RT K) (a b : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT)
    (x y : Big) : Prop where
  ne : i ≠ j
  ma : a ∈ s.names
  mb : b ∈ s.names
  aa : At (base h) s a j cx (if i < j then lo else hi)
  ab : At (base h) s b i cx (if j < i then lo else hi)
  ra : s.Shut a → (a, .pair i j cx lo hi) ∈ s.rows
  rb : s.Shut b → (b, .pair j i cx lo hi) ∈ s.rows
  la : look ro (.key (tv s t κ a) (.pair i j cx lo hi)) = some x
  lb : look ro (.key (tv s t κ b) (.pair j i cx lo hi)) = some y
theorem Halves.symm {ro} (G : Halves h s t κ ro a b i j cx lo hi x y) : Halves h s t κ ro b a j i cx lo hi y x :=
  ⟨G.ne.symm, G.mb, G.ma, G.ab, G.aa, G.rb, G.ra, G.lb, G.la⟩
theorem pr_old {a0 b0 i0 j0 s an m} (hm : isVal m ∨ (m ∈ NSt.names s ∧ isPair m)) : Pushed h s t u (.pair a0 b0 i0 j0 cx lo hi) an m := by
  have nc : isPair m → ncls m ≠ none := fun z => by cases m <;> first | exact z.elim | nofun
  refine ⟨fun kd z => ?_, hm.imp id fun z => .inr ⟨nc z.2, .inr z.2⟩, fun z => ?_, nofun, nofun, nofun, fun z => .inl ⟨.inl ?_, z⟩⟩
  · cases z; exact hm.imp id fun z => .inl ⟨rfl, z.2⟩
  · cases m <;> first | exact z.elim | exact hm.elim (·.elim) (·.2.elim)
  · exact hm.elim (fun g => by cases m <;> first | exact absurd rfl z | exact g.elim) (·.1)
variable {a0 b0 : Nat} {i0 j0 : Id} {v : Bytes}
theorem pr_cold (C : Ctx1 cd h (.q (.pair a0 b0 i0 j0 cx lo hi)) Φ F) (H : Full1 h s t u κ r o) (G : Halves h s t κ r.1.ro a b i j cx lo hi x y)
    (ij : i < j) (hm : look s.memo (.pair a b i j cx lo hi) = none) (sh : s.Shut a ∨ s.Shut b) (hv : v = xorB (x.take 64) (y.take 64)) :
    Φ (.a (.h r.1.vals.length), { r.1 with vals := r.1.vals ++ [v] }, r.2) ≤ V nk cm F (born s (.pair a b i j cx lo hi) fun s =>
      NSt.give { s with memo := (.pair a b i j cx lo hi, .pair a b i j cx lo hi) :: s.memo } (.pair a b i j cx lo hi)) t u o := by
  have ji : ¬ j < i := Fin.lt_asymm ij
  have B := H.ledger; have W := H.drawn
  have nn : ¬ Nm s (.pair a b i j cx lo hi) := fun z => (B.pairs _ _ _ _ _ _ _ z).2.2.2 hm
  have sa := (pr_slot H G.aa G.ra).symm.trans G.la; have sb := (pr_slot H G.ab G.rb).symm.trans G.lb
  have pm : ∀ {z}, z ∈ s.parts (.pair a b i j cx lo hi) ↔ z = s.hslot a (.pair i j cx lo hi) ∨ z = s.hslot b (.pair j i cx lo hi) := by
    simp [NSt.parts]
  have hd : ∀ z ∈ s.parts (.pair a b i j cx lo hi), t z ≠ none := fun z g => (pm.1 g).elim (fun e => by rw [e, sa]; nofun) fun e => by rw [e, sb]; nofun
  have hb : ∀ e ∈ s.rows, ∃ m, e.1 = .base m := fun e g => let ⟨m, z, _⟩ := H.core.rows e g; ⟨m, z⟩
  have cu : ∀ {w c}, (s.Shut w → (w, c) ∈ s.rows) → Cold s (s.hslot w c) → s.hslot w c ∈ u := fun {w c} g z => by
    have k : s.Shut w := Classical.byContradiction fun k => hslot_warm hb k z
    rw [show s.hslot w c = .row w c from if_pos (g k)]; exact W.rows _ (g k) k
  have e : tv s t κ (.pair a b i j cx lo hi) = xorB (x.take 64) (y.take 64) := by
    simp only [tv, NSt.parts, sumT, List.foldr_cons, List.foldr_nil, sa, sb, tk, xorB_zeros_o (take_length ..)]
  refine born_sim H.core (n := .pair a b i j cx lo hi) nofun ⟨?_, hd⟩ ?_ (fun m p q => pair_apart H.core.toCore0 ij hd (fun _ _ _ _ _ _ _ z => (B.pairs _ _ _ _ _ _ _ z).1)
    (sh.imp (fun z => ⟨z, G.ra z, W.rows _ (G.ra z) z⟩) fun z => ⟨z, G.rb z, W.rows _ (G.rb z) z⟩)
    (fun b' z => two_of H.core.toCore0 W.src (fun g => nn (g ▸ z)) G.ab (by rw [if_neg ji]; exact (B.pairs _ _ _ _ _ _ _ z).2.2.1))
    (fun a' z => two_of H.core.toCore0 W.src (fun g => nn (g ▸ z)) G.aa (by rw [if_pos ij]; exact (B.pairs _ _ _ _ _ _ _ z).2.1)) m p q)
    (fun c => ⟨Classical.byContradiction fun z => (W.row _ c z).elim id fun g => nn g.1, Classical.byContradiction fun z => nn (W.junk _ c z).1⟩)
    (C.le _) fun N => ?_
  · simp only [NSt.parts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    intro z; have := congrArg pr_call z; rw [pr_callOf, pr_callOf] at this; cases this; exact ji ij
  · rcases sh with z | z
    · exact ⟨_, pm.2 (.inl (if_pos (G.ra z)).symm), W.rows _ (G.ra z) z, .inr z⟩
    · exact ⟨_, pm.2 (.inr (if_pos (G.rb z)).symm), W.rows _ (G.rb z) z, .inr z⟩
  · rw [H.len]
    refine C.ih _ _ _ _ _ _ _ (pr_fin H (q := .pair a0 b0 i0 j0 cx lo hi) (a := a) (b := b) (i := i) (j := j) (cx := cx) (lo := lo) (hi := hi)
      (m := .pair a b i j cx lo hi) ⟨fun kd z => by cases z; exact .inr (.inl ⟨rfl, trivial⟩), .inr (.inr ⟨nofun, .inr trivial⟩), fun z => z.elim,
      nofun, nofun, nofun, fun _ => .inr ⟨fun z => sh.elim z.1 z.2, fun z g k => ?_, fun _ _ _ _ _ _ _ z => ?_⟩⟩ N G.ma G.mb (.inr trivial)
      G.la G.lb e (hv.trans e.symm))
    · replace k := (cold_eq (s := s) (s' := { s with memo := (.pair a b i j cx lo hi, .pair a b i j cx lo hi) :: s.memo }) rfl rfl z).1 k
      rcases pm.1 g with rfl | rfl
      · exact cu G.ra k
      · exact cu G.rb k
    · cases z
      have p := G.aa; have q := G.ab
      rw [if_pos ij] at p; rw [if_neg ji] at q
      exact ⟨⟨ij, p, q, by show look (_ :: s.memo) _ ≠ none; rw [D.look_cons, if_pos rfl]; nofun⟩, G.ra, G.rb⟩
theorem pr_dupL (C : Ctx1 cd h (.q (.pair a0 b0 i0 j0 cx lo hi)) Φ F) (H : Full1 h s t u κ r o) (G : Halves h s t κ r.1.ro a b i j cx lo hi x y)
    (hv : v = xorB (x.take 64) (y.take 64)) {e} (he : (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some .pair) = some e) :
    Φ (.a (.h r.1.vals.length), { r.1 with vals := r.1.vals ++ [v] }, r.2) ≤
      V nk cm F (NSt.give { s with memo := (.pair a b i j cx lo hi, e.1) :: s.memo } e.1) t u o := by
  rw [H.len]
  have p := List.find?_some he; have p := of_decide_eq_true p; have q := List.mem_of_find?_eq_some he
  have k : isPair e.1 := by
    have z := p.2; generalize e.1 = n at z
    cases n with
    | pair => trivial
    | der n c => cases c <;> cases z
    | _ => cases z
  have m : e.1 ∈ s.names := (H.ledger.labn _ (J.look_of_mem q)).resolve_right fun ⟨_, z⟩ => by rw [z] at k; exact k
  have g : v = tv s t κ e.1 := p.1.symm.trans (H.core.lab e q).1
  exact C.ih _ _ _ _ _ _ _ (pr_fin H (pr_old (.inr ⟨m, k⟩)) (H.core.pushOld fun z => ⟨.inl m, z⟩) G.ma G.mb (.inr k) G.la G.lb (g.symm.trans hv) g)
theorem pr_give (C : Ctx1 cd h (.q (.pair a0 b0 i0 j0 cx lo hi)) Φ F) (H : Full1 h s t u κ r o) (G : Halves h s t κ r.1.ro a b i j cx lo hi x y)
    (hv : v = xorB (x.take 64) (y.take 64)) (he : (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some .pair) = none) :
    Φ (.a (.h r.1.vals.length), { r.1 with vals := r.1.vals ++ [v] }, r.2) ≤
      V nk cm F (mark s .pair v fun s => NSt.give { s with memo := (.pair a b i j cx lo hi, .val v) :: s.memo } (.val v)) t u o := by
  rw [H.len]
  refine mark_sim H.core (C.le _) he fun N => ?_
  have H' := H.ext N ⟨rfl, fun _ => List.mem_cons_of_mem _, fun _ _ => rfl, fun _ => .inl rfl, fun _ z _ => z, fun _ _ z => z, rfl⟩
  exact C.ih _ _ _ _ _ _ _ (pr_fin H' (m := .val v) (pr_old (.inl trivial)) (N.pushOld fun z => absurd rfl z) G.ma G.mb (.inl trivial) G.la G.lb hv rfl)
theorem step1_pair (a b i j cx lo hi) : Step1 K (.q (.pair a b i j cx lo hi)) := by
  intro cd nk cm h Φ F s t u κ r o C H
  obtain ⟨⟨ne, _⟩, ⟨sv, tk, c1, c2, c3, c4, _⟩, _⟩ := C.fair
  have B := H.ledger
  have ha : Holds s a (partyAt tk.1 j) (if i < j then lo else hi) :=
    c3.elim (fun ⟨p, z⟩ => (B.henc _ _ _ _ _ _ _ z).1 ▸ (B.henc _ _ _ _ _ _ _ z).2) fun ⟨e, z⟩ => B.hto _ _ _ _ _ _ _ z
  have hb := B.hdec _ _ _ c4
  have sw : ¬ i < j → j < i := fun z => Fin.lt_def.2 (by have := Fin.val_ne_of_ne ne; rw [Fin.lt_def] at z; omega)
  rw [show (if i < j then hi else lo) = if j < i then lo else hi by
    by_cases z : i < j
    · rw [if_pos z, if_neg (Fin.lt_asymm z)]
    · rw [if_neg z, if_pos (sw z)]] at hb
  have A : At (base h) s (s.name a) j cx _ := ⟨tk, c1, fun z => (c2 z).2, ha.2⟩
  have A' : At (base h) s (s.name b) i cx _ := ⟨tk, c1, fun z => (c2 z).1, hb.2⟩
  have e : (stepRA cd nk cm r (.q (.pair a b i j cx lo hi))).E Φ = L r.1.ro (.key (r.1.val a) (.pair i j cx lo hi)) fun x ro =>
      L ro (.key (r.1.val b) (.pair j i cx lo hi)) fun y ro' =>
        Φ (.a (.h r.1.vals.length), { r.1 with ro := ro', vals := r.1.vals ++ [xorB (x.take 64) (y.take 64)] }, r.2) := by
    rw [RA_q]; simp only [box, V_roL, BSt.give, D.V_ret]; rfl
  rw [e, H.val, H.val]
  simp only [boxN]
  split
  · rename_i m hm
    have : (isVal m ∨ (m ∈ s.names ∧ isPair m)) ∧ ∃ x y : Big, look r.1.ro (.key (tv s t κ (s.name a)) (.pair i j cx lo hi)) = some x ∧
        look r.1.ro (.key (tv s t κ (s.name b)) (.pair j i cx lo hi)) = some y ∧ tv s t κ m = xorB (x.take 64) (y.take 64) := by
      split at hm
      · exact (H.memo _ _ _ _ _ _ _ _ hm).2.2
      · exact let ⟨_, _, p, x, y, p1, p2, p3⟩ := H.memo _ _ _ _ _ _ _ _ hm; ⟨p, y, x, p2, p1, p3.trans (xorB_comm ..)⟩
    obtain ⟨p, x, y, p1, p2, p3⟩ := this
    rw [L_some p1, L_some p2, H.len]
    exact C.ih _ _ _ _ _ _ _ (H.push rfl rfl (pr_old p) (H.core.pushOld fun z => ⟨.inl (p.elim
      (fun g => by cases m <;> first | exact absurd rfl z | exact g.elim) (·.1)), z⟩) p3.symm)
  · rename_i hm
    have hs : ∀ t u o, 1 ≤ V nk cm F (.ret (.halt, s)) t u o := C.halt s
    refine pr_half H A (by exact fun _ _ => L_le fun _ _ => C.le _) hs fun ks ap rows t1 u1 ro1 o1 x v H1 _ _ l1 r1 v1 => ?_
    rw [← pr_tv (t := t) (t' := t1) (s' := { s with ks := ks, apart := ap, rows := rows }) A']
    refine pr_half H1 A' (by exact fun _ _ => C.le _) hs fun ks2 ap2 rows2 t2 u2 ro2 o2 y w H2 up gr l2 r2 v2 => ?_
    have G : Halves h { s with ks := ks2, apart := ap2, rows := rows2 } t2 κ ro2 (s.name a) (s.name b) i j cx lo hi x y :=
      ⟨ne, nm_mem ha.1, nm_mem hb.1, A, A', fun z => up _ (r1 z), r2, by rw [pr_tv (t := t) A]; exact gr _ _ l1,
        by rw [pr_tv (t := t) A'] at l2 ⊢; exact l2⟩
    dsimp only
    split
    · rename_i sh
      rw [V_off, V_draw_off, V_draw_off]
      by_cases z : i < j
      · simp only [if_pos z] at hm ⊢; exact pr_cold C H2 G z hm sh rfl
      · simp only [if_neg z] at hm ⊢; exact pr_cold C H2 G.symm (sw z) hm sh.symm (xorB_comm ..)
    · rename_i sh
      rw [v1 fun z => sh (.inl z), v2 fun z => sh (.inr z)]
      split <;> rename_i he <;> by_cases z : i < j
      · simp only [if_pos z]; exact pr_dupL C H2 G rfl he
      · simp only [if_neg z]; exact pr_dupL C H2 G.symm (xorB_comm ..) he
      · simp only [if_pos z]; exact pr_give C H2 G rfl he
      · simp only [if_neg z]; exact pr_give C H2 G.symm (xorB_comm ..) he

end E2E.AK
