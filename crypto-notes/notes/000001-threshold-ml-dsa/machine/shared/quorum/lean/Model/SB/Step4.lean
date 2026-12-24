import Model.SB.Step3
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec}
variable {h : BH K} {s : ISt K} {g : Gh K} {k : KS K} {c o N M : Nat} {F : BA K → RS K → Rat}
  {X : BA K × (ISt K × KS K) → Rat} {B : Rat}

def pairName (u v : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) : KN K :=
  match u, v with
  | .val x, .val y => .val (xorB x y)
  | u, v => if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi
theorem pairName_spec {u v : KN K} {i j : Id} {cx lo hi} (hij : i ≠ j) (hu : Half g u (.pair i j cx lo hi))
    (hv' : Half g v (.pair j i cx lo hi)) :
    WF s g (pairName u v i j cx lo hi) ∧ (isVal (pairName u v i j cx lo hi) ∨ isPair (pairName u v i j cx lo hi)) ∧
    ∀ G, val s g G (pairName u v i j cx lo hi) = xorB (hv s g G u (.pair i j cx lo hi)) (hv s g G v (.pair j i cx lo hi)) := by
  by_cases b : isVal u ∧ isVal v
  · cases u <;> cases v <;> first | exact b.1.elim | exact b.2.elim | skip
    exact ⟨trivial, Or.inl trivial, fun _ => rfl⟩
  · have e : pairName u v i j cx lo hi = if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi := by
      cases u <;> cases v <;> first | rfl | exact absurd ⟨trivial, trivial⟩ b
    rw [e]
    by_cases l : i < j
    · rw [if_pos l]; exact ⟨⟨l, hu, hv', b⟩, Or.inr trivial, fun _ => rfl⟩
    · rw [if_neg l]
      have l' : j < i := by have : i.val ≠ j.val := fun x => hij (Fin.ext x); simp only [Fin.lt_def] at l ⊢; omega
      exact ⟨⟨l', hv', hu, fun x => b ⟨x.2, x.1⟩⟩, Or.inr trivial, fun _ => xorB_comm _ _⟩
theorem I_pair (s : ISt K) (a b i j cx lo hi) : boxI cd true s (.pair a b i j cx lo hi) =
    s.half (s.name a) (.pair i j cx lo hi) fun s' u => s'.half (s'.name b) (.pair j i cx lo hi) fun s v =>
      s.give (pairName u v i j cx lo hi) := by
  simp only [boxI]; congr 1; funext s' u; congr 1; funext s v
  cases u <;> cases v <;> rfl
theorem HalfOf.half {n u : KN K} {cc} (x : HalfOf s g n cc u) : Half g u cc := by
  rcases x with ⟨v, b, _, _, rfl⟩ | ⟨p, rfl, q⟩
  · exact take_length _ _
  · cases u <;> first | exact p.elim | exact q
theorem HalfOf.ext {n u : KN K} {cc s' g' d} (x : HalfOf s g n cc u) (e : Ext s g s' g' d) : HalfOf s' g' n cc u :=
  x.imp (fun ⟨v, b, p, q, r⟩ => ⟨v, b, p, e.ro _ _ q, r⟩) fun ⟨p, q, r⟩ => ⟨p, q, e.hid _ r⟩
theorem HalfOf.read {a : Nat} {u : KN K} {cc} {G : Gv K} {r : RS K} (x : HalfOf s g (s.name a) cc u) (H : Inv s g) (hg : Good s g G)
    (hr : Rel s g k G r) (ha : a < s.names.length) (pc : plainCall cc) (ow : isBase (s.name a) → Owns s (s.name a) cc) : (rd r a cc).take 64 = hv s g G u cc := by
  rcases x with ⟨v, b, p, q, rfl⟩ | ⟨p, rfl, q⟩
  · unfold rd; rw [val_at_val hr H p, hr.known H hg pc q]; rfl
  · obtain ⟨b, eb⟩ := ent_some (s := s) (G := G) q
    rw [hr.rd ha (sec_base p) cc (ow p) eb]
    cases z : s.name a <;> rw [z] at p eb <;> first | exact p.elim | simp only [hv, eb, tk]

theorem ar_p {a b B A C : Rat} (h : a ≤ b + (B + C + A) + A) : a ≤ b + B + (2 * A + C) := by grind
theorem owns_ct {n : KN K} {cc : KCall K} {ct} (h : OwnsCt s n ct) (e : ctOf cc = some ct) (b : isBase n) : Owns s n cc := by
  cases n <;> first | exact b.elim | skip
  obtain ⟨x, hx, y, z⟩ := h _ rfl; exact ⟨x, hx, y, z ▸ e⟩
theorem fresh_pair (H : Inv s g) {n : KN K} (h : isVal n ∨ isPair n) : Fresh s n :=
  h.elim (fun z => .inr (.inl z)) fun z => .inr (.inr (.inr ⟨pair_not_base z, ⟨⟨sec_pair z, H.closed (.inr (.inl z))⟩,
    fun _ _ _ _ _ e => by rw [e] at z; exact z.elim, fun _ _ e => by rw [e] at z; exact z.elim⟩,
    fun _ _ _ _ _ e => by rw [e] at z; exact z.elim⟩))
theorem step_pair {a b i j cx lo hi} (C : Ctx cd h s g k c o N M (.pair a b i j cx lo hi) F X B) :
    Goal cd nk cm s g k (.pair a b i j cx lo hi) F X B (2 * cA N M + cB N) := by
  unfold Goal; rw [I_def, I_pair]; simp only [R_pair]
  obtain ⟨hij, fa, fb, ca, cb⟩ := C.fair
  have ha := C.full.lt fa; have hb := C.full.lt fb; have H := C.full.inv
  have hc : c + 2 ≤ N := C.hc; have ho : o + 2 ≤ M := C.ho
  have oa : isBase (s.name a) → Owns s (s.name a) (.pair i j cx lo hi) := owns_ct (C.full.card a _ (.inl ca)).2 rfl
  have ob : isBase (s.name b) → Owns s (s.name b) (.pair j i cx lo hi) := owns_ct (C.full.card b _ (.inr cb)).2 (congrArg some (by
    have : i.val ≠ j.val := fun x => hij (Fin.ext x)
    by_cases l : i < j
    · rw [if_pos l, if_neg (Fin.lt_asymm l)]
    · rw [if_neg l, if_pos (by simp only [Fin.lt_def] at l ⊢; omega)]))
  have pc : ∀ i j, plainCall (.pair i j cx lo hi : KCall K) := fun _ _ => ⟨nofun, nofun, nofun⟩
  let L : List (Nat × KCall K) := [(a, .pair i j cx lo hi), (b, .pair j i cx lo hi)]
  let Φ : List Big → RS K → Rat := fun t r' => F (.h r'.1.names.length)
    (pushN r' (.val (xorB ((t.getD 0 Classical.ofNonempty).take 64) ((t.getD 1 Classical.ofNonempty).take 64))))
  have hΦ : Fn fun r => Φ (readL L r) r := Fn.readL L fun t => Fn.pushH C.fn _
  have z1 := cA_nn (N := N) (M := M); have z3 := B3 C.hB N
  have h1 := U_half (nk := nk) (cm := cm) (k := k) H C.full.calm C.full.bd C.cN.1 C.cN.2 ha (C.full.shape a _ fa)
    (cc := .pair i j cx lo hi) trivial oa (F := acc (fun r => .key (jval r.1 b) (.pair j i cx lo hi)) fun _ r => Φ (readL L r) r)
    (Fn.acc (fun _ => hΦ) fun _ _ h => h.key b _)
    (fun s' u => s'.half (s'.name b) (.pair j i cx lo hi) fun s v => s.give (pairName u v i j cx lo hi))
    (fun y => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) (B := B + cB N + cA N M) (Rat.add_nonneg z3 z1)
    fun s1 g1 u e st hu => by
      have a2 := U_half (nk := nk) (cm := cm) (k := k) e.inv (C.full.calm.still e.names st) (C.full.bd.ext e) (N := N) (M := M)
        (by omega) (by omega) (i := b) (e.names ▸ hb) (e.name b ▸ C.full.shape b _ fb) (cc := .pair j i cx lo hi) trivial
        (by rw [e.name]; exact fun z => (owns_congr e.made _ _).2 (ob z)) hΦ (fun s v => s.give (pairName u v i j cx lo hi))
        (fun y => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) z3 fun s2 g2 v e2 st2 hv' => by
          have e3 := e.trans e2
          obtain ⟨p1, p2, p4⟩ := pairName_spec (s := s2) hij (hu.ext e2).half hv'.half
          have nb : ¬ isTree (pairName u v i j cx lo hi) := p2.elim (fun v t => tree_not_val t v) pair_not_tree
          rw [IV_give, e3.names]
          refine Rat.le_trans (U_mono fun G _ r hr => le_of_eq' ?_) (C.pushed (show 1 ≤ 2 by omega) (.h s.names.length) rfl e2.inv
            (C.full.calm.still e3.names (st.trans st2)) e3.cd (C.bdx e3 (Nat.le_refl _)) e3.names e3.made rfl C.full.keys p1
            (fresh_pair e2.inv p2) (fun kd z => by cases z; exact p2) nofun nocar
            (fun r => .val (xorB ((rd r a (.pair i j cx lo hi)).take 64) ((rd r b (.pair j i cx lo hi)).take 64))) fun G hg r hr => ?_)
          · show F _ _ = _; rw [hr.len, e3.names]; rfl
          · rw [rn, if_neg nb, p4,
              HalfOf.read (e3.name a ▸ hu.ext e2) e2.inv hg hr (e3.names ▸ ha) (pc _ _)
                (by rw [e3.name]; exact fun z => (owns_congr e3.made _ _).2 (oa z)),
              HalfOf.read (by rw [e2.name]; exact hv') e2.inv hg hr (e3.names ▸ hb) (pc _ _)
                (by rw [e3.name]; exact fun z => (owns_congr e3.made _ _).2 (ob z))]
      exact Rat.le_trans a2 (le_of_eq' (Rat.add_assoc _ _ _))
  have h0 : (acc (fun r => Call.key (jval r.1 a) (.pair i j cx lo hi)) fun x => acc (fun r => .key (jval r.1 b) (.pair j i cx lo hi))
      fun y r' => F (.h r'.1.names.length) (pushN r' (.val (xorB (x.take 64) (y.take 64))))) =
      acc (fun r => .key (jval r.1 a) (.pair i j cx lo hi)) fun _ => acc (fun r => .key (jval r.1 b) (.pair j i cx lo hi))
        fun _ r => Φ (readL L r) r := accL_read L Φ
  show U s g k (acc _ _) ≤ _
  rw [h0]; exact ar_p h1

theorem accT_eq {th i w} (l : List (Id × Nat)) (F : List Bytes → RS K → Rat) :
    accT th i w l F = accL (l.map fun x => (x.2, .vtag x.1 i th w)) fun t => F (t.map (·.take 64)) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih => simp only [accT, List.map_cons, accL, ih]
theorem comps_spec {th i w} (H : Inv s g) {l : List (Id × Nat)} {r : List (Id × KN K)} (A : All₂ (CompOf s g th i w) l r)
    (hl : ∀ x ∈ l, x.2 < s.names.length) (nd : (l.map (·.1)).Nodup) : (∀ y ∈ r, Comp s g th i w y) ∧
      (∀ y ∈ r, isPair y.2 → y.1 ∈ l.map (·.1)) ∧ (r.Pairwise fun x y => isPair x.2 → isPair y.2 → x.1 ≠ y.1) ∧
      ∀ G, Good s g G → ∀ x, Rel s g k G x →
        (readL (l.map fun x => (x.2, .vtag x.1 i th w)) x).map (·.take 64) = r.map (ctag s g G th i w) := by
  induction A with
  | nil => exact ⟨fun _ z => (nomatch z), fun _ z => (nomatch z), .nil, fun _ _ _ _ => rfl⟩
  | @cons a y l l' p _ ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨i1, i3, i4, i2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) nd.2
    have y1 : isPair y.2 → y.1 = a.1 := fun z => by
      rcases p with ⟨v, b, _, _, rfl⟩ | ⟨_, rfl, _⟩
      · exact z.elim
      · rfl
    refine ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ ?_) (i1 z), fun z hz q => ?_,
      List.pairwise_cons.2 ⟨fun z hz q q' e => nd.1 (y1 q ▸ e ▸ i3 z hz q'), i4⟩, fun G hg x hr => ?_⟩
    · rcases p with ⟨v, b, _, q, rfl⟩ | ⟨p, rfl, q⟩
      · exact .inl ⟨_, rfl, take_length _ _⟩
      · exact .inr ⟨p, q⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · rw [y1 q]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (i3 z hz q)
    · have := i2 G hg x hr
      simp only [readL, List.map_cons] at this ⊢
      rw [this]; congr 1
      rcases p with ⟨v, b, p, q, rfl⟩ | ⟨p, rfl, q⟩
      · unfold rd; rw [val_at_val hr H p, hr.known H hg (vtag_plain ..) q]; rfl
      · obtain ⟨b, eb⟩ := q.has (G := G)
        rw [hr.rd (hl a List.mem_cons_self) (sec_pair p) _ ((owns_pair p).2 rfl) eb, ctag_pair (x := (a.1, s.name a.2)) p, eb]; rfl
theorem zip_fst_snd {α β : Type} (r : List (α × β)) : (r.map (·.1)).zip (r.map (·.2)) = r := by
  induction r with
  | nil => rfl
  | cons x r ih => simp only [List.map_cons, List.zip_cons_cons, ih]
theorem All₂.imp' {α β : Type} {R S : α → β → Prop} (H : ∀ a b, R a b → S a b) {l l'} (h : All₂ R l l') : All₂ S l l' := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (H _ _ p) ih
theorem step_vkey {th i w l} (C : Ctx cd h s g k c o N M (.vkey th i w l) F X B) :
    Goal cd nk cm s g k (.vkey th i w l) F X B (l.length * cA N M + cB N) := by
  unfold Goal; rw [I_def, boxI_vkey]; simp only [R_vkey, accT_eq]
  have H := C.full.inv; have hc : c + (l.length + 1) ≤ N := C.hc; have ho : o + (l.length + 1) ≤ M := C.ho
  have hl : ∀ x ∈ l, x.2 < s.names.length ∧ (isVal (s.name x.2) ∨ isPair (s.name x.2)) := fun x hx =>
    ⟨C.full.lt (C.fair.2 x hx), C.full.shape _ _ (C.fair.2 x hx)⟩
  let L : List (Nat × KCall K) := l.map fun x => (x.2, .vtag x.1 i th w)
  let x0 : RS K → Bytes := fun r => sumOf ((readL L r).map (·.take 64))
  have hs : ∀ r r', Same r r' → x0 r = x0 r' := fun r r' z => by
    have e : readL L r = readL L r' := List.map_congr_left fun x _ => by unfold rd; rw [z.jval, z.ro]
    simp only [x0, e]
  have h1 := U_comps (k := k) (nk := nk) (cm := cm) (N := N) (M := M) (th := th) (i := i) (w := w)
    (F := fun r' => F (.h r'.1.names.length) (pushN r' (.val (x0 r'))))
    (Fn.readL L (F := fun t r' => F (.h r'.1.names.length) (pushN r' (.val (sumOf (t.map (·.take 64)))))) fun _ => Fn.pushH C.fn _)
    (fun y : (BA K × ISt K) × KS K => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) l (B := B + cB N)
    (fun s r => vkeyEnd cd s th i w r) H C.full.calm C.full.bd (by omega) (by omega) (B3 C.hB N) hl fun s1 g1 r e st A => by
      have lt : ∀ {s2 g2 d}, Ext s1 g1 s2 g2 d → ∀ x ∈ l, x.2 < s2.names.length := fun e2 x hx => e2.names ▸ e.names ▸ (hl x hx).1
      obtain ⟨p1, _, p3, _⟩ := comps_spec (k := k) e.inv A (lt (Ext.rfl' e.inv 0)) C.fair.1
      have b1 := C.full.bd.ext e
      have a1 := U_vkey (k := k) (nk := nk) (cm := cm) e.inv (C.full.calm.still e.names st) th i w r
        ⟨by simp, by rw [zip_fst_snd]; exact p1, by rw [zip_fst_snd]; exact p3⟩ x0 hs
        (fun s2 e2 G hg y hr => by
          simp only [x0, L, (comps_spec (k := k) e2.inv (A.imp' fun _ _ z => z.ext e2) (lt e2) C.fair.1).2.2.2 G hg y hr, val, zip_fst_snd])
        (C.fn (.h s.names.length)) (fun y => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) C.hB fun s2 s3 e2 i3 c3 n3 m3 r3 se3 op3 => by
          have b2 := b1.ext e2
          have := b2.ro; have := b2.seen; have := b2.oc; have := C.full.bd.names; have := C.full.bd.oc
          rw [e.names] at n3 ⊢
          exact C.ih _ s3 g1 k (C.full.one rfl i3 c3 e.cd (show Bd s3 (c + (l.length + 1)) (o + (l.length + 1)) from
            ⟨by rw [n3]; simp; omega, by rw [r3]; omega, by rw [se3]; omega, by omega⟩) n3
            (fun kd z => by cases z; trivial) (fun _ _ _ _ z => by cases z; exact ⟨_, _, rfl⟩)
            (by rw [m3, e.made]; exact C.full.kmade) C.full.keys (fun x hx => by rw [m3, e.made]; exact hx) nocar)
      have a3 := b1.push e.inv (N := N) (by omega)
      have a4 : U s1 g1 k (fun r' => F (.h r'.1.names.length) (pushN r' (.val (x0 r')))) ≤
          U s1 g1 k (fun r' => F (.h s.names.length) (pushN r' (.val (x0 r')))) :=
        U_mono fun G _ x hr => by rw [hr.len, e.names]; exact Rat.le_refl
      rw [e.cd, C.full.cd] at a1
      rw [← Rat.add_assoc]; exact lemB a4 a1 a3
  rw [accL_read]
  exact lemC h1 (le_of_eq' (Rat.add_comm _ _))

theorem I_tell_val {a v} (e : s.name a = .val v) (X : BA K × (ISt K × KS K) → Rat) :
    (istep cd nk cm (s, k) (.tell a)).E X = X (.bytes v, (s, k)) := by rw [I_def]; simp only [boxI, e, IV_ret]
theorem I_tell_hid {a} (e : ¬ isVal (s.name a)) (X : BA K × (ISt K × KS K) → Rat) :
    (istep cd nk cm (s, k) (.tell a)).E X = X (.bit false, (s, k)) := by
  rw [I_def]; simp only [boxI, IV_ret]
  cases z : s.name a <;> first | rfl | exact absurd (z ▸ trivial) e
theorem U_tell {a v} (H : Inv s g) (e : s.name a = .val v) (F : BA K → RS K → Rat) :
    U s g k (fun r => (rstep cd nk cm r (.tell a)).E fun y => F y.1 y.2) ≤ U s g k (F (.bytes v)) := by
  simp only [R_tell]
  exact U_mono fun G _ r hr => by rw [val_at_val hr H e]; exact Rat.le_refl
theorem Full.tell (H : Full cd h s g k c o) (a v) : Full cd ((.tell a, .bytes v) :: h) s g k (c + 1) (o + 1) :=
  H.same (List.append_nil _) H.inv H.calm rfl (H.bd.mono (by omega) (by omega) (by have := H.bd.oc; omega)) rfl rfl rfl H.keys
theorem step_tell {a} (C : Ctx cd h s g k c o N M (.tell a) F X B) (hv : isVal (s.name a)) : Goal cd nk cm s g k (.tell a) F X B 0 := by
  cases e : s.name a <;> rw [e] at hv <;> first | exact hv.elim | skip
  unfold Goal; rw [I_tell_val e, Rat.add_zero]
  exact Rat.le_trans (U_tell C.full.inv e F) (C.ih _ s g k (C.full.tell a _))
theorem step_all {q : BQ K} {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (C : Ctx cd h s g k c o N M q F X B)
    (hq : ∀ a, q = .tell a → isVal (s.name a)) :
    Goal cd nk cm s g k q F X B (cost γ N M q) := by
  have z1 := cA_nn (N := N) (M := M); have z2 := cB_nn (N := N); have z3 := w256_nn
  have z4 := Rat.mul_nonneg (cast_nn N hγ) w256_nn
  have e0 : ((0 : Nat) : Rat) = 0 := rfl
  have e1 : ((1 : Nat) : Rat) = 1 := rfl
  have e2 : ((2 : Nat) : Rat) = 2 := rfl
  cases q with
  | vkey th i w l =>
    have := cast_nn l.length z4; have := cast_nn l.length z2
    exact (step_vkey C).weak (by
      simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, Rat.natCast_add, e1]; clear C
      generalize N * γ * w256 = u at *; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | «seal» a th i w m hs =>
    have := cast_nn hs.length z4; have := cast_nn hs.length z2; have := cast_nn hs.length z1
    exact (step_seal C).weak (by
      simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, Rat.natCast_add, e2]; clear C
      generalize N * γ * w256 = u at *; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | hash x => exact (step_hash C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | ro cc => exact (step_ro C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | ek p => exact (step_ek C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | hedge p => exact (step_hedge C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | derive a cc => exact (step_derive C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | enc cv tk i j p => exact (step_enc hK hγ C).weak (by simp only [cost, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | encTo cv tk i j e => exact (step_encTo C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | dec p ct => exact (step_dec C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | pair a b i j cx lo hi => exact (step_pair C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e2]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | eval a cc => exact (step_eval C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | check a cc n tag => exact (step_check C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | sum a b => exact (step_sum C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | tell a => exact (step_tell C (hq a rfl)).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C hq; generalize cA N M = x at *; generalize cB N = y at *; ar)
  | mention y => exact (step_mention C).weak (by simp only [cost, cO, BQ.isCall, BQ.isOwn, BQ.isCheck, e0, e1]; clear C; generalize cA N M = x at *; generalize cB N = y at *; ar)

end E2E.SB
