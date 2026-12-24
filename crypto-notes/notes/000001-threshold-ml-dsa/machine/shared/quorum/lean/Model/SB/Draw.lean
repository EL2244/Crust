import Model.SB.DEnc
import Model.SB.JMain
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.SB.J
attribute [local irreducible] unifT V U
variable {K : Kem1} {cd : Codec} {nk cm n nd : Nat} {cγ : Rat} {h : BH K} {s : ISt K} {g : Gh K} {k : KS K} {c e : Nat} {q : BQ K}
  {Φ : RΦ K} {Ψ : IΨ K} {B : Rat}

theorem lem4 {a b d u : Rat} {l : Nat} (hu : 0 ≤ u) (h : a ≤ b + (d + u + l * u)) : a ≤ b + (d + (l + 1 : Nat) * (u + u)) := by
  have := cast_nn l hu
  rw [Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind
theorem lem5 {x y d z : Rat} (hz : 0 ≤ z) (h : x ≤ y + d) : x ≤ y + (d + z) := by grind
theorem lem6 {x y d u : Rat} (hu : 0 ≤ u) (h : x ≤ y + (d + u)) : x ≤ y + (d + (u + u)) := by grind
theorem lem7 {x y d u : Rat} (hu : 0 ≤ u) (h : x ≤ y + (d + u + u)) : x ≤ y + (d + (u + u + (u + u))) := by grind
theorem lem5' {x y d z : Rat} (hz : 0 ≤ z) (h : x ≤ y + d) : x ≤ y + (d + z) := lem5 hz h
theorem lem10 {x y d u : Rat} {l : Nat} (hu : 0 ≤ u) (h : x ≤ y + (d + u)) : x ≤ y + (d + (l + 2 : Nat) * (u + u)) := by
  have := cast_nn l hu
  rw [Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind
theorem Full.under {α β : Type} {Φ : α × KS K → Rat} {Ψ : β × KS K → Rat} {st sj : Step (KS K) (KemQ K.toKem) (KemA K.toKem)}
    (H : Full nk cm h s g k c e) {a : Nat} (ha : a < s.names.length) (ht : isTree (s.name a)) {x : KCall K} (f2 : privCall x)
    {f : BSt K → Big → KP K α} (hf : ∀ y, Fn (RV st (fun b => f b y) Φ)) (fJ : ISt K → Big → KP K β) (hB : 0 ≤ B)
    (IH : ∀ t y, Full nk cm h { s with priv := t } g k c e →
      U { s with priv := t } g k (RV st (fun b => f b y) Φ) ≤ V sj (fJ { s with priv := t } y) k Ψ + B) :
    U s g k (RV st (fun b => roAt b (.key (b.val a) x) f) Φ) ≤ V sj (s.under (s.name a) x fJ) k Ψ + B := by
  have hm := name_mem ha
  have en : ∀ G r, Rel s g k G r → look r.1.ro (.key (r.1.val a) x) = look s.priv (s.name a, x) := fun G r hr => by
    rw [hr.val_at, hr.sec _ hm ht, ent_eval H.inv f2]
  unfold ISt.under; rw [V_coin]
  cases ep : look s.priv (s.name a, x) with
  | some y =>
    rw [E_lazy_some ep]
    refine Rat.le_trans (U_mono' fun G _ r hr => le_of_eq' ?_) (IH s.priv y H)
    simp only [RV]; rw [roAt_some ((en G r hr).trans ep)]
  | none =>
    rw [E_lazy_none ep, ← unifT_big]
    have i1 : ∀ y : Big, Inv { s with priv := ((s.name a, x), y) :: s.priv } g := fun y =>
      ⟨H.inv.sl, H.inv.der, fun w z => by
        have z' : look (_ :: s.priv) w ≠ none := z
        rw [look_cons] at z'; split at z'
        · rename_i u; subst u; exact ⟨hm, f2⟩
        · exact H.inv.priv w z', H.inv.rev, H.inv.ks⟩
    refine Rat.le_trans (U_bind (unifT Big) (fun y => { s with priv := ((s.name a, x), y) :: s.priv }) (fun _ => g) (fun _ => k) _
      hf (fun _ => rfl) fun G hg r hr =>
        ⟨fun y => ({ r.1 with ro := (.key (val G (s.name a)) x, y) :: r.1.ro, cnt := r.1.cnt }, kOf k), le_of_eq' ?_, fun y _ =>
          ⟨hg, hr.entry (s' := { s with priv := ((s.name a, x), y) :: s.priv }) (g' := g) hg hm ht x y rfl rfl rfl ?_ (fun w hw => ?_)
            hr.cnt⟩⟩)
      (E_le_add _ hB fun y _ => IH _ y (H.mid (i1 y) rfl rfl rfl rfl (Nat.le_refl _) H.ck H.cd))
    · simp only [RV]; rw [roAt_none ((en G r hr).trans ep), ← hr.kem, ← hr.val_at]
    · rw [ent_eval (i1 y) f2]; show look (_ :: s.priv) _ = _; rw [look_cons, if_pos rfl]
    · show (look (_ :: s.priv) w).or _ = _
      rw [look_cons, if_neg (Ne.symm hw)]; rfl
set_option maxHeartbeats 400000 in
theorem step_all {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (hc : cγ = ((nk * cm + nd : Nat) : Rat) * γ)
    (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (H : Full nk cm h s g k c e) :
    U s g k (RV (kst K nk 0) (fun b => box cd cm b q) Φ) ≤
      V (kst K nk cm) (boxJ cd s q) k Ψ + (B + pot cγ (nk * cm) s.made.length + q.isCall * (n * ww + n * ww)) := by
  have z := cast_nn n ww_nn; have z1 := cast_nn q.isCall (Rat.add_nonneg z z); have z2 := C.pos s.made.length
  have hn := C.hc; have a0 := H.cn
  have W := C.w
  have w0 : ∀ {x y : Rat}, x ≤ y + (B + pot cγ (nk * cm) s.made.length) →
      x ≤ y + (B + pot cγ (nk * cm) s.made.length + q.isCall * (n * ww + n * ww)) := fun h => lem5 z1 h
  have w1 : q.isCall = 1 → ∀ {x y : Rat}, x ≤ y + (B + pot cγ (nk * cm) s.made.length + n * ww) →
      x ≤ y + (B + pot cγ (nk * cm) s.made.length + q.isCall * (n * ww + n * ww)) := fun e _ _ h => by rw [e, one_mul']; exact lem6 z h
  have w2 : q.isCall = 2 → ∀ {x y : Rat}, x ≤ y + (B + pot cγ (nk * cm) s.made.length + n * ww + n * ww) →
      x ≤ y + (B + pot cγ (nk * cm) s.made.length + q.isCall * (n * ww + n * ww)) := fun e _ _ h => by rw [e, two_mul']; exact lem7 z h
  have kem : ∀ (p : Party) (T : K.EK × K.DK → BSt K → KP K (BA K × BSt K)) (F₀ : RS K → Rat),
      (∀ y, Fn (RV (kst K nk 0) (T y) Φ)) →
      (∀ r : RS K, r.2 = kOf k → F₀ r = (wk nk k p).E fun y => V (kst K nk 0) (T y.2 r.1) (kOf y.1) Φ) →
      U s g k F₀ ≤ (wk nk k p).E fun y => U s g y.1 (RV (kst K nk 0) (T y.2) Φ) := fun p T F₀ hT hF =>
    U_bind (wk nk k p) (fun _ => s) (fun _ => g) (fun y => y.1) _ (fun y => hT y.2) (fun _ => rfl) fun G hg r hr =>
      ⟨fun y => (r.1, kOf y.1), le_of_eq' (hF r hr.kem), fun y hy =>
        ⟨hg, hr.τ, hr.pub, hr.sec, hr.out, hr.vals, hr.hedges, hr.cnt.trans (H.key hy).2.2.symm, rfl⟩⟩
  cases q with
  | hash x =>
    simp only [boxJ, boxI, V_coin]
    refine w0 (Rat.le_trans (U_bind (lazy (univ Y) s.τ x) (fun y => { s with τ := y.2 }) (fun _ => g) (fun _ => k) _
      (fun y => W.ret (st := kst K nk 0) (.y y.1)) (fun _ => rfl) fun G hg r hr => ⟨fun y => ({ r.1 with τ := y.2 }, r.2), ?_, fun y _ =>
        ⟨hg, rfl, hr.pub, hr.sec, hr.out, hr.vals, hr.hedges, hr.cnt, hr.kem⟩⟩) (E_le_add _ z2 fun y _ =>
      C.ret (H.mid (s' := { s with τ := y.2 }) ⟨H.inv.sl, H.inv.der, H.inv.priv, H.inv.rev, H.inv.ks⟩ rfl rfl rfl rfl (Nat.le_refl _) H.ck H.cd)
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) _ rfl))
    simp only [RV, box, V_coin, hr.τ]; exact Rat.le_refl
  | ro x =>
    simp only [boxJ, box]
    refine w1 rfl (H.call (by omega) x (c' := fun _ => x) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => ?_) W.nn W.le _ z2
      fun t y g' H' => ?_)
    · exact W.ret _
    · exact C.ret H' (Nat.le_refl _) (Nat.le_add_right _ _) _ rfl
  | ek p =>
    simp only [boxJ, boxI, V_ask, K_ek]
    refine w0 (Rat.le_trans (kem p (fun y b => .ret (.ek y.1, b)) _ (fun _ => W.ret _) fun r hr => ?_) (E_le_add _ z2 fun y hy =>
      C.ret (H.key hy).1 (Nat.le_add_right _ _) (Nat.le_add_right _ _) _ rfl))
    simp only [RV, box, V_ask, K_ek, hr, wk_kOf]
  | mention y => exact w0 (C.ret H (Nat.le_add_right _ _) (Nat.le_add_right _ _) _ rfl)
  | hedge p =>
    simp only [boxJ, boxI]
    by_cases hm : KN.hedge p ∈ s.names
    · unfold ISt.give; rw [V_ret]
      refine w0 (C.old H (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.succ_le_succ a0) .h (fun _ => rfl) (.inr hm)
        (fun kd z => by cases z; trivial) (fun _ => .inl ⟨p, rfl, rfl⟩) fun G _ r hr => le_of_eq' ?_)
      have := hr.hedges p; rw [if_pos hm] at this
      simp only [RV, box, V_coin]; rw [E_lazy_some this, bytesOf_y]; exact V_ret ..
    · simp only [BQ.isCall, one_mul']
      refine C.new H rfl (m := .hedge p) trivial hm (fun kd z => by cases z; rfl) (.inl ⟨p, rfl, rfl⟩) (fun _ _ z => by cases z)
        (fun b x => { b with hedges := (p, x.y) :: b.hedges }) (fun G _ r hr => le_of_eq' ?_) (fun _ _ => ⟨rfl, rfl, rfl⟩)
        fun G r x hr => ⟨fun _ _ z => (by cases z), fun _ _ => rfl, fun p' => ?_⟩
      · have := hr.hedges p; rw [if_neg hm] at this
        simp only [RV, box, V_coin]; rw [E_lazy_none this, ← hr.len]
        refine Eq.trans ?_ (E_y fun y => Φ ((.h r.1.vals.length, pushV { r.1 with hedges := (p, y) :: r.1.hedges } (bytesOf y)), r.2)).symm
          |>.trans (E_congr _ fun b => by rw [bytesOf_y])
        unfold unifT; exact E_congr _ fun y => V_ret ..
      · show look (_ :: r.1.hedges) p' = _
        rw [look_cons]; simp only [KN.hedge.injEq]
  | derive a x =>
    obtain ⟨y, o, f1, f2⟩ := C.fair
    have hk : ∀ kd, (BQ.derive a x).hk = some kd → kd = o := fun kd e => by
      simp only [BQ.hk, f1, Option.map_some, Option.some.injEq] at e; exact e.symm
    rcases makes_kind f1 with ⟨rfl, ho⟩ | ⟨t1, t2, mk⟩ | ⟨rfl, rfl, th, i, m, rfl⟩
    · have e2 : boxJ cd s (.derive a x) = callJ s (.key (jval s a) x) fun s y => s.give (.val (y.take x.len)) := by
        have := H.v f2 rfl
        simp only [boxJ]; rw [this]
      rw [e2]
      simp only [box]
      refine w1 rfl (H.keyed (by omega) f2 rfl x (fun _ => ?_) W.nn W.le _ z2 fun t y g' H' => ?_)
      · exact W.give _
      · exact C.give H' (Nat.le_refl _) (Nat.le_add_right _ _) (Nat.succ_le_succ a0) _ fun kd z => by rw [hk kd z]; rcases ho with rfl | rfl <;> rfl
    · have ht : isTree (s.name a) := by have := H.hf.shape a y f2; simp only [ShJ, t1, if_true] at this; exact this
      have ha := H.hf.lt f2
      have e2 : boxJ cd s (.derive a x) = s.give (.der (s.name a) x) := by
        simp only [boxJ]; cases e : s.name a <;> rw [e] at ht <;> cases x <;> first | rfl | exact ht.elim | exact mk.elim
      have ln : x.len = 64 := by cases x <;> first | rfl | exact mk.elim
      have en : ∀ G r, Rel s g k G r → look r.1.ro (.key (r.1.val a) x) =
          if .der (s.name a) x ∈ s.names then some (G (.der (s.name a) x)) else none := fun G r hr => by
        have p1 : look s.priv (s.name a, x) = none := Classical.byContradiction fun z => priv_tree (H.inv.priv _ z).2 mk
        have p2 : look g.rev (s.name a, x) = none := Classical.byContradiction fun z => coins_tree (H.inv.rev _ z).2 mk
        rw [hr.val_at, hr.sec _ (name_mem ha) ht]; unfold ent; rw [p1, p2]; rfl
      rw [e2]
      by_cases hm : KN.der (s.name a) x ∈ s.names
      · unfold ISt.give; rw [V_ret]
        refine w0 (C.old H (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.succ_le_succ a0) .h (fun _ => rfl) (.inr hm)
          (fun kd z => by rw [hk kd z]; simp only [ShJ, t2, if_true]; exact ⟨ht, mk⟩) (fun _ => .inr ⟨a, x, rfl, ha, rfl⟩)
          fun G _ r hr => le_of_eq' ?_)
        have := en G r hr; rw [if_pos hm] at this
        simp only [RV, box, ln]; rw [roAt_some this]; exact V_ret ..
      · simp only [BQ.isCall, one_mul']
        refine C.new H rfl (m := .der (s.name a) x) ⟨ht, mk⟩ hm (fun kd z => by rw [hk kd z]; exact t2) (.inr ⟨a, x, rfl, ha, rfl⟩)
          (fun _ _ z => by cases z; exact ⟨name_mem ha, mk⟩) (fun b y => { b with ro := (.key (b.val a) x, y) :: b.ro })
          (fun G _ r hr => le_of_eq' ?_) (fun _ _ => ⟨rfl, rfl, rfl⟩) fun G r y hr => ⟨fun _ _ z => ?_, fun w hw => ?_, fun p' => ?_⟩
        · have := en G r hr; rw [if_neg hm] at this
          simp only [RV, box, ln]; rw [roAt_none this, ← hr.len]; exact E_congr _ fun y => V_ret ..
        · cases z; show look (_ :: r.1.ro) _ = _; rw [look_cons, if_pos (by rw [hr.val_at])]
        · show look (_ :: r.1.ro) _ = _; rw [look_cons, if_neg (by rw [hr.val_at]; exact (hw _ _ rfl).symm)]
        · rw [if_neg fun z => by cases z]
    · have ht : isTree (s.name a) := H.hf.shape a _ f2
      have e2 : boxJ cd s (.derive a (.seed th i m)) = s.under (s.name a) (.seed th i m) fun s y => s.give (.val (y.take 64)) := by
        simp only [boxJ]; cases e : s.name a <;> rw [e] at ht <;> first | rfl | exact ht.elim
      rw [e2]
      refine w0 (H.under (H.hf.lt f2) ht (x := .seed th i m) trivial (f := fun b y => b.give (y.take 64)) (fun _ => W.give _) _ z2
        fun t y H' => ?_)
      exact C.give H' (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.succ_le_succ a0) _ fun kd z => by rw [hk kd z]; rfl
  | enc cv tk i j p => exact w0 (step_enc hK hγ hc C H)
  | encTo cv tk i j ek => exact w0 (step_encTo C H)
  | dec p ct =>
    have nf : (s.made.find? fun e => decide (false = true ∧ e.1 = p ∧ e.2.1 = ct)) = none := List.find?_eq_none.2 fun x _ => by simp
    simp only [boxJ, boxI, V_ask, K_dec k H.made0, nf]
    refine w0 (Rat.le_trans (kem p (fun y b => b.give (bytesOf (K.dec y.2 ct))) _ (fun _ => W.give _) fun r hr => ?_)
      (E_le_add _ z2 fun y hy => ?_))
    · simp only [RV, box, V_ask, hr, K_dec (kOf k) H.made0, wk_kOf]
    · obtain ⟨H', _⟩ := H.key hy
      refine Rat.le_trans (U_move (s' := { s with decd := ct :: s.decd }) (g' := g) (W.give _) rfl fun G hg r hr =>
        ⟨hg, r, ⟨hr.τ, hr.pub, hr.sec, hr.out, hr.vals, hr.hedges, hr.cnt, hr.kem⟩, Rat.le_refl⟩) ?_
      exact C.give (H'.mid (s' := { s with decd := ct :: s.decd }) (e' := e + 1) ⟨H.inv.sl, H.inv.der, H.inv.priv, H.inv.rev, H.inv.ks⟩ rfl rfl
        rfl rfl (Nat.le_refl _) H.ck (Nat.succ_le_succ H.cd)) (Nat.le_add_right _ _) (Nat.le_refl _) (Nat.succ_le_succ a0) _
        fun kd z => by cases z; rfl
  | pair a b i j cx lo hi =>
    obtain ⟨_, fa, fb, _⟩ := C.fair
    simp only [BQ.isCall] at hn
    simp only [boxJ, box]
    refine w2 rfl (H.keyed (by omega) fa rfl _ (fun _ => ?_) W.nn W.le _ (Rat.add_nonneg z2 z) fun t x g' H' => ?_)
    · exact W.two _ _ fun _ => W.give _
    refine H'.keyed (by omega) fb rfl _ (fun _ => ?_) W.nn W.le _ z2 fun t' y g'' H'' => ?_
    · exact W.give _
    · exact C.give H'' (Nat.le_refl _) (Nat.le_add_right _ _) (by show s.names.length + 1 ≤ c + 2; omega) _ fun kd z => by cases z; rfl
  | eval a x =>
    obtain ⟨f1, f2⟩ := C.fair
    obtain ⟨kd, hkd⟩ := Option.ne_none_iff_exists'.1 f2
    rw [hkd] at f1
    by_cases t1 : treeK kd = true
    · have ht : isTree (s.name a) := by have := H.hf.shape a kd f1; simp only [ShJ, t1, if_true] at this; exact this
      have e2 : boxJ cd s (.eval a x) = s.under (s.name a) x fun s y => .ret (.big y, s) := by
        simp only [boxJ]; cases e : s.name a <;> rw [e] at ht <;> first | rfl | exact ht.elim
      rw [e2]
      exact w0 (H.under (H.hf.lt f1) ht (privCall_kind f2) (f := fun b y => .ret (BA.big y, b)) (fun _ => W.ret _) _ z2 fun t y H' =>
        C.ret H' (Nat.le_add_right _ _) (Nat.le_add_right _ _) _ rfl)
    · have t2 : treeK kd = false := by simpa using t1
      have e2 : boxJ cd s (.eval a x) = callJ s (.key (jval s a) x) fun s y => .ret (.big y, s) := by
        have := H.v f1 t2
        simp only [boxJ]; rw [this]
      rw [e2]
      simp only [box]
      refine w1 rfl (H.keyed (by omega) f1 t2 x (fun _ => ?_) W.nn W.le _ z2 fun t y g' H' => ?_)
      · exact W.ret _
      · exact C.ret H' (Nat.le_refl _) (Nat.le_add_right _ _) _ rfl
  | check a x m tag =>
    obtain ⟨kd, f1, t2⟩ : ∃ kd, kindAt h a = some kd ∧ treeK kd = false := by
      have f := C.fair
      cases x <;> simp only [Fair] at f <;> first | exact f.elim | exact ⟨_, f.1, rfl⟩
    simp only [boxJ, box]
    refine w1 rfl (H.keyed (by omega) f1 t2 x (fun _ => ?_) W.nn W.le _ z2 fun t y g' H' => ?_)
    · exact W.ret _
    · exact C.ret H' (Nat.le_refl _) (Nat.le_add_right _ _) _ rfl
  | vkey th i w l =>
    simp only [BQ.isCall] at hn ⊢
    simp only [boxJ, box]
    refine lem4 (l := l.length) z ?_
    refine tags_le W th i w (Rat.add_nonneg z2 z) l H (by omega) C.fair.2 _ _ (fun _ => W.give _) fun t g' tg H' => lem5' z ?_
    exact C.give H' (by show _ ≤ c + (l.length + 1); omega) (Nat.le_add_right _ _)
      (by show s.names.length + 1 ≤ c + (l.length + 1); omega) _ fun kd z => by cases z; rfl
  | «seal» a th i w m hs =>
    obtain ⟨⟨l, f⟩, fh, _⟩ := C.fair
    have f1 : kindAt h a = some .sk := by unfold kindAt; rw [f]; rfl
    simp only [BQ.isCall] at hn ⊢
    simp only [boxJ, box]
    refine lem10 (l := hs.length) z (H.keyed (by omega) f1 rfl _ (fun _ => W.sealed cd m hs _) W.nn W.le _ z2 fun t x g' H' => ?_)
    refine Rat.le_trans (U_mono' fun G _ r hr => le_of_eq' ?_) (C.ret (st := kst K nk 0) H'
      (by show _ ≤ c + (hs.length + 2); omega) (Nat.le_add_right _ _) _ rfl)
    have : hs.map r.1.val = hs.map (jval { s with ro := t }) := List.map_congr_left fun y hy => by
      rw [hr.val_at, (fh y hy).elim (fun z => H'.v z rfl) fun z => H'.v z rfl]; rfl
    simp only [RV, this]
  | sum a b =>
    simp only [boxJ, box]
    refine w0 (Rat.le_trans (U_mono' fun G _ r hr => le_of_eq' ?_) (C.ret (st := kst K nk 0) H
      (Nat.le_add_right _ _) (Nat.le_add_right _ _) _ rfl))
    have : r.1.val a = jval s a := by rw [hr.val_at, H.v C.fair rfl]; rfl
    simp only [RV, this]
  | tell a =>
    simp only [boxJ, box]
    refine w0 (Rat.le_trans (U_mono' fun G _ r hr => le_of_eq' ?_) (C.ret (st := kst K nk 0) H
      (Nat.le_add_right _ _) (Nat.le_add_right _ _) _ rfl))
    have : r.1.val a = jval s a := by rw [hr.val_at, H.v C.fair rfl]; rfl
    simp only [RV, this]

theorem val_VF (T : BP K Bool) : ∀ (h : BH K) r r' k, Same r r' →
    VF cd (box cd cm) (kst K nk 0) T h r k = VF cd (box cd cm) (kst K nk 0) T h r' k := by
  induction T with
  | ret x => intro h r r' k _; rw [VF_ret, VF_ret]
  | coin D f ih => intro h r r' k z; rw [VF_coin, VF_coin]; exact E_congr _ fun b => ih b h r r' k z
  | ask q f ih =>
    intro h r r' k z; rw [VF_ask, VF_ask]; split
    · exact (Val.box (Φ := fun y => VF cd (box cd cm) (kst K nk 0) (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2)
        ⟨fun a x y k w => ih a _ x y k w, fun _ => VF_nn .., fun _ => VF_le ..⟩ cd cm q).resp r r' k z
    · rfl

theorem run_le {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (hc : cγ = ((nk * cm + nd : Nat) : Rat) * γ) (T : BP K Bool) :
    ∀ (h : BH K) s g k c e a b, Full nk cm h s g k c e → Prog.Budget BQ.isDec T a → Prog.Budget BQ.isCall T b → c + b ≤ n → e + a ≤ nd →
      U s g k (fun r => VF cd (box cd cm) (kst K nk 0) T h r.1 r.2) ≤
        VF cd (boxJ cd) (kst K nk cm) T h s k + (b * (n * ww + n * ww) + pot cγ (nk * cm) s.made.length) := by
  have z := cast_nn n ww_nn; have z' := Rat.add_nonneg z z
  have zγ : 0 ≤ cγ := hc ▸ cast_nn _ hγ
  have nn : ∀ b m : Nat, 0 ≤ (b : Rat) * (n * ww + n * ww) + pot cγ (nk * cm) m := fun b m => Rat.add_nonneg (cast_nn b z') (cast_nn _ zγ)
  induction T with
  | ret x =>
    intro h s g k c e a b _ _ _ _ _
    have := nn b s.made.length
    have h1 := U_le_const (s := s) (g := g) (k := k) (F := fun r => VF cd (box cd cm) (kst K nk 0) (.ret x) h r.1 r.2) (ind_nonneg x)
      fun _ _ r _ => le_of_eq' (VF_ret ..)
    rw [VF_ret]; exact Rat.le_trans h1 (by have := lem5 (x := ind x) (y := ind x) (d := 0) this (by simp); simpa using this)
  | coin D f ih =>
    intro h s g k c e a b H ha hb h1 h2
    rw [VF_coin]
    exact Rat.le_trans (U_bind D (fun _ => s) (fun _ => g) (fun _ => k) _
      (fun x => ⟨fun r r' k z => val_VF (f x) h r r' k z, fun _ => VF_nn .., fun _ => VF_le ..⟩) (fun _ => rfl)
      fun G hg r hr => ⟨fun _ => r, le_of_eq' (VF_coin ..), fun _ _ => ⟨hg, hr⟩⟩)
      (E_le_add D (nn _ _) fun x hx => ih x h s g k c e a b H (ha x hx) (hb x hx) h1 h2)
  | ask q f ih =>
    intro h s g k c e a b H ha hb h1 h2
    by_cases hf : Fair cd h q
    · have a1 := ha.1; have b1 := hb.1
      have := step_all (n := n) hK hγ hc (B := (b - q.isCall : Nat) * (n * ww + n * ww))
        (Φ := fun y => VF cd (box cd cm) (kst K nk 0) (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2)
        (Ψ := fun y => VF cd (boxJ cd) (kst K nk cm) (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2)
        ⟨⟨fun a x y k w => val_VF (f a) _ x y k w, fun _ => VF_nn .., fun _ => VF_le ..⟩, cast_nn _ z', zγ, by omega, by omega, hf,
          fun x s' g' k' H' => ih x _ s' g' k' _ _ _ _ H' (ha.2 x) (hb.2 x) (by omega) (by omega)⟩ H
      rw [VF_ask, if_pos hf]
      refine Rat.le_trans (U_mono' fun _ _ r _ => le_of_eq' (by rw [VF_ask, if_pos hf]; rfl)) (Rat.le_trans this (le_of_eq' ?_))
      have c3 : (b : Rat) = (b - q.isCall : Nat) + q.isCall := by rw [← Rat.natCast_add]; congr 1; omega
      generalize ((b - q.isCall : Nat) : Rat) = b' at *
      rw [c3]; clear this ih nn hf; grind
    · exact Rat.le_trans (U_le_const Rat.le_refl fun _ _ r _ => by rw [VF_ask, if_neg hf]; exact Rat.le_refl)
        (Rat.add_nonneg (VF_nn ..) (nn _ _))

theorem lem9 {a b c n w e d γ : Rat} (h1 : a ≤ b + (n * (n * w + n * w) + e * ((e + d) * γ))) (h2 : b ≤ c + n * n * w)
    (_h3 : 0 ≤ n * (n * w)) : a ≤ c + (3 * n * n * w + e * (e + d) * γ) := by grind
theorem some_supp {α : Type} {d : Dist α} (h : d.mass = 1) : ∃ x, d.Supp x := by
  apply Classical.byContradiction; intro c
  have : d.mass = d.E fun _ => 0 := E_congr_supp fun x hx => absurd ⟨x, hx⟩ c
  rw [E_zero, h] at this; exact absurd this (by decide)
end E2E.SB.D

namespace E2E.RO
open MM Fields Classical Skel Skel.Dist E2E E2E.SB E2E.SB.D E2E.SB.J
theorem hopDraw (K : Kem1) : StmtDraw K := by
  intro cd δ γ hK nk cm nd n T hd hn
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := some_supp hK.gen_mass
    obtain ⟨r, _⟩ := some_supp (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have H : Full (K := K) nk cm [] {} {} {} 0 0 :=
    ⟨⟨by simp, by simp, by simp [look], by simp [look], by simp⟩, HF.nil, by simp, by simp [look], by simp [look], by simp [look],
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp, rfl, [], rfl, Nat.zero_le _, by simp, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  have h1 := D.run_le (cd := cd) (n := n) (nd := nd) hK hγ rfl T [] {} {} {} 0 0 nd n H hd hn (by omega) (by omega)
  have h2 : VF cd (box cd cm) (kst K nk 0) T [] {} {} ≤ U {} {} {} fun r => VF cd (box cd cm) (kst K nk 0) T [] r.1 r.2 := by
    show _ ≤ (Dist.pure _).E _
    rw [E_pure]
    exact Vg_ge (r := ({}, {})) ⟨fun r r' k z => val_VF T [] r r' k z, fun _ => VF_nn .., fun _ => VF_le ..⟩ ⟨by simp, by simp⟩
      ⟨rfl, fun _ => rfl, by simp, fun _ _ _ => rfl, rfl, fun _ => by simp [look], rfl, rfl⟩
  have h3 := (hopJ K cd nk cm true T).2 n hn
  unfold boxJSys at h3; unfold boxSys
  rw [VF_out] at h3 ⊢
  have d : ∀ x : Rat, x / 2 ^ 512 = x * ww := fun x => by rw [ww_eq]; simp only [Rat.div_def, Rat.one_mul]
  have z := cast_nn n (cast_nn n ww_nn)
  unfold δDraw; rw [d] at h3 ⊢
  simp only [pot, List.length_nil, Nat.sub_zero, Rat.natCast_add] at h1
  have h4 := Rat.le_trans h2 h1
  unfold kst at h4
  exact lem9 h4 h3 z
end E2E.RO
