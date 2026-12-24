import Model.SB.DStep
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT V U
variable {K : Kem1} {cd : Codec} {nk cm n nd : Nat} {cγ : Rat} {h : BH K} {s : ISt K} {g : Gh K} {k : KS K} {c e : Nat} {Φ : RΦ K}
  {Ψ : IΨ K} {B : Rat} {st sj : Step (KS K) (KemQ K.toKem) (KemA K.toKem)}

theorem encQ_facts {cv tk i j} {t : Party ⊕ K.EK} (hf : Fair cd h (encQ cv tk i j t)) :
    kindAt h cv = some .sv ∧ (encQ cv tk i j t).isCall = 1 ∧ (encQ cv tk i j t).hk = some .out := by
  cases t <;> exact ⟨hf.1, rfl, rfl⟩
theorem V_encOn_some {b : BSt K} {cv tk i j ek} {x : Big} (hx : look b.ro (.key (b.val cv) (.coins tk i j ek)) = some x) (k : KS K) :
    V st (encOn b cv tk i j ek) k Φ = Φ ((.ct (encOf ek x).1 b.vals.length, pushV b (bytesOf (K.encI ek (coinsOf x)).2)), k) := by
  unfold encOn; rw [roAt_some hx, V_ret]; rfl
theorem enc_again {cv tk i j} {t : Party ⊕ K.EK} (C : Ctx cd nk cm n nd cγ h s c e (encQ cv tk i j t) Φ Ψ B) (H : Full nk cm h s g k c e)
    {x} (hx : look s.encs ((s.name cv, tk), i, j, t) = some x) {F₀ : RS K → Rat}
    (h0 : ∀ ek r, ekOf k t = some ek → r.2 = kOf k → (look r.1.ro (.key (r.1.val cv) (.coins tk i j ek))).isSome →
      F₀ r ≤ V st (encOn r.1 cv tk i j ek) r.2 Φ) :
    U s g k F₀ ≤ V sj (s.again x) k Ψ + (B + pot cγ (nk * cm) s.made.length) := by
  obtain ⟨f1, f2, f3⟩ := encQ_facts C.fair
  obtain ⟨ek, b, z1, z2, rfl⟩ := H.e1 _ _ _ _ _ _ hx
  have ht : isTree (s.name cv) := H.hf.shape cv _ f1
  have a0 := H.cn
  unfold ISt.again; rw [V_ret]
  refine C.old H (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (.ct (encOf ek b).1) (fun _ => rfl) (.inl ⟨_, rfl⟩)
    (fun kd z => by rw [f3] at z; cases z; exact ⟨_, rfl⟩) (fun z => z.elim) fun G _ r hr => ?_
  have l : look r.1.ro (.key (r.1.val cv) (.coins tk i j ek)) = some b := by
    rw [hr.val_at, hr.sec _ (name_mem (H.hf.lt f1)) ht, ent_coins H.inv, z2]
  exact Rat.le_trans (h0 ek r z1 hr.kem (by rw [l]; rfl)) (le_of_eq' (V_encOn_some l _))

def withEnc (s : ISt K) (y : (KN K × Tk) × Id × Id × (Party ⊕ K.EK)) (x : K.CT × KN K) (md : List (Party × K.CT × KN K)) : ISt K :=
  { s with encs := (y, x) :: s.encs, made := md }
theorem enc_new {cv tk i j} {t : Party ⊕ K.EK} (C : Ctx cd nk cm n nd cγ h s c e (encQ cv tk i j t) Φ Ψ B) (H : Full nk cm h s g k c e)
    (hx : look s.encs ((s.name cv, tk), i, j, t) = none) {ek : K.EK} (he : ekOf k t = some ek) (k' : KS K) (hk : kOf k' = kOf k)
    (md : Big → List (Party × K.CT × KN K)) (hcap : ∀ b, ∃ ps : List Party, ps.length = k.nk ∧ k.nk ≤ nk ∧
      (∀ p x, k.keys p = some x → p ∈ ps) ∧ (md b).length ≤ (ps.map k'.cnt).sum ∧ ∀ p, k'.cnt p ≤ cm)
    {F₀ : RS K → Rat} (h0 : ∀ r, r.1.cnt = k.cnt → look r.1.ro (.key (r.1.val cv) (.coins tk i j ek)) = none →
      F₀ r ≤ V st (encOn { r.1 with cnt := k'.cnt } cv tk i j ek) r.2 Φ) :
    ∃ A : Big → Rat, U s g k F₀ ≤ (unifT Big).E A ∧ (∀ b, A b ≤ 1) ∧ ∀ b, A b ≤
      V sj ((withEnc s ((s.name cv, tk), i, j, t) (encOf ek b) (md b)).again (encOf ek b)) k' Ψ + (B + pot cγ (nk * cm) (md b).length) := by
  obtain ⟨f1, f2, f3⟩ := encQ_facts C.fair
  have ht : isTree (s.name cv) := H.hf.shape cv _ f1
  have hm := name_mem (H.hf.lt f1)
  have r0 := H.fresh C.fair hx he
  have k1 : k'.keys = k.keys := (congrArg RO.KSt.keys hk :)
  have k2 : k'.nk = k.nk := (congrArg RO.KSt.nk hk :)
  have k3 : k'.made = k.made := (congrArg RO.KSt.made hk :)
  have ek' : ∀ t, ekOf k' t = ekOf k t := fun t => by cases t <;> simp only [ekOf, k1]
  let s1 := fun b => withEnc s ((s.name cv, tk), i, j, t) (encOf ek b) (md b)
  let g1 := fun b : Big => ({ g with rev := ((s.name cv, .coins tk i j ek), b) :: g.rev } : Gh K)
  let F1 := fun b : Big => RV st (fun r => .ret (.ct (encOf ek b).1 r.vals.length, pushV r (bytesOf (K.encI ek (coinsOf b)).2))) Φ
  have hF1 : ∀ b, Fn (F1 b) := fun b => C.w.ct _ _
  have i1 : ∀ b, Inv (s1 b) (g1 b) := fun b => ⟨H.inv.sl, H.inv.der, H.inv.priv, fun x z => by
    have z' : look (_ :: g.rev) x ≠ none := z
    rw [look_cons] at z'; split at z'
    · rename_i w; subst w; exact ⟨hm, trivial⟩
    · exact H.inv.rev x z', H.inv.ks⟩
  refine ⟨fun b => U (s1 b) (g1 b) k' (F1 b), U_bind _ s1 g1 (fun _ => k') F1 hF1 (fun _ => rfl) fun G hg r hr => ?_,
    fun b => U_le_one (hF1 b), fun b => ?_⟩
  · have l : look r.1.ro (.key (r.1.val cv) (.coins tk i j ek)) = none := by rw [hr.val_at, hr.sec _ hm ht, ent_coins H.inv, r0]
    refine ⟨fun b => ({ r.1 with ro := (.key (val G (s.name cv)) (.coins tk i j ek), b) :: r.1.ro, cnt := k'.cnt }, kOf k'), ?_, fun b _ =>
      ⟨hg, hr.entry (s' := s1 b) (g' := g1 b) (k' := k') hg hm ht _ b rfl rfl rfl ?_ (fun y hy => ?_) rfl⟩⟩
    · refine Rat.le_trans (h0 r hr.cnt l) (le_of_eq' ?_)
      unfold encOn
      refine (roAt_none (b := { r.1 with cnt := k'.cnt }) l _ _).trans ?_
      rw [hk, ← hr.kem, ← hr.val_at]; rfl
    · rw [ent_coins (i1 b)]; show look (_ :: g.rev) _ = _; rw [look_cons, if_pos rfl]
    · show (look s.priv y).or ((look (_ :: g.rev) y).or _) = _
      rw [look_cons, if_neg (Ne.symm hy)]; rfl
  · have a0 := H.cn; have a1 := H.ck
    have hv : (∃ v, (encOf ek b).2 = .val v) ∨ (encOf ek b).2 ∈ (s1 b).names := .inl ⟨_, rfl⟩
    unfold ISt.again; rw [V_ret]
    refine Rat.le_trans (U_old hv (C.fn (.ct (encOf ek b).1 s.names.length)) fun G _ r hr => le_of_eq' ?_)
      (C.ih _ _ _ _ (Full.one' ((i1 b).old hv) H.hf H.par (fun n' tk' i' j' t' x z => ?_) (fun n' tk' i' j' e' z => ?_) (fun n' tk' i' j' t' z => ?_)
        (by show s.names.length + 1 ≤ _; omega) (by show g.ks.length ≤ _; omega) (Nat.le_trans H.cd (Nat.le_add_right _ _))
        (k1 ▸ H.keys) (k3 ▸ H.made0) (k1 ▸ k2 ▸ hcap b) rfl (fun kd z => by rw [f3] at z; cases z; exact ⟨_, rfl⟩) fun z => z.elim))
    · show V st _ _ _ = _
      rw [V_ret, hr.len]; rfl
    · have z' : look (_ :: s.encs) ((n', tk'), i', j', t') = some x := z
      rw [look_cons] at z'; split at z'
      · rename_i w; cases w; cases z'
        exact ⟨ek, b, (ek' _).trans he, by show look (_ :: g.rev) _ = _; rw [look_cons, if_pos rfl], rfl⟩
      · obtain ⟨e', b', y1, y2, y3⟩ := H.e1 _ _ _ _ _ _ z'
        exact ⟨e', b', (ek' _).trans y1, look_keep r0 y2, y3⟩
    · have z' : look (_ :: g.rev) (n', KCall.coins tk' i' j' e') ≠ none := z
      rw [look_cons] at z'; split at z'
      · rename_i w; cases w
        exact ⟨t, (ek' _).trans he, by show look (_ :: s.encs) _ ≠ _; rw [look_cons, if_pos rfl]; exact Option.some_ne_none _⟩
      · obtain ⟨t', y1, y2⟩ := H.e3 _ _ _ _ _ z'
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 y2
        exact ⟨t', (ek' _).trans y1, by show look (_ :: s.encs) _ ≠ _; rw [look_keep hx hw]; exact Option.some_ne_none _⟩
    · have z' : look (_ :: s.encs) ((n', tk'), i', j', t') ≠ none := z
      rw [look_cons] at z'; split at z'
      · rename_i w; cases w; exact ⟨cv, _, H.hf.lt f1, rfl, List.mem_cons_self⟩
      · obtain ⟨cv', a, y⟩ := H.eh _ _ _ _ _ z'; exact ⟨cv', a, y.1, y.2.1, List.mem_cons_of_mem _ y.2.2⟩

theorem step_encTo {cv tk i j ek} (C : Ctx cd nk cm n nd cγ h s c e (.encTo cv tk i j ek) Φ Ψ B) (H : Full nk cm h s g k c e) :
    U s g k (RV st (fun b => box cd cm b (.encTo cv tk i j ek)) Φ) ≤
      V sj (boxJ cd s (.encTo cv tk i j ek)) k Ψ + (B + pot cγ (nk * cm) s.made.length) := by
  simp only [boxJ, boxI]
  cases hx : look s.encs ((s.name cv, tk), i, j, .inr ek) with
  | some x => exact enc_again (t := .inr ek) (st := st) C H hx fun e' r z _ _ => by cases z; exact Rat.le_refl
  | none =>
    obtain ⟨A, a1, _, a3⟩ := enc_new (t := .inr ek) (st := st) (sj := sj) C H hx rfl k rfl (fun _ => s.made) (fun _ => H.cap)
      (F₀ := RV st (fun b => box cd cm b (.encTo cv tk i j ek)) Φ) fun r z _ => by rw [← z]; exact Rat.le_refl
    simp only [V_coin]; rw [E_enc]
    exact Rat.le_trans a1 (E_le_add _ (C.pos _) fun b _ => a3 b)

theorem lem8 {a b c B p u v : Rat} (h1 : a ≤ b) (h2 : b ≤ c + (B + p) + u) (h3 : u ≤ v) : a ≤ c + (B + (p + v)) := by grind
theorem step_enc {cv tk i j p} {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (hc : cγ = ((nk * cm + nd : Nat) : Rat) * γ)
    (C : Ctx cd nk cm n nd cγ h s c e (.enc cv tk i j p) Φ Ψ B) (H : Full nk cm h s g k c e) :
    U s g k (RV (kst K nk 0) (fun b => box cd cm b (.enc cv tk i j p)) Φ) ≤
      V (kst K nk cm) (boxJ cd s (.enc cv tk i j p)) k Ψ + (B + pot cγ (nk * cm) s.made.length) := by
  have R : ∀ r : RS K, RV (kst K nk 0) (fun b => box cd cm b (.enc cv tk i j p)) Φ r =
      (wk nk r.2 p).E fun y => V (kst K nk 0) (encIn cm cv tk i j p y.2.1 r.1) y.1 Φ := fun r => by
    simp only [RV, box, V_ask, K_ek]; rfl
  simp only [boxJ, boxI]
  cases hx : look s.encs ((s.name cv, tk), i, j, .inl p) with
  | some x =>
    refine enc_again (t := .inl p) (st := kst K nk 0) C H hx fun e' r z z2 z3 => ?_
    obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 z
    rw [R, wk_some (k := r.2) (x := y) (by rw [z2]; exact y1)]
    unfold encIn; rw [if_pos z3]; exact Rat.le_refl
  | none =>
    simp only [V_ask, K_enc]
    have h1 := U_bind (s := s) (g := g) (k := k) (F := RV (kst K nk 0) (fun b => box cd cm b (.enc cv tk i j p)) Φ) (wk nk k p) (fun _ => s)
      (fun _ => g) (fun y => y.1) (fun y => RV (kst K nk 0) (encIn cm cv tk i j p y.2.1) Φ) (fun _ => C.w.encIn ..) (fun _ => rfl)
      fun G hg r hr => ⟨fun y => (r.1, kOf y.1), by rw [R, hr.kem, wk_kOf]; exact Rat.le_refl, fun y hy =>
        ⟨hg, hr.τ, hr.pub, hr.sec, hr.out, hr.vals, hr.hedges, hr.cnt.trans (H.key hy).2.2.symm, rfl⟩⟩
    refine Rat.le_trans h1 (E_le_add _ (C.pos _) fun y hy => ?_)
    obtain ⟨H', y1, _⟩ := H.key hy
    have he : ekOf y.1 (.inl p) = some y.2.1 := by simp only [ekOf, y1, Option.map_some]
    by_cases cc : cm ≤ y.1.cnt p
    · rw [if_pos cc, Rat.zero_add]
      refine U_le_const (C.pos _) fun G _ r hr => ?_
      have l : look r.1.ro (.key (r.1.val cv) (.coins tk i j y.2.1)) = none := by
        rw [hr.val_at, hr.sec _ (name_mem (H.hf.lt C.fair.1)) (H.hf.shape cv _ C.fair.1), ent_coins H.inv,
          H'.fresh (t := .inl p) C.fair hx he]
      show V _ (encIn ..) _ _ ≤ _
      unfold encIn; rw [l, hr.cnt, if_neg (by simp), if_pos cc, V_fail]; exact C.pos _
    rw [if_neg cc]
    obtain ⟨ps, c1, c2, c3, c4, c5⟩ := H'.cap
    have b1 := sum_bump y.1.cnt p ps
    rw [if_pos (c3 p _ y1)] at b1
    have c6 : ∀ p', (bump y.1 p).cnt p' ≤ cm := fun p' => by
      have := c5 p'; simp only [bump, E2E.upd]; split <;> omega
    have b2 : (ps.map (E2E.upd y.1.cnt p (y.1.cnt p + 1))).sum ≤ ps.length * cm := sum_cap c6 ps
    have b3 : ps.length * cm ≤ nk * cm := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨A, a1, a2, a3⟩ := enc_new (t := .inl p) (st := kst K nk 0) (sj := kst K nk cm) C H' hx he (bump y.1 p) rfl
      (fun b => (p, encOf y.2.1 b) :: s.made) (fun b => ⟨ps, c1, c2, c3, by show s.made.length + 1 ≤ (ps.map (E2E.upd _ _ _)).sum; omega, c6⟩)
      (F₀ := RV (kst K nk 0) (encIn cm cv tk i j p y.2.1) Φ) fun r z l => by
        show V _ (encIn ..) _ _ ≤ _
        unfold encIn; rw [l, z, if_neg (by simp), if_neg cc]; exact Rat.le_refl
    have a4 := abort_le (unifT Big) (fun b => (encOf y.2.1 b).1 ∈ s.made.map (·.2.1) ∨ (encOf y.2.1 b).1 ∈ s.decd)
      (C.pos (s.made.length + 1)) a2 fun b _ _ => a3 b
    have a5 : P (unifT Big) (fun b => (encOf y.2.1 b).1 ∈ s.made.map (·.2.1) ∨ (encOf y.2.1 b).1 ∈ s.decd) ≤ cγ := by
      have d1 := H.cd; have d2 := C.he
      have := P_exists (unifT Big) (s.made.map (·.2.1) ++ s.decd) (fun ct b => (encOf y.2.1 b).1 = ct) (w := γ) fun ct _ => by
        have := hK.spread _ (H'.keys p _ y1) ct
        unfold Dist.Pr at this; rw [E_enc] at this
        exact Rat.le_trans (le_of_eq' (E_congr _ fun b => I_eq _)) this
      rw [hc]
      exact Rat.le_trans (P_mono _ fun b z => ⟨_, List.mem_append.2 z, rfl⟩) (Rat.le_trans this (cast_le (by simp; omega) hγ))
    have a6 : pot cγ (nk * cm) s.made.length = pot cγ (nk * cm) (s.made.length + 1) + cγ := by
      unfold pot
      rw [show nk * cm - s.made.length = nk * cm - (s.made.length + 1) + 1 by omega, Rat.natCast_add, Rat.add_mul]; simp
    rw [E_enc, E_congr (unifT Big) (g := fun b => if (encOf y.2.1 b).1 ∈ s.made.map (·.2.1) ∨ (encOf y.2.1 b).1 ∈ s.decd then 0 else
      V (kst K nk cm) ((withEnc s ((s.name cv, tk), i, j, .inl p) (encOf y.2.1 b) ((p, encOf y.2.1 b) :: s.made)).again (encOf y.2.1 b))
        (bump y.1 p) Ψ) fun b => by
      by_cases z : (encOf y.2.1 b).1 ∈ s.made.map (·.2.1) ∨ (encOf y.2.1 b).1 ∈ s.decd
      · rw [if_pos z]; exact (congrArg (fun T => V _ T _ Ψ) (if_pos z)).trans (V_fail ..)
      · rw [if_neg z]; exact congrArg (fun T => V _ T _ Ψ) (if_neg z), a6]
    exact lem8 a1 a4 a5

end E2E.SB.D
