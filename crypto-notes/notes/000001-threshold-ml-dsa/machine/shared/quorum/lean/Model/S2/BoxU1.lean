import Model.S2.BoxD
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT
variable {K : Kem1} {cd : Codec} {nk cm : Nat}
variable {s s' : ISt K} {g : Gh K} {k : SB.KS K} {h : BH K} {c o N M : Nat} {A : Rat} {F : RS K → Rat}

theorem U_add (F F' : RS K → Rat) : U s g k (fun r => F r + F' r) = U s g k F + U s g k F' := by
  unfold U; rw [← E_add]
  refine E_congr _ fun G => ?_
  unfold Vg; split
  · rfl
  · exact (Rat.add_zero 0).symm
theorem U_smul (a : Rat) (F : RS K → Rat) : U s g k (fun r => a * F r) = a * U s g k F := by
  unfold U; rw [← E_mul_left]
  refine E_congr _ fun G => ?_
  unfold Vg; split
  · rfl
  · exact (Rat.mul_zero a).symm
theorem U_lsum {ι : Type} (l : List ι) (F : ι → RS K → Rat) : U s g k (fun r => Skel.lsum l fun i => F i r) = Skel.lsum l fun i => U s g k (F i) := by
  unfold U; rw [← E_lsum]
  refine E_congr _ fun G => ?_
  unfold Vg; split
  · rfl
  · exact (Skel.lsum_zero l).symm
theorem U_E {ι : Type} (d : Dist ι) (F : ι → RS K → Rat) : U s g k (fun r => d.E fun i => F i r) = d.E fun i => U s g k (F i) := by
  unfold U; rw [E_comm d]
  refine E_congr _ fun G => ?_
  unfold Vg; split
  · rfl
  · exact (E_zero d).symm

namespace Uv
theorem nonneg (hF : FnN A F) : 0 ≤ A := Rat.le_trans (hF.nn ({}, {})) (hF.le _)
theorem scale (hF : FnN A F) (h0 : A ≠ 0) : Fn fun r => A⁻¹ * F r :=
  ⟨fun r r' h => by show A⁻¹ * F r = A⁻¹ * F r'; rw [hF.resp r r' h], fun r => Rat.mul_nonneg (inv_nonneg' (nonneg hF)) (hF.nn r), fun r => by
    have := Rat.mul_le_mul_of_nonneg_left (hF.le r) (inv_nonneg' (nonneg hF))
    rwa [Rat.inv_mul_cancel _ h0] at this⟩
theorem unscale {N a b x : Rat} (hN : 0 ≤ N) (h0 : N ≠ 0) (h : N⁻¹ * a ≤ N⁻¹ * b + x) : a ≤ b + x * N := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h hN
  have e := Rat.mul_inv_cancel N h0
  have e1 : N * (N⁻¹ * a) = a := by rw [← Rat.mul_assoc, e, Rat.one_mul]
  have e2 : N * (N⁻¹ * b + x) = b + x * N := by rw [Rat.mul_add, ← Rat.mul_assoc, e, Rat.one_mul, Rat.mul_comm]
  rwa [e1, e2] at h1
theorem Vg_ge' (hF : ∀ r r', Same r r' → F r = F r') {G : Gv K} {r : RS K} (hg : Good s g G) (h : Rel s g k G r) :
    F r ≤ Vg s g k G F := by
  unfold Vg; rw [dif_pos ⟨hg, r, h⟩]
  exact le_of_eq' (hF _ _ (h.same (choose_spec (⟨r, h⟩ : ∃ r, Rel s g k G r))))
theorem own_none {x : Call K} (ho : own s x = none) : ∀ v c₀, x = .key v c₀ → s.owner v c₀ = none := fun v c₀ e => by
  subst e; exact Option.map_eq_none_iff.1 ho
theorem own_some {x : Call K} {y} (ho : own s x = some y) : ∃ v, x = .key v y.2 ∧ s.owner v y.2 = some y.1 := by
  cases x with
  | pub c => cases ho
  | key v c =>
    obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 ho
    exact ⟨v, rfl, e⟩
theorem own_priv (s : ISt K) (p) : own { s with priv := p } = own s := funext fun x => by cases x <;> rfl
theorem owner_facts (H : Inv s g) {v : Bytes} {c : KCall K} {n : KN K} (e : s.owner v c = some n) :
    n ∈ s.names ∧ SB.Sec s n ∧ ¬ isVk n ∧ Owns s n c ∧ c.kind ≠ none ∧ ¬ vtagCall c ∧ (∀ G, SB.val s g G n = v) ∧ (n, c) ∉ g.hid := by
  obtain ⟨a1, a2, a3, a4⟩ := owner_some H e
  obtain ⟨a, c₁, rfl, b1, b2⟩ := opens_cases a3
  have hs : SB.Sec s (.der a c₁) := b1.elim sec_key sec_tag
  have hk : c.kind ≠ none := a4 ▸ a3
  have nt : ¬ vtagCall c := fun t => by
    rw [a4] at b2; cases c <;> first | exact t | (rcases b2 with z | z | z <;> cases z)
  refine ⟨a1, hs, id, ⟨a3, a4.trans (ckls_kind (.inl hk)).symm⟩, hk, nt, fun G => H.val_bytes (n := .der a c₁) a2, fun m => ?_⟩
  rcases (H.hid _ m).2.2 with z | z | z
  · exact z.1
  · exact z.1
  · exact hs.2.1 z.1
theorem record_eq (s : ISt K) (x : Call K) (b : Big) :
    ∃ l, l.length ≤ s.seen.length + 1 ∧ record s x b = { s with ro := (x, b) :: s.ro, seen := l } := by
  unfold record; split
  · exact ⟨_, Nat.le_refl _, rfl⟩
  · exact ⟨s.seen, Nat.le_succ _, rfl⟩
theorem full_ext {d : Nat} (H : SB.Full cd h s g k c o) (e : Ext s g s' g d) (st : Still s s') : SB.Full cd h s' g k (c + d) o :=
  ⟨e.inv, H.calm.still e.names st, H.cd, H.bd.ext e, by rw [e.names]; exact H.len, fun a kd hk => by rw [e.name]; exact H.shape a kd hk,
    by rw [e.made]; exact H.kmade, H.keys, fun x ct hx => by
      have := H.card x ct hx
      unfold OwnsCt at this ⊢
      rw [e.name, e.names, e.made]; exact this,
    fun a th i w l hx => by rw [e.name]; exact H.vkat a th i w l hx⟩
theorem lazy_supp {X Z : Type} [DecidableEq X] {u : List Z} {τ : Table X Z} {x : X} {r : Z × Table X Z} (h : (lazy u τ x).Supp r) :
    r.2 = τ ∨ (look τ x = none ∧ r.2 = (x, r.1) :: τ) := by
  unfold lazy at h; split at h
  · rw [supp_pure h]; exact Or.inl rfl
  · rename_i e
    obtain ⟨y, _, e'⟩ := supp_map h; rw [e']; exact Or.inr ⟨e, rfl⟩
theorem full_one (H : SB.Full cd h s g k c o) {x : Call K} {y} (ho : own s x = some y) {r} (hr : (lazy (univ Big) s.priv y).Supp r) :
    SB.Full cd h { s with priv := r.2 } g k c o := by
  obtain ⟨n, cc⟩ := y
  obtain ⟨v, _, e⟩ := own_some ho
  obtain ⟨a1, _, a3, _, a5, a6, _, _⟩ := owner_facts H.inv e
  rcases lazy_supp hr with z | ⟨z1, z2⟩
  · rw [z]; exact H
  · rw [z2]
    exact full_ext (d := 0) H (Ext.addP H.inv (x := (n, cc)) a1 a5 a3 (fun t => (a6 t).elim) z1 r.1) (Still.addP (x := (n, cc)) a6 r.1)
theorem probe_A (H : SB.Full cd h s g k c o) (x : Call K) (hA : 0 ≤ A) :
    (slots g.sl).E (fun G => I (Probe s g x G) * A) ≤ (w256 + s.names.length * w384) * A := by
  rw [E_mul_right]
  exact Rat.mul_le_mul_of_nonneg_right (probe_le H.inv H.calm x) hA
theorem lazyAll_congr (l : List (Call K)) {t t' : Tab K} (ht : ∀ y, look t y = look t' y) {B B' : Tab K → Rat}
    (hB : ∀ u u', (∀ y, look u y = look u' y) → B u = B' u') : (lazyAll l t).E B = (lazyAll l t').E B' := by
  induction l generalizing t t' with
  | nil => simp only [lazyAll, E_pure]; exact hB _ _ ht
  | cons x l ih =>
    simp only [lazyAll, E_bind]
    exact E_lazy_same _ x ht fun _ u u' e => ih e
theorem same_set {r r' : RS K} (e : Same r r') {t t' : Tab K} (ht : ∀ y, look t y = look t' y) : Same (setRo r t) (setRo r' t') :=
  ⟨e.τ, ht, e.names, e.priv, e.encs, e.made, e.decd, e.kem⟩
theorem look_app {X Z : Type} [DecidableEq X] (a b : Table X Z) (x : X) : look (a ++ b) x = (look a x).or (look b x) := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    obtain ⟨u, z⟩ := e
    rw [List.cons_append, SB.look_cons, SB.look_cons]
    split
    · rfl
    · exact ih
theorem look_fm {X Z : Type} [DecidableEq X] (φ : X → Option Z) (l : List X) (x : X) :
    look (l.filterMap fun c => (φ c).map fun b => (c, b)) x = if x ∈ l then φ x else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases e : φ a with
    | none =>
      simp only [Option.map_none, ih, List.mem_cons]
      by_cases z : x = a
      · subst z; simp [e]
      · simp [z]
    | some b =>
      simp only [Option.map_some, SB.look_cons, ih, List.mem_cons]
      by_cases z : a = x
      · subst z; simp [e]
      · have : ¬ x = a := fun y => z y.symm
        simp [z, this]
end Uv
open Uv

theorem U_free (H : SB.Full cd h s g k c o) (hF : FnN A F) {F' : RS K → Rat} (h0 : ∀ r, 0 ≤ F' r) {x : Call K} (ho : own s x = none)
    (hx : ∀ r : RS K, look r.1.ro x = look s.ro x → F r ≤ F' r) : U s g k F ≤ U s g k F' + (w256 + s.names.length * w384) * A := by
  have A0 := nonneg hF
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (probe_A H x A0))
  unfold U; rw [← E_add]
  refine E_mono _ fun G => ?_
  have i0 := Rat.mul_nonneg (I_nonneg (Probe s g x G)) A0
  unfold Vg; split
  · rename_i z
    by_cases hb : Probe s g x G
    · have a := hF.le (choose z.2); have b := h0 (choose z.2)
      rw [I_pos hb]; grind
    · have a := hx _ ((choose_spec z.2).free H.inv (own_none ho) hb)
      grind
  · grind
theorem U_record (H : SB.Full cd h s g k c o) (hF : FnN A F) {F' : Big → RS K → Rat} {A' : Big → Rat} (hF' : ∀ b, FnN (A' b) (F' b))
    {x : Call K} (ho : own s x = none) (hx : look s.ro x = none)
    (hc : ∀ r : RS K, look r.1.ro x = none → F r ≤ Skel.lsum (univ Big) fun b => F' b (setRo r ((x, b) :: r.1.ro))) :
    U s g k F ≤ Skel.lsum (univ Big) (fun b => U (record s x b) g k (F' b)) + (w256 + s.names.length * w384) * A := by
  have A0 := nonneg hF
  have nn : ∀ G, 0 ≤ Skel.lsum (univ Big) fun b => Vg (record s x b) g k G (F' b) := fun G =>
    Skel.lsum_nonneg fun b _ => Vg_nonneg (hF' b).nn
  have h1 := U_le (s := s) (g := g) (k := k) (F := F)
    (X := fun G => Skel.lsum (univ Big) (fun b => Vg (record s x b) g k G (F' b)) + I (Probe s g x G) * A)
    (fun G => Rat.add_nonneg (nn G) (Rat.mul_nonneg (I_nonneg _) A0)) fun G hg r hr => by
      by_cases hb : Probe s g x G
      · have a := hF.le r; have b := nn G
        show F r ≤ _ + I (Probe s g x G) * A
        rw [I_pos hb, Rat.one_mul]
        exact Rat.le_trans a (Rat.le_trans (le_of_eq' (Rat.zero_add A).symm) (Rat.add_le_add_right.2 b))
      · show F r ≤ _ + I (Probe s g x G) * A
        rw [I_neg hb, Rat.zero_mul, Rat.add_zero]
        refine Rat.le_trans (hc r ((hr.free H.inv (own_none ho) hb).trans hx)) (Skel.lsum_le fun b _ => ?_)
        obtain ⟨l, _, e⟩ := record_eq s x b
        have y := rel_add H.inv hg hr (own_none ho) hb b
        have z := Keep.both (s := { s with ro := (x, b) :: s.ro }) (g := g) (s' := { s with ro := (x, b) :: s.ro, seen := l }) (g' := g)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl y.1 y.2
        rw [e]; exact Vg_ge' (hF' b).resp z.1 z.2
  rw [E_add, E_lsum] at h1
  exact Rat.le_trans h1 (Rat.add_le_add_left.2 (probe_A H x A0))
theorem Full_record (H : SB.Full cd h s g k c o) {x : Call K} (hx : look s.ro x = none) (b : Big) : SB.Full cd h (record s x b) g k (c + 1) o := by
  obtain ⟨l, hl, e⟩ := record_eq s x b
  rw [e]; exact full_ext H (Ext.addR H.inv hx b l hl) ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
theorem Full_more (H : SB.Full cd h s g k c o) {c' : Nat} (h1 : c ≤ c') : SB.Full cd h s g k c' o :=
  { H with bd := H.bd.mono h1 (Nat.le_refl _) (Nat.le_trans H.bd.oc h1) }
theorem Full_peek (H : SB.Full cd h s g k c o) (x : Call K) (b : Big) : SB.Full cd ((.ro x, .big b) :: h) s g k (c + 1) o :=
  H.same (List.append_nil _) H.inv H.calm rfl (Full_more H (Nat.le_succ c)).bd rfl rfl rfl H.keys
theorem Full_tell (H : SB.Full cd h s g k c o) (a : Nat) (v : Bytes) : SB.Full cd ((.tell a, .bytes v) :: h) s g k c o :=
  H.same (List.append_nil _) H.inv H.calm rfl H.bd rfl rfl rfl H.keys
theorem Full_fill (H : SB.Full cd h s g k c o) {l : List (Call K)} (hs : (fillL l s).Supp s') : SB.Full cd h s' g k c o := by
  induction l generalizing s with
  | nil => rw [supp_pure hs]; exact H
  | cons x l ih =>
    unfold fillL at hs
    cases e : own s x with
    | none => rw [e] at hs; exact ih H hs
    | some y =>
      rw [e] at hs
      obtain ⟨r, hr, hs⟩ := supp_bind hs
      exact ih (full_one H e hr) hs
theorem own_look (H : Inv s g) {G : Gv K} {r : RS K} (hr : Rel s g k G r) {x : Call K} {y} (ho : own s x = some y) :
    look r.1.ro x = look s.priv y := by
  obtain ⟨n, cc⟩ := y
  obtain ⟨v, rfl, e⟩ := own_some ho
  obtain ⟨a1, a2, a3, a4, _, _, a7, a8⟩ := owner_facts H e
  have := hr.sec n a1 a2 cc a4
  rw [a7 G] at this
  refine this.trans ?_
  cases hp : look s.priv (n, cc) with
  | some b => exact ent_priv hp
  | none => exact ent_none hp a3 a8
theorem Uv.U_one (H : Inv s g) (hF : ∀ r r', Same r r' → F r = F r') (h0 : ∀ r, 0 ≤ F r) {x : Call K} {y} (ho : own s x = some y) :
    U s g k (fun r => (lazy (univ Big) r.1.ro x).E fun u => F (setRo r u.2)) ≤
      (lazy (univ Big) s.priv y).E fun u => U { s with priv := u.2 } g k F := by
  cases hp : look s.priv y with
  | some b =>
    rw [E_lazy_some hp]
    exact U_mono fun G _ r hr => le_of_eq' (by rw [E_lazy_some ((own_look H hr ho).trans hp)]; rfl)
  | none =>
    rw [E_lazy_none hp]
    unfold U; rw [E_comm]
    refine U_le (fun G => E_nonneg _ fun b => Vg_nonneg h0) fun G hg r hr => ?_
    have hl := (own_look H hr ho).trans hp
    show (lazy (univ Big) r.1.ro x).E _ ≤ _
    rw [E_lazy_none hl]
    refine E_mono _ fun b => ?_
    obtain ⟨n, cc⟩ := y
    obtain ⟨v, rfl, e⟩ := own_some ho
    obtain ⟨a1, a2, _, a4, _, _, a7, a8⟩ := owner_facts H e
    have Ag : SB.Agree s g G { s with priv := ((n, cc), b) :: s.priv } g G := agree_of rfl (fun _ => rfl)
      (fun m _ _ => sval_congr rfl rfl G m) (fun x h => ent_privs h b) fun z => (z.elim a8 fun z => z hp).elim
    refine Vg_ge' (r := setRo r ((.key v cc, b) :: r.1.ro)) hF (Ag.good0 H rfl rfl hg rfl rfl fun _ h => h) ?_
    exact rel_key Ag H hg hr a1 a2 a4 rfl rfl rfl rfl rfl rfl rfl (ent_priv (look_self _ _ _)) (fun x h => ent_privs h b)
      (by rw [a7 G]; exact look_self _ _ _) (fun x h => look_ne (by rw [a7 G] at h; exact Ne.symm h) _ _) rfl
theorem U_fill (H : SB.Full cd h s g k c o) (hF : FnN A F) (l : List (Call K)) :
    U s g k (fun r => (lazyAll (l.filter fun x => (own s x).isSome) r.1.ro).E fun t => F (setRo r t)) ≤ (fillL l s).E fun s' => U s' g k F := by
  induction l generalizing s with
  | nil => simp only [List.filter_nil, lazyAll, fillL, E_pure]; exact Rat.le_refl
  | cons x l ih =>
    unfold fillL
    cases e : own s x with
    | none => rw [List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true)]; exact ih H
    | some y =>
      rw [List.filter_cons_of_pos (by rw [e]; rfl)]
      simp only [lazyAll, E_bind]
      refine Rat.le_trans (Uv.U_one (F := fun r => (lazyAll (l.filter fun x => (own s x).isSome) r.1.ro).E fun t => F (setRo r t)) H.inv
        (fun r r' z => lazyAll_congr _ z.ro fun u u' w => hF.resp _ _ (same_set z w)) (fun r => E_nonneg _ fun _ => hF.nn _) e)
        (E_mono_supp fun u hu => ?_)
      have := ih (full_one H e hu)
      rwa [own_priv] at this
theorem U_diff (H : SB.Full cd h s g k c o) {l : List (Call K)} {x : Call K} (hx : x ∈ l) (hu : ¬ Unread s x) :
    U s g k (fun r => if look r.1.ro x = look (ovl l s) x then 0 else 1) ≤ w256 + s.names.length * w384 := by
  have lk : look (ovl l s) x = ((own s x).bind (look s.priv)).or (look s.ro x) := by
    unfold ovl; rw [look_app, look_fm (fun c => (own s c).bind (look s.priv)), if_pos hx]
  refine Rat.le_trans (U_le (X := fun G => I (Probe s g x G)) (fun _ => I_nonneg _) fun G _ r hr => ?_) (probe_le H.inv H.calm x)
  show (if _ then (0 : Rat) else 1) ≤ I _
  by_cases hb : Probe s g x G
  · rw [I_pos hb]; split <;> decide
  · rw [if_pos ?_]; exact I_nonneg _
    rw [lk]
    cases e : own s x with
    | none => exact hr.free H.inv (own_none e) hb
    | some y =>
      rw [own_look H.inv hr e]
      cases hp : look s.priv y with
      | none => exact absurd ⟨y, e, hp⟩ hu
      | some b => show _ = (look s.priv y).or _; rw [hp]; rfl
theorem step_N {q : BQ K} {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (nt : ∀ a, q ≠ .tell a) (H : SB.Full cd h s g k c o) {F : BA K → RS K → Rat}
    (hF : ∀ a, FnN A (F a)) {X : BA K × RS K → Rat} (hc : c + q.isCall ≤ N) (ho : o + q.isOwn ≤ M) (hf : Fair cd h q)
    (ih : ∀ a s' g' k', SB.Full cd ((q, a) :: h) s' g' k' (c + q.isCall) (o + q.isOwn) → U s' g' k' (F a) ≤ X (a, (s', k')))
    (hX : ∀ y, 0 ≤ X y) :
    U s g k (fun r => (rstep cd nk cm r q).E fun y => F y.1 y.2) ≤ (istep cd nk cm (s, k) q).E X + SB.cost γ N M q * A := by
  have N0 := nonneg (hF (.bit true))
  by_cases h0 : A = 0
  · rw [h0, Rat.mul_zero, Rat.add_zero]
    exact Rat.le_trans (U_le_const Rat.le_refl fun r => E_le_const _ Rat.le_refl fun y _ => h0 ▸ (hF y.1).le y.2) (E_nonneg _ hX)
  · have h1 := SB.step_all (nk := nk) (cm := cm) (N := N) (M := M) hK hγ (F := fun a r => A⁻¹ * F a r) (X := fun y => A⁻¹ * X y) (B := 0)
      ⟨H, fun a => scale (hF a) h0, fun y => Rat.mul_nonneg (inv_nonneg' N0) (hX y), Rat.le_refl, hc, ho, hf, fun a s' g' k' H' => by
        rw [U_smul, Rat.add_zero]; exact Rat.mul_le_mul_of_nonneg_left (ih a s' g' k' H') (inv_nonneg' N0)⟩ fun a e => absurd e (nt a)
    unfold Goal at h1
    simp only [E_mul_left] at h1
    rw [U_smul, Rat.add_zero] at h1
    exact unscale N0 h0 h1

end E2E.S2.Bx
