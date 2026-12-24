import Model.TK.Rid
namespace E2E.TK
set_option linter.unusedSectionVars false
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L E2E.SK.G
variable {K : Kem1} [Tb K] {U : Setup} {named : Bool} {q : RCmd K} {s t : RWorld K}
def TabR (b : ISt K) (hd : Head) (name : Option Y) (rid : Y) : Prop := ∃ nl, Tab b (.rid hd name nl) rid
theorem rforged_mono (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (pr : RWorld K → Prop)
    (exc exc' : RWorld K → Key → Bytes → Prop)
    (h : ∀ T s k M, RInv U named T s → (∀ hd a b r, T hd a r → T hd b r → a = b) → exc' s k M → exc s k M)
    (A : RAdv K (Key × Bytes × Bytes)) : rplay U cap np named pr A (rforged exc) (boxGSys K cd nk cm true false) ≤
      rplay U cap np named pr A (rforged exc') (boxGSys K cd nk cm true false) := by
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  refine (Hr.via (I := fun s (σ : (boxGSys K cd nk cm true false).σ) => J U s σ.1 ∧ RInv U named (TabR σ.1) s) (fun s q σ ⟨a, b⟩ =>
    (step_hr cap E np s a q).mono fun r t ⟨x, y, z, _⟩ => ⟨z, (((b.wake q).step (fun P m rid e =>
      let ⟨_, u, _⟩ := a.2 P (wake_procs s q ▸ m) rid e; ⟨_, u⟩) x).mono fun _ _ _ ⟨nl, z⟩ => ⟨nl, y.tab _ _ z⟩)⟩) (A E) {} v
    ⟨⟨inv_init hv, fun _ h => nomatch h⟩, RInv.init⟩).E_le fun x t ⟨a, b⟩ => ?_
  dsimp only
  split
  · unfold rforged
    split
    · next c =>
      rw [if_pos ⟨c.1, fun c' => c.2 (h _ _ _ _ b (fun _ _ _ _ ⟨_, u⟩ ⟨_, w⟩ => by cases a.1.pinj _ _ _ u w; rfl) c')⟩]
      exact Rat.le_refl
    · simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  · exact Rat.le_refl
theorem same_draw {b : ISt K} (j : J U s b) (w : W U s) {rid i h h' P Q} (a : Holds s rid i h P) (c : Holds s rid i h' Q) :
    Q.p = P.p ∧ Q.nonce = P.nonce := by
  have mP := List.mem_of_getElem? a.1; have mQ := List.mem_of_getElem? c.1
  obtain ⟨ns, t1, n1⟩ := j.2 P mP rid a.2.2.1
  obtain ⟨ns', t2, n2⟩ := j.2 Q mQ rid c.2.2.1
  have e := j.1.pinj _ _ _ t2 t1
  injection e with e1 _ e3
  have ei : Q.i = P.i := c.2.2.2.trans a.2.2.2.symm
  refine ⟨by rw [(w.proc Q mQ).2.1, (w.proc P mP).2.1, e1, ei], ?_⟩
  rw [e1] at e3
  rw [← n1, ← n2, ei]
  exact List.map_inj_left.1 e3 _ (w.proc P mP).2.2
theorem borne {b : ISt K} (j : J U s b) (w : W U s) (g : HoldsGood U s) : Borne U s := fun hd rid o => by
  obtain ⟨i, hi, h0, P0, a1, a2, _, a4, a5, un⟩ := g hd rid o
  have H0 : Holds s rid i h0 P0 := ⟨a1, a2, a4, a5⟩
  refine ⟨i, hi, w.line fun h h' P Q x y => ?_⟩
  exact (un h P x.1 x.2.1 (same_draw j w H0 x).1 (same_draw j w H0 x).2).trans
    (un h' Q y.1 y.2.1 (same_draw j w H0 y).1 (same_draw j w H0 y).2).symm

structure WI (U : Setup) (named : Bool) (l : List Drawn) (s : RWorld K) (b : ISt K) : Prop where
  j : J U s b
  w : W U s
  own : ∀ P ∈ s.procs, ∃ per seed, Own b P per seed ∧ drawOf P per seed ∈ l
  uniq : ∀ (i j : Nat) (P Q : RProc K), s.procs[i]? = some P → s.procs[j]? = some Q → P.p = Q.p → P.nonce = Q.nonce → i = j
  r : RInv U named (fun _ _ _ => True) s
theorem WI.holds {l b} (I : WI U named l s b) : HoldsGood U s := fun hd rid o => by
  obtain ⟨i0, h0⟩ := List.exists_mem_of_ne_nil _ o.1
  have ok : HeadOk U hd := I.r.heads hd rid i0 (o.2.imp (fun ⟨r, th, a⟩ => ⟨r, th, a i0 h0⟩) fun a => a i0 h0)
  obtain ⟨i, hb⟩ : ∃ i, i ∈ bearers U hd := by
    unfold bearers; split
    · obtain ⟨j, hj, e⟩ := quorum_honest U ok.quorum; exact ⟨_, mem_hon hj e⟩
    · exact ⟨i0, h0⟩
  have hi := bearers_sub U hb
  have : ∃ h P, Holds s rid i h P ∧ P.hd = hd := by
    rcases o.2 with ⟨r, th, a⟩ | a
    · obtain ⟨h, P, x, y, _⟩ := I.w.tag _ _ _ _ _ (a i hi); exact ⟨h, P, x, y⟩
    · obtain ⟨h, P, x, y, _⟩ := I.w.fl _ _ _ (a i hi); exact ⟨h, P, x, y⟩
  obtain ⟨h, P, x, y⟩ := this
  exact ⟨i, hb, h, P, x.1, x.2.1, y, x.2.2.1, x.2.2.2, fun h' Q a _ b c => I.uniq _ _ _ _ a x.1 b c⟩
theorem own_eq {b : ISt K} (h : Inv b) {P Q : RProc K} {per seed per' seed'} (a : Own b P per seed) (c : Own b Q per' seed')
    (n : P.nonce = Q.nonce) : drawOf P per seed = drawOf Q per' seed' := by
  obtain ⟨e, x⟩ := a; obtain ⟨e', y⟩ := c
  have z := h.inj _ _ _ _ _ _ _ x (n ▸ y)
  injection z with z1 z2
  injection z1 with z1
  injection z2 with y1 y2 y3 y4
  unfold drawOf; rw [y2, z1, y1, y3, y4]

section
variable {cd : Codec} {nk cm : Nat} {kem real : Bool}
local notation "ST" => Sys.step (boxGSys K cd nk cm kem real)
attribute [local irreducible] rctrl in
theorem via_hr (cap : Caps) (E : Env) (np : Nat) {α : Type} (T : Prog (RCmd K) (RAns K) α) {l : List Drawn} (hT : Once l T)
    (s : RWorld K) (σ : (boxGSys K cd nk cm kem real).σ) (I : WI U named l s σ.1) :
    Hr ST (fun r _ => HoldsGood U r.2) (T.via (rctrl U cap E np named) s) σ := by
  induction T generalizing l s σ with
  | ret x => exact I.holds
  | coin d k ih => exact fun x => ih x (hT x) s σ I
  | ask q k ih =>
    refine (step_hr cap E np s I.j q).bind fun r u ⟨ef, af, j, ow⟩ => ?_
    have wp := wake_procs s q
    have old : ∀ {i P X}, (s.wake q).procs[i]? = some P → L.Fix P X → ∃ per seed, Own u.1 X per seed ∧ drawOf X per seed ∈ l :=
      fun {i P X} a f => by
        obtain ⟨per, seed, o, d⟩ := I.own P (List.mem_of_getElem? (wp ▸ a))
        have := o.aft af
        obtain ⟨f1, f2, _, _, f5⟩ := f
        exact ⟨per, seed, by unfold TK.Own at *; rw [f1, f2, f5]; exact this, by unfold drawOf at *; rw [f1, f2]; exact d⟩
    have fresh : ∀ {i P X Z per seed}, (s.wake q).procs[i]? = some P → L.Fix P X → q = .task Z.p Z.hd Z.name per seed →
        r.2.procs = (s.wake q).procs ++ [Z] → X.nonce ≠ Z.nonce := fun {i P X Z per seed} a f e b n => by
      obtain ⟨per', seed', o, d⟩ := old a f
      rw [own_eq af.inv o (ow Z _ _ _ per seed e (wp ▸ b)) n] at d
      exact hT.2.1 _ (by rw [e]; rfl) d
    refine ih r.1 (hT.2.2 r.1) r.2 u ⟨j, (I.w.wake q).step ef, fun X m => ?_, fun i i' X Z a b c n => ?_,
      (I.r.wake q).step (fun _ _ _ _ => trivial) ef⟩
    · obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 m
      rcases eff_at ef hT.1 a with ⟨P, x, f⟩ | ⟨per, seed, e, x, _⟩
      · obtain ⟨per, seed, o, d⟩ := old x f
        exact ⟨per, seed, o, List.mem_append_right _ d⟩
      · exact ⟨per, seed, ow X _ _ _ per seed e (wp ▸ x), List.mem_append_left _ (by rw [e]; exact List.mem_cons_self)⟩
    · rcases eff_at ef hT.1 a with ⟨P, x, f⟩ | ⟨_, _, e, x, y⟩ <;> rcases eff_at ef hT.1 b with ⟨Q, x', f'⟩ | ⟨_, _, e', x', y'⟩
      · exact I.uniq _ _ P Q (wp ▸ x) (wp ▸ x') (f.1.symm.trans (c.trans f'.1)) (f.2.2.2.2.symm.trans (n.trans f'.2.2.2.2))
      · exact absurd n (fresh x f e' x')
      · exact absurd n.symm (fresh x' f' e x)
      · exact y.trans y'.symm
end

theorem noHit_le (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (hA : NoHit A) :
    rplay U cap np named (fun _ => True) A fin (boxGSys K cd nk cm true false) ≤
      rplay U cap np named (HoldsGood U) A fin (boxGSys K cd nk cm true false) := by
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  exact (via_hr cap E np (A E) (hA E) {} v ⟨⟨inv_init hv, fun _ m => nomatch m⟩, W.init, fun _ m => (nomatch m),
    fun _ _ _ _ m => (nomatch m), RInv.init⟩).E_le fun x t w => prem_le _ _ (fun _ => w) _

end E2E.TK
