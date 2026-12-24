import Frm.MacSumServe
import Frm.GatHid
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt K Pb L X M U O A C σ : Type} [CommRing K] [Mod K O] {D : Dist U} {d : Dist O} {V : Cover K U M D d}
  {γ : GReq Pt L X O → Nat} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop}

def cval (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (x : GReq Pt L X O) (v : Nat → X) (u : U) : O :=
  x.r.fn v + V.mul (V.cov u (γ x)) (errs K x v)
def LogOk (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (c : Cache Pb X) (gl : GL Pt L X O) : Prop :=
  ∀ i x, (i, x) ∈ gl → B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B ∧ ∀ g ∈ x.r.G, (c g).isSome
def Shown (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (B : BoxPar Pt X O) (c : Cache Pb X) (gl : GL Pt L X O) (w : U → Rat)
    (g : Nat) : Option O → Prop
  | none => ∀ e δ u, w (V.sh g e δ u) = w u
  | some y => ∃ x, AllAsked B.cor (trLog V γ gl) (tr V γ x true) ∧ x.gate = true ∧ γ x = g ∧
      ∀ u, w u ≠ 0 → cval V γ x (c.val B.x0) u = y
theorem tr_inj {x y : GReq Pt L X O} {a b} (h : tr V γ x a = tr V γ y b) : x = y ∧ a = b :=
  Prod.mk.inj (congrArg (fun z => z.r.lab) h)
theorem up_asked {gl : GL Pt L X O} {x b} (h : AllAsked B.cor (trLog V γ gl) (tr V γ x b)) : AllAsked B.cor gl x := by
  have m : ∀ j, (j, tr V γ x b) ∈ trLog V γ gl → (j, x) ∈ gl := fun j hj => by
    obtain ⟨y, _, e, k, _⟩ := mem_trLog hj; rw [(tr_inj e).1]; exact k
  exact ⟨h.1.imp m, fun j a o => m j (h.2 j a o)⟩
theorem Shown.mono (hR : Reads B) {c c' : Cache Pb X} {gl gl' : GL Pt L X O} {w} (ok : LogOk B Q' c gl) (e : Ext c c')
    (s : ∀ y ∈ trLog V γ gl, y ∈ trLog V γ gl') {g} : ∀ {o}, Shown V γ B c gl w g o → Shown V γ B c' gl' w g o
  | none, h => h
  | some _, ⟨x, a, b1, b2, b3⟩ => by
    obtain ⟨j, hj⟩ := (up_asked a).1
    obtain ⟨-, -, -, o, cg⟩ := ok j x hj
    have ev : ∀ g ∈ x.r.G, c'.val B.x0 g = c.val B.x0 g := fun g m => e.val _ (cg g m)
    refine ⟨x, ⟨a.1.imp fun _ => s _, fun j m n => s _ (a.2 j m n)⟩, b1, b2, fun u hu => ?_⟩
    rw [← b3 u hu, cval, cval, hR _ _ o.1 _ _ ev, errs, errs, List.map_congr_left fun k m => by rw [hR _ _ (o.2 k m) _ _ ev]]
theorem LogOk.mono {c c' : Cache Pb X} {gl : GL Pt L X O} (ok : LogOk B Q' c gl) (e : Ext c c') : LogOk B Q' c' gl :=
  fun i x m => let ⟨a, b, f, o, g⟩ := ok i x m; ⟨a, b, f, o, fun k hk => e.some (g k hk)⟩
theorem one_open (hC : Covered V γ Q') {c : Cache Pb X} {gl : GL Pt L X O} (ok : LogOk B Q' c gl) {x y}
    (a : AllAsked B.cor (trLog V γ gl) (tr V γ x true)) (b : AllAsked B.cor (trLog V γ gl) (tr V γ y true))
    (gx : x.gate = true) (gy : y.gate = true) (e : γ y = γ x) : y = x := by
  obtain ⟨j, hj⟩ := a.1
  obtain ⟨i, hi⟩ := (up_asked b).1
  obtain ⟨x', _, e1, m, f⟩ := mem_trLog hj
  obtain ⟨rfl, rfl⟩ := tr_inj e1
  obtain ⟨o, w, q, -⟩ := ok j x m
  have hw := (hC x q gx).2.2 y (ok i y hi).2.2.1 gy e
  obtain ⟨y', _, e2, -, f'⟩ := mem_trLog (b.2 j (show j ∈ y.r.W from hw ▸ w) o)
  obtain ⟨rfl, rfl⟩ := tr_inj e2
  exact Option.some.inj ((e ▸ f' rfl gy).symm.trans (f rfl gx))
theorem lift_fst (u : U) (c : Cache Pb X) (x0 : X) :
    (fun g => ((lift (fun u g x => (x, V.cov u g)) u c).val (x0, V.m0) g).1) = c.val x0 := funext fun g => by
  simp only [Cache.val, lift]; cases c g <;> rfl
theorem lift_snd (u : U) {c : Cache Pb X} (x0 : X) {g} (h : (c g).isSome) :
    ((lift (fun u g x => (x, V.cov u g)) u c).val (x0, V.m0) g).2 = V.cov u g := by
  simp only [Cache.val, lift]; cases e : c g with
  | none => rw [e] at h; cases h
  | some _ => rfl

noncomputable def gtH (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (s : Pt → Nat → Option (GReq Pt L X O)) (q : GH Pt L X O) :
    Prog (GH Pt (GReq Pt L X O × Bool) (X × M) O) (BB Pb O) (BB Pb O × (Pt → Nat → Option (GReq Pt L X O))) := (gater V γ B Q').hon s q
noncomputable def cvS (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (cor : Pt → Bool) (A C : Type) (s : Nat → Option O)
    (q : CA Pt L X M O A) : Prog (JA Pt L X O A) (JC Pt L X O C) (CC Pt L X M O C × (Nat → Option O)) := (covSim V γ cor A C).step s q
abbrev em (V : Cover K U M D d) : U → Nat → X → X × M := fun u g x => (x, V.cov u g)
abbrev bc (V : Cover K U M D d) (B : BoxPar Pt X O) : BoxPar Pt (X × M) O := ⟨B.cor, fun _ => False, fun _ _ => True, (B.x0, V.m0)⟩
abbrev LL (Pt L X O : Type) := GReq Pt L X O × Bool
abbrev CR (Pt Pb L X M U O σ : Type) := (Pt → Nat → Option (GReq Pt L X O)) ×
  ((BSt Pt Pb (LL Pt L X O) (X × M) O × GL Pt (LL Pt L X O) (X × M) O) × (U × σ))
abbrev CI (Pt Pb L X O σ : Type) := (Nat → Option O) × ((BSt Pt Pb L X O × GL Pt L X O) × σ)
noncomputable def mkC (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (u : U) (p : Cache Pb X × GL Pt L X O × σ) : CR Pt Pb L X M U O σ :=
  (firstUse γ p.2.1, ((⟨lift (em V) u p.1, [], []⟩, trLog V γ p.2.1), (u, p.2.2)))
def RelC (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (p : Cache Pb X × GL Pt L X O × σ) (t : CI Pt Pb L X O σ) (w : U → Rat) : Prop :=
  t.2 = ((⟨p.1, [], []⟩, p.2.1), p.2.2) ∧ LogOk B Q' p.1 p.2.1 ∧ ∀ g, Shown V γ B p.1 p.2.1 w g (t.1 g)
def gtN : (Pt → Nat → Option (GReq Pt L X O)) → Empty →
    Prog (GH Pt (LL Pt L X O) (X × M) O) (BB Pb O) (Empty × (Pt → Nat → Option (GReq Pt L X O))) := fun _ q => q.elim
variable {Q₂ : LReq Pt L X M O → Prop} (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem cov_hon (hQ : ∀ W, ¬ B.Q W) (hR : Reads B) (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b)) (p) (t : CI Pt Pb L X O σ) (w) (q : GH Pt L X O)
    (h : RelC V γ B Q' p t w) (f : BB Pb O × CR Pt Pb L X M U O σ → Rat) (f' : BB Pb O × CI Pt Pb L X O σ → Rat)
    (hf : ∀ a p' t' w', RelC V γ B Q' p' t' w' → D.E (fun u => w' u * f (a, mkC V γ u p')) ≤ D.E w' * f' (a, t')) :
    D.E (fun u => w u * (wrap (gtH V γ B Q') (wrap (gxH (bc V B) Q₂) (mH st (em V))) (mkC V γ u p) q).E f) ≤
      D.E w * ((wrap (gxH B Q') st t.2 q).map fun r => (r.1, (t.1, r.2))).E f' := by
  obtain ⟨c, gl, s⟩ := p
  obtain ⟨sw, t⟩ := t
  obtain ⟨e, ok, hs⟩ := h
  simp only at e ok hs; subst e
  have same := fun a => hf a (c, gl, s) (sw, ((⟨c, [], []⟩, gl), s)) w ⟨rfl, ok, hs⟩
  simp only [mkC] at same ⊢
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [E_map, E_wrap, gtH, gater, E_run_map, E_call, E_wrap, gxH_l, bxH_info, E_read1_lift]
    rw [pull, ← E_mul_left]
    exact (always_read1 c i g).mono_run _ _ fun r x =>
      hf _ (r.1.2, gl, r.2) _ w ⟨rfl, ok.mono x, fun g => (hs g).mono hR ok x fun _ h => h⟩
  · simp only [E_map, E_wrap, gtH, gater, gxH_l, bxH_opn, hQ, false_and, and_false, if_false, E_run_map, E_ret]; exact same _
  · simp only [E_map, E_wrap, gtH, gater, gxH_l, bxH_get, List.not_mem_nil, if_false, E_run_map, E_ret]; exact same _
  · simp only [E_map, E_wrap, gtH, gater, gxH_r]
    by_cases o : B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B
    · have o2 : ∀ b, (bc V B).cor i = false ∧ i ∈ (tr V γ x b).r.W ∧ Q₂ (tr V γ x b) ∧ (tr V γ x b).Ok (bc V B) := fun b =>
        ⟨o.1, o.2.1, h2 x b o.2.2.1 o.2.2.2, trivial, fun _ _ => trivial⟩
      simp only [if_pos o, E_run_map, E_call, E_wrap, gxH_r, if_pos (o2 _)]
      simp only [show ∀ b, (tr V γ x b).r.G = x.r.G from fun _ => rfl, E_readAll_lift]
      rw [pull, ← E_mul_left]
      refine (Mac.Vs.always_all i x.r.G c).mono_run _ _ fun ⟨⟨b, c'⟩, s'⟩ ⟨x1, x2⟩ => ?_
      cases b with
      | false => exact hf _ (c', gl, s') _ w ⟨rfl, ok.mono x1, fun g => (hs g).mono hR ok x1 fun _ h => h⟩
      | true =>
        simp only [if_true, ← first_cons]
        exact hf _ (c', (i, x) :: gl, s') _ w ⟨rfl, fun j y m => (List.mem_cons.1 m).elim
          (fun e => by cases e; exact ⟨o.1, o.2.1, o.2.2.1, o.2.2.2, x2 rfl⟩) (ok.mono x1 j y),
          fun g => Shown.mono (gl' := (i, x) :: gl) hR ok x1 (fun _ h => List.mem_cons_of_mem _ h) (hs g)⟩
    · simp only [if_neg o, E_ret]; exact same _

theorem cov_adv (hd : Flat K d) (hC : Covered V γ Q') (p) (t : CI Pt Pb L X O σ) (w) (q : CA Pt L X M O A)
    (h : RelC V γ B Q' p t w) (f : CC Pt L X M O C × CR Pt Pb L X M U O σ → Rat) (f' : CC Pt L X M O C × CI Pt Pb L X O σ → Rat)
    (hf : ∀ a p' t' w', RelC V γ B Q' p' t' w' → D.E (fun u => w' u * f (a, mkC V γ u p')) ≤ D.E w' * f' (a, t')) :
    D.E (fun u => w u * (onAdv gtN (wrap (gxH (bc V B) Q₂) (mH st (em V))) (onAdv (gxN (bc V B) Q₂) (mH st (em V)) (mA ad))
      (mkC V γ u p) q).E f) ≤ D.E w * (wrap (cvS V γ B.cor A C) (onAdv (gxN B Q') st ad) t q).E f' := by
  obtain ⟨c, gl, s⟩ := p
  obtain ⟨sw, t⟩ := t
  obtain ⟨e, ok, hs⟩ := h
  simp only at e ok hs; subst e
  have same := fun a => hf a (c, gl, s) (sw, ((⟨c, [], []⟩, gl), s)) w ⟨rfl, ok, hs⟩
  simp only [mkC] at same ⊢
  have RA : ∀ (z : CR Pt Pb L X M U O σ) n G, (onAdv gtN (wrap (gxH (bc V B) Q₂) (mH st (em V)))
      (onAdv (gxN (bc V B) Q₂) (mH st (em V)) (mA ad)) z (.inr (.inl n))).E G =
      ((gxN (bc V B) Q₂ z.2.1 n).run (mH st (em V)) z.2.2).E fun r => G (.inr (.inl r.1.1), (z.1, (r.1.2, r.2))) := fun z n G => by
    simp only [onAdv, wrap, E_map]
  have gl_ : ∀ G, ((gLog (A := A) (C := C)).run (onAdv (gxN B Q') st ad) ((⟨c, [], []⟩, gl), s)).E G =
      G (gl, ((⟨c, [], []⟩, gl), s)) := fun G => by simp only [gLog, E_ask, onAdv, wrap, gxN_log, E_map, E_ret]
  rcases q with e | ((_ | ⟨i, r⟩) | _ | y) | a
  · exact e.elim
  · simp only [RA, E_wrap, cvS, covSim, gxN_l, bxN_log, E_run_map, E_ret]; exact same _
  · have n : ∀ c' : Cache Pb (X × M), ¬ (BSt.Asked (⟨c', [], []⟩ : BSt Pt Pb _ _ O) i r ∧
        ∀ j ∈ r.W, (bc V B).cor j = false → BSt.Asked (⟨c', [], []⟩ : BSt Pt Pb _ _ O) j r) := fun _ ⟨⟨_, m⟩, _⟩ => by cases m
    simp only [RA, E_wrap, cvS, covSim, gxN_l, bxN_allow, if_neg (n _), E_run_map, E_ret]; exact same _
  · simp only [RA, E_wrap, cvS, covSim, gxN_log, E_run_map, E_ret, gl_]; exact same _
  · simp only [RA, E_wrap, cvS, covSim, gxN_look, E_run_bind, E_ret, gl_]
    by_cases a : AllAsked B.cor (trLog V γ gl) y
    · obtain ⟨j, hj⟩ := a.1
      obtain ⟨x, b, rfl, m, -⟩ := mem_trLog hj
      have a2 : ∀ v, AllAsked (bc V B).cor (trLog V γ gl) (tr V γ x b) ∧ ((tr V γ x b).gate = true → Holds (tr V γ x b).chk v) :=
        fun _ => ⟨a, fun z => by cases z⟩
      obtain ⟨-, -, q, -, cg⟩ := ok j x m
      simp only [if_pos a, if_pos (a2 _)]
      cases b with
      | false => simp only [tr, Bool.false_eq_true, if_false, E_ret]; exact same _
      | true =>
        simp only [tr, if_true, E_ask, onAdv, wrap, gxN_look, E_map, E_ret, lift_fst]
        by_cases g : x.gate = true
        · obtain ⟨c1, c2, -⟩ := hC x q g
          simp only [g, if_true, lift_snd _ _ (cg _ c1), up_asked a, true_and, true_imp_iff]
          by_cases hh : Holds x.chk (c.val B.x0)
          · simp only [if_pos hh, V.zero _ _ ((holds_iff x _).1 hh), madd_zero (K := K), E_ret]; exact same _
          · have ne : ∃ y ∈ errs K x (c.val B.x0), y ≠ 0 :=
              Classical.byContradiction fun z => hh ((holds_iff (K := K) x _).2 fun y m => Classical.byContradiction fun n => z ⟨y, m, n⟩)
            have sg := hs (γ x)
            simp only [if_neg hh]
            cases z : sw (γ x) with
            | some y =>
              rw [z] at sg; obtain ⟨x', a', g', e', v'⟩ := sg
              obtain rfl := one_open hC ok a a' g g' e'
              simp only [E_ret]
              refine Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_)) (same _)
              by_cases hw : w u = 0
              · simp only [hw, Rat.zero_mul]
              · rw [← v' u hw]; rfl
            | none =>
              rw [z] at sg
              simp only [E_coin, E_ret]
              have hv : ∀ δ u, cval V γ x (c.val B.x0) (V.sh (γ x) (errs K x (c.val B.x0)) δ u) = cval V γ x (c.val B.x0) u + δ :=
                fun δ u => by rw [cval, V.own _ _ _ _ (c2 _) ne, ← Mod.add_assoc (K := K)]; rfl
              refine fresh_step hd w (cval V γ x (c.val B.x0)) _ (V.pres _ _) (sg _) hv
                (fun u y => f (.inr (.inl (.inr (.val (some y)))), (firstUse γ gl, ((⟨lift (em V) u c, [], []⟩, trLog V γ gl), (u, s)))))
                _ fun y => hf _ (c, gl, s) _ _ ⟨rfl, ok, fun k => ?_⟩
              by_cases ek : k = γ x
              · subst ek; simp only [put_self]
                exact ⟨x, a, g, rfl, fun u hu => Classical.byContradiction fun n => hu (by
                  show w u * _ = 0
                  rw [Ad.pmf_zero fun s => n (supp_pure s).symm, Rat.mul_zero])⟩
              · simp only [put_ne _ _ ek]
                have sk := hs k
                cases z' : sw k with
                | none =>
                  rw [z'] at sk
                  exact fun e δ u => by simp only [sk e δ u, cval, V.keep k e δ u _ (Ne.symm ek)]
                | some y' =>
                  rw [z'] at sk; obtain ⟨x', p1, p2, p3, p4⟩ := sk
                  exact ⟨x', p1, p2, p3, fun u hu => p4 u fun n => hu (by show w u * _ = 0; rw [n, Rat.zero_mul])⟩
        · simp only [g, Bool.false_eq_true, if_false, up_asked a, false_imp_iff, and_self, if_true, E_ret]; exact same _
    · have a2 : ∀ v, ¬ (AllAsked (bc V B).cor (trLog V γ gl) y ∧ (y.gate = true → Holds y.chk v)) := fun _ z => a z.1
      simp only [if_neg a, if_neg (a2 _), E_ret]; exact same _
  · simp only [E_wrap, cvS, covSim, E_run_map, E_onAdvR, E_call]
    simp only [onAdv, mA, E_map]
    rw [pull, ← E_mul_left]
    exact E_mono _ fun r => hf _ (c, gl, r.2) _ w ⟨rfl, ok, hs⟩
theorem cov_init (hD : D.mass = 1) (ini : Dist σ) (f : CR Pt Pb L X M U O σ → Rat) (f' : CI Pt Pb L X O σ → Rat)
    (h : ∀ p t w, RelC V γ B Q' p t w → D.E (fun u => w u * f (mkC V γ u p)) ≤ D.E w * f' t) :
    (((D.bind fun u => ini.map fun s => (u, s)).map fun s => (((⟨fun _ => none, [], []⟩ : BSt Pt Pb (LL Pt L X O) (X × M) O),
      ([] : GL Pt (LL Pt L X O) (X × M) O)), s)).map fun s => (((fun _ _ => none) : Pt → Nat → Option (GReq Pt L X O)), s)).E f ≤
    ((ini.map fun s => (((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), ([] : GL Pt L X O)), s)).map
      fun s => (((fun _ => none) : Nat → Option O), s)).E f' := by
  simp only [E_map, E_bind]
  rw [E_comm]
  refine E_mono _ fun s => ?_
  have := h (fun _ => none, [], s) (fun _ => none, ((⟨fun _ => none, [], []⟩, []), s)) (fun _ => 1)
    ⟨rfl, fun _ _ m => (by cases m), fun _ _ _ _ => rfl⟩
  rw [show D.E (fun _ => 1) = 1 from hD] at this
  simp only [Rat.one_mul] at this; exact this

/-- **A conditional release from plain sums.** Below, each record carries a hidden mask, and Q₂ admits the value plus mask times errors. -/
theorem cover_realizes (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (hD : D.mass = 1) (hd : Flat K d) (hQ : ∀ W, ¬ B.Q W) (hR : Reads B) (hC : Covered V γ Q') {Q₂ : LReq Pt L X M O → Prop}
    (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b)) (S : Src Pt Pb X A C) :
    Realizes 0 ((gater V γ B Q').on ((qbox B.cor (B.x0, V.m0) Q₂).on (covered V S))) (covSim V γ B.cor A C) ((gbox B Q').on S) :=
  le_hidden D (mkC (σ := S.σ) V γ) (RelC V γ B Q') (fun f f' h => cov_init hD S.init f f' h)
    (fun p t w q h f f' hf => cov_hon S.hon hQ hR h2 p t w q h f f' hf)
    fun p t w q h f f' hf => by
      have e1 : ((gater V γ B Q').on ((qbox B.cor (B.x0, V.m0) Q₂).on (covered V S))).adv = onAdv gtN
          (wrap (gxH (bc V B) Q₂) (mH S.hon (em V))) (onAdv (gxN (bc V B) Q₂) (mH S.hon (em V)) (mA S.adv)) := by
        refine (on_adv _ _).trans ?_
        rw [on_adv]; rfl
      have e2 := on_adv (gbox (Pb := Pb) B Q') S
      show D.E (fun u => w u * (((gater V γ B Q').on ((qbox B.cor (B.x0, V.m0) Q₂).on (covered V S))).adv (mkC V γ u p) q).E f) ≤
        D.E w * (wrap (cvS V γ B.cor A C) ((gbox B Q').on S).adv t q).E f'
      rw [e1, e2]
      exact cov_adv S.hon S.adv hd hC p t w q h f f' hf

end Frm.Sum
