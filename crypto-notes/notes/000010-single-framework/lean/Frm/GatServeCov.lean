import Frm.GatServe
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Arr
variable {Pt R K Pb L X M U O A C σ : Type} [CommRing K] [Mod K O] {D : Dist U} {d : Dist O} (V : Cover K U M D d)
  (γ : GReq Pt L X O → Nat) {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} {Q₂ : LReq Pt L X M O → Prop}

/-- The coordinator asks for the sum below: the value plus mask times gaps. -/
def lower (A C : Type) : Simu (GReq Pt L X O ⊕ A) (O ⊕ C) (Empty ⊕ (LReq Pt L X M O ⊕ A)) (Empty ⊕ (O ⊕ C)) :=
  ⟨Unit, (), fun _ q => (inR (call (match q with | .inl x => .inl (tr V γ x true) | .inr a => .inr a))).map fun c => (c, ())⟩
variable {V γ}
theorem first_mem {i g y} : ∀ {l : GL Pt L X O}, firstUse γ l i g = some y → (i, y) ∈ l ∧ y.gate = true ∧ γ y = g
  | [], h => nomatch h
  | e :: l, h => by
    simp only [firstUse, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact (first_mem h).imp_left (List.mem_cons_of_mem _)
    · split at h
      · next k => cases h; exact ⟨k.1 ▸ List.mem_cons_self .., k.2⟩
      · cases h
theorem sole_live {i x} : ∀ {l : GL Pt L X O}, Sole γ l x → (i, x) ∈ l → (i, tr V γ x true) ∈ trLog V γ l
  | e :: l, s, m => by
    have s' : Sole γ l x := fun g y w => s g y (List.mem_cons_of_mem _ w)
    rcases List.mem_cons.1 m with rfl | m
    · rw [trLog, decide_eq_true (show Live γ (firstUse γ l i) x from fun g y h =>
        s' g (i, y) (first_mem h).1 (first_mem h).2.1 (first_mem h).2.2)]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (sole_live s' m)
theorem tr_true (u : U) (c : Cache Pb X) {x : GReq Pt L X O} (h : x.gate = true → Holds x.chk (c.val B.x0)) :
    (tr V γ x true).r.fn ((lift (em V) u c).val (B.x0, V.m0)) = x.r.fn (c.val B.x0) := by
  simp only [tr, if_true, lift_fst]
  split
  · next g =>
    rw [V.zero _ _ fun y m => ?_, madd_zero]
    obtain ⟨z, w, rfl⟩ := List.mem_map.1 m
    rw [h g z w]; exact add_neg _
  · rfl

abbrev RV (Pt Pb L X M U O σ : Type) := Unit × ((Pt → Nat → Option (GReq Pt L X O)) × FS Pt Pb (LL Pt L X O) (X × M) O (U × σ))
def Cov (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (s : FS Pt Pb L X O σ) (t : RV Pt Pb L X M U O σ) : Prop :=
  ∃ c gl done z u done', s = (((⟨c, [], []⟩, gl), done), z) ∧
    t = ((), firstUse γ gl, ((⟨lift (em V) u c, [], []⟩, trLog V γ gl), done'), (u, z)) ∧ ∀ x, tr V γ x true ∈ done' → x ∈ done
variable (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem cov_serve_hon (hQ : ∀ W, ¬ B.Q W) (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b)) (s : FS Pt Pb L X O σ)
    (t : RV Pt Pb L X M U O σ) (q) (h : Cov V γ s t) (f : _ × FS Pt Pb L X O σ → Rat) (f' : _ × RV Pt Pb L X M U O σ → Rat)
    (hf : ∀ a s t, Cov V γ s t → f (a, s) ≤ f' (a, t)) :
    (wrap (fsH B Q') st s q).E f ≤
      ((wrap (gtH V γ B Q') (wrap (fsH (bc V B) Q₂) (mH st (em V))) t.2 q).map fun r => (r.1, (t.1, r.2))).E f' := by
  have h' := h
  obtain ⟨c, gl, done, z, u, done', rfl, rfl, k⟩ := h
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [E_map, E_wrap, fsH, gtH, gater, E_run_map, E_call, gxH_l, bxH_info, E_read1_lift]
    exact E_mono _ fun r => hf _ _ _ ⟨_, _, _, _, _, _, rfl, rfl, k⟩
  · simp only [E_map, E_wrap, fsH, gtH, gater, gxH_l, bxH_opn, hQ, false_and, and_false, if_false, E_run_map, E_ret]; exact hf _ _ _ h'
  · simp only [E_map, E_wrap, fsH, gtH, gater, gxH_l, bxH_get, List.not_mem_nil, if_false, E_run_map, E_ret]; exact hf _ _ _ h'
  · simp only [E_map, E_wrap, fsH, gtH, gater, gxH_r, E_run_map]
    by_cases o : B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B
    · have o2 : ∀ b, (bc V B).cor i = false ∧ i ∈ (tr V γ x b).r.W ∧ Q₂ (tr V γ x b) ∧ (tr V γ x b).Ok (bc V B) := fun b =>
        ⟨o.1, o.2.1, h2 x b o.2.2.1 o.2.2.2, trivial, fun _ _ => trivial⟩
      simp only [if_pos o, E_run_map, E_call, E_wrap, fsH, gxH_r, if_pos (o2 _)]
      simp only [show ∀ b, (tr V γ x b).r.G = x.r.G from fun _ => rfl, E_readAll_lift]
      refine E_mono _ fun ⟨⟨b, c'⟩, s'⟩ => ?_
      cases b with
      | false => exact hf _ _ _ ⟨c', gl, _, _, _, _, rfl, rfl, k⟩
      | true =>
        simp only [if_true, ← first_cons]
        exact hf _ _ _ ⟨c', (i, x) :: gl, _, _, _, _, rfl, rfl, k⟩
    · simp only [if_neg o, E_ret]; exact hf _ _ _ h'
theorem cov_serve_adv (γ') (s : FS Pt Pb L X O σ) (t : RV Pt Pb L X M U O σ) (q) (h : Cov V γ s t)
    (f : _ × FS Pt Pb L X O σ → Rat) (f' : _ × RV Pt Pb L X M U O σ → Rat)
    (hf : ∀ a s t, Cov V γ s t → f (a, s) ≤ f' (a, t)) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (fsN B Q' γ) st ad s q).E f ≤ (wrap (lower V γ A C).step (onAdv gtN (wrap (fsH (bc V B) Q₂) (mH st (em V)))
      (onAdv (fsN (bc V B) Q₂ γ') (mH st (em V)) (mA ad))) t q).E f' := by
  obtain ⟨c, gl, done, z, u, done', rfl, rfl, k⟩ := h
  refine Rat.le_trans ?_ (le_of_eq' ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_onAdvR _ _ _ _ _ _ _).trans
    (E_call _ _ _ _)))).symm)
  cases q with
  | inr a => simp only [onAdv, mA, E_map]; exact E_mono _ fun r => hf _ _ _ ⟨_, _, _, _, _, _, rfl, rfl, k⟩
  | inl x =>
    simp only [onAdv, E_map, E_wrap, fsN_eq]
    split
    · next ok =>
      rw [if_pos ⟨fun m => ok.1 (k x m), ⟨ok.2.1.1.imp fun _ => sole_live ok.2.2.2, fun j a b => sole_live ok.2.2.2 (ok.2.1.2 j a b)⟩,
        nofun, nofun⟩, E_ret, E_ret, tr_true u c ok.2.2.1]
      exact hf _ _ _ ⟨_, _, _, _, _, _, rfl, rfl, fun y m => (List.mem_cons.1 m).elim (fun e => (tr_inj e).1 ▸ List.mem_cons_self ..)
        fun m => List.mem_cons_of_mem _ (k y m)⟩
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
omit [CommRing K] [Mod K O] in
theorem covInit (ini : Dist σ) (f : RV Pt Pb L X M U O σ → Rat) :
    ((((D.bind fun u => ini.map fun s => (u, s)).map fun s => ((((⟨fun _ => none, [], []⟩, []), []), s) :
      FS Pt Pb (LL Pt L X O) (X × M) O (U × σ))).map fun s => (((fun _ _ => none) : Pt → Nat → Option (GReq Pt L X O)), s)).map
      fun s => ((), s)).E f = D.E fun u => ini.E fun s => f ((), fun _ _ => none, ((⟨fun _ => none, [], []⟩, []), []), (u, s)) := by
  simp only [E_map, E_bind]
/-- **Masks release a value whose claims hold.** The first conditional request on a record of masks opens to its value. -/
theorem gater_serves (hD : D.mass = 1) (hQ : ∀ W, ¬ B.Q W) (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b)) (γ') (Z : Src Pt Pb X A C) :
    Realizes 0 ((fairSum B Q' γ).on Z) (lower V γ A C) ((gater V γ B Q').on ((fairSum (bc V B) Q₂ γ').on (covered V Z))) :=
  Le.of_sim (Cov (σ := Z.σ) V γ)
    (fun f f' hf _ => Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans
      (le_E hD fun u => E_mono _ fun s => hf _ _ ⟨_, [], [], s, u, [], rfl, rfl, nofun⟩) (le_of_eq' (covInit Z.init f').symm)))
    (fun s t q h f f' hf _ => cov_serve_hon Z.hon hQ h2 s t q h f f' hf)
    fun s t q h f f' hf h0 => by
      have := cov_serve_adv (B := B) (Q' := Q') (Q₂ := Q₂) Z.hon Z.adv γ' s t q h f f' hf h0
      have e : ((gater V γ B Q').on ((fairSum (bc V B) Q₂ γ').on (covered V Z))).adv = onAdv gtN
          (wrap (fsH (bc V B) Q₂) (mH Z.hon (em V))) (onAdv (fsN (bc V B) Q₂ γ') (mH Z.hon (em V)) (mA Z.adv)) := by
        refine (on_adv _ _).trans ?_
        rw [on_adv]; rfl
      rwa [← e, ← fair_adv] at this

variable [Mod K X] [Mod K M] {A₂ C₂ : Type} {S : Par Pt R K} {co : List Pt → Pt × R → K} {Z : Src Pt Pb X A C}
/-- **Masks, pieces and pads serve conditional sums**: with corrupt members that follow the protocol, the coordinator obtains the
value of a sum that all honest members have asked for, if its claims hold and no other request has used its masks. -/
theorem gates_serve {Y : Src Pt Pb (R → X × M) ((Nat × Pt) ⊕ A) (Option (R → X × M) ⊕ C)}
    (T : Deals S B.cor (B.x0, V.m0) (covered V Z) Y) {P : Res (Pt × LReq Pt L X M O) O A₂ C₂} (Zs : Zeros K B.cor P)
    (hD : D.mass = 1) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hV : Bilinear (X := X) V) (hC : Covered V γ Q') (hM : MultSets S co Q') :
    Realizes 0 ((fairSum B Q' γ).on Z) ((lower V γ A C).comp ((quadAdder K B.cor (locP S co) Zs.rest A C).right _ _))
      ((gater V γ B Q').on ((quads (K := K) (locP S co) B.cor (Below V γ B Q')).on (Y.par P))) :=
  ((gater_serves hD hQ (fun x b q o => ⟨x, b, rfl, q, o⟩) (fun _ => 0) Z).trans
    ((quads_serve (B := bc V B) T Zs (fun _ h => h) (fun _ => ⟨fun h => ⟨h, trivial, fun _ _ => trivial⟩, And.left⟩)
      (adds_below V γ hL hV hC hM)).under _)).mono (le_of_eq' (Rat.add_zero 0))
end Frm.Sum
