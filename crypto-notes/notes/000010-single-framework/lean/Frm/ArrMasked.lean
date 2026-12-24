import Frm.ArrWitness
import Frm.SumEx
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
section
variable {K Pt Pb In Sl X X₀ U O HX HY A C α : Type}

theorem run_masked (S : Src Pt Pb X₀ A C) (M : Dist U) (emb : U → Nat → X₀ → X) (T : Prog A C α) (F) :
    ((Sum.withMask S M emb).init.bind (T.run (Sum.withMask S M emb).adv)).E F =
      M.E fun μ => (S.init.bind (T.run S.adv)).E fun r => F (r.1, (μ, r.2)) := by
  have : ∀ μ s, (T.run (Sum.withMask S M emb).adv (μ, s)).E F = (T.run S.adv s).E fun r => F (r.1, (μ, r.2)) := fun μ s => by
    induction T generalizing s with
    | ret x => exact (E_ret ..).trans (E_ret S.adv x s fun r => F (r.1, (μ, r.2))).symm
    | ask q k ih => exact (E_ask ..).trans ((E_map (fun r : C × S.σ => (r.1, (μ, r.2))) (S.adv s q) _).trans
        ((E_congr _ fun r : C × S.σ => ih r.1 r.2).trans (E_ask S.adv q k s fun r => F (r.1, (μ, r.2))).symm))
    | coin d k ih => exact (E_coin ..).trans ((E_congr _ fun b => ih b s).trans (E_coin ..).symm)
  exact (E_bind ..).trans ((E_bind M ..).trans (E_congr _ fun μ => (E_map ..).trans ((E_congr _ (this μ)).trans (E_bind ..).symm)))

variable [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {G : a.form = .gated → Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
  {gen : Dist X₀} {pub : X₀ → Pb} {D : X₀ → Dist X₀} {mk : List (Fin a.N) → Pb} {n g : Nat} {M : Dist U} {emb : U → Nat → X₀ → X}
/-- **On a dealer and the standard source with masks beside its records, a session opens all its values whenever its
claims are true.** -/
theorem trace_masked (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) (hU : uY ≠ []) (hW : Sets a H W V) (m : In) {d : Nat} (hd : 0 < d)
    (said : List O → O) (hc : Within (cap a) ((honest (cor a w) V).length * (d + 1))) (hE : E.Total)
    (h1 : ∀ e, OneGate Γ (G e).kind (G e).at') {u : List X} (hu : ∀ x, x ∈ u) {uM : ∀ h, List (X × (G h).M)} (hM : ∀ h x, x ∈ uM h)
    (hk : gen.mass = 1) (hD : ∀ k, gen.Supp k → (D k).mass = 1) (hm : M.mass = 1) (hg : g < n) (hs : Γ.G s = [0, g + 1])
    (hH : ∀ k, gen.Supp k → Γ.W s [pub k, mk H] = some H)
    (hG : ∀ k, gen.Supp k → Covered G Γ ⟨s, [pub k, mk H], m, W, V, d, said⟩) :
    ObtainsIf (fullDealt a w E Γ uY _ (Dl.maskBorn _ (Dl.stdBorn gen pub D mk n) M emb) u G uM)
      (session w (prepare mk g H (honest (cor a w) V)) s W V m d said)
      (values Γ uY (M.bind fun μ => gen.bind fun k => (D k).map fun x => ([pub k, mk H], fun j => emb μ j (Std.two k x j))) s m d)
      (Kept G said) := by
  let rc : U × Std.SSt (Fin a.N) X₀ → Nat → Pb × X := fun s j => match j with
    | 0 => (pub s.2.k, emb s.1 0 s.2.k)
    | j + 1 => (mk H, emb s.1 (j + 1) (((s.2.slot g).map (·.2)).getD s.2.k))
  have tw : ∀ μ k x, (fun j => (rc (μ, prepared g H (honest (cor a w) V) k x) j).2) = fun j => emb μ j (Std.two k x j) :=
    fun μ k x => funext fun j => by
      cases j <;> simp only [rc, prepared, Std.two, put_self, Option.map_some, Option.getD_some]
  have e : Eqv (α := List Pb × U × Std.SSt (Fin a.N) X₀) _ (M.bind fun μ => gen.bind fun k => (D k).map fun x => ([pub k, mk H], (μ, prepared g H (honest (cor a w) V) k x))) :=
    fun F => (run_masked (Std.stdSrc gen pub D mk n) M emb (prepare mk g H (honest (cor a w) V)) F).trans
      ((E_congr _ fun μ => run_prepare hg (fun _ x => hW.sub (mem_honest.1 x : _ ∧ cor a w _ = false).1) _).trans
        (((E_bind ..).trans (E_congr _ fun μ => by simp only [E_bind, E_map]; rfl)).symm))
  refine (session_opens hv hΓ hU hW m hd said hc (complete_dealt hv _ hu hM hE hΓ h1) _ rc ((e _).trans (mass_bind_supp hm fun _ _ =>
    mass_bind_supp hk fun k c => (Unif.map_mass _ _).trans (hD k c))) fun r hr => ?_).congr m fun F =>
      (E_map ..).trans ((e _).trans (show Dist.E (α := List Pb × U × Std.SSt (Fin a.N) X₀) _ (fun x => F (x.1, fun j => (rc x.2 j).2)) = _ by
        simp only [E_bind, E_map, tw]))
  obtain ⟨μ, c, hr⟩ := supp_bind (supp_eqv e hr)
  obtain ⟨k, c', hr⟩ := supp_bind hr
  obtain ⟨x, c'', rfl⟩ := supp_map hr
  refine ⟨fun i hi j hj => ?_, by simp only [hs, List.map_cons, List.map_nil, rc, prepared], hH k c', hG k c'⟩
  simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> refine (Dl.map_pure' _ _).trans ?_ <;> simp [prepared, rc, put_self, hi] <;> rfl
end

variable {K P : Type} [Field K]
/-- On a key k and a slot value x with a mask μ, open y = x + m k, then μ + y k, then μ. Only slot 0 has a set. -/
def threeStep (a : Arr) (P : Type) : Prg (Fin a.N) (P ⊕ List (Fin a.N)) K Nat (K × K) K Unit Unit where
  once := a.cls.once
  G s := [0, s + 1]
  W s p := if s = 0 then p[1]?.bind Sum.getRight? else none
  next s _ m vs := .ret (match vs with
    | [] => some fun v => (v (s + 1)).1 + m * (v 0).1
    | [y] => some fun v => (v (s + 1)).2 + y * (v 0).1
    | [_, _] => some fun v => (v (s + 1)).2
    | _ => none)
  o0 := 0
theorem threeStep_fits {a : Arr} (hd : a.cls.depthOne = false) : Fits a K (Lin K) (threeStep (K := K) a P) := by
  refine ⟨rfl, fun h => absurd (hd.symm.trans h) nofun, fun s p m vs φ e => ?_, rfl⟩
  match vs, e with
  | [], e =>
    cases e
    refine ⟨fun u v r => ?_, fun u v e => by rw [e 0 (by simp [threeStep]), e (s + 1) (by simp [threeStep])]⟩
    show (u (s + 1)).1 + r * (v (s + 1)).1 + m * ((u 0).1 + r * (v 0).1) =
      (u (s + 1)).1 + m * (u 0).1 + r * ((v (s + 1)).1 + m * (v 0).1)
    grind
  | [y], e =>
    cases e
    refine ⟨fun u v r => ?_, fun u v e => by rw [e 0 (by simp [threeStep]), e (s + 1) (by simp [threeStep])]⟩
    show (u (s + 1)).2 + r * (v (s + 1)).2 + y * ((u 0).1 + r * (v 0).1) =
      (u (s + 1)).2 + y * (u 0).1 + r * ((v (s + 1)).2 + y * (v 0).1)
    grind
  | [_, _], e => cases e; exact ⟨fun u v r => rfl, fun u v e => by rw [e (s + 1) (by simp [threeStep])]⟩
/-- The second step is masked, by values of a finite module. -/
noncomputable def threeStep_masked (a : Arr) {u : List K} (hu : Lists u) :
    Sum.Masked (threeStep (K := K) a P) Sum.twoSums (Sum.each (unif u) 0 2) Sum.beside (0, 0) (unif u) where
  add := (· + ·)
  sh s n δ μ := if s = 0 ∧ n = 2 then setAt μ 1 (μ 1 + δ) else μ
  mass := mass_unif (List.ne_nil_of_mem (hu.2 0))
  hide y G := by
    rw [Dl.unif_shift (K := K) hu.1 hu.2 y G]; exact E_congr _ fun δ => congrArg G (Semiring.add_comm y δ)
  pres s n δ G := by
    split
    · exact Sum.each_pres (f := (· + δ)) (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 (by decide)
        (fun G => (Dl.unif_shift (K := K) hu.1 hu.2 δ G).symm) G
    · rfl
  own s p m vs φ h1 h2 h3 c μ δ h4 h5 := by
    obtain rfl : s = 0 := Classical.byContradiction fun n => by simp [threeStep, n] at h5
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (pubs_some ((Sum.pubs_lift ..).symm.trans h4) 1 (by simp [threeStep]))
    match vs, h1, h2, h3 with
    | [y], _, _, h3 =>
      cases h3
      cases e : c 0 <;> simp [Cache.val, Sum.lift, Sum.beside, hz, e] <;> grind
    | _ :: _ :: _, _, h2, _ => simp [Sum.twoSums] at h2
  keep s n δ s' p m vs φ h1 h2 c μ := by
    split
    · next k =>
      obtain ⟨rfl, rfl⟩ := k
      have a : ∀ g, ((Sum.lift Sum.beside (setAt μ 1 (μ 1 + δ)) c).val (0, 0) g).1 = ((Sum.lift Sum.beside μ c).val (0, 0) g).1 :=
        fun g => by cases e : c g <;> simp [Cache.val, Sum.lift, Sum.beside, e]
      have b : s' ≠ 0 → (Sum.lift Sum.beside (setAt μ 1 (μ 1 + δ)) c).val (0, 0) (s' + 1) = (Sum.lift Sum.beside μ c).val (0, 0) (s' + 1) :=
        fun n => by simp [Cache.val, Sum.lift, Sum.beside, setAt_ne _ _ (show s' + 1 ≠ 1 by omega)]
      match vs, h1, h2 with
      | [], _, h2 => cases h2; simp only [a]
      | [_], h1, h2 => cases h2; simp only [a, b (h1.resolve_right (by simp))]
      | [_, _], h1, h2 => cases h2; simp only [b (h1.resolve_right (by simp))]
      | _ :: _ :: _ :: _, _, h2 => cases h2
    · rfl
/-- **The hypotheses for masked steps hold together.** Over each finite field with more than N elements, each valid configuration
with conditional release, not of depth 1, has a world with f corrupt members of a session, a setting and masks such that the
system on the dealer realizes the ideal execution of threeStep with error 0, and opens its three values with probability 1. -/
theorem witness_masked {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) {u : List K} (hu : Lists u)
    (hN : a.N < u.length) :
    ∃ (w : World a) (E : Env a K (K × K) K) (G : a.form = .gated → Gate a K K Nat (K × K) K E.pad) (uX : _) (uM : _)
      (W : List (Fin a.N)), w.bad.Nodup ∧ w.bad.length = a.f ∧ w.bad ⊆ W ∧ (∀ e, (G e).kind = Sum.twoSums) ∧
      ∀ (gen : Dist K) (pub : K → P) (D : K → Dist K) (m : K), gen.mass = 1 → (∀ k, gen.Supp k → (D k).mass = 1) →
        let M := Sum.each (unif u) 0 2
        let S := Sum.withMask (Std.stdSrc gen (fun k => .inl (pub k)) D .inr 1) M Sum.beside
        let p := fullDealt a w E (threeStep a P) [()] S (Dl.maskBorn _ (Dl.stdBorn _ _ _ _ _) _ _) uX G uM
        p.Ok 0 (ideal (threeStep a P) (target a w) (0, 0) [()] S) ∧
        Obtains p (session w (prepare .inr 0 W (honest (cor a w) W)) 0 W W m 3 fun _ => 0) (values (threeStep a P) [()]
          (M.bind fun μ => gen.bind fun k => (D k).map fun x => ([.inl (pub k), .inr W], fun j => (Std.two k x j, μ j))) 0 m 3) := by
  obtain ⟨w, H, W, V, hs, n, l, s⟩ := sets_full hv
  obtain ⟨rfl, rfl⟩ : H = W ∧ V = W := by have := hs.2; simpa only [hg] using this
  have he : a.eng = .covers := by have := (Arr.secure hv).2; rw [hg] at this; exact this.1
  obtain ⟨uX, hX⟩ := lists_prod hu.2 hu.2
  obtain ⟨E, tot, -, -, pad, -, ind⟩ := env_exists (O := K) a hu hN hX hu 0 0
  obtain ⟨⟨uC, hC⟩, uM, hM⟩ := gate_lists hu.2 hX.2 2 2
  have ser := finGate_serves (In := K) (kind := Sum.twoSums) (pad := E.pad) hC (fun _ => V) (Γ := threeStep a P) (j := 3)
    fun s p m vs φ y g => by
      match vs, y, g with
      | [_, _], _, _ => rfl
      | _ :: _ :: _ :: _, y, _ => cases y
  refine ⟨w, E, fun _ => finGate a Sum.twoSums E.pad hC fun _ => V, uX, fun _ => uM, V, n, l, s, fun _ => rfl, fun gen pub D m hk hD => ⟨?_,
    (trace_masked hv (threeStep_fits hd) (List.cons_ne_nil _ _) hs m (by decide) _ (fun q e => by simp [cap, he] at e) tot
      (fun _ => ser.1) hX.2 (fun _ => hM.2) hk hD (Sum.each_mass (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 2) Nat.one_pos rfl
      (fun _ _ => rfl) fun k _ _ => ser.2 _ (by simp [threeStep]) (Nat.lt_succ_self _) (Nat.le_refl _) rfl).all
        fun vs _ => kept_of (fun _ k z => ?_) vs⟩⟩
  · have := secure_dealt (w := w) (uY := [()]) (G := fun _ => finGate a Sum.twoSums E.pad hC fun _ => V) hv (Dl.maskBorn _ (Dl.stdBorn gen
      (fun k => Sum.inl (pub k)) D .inr 1) (Sum.each (unif u) 0 2) Sum.beside) (threeStep_fits hd) hX.1 hX.2 (fun lam _ _ => ind lam)
      (fun _ _ => .inr ⟨_, _, _, _, _, rfl, ⟨show Sum.Masked _ Sum.twoSums _ _ (0, 0) E.pad by rw [pad]; exact threeStep_masked a hu⟩⟩) fun _ => hM
    rwa [show err a E 0 = 0 by simp only [err, he]] at this
  · change Sum.twoSums _ = _ at z; unfold Sum.twoSums at z; split at z <;> cases z

end Frm.Arr
