import Frm.LssServeBase
import Frm.KeyPoolBad
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Sig
open Frm.Mod (smul)
variable {Pt Pb In Sl X O HX HY J K Y : Type}

/-- A pool in which a session is named by slot and key, so that a one-time slot serves one input for each key. -/
noncomputable def perKey (Γ : Prg Pt Pb In Sl X O HX HY) (j0 : J) : Prg Pt (J → Pb) (J × In) (Sl × J) (J → X) O HX HY where
  once := Γ.once
  G a := Γ.G a.1
  W a := (pool Γ j0).W a.1
  o0 := Γ.o0
  next a p m vs := if m.1 = a.2 then (pool Γ j0).next a.1 p m vs else .ret none

variable [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- The key x from k + a x, k + b x', k' + c x and k' + d x'. -/
def solve (a b c d : K) (z₁ z₂ z₃ z₄ : X) : X := smul (a * d - b * c)⁻¹ (sub K (smul d (sub K z₁ z₂)) (smul b (sub K z₃ z₄)))
theorem solve_eq {a b c d : K} (h : a * d - b * c ≠ 0) (k k' x x' : X) :
    solve a b c d (k + smul a x) (k + smul b x') (k' + smul c x) (k' + smul d x') = x := by
  have e : ∀ (k : X) (a b : K), sub K (k + smul a x) (k + smul b x') = smul a x + smul (-b) x' := fun k a b => by
    unfold sub
    rw [Mod.smul_add, Lss.add4 (K := K), Mod.add_comm (K := K) k, neg_add, Mod.zero_add (K := K), ← Mod.mul_smul, show -1 * b = -b by grind]
  unfold solve
  rw [e, e]; unfold sub
  simp only [Mod.smul_add, ← Mod.mul_smul]
  rw [Lss.add4 (K := K), ← Mod.add_smul, ← Mod.add_smul,
    show (a * d - b * c)⁻¹ * (d * a) + (a * d - b * c)⁻¹ * (-1 * (b * c)) = 1 by grind,
    show (a * d - b * c)⁻¹ * (d * -b) + (a * d - b * c)⁻¹ * (-1 * (b * -d)) = 0 by grind, Mod.one_smul, Mod.zero_smul, add_zero K]

abbrev SP' (Pt In X Y HX HY J α : Type) := AP Pt (J → Pub Pt Y) (J × In) (Nat × J) (Y × X) HX HY α
def hashA (x : HX) : SP' Pt In X Y HX HY J HY := inR (inR (call x))
def keyOf (y0 : Y) : Pub Pt Y → Y | .key y => y | _ => y0
/-- One session on the slot g under the key j: the challenge and the response. -/
def respond (p : J → Pub Pt Y) (g : Nat) (j : J) (m : In) : SP' Pt In X Y HX HY J (K × X) :=
  .ask (.inl (.bind (g, j) (j, m))) fun _ => (opens (g, j) (j, m) 2 []).bind fun vs =>
    (hashA (S.enc (keyOf 0 (p j)) (sigOf (K := K) vs).1 m)).map fun h => (S.chal h, (sigOf (K := K) vs).2)
/-- Two nonces under two keys each. The adversary solves for the key j and signs m 4 with the nonce 0. -/
def fourRuns (i : Pt) (W : List Pt) (j j' : J) (m : Fin 5 → In) : SP' Pt In X Y HX HY J (Pt × (J × In) × Y × X) :=
  .ask (.inr (.inl (.give i))) fun _ => .ask (.inr (.inl (.new 0 W))) fun _ => .ask (.inr (.inl (.new 1 W))) fun _ =>
  .ask (.inr (.inl (.hand 0 i))) fun _ => .ask (.inr (.inl (.hand 1 i))) fun _ => .ask (.inl (.hold i 1)) fun _ =>
  .ask (.inl (.hold i 2)) fun _ => .ask (.inl (.hold i 0)) fun b => match b with
    | .inl (.pub (some p)) => (respond S p 0 j (m 0)).bind fun a => (respond S p 0 j' (m 1)).bind fun b =>
      (respond S p 1 j (m 2)).bind fun c => (respond S p 1 j' (m 3)).bind fun d => (hashA (S.enc (keyOf 0 (p j)) 0 (m 4))).map fun h =>
        (i, (j, m 4), 0, smul (S.chal h) (solve a.1 b.1 c.1 d.1 a.2 b.2 c.2 d.2))
    | _ => Prog.fail
def shareAttack (i : Pt) (W : List Pt) (j j' : J) (m : Fin 5 → In) : TP Pt (J → Pub Pt Y) (J × In) HX HY
    (IA Pt (J × In) (Nat × J) HX (Std.SA Pt)) (IC Pt (J → Pub Pt Y) (J × In) (Y × X) HY ((J → Pub Pt Y) ⊕ Bool)) (Pt × (J × In) × Y × X) :=
  approveAll (j, m 0) (approveAll (j', m 1) (approveAll (j, m 2) (approveAll (j', m 3) (inR (fourRuns S i W j j' m)) W) W) W) W

variable {n : Nat} {uY : List HY} {P : Pol Pt} {u : List J} {j0 : J}
variable (n uY P u j0) in
noncomputable abbrev aS := aStep (many (S.alg (Pt := Pt)) 0 u).gen (many (S.alg (Pt := Pt)) 0 u).pub (fun _ => (unif S.uX).map fun x _ => x)
  (fun W _ => mkSlot W) n uY (perKey (late S) j0) P (fun _ => 0)
theorem hashA_eq (x e s τ f) : ((hashA x).run (aS S n uY P u j0) (e, (s, τ))).E f = (lazy uY τ x).E fun r => f (r.1, (e, (s, r.2))) := by
  have h : ∀ f, (aS S n uY P u j0 (e, (s, τ)) (.inr (.inr x))).E f = (lazy uY τ x).E fun r => f (.inr (.inr r.1), (e, (s, r.2))) :=
    fun f => (E_map _ _ _).trans (padv_r (poolSrc S.alg 0 u (unif S.uX) mkSlot n) (oracle uY) s τ x _)
  simp only [hashA, inR, call, E_ask, h, E_ret]
theorem respond_le {e : ESt Pt (J → Pub Pt Y) (J × In) (Nat × J) (J → X) (Y × X)} {s τ g j m i W} {k : J → X} {x : X}
    (c0 : e.c 0 = some (fun j => .key (S.φ (k j)), k)) (c1 : e.c (g + 1) = some (fun _ => mkSlot W, fun _ => x))
    (hi : P.cor i = false) (h0 : (i, 0) ∈ e.held) (h1 : (i, g + 1) ∈ e.held) (hm : P.Signed true e.appr (j, m))
    (hp : e.ph ((g, j), none) = none) (hτ : look τ (S.enc (S.φ (k j)) (S.φ x) m) = none) (f) (G : HY → Rat)
    (h : ∀ y ph, (∀ z, z ≠ ((g, j), none) → ph z = e.ph z) → G y ≤ f ((S.chal y, x + smul (S.chal y) (k j)),
      ({ e with ph := ph }, (s, (S.enc (S.φ (k j)) (S.φ x) m, y) :: τ)))) :
    (unif uY).E G ≤ ((respond S (fun j => .key (S.φ (k j))) g j m).run (aS S n uY P u j0) (e, (s, τ))).E f := by
  have eG : (perKey (late (Pt := Pt) S) j0).G (g, j) = [0, g + 1] := rfl
  have eN : ∀ m, (perKey (late (Pt := Pt) S) j0).name (g, j) m = ((g, j), none) := fun _ => rfl
  have pb : pubs e.c [0, g + 1] = some [fun j => .key (S.φ (k j)), fun _ => mkSlot W] := by simp [pubs, c0, c1]
  have v0 : e.c.val (fun _ => 0) 0 = k := by simp [Cache.val, c0]
  have v1 : e.c.val (fun _ => 0) (g + 1) = fun _ => x := by simp [Cache.val, c1]
  simp only [respond, E_ask, a_net, exec, eN]
  rw [if_pos ⟨hp, _, W, pb, rfl, hm, i, hi, by simp [eG, h0, h1]⟩]
  simp only [E_ret, E_run_bind, opens, E_ask, a_net, exec, eN, eG, pb, put_self, E_run_map, E_H]
  simp only [perKey, pool, late, if_true, List.map, HP.map, HP.prog, E_ret, Option.map, List.nil_append, v0, v1, E_ask, a_net, exec, Prg.name, pb, put_self, E_run_map, E_H]
  rw [E_lazy_none hτ]
  refine E_mono _ fun y => ?_
  simp only [List.cons_append, List.nil_append, sigOf, keyOf, hashA_eq]
  rw [E_lazy_some (y := y) (by simp [look])]
  exact h y _ fun z hz => by simp [put, hz]

omit [Mod K X] [Mod K Y] in
theorem det_rare {chal : HY → K} {β : Rat} (hY : uY ≠ []) (hβ : ∀ c, (unif uY).Pr (fun h => decide (chal h = c)) ≤ β) :
    1 - 2 * β ≤ (unif uY).E fun a => (unif uY).E fun b => (unif uY).E fun c => (unif uY).E fun d =>
      ind (decide (chal a * chal d - chal b * chal c ≠ 0)) := by
  have m : ∀ r : Rat, (unif uY).E (fun _ => r) = r := fun r => by rw [E_const, mass_unif hY, Rat.one_mul]
  have last : ∀ a b c, 1 - ind (decide (chal a = 0)) - β ≤ (unif uY).E fun d => ind (decide (chal a * chal d - chal b * chal c ≠ 0)) := by
    intro a b c
    have k := hβ ((chal a)⁻¹ * (chal b * chal c))
    have l : (unif uY).E (fun d => 1 - ind (decide (chal a = 0)) - ind (decide (chal d = (chal a)⁻¹ * (chal b * chal c)))) ≤
        (unif uY).E fun d => ind (decide (chal a * chal d - chal b * chal c ≠ 0)) := E_mono _ fun d => by
      by_cases x : chal a = 0
      · simp only [x, decide_true, ind_true]
        have := ind_nonneg (decide (chal d = (0 : K)⁻¹ * (chal b * chal c)))
        have := ind_nonneg (decide (0 * chal d - chal b * chal c ≠ 0)); grind
      · by_cases y : chal d = (chal a)⁻¹ * (chal b * chal c)
        · have := ind_nonneg (decide (chal a * chal d - chal b * chal c ≠ 0))
          rw [decide_eq_false x, decide_eq_true y, ind_true, ind_false]; grind
        · rw [decide_eq_false x, decide_eq_false y, decide_eq_true (show chal a * chal d - chal b * chal c ≠ 0 by grind), ind_true, ind_false]
          grind
    rw [E_sub, m] at l; unfold Pr at k; grind
  have k := hβ 0
  have l := E_mono (unif uY) fun a => le2 (m _).symm rfl (E_mono (unif uY) fun b => le2 (m _).symm rfl (E_mono (unif uY) (last a b)))
  rw [E_sub, E_sub, m, m] at l; unfold Pr at k; grind

theorem phi_smul (c : K) (x : X) : S.φ (smul c x) = 0 + smul c (S.φ x) := by
  have z : S.φ 0 = 0 := add_cancel K (c := S.φ 0) (by
    have := S.lin 0 0 1; rw [Mod.one_smul, Mod.one_smul, Mod.zero_add (K := K)] at this; rw [← this, Mod.zero_add (K := K)])
  have := S.lin 0 x c; rwa [Mod.zero_add (K := K), z] at this

theorem fourRuns_le {j j' : J} (hj : j' ≠ j) {m : Fin 5 → In} (hm : ∀ a b, m a = m b → a = b)
    (he : ∀ y y' r r' a b, S.enc y r a = S.enc y' r' b → a = b) {i W} (hi : P.cor i = false) (hW : i ∈ W) (hn : 2 ≤ n)
    (hX : S.uX ≠ []) (hY : uY ≠ []) {β : Rat} (hβ : ∀ c, (unif uY).Pr (fun h => decide (S.chal h = c)) ≤ β) {l} {k : J → X}
    (sg : ∀ x, x ∈ [(j, m 0), (j', m 1), (j, m 2), (j', m 3)] → P.Signed true l x)
    (f : _ × Std.RS Pt (J → Pub Pt Y) (J × In) (Nat × J) (J → X) (Y × X) HX HY → Rat) (f0 : ∀ r, 0 ≤ f r)
    (hf : ∀ e s τ h, e.c 0 = some (fun j => .key (S.φ (k j)), k) → s.k = k → i ∈ s.given → look τ (S.enc (S.φ (k j)) 0 (m 4)) = some h →
      f ((i, (j, m 4), 0, smul (S.chal h) (k j)), (e, (s, τ))) = 1) :
    1 - 2 * β ≤ ((fourRuns S i W j j' m).run (aS S n uY P u j0) ({ appr := l }, ({ k := k }, []))).E f := by
  simp only [fourRuns, E_ask, a_src, stdSrc, E_pure, show 0 < n by omega, show 1 < n by omega, if_true, E_map, true_and]
  refine Lss.le_E (mass_unif hX) fun x => ?_
  rw [if_pos (by simp [put])]
  simp only [E_map]
  refine Lss.le_E (mass_unif hX) fun x' => ?_
  rw [if_pos (by simp [put, hW]), E_pure, if_pos (by simp [put, hW]), E_pure]
  simp only [a_net, exec, E_run_map, E_read, srcAns, look1, List.mem_cons, Prod.mk.injEq, put, true_or, or_true, if_true, Option.map_some,
    Nat.zero_ne_one, if_false]
  simp only [Option.isSome_map, keep_some, if_true]
  generalize hc : Cache.keep (Cache.keep (Cache.keep _ 1 _) 2 _) 0 _ = c
  have c0 : c 0 = some (fun j => .key (S.φ (k j)), k) := by rw [← hc]; simp [Cache.keep, put]; rfl
  have c1 : c (0 + 1) = some (fun _ => mkSlot W, fun _ => x) := by simp [← hc, Cache.keep, put]
  have c2 : c (1 + 1) = some (fun _ => mkSlot W, fun _ => x') := by simp [← hc, Cache.keep, put]
  have ne : ∀ {y y' r r'} {a b : Fin 5}, a ≠ b → S.enc y r (m a) ≠ S.enc y' r' (m b) := fun h e => h (hm _ _ (he _ _ _ _ _ _ e))
  simp only [c0, Option.map_some, E_run_bind]
  refine Rat.le_trans (det_rare hY hβ) ?_
  refine respond_le S c0 c1 hi (by simp) (by simp) (sg _ (by simp)) rfl rfl _ _ fun a p1 h1 => ?_
  refine respond_le S c0 c1 hi (by simp) (by simp) (sg _ (by simp)) (h1 _ (by simp [hj])) (by simp [look, ne]) _ _ fun b p2 h2 => ?_
  refine respond_le S c0 c2 hi (by simp) (by simp) (sg _ (by simp)) ((h2 _ (by simp)).trans (h1 _ (by simp))) (by simp [look, ne]) _ _
    fun c' p3 h3 => ?_
  refine respond_le S c0 c2 hi (by simp) (by simp) (sg _ (by simp)) ((h3 _ (by simp [hj])).trans ((h2 _ (by simp)).trans (h1 _ (by simp))))
    (by simp [look, ne]) _ _ fun d p4 _ => ?_
  rw [E_run_map, hashA_eq, keyOf, E_lazy_none (by simp [look, ne])]
  refine Lss.le_E (mass_unif hY) fun h => ?_
  by_cases z : S.chal a * S.chal d - S.chal b * S.chal c' ≠ 0
  · dsimp only; rw [solve_eq z, hf _ _ _ h c0 rfl (by simp) (by simp [look])]; exact ind_le_one _
  · rw [decide_eq_false z]; exact f0 _

/-- **A slot of a pool serves one input, not one input for each key.** If sessions are named by slot and key, two nonces under two
keys give the key j and a forgery, unless the determinant of the four challenges is zero. -/
theorem slot_once (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) {j j' : J} (hj : j' ≠ j) {m : Fin 5 → In} (hm : ∀ a b, m a = m b → a = b)
    (he : ∀ y y' r r' a b, S.enc y r a = S.enc y' r' b → a = b) {i W} (ok : P.ok W) (hi : P.cor i = false) (hW : i ∈ W) (hn : 2 ≤ n)
    (hg : S.gen.mass = 1) (hX : S.uX ≠ []) (hY : uY ≠ []) {β : Rat} (hβ : ∀ c, (unif uY).Pr (fun h => decide (S.chal h = c)) ≤ β) :
    1 - 2 * β ≤ forge P true (fun p m o => S.vf (p m.1) m.2 o)
      (ideal (perKey (late S) j0) P (fun _ => 0) uY (poolSrc S.alg 0 u (unif S.uX) mkSlot n)) (shareAttack S i W j j' m) := by
  let I := ideal (perKey (late (Pt := Pt) S) j0) P (fun _ => 0) uY (poolSrc S.alg 0 u (unif S.uX) mkSlot n)
  unfold forge Pr
  rw [Ev.game_last]
  refine le2 rfl (ideal_out _ _) (Lss.le_E (prodF_mass (k := fun _ => S.gen) (fun _ => 0) (fun _ => hg) u) fun k => ?_)
  let φ : List (Appr Pt (J × In)) → List (Appr Pt (J × In)) × I.σ := fun l => (l, ({ appr := l }, ({ k := k }, [])))
  have ap : ∀ (x : J × In) l T f, ((approveAll x T W).run (wrap note I.sys.step) (φ l)).E f =
      ((T : Prog _ _ (Pt × (J × In) × Y × X)).run (wrap note I.sys.step) (φ (W.reverse.map (·, x, none) ++ l))).E f := fun x l T f => by
    have := approveAll_eq (st := wrap note I.sys.step) (fun V => φ (V.map (·, x, none) ++ l)) (fun V i f => (Ev.E_note _ _ _ _ _).trans ((r_hon ..).trans (E_ret _ _ _ _))) T f W []
    rwa [List.append_nil] at this
  refine le2 rfl ((E_run_bind I.sys.step _ _ (φ []).2 _).trans ((E_run_via note I.sys.step _ [] (φ []).2 fun r =>
    ((Ev.last P true _ (r.1, r.2.1)).run I.sys.step r.2.2).E fun x => ind (id x.1)).trans
      ((ap _ _ _ _).trans ((ap _ _ _ _).trans ((ap _ _ _ _).trans ((ap _ _ _ _).trans (Ev.E_note_inR I _ _ _ _))))))) ?_
  generalize hl : (List.map _ W.reverse ++ (List.map _ W.reverse ++ (List.map _ W.reverse ++ (List.map _ W.reverse ++ []))) :
    List (Appr Pt (J × In))) = l
  have sg : ∀ x, x ∈ [(j, m 0), (j', m 1), (j, m 2), (j', m 3)] → P.Signed true l x := fun x hx =>
    signed_of ok hi hW (fun a ha => by rw [← hl]; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [ha]) _
  have ns : ¬ P.Signed true l (j, m 4) := fun ⟨V, o, g⟩ => by
    obtain ⟨a, b, c⟩ := hP V o
    have n : ∀ b : Fin 5, b ≠ 4 → m b ≠ m 4 := fun b x y => x (hm _ _ y)
    rcases g a b c with x | x <;> rw [← hl] at x <;> simp [n] at x
  refine fourRuns_le S hj hm he hi hW hn hX hY hβ sg _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e s τ h c ek g lk => ?_
  subst ek
  refine (E_ask _ _ _ _ _).trans ((r_key c g _).trans ?_)
  dsimp only; rw [if_neg ns]
  refine (r_viaHash _ _ _ _ ind).trans ((E_ask _ _ _ _ _).trans ((E_lazy_some lk _).trans ((E_ret _ _ _ _).trans ?_)))
  exact congrArg ind (decide_eq_true (phi_smul S _ _))
end Frm.Key
