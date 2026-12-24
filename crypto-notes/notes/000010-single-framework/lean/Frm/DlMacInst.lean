import Frm.DlMac
import Frm.DlLive
namespace Frm.Mac
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss
open Frm.Dl (Born fair_unif coins_exact)
variable {Pt R K Pb L X O A C : Type}

theorem prodF_split {J Ev : Type} [DecidableEq J] {k : J → Dist Ev} (hk : ∀ j, (k j).mass = 1) (e₀ : J → Ev) (p : J → Bool) (u : List J) :
    ∀ G, (prodF k e₀ u).E G = (prodF k e₀ u).E fun a => (prodF k e₀ u).E fun w => G fun j => if p j then a j else w j := by
  induction u with
  | nil => intro G; simp only [prodF, E_pure, ite_self]
  | cons j u ih =>
    intro G
    have e : ∀ (a w : J → Ev) x y, (fun i => if p i then setAt a j x i else setAt w j y i) =
        setAt (fun i => if p i then a i else w i) j (if p j then x else y) := fun a w x y => funext fun i => by
      by_cases h : i = j
      · subst h; simp only [setAt_self]
      · simp only [setAt_ne _ _ h]
    simp only [prodF, E_bind, E_map, e]
    cases p j with
    | true =>
      simp only [if_true, E_const, hk, Rat.one_mul]
      exact E_congr _ fun x => ih _
    | false =>
      simp only [Bool.false_eq_true, if_false, E_const, hk, Rat.one_mul]
      rw [E_comm (prodF k e₀ u)]
      exact E_congr _ fun x => ih _
theorem prodF_add {J Ev : Type} [DecidableEq J] {k : Dist Ev} (e₀ : Ev) {u : List J} (hn : u.Nodup) (hm : ∀ j, j ∈ u) (f : J → Ev → Ev)
    (h : ∀ j G, k.E G = k.E fun x => G (f j x)) (G) :
    (prodF (fun _ => k) (fun _ => e₀) u).E G = (prodF (fun _ => k) (fun _ => e₀) u).E fun e => G fun j => f j (e j) :=
  (Comp.Ad.prodF_shift _ _ u hn f (fun j _ G => (h j G).symm) (fun j x => absurd (hm j) x) G).symm

variable [CommRing K]
/-- Uniform keys for all ordered pairs are independent. -/
theorem indep_unif {all : List Pt} (hm : ∀ i, i ∈ all) {uK : List K} (h : uK ≠ []) (lam : Nat) : Indep (keyLaw all uK lam) lam := by
  refine ⟨fun p G => ?_, fun ω hω j i t ht => ?_⟩
  · simp only [keyLaw, E_map]
    rw [prodF_split (fun _ => prodF_mass _ (fun _ => iid_mass (mass_unif h) lam) _) _ p]
    refine E_congr _ fun a => E_congr _ fun w => congrArg G (funext fun j => ?_)
    unfold pick; dsimp only; split <;> rfl
  · obtain ⟨e, he, rfl⟩ := supp_map hω
    have := iid_length _ _ (prodF_supp (prodF_supp he j (hm j)) i (hm i))
    show (e j i).getD t 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

variable [Mod K X]
/-- One value β from the list u for each prover, verifier, row and each of lam coordinates. -/
noncomputable def betaLaw (K : Type) [CommRing K] [Mod K X] (all : List Pt) (rows : List R) (u : List X) (lam : Nat) :
    Dist (Pt → Tri Pt R X) :=
  prodF (fun _ => prodF (fun _ => prodF (fun _ => coins K (unif u) lam) (fun _ _ => 0) rows) (fun _ _ _ => 0) all) (fun _ _ _ _ => 0) all
/-- Uniform values β in a finite module keep their distribution under shifts. -/
theorem flatB_unif {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {rows : List R} (hr : rows.Nodup) (hk : ∀ k, k ∈ rows)
    {u : List X} (hn : u.Nodup) (hu : ∀ x, x ∈ u) (lam : Nat) : FlatB K (betaLaw K all rows u lam) lam := fun a h0 G =>
  prodF_add _ ha hm (fun i b j k t => b j k t + a i j k t) (fun i => prodF_add _ ha hm (fun j b k t => b k t + a i j k t) fun j =>
    prodF_add _ hr hk (fun k b t => b t + a i j k t) fun k G => (coins_exact hn hu (a i j k) lam G).trans
      (E_congr _ fun ρ => congrArg G (funext fun t => by
        unfold Dl.shift; split
        · rfl
        · rw [h0 i j k t (by omega), madd_zero]))) G
theorem dealLaw_mass (all : List Pt) (rows : List R) {u : List X} (h : u ≠ []) (deg lam : Nat) :
    (dealLaw (coins K (unif u) deg) (betaLaw K all rows u lam)).mass = 1 :=
  mass_bind_supp (Lss.coins_mass (mass_unif h) deg) fun _ _ => (Unif.map_mass _ _).trans
    (prodF_mass _ (fun _ => prodF_mass _ (fun _ => prodF_mass _ (fun _ => Lss.coins_mass (mass_unif h) lam) _) _) _)

/-- **The dealer stops only where its source stops.** It answers a read with a record and a call for keys with keys. -/
theorem dealer_live (S : Par Pt R K) (cor : Pt → Bool) {Ω : Dist (Keys Pt K)} {D : Dist (Deal Pt R X)} (hΩ : Ω.mass = 1) (hD : D.mass = 1)
    {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) {okA c n} (l : Live Y any anyA okA c n) :
    Live (dealer S cor Ω D Z) any (sides anyA anyA) (Sum.elim any okA) (Sum.elim (fun _ => 0) c) n := by
  obtain ⟨I, l⟩ := l
  refine ⟨fun s m => I s.1 m, fun s => l.mono s.1, mass_bind_supp hΩ fun _ _ => (Unif.map_mass _ _).trans l.mass, fun s hs => ?_,
    fun m s q i _ => ?_, fun m s q i o b => ?_⟩
  · obtain ⟨κ, -, h⟩ := supp_bind hs; obtain ⟨y, hy, rfl⟩ := supp_map h; exact l.init y hy
  · cases q with
    | inl q =>
      have := l.hon m s.1 q i trivial
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨(this.2 y hy).1, trivial⟩⟩
    | inr j => exact ⟨mass_pure _, fun r hr => by obtain rfl := supp_pure hr; exact ⟨i, trivial⟩⟩
  · rcases q with ⟨g, j⟩ | a
    · exact ⟨mass_pure _, fun r hr => by obtain rfl := supp_pure hr; exact i⟩
    · have := l.adv m s.1 a i o b
      refine ⟨mass_bind_supp this.1 fun r _ => ?_, fun r hr => ?_⟩
      · split
        · split
          · exact (Unif.map_mass _ _).trans hD
          · exact mass_pure _
        · exact mass_pure _
      · obtain ⟨y, hy, h⟩ := supp_bind hr
        split at h
        · split at h
          · obtain ⟨d, -, rfl⟩ := supp_map h; exact this.2 y hy
          · obtain rfl := supp_pure h; exact this.2 y hy
        · obtain rfl := supp_pure h; exact this.2 y hy

section field
variable {F : Type} [Field F] [Mod F X] [Mod F O]
/-- The dealer with Shamir polynomials of degree f, and uniform coefficients, keys and values β. -/
noncomputable def shamirDealer (f lam : Nat) (pt : Pt → F) (cor : Pt → Bool) (all : List Pt) (uK : List F) (u : List X)
    {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :=
  dealer (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) cor (keyLaw all uK lam)
    (dealLaw (coins F (unif u) f) (betaLaw F all all u lam)) Z
/-- **MAC openings over a finite field on an ordinary dealer**: distinct nonzero points, at most f corrupt parties, sets of more
than f parties, values in a finite module. The lists all, uK and u hold each party, field element and value once. -/
theorem mac_dealer_field (f lam n : Nat) {pt : Pt → F} (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) (B : BoxPar Pt X O)
    {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) (few : (all.filter B.cor).length ≤ f)
    (hQ : ∀ W, B.Q W → W.Nodup ∧ f + 1 ≤ W.length) (hL : Linear F B) {uK : List F} (hn : uK.Nodup) (hK : ∀ a, a ∈ uK)
    {u : List X} (hu : u.Nodup) (hx : ∀ x, x ∈ u) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :
    let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => all.filter B.cor
    Realizes (n * ((uK.length : Rat)⁻¹) ^ lam)
      (engine (L := L) (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) B lam n
        (shamirDealer f lam pt B.cor all uK u Z))
      ((((dealSim S B.cor (keyLaw all uK lam) (dealLaw (coins F (unif u) f) (betaLaw F all all u lam)) Z.born).left _ _).right _ _).comp
        (sim S B.cor lam n (fun _ => none, none) A C)) ((box B).on Y) := by
  intro S
  exact mac_dealer Y S B Z (fun _ => rfl)
    (shamir_hides (fun i => by have := Field.mul_inv_cancel (h0 i); grind) (fun _ => few) fun j x => List.mem_filter.2 ⟨hm j, x⟩)
    hL free_field (indep_unif hm (List.ne_nil_of_mem (hK 0)) lam) (guess_unif ha hm hn lam) (Rat.pow_nonneg (natInv_nonneg _))
    (fair_unif S hu hx) (flatB_unif ha hm ha hm hu hx lam) n
    (shamir_sets (fun i j e _ => ⟨(pt i - pt j)⁻¹, by
      have := Field.mul_inv_cancel (a := pt i - pt j) fun z => h1 i j e (by grind); grind⟩)
      fun W q => ⟨(hQ W q).1, 0, fun _ _ => rfl, (hQ W q).2⟩)
/-- **The same with an unchecked last opening**: lists are taken only for requests that are not marked last. -/
theorem last_dealer_field (f lam n : Nat) {pt : Pt → F} (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) (B : BoxPar Pt X O)
    (last : L → Prop) {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) (few : (all.filter B.cor).length ≤ f) (hL : Linear F B)
    {uK : List F} (hn : uK.Nodup) (hK : ∀ a, a ∈ uK) {u : List X} (hu : u.Nodup) (hx : ∀ x, x ∈ u) {Y : Src Pt Pb X A C}
    (Z : Born Y.init Y.hon Y.adv) :
    let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => all.filter B.cor
    let P := fun r : Req Pt L X O => ¬ last r.lab ∧ r.W.Nodup ∧ f + 1 ≤ r.W.length
    Realizes (n * ((uK.length : Rat)⁻¹) ^ lam)
      (engineV (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) B lam n P (shamirDealer f lam pt B.cor all uK u Z))
      ((((dealSim S B.cor (keyLaw all uK lam) (dealLaw (coins F (unif u) f) (betaLaw F all all u lam)) Z.born).left _ _).right _ _).comp
        (simV S B.cor lam n P (fun _ => none, none) A C)) ((box B).on Y) := by
  intro S P
  exact mixed_dealer Y S B Z (fun _ => rfl)
    (shamir_hides (fun i => by have := Field.mul_inv_cancel (h0 i); grind) (fun _ => few) fun j x => List.mem_filter.2 ⟨hm j, x⟩)
    hL free_field (indep_unif hm (List.ne_nil_of_mem (hK 0)) lam) (guess_unif ha hm hn lam) (Rat.pow_nonneg (natInv_nonneg _))
    (fair_unif S hu hx) (flatB_unif ha hm ha hm hu hx lam) n P fun r p =>
    shamir_sets (fun i j e _ => ⟨(pt i - pt j)⁻¹, by
      have := Field.mul_inv_cancel (a := pt i - pt j) fun z => h1 i j e (by grind); grind⟩)
      fun W q => ⟨q ▸ p.2.1, 0, fun _ _ => rfl, q ▸ p.2.2⟩
/-- This dealer stops only where its source stops. -/
theorem shamirDealer_live (f lam : Nat) (pt : Pt → F) (cor : Pt → Bool) (all : List Pt) {uK : List F} (hK : uK ≠ []) {u : List X}
    (hu : u ≠ []) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) {okA c n} (l : Live Y any anyA okA c n) :
    Live (shamirDealer f lam pt cor all uK u Z) any (sides anyA anyA) (Sum.elim any okA) (Sum.elim (fun _ => 0) c) n :=
  dealer_live _ cor (keyLaw_mass all hK lam) (dealLaw_mass all all hu f lam) Z l
end field

end Frm.Mac
