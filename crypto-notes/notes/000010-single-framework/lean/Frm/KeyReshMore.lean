import Frm.DlTwo
import Frm.DlLive
import Frm.KeyReshDone
import Frm.LssServeInst
import Frm.PubSeedLazy
import Frm.PubLive
import Frm.PubPreJoin
import Frm.KeyWideRuns
import Frm.KeyEcdsaTop
namespace Frm.Key
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb L X O A C K : Type}

section flip
variable [CommRing K] [Mod K X]
theorem flip_unif {u : List X} (hn : u.Nodup) (hu : ∀ x, x ∈ u) : Flip K (unif u) := fun a G => by
  have p : (u.map (sub K a)).Perm u := (List.perm_ext_iff_of_nodup
    (List.Pairwise.map _ (fun x y h e => h (by rw [← sub_sub (K := K) a x, e, sub_sub])) hn) hn).2
    fun x => ⟨fun _ => hu x, fun _ => List.mem_map.2 ⟨sub K a x, hu _, sub_sub a x⟩⟩
  have q : ∀ {l l' : List X}, l.Perm l' → lsum l G = lsum l' G := fun h => by
    induction h with
    | nil => rfl
    | cons _ _ ih => rw [lsum_cons, lsum_cons, ih]
    | swap => simp only [lsum_cons]; grind
    | trans _ _ a b => exact a.trans b
  rw [E_unif, E_unif, ← q p, lsum_map]
/-- **Masks with Flip**: the uniform distribution on a finite module is one, of mass 1, and each such mask gives all values the
same weight. -/
theorem flip_uniform : (∀ u : List X, u.Nodup → (∀ x, x ∈ u) → Flip K (unif u) ∧ (unif u).mass = 1) ∧
    ∀ D : Dist X, Flip K D → ∀ y z, D.Pr (fun x => decide (x = y)) = D.Pr fun x => decide (x = z) := by
  refine ⟨fun u hn hu => ⟨flip_unif hn hu, mass_unif (List.ne_nil_of_mem (hu 0))⟩, fun D h y z => ?_⟩
  unfold Pr
  rw [← h (y + z) fun x => ind (decide (x = z))]
  refine E_congr _ fun x => ?_
  have : sub K (y + z) x = z ↔ x = y := ⟨fun e => by
      have := sub_add (K := K) (y + z) x
      rw [e, Mod.add_comm (K := K) z] at this; exact add_cancel K this,
    fun e => by rw [e, Mod.add_comm (K := K), add_sub]⟩
  simp only [this]
end flip

theorem std_keyed (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Keyed (stdSrc gen pub D mk n) .give (fun s => (pub s.k, s.k)) fun s j => j ∈ s.given where
  read s j F h := (E_pure _ _).trans (by simp only [if_pos h]; rfl)
  give s j := ⟨_, _, fun _ => E_pure _ _, rfl, List.mem_cons_self, fun _ => List.mem_cons_of_mem _⟩

/-- **The layers of the resharing for any target and of input-free openings under a change of modules stop only where the layer
below stops**, and a mask of mass 1 does not stop the source. -/
theorem wide_live {X' O' Pb' : Type} [CommRing K] [Mod K X] [Mod K X'] [Mod K O] {okA : A → Prop} {c : A → Nat} {n : Nat} :
    (∀ (pr : X' → X) cor nw Q (R : Res _ _ A C), Live R any anyA okA c n → Live (reshWide (Pt := Pt) (Pb := Pb) (L := L) (O := O) K pr cor nw Q R)
      any anyA (Sum.elim any (Sum.elim any (Sum.elim okA any))) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0))) n) ∧
    (∀ Z (V : Pub.View (Pb' × Option O') X' O' Pb X O) B' B (R : Res _ _ A C), Live R any anyA okA c n →
      Live (Pub.published (Pt := Pt) (L := L) Z V B' B R) any anyA (Sum.elim any (Sum.elim any okA))
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) c)) n) ∧
    ∀ (D : Dist X) p (S : Src Pt Pb X A C), D.mass = 1 → Live S any anyA okA c n →
      Live ((masked D p).on S) any anyA (Sum.elim any okA) (Sum.elim (fun _ => 0) c) n := by
  have nar : ∀ {Pb' O' A C : Type} (V : Pub.View Pb' X' O' Pb X O) (adm) {R : Res (BH Pt (Req Pt L X O) X' O') (BB Pb' O') A C} {okA c},
      Live R any anyA okA c n → Live ((Pub.narrow V adm).on R) any anyA (Sum.elim any okA) (Sum.elim (fun _ => 0) c) n :=
    fun V adm _ _ _ l => l.on (Pub.narrow V adm) (fun t q _ => by
      cases q <;> simp only [Pub.narrow]
      · exact tot_callMap _ _
      · split; exact tot_callMap _ _; trivial
      · exact tot_callMap _ _) fun _ q _ => q.elim
  refine ⟨fun _ cor nw Q _ l => nar _ _ (reshare_live _ cor nw Q l), fun Z V B' _ _ l => nar _ _ (Pub.publish_live Z B' l),
    fun D p S hD l => l.on (masked D p) (fun t q _ => ?_) fun _ _ _ => trivial⟩
  obtain ⟨i, _ | g⟩ := q
  · simp only [masked]; split
    · split
      · trivial
      · exact ⟨hD, fun _ _ => trivial⟩
    · trivial
  · exact (Lss.tot_call _).map fun _ _ => trivial

attribute [local irreducible] Dist.bind in
/-- A mask of mass 1 may be drawn at the start. -/
theorem masked_le {D : Dist X} (hD : D.mass = 1) (p : Pb) (S : Src Pt Pb X A C) : Le 0 ((masked D p).on S) (eager D p S) := by
  refine Pub.le_kernel (R := (masked D p).on S) (R' := eager D p S) (fun _ => True) (fill D) (fun s => ?_) (fun F G h => ?_) ?_
  · refine (Unif.map_mass _ _).trans ?_
    cases s.1.1; exact hD; exact mass_pure _
  · exact le2 (E_map _ _ _) (E_bind _ _ _) (E_mono _ fun s => h _ trivial)
  · rintro ⟨⟨o, h⟩, s⟩ q F G - hf
    have k : ∀ a o h' s', F (a, ((o, h'), s')) ≤ (orD D o).E fun x => G (a, (x, h', s')) :=
      fun a o h' s' => le2 rfl (E_fill D o h' s' fun u => G (a, u)).symm (hf a ((o, h'), s') trivial)
    refine le2 rfl (E_fill D o h s _) ?_
    rcases q with ⟨i, _ | g⟩ | i | a
    · refine le2 (E_map _ _ _) (E_congr _ fun x => (E_map _ _ _).trans (E_pure _ _)) ?_
      by_cases c : i ∈ h
      · simp only [if_pos c]
        cases o with
        | some x => exact le2 (lo_some D p S i s x h c _) ((E_pure _ _).trans (E_pure x fun y => G (.inl (some (p, x)), (y, h, s))).symm) (k _ _ h s)
        | none => exact le2 (lo_none D p S i s h c _) rfl (E_mono _ fun x =>
            le2 rfl (E_pure x fun y => G (.inl (some (p, x)), (y, h, s))).symm (k _ (some x) h s))
      · simp only [if_neg c]; exact le2 (lo_not D p S i s (o, h) c _) rfl (k _ _ h s)
    · refine le2 ((E_map _ _ _).trans (lo_src D p S i s (o, h) g _))
        ((E_congr _ fun x => E_map2 _ _ _ _).trans (E_comm (orD D o) (S.hon s (i, g)) fun x r => G (.inl r.1, (x, h, r.2))))
        (E_mono _ fun r => k _ _ h r.2)
    · exact le2 ((E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)))
        (E_congr _ fun x => (E_map _ _ _).trans (E_pure _ _)) (k _ _ _ s)
    · exact le2 (E_map2 _ _ _ _)
        ((E_congr _ fun x => E_map2 _ _ _ _).trans (E_comm (orD D o) (S.adv s a) fun x r => G (.inr (.inr r.1), (x, h, r.2))))
        (E_mono _ fun r => k _ _ h r.2)
end Frm.Key

namespace Frm.Dl
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X]
/-- The dealer for several committees deals true shares, for coins from any distribution of mass 1. -/
noncomputable def dealerNDeals {S : Par Pt R K} {U : Dist (Coins X)} {m : Nat} (cor : Pt → Bool) (x0 : X) (Y : Src Pt Pb X A C)
    (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i < m) (hU : U.mass = 1) : Deals S cor x0 Y (dealerN S cor U Z) where
  J t y := y.1 = t.2 ∧ ∃ l, RelN S m Z y.1 y.2 l t.1.1 t.1.2
  init f f' h _ := Rat.le_trans (E_mono_supp fun s hs => h (fun _ => none) s (s, fun _ => none)
      ⟨rfl, [], nofun, fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun, fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩) (le_of_eq' (E_map _ _ _).symm)
  hon := fun ⟨⟨c, v⟩, t⟩ ⟨s, co⟩ q ⟨e, l, h⟩ f f' hf _ => by
    dsimp only at e h; subst e
    have := many_hon (cor := cor) (x0 := x0) hc h q.1 q.2 (fun r => -1 * f' r) (fun r => -1 * f (r.1, r.2.2))
      fun a c' r => neg_of (hf _ _ _ ⟨rfl, l, r⟩)
    rw [E_map] at this
    exact neg_le this
  adv := fun c v t ⟨s, co⟩ a ⟨e, l, h⟩ f f' hf _ => by
    dsimp only at e h; subst e
    change _ × (Y.σ × (Nat → Option (Coins X))) → Rat at f'
    show _ ≤ (nA S cor U Z (s, co) (.inr a)).E f'
    simp only [nA, E_bind]
    refine E_mono_supp fun r hr => ?_
    have mv : (∀ g, Z.born a r.1 = some g → g ∈ l) → RelN S m Z r.2 co l c v := fun k =>
      ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), h.unset, fun g m => by
        obtain ⟨z, ρ, e1, e2⟩ := h.set g m; exact ⟨z, ρ, Z.stay s a r g z hr e1, e2⟩,
        fun g x => (Z.live s a r g hr x).elim (h.live g) (k g), Z.okS s a r hr h.ok⟩
    cases e : Z.born a r.1 with
    | none => simp only [E_pure]; exact hf _ v _ _ (Ext.refl _) ⟨rfl, l, mv fun g x => by rw [e] at x; cases x⟩
    | some g =>
      by_cases mem : g ∈ l
      · obtain ⟨_, _, _, e2, _⟩ := h.set g mem
        simp only [e2, reduceCtorEq, if_false, E_pure]
        exact hf _ v _ _ (Ext.refl _) ⟨rfl, l, mv fun g' x => by rw [e] at x; cases x; exact mem⟩
      · have u := h.unset g mem
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s a r g hr e)
        simp only [u.1, if_true, E_map]
        refine le_E hU fun ρ => hf r.1
          (fun y => if y.1 = g then some fun j => ρ y.2 j + Mod.smul (-1 : K) (Mod.smul (S.κ y.2 j) z) else v y) r.2 _
          (fun ⟨a, b⟩ h' => if_neg fun (e : a = g) => by rw [e, u.2] at h'; contradiction) ⟨rfl, g :: l,
          fun g z e => Z.keep s a r g z hr (h.cache g z e), fun g' k => ?_, fun g' k => ?_, fun g' x => ?_, Z.okS s a r hr h.ok⟩
        · have ne : g' ≠ g := fun e => k (e ▸ List.mem_cons_self ..)
          have := h.unset g' fun x => k (List.mem_cons_of_mem _ x)
          exact ⟨(put_ne _ _ ne).trans this.1, fun b => (if_neg ne).trans (this.2 b)⟩
        · by_cases x : g' = g
          · subst x
            refine ⟨z, ρ, ez, put_self .., fun b _ => ⟨_, if_pos rfl, fun k => ?_⟩⟩
            rw [row_ell]
            refine congrArg (fun ρ => S.row b z ρ k) (funext fun j => ?_)
            rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) _ (Mod.smul (S.κ b j) z), add_neg, madd_zero]
          · obtain ⟨y, p, e1, e2, e4⟩ := h.set g' ((List.mem_cons.1 k).resolve_left x)
            exact ⟨y, p, Z.stay s a r g' y hr e1, (put_ne _ _ x).trans e2, fun b hb =>
              let ⟨p', e5, e6⟩ := e4 b hb; ⟨p', (if_neg x).trans e5, e6⟩⟩
        · exact (Z.live s a r g' hr x).elim (fun w => List.mem_cons_of_mem _ (h.live g' w)) fun w => by
            rw [e] at w; cases w; exact List.mem_cons_self ..
  peek := fun c v t ⟨s, co⟩ g j ⟨e, l, h⟩ hj hg hv G => by
    dsimp only at e h; subst e
    have mem : g ∈ l := Classical.byContradiction fun m => by rw [(h.unset g m).2] at hv; cases hv
    obtain ⟨x, ρ, e1, e2, e4⟩ := h.set g mem
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 hg
    obtain rfl : z.2 = x := Option.some.inj ((Z.link s g z (h.cache g z ez)).symm.trans e1)
    change _ × (Y.σ × (Nat → Option (Coins X))) → Rat at G
    show (nA S cor U Z (s, co) (.inl (g, j))).E G = _
    simp only [nA, hj, if_true, e1, e2, E_pure, Option.bind_some, Option.map_some, ← (e4.use (hc j)).2, Cache.val, ez, Option.getD_some]
    rfl

open Frm.Key Frm.Std
variable [Mod K O]
/-- **The resharing between two committees completes** on the system of two_committees: under the network that sends the true
opening shares of corrupt members, an honest new party outputs pub k and the value of the map on k. -/
theorem two_committees_done {M : Dist X} (hM : M.mass = 1) (p : Pb) {cor nw : Pt → Bool} (deg : Nat → Nat)
    (pt inv : Pt → K) (ap : ∀ i j, i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (pt i - pt j) = 1) {Q : List Pt → Prop}
    (hQ : ∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, (nw j).toNat = c) ∧ deg c + 1 ≤ (W.filter fun j => !cor j).length)
    {u : List X} (hm : ∀ x, x ∈ u) (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat)
    {W : List Pt} {r : Req Pt L X O} {i : Pt} (h : Move K cor nw Q Late.whole none W r i) :
    let S := shamir (fun i => (nw i).toNat) deg pt inv fun _ => []
    Close 0 (gen.map fun k => some (pub k, r.fn fun _ => k))
      ((((((relay S cor (fun i r _ e => (i, r, e)) _ _).left _ _).right _ _).right _ _).absorb (handoverWide K id .give W r i)).out
        (reshWide K id cor nw Q (engine S (linBox K cor Q)
          (dealerN S cor (coinsN S u 2) (eagerBorn M p (stdBorn gen pub D mk n))))).sys) := by
  intro S
  refine (wide_done p (fun _ _ _ => rfl) hM (std_keyed gen pub D mk n) h (Le.zero_trans (Le.proto _ (masked_le hM p _))
    (lss_serves (B := linBox K cor Q) (dealerNDeals (m := 2) cor 0 _ _ (fun i => ?_) (prodF_mass _ (fun _ => unif_coins_mass hm _) _))
      (shamir_quorum ap hQ) (fun _ _ h => h) none))).congr (fun G => by simp only [stdSrc, E_map, id]) (Eqv.refl _)
  show (nw i).toNat < 2
  cases nw i <;> decide
/-- The premises of two_committees and two_committees_done hold together: two committees of three parties at degree 1 over the
integers modulo 7, with one corrupt member each. -/
theorem two_example [Mod (Fin 7) X] [Mod (Fin 7) O] (φ : (Nat → X) → O) (hφ : Lin (Fin 7) [0] φ) :
    let cor : Fin 6 → Bool := fun j => j = 0 ∨ j = 3
    let nw : Fin 6 → Bool := fun j => 3 ≤ j.val
    let pt : Fin 6 → Fin 7 := Fin.succ
    let bad : Nat → List (Fin 6) := fun c => if c = 0 then [0] else [3]
    let Q : List (Fin 6) → Prop := fun W => W = [0, 1, 2] ∨ W = [3, 4, 5]
    (∀ i, pt i ^ 5 * pt i = 1) ∧ (∀ c, (bad c).length ≤ 1) ∧ (∀ j, cor j = true → j ∈ bad (nw j).toNat) ∧
      (∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) ∧
      (∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, (nw j).toNat = c) ∧ 1 + 1 ≤ (W.filter fun j => !cor j).length) ∧
      Move (Fin 7) cor nw Q Late.whole none [0, 1, 2] ⟨(), [3, 4, 5], [0], φ⟩ 4 := by
  refine ⟨by decide, fun c => by dsimp only; split <;> decide, by decide, by decide, fun W h => ?_,
    ⟨.inl rfl, .inr rfl⟩, by decide, (by decide : ∀ j ∈ ([3, 4, 5] : List (Fin 6)), _), ⟨1, by decide⟩, ⟨(by decide : (4 : Fin 6) ∈ [3, 4, 5]), rfl⟩, ⟨rfl, hφ⟩, ⟨rfl, rfl⟩, nofun⟩
  rcases h with rfl | rfl
  · exact ⟨by decide, 0, by decide⟩
  · exact ⟨by decide, 1, by decide⟩
end Frm.Dl

namespace Frm.Key.Ecdsa
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Inv Frm.Lss Frm.Dl
variable {Pt K G In HX HY : Type} [Field K] [Mod K G]
/-- **ECDSA after a resharing between two committees**, each with its own degree, on the ordinary dealer with a uniform mask. The
records lie in K⁴ and the openings of the program in K × K × G. -/
theorem two_committees (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) {t : Nat}
    (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t) (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
    (p : PK Pt G) (nw : Pt → Bool) (deg : Nat → Nat) (x inv : Pt → K) (bad : Nat → List Pt) (hu : ∀ i, inv i * x i = 1)
    (few : ∀ c, (bad c).length ≤ deg c) (hc : ∀ j, P.cor j = true → j ∈ bad (nw j).toNat)
    (ap : ∀ i j, i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (x i - x j) = 1) (Q : List Pt → Prop)
    (hQ : ∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, (nw j).toNat = c) ∧ deg c + 1 ≤ (W.filter fun j => !P.cor j).length)
    {v : List (V K)} (hn : v.Nodup) (hm : ∀ y, y ∈ v) (T) :
    let S := fun bad => shamir (fun i => (nw i).toNat) deg x inv bad
    let F := alg (Pt := Pt) u g conv pt hs
    let Z := eagerBorn (unif v) p (stdBorn F.gen F.pub (slot u) mkSlot n)
    let σ := (((simN Pt P.cor 2 (coinsN (S fun _ => []) v 2) Z.born).left _ _).right _ _).comp (Lss.sim (S bad) P.cor _ _)
    forge P true (ecdsaVf g conv pt hs) (scheme (prg g conv pt hs) P uY (reshWide K id P.cor nw Q
        (engine (S fun _ => []) (linBox K P.cor Q) (dealerN (S fun _ => []) P.cor (coinsN (S fun _ => []) v 2) Z)))) T ≤
      cma F (ecdsaVf g conv pt hs) uY (Ev.toCma
      ((((((((((((σ.left _ _).right _ _).comp (simResh (Code.inl (K := K)) (unif v) P.cor nw Q _ _)).right _ _).comp
        (Pub.simNarrow (wide K (PK Pt G) _ id) _ _)).comp ((simStdMoved _ nw).right _ _)).left HX HY).right _ _).comp
        (simRun (prg g conv pt hs) P (linBox K P.cor Q) _ _)).comp (simStd (prg g conv pt hs) P Inv.mkSlot some n (sim g pt hs)))).absorb T)) +
      n * slotErr u t :=
  le2 rfl (by rw [Rat.zero_add]) (reshared u g conv pt hs ht P Q n hY (flip_unif hn hm) p nw (two_honest P.cor nw deg Q hQ)
    (two_layer p P.cor nw deg x inv bad hu few hc ap Q hQ hn hm) T)
end Frm.Key.Ecdsa
