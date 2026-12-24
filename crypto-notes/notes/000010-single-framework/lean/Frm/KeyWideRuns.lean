import Frm.PubMapRun
import Frm.KeyWide
import Frm.KeyReshDone
import Frm.KeyReshMixed
import Frm.KeyReshBadSet
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Pub
variable {Pt Pb L X X' O A C A' C' K α : Type} [CommRing K] [Mod K X] [Mod K X'] [Mod K O] {δ : Rat}

section image
variable (K) in
/-- **The honest schedule for any target of openings**: that of handover, with r opened into O. -/
def handoverWide (pr : X' → X) (give : Pt → A) (W : List Pt) (r : Req Pt L X O) (i : Pt) :
    Hi Pt Pb L X O ((Pt × RAct Pt Pb X') ⊕ (((Req Pt (RL Pt (Req Pt L X O) X' (X' × O)) X' (X' × O) × List Pt) ⊕ (Pt ⊕ A)) ⊕ Unit))
      (Bool ⊕ ((X' × O ⊕ (Unit ⊕ C)) ⊕ List (Pt × Tg Pt Pb X'))) (Option (Pb × O)) :=
  (askAll (fun j => .inr (.inr (.inr (.inl (.inr (.inr (give j))))))) W).bind fun _ =>
  (askAll (fun j => .inr (.inr (.inr (.inl (.inr (.inl j)))))) (W ++ r.W)).bind fun _ =>
  (askAll (fun j => .inr (.inr (.inl (j, .deal W)))) W).bind fun _ =>
  .ask (.inr (.inr (.inr (.inl (.inl (rq (Code.inl (K := K)) W, W)))))) fun _ =>
  (askAll (fun j => .inr (.inr (.inl (j, .tell W)))) W).bind fun _ =>
  .ask (.inr (.inr (.inr (.inr ())))) fun a => match a with
    | .inr (.inr (.inr (.inr ((_, _, p, d) :: _)))) =>
      (askAll (fun j => .inr (.inr (.inl (j, .take W p d)))) r.W).bind fun _ =>
      (askAll (fun j => .inl (.opn j r)) r.W).bind fun _ =>
      .ask (.inr (.inr (.inr (.inl (.inl (tr true ((wide K Pb O pr).low r), r.W)))))) fun _ =>
      .ask (.inl (.info i 0)) fun a => .ask (.inl (.get i r)) fun b =>
        .ret (match a, b with | .inl (.pub (some p)), .inl (.val (some v)) => some (p, v) | _, _ => none)
    | _ => .ret none

variable {pr : X' → X} {D : Dist X'} (p : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop} {S : Src Pt Pb X' A C} {r : Req Pt L X O}
theorem handover_alike (give : Pt → A) (W : List Pt) (i : Pt) (hr : Lin K r.G r.fn) (R) :
    Alike (· ≤ ·) (wide K Pb O pr) (Lin K) R (fun a a' => a = a'.map fun z => (z.1, z.2.2))
      (handoverWide (C := C) K pr give W r i) (handover give (Code.inl (K := K)) W ((wide K Pb O pr).low r) i) := by
  refine (Alike.allAdv mono_le _).bind fun _ _ _ => (Alike.allAdv mono_le _).bind fun _ _ _ => (Alike.allAdv mono_le _).bind fun _ _ _ =>
    Alike.adv mono_le fun _ => (Alike.allAdv mono_le _).bind fun _ _ _ => Alike.adv mono_le fun y => ?_
  rcases y with _ | _ | _ | ⟨⟨_, _, p, d⟩, _⟩
  · exact .ret rfl
  · exact .ret rfl
  · exact .ret rfl
  refine (Alike.allAdv mono_le _).bind fun _ _ _ => (Alike.allOpn mono_le hr _).bind fun _ _ _ => Alike.adv mono_le fun _ =>
    Alike.hon mono_le rfl fun a => Alike.hon mono_le rfl fun b => .ret ?_
  rcases a with (_ | _) | _ | _ <;> rcases b with _ | _ | (_ | _) <;> rfl

/-- **A resharing for any target completes on any MPC layer R that delivers under a network ν**: the new party outputs the public
data of the key and the value of the map on the key. -/
theorem wide_done (hp : ∀ a b (r : K), pr (a + Mod.smul r b) = pr a + Mod.smul r (pr b)) (hD : D.mass = 1) {give key has}
    (hS : Keyed S give key has) {quo cap W i} (h : Move K cor nw Q quo cap W r i)
    {R : Res (BH Pt (RL Pt (Req Pt L X O) X' (X' × O)) X' (X' × O)) (BB Pb (X' × O)) A' C'} {ν}
    (hν : Le δ ((Arr.fair (linBox K cor Q) quo cap).on ((masked D p).on S)) (Simu.on ν R)) :
    Close δ (S.init.map fun s => some ((key s).1, r.fn fun _ => pr (key s).2))
      (((((ν.left _ _).right _ _).right _ _).absorb (handoverWide K pr give W r i)).out (reshWide K pr cor nw Q R).sys) := fun g t => by
  have a := (reshare_done (Code.inl (K := K)) hD p hS (r := (wide K Pb O pr).low r)
    ⟨h.ok, h.old, h.new, h.one, h.hon, ⟨h.lin.1, (wide_fits hp cor Q).adm _ _ h.lin.2⟩, h.quo, h.cap⟩ hν)
    (fun x => g (x.map fun z => (z.1, z.2.2))) fun _ => t _
  rw [E_map, ← out_absorb] at a
  have b := (handover_alike (pr := pr) give W i (h.lin.1 ▸ h.lin.2) _).out mono_le (g := g)
    (g' := fun x => g (x.map fun z => (z.1, z.2.2))) (R := ((ν.left _ _).right _ _).on (withResh (Code.inl (K := K)) cor nw Q R))
    fun _ _ e => e ▸ Rat.le_refl
  have c := commute (narrow (wide K Pb O pr) (Lin K)) ((ν.left _ _).right _ _) (withResh (Code.inl (K := K)) cor nw Q R) _
    (handoverWide K pr give W r i) g t
  rw [Rat.add_zero, out_absorb] at c
  rw [E_map]
  exact Rat.le_trans a (Rat.add_le_add_right.2 (Rat.le_trans b c))

/-- **A set with honest members of both groups gets no value of a map on the key, for any target**, up to the error of the MPC
layer. -/
theorem mixed_silent {R : Res (BH Pt (RL Pt (Req Pt L X O) X' (X' × O)) X' (X' × O)) (BB Pb (X' × O)) A' C'} {σ}
    (h : Realizes δ R σ ((box (linBox K cor Q)).on ((masked D p).on S))) (hG : 0 ∈ r.G) {a b : Pt}
    (ha : a ∈ r.W ∧ cor a = false ∧ nw a = false) (hb : b ∈ r.W ∧ cor b = false ∧ nw b = true) (T : Prog _ _ α) (i : Pt) :
    Ev.pr (reshWide K pr cor nw Q R) (thenGet T i r) ≤ δ := by
  obtain ⟨T', k⟩ := exists_alike (V := wide K Pb O pr) (adm := Lin K) (R := withResh (Code.inl (K := K)) cor nw Q R) mono_ge T
  refine Rat.le_trans (Alike.out mono_ge (ρ := Eq) (T' := thenGet T' i ((wide K Pb O pr).low r))
    (k.bind fun _ _ _ => Alike.hon mono_ge rfl fun y => .ret ?_) fun _ _ e => e ▸ Rat.le_refl)
    (silent_code Code.inl D p cor nw Q S h (r := (wide K Pb O pr).low r) hG ha hb T' i)
  rcases y with _ | _ | (_ | _) <;> rfl
end image

/-- The resharing for any target over F_open on S beside a mask with the distribution D. -/
noncomputable abbrev reshOn (K O L : Type) [CommRing K] [Mod K X] [Mod K O] (D : Dist X) (p : Pb) (cor nw : Pt → Bool)
    (Q : List Pt → Prop) (S : Src Pt Pb X A C) :=
  reshWide (L := L) (O := O) K id cor nw Q ((box (linBox K cor Q)).on ((masked D p).on S))

section masks
variable {β : Rat} {D gen E : Dist X} {p p' : Pb} {cor nw : Pt → Bool} {Q : List Pt → Prop} {mk : List Pt → Pb} {n : Nat}
  {W : List Pt} {i : Pt} (hQ : Q W) (hi : i ∈ W) (hc : cor i = false) (ho : ∀ j ∈ W, cor j = false → nw j = false) (l : L)
variable (K) in
/-- The parties in l get the key and request r, and then r is delivered to i. -/
def openWide (i : Pt) (r : Req Pt L X O) :
    List Pt → Hi Pt Pb L X O (OA Pt Pb (Req Pt L X O) X (X × O)) (OC Pt Pb (Req Pt L X O) X (X × O)) Unit
  | [] => .ask (.inr (.inr (.inr (.inl (.inl (.allow i (tr false ((wide K Pb O id).low r)))))))) fun _ => .ret ()
  | j :: l => .ask (.inr (.inr (giveKey j))) fun _ => .ask (.inl (.opn j r)) fun _ => openWide i r l
theorem open_alike {r : Req Pt L X O} (hr : Lin K r.G r.fn) (R) :
    ∀ l, Alike (· ≤ ·) (wide K Pb O id) (Lin K) R Eq (openWide K i r l) (openBy i ((wide K Pb O id).low r) l)
  | [] => Alike.adv mono_le fun _ => .ret rfl
  | _ :: l => Alike.adv mono_le fun _ => Alike.hon mono_le (if_pos hr) fun _ => open_alike hr R l
include hQ hi hc ho l
/-- **The mask must hide the key, for any target.** If a linear map f vanishes on the mask, and each value of f x has probability
at most β, then every simulator for the resharing errs by at least 1 − β. -/
theorem mask_needed (hg : gen.mass = 1) (hD : D.mass = 1) {f : X → O}
    (hf : ∀ a b (r : K), f (a + Mod.smul r b) = f a + Mod.smul r (f b)) (h0 : ∀ x, D.Supp x → f x = 0)
    (hβ : ∀ y, gen.Pr (fun k => decide (f k = y)) ≤ β) (σ)
    (h : Realizes δ (reshOn K O L D p' cor nw Q (hidden gen p E mk n)) σ
      ((box (linBox K cor Q)).on (movedT nw (hidden gen p E mk n)))) :
    1 - β ≤ δ := by
  let r : Req Pt L X O := ⟨l, W, [0], fun v => f (v 0)⟩
  have hr : Lin K r.G r.fn := ⟨fun a b r => hf _ _ r, fun a b h => congrArg f (h 0 (by simp [r]))⟩
  let P := peek (Pb := Pb) (L := Req Pt L X O) (Code.inl (K := K)) (fun x => ((0 : X), f x)) i W
  have a := guess_le _ gen p E mk n (h.trans ((moved_std gen _ _ mk n nw).under _)) hβ ((inR P).map (·.2)) (openWide K i r W) i (r := r) rfl
  have b := peek_wins (Code.inl (K := K)) D p' cor nw Q gen (fun _ => p) (fun _ => E) mk n hg hD (f := fun x => ((0 : X), f x))
    (fun a b r => Prod.ext (by show (0 : X) = 0 + Mod.smul r 0; rw [Lss.smul_zero, add_zero K]) (hf a b r))
    (fun x m => congrArg (_, ·) (h0 x m)) hQ hi hc ho r
  have c : Alike (· ≤ ·) (wide K Pb O id) (Lin K) (resh (Code.inl (K := K)) D p' cor nw Q (hidden gen p E mk n) (Req Pt L X O))
      (fun a a' => a' = true → a = true) (guess ((inR P).map (·.2)) (openWide K i r W) i r)
      (guess P (openBy i ((wide K Pb O id).low r) W) i ((wide K Pb O id).low r)) := by
    refine Alike.bind (ρ := fun y y' => y = y'.2) (fun s G G' w => ?_) fun y y' e => (open_alike hr _ W).bind fun _ _ _ =>
      Alike.hon mono_le rfl fun a => ?_
    · refine le2 rfl ((run_inR _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (run_inR _ _ _ _).symm)) ?_
      exact Alike.inR mono_le P s (fun x => G (x.1.2, x.2)) G' fun _ _ t e => e ▸ w _ _ t rfl
    rcases a with (_ | _) | _ | _
    · exact .ret id
    · refine Alike.hon mono_le rfl fun b => .ret ?_
      rcases b with _ | _ | (_ | v)
      · exact id
      · exact id
      · exact id
      · exact fun x => _root_.decide_eq_true ((congrArg Prod.snd (@_root_.of_decide_eq_true (v = y') (propDecidable _) x)).trans e.symm)
    · exact .ret id
    · exact .ret id
  have d := c.out mono_le (g := fun b => ind (id b)) (g' := fun b => ind (id b)) fun a a' w => by
    cases a'
    · exact ind_nonneg _
    · rw [w rfl]; exact Rat.le_refl
  have := Rat.le_trans (le2 b.symm rfl d) a
  grind
end masks

section twice
variable {p p' : Pb} {cor nw : Pt → Bool} {Q : List Pt → Prop} {mk : List Pt → Pb} {n : Nat}
  {W : List Pt} {i : Pt} (hQ : Q W) (hi : i ∈ W) (hc : cor i = false) (ho : ∀ j ∈ W, cor j = false → nw j = false) (l : L)
include hQ hi hc ho l
/-- **One mask for two keys, for any target**: let the linear map φ tell the elements of u apart. For two independent keys
uniform on u, the adversary learns φ of their difference, and every simulator errs by at least 1 − 1/|u|. -/
theorem mask_twice {M : Dist X} (hM : M.mass = 1) {φ : X → O} (hφ : ∀ a b (r : K), φ (a + Mod.smul r b) = φ a + Mod.smul r (φ b))
    {u : List X} (hn : u.Nodup) (hu : u ≠ []) (inj : ∀ a ∈ u, ∀ b ∈ u, φ a = φ b → a = b) (E : Dist (X × X)) (σ)
    (h : Realizes δ (reshOn K O L (M.map fun m => (m, m)) p' cor nw Q
        (hidden ((unif u).bind fun a => (unif u).map fun b => (a, b)) p E mk n)) σ
      ((box (linBox K cor Q)).on (movedT nw (hidden ((unif u).bind fun a => (unif u).map fun b => (a, b)) p E mk n)))) :
    1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine mask_needed (f := fun z => φ (sub K z.1 z.2)) hQ hi hc ho l
    (mass_bind_supp (mass_unif hu) fun _ _ => (Unif.map_mass _ _).trans (mass_unif hu)) ((Unif.map_mass _ _).trans hM)
    (fun a b r => ?_) (fun x m => ?_) (fun y => ?_) σ h
  · rw [← hφ]
    exact congrArg φ ((rq_lin (L := Unit) (Pt := Unit) (Code.id (K := K) (X := X)) []).lin
      (fun g => if g = 0 then a.2 else a.1) (fun g => if g = 0 then b.2 else b.1) r)
  · obtain ⟨z, -, rfl⟩ := supp_map m
    have : sub K z z = 0 := by have := add_sub (K := K) 0 z; rwa [Mod.zero_add (K := K)] at this
    show φ (sub K z z) = 0
    rw [this]
    refine add_cancel K (c := φ 0) ?_
    have := hφ 0 0 1
    rw [Mod.one_smul, Mod.one_smul, Mod.zero_add (K := K)] at this
    exact this.symm.trans (Mod.zero_add (K := K) _).symm
  · refine le2 ((E_bind _ _ _).trans (E_congr _ fun a => E_map _ _ _)) rfl (E_le_const _ (inv_nonneg' Rat.natCast_nonneg) fun a _ => ?_)
    refine unif_inj hn (f := fun b => φ (sub K a b)) (fun b mb b' mb' v => inj b mb b' mb' ?_) y
    have s : ∀ b, φ (sub K a b) = sub K (φ a) (φ b) := fun b => hφ _ _ _
    rw [← sub_sub (K := K) (φ a) (φ b), ← s, v, s, sub_sub]
end twice

/-- **A set with no honest member, for any target.** If a set W in Q has corrupt members only, a new party takes false public data
for the key, and every simulator, for F_open on any source, errs by 1. -/
theorem corrupt_set {D : Dist X} (hD : D.mass = 1) (p' : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop}
    {gen : Dist X} (hg : gen.mass = 1) (pub : X → Pb) (E mk n) {W : List Pt} (hQ : Q W) (hW : ∀ j ∈ W, cor j = true)
    {j i : Pt} (hj : nw j = false) (hi : nw i = true) (hc : cor i = false) {other : Pb → Pb} (ho : ∀ p, other p ≠ p)
    (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (σ)
    (h : Realizes δ (reshOn K O L D p' cor nw Q (stdSrc gen pub E mk n)) σ ((box B).on S)) : 1 ≤ δ := by
  refine Rat.le_trans (le2 (split_wins (L := Req Pt L X O) (Code.inl (K := K) (G := O)) hD p' hg pub E mk n hQ hW hj hi hc ho).symm rfl ?_)
    (split_le B S h (inR (.ask (giveKey j) fun _ => .ret ())) (fun p => inR (feed i W (other p) 0)) j i)
  refine Alike.out mono_le (ρ := Eq) ((Alike.inR mono_le _).bind fun _ _ _ => Alike.hon mono_le rfl fun a => ?_) fun _ _ e => e ▸ Rat.le_refl
  rcases a with (_ | _) | _ | _
  · exact .ret rfl
  · refine (Alike.inR mono_le _).bind fun _ _ _ => Alike.hon mono_le rfl fun b => .ret ?_
    rcases b with (_ | _) | _ | _ <;> rfl
  · exact .ret rfl
  · exact .ret rfl

end Frm.Key
