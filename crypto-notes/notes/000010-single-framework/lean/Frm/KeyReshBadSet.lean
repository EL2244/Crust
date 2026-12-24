import Frm.KeyReshBad
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb L X O K A C A' C' : Type}
attribute [local irreducible] Dist.bind

/-- After P, party j outputs public data p of the key. After T p, party i outputs other public data. P and T p call the
adversary's interface only. -/
noncomputable def split (P : Prog A C Unit) (T : Pb → Prog A C Unit) (j i : Pt) : Prog (BH Pt L X O ⊕ A) (BB Pb O ⊕ C) Bool :=
  (inR P).bind fun _ => .ask (.inl (.info j 0)) fun a => match a with
    | .inl (.pub (some p)) => (inR (T p)).bind fun _ => .ask (.inl (.info i 0)) fun a =>
        .ret (match a with | .inl (.pub (some q)) => decide (q ≠ p) | _ => false)
    | _ => .ret false
/-- In F_open, on any source, two parties never output different public data of a record. -/
theorem split_le {δ : Rat} (B : BoxPar Pt X O) (S : Src Pt Pb X A C) {R : Res (BH Pt L X O) (BB Pb O) A' C'} {σ}
    (h : Realizes δ R σ ((box B).on S)) (P T) (j i : Pt) : Ev.pr R (split P T j i) ≤ δ := by
  refine Rat.le_trans (h _ _ _ Ev.test_id) (Rat.le_trans (Rat.add_le_add_right.2 ?_) (le_of_eq' (Rat.zero_add δ)))
  let I := σ.on ((box (L := L) B).on S)
  have ad : ∀ c s q, s.2.1.c = c → ∀ r, (I.adv s q).Supp r → r.2.2.1.c = c := fun c s q o r m => by
    obtain ⟨y, a, rfl⟩ := supp_map m
    refine run_inv (fun s => s.1.c = c) (fun s q o r m => ?_) _ _ o y a
    cases q <;> obtain ⟨z, a, rfl⟩ := supp_map m
    · exact (net_cache B S s.1 s.2 _ z a).1.trans o
    · exact o
  refine le2 (E_out _ _ _) rfl (E_le_const _ Rat.le_refl fun s0 _ => ?_)
  refine le2 ((E_run_bind ..).trans (run_inR I _ _ _)) rfl (E_le_const _ Rat.le_refl fun ⟨_, t, b, s⟩ _ => ?_)
  refine le2 ((E_ask ..).trans ((E_map2 _ _ _ _).trans ((box_info B _ b s j 0 _).trans (E_read1 ..)))) rfl ?_
  refine E_le_const _ Rat.le_refl fun ⟨x, s⟩ _ => ?_
  cases x with
  | none => exact le_of_eq' (E_ret ..)
  | some x =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keep_some b.c 0 x)
    simp only [keepO, hy, Option.map_some]
    refine le2 ((E_run_bind ..).trans (run_inR I _ _ _)) rfl (E_le_const _ Rat.le_refl fun ⟨_, t', b', s'⟩ m => ?_)
    have o : b'.c = b.c.keep 0 x := run_inv (fun s : I.σ => s.2.1.c = b.c.keep 0 x) (ad _) _ _ rfl _ m
    refine le2 ((E_ask ..).trans ((E_map2 _ _ _ _).trans ((box_info B _ b' s' i 0 _).trans (E_read1 ..)))) rfl ?_
    refine E_le_const _ Rat.le_refl fun ⟨z, _⟩ _ => ?_
    cases z with
    | none => exact le_of_eq' (E_ret ..)
    | some z =>
      have ks : b'.c.keep 0 z = b'.c := keep_same _ (by rw [o, hy]; rfl)
      simp only [keepO, ks]; rw [o, hy]
      exact le2 (E_ret ..) rfl (by simp)

/-- Party i gets the mask and takes the public data q and the value d from the tags of W. -/
def feed (i : Pt) (W : List Pt) (q : Pb) (d : X) : Prog (OA Pt Pb L X O) (OC Pt Pb L X O) Unit :=
  .ask (giveMask i) fun _ => .ask (.inl (i, .take W q d)) fun _ => .ret ()

variable [CommRing K] [Mod K X] [Mod K O]
theorem split_wins (e : Code K X O) {D : Dist X} (hD : D.mass = 1) (p' : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop}
    {gen : Dist X} (hg : gen.mass = 1) (pub : X → Pb) (E mk n) {W : List Pt} (hQ : Q W) (hW : ∀ j ∈ W, cor j = true)
    {j i : Pt} (hj : nw j = false) (hi : nw i = true) (hc : cor i = false) {other : Pb → Pb} (ho : ∀ p, other p ≠ p) :
    Ev.pr (resh e D p' cor nw Q (stdSrc gen pub E mk n) L) (split (.ask (giveKey j) fun _ => .ret ()) (fun p => feed i W (other p) 0) j i) = 1 := by
  refine (re_out ..).trans ((E_map (fun k : X => ({ k := k } : SSt Pt X)) gen _).trans (Eq.trans (E_congr _ fun k => ?_) hg))
  refine (E_run_bind ..).trans ((reS_inR ..).trans ((E_ask ..).trans ((re_give ..).trans ((E_ret ..).trans ((E_ask ..).trans
    ((re_info _ _ _ _ _ _ _ _ hj _ _ _).trans ((box_info ..).trans ((E_read1 ..).trans
    ((std_key D p' gen pub E mk n _ _ List.mem_cons_self _).trans ?_)))))))))
  have k1 : ∀ y : Pb × X, Cache.keep (fun _ => none) (0 + 1) y (0 + 1) = some y := fun y => by simp [Cache.keep, put]
  simp only [keepO, k1, Option.map_some]
  refine (E_run_bind ..).trans ((reS_inR ..).trans ((E_ask ..).trans ((re_mask ..).trans ((E_ask ..).trans
    ((re_act _ _ _ _ _ _ _ _ hc _ _ _).trans ?_)))))
  simp only [step]
  refine (E_yes ⟨hi, trivial, hQ⟩ _ _ _ _ _).trans ((E_run_bind ..).trans ((lo_check ..).trans ?_))
  rw [decide_eq_true fun x y => .inl (hW x y)]
  refine (E_run_map ..).trans ((lo_inL ..).trans ((E_pubOf ..).trans ((E_read1 ..).trans
    ((lo_none _ _ _ _ _ _ List.mem_cons_self _).trans (Eq.trans (E_congr _ fun x => ?_) hD)))))
  simp only [keepO, Option.isSome_map, keep_some, if_true]
  refine (E_ret ..).trans ((E_ask ..).trans ((reS_l ..).trans ((re_hon ..).trans ?_)))
  refine (E_yes ⟨hi, rfl⟩ _ _ _ _ _).trans ((E_ret ..).trans ((E_ret ..).trans ?_))
  simp [who, put, ho]
end Frm.Key
