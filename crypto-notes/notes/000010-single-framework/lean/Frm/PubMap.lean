import Frm.PubMapDef
import Frm.KeyMod
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Frm.Key
variable {Pt Pb Pb' L X X' O O' A C A' C' : Type} (V : View Pb' X' O' Pb X O)
attribute [local irreducible] Dist.bind

def View.rec1 (z : Pb' × X') : Pb × X := (V.f z.1, V.pr z.2)
def View.cache (c : Cache Pb' X') : Cache Pb X := fun g => (c g).map V.rec1
def View.ent (e : Pt × Req Pt L X O × O) : Pt × Req Pt (Req Pt L X O) X' O' × O' := (e.1, V.low e.2.1, V.enc e.2.2)
theorem View.keep (c : Cache Pb' X') (g z) : (V.cache c).keep g (V.rec1 z) = V.cache (c.keep g z) := by
  unfold Cache.keep View.cache
  cases h : c g with
  | some y => simp [h]
  | none => simp only [h, Option.map_none, Option.isSome_none, Bool.false_eq_true, if_false]; funext k; unfold put; split <;> rfl
theorem View.keepO (c : Cache Pb' X') (g a) :
    keepO (V.cache c) g (a.map V.rec1) = ((keepO c g a).1.map V.f, V.cache (keepO c g a).2) := by
  cases a with
  | none => rfl
  | some z => simp only [Option.map_some, Key.keepO, V.keep]; simp [View.cache, View.rec1, Function.comp_def]
theorem View.val (c : Cache Pb' X') (x0 : X') : (V.cache c).val (V.pr x0) = fun g => V.pr (c.val x0 g) := funext fun g => by
  unfold Cache.val View.cache; cases c g <;> rfl
theorem E_mapped (S : Src Pt Pb' X' A C) (s q G) :
    ((mapSrc V.f V.pr S).hon s q).E G = (S.hon s q).E fun r => G (r.1.map V.rec1, r.2) := E_map _ _ _
theorem readAll_mapped (S : Src Pt Pb' X' A C) (i : Pt) (l : List Nat) (c : Cache Pb' X') (s : S.σ) (F) :
    ((readAll i l (V.cache c)).run (mapSrc V.f V.pr S).hon s).E F =
      ((readAll i l c).run S.hon s).E fun r => F ((r.1.1, V.cache r.1.2), r.2) := by
  induction l generalizing c s with
  | nil => exact (E_ret _ _ _ _).trans (E_ret S.hon (true, c) s fun r => F ((r.1.1, V.cache r.1.2), r.2)).symm
  | cons g l ih =>
    rw [E_readAll_cons, E_readAll_cons, E_mapped]
    refine E_congr _ fun r => ?_
    simp only [V.keepO, Option.isSome_map]; split
    · exact ih _ _
    · rfl

structure Narrowed (lo : BSt Pt Pb' (Req Pt L X O) X' O') (hi : BSt Pt Pb L X O) : Prop where
  c : hi.c = V.cache lo.c
  log : lo.log = hi.log.map V.ent
  al : lo.allowed = hi.allowed.map fun x => (x.1, V.low x.2)
variable {V} {lo : BSt Pt Pb' (Req Pt L X O) X' O'} {hi : BSt Pt Pb L X O}
theorem Narrowed.asked (h : Narrowed V lo hi) (i r) : lo.Asked i (V.low r) ↔ hi.Asked i r := by
  unfold BSt.Asked; rw [h.log]
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ⟨_, List.mem_map.2 ⟨_, hv, rfl⟩⟩⟩
  obtain ⟨⟨j, r', w⟩, he, e⟩ := List.mem_map.1 hv
  obtain rfl : j = i := congrArg (·.1) e
  obtain rfl : r' = r := congrArg (·.2.1.lab) e
  exact ⟨w, he⟩
theorem Narrowed.form (h : Narrowed V lo hi) {i r} (a : lo.Asked i r) : r = V.low r.lab := by
  obtain ⟨v, hv⟩ := a; rw [h.log] at hv
  obtain ⟨⟨j, r', w⟩, -, e⟩ := List.mem_map.1 hv
  cases e; rfl
theorem Narrowed.allowed (h : Narrowed V lo hi) (i r) : (i, V.low r) ∈ lo.allowed ↔ (i, r) ∈ hi.allowed := by
  rw [h.al]
  refine ⟨fun x => ?_, fun x => List.mem_map.2 ⟨_, x, rfl⟩⟩
  obtain ⟨⟨j, r'⟩, he, e⟩ := List.mem_map.1 x
  obtain rfl : j = i := congrArg (·.1) e
  obtain rfl : r' = r := congrArg (·.2.lab) e
  exact he

variable (V)
/-- **A change of modules is free**: F_open on a source realizes F_open on its image, for targets written in the target below. -/
theorem narrow_realizes {B' : BoxPar Pt X' O'} {B : BoxPar Pt X O} (h : V.Fits B' B) (S : Src Pt Pb' X' A C) :
    Realizes 0 ((narrow (L := L) V B.adm).on ((box B').on S)) (simNarrow V A C) ((box B).on (mapSrc V.f V.pr S)) := by
  refine Le.of_sim (fun a b => a.2.2 = b.2.2 ∧ Narrowed V a.2.1 b.2.1) (fun f f' hf _ => ?_) ?_ ?_
  · exact Rat.le_trans (le_of_eq' (E_map2 _ _ _ _)) (Rat.le_trans (E_mono _ fun s => hf ((), (⟨fun _ => none, [], []⟩, s))
      ((), (⟨fun _ => none, [], []⟩, s)) ⟨rfl, rfl, rfl, rfl⟩) (le_of_eq' (E_map2 _ _ _ _).symm))
  · rintro ⟨u, lo, s⟩ ⟨u', hi, s'⟩ q ⟨e, k⟩ f f' hf _
    dsimp only at e k; subst e
    have fn : ∀ (r : Req Pt L X O) c, (V.low r).fn (Cache.val c B'.x0) = V.enc (r.fn ((V.cache c).val B.x0)) := fun r c => by
      rw [← h.x0, V.val]; rfl
    refine Rat.le_trans (le_of_eq' (E_wrap _ _ _ _ _ _)) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
    cases q with
    | info i g =>
      refine Rat.le_trans (le_of_eq' ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (box_info _ _ _ _ _ _ _))))
        (Rat.le_trans ?_ (le_of_eq' (box_info B (mapSrc V.f V.pr S).hon hi s i g _).symm))
      rw [E_read1, E_read1, E_mapped, k.c]
      refine E_mono _ fun r => ?_
      simp only [V.keepO]; exact hf _ _ _ ⟨rfl, rfl, k.log, k.al⟩
    | opn i r =>
      refine Rat.le_trans ?_ (le_of_eq' (box_opn B (mapSrc V.f V.pr S).hon hi s i r _).symm)
      simp only [narrow]
      by_cases a : B.adm r.G r.fn
      · rw [if_pos a]
        refine Rat.le_trans (le_of_eq' ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (box_opn _ _ _ _ _ _ _)))) ?_
        by_cases c : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn
        · rw [if_pos c, if_pos ⟨h.cor ▸ c.1, c.2.1, h.Q ▸ c.2.2.1, h.adm _ _ a⟩, k.c, readAll_mapped]
          refine E_mono _ fun x => hf _ _ _ ⟨rfl, rfl, ?_, k.al⟩
          obtain ⟨⟨_ | _, d⟩, t⟩ := x
          · exact k.log
          · show _ :: lo.log = _ :: _
            rw [k.log, fn]; rfl
        · rw [if_neg c, if_neg fun x => c ⟨h.cor ▸ x.1, x.2.1, h.Q ▸ x.2.2.1, a⟩]; exact hf _ _ _ ⟨rfl, k⟩
      · rw [if_neg a, if_neg fun x => a x.2.2.2, E_ret]; exact hf _ _ _ ⟨rfl, k⟩
    | get i r =>
      refine Rat.le_trans (le_of_eq' ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (box_get _ _ _ _ _ _ _))))
        (Rat.le_trans ?_ (le_of_eq' (box_get B (mapSrc V.f V.pr S).hon hi s i r _).symm))
      by_cases c : (i, r) ∈ hi.allowed
      · simp only [if_pos c, if_pos ((k.allowed i r).2 c), View.up, fn, Option.map_some, V.dec_enc, k.c]; exact hf _ _ _ ⟨rfl, k⟩
      · simp only [if_neg c, if_neg fun x => c ((k.allowed i r).1 x)]; exact hf _ _ _ ⟨rfl, k⟩
  · rintro ⟨u, lo, s⟩ ⟨u', hi, s'⟩ q ⟨e, k⟩ f f' hf _
    dsimp only at e k; subst e
    refine Rat.le_trans ?_ (le_of_eq' (E_wrap _ _ _ _ _ _).symm)
    rcases q with e | ((_ | ⟨i, r⟩) | a)
    · exact e.elim
    · refine Rat.le_trans (le_of_eq' ((E_map2 _ _ _ _).trans (box_log _ _ _ _ _))) (Rat.le_trans ?_ (le_of_eq' ((E_run_map _ _ _ _ _).trans
        ((adv_net _ (mapSrc V.f V.pr S) _ _ _).trans (box_log B (mapSrc V.f V.pr S).hon hi s _))).symm))
      dsimp only; rw [k.log]; exact hf _ _ _ ⟨rfl, k⟩
    · refine Rat.le_trans (le_of_eq' ((E_map2 _ _ _ _).trans (box_allow _ _ _ _ _ _ _))) ?_
      simp only [simNarrow]
      by_cases c : r = V.low r.lab
      · rw [if_pos c]
        refine Rat.le_trans ?_ (le_of_eq' ((E_run_map _ _ _ _ _).trans ((adv_net _ (mapSrc V.f V.pr S) _ _ _).trans
          (box_allow B (mapSrc V.f V.pr S).hon hi s i r.lab _))).symm)
        obtain ⟨r, rfl⟩ : ∃ r', r = V.low r' := ⟨_, c⟩
        by_cases d : hi.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → hi.Asked j r
        · rw [if_pos ⟨(k.asked i r).2 d.1, fun j hj hc => (k.asked j r).2 (d.2 j hj (h.cor ▸ hc))⟩]
          exact Rat.le_trans (hf _ _ (u', (⟨hi.c, hi.log, (i, r) :: hi.allowed⟩, s)) ⟨rfl, k.c, k.log, congrArg (_ :: ·) k.al⟩) (le_of_eq' (if_pos d).symm)
        · rw [if_neg fun x => d ⟨(k.asked i r).1 x.1, fun j hj hc => (k.asked j r).1 (x.2 j hj (h.cor ▸ hc))⟩]
          exact Rat.le_trans (hf _ _ (u', (hi, s)) ⟨rfl, k⟩) (le_of_eq' (if_neg d).symm)
      · rw [if_neg c, E_ret, if_neg fun x => c (k.form x.1)]; exact hf _ _ _ ⟨rfl, k⟩
    · refine Rat.le_trans (le_of_eq' (E_map2 _ _ _ _)) (Rat.le_trans ?_ (le_of_eq' ((E_run_map _ _ _ _ _).trans
        (adv_src _ (mapSrc V.f V.pr S) a hi s _)).symm))
      exact E_mono _ fun r => hf _ _ _ ⟨rfl, k⟩

/-- Narrowing any resource that realizes the box on a source realizes the box on the mapped source, with the same error. -/
theorem narrow_of {δ : Rat} {B' : BoxPar Pt X' O'} {B : BoxPar Pt X O} (h : V.Fits B' B) {S : Src Pt Pb' X' A C}
    {R : Res (BH Pt (Req Pt L X O) X' O') (BB Pb' O') A' C'} {τ} (hR : Realizes δ R τ ((box B').on S)) :
    Realizes δ ((narrow V B.adm).on R) ((τ.right Empty Empty).comp (simNarrow V A C)) ((box B).on (mapSrc V.f V.pr S)) :=
  (hR.serial _ (narrow_realizes V h S)).mono (le_of_eq' (Rat.add_zero δ))

end Frm.Pub
