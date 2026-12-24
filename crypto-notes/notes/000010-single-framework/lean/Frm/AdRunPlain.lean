import Frm.AdMutEng
import Frm.AdPlainMain
import Frm.AdWallMain
import Frm.AdEngInst
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Ad.Eng
set_option linter.unusedSectionVars false
variable {K Pt L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} {φ : X → O} {μ : Dist X}
  {D : Dist (Hid Pt X)} {δ : Rat}

theorem read_c1 (x : X) (i : Pt) (g : Nat) (G) : ((read1 (c1 φ x) i g).run (kst Pt φ) x).E G =
    G ((if g = 0 then some (φ x) else none, c1 φ x), x) := by
  by_cases e : g = 0
  · subst e; rw [E_read, keep1, c1_0]; rfl
  · simp only [read1, kst, Prog.run, E_bind, E_pure, e, if_false]
theorem all_c1 (x : X) (i : Pt) : ∀ (l : List Nat) (G), ((readAll i l (c1 φ x)).run (kst Pt φ) x).E G =
    G ((decide (∀ g ∈ l, g = 0), c1 φ x), x)
  | [], G => by simp only [readAll, E_ret]; simp
  | g :: l, G => by
    rw [readAll, E_run_bind, read_c1]
    by_cases e : g = 0
    · simp only [e, if_true, Option.isSome_some, all_c1 x i l]; simp
    · simp only [e, if_false, Option.isSome_none, Bool.false_eq_true, E_ret]; simp [e]
theorem share_fix1 (hm : S.m = 1) {z : Z Pt O L X O} {x} (hc : z.c = c1 φ x) (f : List Pt) : S.share (z.fix f (c1 φ x)) = S.share z := by
  funext g i
  by_cases e : g = 0
  · subst e; simp only [Sch.share, Z.fix, hc, c1_0, Option.isSome_some, if_true]
  · simp only [Sch.share, Z.fix, Sch.cut, hm, show ¬ g < 1 by omega, if_false, add_s0]
/-- With one record, read before any corruption, the two dealers of part (a) give the same shares. -/
theorem after_plain (hm : S.m = 1) (hB : BoxPar.Reads B) :
    After 0 (engine (L := L) S B D (keyed Pt φ μ)) (plain S B D (keyed Pt φ μ) fun x _ => x) := fun i k g hg => by
  rw [real_out, Rat.add_zero]
  show _ ≤ ((((D.bind fun u => μ.map fun s => (({ sh := S.deal (fun _ => s) u } : PZ Pt O L X O), s)).map
    fun s => (([] : List Pt), s)).bind ((Prog.ask (.inl (.inl (.info i 0))) k).run (realP (keyed Pt φ μ) S B))).map Prod.fst).E g
  simp only [E_map, E_bind]
  refine E_mono _ fun u => E_mono _ fun x => ?_
  rw [E_ask, E_ask, re_info, realP_hon, plainH, E_run_map]
  refine Rat.le_trans ?_ (le_of_eq' (E_read _ _ _ _).symm)
  simp only [keep0, c1_0, Option.map_some]
  refine run_sim (st := realS (keyed Pt φ μ) S B) (st' := realP (keyed Pt φ μ) S B)
    (fun s t => s.2.2 = x ∧ s.2.1.c = c1 φ x ∧ t = (s.1, ⟨c1 φ x, S.share s.2.1, s.2.1.tags, s.2.1.got⟩, x))
    (fun ⟨c, z, _⟩ _ q ⟨e1, hc, e2⟩ f f' h _ => ?a) _ _ _ ⟨rfl, rfl, ?b⟩ _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => (hg _).1
  rotate_left
  · cases e1; cases e2
    dsimp only at hc
    rcases q with (q | j) | (q | e) | ⟨⟩
    · rw [realS_hon, realP_hon]
      cases q with
      | info j n =>
        simp only [engH, plainH, E_run_map, hc, read_c1]
        exact h _ _ _ ⟨rfl, rfl, by rw [share_fix1 hm hc]; rfl⟩
      | get j r => simp only [engH, plainH, E_ret]; exact h _ _ _ ⟨rfl, hc, rfl⟩
      | opn j r =>
        simp only [engH, plainH]
        split
        · next a =>
          simp only [E_run_map, hc, all_c1]
          refine h _ _ _ ⟨rfl, rfl, ?_⟩
          have := share_fix1 (S := S) hm hc c
          have e : (r.fn fun g => if g ∈ r.G then S.share z g j else 0) = r.fn (S.share z · j) := hB _ _ a.2.2.2 _ _ fun g m => if_pos m
          simp only [this, e]
          exact congrArg (fun s => (c, (⟨c1 φ _, s, _, _⟩ : PZ Pt O L X O), _)) this.symm
        · simp only [E_ret]; exact h _ _ _ ⟨rfl, hc, rfl⟩
    · rw [realS_fall, realP_fall, E_map, E_map]; split
      · rw [E_pure, E_pure]; exact h _ _ _ ⟨rfl, hc, rfl⟩
      · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
    · rw [realS_net, realP_net]; exact h _ _ _ ⟨rfl, hc, rfl⟩
    · exact e.elim
    · rw [realS_who, realP_who]; exact h _ _ _ ⟨rfl, hc, rfl⟩
  · refine congrArg (fun s => (([] : List Pt), (⟨c1 φ x, s, [], fun _ => []⟩ : PZ Pt O L X O), x)) (funext fun g => funext fun j => ?_)
    by_cases e : g = 0
    · subst e; simp only [Sch.deal, Sch.share, zOf, Sch.cut, Cache.val, c1_0, Option.map_some, Option.getD_some]
    · simp only [Sch.deal, Sch.share, zOf, Sch.cut, hm, show ¬ g < 1 by omega, if_false]
theorem After.trans {A C : Type} {R R' R'' : Res (BH Pt L X O ⊕ Pt) (BB O O ⊕ Unit) A C} (h : After 0 R R') (h' : Le δ R' R'') :
    After δ R R'' := fun i k => ((h i k).trans (h' _ _)).mono (le_of_eq' (Rat.zero_add _))

variable {d : Nat}
/-- **On an ordinary dealer, sets of 2d members defeat every simulator.** -/
theorem two_d_plain {K : Type} [Field K] [Mod K X] [Mod K O] {pt inv : Pt → K} (hu : ∀ i, inv i * pt i = 1)
    (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {xs : List X} (hx : xs ≠ []) {W : List Pt} (hn : W.Nodup) (h1 : 1 ≤ d)
    (hW : W.length = 2 * d) (lin : Lin K [0] fun v => φ (v 0)) {Δ : O} (hΔ : Δ ≠ 0) (l : L) (σ : Sg Pt L X O) :
    let B : BoxPar Pt X O := ⟨fun _ => false, fun W => W.Nodup ∧ 2 * d ≤ W.length, fun G φ => Lin K G φ ∧ ∀ g ∈ G, g < 1, 0⟩
    Realizes δ (plain (shamir X O pt inv d 1) B (uniform xs pt d 1) (keyed Pt φ (unif xs)) fun x _ => x) σ
      (boxA (·.length ≤ d) B (keyed Pt φ (unif xs))) → 1 ≤ δ := fun h =>
  two_d_of hu hd Nat.one_pos hx hn h1 hW lin hΔ l σ ((after_plain rfl (by exact fun _ _ a => a.1.reads)).trans h)

end Frm.Ad.Mut
