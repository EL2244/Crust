import Model.Lighter.StKeep2
/-! The places of a phase, one after the other. -/
namespace Lighter.StK
open Skel Sig E2E Classical Skel.Dist Skel.Prog Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
def seen (F : Fn) (r : Played) : Rat := F r.ds r.tbl (if r.ok then some (r.v, r.o, r.back) else none)
theorem E_zero' {α : Type} (d : Dist α) : d.E (fun _ => 0) = 0 := by rw [E_const, Rat.mul_zero]
theorem seen_step (F : Fn) (d : Y) (ok : Bool) (φ : Tl → Tl) (r : Played) :
    seen F ⟨d :: r.ds, r.tbl, ok && r.ok, (φ (r.v, r.o, r.back)).1, (φ (r.v, r.o, r.back)).2.1, (φ (r.v, r.o, r.back)).2.2⟩
      = seen (fun ds τ t => F (d :: ds) τ (if ok then t.map φ else none)) r := by
  unfold seen
  cases ok <;> cases r.ok <;> rfl
theorem play_cons (μ : Y) (live : Bool) (j : Nat) (p : Pos) (g : Got) (l τ) (F : Fn) :
    (K.play sb A μ live j ((p, g) :: l) τ).E (seen F) = (unif (MM.univ Y)).E fun d =>
      if (K.pointsAt A μ (fun i => g.w i + p.2.2 i) d).any fun x => (look τ x).isSome then 0 else
      (if live then .pure (g.ys, g.v) else fresh).E fun u =>
        (K.play sb A μ (live && g.o.isNone) (j + 1) l (plant (K.pointsAt A μ (fun i => g.w i + p.2.2 i) d) u.1 τ)).E
          (seen fun ds τ t => F (d :: ds) τ (if (K.select sb u.1).isSome then t.map fun t => (u.2 :: t.1,
            if live && g.o.isSome then g.o.map (j, ·) else t.2.1, if live then t.2.2 else ((p.1, p.2.1), g) :: t.2.2) else none)) := by
  rw [Layer.play, E_bind]
  refine E_congr _ fun d => ?_
  dsimp only
  by_cases c : (K.pointsAt A μ (fun i => g.w i + p.2.2 i) d).any fun x => (look τ x).isSome
  · rw [if_pos c, if_pos c]; exact E_zero_dist _
  · rw [if_neg c, if_neg c, E_bind]
    refine E_congr _ fun u => ?_
    rw [E_map]
    exact E_congr _ fun r => seen_step F d _ (fun t => (u.2 :: t.1,
      if live && g.o.isSome then g.o.map (j, ·) else t.2.1, if live then t.2.2 else ((p.1, p.2.1), g) :: t.2.2)) r
theorem out_none (s y : Nat → Int) (c : Two) (o : Option Bool) : (K.outOf s y c o).isNone = o.isNone ∧ (K.outOf s y c o).isSome = o.isSome := by
  cases o <;> exact ⟨rfl, rfl⟩
attribute [local irreducible] ysLaw gotOf trialOf unifNat
theorem play_eq (μ : Y) : ∀ (l : List Pos) (ns : List Nonce) (live : Bool) (j : Nat) (τ : Table Bytes Y) (F : Fn),
    (each (K.gotOf sb A k) ns).E (fun gs => (K.play sb A μ live j (l.zip gs) τ).E (seen F))
      = (K.chooseP sb A μ ((l.zip ns).map fun p i => K.abar A p.2.y i + p.1.2.2 i) τ).E (after K sb A k live j l ns F)
  | [], ns, live, j, τ, F => by
    simp only [List.zip_nil_left, List.map_nil, chooseP, Layer.play, E_pure]
    rw [PF.E_one (each_mass (got_mass K sb A k) _)]
    simp [after, seen, tail]
  | p :: l, [], live, j, τ, F => by
    simp only [List.zip_nil_right, List.map_nil, chooseP, E_nil, Layer.play, E_pure]
    simp [after, seen, tail]
  | p :: l, n :: ns, live, j, τ, F => by
    have u1 : (unifNat 𝐩ₙ).mass = 1 := unifNat_mass (by decide)
    have ih := play_eq μ l ns
    simp only [E_cons, List.zip_cons_cons, List.map_cons, chooseP, E_bind, play_cons]
    rw [E_congr_supp (g := fun g => (unif (MM.univ Y)).E fun d =>
      if (K.pointsAt A μ (fun i => K.abar A n.y i + p.2.2 i) d).any fun x => (look τ x).isSome then 0 else
      (if live then .pure (g.ys, g.v) else fresh).E fun u =>
        (K.chooseP sb A μ ((l.zip ns).map fun p i => K.abar A p.2.y i + p.1.2.2 i)
          (plant (K.pointsAt A μ (fun i => K.abar A n.y i + p.2.2 i) d) u.1 τ)).E (after K sb A k (live && g.o.isNone) (j + 1) l ns
          fun ds τ t => F (d :: ds) τ (if (K.select sb u.1).isSome then t.map fun t => (u.2 :: t.1,
            if live && g.o.isSome then g.o.map (j, ·) else t.2.1, if live then t.2.2 else ((p.1, p.2.1), g) :: t.2.2) else none))) fun g hg => by
        rw [got_w K sb A k hg, E_comm (each (K.gotOf sb A k) ns)]
        refine E_congr _ fun d => ?_
        split
        · exact E_zero' _
        · rw [E_comm (each (K.gotOf sb A k) ns)]
          exact E_congr _ fun u => ih _ _ _ _]
    rw [E_comm (K.gotOf sb A k n)]
    refine E_congr _ fun d => ?_
    split
    · rw [E_zero', E_zero_dist]
    · generalize K.pointsAt A μ (fun i => K.abar A n.y i + p.2.2 i) d = pts
      generalize ((l.zip ns).map fun p i => K.abar A p.2.y i + p.1.2.2 i) = ws
      rw [E_bind]
      cases live with
      | true =>
        simp only [if_true, E_pure, Bool.true_and, E_map]
        rw [E_got]
        refine E_congr _ fun ys => ?_
        cases e : K.select sb ys with
        | none =>
          simp only [e, Option.isSome_none, Bool.false_eq_true, if_false]
          refine E_congr _ fun r => ?_
          rw [after_none, after_const K sb A k _ _ _ _ fun ds τ => F (d :: ds) τ none]
        | some c =>
          simp only [e, Option.isSome_some, if_true, (out_none K _ _ _ _).1, (out_none K _ _ _ _).2]
          rw [E_comm (trialOf k ((0, 0), n, c))]
          exact E_congr _ fun r => (after_live K sb A k j p l n ns F d c r).symm
      | false =>
        simp only [Bool.false_eq_true, if_false, Bool.false_and, E_map, fresh, E_bind]
        rw [E_comm (K.gotOf sb A k n)]
        refine E_congr _ fun ys => ?_
        cases e : K.select sb ys with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, if_false]
          rw [E_congr _ fun g => E_congr _ fun v => PF.E_one u1 _, E_congr _ fun g => PF.E_one u1 _, PF.E_one (got_mass K sb A k n)]
          refine E_congr _ fun r => ?_
          rw [after_none, after_const K sb A k _ _ _ _ fun ds τ => F (d :: ds) τ none]
        | some c =>
          simp only [Option.isSome_some, if_true]
          rw [E_congr _ fun r => after_dead K sb A k j p l n ns F d c r, E_comm (K.gotOf sb A k n), E_comm (K.chooseP sb A μ ws _)]
          refine E_congr _ fun v => ?_
          rw [E_comm (K.gotOf sb A k n), E_comm (K.chooseP sb A μ ws _)]
          refine E_congr _ fun v' => ?_
          exact E_comm _ _ _
end Lighter.StK
