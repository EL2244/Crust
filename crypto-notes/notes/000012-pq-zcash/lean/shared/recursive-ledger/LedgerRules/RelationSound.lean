import LedgerRules.GateRelation
import LedgerRules.LimbHomomorphism
import LedgerRules.OpcodeSound
/-! ROWS => RELATION, for every natural relation. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
variable {ν W : Type} [DecidableEq W] {R : Rel ν} (hN : R.Natural) {o : LedgerRules.Ops W} {ρ : Env} {cv : Nat → Dg} {dec : Dg → W} {enc : W → Dg}
include hN
theorem stm_iff (h : RealOn o ρ.c cv dec enc) (hx : ρ.x = extH o dec enc) {w pc} (e : pc.length = (R.stm cv).port.length) :
    (R.stm cv).Sat ρ w pc ↔ R.Holds o (after (evF ρ dec) vars) (dec (d4 w 169)) ((grp (pc.map w)).map dec) := by
  have inj : Function.Injective dec := fun a b e => by rw [← h.ed a, e, h.ed]
  obtain ⟨a, b, c⟩ := hN (hom h hx) vars
  unfold Stm.Sat Rel.Holds; rw [a, b, c]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [Rel.stm, List.forall_mem_flatMap, List.forall_mem_map, zeros_iff h]
  · show _ ↔ dec (V4 ρ _) = _
    rw [inj.eq_iff]; simp only [Rel.stm]; generalize R.out _ _ = t
    refine ⟨fun k => D.ext (k 0 _ rfl).symm (k 1 _ rfl).symm (k 2 _ rfl).symm (k 3 _ rfl).symm, fun k i x u => ?_⟩
    match i, u with
    | 0, rfl => exact (congrArg D.a k).symm
    | 1, rfl => exact (congrArg D.b k).symm
    | 2, rfl => exact (congrArg D.c k).symm
    | 3, rfl => exact (congrArg D.d k).symm
  · simp only [Rel.stm] at e ⊢; generalize R.port _ _ = l at e ⊢
    rw [show l.map (evF ρ dec).w = (l.map (V4 ρ)).map dec from by rw [List.map_map]; rfl, (List.map_injective_iff.2 inj).eq_iff]
    refine ⟨fun k => by rw [← k, grp_flat], fun k => ?_⟩
    rw [← List.length_map w] at e; generalize pc.map w = z at e k
    induction l generalizing z with
    | nil => exact (List.length_eq_zero_iff.1 e).symm
    | cons t l ih => match z, e, k with
      | _ :: _ :: _ :: _ :: z, e, k =>
        obtain ⟨u, v⟩ := List.cons.inj k; cases u
        rw [← ih z (by simpa [D.l] using e) v]; rfl
      | [], _, k | [_], _, k | [_, _], _, k | [_, _, _], _, k => cases k
/-- the witness, read off the assignment by the layout -/
def wit (L : Lay) (dec : Dg → W) (w : Nat → K) : Vars W UInt64 Bool := let g := fun i => ev w (L.var i)
  ⟨fun i => dec ⟨g (6 * i), g (6 * i + 1), g (6 * i + 2), g (6 * i + 3)⟩, fun i => ⟨g (6 * i + 4)⟩, fun i => g (6 * i + 5) = 1⟩
omit hN [DecidableEq W] in
theorem wit_eq (L : Lay) (w c X) : after (evF (L.env w c X) dec) vars = wit L dec w := by
  unfold after wit; congr 1; funext i; exact decide_eq_decide.2 ((bitK_one _).trans decide_eq_true_iff)
/-- for any compression function c whose graph holds the calls Lg -/
theorem rel_sound {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (h : RealOn o c cv dec enc) {ex n pc p L}
    (k : R.check cv ex n pc p L = true) {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) :
    R.Holds o (wit L dec w) (dec (d4 w 169)) ((grp (pc.map w)).map dec) := by
  simp only [Rel.check, Bool.and_eq_true, beq_iff_eq] at k
  have s := k.1.2 ▸ check_sat hL (extH o dec enc) one bk k.2 rows
  exact wit_eq L w c _ ▸ (stm_iff (ρ := L.env w c _) hN h rfl (by simpa using (congrArg List.length s.2.2).symm)).1 s
omit hN [DecidableEq W] in
theorem copies_sound {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (ed : ∀ x, enc (dec x) = x) {T cap G find w}
    (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b)) (rows : ∀ r ∈ T, r.Holds w) : ∀ (l : List (W × W)) pc gs, copies T cap G find pc gs = true → pairs l = (grp (pc.map w)).map dec →
    ∀ x ∈ l, ∃ g ∈ gs, G.Met c ((enc x.1).l ++ (enc x.2).l) fun i => ev w (g.2.var i)
  | [], _, _, _, _ => nofun
  | (a, b) :: l, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: pc, g :: gs, k, e => by
    simp only [copies, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨rfl, e1⟩ := List.cons.inj e; have e2 := (List.cons.inj e1).2; obtain rfl : b = _ := (List.cons.inj e1).1
    have s := k.1.1 ▸ check_sat hL (fun _ _ => []) one bk k.1.2 rows
    exact List.forall_mem_cons.2 ⟨⟨g, .head _, s.1, by rw [ed, ed]; exact s.2.2⟩, fun x m => (copies_sound hL ed one bk rows l pc gs k.2 e2 x m).imp fun _ z => ⟨.tail _ z.1, z.2⟩⟩
  | _ :: _, _ :: _, [], k, _ => nomatch k
  | _ :: _, [], _, _, e | _ :: _, [_], _ :: _, _, e | _ :: _, [_, _], _ :: _, _, e | _ :: _, [_, _, _], _ :: _, _, e => nomatch e
  | _ :: _, [_, _, _, _], _ :: _, _, e | _ :: _, [_, _, _, _, _], _ :: _, _, e | _ :: _, [_, _, _, _, _, _], _ :: _, _, e | _ :: _, [_, _, _, _, _, _, _], _ :: _, _, e => nomatch (List.cons.inj e).2
/-- the relation holds and each (key, message) that it shows passes G -/
theorem relG_sound {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (h : RealOn o c cv dec enc) {G ex n p L gs}
    (k : R.checkG cv G ex n p L gs = true) {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) :
    ∃ q, R.Holds o (wit L dec w) (dec (d4 w 169)) q ∧ ∀ l, pairs l = q → ∀ x ∈ l, ∃ g ∈ gs, G.Met c ((enc x.1).l ++ (enc x.2).l) fun i => ev w (g.2.var i) :=
  have k := Bool.and_eq_true_iff.1 k; ⟨_, rel_sound hN hL h k.1 one bk rows, fun l e => copies_sound hL h.ed one bk rows l _ gs k.2 e⟩
omit hN in
theorem parts_sound {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) {T cap find w}
    (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b)) (rows : ∀ r ∈ T, r.Holds w) : ∀ Gs pc gs, parts' T cap find Gs pc gs = true → Mets c Gs (pc.map w) (gs.map fun g i => ev w (g.2.var i))
  | [], pc, _, k => by cases pc; exacts [by simp [Mets], by simp [parts'] at k]
  | _ :: _, _, [], k => nomatch k
  | G :: Gs, pc, g :: gs, k => by
    simp only [parts', Bool.and_eq_true, beq_iff_eq] at k
    have s := k.1.1 ▸ check_sat hL (fun _ _ => []) one bk k.1.2 rows
    exact ⟨⟨s.1, s.2.2.trans List.map_take⟩, List.map_drop ▸ parts_sound hL one bk rows Gs _ gs k.2⟩
theorem relL_sound {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (h : RealOn o c cv dec enc) {Gs ex n p L gs}
    (k : R.checkL cv Gs ex n p L gs = true) {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) :
    ∃ q, R.Holds o (wit L dec w) (dec (d4 w 169)) q ∧ Mets c Gs (q.flatMap fun y => (enc y).l) (gs.map fun g i => ev w (g.2.var i)) := by
  have k := Bool.and_eq_true_iff.1 k
  refine ⟨_, rel_sound hN hL h k.1 one bk rows, ?_⟩
  have s := (check_sat hL (extH o dec enc) one bk (Bool.and_eq_true_iff.1 k.1).2 rows).2.2
  have t := parts_sound hL one bk rows _ _ _ k.2
  rw [← s] at t ⊢; simp only [Rel.stm, grp_flat] at t ⊢
  simp only [List.flatMap_map, h.ed, List.map_flatMap] at t ⊢; exact t
#print axioms relL_sound
#print axioms rel_sound
#print axioms relG_sound
end CompiledCircuits
