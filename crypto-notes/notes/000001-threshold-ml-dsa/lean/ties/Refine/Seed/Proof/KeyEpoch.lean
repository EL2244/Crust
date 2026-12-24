import Refine.Seed.Proof.BatchTop.Frame
import Refine.Seed.Statement.KeyEpoch
import Refine.Seed.Proof.KeyForms
import Seed.Proof.KeyLayout

/-! # The code's list of keys, with values indexed by view -/

noncomputable section
namespace Refine.Seed.KeyEpoch.Proof

open Classical varve Refine.Seed.Batch
open Refine.Seed.Batch.Proof (square_some plan_fits)
open _root_.Seed.Keys (Vec app rho)
open _root_.Seed.Phase (Kinds Slot KeyV KeyPoints KeyCols Keyed Keyish Laid keyEntries keyForms keySolve keyCover
  keyedViews printed printedSquares valsOf intt uncut cut mem_keyedViews)
open _root_.Seed.Setup (unsign unpackLow)
open _root_.Seed.Timelock (Kem)
open Refine.Seed.Session.Proof (getD_drop)
open KeyForms (On Coded matrixOf chunk entry placed invNtt)
open KeyForms.Proof (chunk_at chunk_lt mem_ranks rooted_sq keysList_eq pairAt lin_add ntts_eq ntts_length ntt_inv
  slot_of)
open LockTop (ntts)

/-! ## Numbers -/
section Numbers
variable {n k : ℕ} (u : Fin n)
theorem value_inl (x : Fin 8224) : (valueAt n (u, .inl x)).val = 8224 * u.val + x.val := Nat.add_comm _ _
theorem value_inr (l : Fin 44) : (valueAt n (u, .inr l)).val = n * 8224 + (44 * u.val + l.val) :=
  congrArg (n * 8224 + ·) (Nat.add_comm _ _)
theorem flat_at (g : Fin n × Fin k → F) (i) : flat g i = g (finProdFinEquiv.symm i) := rfl
theorem flat_back (g : Fin (n * k) → F) (q) : flat.symm g q = g (finProdFinEquiv q) := rfl
theorem values_at (a : KeyV (Fin n) → F) (i) : values a i = a ((valueAt n).symm i) := rfl
theorem values_back (a : Fin (n * 8268) → F) (v) : values.symm a v = a (valueAt n v) := rfl
theorem chunk_flat (g : Fin n × Fin k → F) : chunk k (List.ofFn (flat g)) u.val = fun x => g (u, x) := funext fun x => by
  rw [chunk_at _ x (chunk_lt u.isLt x), flat_at, ← finProdFinEquiv.symm_apply_apply (u, x)]
  exact congrArg (fun i => g (finProdFinEquiv.symm i)) (Fin.ext (Nat.add_comm _ _))
theorem chunk_values (a : KeyV (Fin n) → F) : chunk 8224 (List.ofFn (values a)) u.val = (valsOf a u).1 :=
    funext fun x => by
  rw [chunk_at _ x ((chunk_lt u.isLt x).trans_le (Nat.mul_le_mul_left _ (by norm_num))), values_at]
  exact congrArg a ((Equiv.symm_apply_eq _).2 (Fin.ext (value_inl u x).symm))
theorem sq_val (f : ℕ) (x : Fin 8224) :
    (printedSquares n f (u, x)).1.val = (8224 * u.val + x.val) / _root_.Seed.Phase.widthOf f (n * 8224) ∧
      (printedSquares n f (u, x)).2.val = (8224 * u.val + x.val) % _root_.Seed.Phase.widthOf f (n * 8224) :=
  ⟨congrArg (· / _root_.Seed.Phase.widthOf f (n * 8224)) (Nat.add_comm _ _),
    congrArg (· % _root_.Seed.Phase.widthOf f (n * 8224)) (Nat.add_comm _ _)⟩
end Numbers
theorem numbers : Numbers := fun _ u => ⟨value_inl u, value_inr u, fun _ g x => congrFun (chunk_flat u g) x⟩

/-! ## Squares and ranks -/
variable {st : setup.Setup} (H : Calls) (y : Fin (st.f.val + 1) × KeyCols (keys st) st.f.val → F)
theorem square_at (u : Fin (keys st)) (x : Fin 8224) :
    square st (printedSquares (keys st) st.f.val (u, x)) = some (valueAt _ (u, .inl x)) := by
  obtain ⟨s, s1, s2, s3⟩ := slot_of (chunk_lt u.isLt x)
  obtain ⟨e1, e2⟩ := sq_val u st.f.val x
  rw [show printedSquares (keys st) st.f.val (u, x) = s from Prod.ext (Fin.ext (e1.trans s1.symm))
    (Fin.ext (e2.trans s2.symm)), s3]
  exact congrArg some (Fin.ext (value_inl u x).symm)
theorem square_eq (s) : (square st s).map (valueAt _).symm = Function.extend (printedSquares (keys st) st.f.val)
    (fun q => some (q.1, .inl q.2)) (fun _ => none) s := by
  by_cases c : ∃ q, printedSquares (keys st) st.f.val q = s
  · obtain ⟨⟨u, x⟩, rfl⟩ := c
    rw [(printedSquares _ _).injective.extend_apply, square_at, Option.map_some, Equiv.symm_apply_apply]
  · rw [Function.extend_apply' _ _ _ c, Option.map_eq_none_iff]
    by_contra e
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨v1, v2⟩ := square_some hv
    have lt : s.2.val < _root_.Seed.Phase.widthOf st.f.val (keys st * 8224) := s.2.isLt
    let u : Fin (keys st) := ⟨v.val / 8224, (Nat.div_lt_iff_lt_mul (by norm_num)).2 v2⟩
    obtain ⟨e1, e2⟩ := sq_val u st.f.val ⟨v.val % 8224, Nat.mod_lt _ (by norm_num)⟩
    rw [show 8224 * u.val + v.val % 8224 = s.2.val + _root_.Seed.Phase.widthOf st.f.val (keys st * 8224) * s.1.val from
      (Nat.div_add_mod _ _).trans (v1.trans (by rw [Nat.add_comm, Nat.mul_comm]; rfl))] at e1 e2
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add] at e1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt] at e2
    exact c ⟨_, Prod.ext (Fin.ext e1) (Fin.ext e2)⟩
theorem chunk_squares (u : Fin (keys st)) : chunk 8224 (squaresList (st := st) y) u.val =
    fun x => y (printedSquares (keys st) st.f.val (u, x)) := funext fun x => by
  have hi := chunk_lt u.isLt x
  obtain ⟨e1, e2⟩ := sq_val u st.f.val x
  have a := (printedSquares (keys st) st.f.val (u, x)).1.isLt
  have b := (printedSquares (keys st) st.f.val (u, x)).2.isLt
  rw [e1] at a
  rw [e2] at b
  unfold chunk squaresList listAt
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]),
    List.getElem_map, List.getElem_range, dif_pos ⟨a, b⟩]
  exact congrArg y (Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm))
theorem keyed_iff (u : Fin (keys st)) : u.val ∈ ranks (st := st) y ↔ Keyed (printedSquares (keys st) st.f.val) y u := by
  refine (mem_ranks (st := st) y).trans ?_
  rw [and_iff_right u.isLt, chunk_squares y u]
  exact ⟨fun h => ⟨h.1, h.sq⟩, fun ⟨h, a, ha⟩ => by rw [ha] at h ⊢; exact (rooted_sq a).2 h⟩
theorem ranks_eq : ranks (st := st) y = (keyedViews y).map Fin.val := by
  have e : List.range (keys st) = (List.finRange (keys st)).map Fin.val :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have m : ∀ u : Fin (keys st), u.val ∈ ranks (st := st) y ↔ _ := fun u => List.mem_filter
  refine (congrArg (List.filter _) e).trans (List.filter_map.trans
    (congrArg (List.map _) (List.filter_congr fun u _ => Bool.eq_iff_iff.2 ?_)))
  exact ((and_iff_right (List.mem_range.2 u.isLt)).symm.trans ((m u).symm.trans (keyed_iff y u))).trans
    decide_eq_true_iff.symm
theorem ranks_length : (ranks (st := st) y).length = (keyedViews y).length := by rw [ranks_eq y, List.length_map]
theorem ranks_idx (u : Fin (keys st)) : (ranks (st := st) y).idxOf u.val = (keyedViews y).idxOf u := by
  rw [ranks_eq y, List.idxOf, List.findIdx_map]
  exact congrArg (List.findIdx · _) (funext fun v => Bool.eq_iff_iff.2 (by simp [Fin.ext_iff]))
variable (o : Fin (st.f.val + 1) × KeyCols (keys st) st.f.val → F)
theorem listAt_eq : listAt (st := st) (keysWidth (st := st) y) ((ranks (st := st) y).length * 1229) o =
    (List.range ((keyedViews y).length * 1229)).map (uncut ((keyedViews y).length * 1229) o) := by
  unfold keysWidth
  rw [ranks_length y]; rfl

/-! ## Solver and cover -/
theorem entry_keyed {u : Fin (keys st)} (c : Keyed (printedSquares (keys st) st.f.val) y u) {i : ℕ} (hi : i < 1229) :
    (entry (st := st) y o u.val).getD i 0 =
      uncut ((keyedViews y).length * 1229) o (1229 * (keyedViews y).idxOf u + i) := by
  have lt := List.idxOf_lt_length_of_mem ((mem_keyedViews y).2 c)
  refine (getD_drop _ _ _).trans ?_
  rw [ranks_idx y u, listAt_eq y o, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range]
theorem entry_none {u : Fin (keys st)} (c : ¬ Keyed (printedSquares (keys st) st.f.val) y u) (i : ℕ) :
    (entry (st := st) y o u.val).getD i 0 = 0 := by
  refine (getD_drop _ _ _).trans ?_
  rw [ranks_idx y u, listAt_eq y o, List.idxOf_eq_length fun e => c ((mem_keyedViews y).1 e)]
  exact List.getD_eq_default _ _ (by rw [List.length_map, List.length_range]; omega)
theorem placed_value (y : Slot (types st) → F) (ω z) (u : Fin (keys st)) (x : Fin 8224) :
    placed y ω z (valueAt _ (u, .inl x)) =
      if u.val ∈ ranks y then unsign (chunk 8224 (squaresList y) u.val) (z u.val) x else 0 := by
  have := x.isLt
  rw [placed, value_inl, if_pos (chunk_lt u.isLt x), show (8224 * u.val + x.val) / 8224 = u.val by omega,
    show Fin.ofNat 8224 (8224 * u.val + x.val) = x from Fin.ext (by rw [Fin.val_ofNat]; omega)]
theorem placed_digit (y : Slot (types st) → F) (ω : Fin (keys st) × Fin 44 → F) (z) (u : Fin (keys st)) (l : Fin 44) :
    placed y (flat ω) z (valueAt _ (u, .inr l)) = ω (u, l) := by
  rw [placed, value_inr, if_neg (by omega), Nat.add_sub_cancel_left]
  exact congrFun (chunk_flat u ω) l
theorem placed_eq (ω : Fin (keys st) × Fin 44 → F) (z) (z' : Fin (keys st) → Fin 2 → Vec)
    (e : ∀ u, Keyed (printedSquares (keys st) st.f.val) y u → z u.val = z' u) (v : KeyV (Fin (keys st))) :
    placed (st := st) y (flat ω) z (valueAt _ v) = v.2.elim (if Keyed (printedSquares (keys st) st.f.val) y v.1 then
      unsign (fun x => y (printedSquares (keys st) st.f.val (v.1, x))) (z' v.1) else 0) fun l => ω (v.1, l) := by
  obtain ⟨u, x | l⟩ := v
  · refine (placed_value y _ z u x).trans ?_
    rw [Sum.elim_inl, chunk_squares y u]
    by_cases c : Keyed (printedSquares (keys st) st.f.val) y u
    · rw [if_pos ((keyed_iff y u).2 c), if_pos c, e u c]
    · rw [if_neg (mt (keyed_iff y u).1 c), if_neg c, Pi.zero_apply]
  · exact placed_digit y ω z u l
theorem inv_eq (g) : invNtt g = intt g := by delta invNtt intt; rfl
theorem ntt_eq : nttOne = _root_.Seed.Phase.ntt := by delta nttOne _root_.Seed.Phase.ntt; rfl
theorem solve_eq (ω) : points.symm (KeyForms.solve (st := st) y (flat ω) o) =
    keySolve (printed (keys st) st.f.val) y ω o := by
  refine Prod.ext (funext fun v => (values_back _ v).trans (placed_eq y ω _
    (fun u => ![0, ((printed (keys st) st.f.val).get y o u).1]) (fun u c => ?_) v)) (funext fun ⟨u, g⟩ => ?_)
  · exact congrArg (fun t => ![0, t]) (funext fun i : Fin 4 => (congrArg invNtt (funext fun k : Fin 256 =>
      entry_keyed y o c (i := 256 * i.val + k.val) (by omega))).trans (inv_eq _))
  · have := g.isLt
    refine (flat_back _ _).trans ?_
    change - (entry (st := st) y o ((g.val + 205 * u.val) / 205)).getD (1024 + (g.val + 205 * u.val) % 205) 0 =
      if Keyed (printedSquares (keys st) st.f.val) y u then _ else 0
    rw [show (g.val + 205 * u.val) / 205 = u.val by omega, show (g.val + 205 * u.val) % 205 = g.val by omega]
    split_ifs with c
    · exact congrArg Neg.neg (entry_keyed y o c (by omega))
    · rw [entry_none y o c, neg_zero]

/-! ## The list -/
variable {H} {C : Type} {m : Kem C} (hm : m.Ex = matrixOf H) (ω : Fin (keys st) × Fin 44 → F)
include hm in
theorem list_eq (t : KeyPoints (Fin (keys st))) : keysList H y (flat ω) (points t) = (keyedViews y).flatMap fun u =>
    _root_.Seed.Phase.piece (keyEntries (printedSquares (keys st) st.f.val) m y ω t u) := by
  refine (keysList_eq (st := st) H y (flat ω) (points t)).trans ?_
  rw [ranks_eq y, List.flatMap_map]
  refine List.flatMap_congr fun u hu => ?_
  have e : pairAt (st := st) y (points t).1 u.val = _root_.Seed.Setup.signs
      (fun x => y (printedSquares (keys st) st.f.val (u, x))) (valsOf t.1 u).1 :=
    congrArg₂ _root_.Seed.Setup.signs (chunk_squares y u) (chunk_values u t.1)
  rw [e, keyEntries, if_pos ((mem_keyedViews y).1 hu), KeyForms.Proof.piece, ← ntts_eq, chunk_flat,
    show (points t).2 = flat t.2 from rfl, chunk_flat, ← hm]
  rw [ntt_eq]; rfl
include hm in
theorem keysAt_eq (t : KeyPoints (Fin (keys st))) :
    keysAt H y (flat ω) (points t) = keyForms (printed (keys st) st.f.val) m y ω t := funext fun s => by
  have len : (keysList H y (flat ω) (points t)).length = (ranks (st := st) y).length * 1229 := by
    rw [list_eq y hm ω t, ranks_length y]
    exact _root_.Seed.Phase.flat_length _ _ 1229 fun _ => _root_.Seed.Phase.piece_length _
  refine Eq.trans ?_ (congrArg (cut · s) (list_eq y hm ω t))
  rw [cut, len]
  rfl
include hm in
theorem cover_eq (t) : values.symm (KeyForms.cover (st := st) H y (flat ω) (flat t)) =
    keyCover (printed (keys st) st.f.val) m y ω t := funext fun v => by
  refine (values_back _ v).trans ((congrFun (KeyForms.Proof.cover_eq (st := st) H y _ _) _).trans ?_)
  refine (congrArg (placed (st := st) y · _ _) (map_zero flat).symm).trans ((placed_eq y 0 _ (fun u =>
    let s := unpackLow fun g => t (u, g); ![s, 0 - app (m.Ex (rho fun l => ω (u, l))) s]) (fun u _ => ?_) v).trans ?_)
  · rw [chunk_flat, chunk_flat, ← hm]
    exact congrArg (fun e => ![_, e]) (zero_sub _).symm
  · dsimp only [keyCover, _root_.Seed.Setup.back]
    rfl

variable {A : Kinds} {K Root : Type} {w : On st A K Root} (h : Coded H w)
include h hm
theorem opened (y ω t) : (renumber w).base.lin y ω t + (renumber w).base.const y ω =
    keyForms (printed (keys st) st.f.val) m y ω t := by
  refine Eq.trans ?_ ((lin_add (st := st) H y (flat ω) (points t)).trans (keysAt_eq y hm ω t))
  exact congrArg₂ (· + ·) (congrArg (· (points t)) (h.2.2.1 y (flat ω))) (h.2.2.2.1 y (flat ω))
theorem keyish : Keyish (printedSquares (keys st) st.f.val) m (renumber w) := by
  refine ⟨funext fun s => ?_, funext fun l => ?_, fun y ω t t' e => add_right_cancel ((opened hm h y ω t).trans
    ((congrArg ((printed (keys st) st.f.val).put y) e).trans (opened hm h y ω t').symm))⟩
  · change (w.base.square s).map _ = _
    rw [h.1]
    exact square_eq s
  · change (valueAt _).symm (w.base.digit _) = _
    rw [h.2.1]
    exact (Equiv.symm_apply_eq _).2 (Fin.ext ((congrArg (keys st * 8224 + ·) (Nat.add_comm _ _)).trans
      (value_inr l.1 l.2).symm))
theorem laid : Laid (printed (keys st) st.f.val) m (renumber w) := by
  have c : ∀ y ω, (renumber w).base.const y ω = keyForms (printed (keys st) st.f.val) m y ω 0 := fun y ω => by
    simpa only [map_zero, zero_add] using opened hm h y ω 0
  refine ⟨(keyish hm h).square, (keyish hm h).digit, c,
    fun y ω t => (congrArg (_ + ·) (c y ω).symm).trans (opened hm h y ω t),
    funext fun y => funext fun ω => funext fun o => ?_, fun y ω t => ?_⟩
  · exact (congrArg (fun s => points.symm (s y (flat ω) o)) h.2.2.2.2.1).trans (solve_eq y o ω)
  · exact (congrArg (fun s => values.symm (s y (flat ω) (flat t))) h.2.2.2.2.2).trans (cover_eq y hm ω t)
omit h hm
theorem listed : Listed := fun _ _ _ _ _ _ _ _ h hm => ⟨laid hm h, keyish hm h, opened hm h⟩

theorem read : Read := fun st y ω o u => by
  intro z
  split_ifs with c
  swap
  · unfold Batch.keyAt
    rw [List.idxOf?_eq_none_iff.2 fun e => c ((keyed_iff y u).1 e)]; rfl
  have mem := (keyed_iff y u).2 c
  have ix : (ranks (st := st) y).idxOf? u.val = some ((keyedViews y).idxOf u) := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 mem)
    rw [← ranks_idx y u, List.idxOf_eq_getD_idxOf?, hk, Option.getD_some]
  have lt := List.idxOf_lt_length_of_mem ((mem_keyedViews y).2 c)
  unfold Batch.keyAt
  rw [ix, Option.map_some, listAt_eq y o, LockTop.Proof.ekBytes_form]
  refine congrArg some (Prod.ext (congrArg₂ (· ++ ·) (congrArg (fun l : List F => pack12 (l.map ZMod.val)) ?_) ?_) ?_)
  · refine List.ext_getElem (by rw [ntts_length, List.length_take, List.length_drop, List.length_map, List.length_range]
                                omega) fun i h1 h2 => ?_
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    refine Eq.trans ?_ (List.getElem_ofFn h2).symm
    refine Eq.trans ?_ (congrFun ((congrArg nttOne (inv_eq _).symm).trans <| ntt_inv fun c : Fin 256 => uncut ((keyedViews y).length * 1229) o
      (1229 * (keyedViews y).idxOf u + (256 * (i / 256) + c.val))) ⟨i % 256, Nat.mod_lt _ (by norm_num)⟩).symm
    exact congrArg (fun j => uncut _ o (_ + j)) (Nat.div_add_mod i 256).symm
  · exact congrArg (fun g => LockTop.rhoBytes (rho g)) (chunk_flat u ω)
  · refine List.ext_getElem (by rw [List.length_ofFn, List.length_take, List.length_drop, List.length_drop,
                                  List.length_map, List.length_range]
                                omega) fun i h1 h2 => ?_
    rw [List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

/-! ## The premise of the phase's game -/
theorem flat_digits (a : KeyV (Fin (keys st)) → F) :
    flat (fun l => a ((renumber w).base.digit l)) = fun d => values a (w.base.digit d) := funext fun d =>
  congrArg (fun e => a ((valueAt _).symm (w.base.digit e))) (finProdFinEquiv.apply_symm_apply d)
theorem carried : Carried := fun H st A K Root C _ w m N B η h hm ok hl => by
  refine ⟨fun θ lo => ⟨ok.sizes, ⟨ok.check.1, fun M κ d y c => ok.check.2 M κ d y ?_⟩, ok.streamed, fun M c => ?_,
    ok.slots, ⟨fun x W e => ?_, ok.sound.2⟩, ok.finds, fun y t => ?_, fun y ω t => ?_, lo⟩, keyish hm h, hl⟩
  · cases κ
    · obtain ⟨v, hv⟩ : ∃ v, d (w.base.place M (valueAt _ v)).1 ≠ 0 := c
      exact ⟨_, hv⟩
    · exact c
  · obtain ⟨l1, l2, l3, l4⟩ := ok.layout M c
    exact ⟨l1.comp (valueAt _).injective, fun _ => l2 _,
      fun s hs s' hs' e => l3 (Option.isSome_map.symm.trans hs) (Option.isSome_map.symm.trans hs') e, l4⟩
  · obtain ⟨W', e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨⟨c, hc⟩, J, j1, j2⟩ := ok.sound.1 _ _ e1
    refine ⟨⟨fun k => flat.symm (c k), fun x => by simp only [hc, map_sum, map_smul]⟩, J, j1, fun j hj => ?_⟩
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 (j2 j hj)
    exact ha.trans (congrArg some ((flat.symm_apply_apply a).symm.trans (congrArg flat.symm e)))
  · obtain ⟨s1, s2⟩ := ok.solve y (points t)
    have d := flat_digits (w := w) t.1
    refine ⟨fun l => ?_, ?_⟩
    · change (w.solve y (flat _) (w.base.lin y (flat _) (points t))).1 (valueAt _ ((valueAt _).symm _)) = _
      rw [d, Equiv.apply_symm_apply]
      exact s1 _
    · change w.base.lin y (flat _) (points (points.symm (w.solve y (flat _) (w.base.lin y (flat _) (points t))))) =
        w.base.lin y (flat _) (points t)
      rw [d, LinearEquiv.apply_symm_apply]
      exact s2
  · obtain ⟨c1, c2⟩ := ok.cover y (flat ω) (flat t)
    refine ⟨fun l => ?_, ?_⟩
    · change w.cover y (flat ω) (flat t) (valueAt _ ((valueAt _).symm _)) = 0
      rw [Equiv.apply_symm_apply]
      exact c1 _
    · change w.base.lin y (flat ω) (values (values.symm (w.cover y (flat ω) (flat t))), flat t) = 0
      rw [LinearEquiv.apply_symm_apply]
      exact c2
theorem met : Met := fun st G C m hs hl hm => by
  obtain ⟨s, c, g⟩ := plan_fits G.base st (BatchTop.ground G) 0 0 hs _ _ _ { BatchTop.bareFrame G with tail := 0 }
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hl.le ⟨0, fun _ => by simp⟩
  have h : Coded G.base { BatchTop.frame G with tail := 0 } := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  have k := KeyForms.Proof.solves h
  have a := carried G.base st _ _ _ C { BatchTop.frame G with tail := 0 } m _ _ _ h hm
    ⟨g.sizes, g.check, g.streamed, g.layout, g.slots, g.sound, g.finds, k.1, k.2, g.tail⟩ hl
  have l := laid hm h
  refine ⟨⟨l, a⟩, fun x => ⟨⟨l.square, l.digit, l.const, l.lin, l.solve, l.cover⟩, fun θ lo => ?_,
    ⟨a.maps.square, a.maps.digit, a.maps.only⟩, a.limit⟩, fun hk => ?_⟩
  · have b := a.keys θ lo
    exact ⟨b.sizes, b.check, b.streamed, b.layout, b.slots, b.sound, b.finds, b.solve, b.cover, b.tail⟩
  · obtain ⟨c⟩ := BatchTop.Proof.code_exists (BatchTop.frame G) g.sizes.2.2.2.1
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 g.sizes.2.1) (by have := hs.2.1; omega)) (BatchTop.Proof.width_big hs hk)
    exact ⟨⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩⟩

theorem claim : Claim := ⟨numbers, listed, read, carried, met⟩

end Refine.Seed.KeyEpoch.Proof
