import Refine.MoulinHelped.Proof.Engine.CheckCalls
open Common MoulinMajority MoulinHelped
/-! # A coin at any place of a list -/
noncomputable section
namespace Refine.Helped.Check
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {role : Role} {ch : channel.Channel} {l l' : Link G} {d : wire.Landed} {x : Cut G} {common : Bytes}

/-- The coin mod P that vector v of the dealers' list opens. -/
theorem coin_at (T : Tables) (hd : LandedIs role l d x common) (hg : GroupIs ch.group l.task) {F : Form} (hf : l.fields = [.list F])
    (v : Usize) (hv : F[v.val]? = some (false, 8)) (ht : l'.task = l.task) (s u c) : engine.coin ch d v ⦃
      CoinIs KIs false l.task 8 (fun j => skip (Form.span (F.take v.val)) ((l'.common x s u c).list j)) fun w => (wide w).1 ⦄ := by
  unfold engine.coin
  obtain ⟨a1, -, a3, a4, -⟩ := dealers_facts hg.sound
  refine spec_bind hg.dealers_spec fun p hp => spec_bind (opens T (L := fpLaws) side_p hd hg hf rfl (List.Subset.refl _) a1 a3 a4
    (cnt := 8) (fun _ _ => hv) (by omega) (a := Form.span (F.take v.val)) (fun _ _ => rfl) ht s u c _ (by rw [deref_val]; exact hp)) fun r hr => ?_
  cases r with
  | Err a => rw [try_err, bind_tc_ok]; simp only [try_back]; exact (spec_ok _).2 hr
  | Ok w =>
    rw [try_ok, bind_tc_ok]
    obtain ⟨c0, h0⟩ := hr.1
    refine spec_bind (at_fps (s := w.deref) (by rw [deref_val]; exact (holdsIn_p.1 (hr.2 c0 h0)).fps) 0#usize (by simp)) fun e he =>
      (spec_ok _).2 ⟨hr.1, fun c hc => ?_⟩
    have e1 := (holdsIn_p.1 (hr.2 c0 h0)).fps; have e2 := (holdsIn_p.1 (hr.2 c hc)).fps
    convert he using 1
    exact congrArg Check.ofCoords (funext fun k => by simpa using (e2.2 k k.isLt).2.symm.trans (e1.2 k k.isLt).2)
/-- The coin mod q that vector v opens. -/
theorem coin_q_at (T : Tables) (hd : LandedIs role l d x common) (hg : GroupIs ch.group l.task) {F : Form} (hf : l.fields = [.list F])
    (v : Usize) (hv : F[v.val]? = some (true, 16)) (ht : l'.task = l.task) (s u c) : engine.coin_q ch d v ⦃
      CoinIs QIs true l.task 16 (fun j => skip (Form.span (F.take v.val)) ((l'.common x s u c).list j)) fun w => (wide w).2 ⦄ := by
  unfold engine.coin_q
  obtain ⟨a1, -, a3, a4, -⟩ := dealers_facts hg.sound
  refine spec_bind hg.dealers_spec fun p hp => spec_bind (opens T (L := fqLaws) side_q hd hg hf rfl (List.Subset.refl _) a1 a3 a4
    (cnt := 16) (fun _ _ => hv) (by omega) (a := Form.span (F.take v.val)) (fun _ _ => rfl) ht s u c _ (by rw [deref_val]; exact hp)) fun r hr => ?_
  cases r with
  | Err a => rw [try_err, bind_tc_ok]; simp only [try_back]; exact (spec_ok _).2 hr
  | Ok w =>
    rw [try_ok, bind_tc_ok]
    obtain ⟨c0, h0⟩ := hr.1
    have h1 := hr.2 c0 h0
    refine spec_bind (Ext.at_spec fqLaws (5 : Fq) w.deref 0#usize (by rw [deref_val, h1.length]; simp) (by rw [deref_val]; exact h1.1))
      fun e he => (spec_ok _).2 ⟨hr.1, fun c hc => ?_⟩
    have h2 := ((holdsIn_iff (h := true) (L := fqLaws)).1 (hr.2 c hc)).2
    show QIs e (wide (c 0)).2
    refine (?_ : _ = (wide (c 0)).2) ▸ he
    refine congrArg coordsq.symm (funext fun k => ?_)
    have := congrArg (·[k.val]?) h2
    simp only [List.getElem?_map, List.getElem?_range (show k.val < 16 from k.isLt), List.getElem?_eq_getElem (show k.val < w.val.length by rw [h1.length]; exact k.isLt),
      Option.map_some, Option.some.injEq] at this
    simp only [deref_val]
    exact (congrArg fqOf (by simp)).trans this
end Refine.Helped.Check
