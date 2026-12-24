import Refine.Yedoma.Proof.Deal.PlayEnter
import Refine.Yedoma.Proof.Deal.PlayRead
/-! # The code absorbs public residues as the steps say -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire)
open Common (q)
variable [X : Engine] {d : deal.Dealing} {D : Dealing} {r : X.Run}

theorem moved_follows (a b : Slice U32) (ha : ∀ x ∈ a.val, x.val < q) (hb : ∀ x ∈ b.val, x.val < q) {m t}
    (e : Dealing.moved (nats a.val) (nats b.val) r = some (m, t)) : t = r ∧ deal.moved a b ⦃ v => nats v.val = m ⦄ := by
  obtain ⟨_, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨hl, e2⟩ := run_need.1 e0
  cases e2; cases e1
  simp only [nats, List.length_map] at hl
  refine ⟨rfl, ?_⟩
  unfold deal.moved deal.moved_loop
  have f := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 a fun _ _ => rfl
  step with f as ⟨o, ho⟩
  have ho : o.val = a.val := by rw [ho]; rfl
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec U32) => v.val.length = a.val.length ∧ ∀ i < a.val.length,
    v.val[i]!.val = if i < k then (a.val[i]!.val + b.val[i]!.val) % q else a.val[i]!.val) _ _ _ _ (by simp [ho]) ?_ ?_
  · rintro k it it' v - hk e ⟨h1, h2⟩
    have hk : k.val < a.val.length := by simpa [ho] using hk
    simp only [deal.moved_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x.val = a.val[k.val]!.val := by have := h2 _ hk; rw [if_neg (by omega)] at this; rw [← this, hx]; simp [h1, hk]
    have ey : y = b.val[k.val]! := by rw [hy]; simp [show k.val < b.val.length by omega]
    have f := Refine.Mldsa.add_spec x y (by rw [ex]; exact ha _ (by simp [hk])) (by rw [hy]; exact hb _ (by simp))
    step with f as ⟨z, z1, z2⟩
    step as ⟨z0, back, hz0, hb'⟩
    refine .inl ⟨_, rfl, by simp [hb', h1], fun i hi => ?_⟩
    by_cases c : i = k.val
    · subst c
      rw [if_pos (by omega), ← ex, ← ey, show (back z).val[k.val]! = z by simp [hb', h1, hi], ← Nat.mod_eq_of_lt z1,
        ← ZMod.natCast_eq_natCast_iff', Nat.cast_add]
      exact z2
    · rw [show (back z).val[i]! = v.val[i]! by simp [hb', h1, hi, Ne.symm c], h2 i hi]
      split <;> split <;> first | rfl | omega
  · rintro it it' v e ⟨h1, h2⟩
    simp only [deal.moved_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [nats, h1, hl]) fun i g _ => ?_⟩
    have g : i < a.val.length := by simpa [nats, h1] using g
    have := h2 i g
    simpa [nats, ho, g, h1, show i < b.val.length by omega] using this
theorem shift_follows (h : IsDealing d D) (me i : Usize) (hm : me.val < 32) (here : Slice U32) (hh : ∀ x ∈ here.val, x.val < q)
    (all : Slice Secrets) {a t} (e : D.shift me.val i.val (nats here.val) (secrets all.val) r = some (a, t)) :
    deal.Dealing.shift d r me i here all ⦃ x y => x = t ∧ secrets y.val = a ⦄ := by
  obtain ⟨_, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨hi, e2⟩ := run_entry.1 e0
  cases e2
  obtain ⟨hi', ee⟩ := entry_at h hi
  have k := knows_spec h i me hi hm
  rw [getElem!_pos D.entries _ hi] at k
  unfold deal.Dealing.shift
  step as ⟨y, hy⟩
  rw [ee, ← hy] at e1 k
  cases es : y.source with
  | none => simp only [Entry.of, es] at e1; cases e1; simp
  | some w =>
    have e1 : (Dealing.note ((Entry.of y).Knows me.val) i.val w (nats here.val) (secrets all.val) >>= fun all => do
        y.side.forM fun side => do Play.giveResidues side (← Dealing.moved (← Play.residues q w) (nats here.val))
        pure all) r = some (a, t) := by rw [show (Entry.of y).source = some w from es] at e1; exact e1
    obtain ⟨m, t1, e3, e4⟩ := run_bind.1 e1
    obtain ⟨_, t2, e5, e6⟩ := run_bind.1 e4
    cases e6
    simp only []
    step with k as ⟨b, hb⟩
    apply spec_bind (Pₘ := fun n : Slice Secrets => secrets n.val = a ∧ t1 = r)
    · unfold Dealing.note at e3
      split at e3
      · next c =>
        obtain ⟨_, _, e7, e8⟩ := run_bind.1 e3
        obtain ⟨hl, e9⟩ := run_need.1 e7
        cases e9
        obtain ⟨_, _, e9, e10⟩ := run_bind.1 e8
        obtain ⟨l, e11, -, lq, e12⟩ := known_iff.1 e9
        cases e12
        obtain ⟨v, _, e12, e13⟩ := run_map.1 e10
        cases e13
        obtain ⟨rfl, f⟩ := moved_follows l here lq hh e12
        simp only [secrets, List.length_map] at hl
        simp only [hb.2 c, if_true, e11, bind_tc_ok]
        step with f as ⟨v', hv⟩
        simp only [zeroize.Zeroizing.new, bind_tc_ok]
        step as ⟨z, back, hz, hb'⟩
        subst hb'
        refine spec_mono (Slice.update_spec _ _ _ (by simpa using hl)) fun n hn => ?_
        simp [hn, hz, secrets, secret, hv, List.map_set]
      · next c =>
        cases e3
        simp [show b = false by simpa using fun g => c (hb.1 g)]
    · rintro n ⟨rfl, rfl⟩
      step as ⟨y1, hy1⟩
      obtain rfl : y1 = y := hy1.trans hy.symm
      cases ed : y1.side with
      | none => rw [ed] at e5; cases e5; simp
      | some s =>
        rw [ed] at e5
        obtain ⟨_, _, e7, e8⟩ := run_bind.1 e5
        obtain ⟨l, e9, -, lq, e10⟩ := points_iff.1 e7
        cases e10
        obtain ⟨v, _, e10, e11⟩ := run_bind.1 e8
        obtain ⟨rfl, f⟩ := moved_follows l here lq hh e10
        simp only [e9, bind_tc_ok]
        step with f as ⟨v', hv⟩
        have e12 := (changes_iff.1 e11).2
        rw [← hv, words_of_nats, vec_of_val] at e12
        simp [yedoma.seed_engine.run.Run.give_residues, e12]
theorem absorb_follows (h : IsDealing d D) (l : deal.Lines) (me : Usize) (all : Slice Secrets) (shift : Slice U32) (a t)
    (e : D.absorb me.val (.of l) (nats shift.val) (secrets all.val) r = some (a, t)) :
    deal.Dealing.absorb d r me l shift all ⦃ x y => x = t ∧ secrets y.val = a ⦄ := by
  obtain ⟨runs, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨hw, e2⟩ := run_entry.1 e0
  cases e2
  obtain ⟨_, _, e2, e3⟩ := run_bind.1 e1
  obtain ⟨⟨hm, hs, hq⟩, e4⟩ := run_need.1 e2
  cases e4
  obtain ⟨⟨a', n⟩, _, e4, e5⟩ := run_map.1 e3
  cases e5
  obtain ⟨w, ew, f⟩ : ∃ w : Usize, w.val = D.code.leadersOf ∧ (match d.code with
      | .Leaders f => ok (d.code, f) | .Circulant _ => ok (d.code, 0#usize) : Result _) = ok (d.code, w) := by
    have := h.1
    revert this
    cases d.code with
    | Leaders f => exact fun g => ⟨f, by rw [show D.code = _ from g]; rfl, rfl⟩
    | Circulant c => exact fun g => ⟨0#usize, by rw [g.2]; rfl, rfl⟩
  simp only [← ew] at hw hs e4
  have hw' : w.val < l.words.val.length := by simpa [Lines.of] using hw
  simp only [Lines.of, List.getElem_map, nats, List.length_map] at hs e4
  unfold deal.Dealing.absorb deal.Dealing.absorb_loop
  step with (spec_of_eq (p := (· = (d.code, w))) f rfl) as ⟨c0, w0, hc⟩
  cases hc
  step as ⟨v, hv⟩
  rw [← hv] at hs e4
  refine list_follows _ _ _ (fun k (x : X.Run × Slice Secrets × Usize) y t => x.1 = t ∧ secrets x.2.1.val = y.1 ∧ x.2.2.val = y.2 ∧
    y.2 = ((v.val.take k).map (·.2.2.val)).sum) _ _ _ _ (by simp) e4 ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨t0, m, p⟩ ⟨_, _⟩ _ z u - hi e6 ⟨rfl, rfl, rfl, g⟩ hi' e7
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨m', _, e8, e9⟩ := run_bind.1 e7
    cases e9
    have s : ((v.val.take (i.val + 1)).map (·.2.2.val)).sum = p.val + v.val[i.val].2.2.val := by
      rw [List.take_succ_eq_append_getElem hi]; simp only [List.map_append, List.sum_append]; rw [← g]; simp
    have b : ((v.val.take (i.val + 1)).map (·.2.2.val)).sum ≤ shift.val.length :=
      le_trans (((List.take_sublist _ _).map _).sum_le_sum (by simp)) (by simpa [Function.comp_def] using hs)
    have := shift.property
    simp only [deal.Dealing.absorb_loop.body, e6, bind_tc_ok]
    step as ⟨v3, hv3⟩
    obtain rfl : v3 = v := hv3.trans hv.symm
    step as ⟨x1, x2, x3, hx⟩
    rw [← hx] at s
    step as ⟨j, hj⟩
    step as ⟨sl, hsl⟩
    have f := shift_follows (r := t0) h me x1 hm sl (fun x m => hq _ (List.mem_map_of_mem (f := UScalar.val)
      (List.mem_of_mem_drop (List.mem_of_mem_take (by simpa [hsl, List.slice] using m))))) m (a := m') (t := u)
      (by simpa [hsl, List.slice, nats, ← hx, hj, List.map_take, List.map_drop] using e8)
    step with f as ⟨r1, n1, g1, g2⟩
    step as ⟨k, hk⟩
    exact ⟨_, rfl, g1, g2, by simp [hk, ← hx], by rw [s]; simp [← hx]⟩
  · rintro it it' ⟨_, m, p⟩ e6 ⟨g1, g2, -⟩
    simpa [deal.Dealing.absorb_loop.body, e6] using ⟨g1, g2⟩
omit X in
theorem _root_.Refine.Yedoma.Proof.dealPlays : DealPlays := fun _ _ d D h r l me all =>
  ⟨word_follows d D h r l, mixed_follows d D h r l, enter_follows h me all, absorb_follows h l me all⟩
end Refine.Yedoma.Deal
