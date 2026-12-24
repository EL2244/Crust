import Refine.FrazilRobust.Proof.Coordinator.Start
/-! # The end of a list and of a job -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

/-- Other owed parts. -/
theorem St.owing (h : St g t B R a β C O E) (v) {L a'} (e : partsOf v = L) (hL : L.length = g.profile.n.val) (l : Light a' L) (ha : a ≤ a') :
    St g t B R a' β { C with owed := v } { O with owed := L } E :=
  h.move { h.fields with owed := e } { h.inv.mono ha with holders := ⟨h.inv.holders.1, hL, h.inv.holders.2.2⟩, owed := l }
theorem St.all_spec (h : St g t B R a β C O E) : Profile.all C.group.profile ⦃ r => r.val = everyone g.profile ⦄ := by
  rw [h.group]; exact Ground.all_spec h.ground
omit X in
theorem fills_one (U : ℕ) (v : alloc.vec.Vec U8) (h : v.val.length < 2 ^ 44) :
    owned (Array.make 1#usize [v]).to_slice.val = [bytes v.val] ∧ Fills U (owned (Array.make 1#usize [v]).to_slice.val) := by
  simpa [owned, Fills] using h
theorem next_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 57) : Coordinator.next C ⦃ Gave g t B R (O.next g) ⦄ := by
  have G := h.ground; have f := h.fields
  have eO : ({ O with work := .none } : Office) = O := by rw [← h.inv.idle]
  unfold Coordinator.next Office.next
  rw [eO]
  dsimp only
  step as ⟨o, v, ho, hv⟩
  rw [f.docket] at ho hv
  rw [← ho]
  cases o with
  | some x =>
    have k := h.inv.docket.2 x (List.mem_of_getLast? ho.symm)
    have h' : St g t B R a none { C with docket := v, job := .None } { O with docket := O.docket.dropLast } [] :=
      h.move { f with docket := hv } { h.inv with
        docket := ⟨by have := h.inv.docket.1; simp; omega, fun y m => h.inv.docket.2 y (List.mem_of_mem_dropLast m)⟩ } (by rw [h.job])
    dsimp only
    step with St.all_spec h as ⟨i, hi⟩
    simp only [Std.lift, bind_tc_ok, vec_clone]
    have := send_spec (w := .exhibit x) h' (by omega) (.Exhibit x) (i &&& ~~~C.named) letter.SEAL _ rfl ⟨k.1, by simp⟩
      (unnamed_val h hi ▸ unnamed_lt ..) (by simp [kind_SEAL, Answered]) (fills_one _ x.body k.2).2
    rwa [(fills_one 0 x.body k.2).1, unnamed_val h hi, kind_SEAL] at this
  | none =>
    have ev : v = C.docket := alloc.vec.Vec.ext _ _ (by rw [hv, f.docket, List.getLast?_eq_none_iff.1 ho.symm]; rfl)
    have eC : ({ C with docket := v, job := .None } : Coordinator) = C := by rw [ev, ← h.job]
    have rest : (do let (l, C') ← Coordinator.rest C; ok (Turn.Deliver l, C')) ⦃
        Gave g t B R ((O.rest g).1, .deliver (O.rest g).2.1 (O.rest g).2.2) ⦄ := by
      step with rest_spec h (by omega) as ⟨l, C', e, k⟩
      exact ⟨by simp only [said, e], k.is, k.roster, k.inv.fit (.inl rfl)⟩
    dsimp only
    rw [eC, ← f.task, ← f.signing]
    split
    · split
      · simp only [*, Option.map_none, Option.filter_none]
      · simp only [*, Option.map_some, Option.filter_some, if_true]
        exact list_spec h (by omega) _
    · rw [show ∀ o : Option Bytes, o.filter (fun _ => C.signing) = none from fun o => by cases o <;> simp [*]]
      exact rest
theorem erase_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (hr : Ends r c) :
    coordinator.run.Coordinator.erase C r ⦃ C' => St g t B R (a + 1) β C' (O.erase c) E ⦄ := by
  unfold coordinator.run.Coordinator.erase Office.erase
  simp only [Std.lift, bind_tc_ok]
  step with body_spec h.ground.words as ⟨v, hv, lv⟩
  rw [no_bytes] at hv lv
  have := owe_spec h ha r.story.signers letter.DISMISS v.deref (by rw [kind_DISMISS]; omega) (by rw [deref_val]; simp at lv; omega)
  rwa [deref_val, hv, kind_DISMISS, hr.signers, hr.coin, bytes_nil, List.append_nil, List.append_nil, List.append_nil] at this
omit X in
theorem take_take_step {α : Type} (l : List α) {i} (h : i < l.length) (k : ℕ) :
    (l.take (i + 1)).take k = (l.take i).take k ++ if i < k then [l[i]] else [] := by
  rw [take_step l h, List.take_append, List.length_take_of_le h.le]
  split
  · rw [List.take_of_length_le (l := [l[i]]) (by simp; omega)]
  · rw [Nat.sub_eq_zero_of_le (by omega)]; rfl
omit X in
/-- The items of the first m positions that are still to be spent. -/
def due (c : Course) (keep m : ℕ) (E : Tagged) : Tagged :=
  ((c.positions.take m).take keep).map (0, ·.1) ++ (((c.positions.take m).take (max keep c.picks.length)).map (1, ·.2) ++ (2, c.coin) :: E)
theorem spend_at_spec (i keep : Usize) (hi : i.val < c.positions.length) (h : St g t B R a β C O (due c keep.val (i.val + 1) E)) (ha : a < 2 ^ 58 + 64)
    (hr : Ends r c) : coordinator.run.Coordinator.spend_at C r i keep ⦃ C' => St g t B R (a + 2) β C' (
      let N := if i.val < keep.val then O.spend 0 c.positions[i.val].1 else O
      if i.val < max keep.val c.picks.length then N.spend 1 c.positions[i.val].2 else N) (due c keep.val i.val E) ⦄ := by
  have hi' : i.val < r.positions.val.length := by simpa [← hr.positions, Desk.pairs] using hi
  have e : (ident r.positions.val[i.val].1, ident r.positions.val[i.val].2) = c.positions[i.val] := map_at hr.positions _ hi'
  have := hr.picks
  unfold coordinator.run.Coordinator.spend_at
  unfold due at h ⊢
  rw [take_take_step _ hi, take_take_step _ hi, ← e] at h
  rw [← e]
  by_cases c1 : i.val < keep.val
  · simp only [c1, show i < keep from c1, lt_max_iff, true_or, if_true] at h ⊢
    refine spec_bind (Pₘ := fun z => z.2 = r ∧ St g t B R (a + 1) β z.1 (O.spend 0 (ident r.positions.val[i.val].1))
      (((c.positions.take i.val).take keep.val).map (0, ·.1) ++ (((c.positions.take i.val).take (max keep.val c.picks.length) ++
        [(ident r.positions.val[i.val].1, ident r.positions.val[i.val].2)]).map (1, ·.2) ++ (2, c.coin) :: E))) ?_ ?_
    · step as ⟨x, y, hx⟩
      rw [← hx] at h ⊢
      step with spend_spec 0#usize x (h.perm (by simp only [List.map_append, List.append_assoc]; exact List.perm_middle)) (by omega) as ⟨C1, h1⟩
      simpa using h1
    rintro ⟨C1, _⟩ ⟨rfl, h1⟩
    simp only [uncurry_apply_pair]
    step as ⟨x', y', hy⟩
    rw [← hy] at h1 ⊢
    refine spend_spec 1#usize y' (h1.perm ?_) (by omega)
    simpa using (List.perm_middle.append_left _).trans List.perm_middle
  · simp only [c1, show ¬ i < keep from c1, lt_max_iff, false_or, if_false, bind_tc_ok, uncurry_apply_pair] at h ⊢
    split
    · rw [if_pos (by scalar_tac)] at h ⊢
      step as ⟨x, y, hx⟩
      rw [← hx] at h ⊢
      refine spec_mono (spend_spec 1#usize y (h.perm ?_) (by omega)) fun _ k => k.mono (by omega)
      simpa using (List.perm_middle.append_left _).trans List.perm_middle
    · rw [if_neg (by scalar_tac)] at h ⊢
      exact (spec_ok _).2 (by simpa using h.mono (by omega))
omit X in
theorem back_spec (hr : Ends r c) (hc : c.positions.length ≤ 16) (keep : Usize) :
    coordinator.run.Coordinator.end_loop0 ⟨keep, r.positions.len⟩ r.positions r.picks (.new Name) (.new Name) ⦃ u v =>
      u.val.map ident = (c.positions.drop keep.val).map (·.1) ∧ v.val.map ident = (c.positions.drop (max keep.val c.picks.length)).map (·.2) ⦄ := by
  have l : r.positions.len.val = c.positions.length := by simp [← hr.positions, Desk.pairs]
  have := usize_big; have := hr.picks
  unfold coordinator.run.Coordinator.end_loop0
  refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec Name × alloc.vec.Vec Name) => x.1.val.map ident = ((c.positions.take k).drop keep.val).map (·.1) ∧
    x.2.val.map ident = ((c.positions.take k).drop (max keep.val c.picks.length)).map (·.2)) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' ⟨u, v⟩ lo hi e ⟨h1, h2⟩
    have hi' : i.val < r.positions.val.length := by simpa using hi
    have e' : (ident r.positions.val[i.val].1, ident r.positions.val[i.val].2) = c.positions[i.val]'(l ▸ hi) := map_at hr.positions _ hi'
    have l1 : u.val.length ≤ 16 := by have := congrArg List.length h1; simp at this; omega
    have l2 : v.val.length ≤ 16 := by have := congrArg List.length h2; simp at this; omega
    simp only [coordinator.run.Coordinator.end_loop0.body, e, bind_tc_ok]
    step as ⟨x, y, hx⟩
    step as ⟨u', hu⟩
    rw [take_step _ (l ▸ hi), ← e', ← hx, List.drop_append_of_le_length (by simp; omega)]
    split
    · step as ⟨x', y', hy⟩
      obtain ⟨rfl, rfl⟩ : x' = x ∧ y' = y := by simpa using hy.trans hx.symm
      step as ⟨v', hv⟩
      rw [List.drop_append_of_le_length (by simp; scalar_tac)]
      exact .inl ⟨_, rfl, by simp [hu, h1], by simp [hv, h2]⟩
    · refine (spec_ok _).2 (.inl ⟨_, rfl, by simp [hu, h1], ?_⟩)
      rw [h2, List.drop_eq_nil_of_le (by simp; scalar_tac), List.drop_eq_nil_of_le (by simp; scalar_tac)]
  · rintro it it' ⟨u, v⟩ e h
    simp only [coordinator.run.Coordinator.end_loop0.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by omega)] at h
    exact ⟨_, rfl, h⟩
omit X in
theorem names_first_spec (u v : alloc.vec.Vec Name) (h : v.val.length + u.val.length ≤ Usize.max) :
    coordinator.run.put_first u v ⦃ w => w.val = v.val ++ u.val ⦄ := by
  unfold coordinator.run.put_first
  exact spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by rwa [deref_val])) fun _ k => by rwa [deref_val] at k
theorem end_spec (h : St g t B R a β C O (tags c ++ E)) (ha : a < 2 ^ 58) (hr : Ends r c) (hc : c.positions.length ≤ 16) (keep : Usize) :
    coordinator.run.Coordinator.end C r keep ⦃ C' => St g t B R (a + 33) β C' (O.finish c keep.val) E ⦄ := by
  have G := h.ground; have M := G.max; have f := h.fields
  have l : r.positions.len.val = c.positions.length := by simp [← hr.positions, Desk.pairs]
  obtain ⟨f0, f1, f2, ef⟩ := List.length_eq_three.1 C.free.property
  have eO : O.free = [f0.val.map ident, f1.val.map ident, f2.val.map ident] := by rw [← f.free, freeOf, ef]; rfl
  have few := h.inv.few
  simp only [loose, eO, List.length_append, List.length_map, List.getElem!_cons_zero, List.getElem!_cons_succ] at few
  unfold coordinator.run.Coordinator.end Office.finish
  step with back_spec hr hc keep as ⟨u, v, hu, hv⟩
  have l1 : u.val.length ≤ 16 := by have := congrArg List.length hu; simp at this; omega
  have l2 : v.val.length ≤ 16 := by have := congrArg List.length hv; simp at this; omega
  step as ⟨w0, back0, e0, hback0⟩
  obtain rfl : w0 = f0 := by simp [e0, ef]
  step with names_first_spec w0 u (by omega) as ⟨u', hu'⟩
  step as ⟨w1, back1, e1, hback1⟩
  obtain rfl : w1 = f1 := by simp [e1, ef, hback0]
  step with names_first_spec w1 v (by omega) as ⟨v', hv'⟩
  set L := List.zipWith (· ++ ·) [(c.positions.drop keep.val).map (·.1), (c.positions.drop (max keep.val c.picks.length)).map (·.2), []] O.free with hL
  have h0 : St g t B R a β { C with free := back1 v' } { O with free := L } (due c keep.val c.positions.length E) := by
    refine h.move { f with free := by simp [freeOf, hback1, hback0, ef, hL, eO, hu', hv', hu, hv] } (h.inv.refree (by simp [hL, eO]) ?_)
    rw [List.perm_iff_count]
    intro y
    have k0 := congrArg (fun l => (l.map fun x : Ident × Ident => (0, x.1)).count y) (List.take_append_drop keep.val c.positions)
    have k1 := congrArg (fun l => (l.map fun x : Ident × Ident => (1, x.2)).count y) (List.take_append_drop (max keep.val c.picks.length) c.positions)
    simp only [loose, due, tags, hL, eO, List.take_length, List.zipWith_cons_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, List.map_append,
      List.count_append, List.map_map, Function.comp_def, List.count_cons, List.count_nil, List.map_nil] at k0 k1 ⊢
    omega
  refine spec_bind (Pₘ := fun C' => St g t B R (a + 32) β C' _ ((2, ident r.coin) :: E)) ?_ fun C' k => hr.coin ▸ spend_spec 2#usize r.coin k (by omega)
  unfold coordinator.run.Coordinator.end_loop1
  refine over_loop c.positions.zipIdx.reverse _ (fun k C' => St g t B R (a + 2 * k.length) β C' (k.foldl (fun (N : Office) x =>
      let N := if x.2 < keep.val then N.spend 0 x.1.1 else N
      if x.2 < max keep.val c.picks.length then N.spend 1 x.1.2 else N) { O with free := L }) (due c keep.val (c.positions.length - k.length) E))
    _ _ _ (by simp [l]) h0 ?_ ?_
  · intro k it it' C' hk e hC
    have hk' : k.val < c.positions.length := by simpa using hk
    simp only [coordinator.run.Coordinator.end_loop1.body, e, bind_tc_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i, hi⟩
    rw [List.length_take_of_le hk.le, show c.positions.length - k.val = i.val + 1 by omega] at hC
    step with spend_at_spec i keep (by omega) hC (by omega) hr as ⟨C'', h''⟩
    refine ⟨_, rfl, ?_⟩
    have ek : c.positions.zipIdx.reverse[k.val] = (c.positions[i.val], i.val) := by simp [List.getElem_reverse, hi, hi2, l]
    rw [List.foldl_concat, ek, List.length_append, List.length_take_of_le hk.le, show c.positions.length - (k.val + [_].length) = i.val by simp; omega]
    exact h''
  · intro it it' C' e hC
    simp only [coordinator.run.Coordinator.end_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [due, hr.coin] using hC.mono (by simp; omega)⟩
omit X in
theorem finish_framed (O : Office) (c : Course) (keep : ℕ) : Framed O (O.finish c keep) := by
  unfold Office.finish
  dsimp only
  refine Framed.trans ?_ (spend_framed ..)
  refine Framed.trans ?_ (fold_framed _ (fun N x => ?_) ..)
  · rfl
  split <;> split
  exacts [(spend_framed ..).trans (spend_framed ..), spend_framed .., spend_framed .., rfl]
theorem dismiss_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 56) (hr : Ends r c) (hc : c.cut < 2 ^ g.profile.n.val) (b : Blame) {y}
    (e : blamed b = y) (hy : y.any < 2 ^ g.profile.n.val) : coordinator.run.Coordinator.dismiss C r b ⦃ Gave g t B R (O.dismiss g c y) ⦄ := by
  subst e
  unfold coordinator.run.Coordinator.dismiss Office.dismiss
  step with erase_spec h (by omega) hr as ⟨C1, h1⟩
  simp only [Std.lift, bind_tc_ok]
  step with settle_spec h1 (by omega) { b with named := b.named ||| r.cut } (y := ⟨(blamed b).named ||| c.cut, (blamed b).late⟩)
    (by simp [blamed, hr.cut]) (any_lt.2 ⟨Nat.or_lt_two_pow (any_lt.1 hy).1 hc, (any_lt.1 hy).2⟩) as ⟨C2, h2⟩
  exact next_spec h2 (by omega)
omit X in
theorem zero_digest (d : Digest) : bytes d.val = zeros 64 ↔ d = Array.repeat 64#usize 0#u8 :=
  ⟨fun h => digest_eq (h.trans (by simp [zeros, bytes, byte])), fun h => by simp [h, zeros, bytes, byte]⟩
theorem lose_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 56) (w : Watch) (b : Blame) {y} (e : blamed b = y) (hy : y.any < 2 ^ g.profile.n.val) :
    Coordinator.lose C w b ⦃ Gave g t B R (O.lose g w.source (bytes w.digest.val) y) ⦄ := by
  have f := h.fields; have p := h.inv.score.plain
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at p
  have el : C.counts.lost.val = O.score.lost := congrArg Score.lost f.score
  unfold Coordinator.lose Office.lose
  step as ⟨i, hi⟩
  simp only [items.Source.preparers, Std.lift, bind_tc_ok, array_ne]
  have h0 := h.counts { C.counts with lost := i } (s := { O.score with lost := O.score.lost + 1 }) (a' := a + 1) (by rw [← f.score]; simp [scoreIn, hi])
    ⟨by simp; omega, (h.inv.score.mono (by omega)).spent⟩ (by omega)
  step with owe_abandon_spec h0 (by omega) w.source.birth.preparers as ⟨C1, h1⟩
  change St _ _ _ _ _ _ _ (Office.oweAbandon _ (crew w.source)) _ at h1
  generalize Office.oweAbandon _ _ = N at h1 ⊢
  refine spec_bind (Pₘ := fun C' => St g t B R (a + 3) none C' (if bytes w.digest.val = zeros 64 then N else
    N.owe (crew w.source) 7 (nameBytes 8 (bytes w.digest.val, 0) ++ [3])) []) ?_ fun C2 h2 => ?_
  swap
  · step with settle_spec h2 (by omega) b e hy as ⟨C3, h3⟩
    exact next_spec (a := a + 3 + 2 ^ 43) h3 (by omega)
  split
  · rw [if_neg (by simpa [zero_digest] using ‹decide _ = true›)]
    step with body_spec h.ground.words as ⟨v, hv, lv⟩
    rw [no_bytes] at hv lv
    have := owe_spec h1 (by omega) w.source.birth.preparers letter.SPEND v.deref (by rw [kind_SPEND]; omega) (by rw [deref_val]; simp at lv; omega)
    rwa [deref_val, hv, kind_SPEND, one_bytes, show le 1 (3#u8).val = [3] by decide, bytes_nil, List.append_nil, List.append_nil] at this
  · rw [if_pos ((zero_digest _).2 (not_not.1 fun c => ‹¬ decide _ = true› (decide_eq_true c)))]
    exact (spec_ok _).2 (h1.mono (by omega))

end Refine.FrazilRobust.Proof.Bureau
