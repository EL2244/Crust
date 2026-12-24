import Refine.SeedEngine.Proof.OnSlots.Laws
import Refine.SeedEngine.Proof.OnSlots.Places
import Refine.SeedEngine.Proof.Relay
/-! # Plans with parts and claims by slot: replies -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {r : run.Run} {x : Party} {P : Plan} {f : Folds}

theorem joined_spec (O : Others) (W : Words64) {X : seed_engine.Ext} {aes : Cipher} (A : Aes X aes) (L : Aligns X) (h : Runnable x.plan)
    (R : Runs r x) {k : keys.Keys} (F : Paired k) (fit : x.On k) (reply : Slice U8) {a : Move Unit} (e : x.joined aes k (bytes reply.val) = .ok a) :
    run.Run.joined r k reply ⦃ o r' => Ends (fun _ _ => True) o { r' with stage := .Ready } (a.1, { a.2 with stage := .Ready }) ⦄ := by
  have K : Remains { r with stage := .Ready } { x with stage := .Ready } :=
    let m := R.remains; ⟨m.fixed, m.view, m.publics, m.coins, m.waiting, m.tables, m.panels, m.bounds, m.unused, m.seals⟩
  have put {s m l y} (S : Stands x.plan s m) (hl : Option.Rel (IsLinked x.plan) l y ∧ ∀ z ∈ y, x.plan.link.isSome ∧
      z.factors.length = x.plan.factors.val.length ∧ (z.coin.isSome → ∀ l ∈ x.plan.link, l.after.val + 3 ≤ x.done)) :
      Runs { r with store := s, link := l, stage := .Ready } { x with mem := m, link := y, stage := .Ready } :=
    ⟨R.fixed, ⟨R.view.1, rfl, R.view.2.2⟩, S, hl, R.claims, R.coins, R.waiting, R.tables, R.panels, ⟨R.bounds.1, R.bounds.2.1, nofun, nofun⟩, R.unused, R.seals⟩
  obtain ⟨ep, em, -, er, -⟩ := R.fixed
  unfold Party.joined at e
  unfold run.Run.joined
  rw [bytes_length] at e
  by_cases c : reply.val.length = 32
  swap
  · rw [if_pos c, halts_pure] at e
    subst e
    rw [if_pos (by simpa [UScalar.eq_equiv] using c)]
    exact (spec_ok _).2 ⟨rfl, K⟩
  rw [if_neg (not_not.2 c)] at e
  rw [if_neg (by simpa [UScalar.eq_equiv] using c)]
  step as ⟨b, hb⟩
  rw [deref_val] at hb
  split
  swap
  · rename_i g
    rw [if_pos fun q => g (hb.2 (bytes_injective (q.trans R.view.2.2.2.1.symm))), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨rfl, K⟩
  rename_i g
  rw [if_neg (not_not.2 ((congrArg bytes (hb.1 g)).trans R.view.2.2.2.1))] at e
  step with O.draws W X aes A L r.plan k r.store x.mem .Source r.rid (ep ▸ h.plain.sourced) (ep ▸ h.draw) F (ep ▸ fit.2.2.1) (ep ▸ R.store) as ⟨s1, h1⟩
  step with O.draws W X aes A L r.plan k s1 _ .Mask r.rid (ep ▸ h.plain.sourced) (ep ▸ h.draw) F (ep ▸ fit.2.2.1) h1 as ⟨s2, h2⟩
  rw [ep, er] at h2
  dsimp only at e
  have d : ¬ x.plan.link.isSome := by simp [h.batch.2.1]
  rw [if_neg d, halts_pure] at e
  subst e
  erw [if_neg (ep ▸ d)]
  exact (spec_ok _).2 ⟨trivial, put h2 R.link⟩

/-- One claim at the levels of a round. -/
def foldOne (x : Party) (l : ℕ) (t : Tape) (a : Bool × List Check.Claimed × ℕ) (c : Folds × Check.Claimed) :
    Option (Bool × List Check.Claimed × ℕ) :=
  if a.1 ∧ l < c.1.levels.val.length then (foldAt x c.1 l t a.2.2 c.2).map fun b => (b.1.isSome, a.2.1 ++ [b.1.getD c.2], b.2)
  else some (a.1, a.2.1 ++ [c.2], a.2.2)

theorem fold_loop (W : Words64) {s} (ep : x.plan = P) (h : Runnable P) (S : Stands P s x.mem) (v : alloc.vec.Vec check.Claim) {cs : List Check.Claimed}
    {d : ℕ} (n : Usize) (hn : n.val = d + 1) (hl : v.val.length = cs.length) (hf : cs.length ≤ P.folds.val.length)
    (hc : ∀ i (h : i < v.val.length), ∀ σ ∈ cs[i]?,
      Holding P P.folds.val[i]! (min (d - P.weighed.val) (P.folds.val[i]!).blocks.val.length) v.val[i] σ)
    (there : cs ≠ [] → P.weighed.val < d + 1 ∧ ∀ f ∈ P.folds.val, d + 1 - P.weighed.val - 1 < f.levels.val.length →
      GroupsThere x f (d + 1 - P.weighed.val - 1) ∧ Check.KeptThere P f x.mem (d + 1 - P.weighed.val - 1))
    {t : Tape} {coins} (G : Gives coins t 64) {a}
    (e : (P.folds.val.zip cs).foldlM (foldOne x (d + 1 - P.weighed.val - 1) t) (true, [], 64) = some a) :
    run.Run.taken_loop ⟨0#usize, v.len⟩ P s v n coins true ⦃ p v' coins' good => p = P ∧ good = a.1 ∧ Gives coins' t a.2.2 ∧
      v'.val.length = cs.length ∧ a.2.1.length = cs.length ∧ (good → ∀ i (h : i < v'.val.length), ∀ σ ∈ a.2.1[i]?,
        Holding P P.folds.val[i]! (min (d + 1 - P.weighed.val) (P.folds.val[i]!).blocks.val.length) v'.val[i] σ) ⦄ := by
  subst ep
  generalize hL : d + 1 - x.plan.weighed.val - 1 = l at *
  have zl : (x.plan.folds.val.zip cs).length = cs.length := by simp [hf]
  unfold run.Run.taken_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec check.Claim × mldsa.keccak.Stream × Bool) => ∃ b,
    ((x.plan.folds.val.zip cs).drop k).foldlM (foldOne x l t) b = some a ∧ z.2.2 = b.1 ∧ Gives z.2.1 t b.2.2 ∧ z.1.val.length = cs.length ∧
    b.2.1.length = k ∧ (∀ i, k ≤ i → z.1.val[i]? = v.val[i]?) ∧ (z.2.2 → ∀ i < k, ∀ c ∈ z.1.val[i]?, ∀ σ ∈ b.2.1[i]?,
      Holding x.plan x.plan.folds.val[i]! (min (d + 1 - x.plan.weighed.val) (x.plan.folds.val[i]!).blocks.val.length) c σ)) _ _ _ _ (by simp)
    ⟨_, e, rfl, G, hl, rfl, fun _ _ => rfl, fun _ _ => nofun⟩ ?_ ?_
  · rintro i it it' ⟨u, st, good⟩ hi ei ⟨b, e1, rfl, g, l1, l2, same, ok'⟩
    have hi : i.val < cs.length := by simpa [hl] using hi
    have l1 : u.val.length = cs.length := l1
    have hi' : i.val < x.plan.folds.val.length := by omega
    obtain ⟨w1, w2⟩ := there (List.ne_nil_of_length_pos (by omega))
    have mem := List.getElem_mem hi'
    have len := levels_len h mem
    have at' : x.plan.folds.val[i.val]! = x.plan.folds.val[i.val] := getElem!_pos x.plan.folds.val _ hi'
    have old := hc i.val (by omega) cs[i.val] (by simp)
    have cur : u.val[i.val]? = some (v.val[i.val]'(by omega)) := by rw [same _ le_rfl]; simp
    rw [List.drop_eq_getElem_cons (by omega), List.foldlM_cons, List.getElem_zip] at e1
    obtain ⟨b', e2, e3⟩ := Option.bind_eq_some_iff.1 e1
    have grow {u' : List check.Claim} {c σ} (hu : ∀ j, j ≠ i.val → u'[j]? = u.val[j]?) (hc : u'[i.val]? = some c) (good : b.1)
        (new : Holding x.plan x.plan.folds.val[i.val]! (min (d + 1 - x.plan.weighed.val) (x.plan.folds.val[i.val]!).blocks.val.length) c σ) :
        ∀ j < i.val + 1, ∀ c ∈ u'[j]?, ∀ τ ∈ (b.2.1 ++ [σ])[j]?,
          Holding x.plan x.plan.folds.val[j]! (min (d + 1 - x.plan.weighed.val) (x.plan.folds.val[j]!).blocks.val.length) c τ := by
      intro j hj c' h1 τ h2
      by_cases q : j = i.val
      · subst q
        rw [Option.mem_def, hc] at h1
        rw [Option.mem_def, List.getElem?_append_right (by omega), l2, Nat.sub_self] at h2
        cases h1; cases h2; exact new
      · rw [List.getElem?_append_left (by omega)] at h2
        exact ok' good j (by omega) c' (hu j q ▸ h1) τ h2
    dsimp only at *
    simp only [run.Run.taken_loop.body, ei, bind_tc_ok]
    step as ⟨f, hf'⟩
    step as ⟨i1, h1⟩
    step as ⟨lv, h2⟩
    have h2 : lv.val = l := by omega
    clear hL
    have hL : d - x.plan.weighed.val = l ∧ d + 1 - x.plan.weighed.val = l + 1 := by omega
    subst hf'
    unfold foldOne at e2
    cases hb : b.1
    · rw [if_neg (by simp [hb])] at e2
      cases e2
      rw [if_neg nofun]
      exact (spec_ok _).2 ⟨_, rfl, _, e3, hb.symm, g, l1, by simp [l2], fun j hj => same j (by omega), nofun⟩
    rw [if_pos rfl]
    by_cases q : l < x.plan.folds.val[i.val].levels.val.length
    · rw [if_pos ⟨hb, q⟩] at e2
      obtain ⟨⟨o, j⟩, e4, rfl⟩ := Option.map_eq_some_iff.1 e2
      rw [if_pos (by rw [UScalar.lt_equiv, vec_len_val, h2]; exact q)]
      step as ⟨c, back, ec, eb⟩
      have ec : c = v.val[i.val]'(by omega) := by rw [ec]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans cur)
      rw [at', show min (d - x.plan.weighed.val) x.plan.folds.val[i.val].blocks.val.length = lv.val by omega, ← ec] at old
      have law := fold_law (x := x) W h mem S lv c _ (by omega) old (h2 ▸ (w2 _ mem q).1) st t _ o j
        (h2 ▸ (w2 _ mem q).2) g (h2 ▸ e4)
      step with law as ⟨good, c', st', g', res⟩
      refine ⟨_, rfl, _, e3, ?_, g', by simp [eb, l1], by simp [l2], fun j hj => ?_, fun gd => ?_⟩
      · cases o <;> exact res.1
      · simp only [eb, alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_ne (by omega)]; exact same j (by omega)
      · cases o with
        | none => exact absurd (res.1.symm.trans gd) nofun
        | some σ =>
          refine grow (c := c') (fun j hj => ?_) ?_ hb ?_
          · simp only [eb, alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (Ne.symm hj)
          · simp only [eb, alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (by omega)
          · rw [at', show min (d + 1 - x.plan.weighed.val) x.plan.folds.val[i.val].blocks.val.length = lv.val + 1 by omega]
            exact res.2
    · rw [if_neg fun z => q z.2] at e2
      cases e2
      rw [if_neg (by rw [UScalar.lt_equiv, vec_len_val, h2]; exact q)]
      refine (spec_ok _).2 ⟨_, rfl, _, e3, hb.symm, g, l1, by simp [l2], fun j hj => same j (by omega), fun _ => grow (fun _ _ => rfl) cur hb ?_⟩
      rw [at'] at old ⊢
      rwa [show min (d + 1 - x.plan.weighed.val) x.plan.folds.val[i.val].blocks.val.length =
        min (d - x.plan.weighed.val) x.plan.folds.val[i.val].blocks.val.length by omega]
  · rintro it it' ⟨u, st, good⟩ ei ⟨b, e1, rfl, g, l1, l2, -, ok'⟩
    have vl : v.len.val = cs.length := by simp [hl]
    rw [List.drop_of_length_le (by omega), List.foldlM_nil] at e1
    cases e1
    simp only [run.Run.taken_loop.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, g, l1, l2.trans vl, fun gd i hi σ => ok' gd i (by dsimp only at *; omega) _ (by simp) σ⟩

theorem taken_spec [seed_engine.Ext] (W : Words64) (h : Runnable x.plan)
    (R : Runs r x) (hs : x.stage = .Sent) (reply : Slice U8) {a : Move Unit} (e : taken x (bytes reply.val) = .ok a) :
    run.Run.taken r reply ⦃ o r' => Ends (fun _ _ => True) o { r' with stage := .Ready } (a.1, { a.2 with stage := .Ready }) ⦄ := by
  obtain ⟨ep, em, es, er, el⟩ := R.fixed
  obtain ⟨eg, -, ed, ek, eo⟩ := R.view
  have lt := (R.bounds.2.2.2 hs).1
  have := h.plain.lengths.2.2.2.2.2.1
  have := umax W
  rw [cap_eq] at *
  have K {s m} (S : Shows x.plan s.publics.val m.publics) : Remains { r with store := s, stage := .Ready } { x with mem := m, stage := .Ready } :=
    let m := R.remains; ⟨m.fixed, m.view, S, m.coins, m.waiting, m.tables, m.panels, m.bounds, m.unused, m.seals⟩
  unfold taken at e
  unfold run.Run.taken
  step as ⟨n, hn⟩
  have hn : n.val = x.done + 1 := by omega
  step with ((sizesParts_holds W r.plan (ep ▸ h.plain) (ep ▸ h.parts.1) n (by omega) (by rw [ep]; omega)).2.2.2 r.me (me_lt32 h.plain R)).2 as ⟨len, hlen⟩
  rw [ep, hn, em, h.plain.tail_batch h.batch.1, sumBytes_none h.unguarded, Nat.add_zero] at hlen
  dsimp only at e
  rw [bytes_length] at e
  by_cases c : reply.val.length = seenBy x.plan (x.done + 1) x.me
  swap
  · rw [if_pos c, halts_pure] at e
    subst e
    rw [if_pos (by simpa [UScalar.eq_equiv, hlen] using c)]
    exact (spec_ok _).2 ⟨rfl, K R.store.publics⟩
  rw [if_neg (not_not.2 c)] at e
  rw [if_neg (by simpa [UScalar.eq_equiv, hlen] using c)]
  step with unsealed_spec W h.plain R.core R.seals.2.2 lt reply (n := reply.val.length) (by rw [sumBytes_none h.unguarded]; rfl) as ⟨o, ho⟩
  rw [untagged_plain h.unguarded, if_neg (by simp)] at ho
  obtain ⟨u, rfl, ho⟩ : ∃ u, o = .Ok u ∧ bytes u.val = bytes reply.val := by cases o; exacts [⟨_, rfl, ho⟩, ho.elim]
  obtain rfl : reply = u := Slice.ext _ _ (bytes_injective ho).symm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨ch, hch⟩
  step with Batch.Proof.OnSlots.take_places_spec W h.plain h.parts.1 h.parts.2 R.core lt (R.bounds.2.2.2 hs).2 reply c.ge ch (by rw [← hn, ← eg]; exact hch) as ⟨o, r1, ch1, e1, S, ho⟩
  generalize r1.store = s at *
  subst e1
  cases q : (readAll x (bytes reply.val)).ok with
  | error z =>
    rw [q] at ho e
    rw [if_pos nofun, halts_pure] at e
    subst e ho
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨rfl, K S.publics⟩
  | ok z =>
  rw [q] at ho e
  rw [if_neg (not_not.2 rfl)] at e
  obtain ⟨b, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  obtain ⟨rfl, ho⟩ := ho
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with close_spec ho as ⟨g, coins, hg, G⟩
  generalize oracle "seed-engine/chain" _ = t at *
  apply spec_bind (Pₘ := fun _ => True)
  · split <;> simp
  rintro ws -
  apply spec_bind (Pₘ := fun _ => True)
  · split <;> step
  rintro u -
  step as ⟨hd, hhd⟩
  simp only [hhd, if_true, bind_tc_ok]
  obtain ⟨nx, nr⟩ := no_link h R
  have nl : r.plan.link = none := ep ▸ h.batch.2.1
  have same : { r.plan with link := none } = r.plan := by rw [← nl]
  simp only [nl, bind_tc_ok]
  have L : Option.Rel (IsLinked x.plan) r.link x.link ∧ ∀ y ∈ x.link, x.plan.link.isSome ∧ y.factors.length = x.plan.factors.val.length ∧
      (y.coin.isSome → ∀ l ∈ x.plan.link, l.after.val + 3 ≤ x.done + 1) := ⟨R.link.1, by simp [nx]⟩
  show (run.after.Run.judged { r with plan := { r.plan with link := none }, store := s, g := g, done := n } n reply >>= _) ⦃ _ ⦄
  rw [same]
  step with Take.judged_spec { r with store := s, g := g, done := n } (ep ▸ basic h) n reply as ⟨o, r2, h1, h2⟩
  subst h1 h2
  dsimp only
  step with Take.active_spec { r with store := s, g := g, done := n } R.unused.2.2 n coins as ⟨gd, r3, c3, h1, h2, h3⟩
  subst h1 h2 h3
  obtain ⟨nd, e2⟩ := need_bind.1 e2
  have fl := fold_loop (x := { x with mem := (readAll x (bytes reply.val)).mem, g := read t 0 64, done := x.done + 1 }) W rfl h S r.claims n hn
    R.claims.1 R.claims.2.1 R.claims.2.2 nd G (draws_ok.1 e2)
  dsimp only at fl
  rw [← ep] at fl
  step with fl as ⟨p, v, c4, good, h1, h2, h3, h4, h5, h6⟩
  subst h1 h2
  rw [ep] at h6
  split <;> rename_i z
  · rw [spec_ok]
    exact ⟨trivial, ⟨ep, em, es, er, el⟩, ⟨hg, rfl, hn, ek, eo⟩, S, L, ⟨h4.trans h5.symm, h5.trans_le R.claims.2.1, h6 z⟩, .some h3, R.waiting,
      R.tables, R.panels, ⟨R.bounds.1, lt, nofun, nofun⟩, R.unused, R.seals⟩
  · rw [spec_ok]
    exact ⟨rfl, ⟨ep, em, es, er, el⟩, ⟨hg, hn⟩, S.publics, .some h3, R.waiting, R.tables, R.panels, ⟨R.bounds.1, lt⟩, ⟨R.unused.1, R.unused.2.1⟩, R.seals⟩

theorem take_spec (O : Others) (W : Words64) {X : seed_engine.Ext} {aes : Cipher} (A : Aes X aes) (L : Aligns X) {k} (reply : Slice U8) {e x'}
    (h : Runnable x.plan) (R : Runs r x) (F : Paired k) (eq : take aes k x (bytes reply.val) = .ok (e, x')) :
    run.Run.take r k reply ⦃ o r' => Matches (fun _ _ => True) o e ∧ Runs r' x' ⦄ := by
  obtain ⟨a, ea, eq⟩ := halts_map.1 eq
  have fin {o : core.result.Result Unit Abort} {r' : run.Run} (E : Ends (fun _ _ => True) o { r' with stage := .Ready } (a.1, { a.2 with stage := .Ready })) :
      run.Run.ends { r' with stage := .Ready } o ⦃ o r' => Matches (fun _ _ => True) o e ∧ Runs r' x' ⦄ := by
    have := ends_spec E
    rwa [eq] at this
  have K : Remains { r with stage := .Ready } { x with stage := .Ready } :=
    let m := R.remains; ⟨m.fixed, m.view, m.publics, m.coins, m.waiting, m.tables, m.panels, m.bounds, m.unused, m.seals⟩
  unfold run.Run.take
  rw [if_neg (by simp [R.seals.1])]
  step with runFits_spec W R k as ⟨b, hb⟩
  rw [R.view.2.1]
  by_cases c : x.On k
  swap
  · rw [if_neg fun z => c z.1, if_neg fun z => c z.1, halts_pure] at ea
    subst ea
    rw [if_neg (mt hb.1 c), bind_tc_ok]
    exact fin ⟨rfl, K⟩
  rw [if_pos (hb.2 c)]
  cases hs : x.stage <;> simp only [hs, c, true_and, reduceCtorEq, if_true, if_false] at ea <;> dsimp only
  case Joined =>
    obtain ⟨⟨o, r'⟩, e, E⟩ := spec_imp_exists (joined_spec O W A L h R F c reply ea)
    rw [e, bind_tc_ok]
    show (ok (r', o) >>= _) ⦃ _ ⦄
    rw [bind_tc_ok]
    exact fin E
  case Sent =>
    obtain ⟨⟨o, r'⟩, e, E⟩ := spec_imp_exists (taken_spec W h R hs reply ea)
    rw [e, bind_tc_ok]
    show (ok (r', o) >>= _) ⦃ _ ⦄
    rw [bind_tc_ok]
    exact fin E
  all_goals
    cases halts_pure.1 ea
    rw [bind_tc_ok]
    exact fin ⟨rfl, K⟩

end Refine.SeedEngine.Batch.OnSlots.Proof
