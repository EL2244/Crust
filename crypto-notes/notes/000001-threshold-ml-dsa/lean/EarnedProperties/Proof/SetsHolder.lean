import EarnedProperties.Proof.SetsRel
/-! # Any signer set: each request to a holder -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
variable {G : Sharing} {pr : Price} {D : Any.Draws G} {V : PieceSet G} {late : Bool} {a : Rho × Mat} {key : Key (moved G V)} {checks : Checks G}
  {o i : Party G} {T : Tab (Both D V)} {s : State G} {d : Desk G} {t : Any.State (moved G V)} {p : Purses (moved G V) Bytes} {k h : ℕ} {α β : Type}

/-! ## The static party -/
section
variable {H : Sharing} (E : Any.Draws H) (a : Rho × Mat) (y : Key H) (s : Any.State H) (h : ℕ)
def baseReveal (msg : Bytes) (live : Fin H.ρ.K → Option H.ρ.Fine) (i : Party H) : Any.Session H → Any.Step E ((Seed × (Party H → Tag)) × Any.State H)
  | .refined u => do
    let r ← Any.reveal E i (.of a (← need s.key)) u msg live
    pure ((u.sd', r.1), { s.put h i (.revealed r.2) (s.books i) with approved := msg :: s.approved })
  | _ => failure
def baseSign (sds : Fin H.ρ.T → Seed) (tags : Party H → Tag) (i : Party H) : Any.Session H → Any.Step E ((Fin H.ρ.K → Bool) × Any.State H)
  | .revealed u => do
    let r ← Any.sign E i a.2 (← need s.gid) y u sds tags
    pure (fun j => (r j).isSome, { s.put h i (.flagged u.toOpened r) (s.books i) with
      flags := (List.finRange _).filterMap (fun j => (r j).map fun x => (i, u.S, u.vw, j, x.1.input)) ++ s.flags })
  | _ => failure
def baseRespond (c : Prop) (js : List (Fin H.ρ.K)) (i : Party H) : Any.Session H → Any.Step E (List Masked × Any.State H)
  | .flagged v ready => do test (c ∧ ∀ j ∈ js, (ready j).isSome); (js.mapM (RimeEarned.AnySet.give E y h i v ready)).run s
  | _ => failure
variable {E a y s h} {cs : Checks H}
theorem base_reveal (msg live) : RimeEarned.AnySet.step E late a y cs (.reveal h msg live) s = s.take E h (baseReveal E a s h msg live) := by
  show Any.answer E a y (.reveal h msg live) s = _
  rw [Any.answer]; rfl
theorem base_sign (sds tags) : RimeEarned.AnySet.step E late a y cs (.sign h sds tags) s = s.take E h (baseSign E a y s h sds tags) := by
  show Any.answer E a y (.sign h sds tags) s = _
  rw [Any.answer]; rfl
theorem base_expire : RimeEarned.AnySet.step E late a y cs (.expire h) s = (fun r => ((), r.2)) <$> s.take (β := Unit) E h fun _ _ => failure := rfl
theorem base_respond (u js) (p : Purses H Bytes) : RimeEarned.AnySet.party pr E late a y cs (.respond u h js) (s, p) =
    if ¬ p.Owns h u then pure (.refused, s, p) else if p.Short pr u js then pure (.wait, s, p) else
      (fun r => r.1.elim (.refused, r.2, p) fun z => (.sent z, r.2, p.pay pr h u js)) <$> s.take E h (baseRespond E y s h (p.Room pr h js) js) := by
  rw [RimeEarned.AnySet.party]; rfl
theorem ev_take {X : Tab (Val E)} {i u} (e : s.sessions[h]? = some (i, u)) (f : Party H → Any.Session H → Any.Step E (β × Any.State H)) :
    ev X (s.take E h f) = (ev X (f i u).run).map fun r => r.elim (none, s.put h i .gone ((s.books i).closed u.slots)) fun r => (some r.1, r.2) := by
  rw [Any.State.take, e, Option.elim_some, ev_map]
end

section
variable {K : ℕ} {U : Type} {q : Purse K U} {u v : U} {js : List (Fin K)}
theorem earn_self : (q.earn pr u).credit u = min pr.C (q.credit u + K) := by simp only [Purse.earn, update_self]
theorem earn_ne (e : v ≠ u) : (q.earn pr u).credit v = q.credit v := update_of_ne e ..
theorem pay_self : (q.pay pr h u js).credit u = q.credit u - js.length * pr.D := by simp only [Purse.pay, update_self]
theorem pay_ne (e : v ≠ u) : (q.pay pr h u js).credit v = q.credit v := update_of_ne e ..
end

/-! ## The layer over the static party -/
variable (pr D V late a key checks) in
abbrev host := beside (U := Keyed.Ans (G := G)) (RimeEarned.AnySet.party (U := Bytes) pr (drawsAt D V) late a key checks)
theorem routed (c : Any.Code D α) (v) : (c.via (route D V o)).serve (host pr D V late a key checks) v = (·, v) <$> c.via (outer D V) := by
  rw [serve_via, ← serve_still]
  congr 1; funext z v
  rcases z with _ | _ | _
  exacts [rfl, by rw [route, serve_map, outer, Functor.map_map]; rfl, rfl]
theorem ev_routed (c : Any.Code D α) (v) : ev T ((c.via (route D V o)).serve (host pr D V late a key checks) v) = (ev (tabO T) c).map (·, v) := by
  rw [routed, ev_map, ev_outer]
theorem ev_down (m) (f : _ → Above D V α) (v) : ev T ((down D V m >>= f).serve (host pr D V late a key checks) v) =
    (ev (tabS T) (RimeEarned.AnySet.party pr (drawsAt D V) late a key checks m v)).bind fun r => ev T ((f r.1).serve (host pr D V late a key checks) r.2) := by
  rw [serve_seq, down, serve_call, ev_bind]
  exact congrArg (Option.bind · _) (ev_left T _)
variable (pr late a key checks o T s d t p) in
/-- The layer's answer follows from the party's, and the states stay related. -/
def Answered (m : Request G Bytes) : Prop := ∀ r, ev (tabA T) (party pr D late a (keyOf V key) checks m (s.at (target m), (s.seats (target m)).purse)) = some r →
  ∃ d' v, ev T ((toHolder D a V o m d).serve (host pr D V late a key checks) (t, p)) = some ((r.1, d'), v) ∧
    ∀ c, Rel (s.with (target m) ⟨r.2.1, r.2.2, c⟩) d' v.1 v.2
variable (R : Rel s d t p) (hi : i ∉ V.1) (c : Bytes)
include R hi

theorem answered_open (S list sums) : Answered pr late a key checks o T s d t p (.base (i, c) (.open k S list sums)) := by
  intro r hr
  obtain ⟨o1, o2⟩ := R.owns (k := k) hi (i, c)
  simp only [toHolder]
  rw [ev_down]
  simp only [RimeEarned.AnySet.party, party, RimeEarned.AnySet.turned, target, o1] at hr ⊢
  by_cases ow : (s.seats i).purse.Owns k (i, c) <;> simp only [ow, ↓reduceIte] at hr ⊢
  swap; · cases hr; exact ⟨d, (_, _), rfl, R.idle hi⟩
  obtain ⟨u, P⟩ := (R.holds i hi).placed k _ (o2 ow)
  simp only [Option.elim_none, step_open, base_open, ev_map, ev_take P.2.1, ev_take (s := s.at i) P.1] at hr ⊢
  have lose := R.lose hi (o2 ow) u
  cases u with
  | committed u =>
    simp -index only [sessionAt, onOpen, ev_obind, ev_need, ev_test, ev_lift, ev_opure, viewS, askA, R.low.2, Option.bind_some] at hr ⊢
    rcases hg : s.gid with _ | g <;> rw [hg] at hr
    · cases hr; exact ⟨d, (_, _), rfl, lose⟩
    simp only [Option.elim_some] at hr ⊢
    split_ifs at hr with q
    swap; · cases hr; erw [if_neg q]; exact ⟨d, (_, _), rfl, lose⟩
    erw [if_pos q]
    rcases hv : cells T (.view g S list sums) with _ | vw <;> rw [hv] at hr <;> cases hr
    rw [R.game.2.1, hg, Option.getD_some]
    simp only [Option.elim_some, Option.map_some, Option.bind_some, Option.isNone_some, Bool.false_eq_true, if_false, serve_map, ev_map, ev_routed]
    rw [askO, hv]
    refine ⟨_, _, rfl, fun l => ?_⟩
    have H := R.holds i hi
    refine R.put hi (o2 ow) (u := .opened _) (p' := p.earn pr (i, c)) (v := ⟨_, (s.seats i).purse.earn pr (i, c), l⟩) (X := p.sent (d.number i k)) rfl
      (by rw [H.books]; rfl) ⟨rfl, rfl⟩ (by simp only [Any.State.put, update_self, H.books]) ⟨fun _ => .inl, fun _ => id⟩ ⟨rfl, rfl⟩
      ⟨by rw [P.2.2.1.2, update_eq_self]; rfl, (update_eq_self ..).symm⟩ ⟨fun c' => ?_, fun l n c' => earn_ne fun e => n (congrArg Prod.fst e)⟩ rfl
      ⟨rfl, rfl, rfl, rfl⟩
    by_cases e : c' = c
    · subst e; rw [earn_self, earn_self, H.credit]
    · rw [earn_ne fun z => e (congrArg Prod.snd z), earn_ne fun z => e (congrArg Prod.snd z), H.credit]
  | _ => cases hr; exact ⟨d, (_, _), rfl, lose⟩
theorem answered_refine (sds es) : Answered pr late a key checks o T s d t p (.base (i, c) (.refine k sds es)) := by
  intro r hr
  obtain ⟨o1, o2⟩ := R.owns (k := k) hi (i, c)
  simp only [toHolder]
  rw [ev_down]
  simp only [RimeEarned.AnySet.party, party, RimeEarned.AnySet.turned, target, o1] at hr ⊢
  by_cases ow : (s.seats i).purse.Owns k (i, c) <;> simp only [ow, ↓reduceIte] at hr ⊢
  swap; · cases hr; exact ⟨d, (_, _), rfl, R.idle hi⟩
  obtain ⟨u, P⟩ := (R.holds i hi).placed k _ (o2 ow)
  simp only [Option.elim_none, step_refine, base_refine, ev_map, ev_take P.2.1, ev_take (s := s.at i) P.1] at hr ⊢
  have lose := R.lose hi (o2 ow) u
  cases u with
  | opened u =>
    simp only [sessionAt, onRefine, ev_obind, ev_need, ev_opure, R.low.2, Option.bind_some] at hr ⊢
    rcases hg : s.gid with _ | g <;> rw [hg] at hr
    · cases hr; exact ⟨d, (_, _), rfl, lose⟩
    simp only [Option.elim_some] at hr ⊢
    rw [refine_ev]
    rcases hx : ev (tabA T) (Any.refine D a.2 g u sds es).run with _ | _ | x <;> rw [hx] at hr <;> cases hr
    · exact ⟨d, (_, _), rfl, lose⟩
    obtain ⟨e0, e1, e2, sets, e3, e4⟩ := refine_trace hx
    obtain ⟨t1, t2, t3, t4⟩ : Opens _ u := P.2.2.2
    rw [R.game.2.1, hg, t2, t3, t4]
    simp only [Option.elim_some, Option.map_some, Option.bind_some, Option.isNone_some, Bool.false_eq_true, if_false, ev_routed, ev_bind, ev_pure]
    erw [e1, Option.bind_some, e3, Option.bind_some, askO, e2]
    refine ⟨_, _, rfl, fun l => ?_⟩
    rw [(R.holds i hi).books]
    exact R.step hi (o2 ow) (u := .refined x.2) ⟨by rw [e0]; exact ⟨t1, rfl, rfl, rfl⟩, rfl, e4⟩ _ ⟨fun _ => .inl, fun _ => id⟩ l
  | _ => cases hr; exact ⟨d, (_, _), rfl, lose⟩
theorem answered_reveal (msg live) : Answered pr late a key checks o T s d t p (.base (i, c) (.reveal k msg live)) := by
  intro r hr
  obtain ⟨o1, o2⟩ := R.owns (k := k) hi (i, c)
  simp only [toHolder]
  rw [ev_down]
  simp only [RimeEarned.AnySet.party, party, RimeEarned.AnySet.turned, target, o1] at hr ⊢
  by_cases ow : (s.seats i).purse.Owns k (i, c) <;> simp only [ow, ↓reduceIte] at hr ⊢
  swap; · cases hr; exact ⟨d, (_, _), rfl, R.idle hi⟩
  obtain ⟨u, P⟩ := (R.holds i hi).placed k _ (o2 ow)
  simp only [Option.elim_none, step_reveal, base_reveal, ev_map, ev_take P.2.1, ev_take (s := s.at i) P.1] at hr ⊢
  have lose := R.lose hi (o2 ow) u
  cases u with
  | refined u =>
    simp only [sessionAt, onReveal, baseReveal, ev_obind, ev_need, ev_opure, R.low.1, Option.bind_some] at hr ⊢
    rcases hg : s.key with _ | g <;> rw [hg] at hr
    · cases hr; exact ⟨d, (_, _), rfl, lose⟩
    simp only [Option.elim_some] at hr ⊢
    rcases hx : ev (tabA T) (reveal D i (.of a g) u msg live).run with _ | x <;> rw [hx] at hr
    · cases hr
    obtain ⟨e0, e1⟩ := reveal_ev hi hx
    rw [e0]
    rcases x with _ | x <;> cases hr
    · exact ⟨d, (_, _), rfl, lose⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := e1 x rfl
    obtain ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩ : Refines _ u := P.2.2.2
    rw [t4]
    simp only [Option.elim_some, Option.map_some, Option.bind_some, ev_routed, ev_bind, R.game.1, hg, Option.getD_some, t1, e3, ev_pure]
    rw [askO, e4, Option.bind_some, e5]
    refine ⟨_, _, rfl, fun l => ?_⟩
    rw [(R.holds i hi).books]
    exact R.step hi (o2 ow) (u := .revealed x.2) (by rw [e1]; exact ⟨⟨⟨rfl, t2, t3, rfl⟩, t5, t6⟩, rfl, rfl, e2⟩) _
      ⟨fun m hm => (List.mem_cons.1 hm).elim (fun e => .inr (e ▸ List.mem_cons_self)) .inl, fun _ => List.mem_cons_of_mem _⟩ l
  | _ => cases hr; exact ⟨d, (_, _), rfl, lose⟩
theorem answered_expire : Answered pr late a key checks o T s d t p (.base (i, c) (.expire k)) := by
  intro r hr
  obtain ⟨o1, o2⟩ := R.owns (k := k) hi (i, c)
  simp only [toHolder]
  rw [← bind_pure_comp, ev_down]
  simp only [RimeEarned.AnySet.party, party, RimeEarned.AnySet.turned, target, o1] at hr ⊢
  by_cases ow : (s.seats i).purse.Owns k (i, c) <;> simp only [ow, ↓reduceIte] at hr ⊢
  swap; · cases hr; exact ⟨d, (_, _), rfl, R.idle hi⟩
  obtain ⟨u, P⟩ := (R.holds i hi).placed k _ (o2 ow)
  simp only [Option.elim_none, step_expire, base_expire, ev_map, ev_take P.2.1, ev_take (s := s.at i) P.1] at hr ⊢
  cases hr
  exact ⟨d, (_, _), rfl, R.lose hi (o2 ow) u⟩
/-- Sign, once the layer has the tags that are due from V. -/
theorem answered_sign (sds tags) {due} (hd : ev (tabO T) (each _ fun l => if l ∈ (d.trace (d.number i k)).S ∩ V.1 then
      Any.Code.tag D (d.trace (d.number i k)).vw l i else pure (tags l)) = some due) :
    Answered pr late a key checks o T s d t p (.base (i, c) (.sign k sds tags)) := by
  intro r hr
  obtain ⟨o1, o2⟩ := R.owns (k := k) hi (i, c)
  simp only [toHolder]
  rw [serve_seq, ev_bind, ev_routed, hd]
  simp only [Option.map_some, Option.bind_some]
  simp only [party, RimeEarned.AnySet.turned, target] at hr
  by_cases ow : (s.seats i).purse.Owns k (i, c)
  swap
  · simp only [ow, ↓reduceIte] at hr; cases hr
    split_ifs <;> [rw [← bind_pure_comp, ev_down]; rw [ev_down]] <;> simp only [RimeEarned.AnySet.party, RimeEarned.AnySet.turned, o1, ow, ↓reduceIte] <;>
      exact ⟨d, (_, _), rfl, R.idle hi⟩
  obtain ⟨u, P⟩ := (R.holds i hi).placed k _ (o2 ow)
  have lose := R.lose hi (o2 ow) u
  simp only [ow, ↓reduceIte, Option.elim_none, step_sign, ev_map, ev_take (s := s.at i) P.1] at hr
  split_ifs with q
  · rw [← bind_pure_comp, ev_down]
    simp only [RimeEarned.AnySet.party, RimeEarned.AnySet.turned, o1, ow, ↓reduceIte, Option.elim_none, base_expire, ev_map,
      ev_take P.2.1]
    cases u with
    | revealed u =>
      obtain ⟨⟨⟨t1, -, -, t4⟩, -⟩, -⟩ : Traced _ (.revealed u) := P.2.2.2
      rw [t1, t4] at hd
      simp only [onSign, ev_obind, ev_need, ev_opure, Option.bind_some] at hr
      rcases hg : s.gid with _ | g <;> rw [hg] at hr
      · cases hr; exact ⟨d, (_, _), rfl, lose⟩
      simp only [Option.elim_some] at hr
      rcases hx : ev (tabA T) (sign D i a.2 g (keyOf V key) u sds tags).run with _ | _ | x <;> rw [hx] at hr <;> cases hr
      exacts [⟨d, (_, _), rfl, lose⟩, (q (sign_due hd hi hx)).elim]
    | _ => cases hr; exact ⟨d, (_, _), rfl, lose⟩
  rw [ev_down]
  simp only [RimeEarned.AnySet.party, RimeEarned.AnySet.turned, o1, ow, ↓reduceIte, Option.elim_none, base_sign, ev_map, ev_take P.2.1]
  cases u with
  | revealed u =>
    obtain ⟨⟨⟨t1, t2, t3, t4⟩, t5, t6⟩, t7, t8, t9⟩ : Traced _ (.revealed u) := P.2.2.2
    rw [t1, t4] at hd
    simp only [sessionAt, onSign, baseSign, ev_obind, ev_need, ev_opure, R.low.2, Option.bind_some] at hr ⊢
    rcases hg : s.gid with _ | g <;> rw [hg] at hr
    · cases hr; exact ⟨d, (_, _), rfl, lose⟩
    simp only [Option.elim_some] at hr ⊢
    rw [sign_ev hd hi (not_not.1 q)]
    rcases hx : ev (tabA T) (sign D i a.2 g (keyOf V key) u sds tags).run with _ | _ | x <;> rw [hx] at hr <;> cases hr
    · exact ⟨d, (_, _), rfl, lose⟩
    obtain ⟨pads, hits, e1, e2, e3⟩ := sign_trace hx t6 t9
    rw [R.game.2.1, hg, t2, t3, t5, t7, t8]
    simp only [Option.elim_some, Option.map_some, Option.bind_some, Option.isNone_some, Bool.false_eq_true, if_false, ev_routed, ev_bind, ev_pure]
    erw [e1, Option.bind_some, e2]
    refine ⟨_, _, rfl, fun l => ?_⟩
    rw [(R.holds i hi).books]
    refine R.step hi (o2 ow) (u := .flagged u.toOpened x) ?_ _ ⟨fun _ => .inl, fun _ => id⟩ l
    exact ⟨⟨t1, rfl, rfl, t4⟩, e3⟩
  | _ => cases hr; exact ⟨d, (_, _), rfl, lose⟩
omit R in
/-- The responses on a list. Sessions, keys and approvals stay, and the books of i move alike. -/
theorem gives_ev {v : Any.Opened G} {ready} {x : Trace G} (hx : Traced x (.flagged v ready)) : ∀ (js : List (Fin G.ρ.K)) (s : Any.State G) (t : Any.State (moved G V)),
    t.books i = s.books i → ∀ {r}, ev (tabA T) ((js.mapM (give D (keyOf V key) k i v ready)).run s).run = some r → (∀ j ∈ js, (ready j).isSome) →
    ∃ zs s' ys t', r = some (zs, s') ∧ ev (tabS T) ((js.mapM (RimeEarned.AnySet.give (drawsAt D V) key h i (openedAt V v) ready)).run t).run = some (some (ys, t')) ∧
      ev (tabO T) ((js.zip ys).mapM fun (j, z) => (z + ·) <$> masks D i (x.S ∩ V.1) x.vw j (x.hits j).1 (x.hits j).2) = some zs ∧
      ∃ b, (js = [] ∧ s' = s ∧ t' = t ∨ s' = s.put k i (.flagged v ready) b ∧ t' = t.put h i (.flagged (openedAt V v) ready) b)
  | [], s, t, _, r, e, _ => ⟨[], s, [], t, (Option.some.inj e).symm, rfl, rfl, s.books i, .inl ⟨rfl, rfl, rfl⟩⟩
  | j :: js, s, t, eb, r, e, all => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all j List.mem_cons_self)
    simp only [List.mapM_cons, StateT.run_bind, ev_obind] at e ⊢
    simp only [StateT.run, give, RimeEarned.AnySet.give, ev_obind, ev_need, hy, ev_lift, ev_opure, Option.bind_some, Option.elim_some] at e ⊢
    rcases hm : ev (tabA T) (masks D i (v.S.1.erase i) v.vw j y.2 y.1.c) with _ | m <;> rw [hm] at e
    · cases e
    obtain ⟨z, m', e1, e2, e3⟩ := masks_ev (key := key) hi hm
    simp only [Option.map_some, Option.bind_some, Option.elim_some] at e
    obtain ⟨r', e4, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨zs, s', ys, t', rfl, e5, e6, b, e7⟩ := gives_ev hx js _ (t.put h i (.flagged (openedAt V v) ready) ((t.books i).answered (v.first + j) y.1.I y.1.c))
      (by simp only [Any.State.put, update_self, eb]) e4 fun j' c => all j' (List.mem_cons_of_mem _ c)
    cases e
    refine ⟨_, _, z :: ys, t', rfl, ?_, ?_, ?_⟩
    · simp only [e1, Option.map_some, Option.bind_some, Option.elim_some]
      erw [e5]; rfl
    · simp only [List.zip_cons_cons, List.mapM_cons, ev_bind, ev_map, ev_pure, e6, hx.2 j y hy, Option.bind_some]
      rw [hx.1.1, hx.1.2.2.2, e2, ← e3]; rfl
    · rcases e7 with ⟨-, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, .inr ⟨rfl, by rw [eb]⟩⟩
      · exact ⟨b, .inr ⟨by simp only [Any.State.put, List.set_set, update_idem], by simp only [Any.State.put, List.set_set, update_idem]⟩⟩
theorem answered_respond (js) : Answered pr late a key checks o T s d t p (.respond (i, c) k js) := by
  intro r hr
  obtain ⟨o1, o2⟩ := R.owns (k := k) hi (i, c)
  have H := R.holds i hi
  have sh : p.Short pr (i, c) js ↔ (s.seats i).purse.Short pr (i, c) js := by unfold Purse.Short; rw [H.credit]
  simp only [toHolder]
  rw [ev_down]
  simp only [base_respond, party_respond, target, o1, sh] at hr ⊢
  by_cases ow : (s.seats i).purse.Owns k (i, c) <;> simp only [ow, not_true, not_false_eq_true, ↓reduceIte] at hr ⊢
  swap; · cases hr; exact ⟨d, (_, _), rfl, R.idle hi⟩
  by_cases w : (s.seats i).purse.Short pr (i, c) js <;> simp only [w, ↓reduceIte] at hr ⊢
  · cases hr; exact ⟨d, (_, _), rfl, R.idle hi⟩
  obtain ⟨u, P⟩ := H.placed k _ (o2 ow)
  simp only [ev_map, ev_take P.2.1, ev_take (s := s.at i) P.1] at hr ⊢
  have lose := R.lose hi (o2 ow) u
  cases u with
  | flagged v ready =>
    have ro : p.Room pr (d.number i k) js ↔ (s.seats i).purse.Room pr k js := by unfold Purse.Room; rw [P.2.2.1.2]
    simp only [sessionAt, onRespond, baseRespond, ev_obind, ev_test, Option.bind_some, ro] at hr ⊢
    by_cases q : (s.seats i).purse.Room pr k js ∧ ∀ j ∈ js, (ready j).isSome
    swap; · erw [if_neg q] at hr ⊢; cases hr; exact ⟨d, (_, _), rfl, lose⟩
    erw [if_pos q] at hr ⊢
    simp only [Option.elim_some] at hr ⊢
    rcases hx : ev (tabA T) ((js.mapM (give D (keyOf V key) k i v ready)).run (s.at i)).run with _ | x <;> rw [hx] at hr
    · cases hr
    obtain ⟨zs, s', ys, t', rfl, e1, e2, b, e3⟩ := gives_ev (h := d.number i k) hi P.2.2.2 js (s.at i) t H.books hx q.2
    cases hr
    obtain ⟨rfl, rfl⟩ := e3.resolve_left fun z => q.1.1 z.1
    rw [e1]
    simp only [Option.map_some, Option.bind_some, Option.elim_some, ev_routed, ev_bind, ev_pure]
    rw [List.take_of_length_le ((List.length_zip ..).trans_le ((min_le_left ..).trans (length_le q.1.2.1))), e2]
    refine ⟨d, (_, _), rfl, fun l => ?_⟩
    have := R.put hi (o2 ow) (u := .flagged v ready) (x := d.trace (d.number i k)) (p' := p.pay pr (d.number i k) (i, c) js)
      (v := ⟨(s.at i).put k i (.flagged v ready) b, (s.seats i).purse.pay pr k (i, c) js, l⟩) (t' := t.put (d.number i k) i (.flagged (openedAt V v) ready) b)
      (X := (s.seats i).purse.sent k ∪ js.toFinset) rfl rfl ⟨rfl, rfl⟩ (by simp only [Any.State.put, update_self]) ⟨fun _ => .inl, fun _ => id⟩ ⟨rfl, rfl⟩
      ⟨rfl, by rw [← P.2.2.1.2]; rfl⟩ ⟨fun c' => ?_, fun l n c' => pay_ne fun e => n (congrArg Prod.fst e)⟩ rfl P.2.2.2
    · rwa [note_self] at this
    by_cases e : c' = c
    · subst e; rw [pay_self, pay_self, H.credit]
    · rw [pay_ne fun z => e (congrArg Prod.snd z), pay_ne fun z => e (congrArg Prod.snd z), H.credit]
  | _ => cases hr; exact ⟨d, (_, _), rfl, lose⟩
end EarnedProperties.Sets
