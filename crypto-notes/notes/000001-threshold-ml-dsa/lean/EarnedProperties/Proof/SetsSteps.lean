import EarnedProperties.Proof.SetsInside
/-! # Any signer set: a holder's step with all tags and masks, from its step in the static game and the layer's calls -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
variable {G : Sharing} {D : Any.Draws G} {V : PieceSet G} {T : Tab (Both D V)} {i o : Party G} {A : Mat} {g : Dig} {key : Key (moved G V)}

/-! ## States under the other type -/
variable (V) in
abbrev openedAt (u : Any.Opened G) : Any.Opened (moved G V) := ⟨u.toCommitted, u.first, u.S, u.list, u.sums, u.vw⟩
variable (V) in
abbrev refinedAt (u : Any.Refined G) : Any.Refined (moved G V) := ⟨openedAt V u.toOpened, u.lows, u.kept⟩
variable (V) in
abbrev revealedAt (u : Any.Revealed G) : Any.Revealed (moved G V) := ⟨refinedAt V u.toRefined, u.mu, u.live⟩
variable (V) in
def sessionAt : Any.Session G → Any.Session (moved G V)
  | .committed u => .committed u | .opened u => .opened (openedAt V u) | .refined u => .refined (refinedAt V u)
  | .revealed u => .revealed (revealedAt V u) | .flagged u r => .flagged (openedAt V u) r | .gone => .gone
theorem slots_at (u : Any.Session G) : (sessionAt V u).slots = u.slots := by cases u <;> rfl
theorem mem_honest {S : Signers G} {l : Party G} : l ∈ (Any.Signers.honest (G := moved G V) S).erase i ↔ l ∈ S.1.erase i ∧ l ∉ V.1 := by
  simp only [Any.Signers.honest, mem_erase, mem_sdiff, and_assoc]

/-! ## Commit -/
theorem commit_eq (hi : i ∉ V.1) : (Any.commit D i A g).run.via (split D V) = (Any.commit (drawsAt D V) i A g).run.via (left _) := by
  have ob {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (x : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) β) :
      (x >>= f).run.via h = x.run.via h >>= fun o => o.elim (pure none) fun a => (f a).run.via h := by
    rw [OptionT.run_bind, Option.elimM, via_bind]; congr 1; funext o; cases o <;> rfl
  have li {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
      (liftM p : OptionT (Prog Q R) α).run.via h = some <$> p.via h := via_map h p some
  have ne {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (o : Option α) :
      (need o : OptionT (Prog Q R) α).run.via h = pure o := rfl
  have own (d) : (Any.Code.keyed D (.own i d)).via (split D V) = (Any.Code.keyed (drawsAt D V) (.own i d)).via (left _) := by
    rw [Any.Code.keyed, Any.Code.keyed, via_call, via_call, split, if_neg (show ¬ Touches V.1 (.own i d) from hi)]; exact id_map _
  have ask (c) : (Any.Code.ask D c).via (split D V) = valueOf D V c <$> (Any.Code.ask (drawsAt D V) (cellAt V c)).via (left _) := by
    rw [Any.Code.ask, Any.Code.ask, via_call, via_call]; rfl
  simp -index only [Any.commit, ob, li, ne, via_sample, via_each, via_map, own, ask, valueOf, cellAt, id_map]
  rfl

/-! ## Refine -/
theorem lows_of {β δ : Type} {x : Option (δ × Option β)} {d : δ} {v : β}
    (h : (x.map some).bind (fun o => o.elim (some none) fun x => (some (if x.1 = d then some () else none)).bind fun o => o.elim (some none) fun _ => some x.2) =
      some (some v)) (z : β) : x.map (·.2.getD z) = some v := by
  rcases x with _ | ⟨c, y⟩
  · cases h
  by_cases e : c = d <;> simp only [e, Option.map_some, Option.bind_some, Option.elim_some, if_true, if_false, Option.elim_none, reduceCtorEq,
    Option.some.injEq] at h
  simp [h]
theorem refine_ev (u : Any.Opened G) (sds es) : ev (tabS T) (Any.refine (drawsAt D V) A g (openedAt V u) sds es).run =
    (ev (tabA T) (Any.refine D A g u sds es).run).map (·.map fun r => (r.1, refinedAt V r.2)) := by
  simp only [Any.refine, ev_obind, ev_lift, ev_opure]
  rw [ev_oeach_congr (T := tabS T) (T' := tabA T) (f' := fun n => do let x ← Any.Code.ask D (.low g (u.S.at n) (sds n)); test (x.1 = (u.list n).1); need x.2)
    fun n => by simp -index only [ev_obind, ev_lift, ev_test, ev_need, lowS, askA]; rfl]
  rcases ev (tabA T) (each G.ρ.T _ : Any.Step D _).run with _ | _ | lows <;> simp only [Option.bind_some, Option.bind_none, Option.elim_some,
    Option.elim_none, Option.map_none, Option.map_some]
  rw [ev_each_congr (T := tabS T) (T' := tabA T) (f' := fun j => OptionT.run do
    let e ← need (es j)
    let I ← need (places A (low (u.sums j) - ∑ n, lows n j) (← Any.Code.ask D (.order u.vw sds j)) e)
    let r ← need (D.finer A (u.y j) I (← Any.Code.ask D (.draw u.tk 1 j)))
    pure (steps I r + u.fine j, (⟨e, I, (u.y j).1, (u.y j).2 + r⟩ : Kept G.ρ)))
    fun j => by simp -index only [ev_obind, ev_lift, ev_need, ev_opure, orderS, drawS, askA]]
  rw [view2S, askA]
  rcases ev (tabA T) (each G.ρ.K _ : Any.Code D _) with _ | r
  · rfl
  rcases cells T (.view2 u.vw sds es) with _ | vw <;> rfl
theorem refine_trace {u : Any.Opened G} {sds es r} (h : ev (tabA T) (Any.refine D A g u sds es).run = some (some r)) :
    r.2.toOpened = { u with vw := r.2.vw } ∧ ev (tabO T) (each _ fun n => (·.2.getD 0) <$> Any.Code.ask D (.low g (u.S.at n) (sds n))) = some r.2.lows ∧
    cells T (.view2 u.vw sds es) = some r.2.vw ∧ ∃ sets, ev (tabO T) (each _ fun j => (es j).elim (pure none) fun e =>
      (fun keys => (places A (low (u.sums j) - ∑ n, r.2.lows n j) keys e).map (e, ·)) <$> Any.Code.ask D (.order u.vw sds j)) = some sets ∧
      ∀ j, ∀ k ∈ r.2.kept j, sets j = some (k.e, k.I) := by
  simp only [Any.refine, ev_obind, ev_lift, ev_opure] at h
  rcases e1 : ev (tabA T) (each G.ρ.T _ : Any.Step D _).run with _ | _ | lows <;> rw [e1] at h <;> try cases h
  simp only [Option.bind_some, Option.elim_some] at h
  rcases e2 : ev (tabA T) (each G.ρ.K _ : Any.Code D _) with _ | v <;> rw [e2] at h <;> try cases h
  rw [askA] at h
  rcases e3 : cells T (.view2 u.vw sds es) with _ | vw <;> rw [e3] at h <;> cases h
  refine ⟨rfl, ev_each.2 fun n => ?_, rfl, ?_⟩
  · have := ev_oeach.1 e1 n
    simp -index only [ev_obind, ev_lift, ev_test, ev_need, askA] at this
    rw [ev_map, askO]; exact lows_of this 0
  have one (j) : ∃ x, ev (tabO T) ((es j).elim (pure none) fun e => (fun keys => (places A (low (u.sums j) - ∑ n, lows n j) keys e).map (e, ·)) <$>
      Any.Code.ask D (.order u.vw sds j)) = some x ∧ ∀ k ∈ (v j).map (·.2), x = some (k.e, k.I) := by
    have := ev_each.1 e2 j
    generalize v j = y at this ⊢
    simp -index only [ev_obind, ev_lift, ev_need, ev_opure, askA, Option.bind_some] at this
    rcases he : es j with _ | e <;> rw [he] at this
    · cases this; exact ⟨none, rfl, nofun⟩
    rcases hk : cells T (.order u.vw sds j) with _ | keys <;> simp only [hk, Option.elim_some, Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some, reduceCtorEq] at this
    refine ⟨_, by rw [Option.elim_some, ev_map, askO, hk]; rfl, fun k hk => ?_⟩
    rcases hI : places A (low (u.sums j) - ∑ n, lows n j) keys e with _ | I <;> rw [hI] at this
    · cases this; cases hk
    rcases hc : cells T (.draw u.tk 1 j) with _ | c <;> simp only [hc, Option.elim_some, Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some, reduceCtorEq] at this
    rcases hr : D.finer A (u.y j) I c with _ | x <;> rw [hr] at this <;> cases this <;> cases hk
    simp only [hI, Option.map_some]
  choose sets h1 h2 using one
  exact ⟨sets, ev_each.2 h1, h2⟩

/-! ## Reveal -/
theorem reveal_ev (hi : i ∉ V.1) {k : PK} {u : Any.Refined G} {msg live x} (h : ev (tabA T) (reveal D i k u msg live).run = some x) :
    ev (tabS T) (Any.reveal (drawsAt D V) i k (refinedAt V u) msg live).run = some (x.map fun r => (fun l => if l ∈ V.1 then 0 else r.1 l, revealedAt V r.2)) ∧
    ∀ r ∈ x, r.2 = ⟨{ u with vw := r.2.vw }, r.2.mu, live⟩ ∧ (∀ j, (live j).isSome → (u.kept j).isSome) ∧
      ev (tabO T) (digest (Any.Code.hash D) k msg) = some r.2.mu ∧ cells T (.view3 u.vw r.2.mu live) = some r.2.vw ∧
      ev (tabO T) (each _ fun l => if l ∈ u.S.1 ∩ V.1 then Any.Code.tag D r.2.vw i l else pure (if l ∈ V.1 then 0 else r.1 l)) = some r.1 := by
  simp -index only [reveal, Any.reveal, ev_obind, ev_lift, ev_opure, ev_test, digestS, digestO, view3S, askA, Option.bind_some] at h ⊢
  by_cases c : ∀ j, (live j).isSome → (u.kept j).isSome
  swap
  · rw [if_neg c] at h ⊢; cases h; exact ⟨rfl, nofun⟩
  rw [if_pos c] at h ⊢
  rcases e1 : ev (tabA T) (digest (Any.Code.hash D) k msg) with _ | mu <;> rw [e1] at h <;> try cases h
  simp only [Option.elim_some, Option.map_some, Option.bind_some] at h ⊢
  rcases e2 : cells T (.view3 u.vw mu live) with _ | vw <;> rw [e2] at h <;> try cases h
  simp only [Option.elim_some, Option.map_some, Option.bind_some] at h ⊢
  rcases e3 : ev (tabA T) (each G.N _ : Any.Code D _) with _ | tags <;> rw [e3] at h <;> cases h
  have e4 := ev_each.1 e3
  rw [(ev_each (v := fun l => if l ∈ V.1 then 0 else tags l)).2 fun l => ?_]
  · refine ⟨rfl, ?_⟩
    rintro _ ⟨⟩
    refine ⟨rfl, c, rfl, e2, ev_each.2 fun l => ?_⟩
    have := e4 l
    by_cases m : l ∈ V.1
    · have n : l ≠ i := fun q => hi (q ▸ m)
      simp only [mem_inter, mem_erase, m, n, and_true, true_and, ne_eq, not_false_eq_true, if_true] at this ⊢
      split_ifs at this ⊢
      exacts [(tag_beside T (.inr m) _).trans this, this]
    · simp only [mem_inter, m, and_false, if_false, ev_pure]
  · have := e4 l
    by_cases m : l ∈ V.1
    · simp only [mem_honest, m, not_true, and_false, if_false, if_true, ev_pure]
    · simp only [mem_honest, m, not_false_eq_true, and_true, if_false]
      split_ifs at this ⊢
      exacts [(tag_below T hi m _).trans this, this]

/-! ## Sign -/
section
variable {u : Any.Revealed G} {sds : Fin G.ρ.T → Seed} {tags due : Party G → Tag}
  (hd : ev (tabO T) (each _ fun l => if l ∈ u.S.1 ∩ V.1 then Any.Code.tag D u.vw l i else pure (tags l)) = some due) (hi : i ∉ V.1)
theorem tested {δ : Type} {t : δ} {x : Option δ} (h : (x.map some).bind (fun o => o.elim (some none) fun y => some (if t = y then some () else none)) =
    some (some ())) : x = some t := by
  rcases x with _ | y
  · cases h
  by_cases e : t = y <;> simp only [e, Option.map_some, Option.bind_some, Option.elim_some, if_false, reduceCtorEq, Option.some.injEq] at h
  rw [e]
include hd hi
theorem sign_due {k : Key G} {r} (h : ev (tabA T) (sign D i A g k u sds tags).run = some (some r)) : due = tags := by
  simp only [sign, ev_obind, ev_discard] at h
  rcases e1 : ev (tabA T) (each G.ρ.T _ : Any.Step D _).run with _ | _ | pads <;> rw [e1] at h <;> try cases h
  simp only [Option.bind_some, Option.elim_some] at h
  rcases e2 : ev (tabA T) (each G.N _ : Any.Step D _).run with _ | _ | v <;> rw [e2] at h <;> try cases h
  funext l
  have a := ev_each.1 hd l
  have b := ev_oeach.1 e2 l
  split_ifs at a with m
  · rw [if_pos (mem_erase.2 ⟨fun q : l = i => hi (q ▸ (mem_inter.1 m).2), (mem_inter.1 m).1⟩)] at b
    simp only [ev_obind, ev_lift, ev_test] at b
    exact Option.some.inj (a.symm.trans ((tag_beside T (.inl (mem_inter.1 m).2) _).trans (tested b)))
  · exact (Option.some.inj a).symm
theorem sign_ev (e : due = tags) : ev (tabS T) (Any.sign (drawsAt D V) i A g key (revealedAt V u) sds tags).run =
    ev (tabA T) (sign D i A g (keyOf V key) u sds tags).run := by
  simp only [sign, Any.sign, ev_obind, ev_lift, ev_discard]
  rw [ev_oeach_congr (T := tabS T) (T' := tabA T) (f' := fun n => do let x ← Any.Code.ask D (.high g (u.S.at n) (sds n)); test (x.1 = (u.list n).2); need x.2)
      fun n => by simp -index only [ev_obind, ev_lift, ev_test, ev_need, highS, askA]; rfl,
    ev_oeach_congr (T := tabS T) (T' := tabA T) (f' := fun l => if l ∈ u.S.1.erase i then do test (tags l = (← Any.Code.tag D u.vw l i)) else pure ())
      fun l => ?_]
  · refine congrArg _ (funext fun x => ?_)
    cases x with
    | none => rfl
    | some pads =>
      simp only [Option.elim_some]
      rw [ev_each_congr (T := tabS T) (T' := tabA T) fun j => ?_]
      simp -index only [ev_obind, ev_lift, ev_need, ev_opure, ev_test, challengeS, drawS, askA]
      rfl
  by_cases m : l ∈ V.1
  · rw [if_neg fun q => (mem_honest.1 q).2 m]
    split_ifs with c
    · have a := ev_each.1 hd l
      rw [if_pos (mem_inter.2 ⟨mem_of_mem_erase c, m⟩), tag_beside T (.inl m), e] at a
      simp only [ev_obind, ev_lift, ev_test, a, ev_opure, Option.map_some, Option.bind_some, Option.elim_some, if_true]
    · rfl
  · simp only [mem_honest, m, not_false_eq_true, and_true]
    split_ifs
    · simp only [ev_obind, ev_lift, ev_test, tag_below T m hi]
    · rfl
omit hd hi
theorem sign_trace {k : Key G} {r} (h : ev (tabA T) (sign D i A g k u sds tags).run = some (some r)) {sets : Fin G.ρ.K → Option (Fin G.ρ.J × Places G.ρ.m)}
    (hs : ∀ j, ∀ x ∈ u.kept j, sets j = some (x.e, x.I)) (hl : ∀ j, (u.live j).isSome → (u.kept j).isSome) :
    ∃ pads hits, ev (tabO T) (each _ fun n => (·.2.getD 0) <$> Any.Code.ask D (.high g (u.S.at n) (sds n))) = some pads ∧
      ev (tabO T) (each _ fun j => (do pure (← u.live j, ← sets j) : Option _).elim (pure ([], 0)) fun (S', e, I) =>
        challengeOf (Any.Code.hash D) u.mu (highs A e I (u.sums j - ∑ n, pad (u.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2))) = some hits ∧
      ∀ j, ∀ x ∈ r j, hits j = (x.2, x.1.c) := by
  simp only [sign, ev_obind, ev_discard, ev_lift] at h
  rcases e1 : ev (tabA T) (each G.ρ.T _ : Any.Step D _).run with _ | _ | pads <;> rw [e1] at h <;> try cases h
  simp only [Option.bind_some, Option.elim_some] at h
  rcases e2 : ev (tabA T) (each G.N _ : Any.Step D _).run with _ | _ | v <;> rw [e2] at h <;> try cases h
  simp only [Option.bind_some, Option.elim_some, Option.map_some] at h
  rcases e3 : ev (tabA T) (each G.ρ.K _ : Any.Code D _) with _ | v <;> rw [e3] at h <;> cases h
  have one (j) : ∃ y, ev (tabO T) ((do pure (← u.live j, ← sets j) : Option _).elim (pure ([], 0)) fun (S', e, I) => challengeOf (Any.Code.hash D) u.mu
      (highs A e I (u.sums j - ∑ n, pad (u.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2))) = some y ∧ ∀ x ∈ r j, y = (x.2, x.1.c) := by
    have := ev_each.1 e3 j
    generalize r j = y at this ⊢
    simp -index only [ev_obind, ev_lift, ev_need, ev_opure, ev_test, askA, Option.bind_some] at this
    rcases hv : u.live j with _ | S' <;> rw [hv] at this
    · cases this; exact ⟨_, rfl, nofun⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hl j (by rw [hv]; rfl))
    simp only [hx, Option.elim_some] at this
    rcases hc : ev (tabA T) (challengeOf (Any.Code.hash D) u.mu _) with _ | ⟨ct, c⟩ <;> rw [hc] at this
    · cases this
    refine ⟨(ct, c), by rw [hs j x hx]; exact (challengeO ..).trans hc, fun y hy => ?_⟩
    rcases hz : cells T (.draw u.tk 2 j) with _ | z <;> simp only [hz, Option.elim_some, Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some, reduceCtorEq] at this
    split_ifs at this <;> cases this <;> cases hy
    rfl
  choose hits h1 h2 using one
  refine ⟨pads, hits, ev_each.2 fun n => ?_, ev_each.2 h1, h2⟩
  have := ev_oeach.1 e1 n
  simp -index only [ev_obind, ev_lift, ev_test, ev_need, askA] at this
  rw [ev_map, askO]; exact lows_of this 0
end

/-! ## Respond -/
theorem masks_ev (hi : i ∉ V.1) {v : Any.Opened G} {j} {r : Ready G.ρ × Bytes} {m} (h : ev (tabA T) (masks D i (v.S.1.erase i) v.vw j r.2 r.1.c) = some m) :
    ∃ z m', ev (tabS T) (Any.respond (drawsAt D V) i key (openedAt V v) j r) = some z ∧ ev (tabO T) (masks D i (v.S.1 ∩ V.1) v.vw j r.2 r.1.c) = some m' ∧
      z + m' = (fun p => Int.cast ((r.1.y.1 + scale r.1.c ((keyOf V key).answering i v.S)) p)) + m := by
  simp -index only [masks, Any.respond, ev_bind, ev_pure, maskS, askA, askO] at h ⊢
  rcases e1 : cells T (.mask v.vw j r.2 r.1.c) with _ | d <;> rw [e1] at h <;> try cases h
  simp only [Option.bind_some] at h ⊢
  rcases e2 : ev (tabA T) (each G.N _ : Any.Code D _) with _ | w <;> rw [e2] at h <;> cases h
  have e3 := ev_each.1 e2
  rw [(ev_each (v := fun l => if l ∈ V.1 then 0 else w l)).2 fun l => ?_, (ev_each (v := fun l => if l ∈ V.1 then w l else 0)).2 fun l => ?_]
  · refine ⟨_, _, rfl, rfl, ?_⟩
    rw [add_assoc, ← sum_add_distrib]
    congr 2; funext l
    by_cases c : l ∈ V.1 <;> split_ifs <;> simp [c]
  · have := e3 l
    by_cases c : l ∈ V.1
    · have n : l ≠ i := fun q => hi (q ▸ c)
      simp only [mem_inter, mem_erase, c, n, and_true, true_and, ne_eq, not_false_eq_true, if_true] at this ⊢
      split_ifs at this ⊢
      exacts [(mask_beside T c _).trans this, this]
    · simp only [mem_inter, c, and_false, if_false, ev_pure]
  · have := e3 l
    by_cases c : l ∈ V.1
    · simp only [mem_honest, c, not_true, and_false, if_false, if_true, ev_pure]
    · simp only [mem_honest, c, not_false_eq_true, and_true, if_false]
      split_ifs at this ⊢
      exacts [(mask_below T hi c _).trans this, this]
end EarnedProperties.Sets
