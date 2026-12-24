import RobustTools.Proof.BatchToEngineRel
/-! The acts that send a round. -/
noncomputable section
namespace RobustTools.Proof.Batch.Engine
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}
variable {w : E.tallies.Table} {x : E.Held} {sim : E.Sim} {s : G.Real} {a : Aux G} {T : Tape G} {U : Tb₁ E} {i : G.H} {n : ℕ} {L L' : G.Live}

theorem Upto.each {γ : Type} {bad : β → Prop} {P : α → β → Prop} (μ : PMF γ) {f : γ → PMF α} {f' : γ → PMF β}
    (k : ∀ z ∈ μ.support, Upto bad P (f z) (f' z)) : Upto bad P (μ.bind f) (μ.bind f') := fun F F' h1 h => by
  rw [one_mul, add_zero, mean_bind, mean_bind]
  exact mean_mono _ fun z hz => by simpa using k z hz F F' h1 h

theorem Core.opened (c : Core w x sim s a) (e : sim.runs i n = some L) (e₁ : L'.req = L.req) (e₂ : L'.view.rid = L.view.rid) :
    Core w { x with runs := Setting.put x.runs i n (some L') } { sim with runs := Setting.put sim.runs i n (some L') } s a ∧
      Grows' sim.runs (Setting.put sim.runs i n (some L')) := by
  refine ⟨{ c with own := fun j k L₁ q => ?_, base := fun j k L₁ q q' => ?_ }, fun u ⟨j, k, L₁, q, q₁, q₂⟩ => ?_⟩
  · simp only [put_eq] at q ⊢
    split_ifs at q ⊢ with b
    · obtain rfl := Option.some.inj q
      rw [b.1, b.2, e₁, e₂]
      exact ⟨rfl, (c.own i n L e).2⟩
    · exact c.own j k L₁ q
  · simp only [put_eq] at q ⊢
    split_ifs at q ⊢
    exact c.base j k L₁ q q'
  · by_cases b : j = i ∧ k = n
    · rw [b.1, b.2, e] at q
      obtain rfl := Option.some.inj q
      exact ⟨i, n, L', by simp [put_eq], e₁.trans q₁, e₂.trans q₂⟩
    · exact ⟨j, k, L₁, by rw [put_eq, if_neg b, q], q₁, q₂⟩

theorem Core.sent (c : Core w x sim s a) (e : sim.runs i n = none) (e' : living (s.runs i n) = some L) (las : L'.las = L.las) (said jn) :
    Core w { x with runs := Setting.put x.runs i n (some L') } { sim with said := said }
      { s with runs := Setting.put s.runs i n (.live L'), joined := jn } a := by
  refine { c with out := fun j k => ?_, own := fun j k L₁ q => ?_, base := fun j k L₁ q q' => ?_, las := fun j k L₁ q => ?_ }
  · simp only [put_eq]
    split_ifs with b
    · rw [c.out, b.1, b.2]
      cases q : s.runs i n <;> simp_all [living, Run.result]
    · exact c.out j k
  · have ne : ¬ (j = i ∧ k = n) := fun b => by rw [b.1, b.2] at q; exact absurd (e.symm.trans q) nofun
    simp only [put_eq, if_neg ne]
    exact c.own j k L₁ q
  · simp only [put_eq] at q' ⊢
    split_ifs at q' ⊢
    · exact q'
    · exact c.base j k L₁ q q'
  · simp only [put_eq] at q
    split_ifs at q
    · rw [← Option.some.inj q, las]; exact c.las i n L e'
    · exact c.las j k L₁ q

theorem speaks_law (t : G.Table) : taped X (speaks (E := E) X L t i) T = (taped X (L.send X t i E.entry) T).map fun r =>
    ((if L.view.len < L.req.prog.last then some r.1.2.sent else none, r.1.2), r.2) := by
  unfold speaks
  split_ifs with lt
  · rw [taped, lift_map, lawWith_map]
  · simp only [taped, Live.send, if_neg lt, lift_pure, lawWith_pure, PMF.pure_map]
theorem speaks_keeps {t : G.Table} {r} (hr : r ∈ (taped X (speaks (E := E) X L t i) T).support) : r.1.2.req = L.req ∧ r.1.2.view = L.view := by
  rw [speaks_law] at hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  by_cases lt : L.view.len < L.req.prog.last
  · obtain ⟨m, e, -⟩ := (sent_grown hz).1 lt
    simp [e]
  · obtain ⟨⟨m, e⟩, -⟩ := (sent_grown hz).2 lt
    simp [e]
theorem advance_rid (P : G.Program) (v : G.View) (m : G.Msg) (e : G.Str) :
    Leaves (fun o => ∀ v', o = some v' → v'.rid = v.rid) (advance (call (R := Setting.Hash.Ans G)) X P i v m e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · refine leaves_ite nofun (leaves_seq _ fun _ => ?_)
    have last {γ : Type} (p : Prog G.Hash (Setting.Hash.Ans G) γ) (c : γ → Prop) [DecidablePred c] (f : γ → List (G.Step × G.Dg)) :
        Leaves (fun o : Option G.View => ∀ v', o = some v' → v'.rid = v.rid) (p >>= fun z => pure (if c z then none else some ⟨v.rid, f z⟩)) :=
      leaves_seq _ fun z v' e => by
        split_ifs at e
        rw [← Option.some.inj e]
    refine leaves_ite (leaves_seq _ fun _ => ?_) (leaves_ite (leaves_seq _ fun _ => ?_) (leaves_seq _ fun _ => ?_))
    all_goals exact leaves_ite (last _ _ _) (last _ _ _)
theorem hears_law (t : G.Table) (e : G.Str) : taped X (hears (E := E) X L t i e) T =
    (taped X (advance call X L.req.prog i L.view L.sent e) T).bind fun r => r.1.elim (.pure ((none, L), r.2)) fun v =>
      (taped X (speaks (E := E) X { L with view := v } t i) r.2).map fun o => ((some (v, o.1.1), o.1.2), o.2) := by
  rw [hears, taped, lift_bind, lawWith_seq]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | v, T⟩
  · rfl
  · exact (congrArg (lawWith _ · _) (lift_map _ _)).trans (lawWith_map ..)

/-- A message on both sides, and the second calls for its tree. -/
theorem send_step (c : Core w x sim s a) (e : sim.runs i n = none) (e' : living (s.runs i n) = some L) (las : L'.las = L.las) (t : G.Table) (jn)
    (A : Option G.Msg → α) (B : Option (G.View × Option G.Msg) → α) (odd : Option (G.View × Option G.Msg) → Prop)
    (AB : ∀ m, A m = B (some (L'.view, m))) : Before w (Grows' sim.runs)
    ((taped X (speaks (E := E) X L' t i) T).map fun r => ((A r.1.1, { x with runs := Setting.put x.runs i n (some r.1.2) }), r.2.tab, U))
    ((taped X (L'.send X t i E.entry) T).bind fun r => lawWith (below X M) ((B (spoken r.1.1 (.live (copy r.1.2))), ·,
      odd (spoken r.1.1 (.live (copy r.1.2)))) <$> keep up₁ i sim (spoken r.1.1 (.live (copy r.1.2))) L'.req.prog)
        ((({ s with runs := Setting.put s.runs i n (.live r.1.2), joined := jn }, r.2), a), U)) := by
  rw [speaks_law, PMF.map_comp, ← PMF.bind_pure_comp]
  refine Upto.each _ fun r hr => Upto.still fun z hz => .inr ?_
  obtain ⟨z, hz', rfl⟩ := mem_lawWith_map.1 hz
  have facts : r.1.2.las = L'.las ∧ spoken r.1.1 (.live (copy r.1.2)) =
      some (L'.view, if L'.view.len < L'.req.prog.last then some r.1.2.sent else none) ∧ ∀ m, r.1.1 = .round m → r.1.2.sent = m := by
    by_cases lt : L'.view.len < L'.req.prog.last
    · obtain ⟨m, q, -⟩ := (sent_grown hr).1 lt
      simp [q, lt, spoken, copy]
    · obtain ⟨⟨m, q⟩, -⟩ := (sent_grown hr).2 lt
      simp [q, lt, spoken, copy]
  obtain ⟨⟨said, q₁⟩, T', q₂, q₃⟩ := keep_law i sim (spoken r.1.1 (.live (copy r.1.2))) L'.req.prog _ r.2 _ _ (fun v m q b => by
    rw [facts.2.1] at q
    obtain ⟨rfl, q₀⟩ := Prod.mk.inj (Option.some.inj q)
    clear q
    split_ifs at q₀ with lt
    obtain ⟨m', q', g⟩ := (sent_grown hr).1 lt
    obtain rfl : m' = m := by simpa [q'] using q₀
    exact g b) z hz'
  refine ⟨by simp only [comp, AB, facts.2.1], ?_, by rw [show z.1.runs = sim.runs by rw [q₁]]; exact fun _ => id⟩
  simp only [comp, Mid, q₁, q₂, q₃, and_true]
  exact c.sent e e' (facts.1.trans las) said jn

theorem mirror_joining {r : G.Run} {c : G.Copy} (e : mirror r = .joining c) : ∃ L, r = .joining L ∧ c = copy L := by
  cases r <;> simp_all [mirror]
theorem mirror_live {r : G.Run} {c : G.Copy} (e : mirror r = .live c) : ∃ L, r = .live L ∧ c = copy L := by
  cases r <;> simp_all [mirror]
theorem Core.own_table (c : Core w x sim s a) (e : sim.runs i n = some L) : sim.table L.req.prog L.view.rid = x.table L.req.prog := by
  obtain ⟨-, -, y, b, b'⟩ := c.own i n L e
  rw [Extra.Sim.table, b, Option.map_some, Option.getD_some, b', c.table]
theorem odd_now {D} {l : PMF ((α × E.Held) × Tb G × Tb₁ E)} {b : α} {t} : Before w D l (lawWith (below X M) (pure (b, sim, True)) t) :=
  Upto.all fun r hr => by rw [mem_lawWith_pure.1 hr]; trivial

theorem act_go (x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    ((parties X hashL).go i n x) ((first X M w).go i n x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, fr, -⟩ := r
  replace c : Core w x x'.1.sim s a := c
  refine upto_done (D := Grows' x'.1.sim.runs) ?_
  cases e : x'.1.sim.runs i n with
  | some L =>
    simp only [parties, (c.own i n L e).1, Option.elim_some, lawWith_map, left_law (X := X), right_law, c.own_table e, PMF.map_comp]
    exact Upto.joint _ _ _ fun r hr => let k := c.opened e (speaks_keeps hr).1 (congrArg _ (speaks_keeps hr).2); .inr ⟨rfl, ⟨k.1, rfl⟩, k.2⟩
  | none =>
    cases q : x'.1.sim.base.runs i n with
    | joining cp =>
      obtain ⟨L, q', rfl⟩ := mirror_joining ((congrFun₂ fr i n).symm.trans q)
      replace q' : s.runs i n = .joining L := q'
      dsimp only
      split_ifs
      · exact odd_now
      rw [up_seq]
      simp only [plusReal, q']
      split_ifs
      · have lv : living (s.runs i n) = some L := by rw [q']; rfl
        rw [real_eq (c := .join ..) (fun _ h => nomatch h) (fun _ h => nomatch h)]
        simp only [parties, c.base i n L e lv, Option.elim_some, lawWith_map, left_law (X := X), PMF.map_comp, engine, q', if_true,
          bind_pure_comp, onTape_map, PMF.bind_map, c.table]
        have k := send_step (X := X) (M := M) (T := T) (U := U) c e lv rfl (x.table L.req.prog) (Setting.put s.joined i n (some (L.req.prog, L.view.rid)))
          (·.getD 0) (fun o => (o.bind (·.2)).getD 0) (· = none) fun _ => rfl
        simp only [lawWith_map] at k
        simp only [comp_def, put_eq, and_self, if_true, mirror]
        exact k
      · rw [PMF.pure_bind]
        exact odd_now (sim := x'.1.sim) |> fun k => by simpa only [keep, map_pure, eq_self] using k
    | _ => exact odd_now

theorem act_reply (e₀ x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    ((parties X hashL).reply i n e₀ x) ((first X M w).reply i n e₀ x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, fr, -⟩ := r
  replace c : Core w x x'.1.sim s a := c
  refine upto_done (D := Grows' x'.1.sim.runs) ?_
  cases e : x'.1.sim.runs i n with
  | some L =>
    simp only [parties, (c.own i n L e).1, Option.elim_some, lawWith_map, left_law (X := X), right_law, c.own_table e, PMF.map_comp]
    refine Upto.joint _ _ _ fun r hr => ?_
    have : r.1.2.req = L.req ∧ r.1.2.view.rid = L.view.rid := by
      rw [hears_law, PMF.mem_support_bind_iff] at hr
      obtain ⟨⟨_ | v, T'⟩, hy, hr⟩ := hr
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
      · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨(speaks_keeps ho).1, (congrArg _ (speaks_keeps ho).2).trans (lift_leaves (advance_rid _ _ _ _) _ _ hy v rfl)⟩
    exact let k := c.opened e this.1 this.2; .inr ⟨rfl, ⟨k.1, rfl⟩, k.2⟩
  | none =>
    cases q : x'.1.sim.base.runs i n with
    | live cp =>
      obtain ⟨L, q', rfl⟩ := mirror_live ((congrFun₂ fr i n).symm.trans q)
      replace q' : s.runs i n = .live L := q'
      dsimp only
      split_ifs with wd
      · exact odd_now
      by_cases lt : L.view.len < L.req.prog.last
      swap
      · refine Upto.all fun r hr => ?_
        obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr
        exact lt
      have lv : living (s.runs i n) = some L := by rw [q']; rfl
      rw [up_seq]
      have ns : ¬ a.spoiled L.view.rid := fun b => wd (c.spoiled _ b)
      simp only [plusReal, q', if_pos ns]
      rw [real_eq (c := .reply ..) (fun _ h => nomatch h) (fun _ h => nomatch h)]
      simp only [parties, c.base i n L e lv, Option.elim_some, lawWith_map, left_law (X := X), engine, q', if_pos lt, onTape_bind, hears_law,
        PMF.map_bind, PMF.bind_bind, c.table]
      refine Upto.each _ ?_
      rintro ⟨_ | v, T'⟩ -
      · simp only [Option.elim_none, onTape_pure, PMF.pure_map, PMF.pure_bind, put_eq, and_self, if_true, spoken, keep, lawWith_pure]
        refine Upto.one (.inr ⟨rfl, ⟨{ c with own := fun j k L₁ b => ?_, base := fun j k L₁ b b' => ?_ }, rfl⟩, fun _ => id⟩)
        all_goals
          have same : Setting.put x.runs i n (some L) = x.runs := funext₂ fun j k => by
            rw [put_eq]; split_ifs with b
            exacts [by rw [b.1, b.2, c.base i n L e lv], rfl]
          simp only [same]
        exacts [c.own j k L₁ b, c.base j k L₁ b b']
      · simp only [Option.elim_some, bind_pure_comp, onTape_map, PMF.map_comp, PMF.bind_map]
        have k := send_step (X := X) (M := M) (T := T') (U := U) (L' := { L with view := v }) c e lv rfl (x.table L.req.prog) s.joined
          (fun m => some (v, m)) id (fun _ => ¬ L.view.len < L.req.prog.last) fun _ => rfl
        simp only [lawWith_map] at k
        simp only [comp_def, put_eq, and_self, if_true, mirror, reduceCtorEq, if_false]
        exact k
    | _ => exact odd_now

end RobustTools.Proof.Batch.Engine
