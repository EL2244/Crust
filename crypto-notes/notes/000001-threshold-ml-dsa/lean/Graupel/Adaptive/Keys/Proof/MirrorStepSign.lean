import Graupel.Adaptive.Keys.Proof.MirrorStepBase
import Graupel.Adaptive.Whole.Proof.MirrorSign
/-! # The three steps of signing, for any shares -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory At Live Content Fixed Seeds Grows)
variable {E : Evaluator} {G : World E} {m : Memory E} {i : Party} {γ : Gate.Record}
namespace World
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {run x₀ z}
theorem Begins.opens {S' rid I msg} (S : G.Begins s h m γ i run x₀ (.sign S' rid I msg) z) (e : (h.state i).run run = .idle) :
    G.Stops s h m γ i run x₀ (.sign S' rid I msg) z := by
  have e' : (G.fill i (h.state i)).run run = .idle := by simp only [fill, e, fillRun]
  by_cases ready : ∃ t view x kept, (h.state i).batch rid = some (.ready t view x kept)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e]; split
      · rename_i q _; exact (ready ⟨_, _, _, _, q⟩).elim
      · rfl
    · simp only [stepWith, step, e']; split
      · rename_i q
        obtain ⟨b, q1, q'⟩ := Option.map_eq_some_iff.1 q
        cases b <;> cases q'
        exact (ready ⟨_, _, _, _, q1⟩).elim
      · rfl
  obtain ⟨t, view, x, kept, b⟩ := ready
  obtain ⟨B, fx, c, bd, rfl, rfl, rfl, hb, all⟩ := S.link.ready _ _ _ _ _ b
  have fx' : (noting h.notes i run (.sign S' (B.rid G.P) I msg) z).fixed (h.state i).secrets.id (B.rid G.P) = some B := by
    rw [S.id]; exact fx
  have b' : (G.fill i (h.state i)).batch (B.rid G.P) = some (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x fun a => (kept a).map fun k =>
      G.kept i k.string (B.rid G.P) B.t.signers a k.block) := by simp only [fill, b, Option.map_some, fillBatch]
  by_cases ok : S' = B.t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, b, fx', if_neg ok, go_pure]
    · simp only [stepWith, step, e', b', Option.isSome_map, if_neg ok, eval_pure]
  obtain rfl := ok.1
  let W : Content E := ⟨B, x, I, G.D.mu G.P.T.pk msg⟩
  obtain rfl : x₀ = .inl (.sign (G.request W msg)) := (input_sign S.input).trans (by rw [S.rel.open']; rfl)
  have good := S.rel.low.good
  have each (a) (u : a ∈ I) : ∃ f ∈ (m.tries i B a).fixed, kept a = some ⟨c, f.1, 0, 0⟩ ∧ (m.tries i B a).asked = none ∧
      On (· ∈ B.t.signers) (x a).2 ∧ (x a).2 i = some f.2 := by
    obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 (ok.2.2 a u)
    obtain ⟨f, y1, rfl, y2⟩ := all a k q
    exact ⟨f, y1, q, y2⟩
  let r (a : Attempt) := if a ∈ I then G.D.opW i c (B.rid G.P) a else 0
  let taken (a : Attempt) := if a ∈ I then kept a else none
  let left (a : Attempt) := if a ∈ I then none else kept a
  let fills (f : ByAttempt (Kept E)) (a : Attempt) := (f a).map fun k => G.kept i k.string (B.rid G.P) B.t.signers a k.block
  have code : stepWith (G.fill i (h.state i)) run (.sign B.t.signers (B.rid G.P) I msg) z = digest shake G.P.T.pk msg >>= fun μ =>
      hash (.request (G.F.hash (.bodies (B.rid G.P) x)) I μ) >>= fun view' =>
      gated (G.sec i) B.t.signers view' (fun a => if a ∈ I then some (r a) else none) >>= fun y =>
      pure (.openers view' y.1 y.2, ((G.fill i (h.state i)).put run (.opened B.t (B.rid G.P) view' μ x (fills taken))).store (B.rid G.P)
        (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x (fills left))) := by
    have a1 : (fun a => if a ∈ I then fills kept a else none) = fills taken := funext fun a => by simp only [fills, taken]; split_ifs <;> rfl
    have a2 : (fun a => if a ∈ I then none else fills kept a) = fills left := funext fun a => by simp only [fills, left]; split_ifs <;> rfl
    have a3 : (fun a => (if a ∈ I then fills kept a else none).map (·.opener)) = fun a => if a ∈ I then some (r a) else none := funext fun a => by
      split_ifs with u
      · obtain ⟨f, -, q, -⟩ := each a u; simp only [fills, r, q, if_pos u]; rfl
      · rfl
    rw [← a1, ← a2, ← a3]
    simp only [stepWith, step, e', b', Option.isSome_map, true_and, if_pos ok.2]
    rfl
  have apart := S.apart; have low := S.low
  have view : HasView G.P (hashed' s i run (.inl (.sign (G.request W msg))) (.sign B.t.signers (B.rid G.P) I msg) z) W :=
    ⟨low.bound _ _ (Option.isSome_of_mem bd), hashed_sub hb,
      List.mem_append_left _ (by rw [S.rel.state i, code]; exact hashed_later _ (by rw [eval_mu]; exact hashed_first _ (hashed_hash _)))⟩
  have a1 := ans_ask G.D G.κ G.P m γ i B x I msg ⟨S.free, ok.2.1, fun a u => by
    obtain ⟨f, y1, -, y2, y3, y4⟩ := each a u
    obtain ⟨_, _, -, y5⟩ := at_of_fixed good y1
    exact ⟨y2, y3, _, y5, y4⟩⟩
  have low1 := S.keeps _ G _ _ m γ (.ask i B x I msg) apart low ⟨view, fun a u => ⟨i, run, _, I, ⟨_, _, List.mem_cons_self⟩, rfl, u⟩⟩
  have g1 := good.grows (G.ask_step m γ (.ask i B x I msg))
  rw [ask, a1] at low1 g1
  change G.Low _ _ (m.many i B I fun y => { y with asked := some (W, msg) }) γ at low1
  have w1 := within_many (f := fun y => { y with asked := some (W, msg) }) g1 fun _ => rfl
  have t1 (k B' a) : ((m.many i B I fun y => { y with asked := some (W, msg) }).tries k B' a).asked =
      if k = i ∧ B' = B ∧ a ∈ I then some (W, msg) else (m.tries k B' a).asked := by rw [Memory.many_tries]; split_ifs <;> rfl
  have back {k B' a W'} (n : W' ≠ W) (u : took (m.many i B I fun y => { y with asked := some (W, msg) }) k B' a = some W') :
      took m k B' a = some W' := by
    rw [took, t1] at u; split_ifs at u
    exacts [(n (Option.some.inj u).symm).elim, u]
  obtain ⟨low2, st, fix2, open2⟩ := tidy_run S.keeps apart S.steps.2.1.2 low1 (fun _ u => nomatch S.free.1.symm.trans u)
    (fun B' a H u k q _ y v => S.rel.tidy.2 B' a H u k q (fun c => c) y ((Wide.at'_many (j := i) (B := B) (I := I)
      (f := fun y => { y with asked := some (W, msg) }) fun _ => rfl).symm.trans v)) W (V := fun _ => False)
    fun W' n ⟨j, a, u⟩ d => have n : W' ≠ W := fun q => n (.inr q)
      S.rel.tidy.1 W' (fun c => c) ⟨j, a, back n u⟩ fun k q a v => back n (d k q a v)
  generalize hu : go G.below (tidy W) (m.many i B I fun y => { y with asked := some (W, msg) }, γ) = u at low2 st fix2 open2
  obtain ⟨_, m₂, γ₂⟩ := u
  dsimp only at low2 st fix2 open2
  have w2 := w1.trans st.within
  have t2 (a) (u : a ∈ I) : m₂.tries i B a = { m.tries i B a with asked := some (W, msg) } := by
    rw [st.tries, Memory.many_tries, if_pos ⟨rfl, rfl, u⟩]
  have unsent (a) (u : a ∈ I) : ¬ (m.tries i B a).sent := fun q => by
    obtain ⟨f, -, -, y, -⟩ := each a u; simpa [y] using good.chain.sent q
  have a3 := ans_emit G.D G.κ G.P m₂ γ₂ i W (w2.bound ▸ bd) ⟨⟨w2.only.falling.trans S.free.1, w2.only.marked ▸ S.free.2⟩, ok.2.1,
    fun a u => by rw [t2 a u]; exact ⟨rfl, unsent a u⟩⟩
  have low3 := S.keeps _ G _ _ m₂ γ₂ (.emit i W) apart low2 ⟨fix2, open2⟩
  have g3 := low2.good.grows (G.ask_step m₂ γ₂ (.emit i W))
  rw [ask, a3] at low3 g3
  change G.Low _ _ (m₂.many i B I fun y => { y with sent := true }) _ at low3
  have w3 := w2.trans (within_many (f := fun y => { y with sent := true }) g3 fun _ => rfl)
  have t3 (k B' a) : ((m₂.many i B I fun y => { y with sent := true }).tries k B' a).asked = (m₂.tries k B' a).asked := by
    rw [Memory.many_tries]; split_ifs <;> rfl
  have t4 (a) (u : a ∈ I) : (m₂.many i B I fun y => { y with sent := true }).tries i B a =
      { m.tries i B a with asked := some (W, msg), sent := true } := by rw [Memory.many_tries, if_pos ⟨rfl, rfl, u⟩, t2 a u]
  have own (a) (u : a ∈ I) (n) (_ : n ≠ run) (v : Uses ((h.state i).run n) (B.rid G.P) a) : False := by
    obtain ⟨f, -, -, y, -⟩ := each a u
    cases q : (h.state i).run n <;> rw [q] at v <;> try exact v
    · obtain ⟨W', _, y1, _, -, -, -, -, -, -, -, y2⟩ := S.link.opened _ _ _ _ _ _ _ q
      obtain rfl : B = W'.toFixed := Option.some.inj (fx.symm.trans (v.1 ▸ y1))
      obtain ⟨_, -, -, y3, -⟩ := (y2 a).2 (by_contra fun d => by simpa [(y2 a).1 d] using v.2)
      exact nomatch y.symm.trans y3
    · obtain ⟨W', _, _, y1, -, -, -, -, -, -, -, y2⟩ := S.link.told _ _ _ _ _ q
      obtain rfl : B = W'.toFixed := Option.some.inj (fx.symm.trans (v.1 ▸ y1))
      obtain ⟨k, d⟩ := Option.isSome_iff_exists.1 v.2
      obtain ⟨_, -, -, -, -, y3, -⟩ := y2 a k d
      exact nomatch y.symm.trans y3
  let y := G.D.gated (W.view G.P) i B.t.signers I r
  have began : G.Began (h.log.add (.step i run (.inl (.sign (G.request W msg))) (.openers (W.view G.P) y.1 y.2)
      (notes (.openers (W.view G.P) y.1 y.2)))) i run W msg := ⟨_, _, List.mem_cons_self⟩
  refine S.ends (out := .openers (W.view G.P) y.1 y.2) (s' := ((h.state i).put run (.opened B.t (B.rid G.P) (W.view G.P) W.μ x taken)).store
      (B.rid G.P) (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x left))
    (g' := { noting h.notes i run (.sign B.t.signers (B.rid G.P) I msg) z with views := W :: h.notes.views }) ?_ ?_ rfl low3
    (Tidy.keep ⟨fix2, open2⟩ low2.good g3 rfl rfl fun _ _ _ => congrArg _ (t3 ..)) w3.only rfl (fun _ _ => rfl)
    ⟨List.Subset.refl _, fun B' a u => S.rel.tries i B' a (w3.fixed .. ▸ u)⟩ ⟨List.subset_cons_self .., fun B' a W' u => ?_⟩
    (.inl w3.next) (fun _ u => .inl (w3.slot ▸ u)) (fun _ _ _ _ => ⟨_, rfl, (good.slots.signer bd).1⟩)
    (S.link.signing (List.subset_cons_self ..) hashed_sub w3 rfl own (fun d a u => ?_) rfl (fun d => ?_) (fun _ _ _ _ _ _ q => ?_) nofun)
    (fun B' a v u => ?_) fun B' a v u => .inl ?_
  · simp only [thin, e, b, fx', true_and, if_pos ok.2]
    rw [S.id, go_bind, go_map]; erw [go_wide]; rw [ask, a1, go_bind]
    erw [hu]
    rw [go_bind, go_map]; erw [go_wide]; rw [ask]; erw [a3]
    rfl
  · rw [code, eval_bind, eval_mu, eval_bind, eval_hash, eval_bind, eval_gated, fill_storing, fill_putting]; rfl
  · by_cases q : W' = W
    · exact q ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (S.rel.views i B' a W' (back q (by rw [took, ← st.tries, ← t3]; exact u)))
  · obtain ⟨rfl, u⟩ := u
    exact own a (by_contra fun n => by simp [taken, n] at u)
  · by_cases q : d = B.rid G.P
    · subst q
      refine .inr (.inr ⟨_, _, _, _, update_self .., B, fx, c, w3.bound ▸ bd, rfl, rfl, rfl, hashed_sub hb, fun a k u => ?_⟩)
      have n : a ∉ I := fun n => by simp [left, n] at u
      rw [w3.out _ _ fun d => n d.2]
      exact all a k (by simpa [left, n] using u)
    · exact .inr (.inl ⟨update_of_ne q .., fun d => (q d).elim⟩)
  · cases q
    refine ⟨W, msg, fx, c, w3.bound ▸ bd, rfl, rfl, rfl, rfl, rfl, began, fun a => ⟨fun n => if_neg n, fun u => ?_⟩⟩
    obtain ⟨f, y1, y2, y3, y4, -⟩ := each a u
    have none : (m.tries i B a).steered = none := by
      cases q : (m.tries i B a).steered with
      | none => rfl
      | some v => exact (unsent a u (good.chain.steered (Option.isSome_of_mem q))).elim
    rw [t4 a u]
    refine ⟨f, y1, (if_pos u).trans y2, rfl, y4, rfl, none, fun q => ?_⟩
    obtain ⟨v, q⟩ := Option.isSome_iff_exists.1 (good.chain.told q)
    exact nomatch none.symm.trans (good.chain.live q).2.2.2.2.2.2.2
  · by_cases q : B' = B ∧ a ∈ I
    · obtain ⟨rfl, q⟩ := q
      rw [t4 a q] at u ⊢; cases u
      exact .inr ⟨rfl, began⟩
    · exact .inl (w3.out _ _ q ▸ u)
  · by_cases q : B' = B ∧ a ∈ I
    · obtain ⟨rfl, q⟩ := q
      rwa [t4 a q] at u
    · exact w3.out _ _ q ▸ u
theorem Begins.tells {o t rid view μ x kept} (S : G.Begins s h m γ i run x₀ (.openers o) z)
    (e : (h.state i).run run = .opened t rid view μ x kept) : G.Stops s h m γ i run x₀ (.openers o) z := by
  obtain ⟨W, msg, fx, c, bd, rfl, rfl, rfl, rfl, rfl, began, all⟩ := S.link.opened _ _ _ _ _ _ _ e
  obtain rfl := input_inr S.input ⟨nofun, nofun⟩
  have fx' : (noting h.notes i run (.openers o) z).fixed i (W.rid G.P) = some W.toFixed := fx
  have e' : (G.fill i (h.state i)).run run = .opened W.t (W.rid G.P) (W.view G.P) W.μ W.x fun a => (kept a).map fun k =>
      G.kept i k.string (W.rid G.P) W.t.signers a k.block := by simp only [fill, e, fillRun]
  by_cases alive : (h.state i).Alive (W.rid G.P)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, S.id, fx', Option.elim, if_pos alive, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_pos alive, eval_pure]
  have used (a) (u : (kept a).isSome) : a ∈ W.I := by_contra fun n => by simp [(all a).1 n] at u
  have drop {m' γ'} (runs : go G.below (thin G.P (h.state i) (noting h.notes i run (.openers o) z) run (.openers o) z) (m, γ) =
        ((.dropped, ((h.state i).put run .idle).store (W.rid G.P) .dropped, noting h.notes i run (.openers o) z), m', γ'))
      (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run (.openers o) z) =
        (.dropped, ((G.fill i (h.state i)).put run .idle).store (W.rid G.P) .dropped))
      (low : G.Low (hashed' s i run (.inr (.openers o)) (.openers o) z) (attempts' h i run (.inr (.openers o))) m' γ') (g : Later i W.toFixed (fun a => (kept a).isSome) m m')
      (closed : ∀ a, (m'.tries i W.toFixed a).closed = (m.tries i W.toFixed a).closed) :
      G.Stops s h m γ i run (.inr (.openers o)) (.openers o) z := by
    refine S.later (ρ := .idle) runs (real.trans (by rw [fill_storing, fill_putting]; rfl)) rfl low g (fun a u => e ▸ ⟨rfl, u⟩) rfl (fun d => ?_)
      nofun (.inl rfl) fun B a v u => .inl ?_
    · by_cases q : d = W.rid G.P
      exacts [.inl (q ▸ update_self ..), .inr (update_of_ne q ..)]
    · by_cases q : B = W.toFixed
      exacts [by subst q; exact closed a ▸ u, g.out _ _ (fun d => q d.1) ▸ u]
  by_cases form : ∀ a, On (fun k => k ∈ W.t.signers ∧ (kept a).isSome) (o a)
  swap
  · refine drop ?_ ?_ S.low .refl fun _ => rfl
    · simp only [thin, e, S.id, fx', Option.elim, if_neg (not_not.2 alive), if_pos form, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map]
      rw [if_pos fun q => form fun a => (q a).1]; rfl
  let got (a : Attempt) := G.D.steered G.P i W a o (G.D.opW i c (W.rid G.P) a)
  let res (a : Attempt) := (kept a).map fun _ => got a
  obtain ⟨l1, l2, l3, l4, l5⟩ := go_each G.below (f := fun a => (kept a).elim (pure none) fun _ => some <$> wide (.steer i W.toFixed a o)) (v := res)
    (fun k u => G.Low (hashed' s i run (.inr (.openers o)) (.openers o) z) (attempts' h i run (.inr (.openers o))) u.1 u.2 ∧
      Later i W.toFixed (fun a => (kept a).isSome ∧ a.val < k) m u.1 ∧
      (∀ a, (u.1.tries i W.toFixed a).told = (m.tries i W.toFixed a).told ∧ (u.1.tries i W.toFixed a).closed = (m.tries i W.toFixed a).closed) ∧
      ∀ a : Attempt, (kept a).isSome → a.val < k → ∀ p ∈ got a, (u.1.tries i W.toFixed a).steered = some (o, p))
    (s := (m, γ)) ⟨S.low, .refl, fun _ => ⟨rfl, rfl⟩, nofun⟩ fun a ⟨m₁, γ₁⟩ ⟨h1, h2, h3, h4⟩ => by
      cases q : kept a with
      | none =>
        refine ⟨by simp only [res, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3, fun a' u v => h4 a' u ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ v) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨f, y1, -, y2, -, y3, y4, -⟩ := (all a).2 (used a (Option.isSome_of_mem q))
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        obtain ⟨r1, r2, r3, r4, r5⟩ := steer_later (o := o) h1 (h2.bound ▸ bd) (same ▸ y1) (same ▸ y2)
          ⟨⟨h2.only.falling.trans S.free.1, h2.only.marked ▸ S.free.2⟩, same ▸ y3, same ▸ y4⟩
        rw [Option.elim_some, go_map]; erw [go_wide]
        refine ⟨by simp only [r1, res, q]; rfl, S.keeps _ G _ _ m₁ γ₁ _ S.apart h1 trivial,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans
            (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩), fun a' => ?_, fun a' u v => ?_⟩
        · by_cases d : a' = a
          · subst d; exact ⟨r3.trans (h3 _).1, r4.trans (h3 _).2⟩
          · rw [r2.out _ _ fun c => d c.2]; exact h3 a'
        · by_cases d : a' = a
          · subst d; exact r5
          · rw [r2.out _ _ fun c => d c.2]; exact h4 a' u (lt_of_le_of_ne (Nat.le_of_lt_succ v) fun c => d (Fin.ext c))
  have l3 := l3.mono fun _ c => c.1
  have right : thin G.P (h.state i) (noting h.notes i run (.openers o) z) run (.openers o) z =
      along kept (fun a _ => some <$> wide (.steer i W.toFixed a o)) >>= fun r => if ∃ a, r a = some none then
        pure (.dropped, ((h.state i).put run .idle).store (W.rid G.P) .dropped, noting h.notes i run (.openers o) z) else
        (fun y => (.valueShares y, (h.state i).put run (.told W.t (W.rid G.P) (W.told G.P o) fun a => do pure (← kept a, ← (r a).join.join)),
          noting h.notes i run (.openers o) z)) <$> along (fun a => do pure (← kept a, ← (r a).join.join)) fun a _ => wide (.tell i W.toFixed a) := by
    simp only [thin, e]; rw [S.id]
    simp only [fx', Option.elim_some, if_neg (not_not.2 alive), if_neg (not_not.2 form)]
    rfl
  have mine (a k) (q : kept a = some k) : k.string = c := by
    obtain ⟨f, -, y, -⟩ := (all a).2 (used a (Option.isSome_of_mem q)); cases q.symm.trans y; rfl
  by_cases own : ∀ a, (kept a).isSome → o a i = some (G.D.opW i c (W.rid G.P) a)
  swap
  · refine drop ?_ ?_ l2 l3 fun a => (l4 a).2
    · obtain ⟨a, u, v⟩ : ∃ a, (kept a).isSome ∧ o a i ≠ some (G.D.opW i c (W.rid G.P) a) := by simpa using own
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      rw [right, go_bind, along]; erw [l1]
      rw [if_pos ⟨a, by simp only [res, got, u, Data.steered, if_neg fun (d : _ ∧ _) => v d.2]; rfl⟩]; rfl
    · simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive)]
      rw [if_pos fun q => own fun a u => ?_]; · rfl
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      exact mine a k u ▸ (q a).2 (G.kept i k.string (W.rid G.P) W.t.signers a k.block) (by rw [u]; rfl)
  let kept' (a : Attempt) := (kept a).map fun k => G.kept i k.string (W.rid G.P) W.t.signers a k.block
  have code : stepWith (G.fill i (h.state i)) run (.openers o) z = forEach kept' (fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) >>= fun r =>
      if ∃ a, r a = some none then pure (.dropped, ((G.fill i (h.state i)).put run .idle).store (W.rid G.P) .dropped) else
        hash (.openers (W.view G.P) o) >>= fun view' => (fun y => (.valueShares y, (G.fill i (h.state i)).put run
          (.told W.t (W.rid G.P) view' fun a => do pure (← kept' a, ← (r a).join.join)))) <$>
          forEach (fun a => do pure (← kept' a, ← (r a).join.join)) (shareValue (G.sec i) W.t.signers view') := by
    simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive)]
    refine if_neg (not_not.2 fun a => ⟨by simpa only [Option.isSome_map] using form a, fun v u => ?_⟩)
    obtain ⟨k, q, rfl⟩ := Option.map_eq_some_iff.1 u
    exact (own a (Option.isSome_of_mem q)).trans (by rw [← mine a k q]; rfl)
  have tested : eval (G.code i) (forEach kept' fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) = res := by
    rw [eval_forEach]; funext a
    cases q : kept a with
    | none => simp only [kept', res, q]; rfl
    | some k =>
      obtain ⟨f, -, -, -, y, -⟩ := (all a).2 (used a (Option.isSome_of_mem q))
      simp only [kept', res, q, Option.map_some]
      exact congrArg some (eval_tested W a o _ y (own a (Option.isSome_of_mem q)))
  by_cases fail : ∃ a, res a = some none
  · refine drop ?_ ?_ l2 l3 fun a => (l4 a).2
    · rw [right, go_bind, along]; erw [l1]; rw [if_pos fail]; rfl
    · rw [code, eval_bind, tested, if_pos fail]; rfl
  rw [show go G.below (each 56 fun a => (kept a).elim (pure none) fun _ => some <$> wide (.steer i W.toFixed a o)) (m, γ) =
    go G.below (along kept fun a _ => some <$> wide (.steer i W.toFixed a o)) (m, γ) from rfl] at l1 l2 l3 l4 l5
  generalize hu : go G.below (along kept fun a _ => some <$> wide (.steer i W.toFixed a o)) (m, γ) = u at l1 l2 l3 l4 l5
  obtain ⟨_, m₁, γ₁⟩ := u
  obtain rfl := l1
  dsimp only at l2 l3 l4 l5
  let live (a : Attempt) : Option (Kept E × Pick) := do pure (← kept a, ← (res a).join.join)
  have each (a k) (q : live a = some k) : (kept a).isSome ∧ ∃ b p, let y : Live E := ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩
      m₁.live i W.toFixed a = some y ∧ k = (⟨c, b, 0, 0⟩, p) ∧ kept a = some k.1 ∧ (res a).join.join = some p ∧
      (m.tries i W.toFixed a).asked = some (W, msg) ∧ ¬ (m.tries i W.toFixed a).told := by
    simp only [live, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨k, q, p, q', rfl⟩ := q
    obtain ⟨f, y1, y0, y2, -, -, -, y5⟩ := (all a).2 (used a (Option.isSome_of_mem q))
    cases q.symm.trans y0
    obtain ⟨c', k, e1, e2⟩ := at_of_fixed S.low.good y1
    obtain rfl : c = c' := Option.some.inj (bd.symm.trans e1)
    have : got a = some (some p) := by
      simp only [res, q, Option.map_some, Option.join_some] at q'
      exact Option.join_eq_some_iff.1 q'
    exact ⟨Option.isSome_of_mem q, f.1, p, Memory.live_eq.2 ⟨_, _, o, p, l3.only.grows.at' e2, (l3.asked ..).trans y2,
      l5 a (Option.isSome_of_mem q) a.2 _ this, rfl⟩, rfl, q, q', y2, y5⟩
  have listed {y} (u : y ∈ hashes (G.code i) (hash (.openers (W.view G.P) o) >>= fun view' =>
      (fun y => (Output.valueShares y, (G.fill i (h.state i)).put run
        (.told W.t (W.rid G.P) view' fun a => do pure (← kept' a, ← (res a).join.join)))) <$>
        forEach (fun a => do pure (← kept' a, ← (res a).join.join)) (shareValue (G.sec i) W.t.signers view'))) :
      y ∈ hashed' s i run (.inr (.openers o)) (.openers o) z :=
    List.mem_append_left _ (by rw [S.rel.state i, code]; exact hashed_later _ (by rw [tested, if_neg fail]; exact u))
  have sub (a) (u : (live a).isSome) : (kept a).isSome := let ⟨k, c⟩ := Option.isSome_iff_exists.1 u; (each a k c).1
  have opens := listed (hashed_first _ (hashed_hash _))
  let val (a : Attempt) := (live a).bind fun _ => (m₁.live i W.toFixed a).map (G.D.told G.κ G.P)
  obtain ⟨t1, t2, t3, t4, t5⟩ := go_each G.below (f := fun a => (live a).elim (pure none) fun _ => wide (.tell i W.toFixed a)) (v := val)
    (fun k u => G.Low (hashed' s i run (.inr (.openers o)) (.openers o) z) (attempts' h i run (.inr (.openers o))) u.1 u.2 ∧
      Later i W.toFixed (fun a => (live a).isSome ∧ a.val < k) m₁ u.1 ∧
      (∀ a, (u.1.tries i W.toFixed a).closed = (m₁.tries i W.toFixed a).closed) ∧
      ∀ a : Attempt, (live a).isSome → a.val < k → (u.1.tries i W.toFixed a).told)
    (s := (m₁, γ₁)) ⟨l2, .refl, fun _ => rfl, nofun⟩ fun a ⟨m₂, γ₂⟩ ⟨h1, h2, h3, h4⟩ => by
      cases q : live a with
      | none =>
        refine ⟨by simp only [val, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3, fun a' u v => h4 a' u ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ v) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨-, b, p, y1, rfl, y2, y3, y4, y5⟩ := each a k q
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        have y7 := h2.only.grows.live y1
        obtain ⟨r1, r2, r3, r4⟩ := tell_later (γ := γ₂) h1.good y7 ⟨⟨(l3.trans (h2.mono fun a c => sub a c.1)).only.falling.trans S.free.1,
          h2.only.marked ▸ l3.only.marked ▸ S.free.2⟩, by rw [same, (l4 a).1]; exact y5⟩
        rw [Option.elim_some]; erw [go_wide]
        refine ⟨by simp only [r1, val, q, y1]; rfl, S.keeps _ G _ _ m₂ γ₂ _ S.apart h1 fun y' u => ?_,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans
            (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩), fun a' => ?_, fun a' u v => ?_⟩
        · cases y7.symm.trans u
          exact ⟨(S.low.asked _ _ _ _ y4).1, opens, listed (hashed_later _ (hashed_map _ (hashed_forEach (i := a)
            (v := G.held ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩) (by simp only [kept', y2, y3]; rfl)
            (G.hashed_value ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ _))))⟩
        · by_cases d : a' = a
          · subst d; exact r4.trans (h3 _)
          · rw [r2.out _ _ fun c => d c.2]; exact h3 a'
        · by_cases d : a' = a
          · subst d; exact r3
          · rw [r2.out _ _ fun c => d c.2]; exact h4 a' u (lt_of_le_of_ne (Nat.le_of_lt_succ v) fun c => d (Fin.ext c))
  have both := l3.trans (t3.mono fun a c => sub a c.1)
  have fills : (fun a => do pure (← kept' a, ← (res a).join.join)) = fun a => (live a).map fun k =>
      (G.kept i k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by
    funext a; simp only [live, kept']
    cases kept a <;> cases (res a).join.join <;> rfl
  refine S.later (ρ := .told W.t (W.rid G.P) (W.told G.P o) live) (s' := (h.state i).put run (.told W.t (W.rid G.P) (W.told G.P o) live))
    (out := .valueShares val) ?_ ?_ rfl t2 both (fun a u => e ▸ ⟨rfl, u⟩) rfl (fun _ => .inr rfl) nofun
    (.inr ⟨_, _, _, _, rfl, fun a u => ?_, W, msg, o, fx, both.bound ▸ Option.isSome_of_mem bd, rfl, rfl, rfl, opens, began, rfl, ⟨_, rfl⟩,
      fun a k q => ?_⟩) fun B a v u => .inl ?_
  · rw [right, go_bind, hu, if_neg fail, go_map, along]
    erw [t1]
  · rw [code, eval_bind, tested, if_neg fail, fills, eval_bind, eval_map, eval_forEach, fill_putting]
    refine congrArg (fun y => (Output.valueShares y, _)) (funext fun a => ?_)
    cases q : live a with
    | none => simp only [val, q]; rfl
    | some k =>
      obtain ⟨-, b, p, y1, rfl, -⟩ := each a k q
      simp only [val, q, y1]
      exact congrArg some (G.eval_shareValue ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ rfl)
  · exact e ▸ ⟨rfl, sub a u⟩
  · obtain ⟨-, b, p, y1, rfl, -, -, y4, y5⟩ := each a k q
    refine ⟨_, t3.only.grows.live y1, rfl, rfl, rfl, (both.asked ..).trans y4, t5 a (Option.isSome_of_mem q) a.2, ?_⟩
    rw [t4, (l4 a).2]
    cases d : (m.tries i W.toFixed a).closed with
    | none => rfl
    | some v => exact (y5 (S.low.good.chain.closed d).1).elim
  · by_cases q : B = W.toFixed
    exacts [by subst q; rwa [t4, (l4 a).2] at u, both.out _ _ (fun d => q d.1) ▸ u]
theorem Begins.closes {v' t rid view live} (S : G.Begins s h m γ i run x₀ (.values v') z) (e : (h.state i).run run = .told t rid view live) :
    G.Stops s h m γ i run x₀ (.values v') z := by
  obtain ⟨W, msg, o, fx, bd, rfl, rfl, rfl, ho, began, ev, all⟩ := S.link.told _ _ _ _ _ e
  obtain rfl := input_inr S.input ⟨nofun, nofun⟩
  have fx' : (noting h.notes i run (.values v') z).fixed i (W.rid G.P) = some W.toFixed := fx
  have e' : (G.fill i (h.state i)).run run = .told W.t (W.rid G.P) (W.told G.P o) fun a => (live a).map fun k =>
      (G.kept i k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by simp only [fill, e, fillRun]
  by_cases alive : (h.state i).Alive (W.rid G.P)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, S.id, fx', Option.elim, if_pos alive, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_pos alive, eval_pure]
  by_cases form : On (fun a => (live a).isSome) v'
  swap
  · refine S.later (B := W.toFixed) (K := fun _ => False) (ρ := .idle) (s' := ((h.state i).put run .idle).store (W.rid G.P) .dropped)
      (out := .dropped) ?_ ?_ rfl S.low .refl nofun rfl (fun d => ?_) nofun (.inl rfl) fun _ _ _ => .inl
    · simp only [thin, e, S.id, fx', Option.elim, if_neg (not_not.2 alive), if_pos form, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map, if_pos form, eval_pure, fill_storing, fill_putting]
      rfl
    · by_cases c : d = W.rid G.P
      exacts [.inl (c ▸ update_self ..), .inr (update_of_ne c ..)]
  have code : stepWith (G.fill i (h.state i)) run (.values v') z = hash (.values (W.told G.P o) v') >>= fun view' =>
      (fun y => (.responseShares y, (G.fill i (h.state i)).put run .idle)) <$> forEach (fun a => do
        pure (← (live a).map fun k => (G.kept i k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2), ← v' a))
        (shareResponse (G.sec i) W.t.signers (W.rid G.P) view') := by
    simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map, if_neg (not_not.2 form)]
    rfl
  have good := S.rel.low.good
  have each (a k) (q : live a = some k) : ∃ b c p l', let y : Live E := ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩
      m.live i W.toFixed a = some y ∧ k = (⟨c, b, 0, 0⟩, p) ∧ v' a = some l' := by
    obtain ⟨y, y1, y2, y3, y4, -⟩ := all a k q
    obtain ⟨c, b, y5⟩ := live_shape y1
    obtain ⟨l', u⟩ := Option.isSome_iff_exists.1 ((form _).2 (Option.isSome_of_mem q))
    rw [y2, y3] at y5
    exact ⟨b, c, y.pick, l', y5 ▸ y1, by rw [y4, y5], u⟩
  have listed {y} (u : y ∈ hashes (G.code i) (stepWith (G.fill i (h.state i)) run (.values v') z)) :
      y ∈ hashed' s i run (.inr (.values v')) (.values v') z := List.mem_append_left _ (by rw [S.rel.state i]; exact u)
  let val (a : Attempt) := (live a).bind fun _ => (m.live i W.toFixed a).bind fun y => (v' a).map (G.D.closed G.κ G.P y v')
  have loop := go_each G.below (f := fun a => (live a).elim (pure none) fun _ => wide (.close i W.toFixed a v')) (v := val)
    (fun k u => G.Low (hashed' s i run (.inr (.values v')) (.values v') z) (attempts' h i run (.inr (.values v'))) u.1 u.2 ∧
      Later i W.toFixed (fun a => (live a).isSome ∧ a.val < k) m u.1 ∧
      ∀ a, ∀ v ∈ (u.1.tries i W.toFixed a).closed, v ∈ (m.tries i W.toFixed a).closed ∨ (live a).isSome ∧ v.1 = v')
    (s := (m, γ)) ⟨S.low, .refl, fun _ _ => .inl⟩ fun a ⟨m₁, γ₁⟩ ⟨h1, h2, h3⟩ => by
      cases q : live a with
      | none => exact ⟨by simp only [val, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3⟩
      | some k =>
        obtain ⟨b, c, p, l', y1, rfl, y2⟩ := each a k q
        obtain ⟨y, y3, -, -, -, y4, y5, y6⟩ := all a _ q
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        have y7 := h2.only.grows.live y1
        obtain ⟨r1, r2, r3⟩ := close_later (γ := γ₁) h1.good y7 y2 ⟨⟨h2.only.falling.trans S.free.1, h2.only.marked ▸ S.free.2⟩,
          same ▸ y5, same ▸ y6⟩
        rw [Option.elim_some]; erw [go_wide]
        refine ⟨by simp only [r1, val, q, y1, y2]; rfl, S.keeps _ G _ _ m₁ γ₁ _ S.apart h1 fun y' u l u' => ?_,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩),
          fun a' v u => ?_⟩
        · cases y7.symm.trans u; cases y2.symm.trans u'
          have view := (S.low.asked _ _ _ _ y4).1
          have vals := listed (code ▸ hashed_first _ (hashed_hash _))
          have inner {x} (u) : x ∈ hashed' s i run (.inr (.values v')) (.values v') z := listed (code ▸ hashed_later _ (hashed_map _
            (hashed_forEach (i := a) (v := (G.held ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩, l')) (by simp only [q, y2]; rfl) u)))
          obtain ⟨c1, c2, c3, c4⟩ := G.hashed_response ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ (W.rid G.P) (W.last G.P o v') l'
          exact ⟨⟨view, hashed_sub ho, vals, inner c1, fun k => inner (c2 k), inner c3⟩, view, hashed_sub ho, vals, inner c4⟩
        · by_cases d : a' = a
          · subst d; cases r3.symm.trans u; exact .inr ⟨Option.isSome_of_mem q, rfl⟩
          · exact h3 a' v (r2.out _ _ (fun c => d c.2) ▸ u)
  obtain ⟨l1, l2, l3, l4⟩ := loop
  refine S.later (ρ := .idle) (s' := (h.state i).put run .idle) (out := .responseShares val) ?_ ?_ rfl l2 l3
    (fun a c => e ▸ ⟨rfl, c.1⟩) rfl (fun _ => .inr rfl) nofun (.inl rfl) fun B a v u => ?_
  · simp only [thin, e]; rw [S.id]
    simp only [fx', Option.elim_some, if_neg (not_not.2 alive), if_neg (not_not.2 form), go_map, along]
    erw [l1]
  · rw [code, eval_bind, eval_map, eval_forEach, fill_putting]
    refine congrArg (fun y => (Output.responseShares y, _)) (funext fun a => ?_)
    cases q : live a with
    | none => simp only [val, q]; rfl
    | some k =>
      obtain ⟨b, c, p, l', y1, rfl, y2⟩ := each a k q
      simp only [val, q, y1, y2]
      exact congrArg some (G.eval_shareResponse ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ rfl v' l')
  · by_cases d : B = W.toFixed
    swap; · exact .inl (l3.out _ _ (fun c => d c.1) ▸ u)
    subst d
    refine (l4 a v u).imp_right fun ⟨q, d⟩ y' u' => ?_
    obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨b, c, p, l', y1, rfl, y2⟩ := each a k q
    obtain ⟨y, -, -, -, -, y4, -⟩ := all a _ q
    cases (l3.only.grows.live y1).symm.trans u'
    obtain ⟨v₁, v₂⟩ := v
    obtain rfl : v₁ = v' := d
    obtain rfl : l' = v₂ := Option.some.inj (y2.symm.trans (l2.good.chain.closed u).2)
    refine ⟨msg, (l3.asked ..).trans y4, began, ev, rfl, ⟨_, rfl⟩, fun f => ?_⟩
    simp only [marks, After.entries, S.rel.state i, e', List.mem_filterMap]
    refine ⟨a, List.mem_finRange a, ?_⟩
    simp only [q, y2, Option.map_some, Option.bind_some]
    rw [if_pos (by exact f)]
    rfl
end World
theorem sign_steps' : Followed Signing := fun _ _ _ h _ _ i run _ x _ S c => by
  cases e : (h.state i).run run <;> rw [e] at c <;> cases x <;> try exact c.elim
  exacts [S.opens e, S.tells e, S.closes e]
end Graupel.Falls.Mirror
