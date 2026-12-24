import Graupel.Adaptive.Whole.Proof.MirrorSignClose
import Graupel.Adaptive.Whole.Proof.MirrorSignTell
import Graupel.Adaptive.Whole.Proof.MirrorTidy
/-! # Step W1 on both sides, and the three steps of signing -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory At Live Content Fixed Seeds Grows)
variable {E : Evaluator} {G : World E} {m m' : Memory E} {i : Party} {γ : Gate.Record}

theorem within_many {B I f} (g : Grows m (m.many i B I f)) (h : ∀ y, (f y).fixed = y.fixed) : Within i B (· ∈ I) m (m.many i B I f) := by
  refine ⟨⟨g, rfl, rfl, fun j n => ⟨rfl, rfl, ?_⟩⟩, rfl, rfl, rfl, fun B' a => ?_, fun B' a n => ?_⟩
  · funext B' a; rw [Memory.many_tries, if_neg fun c => n c.1]
  · rw [Memory.many_tries]; split_ifs; exacts [h _, rfl]
  · rw [Memory.many_tries, if_neg fun c => n c.2]
theorem Still.within {B K} (g : Still m m') : Within i B K m m' :=
  ⟨g.only i, g.slot, g.bound, g.next, fun _ _ => by rw [g.tries], fun _ _ _ => by rw [g.tries]⟩
namespace World
theorem eval_mu (pk msg) : eval (G.code i) (digest shake pk msg) = G.D.mu pk msg := rfl
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {run x₀ z}
theorem Starts.opens {S' rid I msg} (S : G.Starts s h m γ i run x₀ (.sign S' rid I msg) z) (e : (h.state i).run run = .idle) :
    G.Ends s h m γ i run x₀ (.sign S' rid I msg) z := by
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
end World
theorem sign_steps : Stepped Signing := fun _ _ _ h _ _ i run _ x _ S c => by
  cases e : (h.state i).run run <;> rw [e] at c <;> cases x <;> try exact c.elim
  exacts [S.opens e, S.tells e, S.closes e]
end Graupel.Falls.Mirror
