import Graupel.Moves.Proof.MirrorSignClose
import Graupel.Moves.Proof.MirrorSignTell
/-! # Across resharing: step W1 on both sides, and the three steps of signing -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory At Live Content Fixed Seeds Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ}
  {x₀ : Input' L kem} {z : Seed} {p : State E}

theorem World.Begins.opens {S' rid I msg} (S : G.Begins Γ s t i run x₀ z (.sign S' rid I msg) p) (e : p.run run = .idle) :
    G.Ends Γ s t i run x₀ z := by
  have e' : (G.fill (t.who i p) p).run run = .idle := by simp only [World.fill, e, World.fillRun]
  by_cases ready : ∃ k view x kept, p.batch rid = some (.ready k view x kept)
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
  obtain ⟨k, view, x, kept, b⟩ := ready
  obtain ⟨B, fx, c, bd, rfl, job, rfl, hb, all⟩ := S.link.ready _ _ _ _ _ b
  obtain rfl : k = B.t.toTask := congrArg (·.toTask) job
  have hc : B.t.c = i.1 := (congrArg (·.c) job).symm
  have here : (B.t.c, i.2) = i := Prod.ext hc rfl
  simp only [World.who_i] at bd all
  have fx' : t.h.notes.fixed (i.1, p.secrets.id) (B.rid G.P) = some B := by rw [S.id]; exact fx
  have b' : (G.fill (t.who i p) p).batch (B.rid G.P) = some (.ready B.t.toTask (G.P.F.hash (.bodies (B.rid G.P) x)) x fun a =>
      (kept a).map fun k => G.kept (t.who i p) k.string (B.rid G.P) B.t.signers a k.block) := by
    simp only [World.fill, b, Option.map_some, World.fillBatch]
  by_cases ok : S' = B.t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, b, fx', if_neg ok]
    · simp only [stepWith, step, e', b', Option.isSome_map, if_neg ok]
  obtain rfl := ok.1
  let W : Content E L := ⟨B, x, I, G.D.mu G.P.T.pk msg⟩
  obtain rfl : x₀ = .inl (.sign (G.request W msg)) := (input_sign S.input).trans (by rw [S.seat.1, S.seat.2, ← hc]; rfl)
  have good := S.rel.low.good
  have each (a) (u : a ∈ I) : ∃ f ∈ (t.m.tries i.2 B a).fixed, kept a = some ⟨c, f.1, 0, 0⟩ ∧ (t.m.tries i.2 B a).asked = none ∧
      On (· ∈ B.t.signers) (x a).2 ∧ (x a).2 i.2 = some f.2 := by
    obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 (ok.2.2 a u)
    obtain ⟨f, y1, rfl, y2⟩ := all a k q
    exact ⟨f, y1, q, y2⟩
  let r (a : Attempt) := if a ∈ I then G.D.opW B.t.c i.2 c (B.rid G.P) a else 0
  let taken (a : Attempt) := if a ∈ I then kept a else none
  let left (a : Attempt) := if a ∈ I then none else kept a
  let fills (f : ByAttempt (Kept E)) (a : Attempt) := (f a).map fun k => G.kept (t.who i p) k.string (B.rid G.P) B.t.signers a k.block
  have code : stepWith (G.fill (t.who i p) p) run (.sign B.t.signers (B.rid G.P) I msg) z = digest shake G.P.T.pk msg >>= fun μ =>
      hash (.request (G.P.F.hash (.bodies (B.rid G.P) x)) I μ) >>= fun view' =>
      gated (G.sec (t.who i p)) B.t.signers view' (fun a => if a ∈ I then some (r a) else none) >>= fun y =>
      pure (.openers view' y.1 y.2, ((G.fill (t.who i p) p).put run (.opened B.t.toTask (B.rid G.P) view' μ x (fills taken))).store (B.rid G.P)
        (.ready B.t.toTask (G.P.F.hash (.bodies (B.rid G.P) x)) x (fills left))) := by
    have a1 : (fun a => if a ∈ I then fills kept a else none) = fills taken := funext fun a => by simp only [fills, taken]; split_ifs <;> rfl
    have a2 : (fun a => if a ∈ I then none else fills kept a) = fills left := funext fun a => by simp only [fills, left]; split_ifs <;> rfl
    have a3 : (fun a => (if a ∈ I then fills kept a else none).map (·.opener)) = fun a => if a ∈ I then some (r a) else none := funext fun a => by
      split_ifs with u
      · obtain ⟨f, -, q, -⟩ := each a u; simp only [fills, r, q, if_pos u, hc]; rfl
      · rfl
    rw [← a1, ← a2, ← a3]
    simp only [stepWith, step, e', b', Option.isSome_map, true_and, if_pos ok.2]
    rfl
  have apart := S.apart; have low := S.low'
  have view : G.HasView (G.hashed' s i run (.inl (.sign (G.request W msg))) z) W :=
    ⟨low.bound _ _ (Option.isSome_of_mem bd), S.hashed_sub hb,
      S.hashed (by rw [code]; exact hashed_later _ (by rw [World.eval_mu]; exact hashed_first _ (hashed_hash _)))⟩
  have free : t.m.Free B.t.c i.2 := hc ▸ S.free
  have a1 := G.ans_ask t.m t.b i.2 B x I msg ⟨free, ok.2.1, fun a u => by
    obtain ⟨f, y1, -, y2, y3, y4⟩ := each a u
    obtain ⟨_, _, -, y5⟩ := at_of_fixed good y1
    exact ⟨y2, y3, _, y5, y4⟩⟩
  have mid1 := S.request S.midway (.ask i.2 B x I msg) ⟨view, fun a u => ⟨i, run, _, I, ⟨_, _, List.mem_cons_self⟩, rfl, u⟩⟩
  have g1 := good.grows (G.ask_step t.m t.b (.ask i.2 B x I msg))
  rw [a1] at mid1 g1
  change World.Midway i s t run _ z _ (t.m.many i.2 B I fun y => { y with asked := some (W, msg) }) t.b at mid1
  have w1 := within_many (f := fun y => { y with asked := some (W, msg) }) hc g1 fun _ => rfl
  have t1 (k B' a) : ((t.m.many i.2 B I fun y => { y with asked := some (W, msg) }).tries k B' a).asked =
      if k = i.2 ∧ B' = B ∧ a ∈ I then some (W, msg) else (t.m.tries k B' a).asked := by rw [Memory.many_tries]; split_ifs <;> rfl
  have back {k B' a W'} (n : W' ≠ W) (u : took (t.m.many i.2 B I fun y => { y with asked := some (W, msg) }) k B' a = some W') :
      took t.m k B' a = some W' := by
    rw [took, t1] at u; split_ifs at u
    exacts [(n (Option.some.inj u).symm).elim, u]
  obtain ⟨m₂, γ₂, hu, low2, st, fix2, open2⟩ := World.tidy_run S.tools.keeps S.tools.stays apart S.cap mid1.mid.toLow
    (fun _ u => nomatch free.1.symm.trans u)
    (fun B' a H u k q _ y v => S.rel.tidy.2 B' a H u k q (fun c => c) y ((Wide.at'_many (j := i.2) (B := B) (I := I)
      (f := fun y => { y with asked := some (W, msg) }) fun _ => rfl).symm.trans v)) W (V := fun _ => False)
    (fun W' n ⟨j, a, u⟩ d => have n : W' ≠ W := fun q => n (.inr q)
      S.rel.tidy.1 W' (fun c => c) ⟨j, a, back n u⟩ fun k q a v => back n (d k q a v))
    i (rolled t.h.log t.h.roll (.inl (.sign (G.request W msg)))).1 (t.h.marks.holds i) t.h.vault
  have mid2 : G.Mid' s i run (.inl (.sign (G.request W msg))) z t.h.vault m₂ { t.b with gate := γ₂ } :=
    ⟨low2, mid1.mid.tie.frame (fun _ h => h) (List.Subset.refl _) (List.Subset.refl _) (fun j a d => st.marked _ ▸ mid1.mid.tie.full j a d)
      rfl rfl rfl rfl, mid1.mid.twin, mid1.mid.shown, mid1.mid.covers, mid1.mid.backed⟩
  have w2 := w1.trans st.within
  have t2 (a) (u : a ∈ I) : m₂.tries i.2 B a = { t.m.tries i.2 B a with asked := some (W, msg) } := by
    rw [st.tries, Memory.many_tries, if_pos ⟨rfl, rfl, u⟩]
  have unsent (a) (u : a ∈ I) : ¬ (t.m.tries i.2 B a).sent := fun q => by
    obtain ⟨f, -, -, y, -⟩ := each a u; simpa [y] using good.chain.sent q
  obtain ⟨a₀, u₀⟩ := ok.2.1
  obtain ⟨v₃, γ₃, u₃, r3, mid3, s3, p3, d3⟩ := S.tools.gated _ _ _ G _ _ _ _ _ _ m₂ _ i (rolled t.h.log t.h.roll (.inl (.sign (G.request W msg)))).1
    (t.h.marks.holds i) W a₀ S.seated mid2 (w2.only.free free).1 hc (by rw [took, t2 a₀ u₀]; rfl) (by rw [t2 a₀ u₀]; exact unsent a₀ u₀)
    fun j u y v => ⟨Option.eq_none_iff_forall_ne_some.2 fun _ q => by
        obtain ⟨W', j', k, a, e1, e2, e3, e4⟩ := low.giver _ (Option.isSome_of_mem q)
        obtain ⟨-, e5, e6, -⟩ := low.took e4
        obtain rfl := World.view_inj apart e6 view e1
        obtain ⟨h1, h2⟩ := Prod.mk.inj e2
        rcases (le_total i.2 j).elim (fun d => (min_choice j' k).imp ((min_eq_left d).symm.trans h1).trans ((min_eq_left d).symm.trans h1).trans)
          fun d => (max_choice j' k).imp ((max_eq_left d).symm.trans h2).trans ((max_eq_left d).symm.trans h2).trans with rfl | rfl
        · obtain ⟨_, -, -, n, -⟩ := each a e5
          rw [took, n] at e4; cases e4
        · exact free.2 e3,
      S.used (by
        rw [code]; refine called_later _ ?_
        rw [World.eval_mu]; refine called_later _ ?_
        rw [World.eval_hash]; exact called_first _ (called_gated (p := G.sec (t.who i p)) u v))⟩
  have a3 := G.ans_emit m₂ { t.b with gate := γ₃, values := u₃ } i.2 W (w2.bound ▸ bd) ⟨w2.only.free free, ⟨a₀, u₀⟩,
    fun a u => by rw [t2 a u]; exact ⟨rfl, unsent a u⟩⟩
  dsimp only at a3
  erw [gated_eq G.D p3] at a3
  have mid4 := S.request ⟨mid3, ⟨rfl, rfl⟩, s3⟩ (.emit i.2 W) ⟨⟨fix2, open2⟩, fun j u => (d3 j u).1⟩
  have g3 := low2.good.grows (G.ask_step m₂ { t.b with gate := γ₃, values := u₃ } (.emit i.2 W))
  rw [a3] at mid4 g3
  change World.Midway i s t run _ z _ (m₂.many i.2 B I fun y => { y with sent := true }) _ at mid4
  have w3 := w2.trans (within_many (f := fun y => { y with sent := true }) hc g3 fun _ => rfl)
  have t3 (k B' a) : ((m₂.many i.2 B I fun y => { y with sent := true }).tries k B' a).asked = (m₂.tries k B' a).asked := by
    rw [Memory.many_tries]; split_ifs <;> rfl
  have t4 (a) (u : a ∈ I) : (m₂.many i.2 B I fun y => { y with sent := true }).tries i.2 B a =
      { t.m.tries i.2 B a with asked := some (W, msg), sent := true } := by rw [Memory.many_tries, if_pos ⟨rfl, rfl, u⟩, t2 a u]
  have own (a) (u : a ∈ I) (n) (_ : n ≠ run) (v : Uses (p.run n) (B.rid G.P) a) : False := by
    obtain ⟨f, -, -, y, -⟩ := each a u
    cases q : p.run n <;> rw [q] at v <;> try exact v
    · obtain ⟨W', _, y1, _, -, -, -, -, -, -, -, y2⟩ := S.link.opened _ _ _ _ _ _ _ q
      obtain rfl : B = W'.toFixed := Option.some.inj (fx.symm.trans (v.1 ▸ y1))
      obtain ⟨_, -, -, y3, -⟩ := (y2 a).2 (by_contra fun d => by simpa [(y2 a).1 d] using v.2)
      exact nomatch y.symm.trans y3
    · obtain ⟨W', _, _, y1, -, -, -, -, -, -, -, y2⟩ := S.link.told _ _ _ _ _ q
      obtain rfl : B = W'.toFixed := Option.some.inj (fx.symm.trans (v.1 ▸ y1))
      obtain ⟨k, d⟩ := Option.isSome_iff_exists.1 v.2
      obtain ⟨_, -, -, -, -, y3, -⟩ := y2 a k d
      exact nomatch y.symm.trans y3
  let y := G.D.gated (G.D.keyed s.v i) (W.view G.P) i.2 B.t.signers I r
  have began : G.Began (G.added s i run (.inl (.sign (G.request W msg))) (.openers (W.view G.P) y.1 y.2)) i.2 run W msg :=
    ⟨y.1, y.2, by rw [show (W.t.c, i.2) = i from here]; exact List.mem_cons_self⟩
  refine S.ends (out := .openers (W.view G.P) y.1 y.2) (s' := (p.put run (.opened B.t.toTask (B.rid G.P) (W.view G.P) W.μ x taken)).store
      (B.rid G.P) (.ready B.t.toTask (G.P.F.hash (.bodies (B.rid G.P) x)) x left))
    (g' := { t.h.notes with views := W :: t.h.notes.views }) ?_ ?_ rfl mid4.mid mid4.base s3 ?_
    (World.Tidy.keep ⟨fix2, open2⟩ low2.good g3 (fun _ => rfl) rfl fun _ _ _ => congrArg _ (t3 ..)) w3.only (fun _ _ => rfl)
    ⟨List.Subset.refl _, fun B' a _ u => S.rel.signs.tries _ B' a (w3.fixed .. ▸ u)⟩ ⟨List.subset_cons_self .., fun B' a _ W' u => ?_⟩
    (.inl w3.next) (fun _ u => .inl (w3.slot ▸ u))
    (S.link.signing (G.added_sub ..) S.hashed_sub w3 rfl rfl own (fun d a u => ?_) rfl (fun d => ?_) (fun _ _ _ _ _ _ q => ?_) nofun)
    (fun B' a _ v u => ?_) fun B' a _ v u => .inl ?_
  · simp only [thin, e, b, fx', true_and, if_pos ok.2]
    rw [S.id, go_bind, go_map]; erw [World.go_wide]; rw [a1, go_bind]
    erw [hu]
    rw [go_bind]; erw [r3]
    rw [go_bind, go_map]; erw [World.go_wide, a3]
    rfl
  · rw [code, eval_bind, World.eval_mu, eval_bind, World.eval_hash, eval_bind, ← World.fill_store, ← World.fill_put]
    erw [G.eval_gated (t.who i p)]; rfl
  · rw [code]
    refine only_bind (only_digest _ _) ?_
    rw [World.eval_mu]; refine only_bind (only_hash _) ?_
    rw [World.eval_hash]; exact only_bind (only_gated (p := G.sec (t.who i p)) fun j u => (d3 j u).2) (only_pure _)
  · by_cases q : W' = W
    · exact q ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (S.rel.signs.views _ B' a W' (back q (by rw [took, ← st.tries, ← t3]; exact u)))
  · obtain ⟨rfl, u⟩ := u
    exact own a (by_contra fun n => by simp [taken, n] at u)
  · by_cases q : d = B.rid G.P
    · subst q
      refine .inr (.inr ⟨_, _, _, _, update_self .., B, fx, c, w3.bound ▸ bd, rfl, job, rfl, S.hashed_sub hb, fun a k u => ?_⟩)
      have n : a ∉ I := fun n => by simp [left, n] at u
      rw [World.who_i, w3.out _ _ fun d => n d.2]
      exact all a k (by simpa [left, n] using u)
    · exact .inr (.inl ⟨update_of_ne q .., fun d => (q d).elim⟩)
  · cases q
    refine ⟨W, msg, fx, c, w3.bound ▸ bd, rfl, job, rfl, rfl, rfl, began, fun a => ⟨fun n => if_neg n, fun u => ?_⟩⟩
    obtain ⟨f, y1, y2, y3, y4, -⟩ := each a u
    have none : (t.m.tries i.2 B a).steered = none := by
      cases q : (t.m.tries i.2 B a).steered with
      | none => rfl
      | some v => exact (unsent a u (good.chain.steered (Option.isSome_of_mem q))).elim
    rw [World.who_i, t4 a u]
    refine ⟨f, y1, (if_pos u).trans y2, rfl, y4, rfl, none, fun q => ?_⟩
    obtain ⟨v, q⟩ := Option.isSome_iff_exists.1 (good.chain.told q)
    obtain ⟨_, _, _, _, -, -, q, -⟩ := Memory.live_eq.1 q
    exact nomatch none.symm.trans q
  · by_cases q : B' = B ∧ a ∈ I
    · obtain ⟨rfl, q⟩ := q
      rw [t4 a q] at u ⊢; cases u
      exact .inr ⟨rfl, began⟩
    · exact .inl (w3.out _ _ q ▸ u)
  · by_cases q : B' = B ∧ a ∈ I
    · obtain ⟨rfl, q⟩ := q
      rwa [t4 a q] at u
    · exact w3.out _ _ q ▸ u
theorem sign_steps : Followed Signing := fun _ _ _ _ _ _ _ _ run _ _ x p S c => by
  cases e : p.run run <;> rw [e] at c <;> cases x <;> try exact c.elim
  exacts [S.opens e, S.tells e, S.closes e]
end Graupel.Reshare.Moves.Mirror
