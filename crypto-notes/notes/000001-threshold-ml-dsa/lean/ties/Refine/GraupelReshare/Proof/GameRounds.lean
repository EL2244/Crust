import Refine.GraupelReshare.Proof.RoundsModel
/-! # Rounds 2 to 7 in the game -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
variable {s : Seat D.L} {m : D.Machine} {x : D.model.State} {w : D.Record} {started : ℕ → Prop} {r : ℕ}
  {y : Command D.τ ⊕ Input ⊕ Msg Capsule} {next : Output ⊕ Reply Capsule → D.Record}
namespace Rounds
open Refine.GraupelReshare.Rounds
variable {D W}
theorem after_ok {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {z : α}
    (h : call = .ok (.Ok z)) : after call f e = f z := by
  have hx : ∃ z, call = .ok (.Ok z) := ⟨z, h⟩
  have : hx.choose = z := (core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans hx.choose_spec))).symm
  rw [after, some', dif_pos hx, this]; rfl
theorem after_err {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {k : ε}
    (h : call = .ok (.Err k)) : after call f e = e := by
  have hx : ¬ ∃ z, call = .ok (.Ok z) := by rintro ⟨z, hz⟩; rw [h, Result.ok.injEq] at hz; cases hz
  rw [after, some', dif_neg hx]; rfl
theorem model_msg (h : D.SeatRel W s m x w started) (ha : D.Apart w.pub.2) {msg : Msg Capsule} {seed : Seed} {t c g}
    (z : (D.setting W w.pub h.valid ha).run x.1 x.2.1 (Reshare.advance x.1 r msg) seed = ((t, c), g)) :
    D.modelStep W x r (.inr (.inr msg)) seed = ((.inr t, Reshare.notes x.1.table.pk (.inr t)), c, g, x.2.2) := by
  obtain ⟨c₀, g₀, ek⟩ := x
  obtain rfl : ek = w.pub.2 := h.ek.1
  have e : value W seed ((c₀.step (EK := Capsule) r (.inr (.inr msg))).serve (answer (kem := D.M.kem) D.F w.pub.2 c₀.seat.2) g₀) = ((.inr t, c), g) :=
    (run_map (D.setting W w.pub h.valid ha) c₀ g₀ seed (Prod.map (Sum.inr (α := Output)) id) (Reshare.advance c₀ r msg)).trans
      (congrArg (fun y => (Prod.map Sum.inr id y.1, y.2)) z)
  exact congrArg (fun y => ((y.1.1, Reshare.notes (L := D.L) (EK := Capsule) c₀.table.pk y.1.1), y.1.2, y.2, w.pub.2)) e
theorem put_other {e} (q : ℕ) (hq : q ≠ r) : (w.put s r e).runs s q = w.runs s q :=
  (congrFun (update_self s _ w.runs) q).trans (update_of_ne hq ..)
theorem put_same {e} : (w.put s r e).runs s r = e := (congrFun (update_self s _ w.runs) r).trans (update_self ..)
theorem started_eq (hs : started r) : update started r True = started :=
  funext fun q => by
    by_cases e : q = r
    · subst e; simp [hs]
    · exact update_of_ne e ..
/-- A round that stores nothing keeps the relation. -/
theorem moved (h : D.SeatRel W s m x w started) (ha : D.Apart w.pub.2) (hs : started r) (hr : w.runs s r ≠ none)
    (st : Stage D.L) (g' : Reshare.Ring D.M.kem) (k : Kept) (e)
    (onl : Only (C := D.setting W w.pub h.valid ha) r x.2.1 g')
    (run : RunRel (D.setting W w.pub h.valid ha) (x.1.put r st) g' r k e) :
    D.SeatRel W s { m with runs := update m.runs r k } (x.1.put r st, g', x.2.2) (w.put s r e) started := by
  have other (q : ℕ) (hq : q ≠ r) : (w.put s r e).runs s q = w.runs s q := put_other q hq
  have same : (w.put s r e).runs s r = e := put_same
  refine ⟨h.seat, h.table, h.names, h.ek, ⟨h.keys.1.trans onl.1.symm, h.keys.2.1.trans onl.2.1.symm, onl.1 ▸ h.keys.2.2⟩,
    h.valid, h.matrix, h.loaded, h.offered, h.file, h.unheld, fun a b => onl.2.2.1 ▸ h.held a b, fun q hq => ?_, fun q hq => ?_,
    fun q _ => ?_, fun n => (n ha).elim⟩
  · have e : q ≠ r := fun e => hq (e ▸ hs)
    exact ⟨(update_of_ne e ..).trans (h.fresh q hq).1, (update_of_ne e ..).trans (h.fresh q hq).2.1,
      (other q e).trans (h.fresh q hq).2.2⟩
  · by_cases e : q = r
    · exact e ▸ h.either r hr
    · exact h.either q (other q e ▸ hq)
  · by_cases e : q = r
    · subst e; rw [same]; simp only [update_self]; exact run
    · rw [other q e]; simp only [update_of_ne e]
      exact frame (C := D.setting W w.pub h.valid ha) (c := x.1) (c' := x.1.put r st) (g := x.2.1) (g' := g') rfl onl.1 onl.2.1 (update_of_ne e ..) (onl.2.2.2 q e).1 (onl.2.2.2 q e).2
        (.inl ⟨rfl, onl.2.2.1⟩) (h.runs q ha)
/-- A round up to the sixth. -/
theorem turn {σ : Type} (h : D.SeatRel W s m x w started) (ha : D.Apart w.pub.2) (hs : started r) (hr : w.runs s r ≠ none)
    {msg : Msg Capsule} {call : Result (core.result.Result σ graupel.Abort)} {Fits sent Next kind other P e} (kept : σ → Kept)
    (adv : (D.setting W w.pub h.valid ha).Advances x.1 x.2.1 r call Fits sent Next kind other) (fit : Fits msg)
    (shape : Calm (C := D.setting W w.pub h.valid ha) x.1 r (Reshare.advance x.1 r msg) ∧
      ∀ g, Ends (C := D.setting W w.pub h.valid ha) x.1 r P ((D.setting W w.pub h.valid ha).run x.1 g (Reshare.advance x.1 r msg)).1)
    (n0 : next (.inr .dropped) = w.put s r none) (n1 : ∀ t ≠ .dropped, next (.inr t) = w.put s r e)
    (good : ∀ t st, P t st → t ≠ .dropped ∧ (∀ u, t ≠ .stored u) ∧ ∀ g' z, Next (x.1.put r st) g' z →
      RunRel (D.setting W w.pub h.valid ha) (x.1.put r st) g' r (kept z) e) (seed : Seed) :
    D.Same W s r w started next (after call (fun z => ((some (bytes (sent z)), []), { m with runs := update m.runs r (kept z) }))
      ((none, []), { m with runs := update m.runs r .idle })) (D.modelStep W x r (.inr (.inr msg)) seed) := by
  have onl := (shape.1 x.2.1 seed).2
  obtain ⟨out, eo, ho⟩ := spec_imp_exists (adv.1 msg fit)
  have en := shape.2 x.2.1
  have e0 := (shape.1 x.2.1 seed).1
  generalize (D.setting W w.pub h.valid ha).run x.1 x.2.1 (Reshare.advance x.1 r msg) 0 = z at onl ho en e0
  obtain ⟨y, g'⟩ := z
  rw [model_msg h ha (t := y.1) (c := y.2) e0]
  unfold Same
  rw [started_eq hs]
  rcases out with z | k
  · rw [after_ok eo]
    rcases en with rfl | ⟨t, st, rfl, p⟩
    · cases ho.1
    · obtain ⟨a, b, c⟩ := good t st p
      refine ⟨Prod.ext ho.1.symm ?_, ?_⟩
      · cases t <;> first | rfl | exact (b _ rfl).elim
      · dsimp only; rw [n1 t a]; exact moved h ha hs hr st g' _ e onl (c g' z ho.2)
  · rw [after_err eo]
    rcases en with rfl | ⟨t, st, rfl, p⟩
    · refine ⟨rfl, ?_⟩
      dsimp only; rw [n0]; exact moved h ha hs hr .idle g' _ none onl trivial
    · exact ((good t st p).1 ho.1).elim
theorem role_put (C : Setting) (c : Core C.E C.L) (st : Stage C.L) : C.role (c.put r st) r = match st with
    | .idle => none | .greeted o .. | .joined o _ | .added o .. | .weighed o .. | .listed o .. => some o := by
  unfold Setting.role; rw [show (c.put r st).runs r = st from update_self ..]; cases st <;> rfl
/-- Round 7. -/
theorem last (hR : Participants) (h : D.SeatRel W s m x w started) (ha : D.Apart w.pub.2) (hs : started r) {q me st l}
    (hw : w.runs s r = some (q, me, .seven)) (hm : m.runs r = .listed st) (v : Slice U8) (due : D.Due q me (bytes v.val) .seven (.lists l))
    (n0 : next (.inr .dropped) = w.put s r none) (n1 : ∀ t ≠ .dropped, next (.inr t) = w.put s r none) (seed : Seed) :
    D.Same W s r w started next (D.advance W r v m) (D.modelStep W x r (.inr (.inr (.lists l))) seed) := by
  have hr : w.runs s r ≠ none := by simp [hw]
  have rel := h.runs r ha
  rw [hm, hw] at rel
  obtain ⟨lst, ⟨fresh, role⟩, place, rfl⟩ := rel
  obtain ⟨o, rid, view, share, list, ho, hj, tk, -⟩ := id lst
  obtain rfl : o = ⟨q, newNo x.1.seat.2, fresh⟩ := by
    unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
  have seat := h.seat
  have inside : s.2.val < D.L.n s.1 := by rw [← seat, place]; exact new_mem.1 hj.1.2.2.2.2.1
  have later : s.1 ≠ 0 := by
    rw [← seat, place]; exact fun e => absurd (e ▸ hj.1.2.2.2.1.2.2 : q.old < 0) (Fin.not_lt_zero _)
  obtain ⟨e0, e1⟩ := seven (C := D.setting W w.pub h.valid ha) (l := l) ho x.2.1 seed
  unfold Same
  rw [started_eq hs]
  have stop (e : (D.setting W w.pub h.valid ha).run x.1 x.2.1 (Reshare.advance x.1 r (.lists l)) 0 = ((.dropped, x.1.put r .idle), x.2.1)) :
      D.SeatRel W s { m with runs := update m.runs r .idle } (x.1.put r .idle, x.2.1, x.2.2) (next (.inr .dropped)) started :=
    n0 ▸ moved h ha hs hr .idle _ _ none .refl trivial
  simp only [Deployment.advance, hm, h.loaded]
  have place' : q.new = s.1 := by rw [← place, seat]
  obtain ⟨out, eo, hout⟩ := spec_imp_exists (((hR.1 (D.setting W w.pub h.valid ha) x.1 x.2.1 r h.table).2.2.2.2.2.2.2 st m.standing v _ lst
    (place' ▸ h.stands ha inside) role).1 (.lists l) ⟨⟨_, rfl⟩, _, role, due⟩)
  replace eo : @graupel_reshare.NewListed.store (D.X W) st (D.load w.pub.1).ring m.standing v = .ok out := eo
  rcases out with ⟨k, kept, msg⟩ | k
  swap
  · rw [after_err eo]
    rcases e1 with e | ⟨-, t, nm, K, e⟩ <;> rw [model_msg h ha (e0.trans e)]
    · exact ⟨rfl, stop e⟩
    · cases (congrArg (·.1.1) e).symm.trans hout.1
  rw [after_ok eo]
  rcases e1 with e | ⟨hh, t, nm, K, e⟩ <;> rw [model_msg h ha (e0.trans e)] <;> erw [e] at hout
  · cases hout.1
  obtain ⟨-, -, u2, u3⟩ := h.unheld hh
  obtain ⟨said, keeps, k1, k2, k3, k4, k5, k6, -, k7, -⟩ := hout
  obtain ⟨s', hs', -, named, -⟩ := id keeps
  obtain rfl := Option.some.inj hs'
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (named_id_spec (D.setting W w.pub h.valid ha) k.group _ named)
  have ed' : @graupel.key.GroupKey.id (D.X W).toExt k.group = .ok d := ed
  rw [after_ok (z := d) ((congrArg (core.result.Result.Ok (E := Unit) <$> ·) ed').trans (map_pure _ _))]
  have other (q : ℕ) (hq : q ≠ r) : (w.put s r none).runs s q = w.runs s q := put_other q hq
  have same : (w.put s r none).runs s r = none := put_same
  have party : (newNo x.1.seat.2).party = s.2 := by rw [new_party, seat]
  refine ⟨Prod.ext said.symm (by rw [h.table]; rfl), ?_⟩
  dsimp only
  rw [n1 _ (by simp)]
  refine ⟨h.seat, h.table, h.names, h.ek, h.keys, h.valid, h.matrix, rfl, h.offered, h.file, fun c => by simp at c, ?_,
    fun q hq => ?_, fun q hq => ?_, fun q _ => ?_, fun n => (n ha).elim⟩
  · intro a ea
    obtain rfl := Option.some.inj ea
    have dealt : (D.signer W w.pub.2 s.1).Dealt W.signing
        ⟨(newNo x.1.seat.2).party, D.L.t q.new, D.L.n q.new, x.1.table, nm, share, K⟩ :=
      ⟨congrArg (D.L.t ·.val) place', congrArg (D.L.n ·.val) place', by rw [h.table]; exact h.matrix⟩
    refine ⟨party, h.table, fun _ => inside, ⟨rfl, dealt, ⟨fun hi => ⟨k, rfl, ?_, ?_⟩, fun hi => ?_⟩, h.table.symm, hd,
      fun q _ => ⟨rfl, rfl, (u2 q).2⟩, fun q hi => ?_, fun _ => ⟨fun q => ⟨rfl, (u2 q).2⟩, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ c => by simp at c, fun rid _ c => ?_, fun q rid c => ?_,
      fun _ c => by simp at c, fun q _ rid c => ?_⟩, ?_⟩
    · refine hR.2.2.2 _ _ _ k _ keeps (D.signer_X W w.pub.2 s.1) ?_ (by exact party.trans (congrArg (·.2) seat.symm)) rfl k1 k2
        (by rw [k3]; exact tk.2.1.trans (congrArg (·.pk.encode) h.table.symm)) (by rw [k7]; exact if_neg later)
      intro a ea; obtain rfl := Option.some.inj ea; exact ⟨rfl, rfl⟩
    · exact k4.trans (tk.2.2.trans (congrArg (fun u => (D.load u).hash) h.table.symm))
    · exact absurd (party ▸ inside) (not_lt.2 hi)
    · show Refine.Graupel.Deployment.HeldRel _ _ _ _ _ .idle _ ((w.sign s.1).run s.2 q) _
      rw [(u2 q).2]; trivial
    · exact absurd ((u3 rid).2.symm.trans c) (by simp)
    · exact absurd ((congrArg Refine.Graupel.Deployment.Phase.holds (u2 q).2).symm.trans c) (by simp [Refine.Graupel.Deployment.Phase.holds])
    · exact absurd ((congrArg Refine.Graupel.Deployment.Phase.holds (u2 q).2).symm.trans c) (by simp [Refine.Graupel.Deployment.Phase.holds])
    · intro a ea; obtain rfl := Option.some.inj ea; exact ⟨place' ▸ k6, place' ▸ k5⟩
  · have e : q ≠ r := fun e => hq (e ▸ hs)
    exact ⟨(update_of_ne e ..).trans (h.fresh q hq).1, (update_of_ne e ..).trans (h.fresh q hq).2.1,
      (other q e).trans (h.fresh q hq).2.2⟩
  · exact (u2 q).2
  · by_cases e : q = r
    · subst e; rw [same]; simp only [update_self]; trivial
    · rw [other q e]; simp only [update_of_ne e]
      refine frame (C := D.setting W w.pub h.valid ha) (c := x.1) (g := x.2.1) ?_ ?_ ?_ ?_ ?_ ?_ (.inr hh) (h.runs q ha)
      exacts [rfl, rfl, rfl, update_of_ne e .., rfl, rfl]
end Rounds
open Rounds Refine.GraupelReshare.Rounds
/-- Bytes of the due shape in a run of resharing. -/
theorem round_bytes (h : D.SeatRel W s m x w started) (hR : Participants) (b : Bytes) (hs : started r) (hr : w.runs s r ≠ none)
    (ha : act w s r (.inr (.bytes b)) = .forward y next) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map (D.step W s r (.inr (.bytes b)) · m)) ((unif Seed).map (D.modelStep W x r y)) := by
  have hA : D.Apart w.pub.2 := by_contra fun n => hr (h.clash n r).2
  obtain ⟨⟨q, me, round⟩, hw⟩ := Option.ne_none_iff_exists'.1 hr
  simp only [act, hw] at ha
  split_ifs at ha with h1 h2
  cases hd : some' (D.Due q me b round) with
  | none => rw [hd] at ha; cases ha
  | some msg =>
  rw [hd] at ha
  obtain ⟨rfl, hn⟩ := Act.forward.inj ha
  have due : D.Due q me b round msg := by
    unfold some' at hd; split at hd
    · exact Option.some.inj hd ▸ Exists.choose_spec ‹_›
    · cases hd
  have n0 : next (.inr .dropped) = w.put s r none := hn ▸ rfl
  have n1 : ∀ t ≠ .dropped, next (.inr t) = w.put s r ((round.next me).map fun round => (q, me, round)) := fun t ht => by
    subst hn; cases t <;> first | rfl | exact (ht rfl).elim
  clear hn ha
  obtain ⟨v, hv, rfl, -⟩ := Refine.Graupel.Deployment.GameStepB.vector_spec (not_lt.1 h2)
  refine Coupled.map ((Coupled.refl _).mono (fun seed _ e => e ▸ ?_) le_rfl le_rfl)
  have rel := h.runs r hA
  have claims := hR.1 (D.setting W w.pub h.valid hA) x.1 x.2.1 r h.table
  rw [hw] at rel
  cases hm : m.runs r <;> rw [hm] at rel <;> cases round <;> simp only [RunRel] at rel <;>
    cases msg <;> simp only [Due] at due <;> simp only [step, hm, hv, Option.elim_some]
  · obtain ⟨st, ⟨f, role⟩, p1, p2, p3⟩ := rel
    obtain ⟨o, tid, nonce, ho, -⟩ := id st
    obtain rfl : o = ⟨q, me, f⟩ := by unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
    simp only [Deployment.advance, hm]
    refine turn h hA hs hr (fun z => .oldJoined z.1) (claims.2.2.1.1 _ _ st) ⟨⟨_, _, rfl⟩, _, role, due⟩ (two ho) n0 n1 ?_ seed
    rintro _ _ ⟨t, rid, rfl, rfl⟩
    refine ⟨by simp, by simp, fun g' z hz => ?_⟩
    simp only [Round.next, if_pos (show me.val < 128 by rw [p2, old_val]; exact Fin.is_lt _), Option.map_some]
    exact ⟨hz, ⟨f, role_put (D.setting W w.pub h.valid hA) _ _⟩, p1, p2, p3⟩
  · obtain ⟨st, ⟨f, role⟩, -⟩ := rel
    obtain ⟨o, rid, ho, -⟩ := id st
    simp only [Deployment.advance, hm, h.loaded]
    refine turn h hA hs hr (fun _ => .idle) (claims.2.2.2.1 _ _ st) ⟨⟨_, rfl⟩, _, role, due⟩ (three ho) n0 n1 ?_ seed
    rintro _ _ ⟨t, d, rfl, rfl⟩
    exact ⟨by simp, by simp, fun g' z hz => trivial⟩
  · obtain ⟨st, ⟨f, role⟩, p1, p2⟩ := rel
    obtain ⟨o, tid, nonce, ho, -⟩ := id st
    obtain rfl : o = ⟨q, me, f⟩ := by unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
    simp only [Deployment.advance, hm]
    refine turn h hA hs hr (fun z => .newJoined z.1) (claims.2.2.1.2 _ _ st) ⟨⟨_, _, rfl⟩, _, role, due⟩ (two ho) n0 n1 ?_ seed
    rintro _ _ ⟨t, rid, rfl, rfl⟩
    refine ⟨by simp, by simp, fun g' z hz => ?_⟩
    simp only [Round.next, if_neg (show ¬ me.val < 128 by rw [p2, new_val]; omega), Option.map_some]
    exact ⟨hz.1, ⟨f, role_put (D.setting W w.pub h.valid hA) _ _⟩, p1, p2⟩
  · obtain ⟨st, ⟨f, role⟩, p⟩ := rel
    obtain ⟨o, rid, ho, -⟩ := id st
    obtain rfl : o = ⟨q, me, f⟩ := by unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
    simp only [Deployment.advance, hm, h.loaded]
    refine turn h hA hs hr (fun z => .added z.1) (claims.2.2.2.2.1 _ _ st) ⟨⟨_, _, rfl⟩, _, role, due⟩ (four ho) n0 n1 ?_ seed
    rintro _ _ ⟨t, pt, rfl, rfl⟩
    exact ⟨by simp, by simp, fun g' z hz => ⟨hz.1, ⟨f, role_put (D.setting W w.pub h.valid hA) _ _⟩, p⟩⟩
  · obtain ⟨st, ⟨f, role⟩, p⟩ := rel
    obtain ⟨o, rid, pt, b, ho, -⟩ := id st
    obtain rfl : o = ⟨q, me, f⟩ := by unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
    simp only [Deployment.advance, hm]
    refine turn h hA hs hr (fun z => .weighed z.1) (claims.2.2.2.2.2.1 _ _ st) ⟨⟨_, rfl⟩, _, role, due⟩ (five ho) n0 n1 ?_ seed
    rintro _ _ ⟨t, view, u, rfl, rfl⟩
    exact ⟨by simp, by simp, fun g' z hz => ⟨hz.1, ⟨f, role_put (D.setting W w.pub h.valid hA) _ _⟩, p⟩⟩
  · obtain ⟨st, ⟨f, role⟩, p⟩ := rel
    obtain ⟨o, rid, view, pt, u, ho, -⟩ := id st
    obtain rfl : o = ⟨q, me, f⟩ := by unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
    simp only [Deployment.advance, hm, h.loaded]
    refine turn h hA hs hr (fun z => .listed z.1) ((claims.2.2.2.2.2.2.1 _ _).2 st) ⟨⟨_, rfl⟩, _, role, due⟩ (six ho) n0 n1 ?_ seed
    rintro _ _ ⟨t, rfl, rfl⟩
    exact ⟨by simp, by simp, fun g' z hz => ⟨hz.1, ⟨f, role_put (D.setting W w.pub h.valid hA) _ _⟩, p⟩⟩
  · exact last hR h hA hs hw hm _ due n0 n1 seed
end Deployment
end Refine.GraupelReshare
