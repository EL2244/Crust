import Graupel.Resets.Proof.WaitStep
/-! # The hop Waits: all requests -/
noncomputable section
namespace Graupel.Resets.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law handle_eq testedAll_more testedAll_some)
open Graupel.Falls.Wide.Wait (HL HR rL rR givesL givesR Late Rec TossReply gOwn gs at_ d_digest d_streams d_steer d_value d_lock d_response)
variable {E : Evaluator} {α β ρ : Type} {g g' : (z : Table') → z.Ans} {P : Setting E} {κ : Dealt}
  {m : Memory E} {a : Gate.State} {t : Late} {b : Right E} {r : Rec}

attribute [local irreducible] each
set_option maxRecDepth 8000
theorem Rel.reveal (k : Rel g P κ m a t b r) {x : Start} {y L} {h : Handle} {n}
    (st : Step P m { (m.keep x L).opens h n with listed := (x.task, L) :: m.listed }) (e : m.slot x = some y)
    (q : handle none y.no = some h) (own : L x.party = some y.c) (no : ¬ m.opened h) {s' : Seals'} (w : More t.1 s') {u v}
    (named : ∀ i ∈ x.task.signers, (Up.Stem.coin (P.tid x.task) i, (L i).getD 0) ∈ s'.named) :
    let s'' := s'.openAt h (.coin (P.tid x.task) x.party) (y.c, (u, v)) n
    Rel g P κ { (m.keep x L).opens h n with listed := (x.task, L) :: m.listed } a (s'', t.2) { b with seals := s'' } (r.draw u) := by
  have k' := k.more w
  have sealed : s'.stage h = _ := (if_neg no).mp (k'.sealing.coin e q)
  refine ⟨rfl, k.gate, k.pads, k.good.step st, k'.sealing.opens (k.good.grows st) sealed (.inl ⟨x, y, e, q⟩) rfl (fun _ _ _ _ => id) rfl rfl rfl
    (fun _ d => nomatch (k.sealing.plain h (handle_eq q).1).symm.trans d) no (List.forall_mem_cons.2 ⟨named, k'.sealing.named⟩),
    k'.tossed.draw k'.sealing.apart sealed (handle_eq q).1 no rfl fun z l => (List.mem_cons.1 l).symm.imp_right ?_, k.hidden, k.coin⟩
  rintro rfl
  exact ⟨x.party, (mem_sdiff.1 (k.good.slots.fit e).1).1, rfl, by simp [own]⟩
theorem d_alone {Q τ σ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {u : (z : Table') → Prog Q R z.Ans}
    (h : ∀ z, Gives H (u z) (g z)) {c : Code R E σ} {s : σ} {a : Gate.State}
    (e : ∀ d i k n, c.gate d i k n s = Prod.fst <$> Shifted.lateHost (fun z => u (.gate z)) (.ask d i k n) a) (m : Memory E) (j W) :
    Draws H (c.alone P m j W s) (fixed g (each 56 fun n => if n ∈ W.I then
      (fun v => some (xor (((m.at' j W.toFixed n).bind fun y => m.opener y.2.1).getD 0) v)) <$> Prod.fst <$>
        Shifted.lateHost (fun z => call (Table'.gate z)) (.ask (W.view P) j (P.shift (W.view P) W.t.signers j) n) a else pure none)) := by
  have l (d i k n) : Prog.via (α := Opener × Gate.State) u (Shifted.lateHost (fun z => call (Table'.gate z)) (.ask d i k n) a) =
      Shifted.lateHost (fun z => u (.gate z)) (.ask d i k n) a := (via_late ..).trans (by simp only [via_call])
  simpa only [Code.alone, e, via_each, via_ite, Common.via_map, Common.via_pure, l] using Draws.via h (each 56 fun n =>
    if n ∈ W.I then (fun v => some (xor (((m.at' j W.toFixed n).bind fun y => m.opener y.2.1).getD 0) v)) <$> Prod.fst <$>
      Shifted.lateHost (fun z => call (Table'.gate z)) (.ask (W.view P) j (P.shift (W.view P) W.t.signers j) n) a else pure none)
theorem note_same (m : Memory E) (z l') : (sealing P κ).note P m z l' = (codeR P κ).note P m z l' := rfl
attribute [local irreducible] Code.alone in
theorem serve_sim (k : Rel g P κ m a t b r) (x : Call E) :
    J g g' P κ t r ((sealing P κ).serve P x (m, a)) ((codeR P κ).serve P x (m, b)) := by
  have end' {ρ : Type} {m' a' t' b' r'} (v : ρ) (h : ¬ t'.1.clash → Rel g P κ m' a' t' b' r') :
      J g g' P κ t' r' (pure (v, m', a')) (pure (v, m', b')) := by
    by_cases c : t'.1.clash; exacts [.pure (.inl c), done (h c) v]
  have spoil := k.calm' .spoil
  cases x
  case ora z => exact ora_step k z
  all_goals simp only [Code.serve]
  case coin x =>
    split_ifs with c q
    · split
      exacts [done k _, done spoil _, done spoil _]
    · split
      exacts [done k _, lot_step k (fun d => .coin d c.1 c.2 ‹_› ‹_› q) ‹_› ‹_› fun _ h => end' _ h, done spoil _]
    · exact done k _
  case reveal x L =>
    split; swap; · exact done k _
    rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e, h, q, rfl, rfl⟩ := e
    split_ifs with c n cap o
    any_goals first | exact done k _ | exact done spoil _ | skip
    · exact done (k.calm' (.keep e q c.1 c.2 (Option.not_isSome_iff_eq_none.1 n) cap o)) _
    · exact tests_step k _ _ _ _ fun k' => bare_step ((if_neg o).mp (k'.sealing.coin e q)) (k.coin h (handle_eq q).1) rfl _ _
        fun u v s => done (k.reveal (.reveal s e q c.1 c.2 (Option.not_isSome_iff_eq_none.1 n) cap o) e q c.2 o (testedAll_more ..).1
          fun i l => (testedAll_more ..).2 i ((mem_sort _).2 l)) _
  case toss x L o =>
    split; swap; · exact done k _
    rename_i y e
    refine tests_step k _ _ _ _ fun k' => ?_
    dsimp only; split_ifs; swap; · exact done k' _
    refine coin_step k' _ _ _ fun b' r' k'' => ?_
    refine draws (d_streams (givesL g g') _ _) (d_streams (givesR g g') _ _) fun α => ?_
    dsimp only; split_ifs with q
    · exact done (k''.calm' .spoil) _
    · have st := Step.toss _ _ e (List.length_ofFn ..) q
      refine done (k''.calm' st (at' := fun j B n u d => at'_back k.good (k.good.grows st) ?_ d)) _
      obtain ⟨-, -, -, -, _, f⟩ := at'_data d; exact Option.isSome_of_mem f
  case fix j B n =>
    split
    any_goals exact done k _
    rename_i u no e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨s, e1, c₀, e3, h, e4, rfl⟩ := e
    exact fix_step k no e1 e3 e4 fun _ _ h => end' _ h
  case ask j B x I msg =>
    split_ifs with c; swap; · exact done k _
    refine drawsMap (d_digest (givesL g g') _ _) (d_digest (givesR g g') _ _) fun μ => ?_
    split_ifs with q
    exacts [done spoil _, done (k.calm' (.ask (W := ⟨B, x, I, μ⟩) msg c.1 c.2 q)) _]
  case settle =>
    split_ifs with c q
    any_goals first | exact done k _ | exact done spoil _ | skip
    obtain ⟨b', e, k'⟩ := settle_step (g' := g') k (.settle c.1 c.2.1 c.2.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2) q.1
    exact move rfl e (done k' _)
  case «unseal» j W n =>
    split; swap; · exact done k _
    rename_i u h c e
    split_ifs with w; swap; · exact done k _
    rw [show m.opener h = none from ((if_neg w.1).mp (k.sealing.w e).2).2]
    exact unseal_step k e w.1 w.2 fun o s' k' => gate_step k.gate (.free ..) _ _ fun y => done (k'.regate y.2) _
  case emit j W =>
    split
    any_goals exact done k _
    rename_i s no e
    refine (Classical.em _).elim (fun c => ?_) fun c => by rw [if_neg c, if_neg c]; exact done k _
    rw [if_pos c, if_pos c]
    have rel (y) := k.calm' (.emit y no (Option.isSome_of_mem e) c.1 c.2)
    split_ifs
    · exact moves ((d_gate (givesL g g') (sending P j W 0) a) t)
        (((d_gate (givesR g g') (sending P j W 0) b.gate).seqMap _ r).trans (by rw [k.gate])) fun y => done ((rel _).regate y.2) _
    · exact nest (draws (d_alone (givesL g g') (fun _ _ _ _ => rfl) m j W)
        (d_alone (c := codeR P κ) (givesR g g') (fun _ _ _ _ => k.gate ▸ rfl) m j W) fun v => done (rel _) _)
  case steer z =>
    split
    any_goals exact done k _
    rename_i u h own no e
    split_ifs with c; swap; · exact done k _
    refine tests_step k _ _ _ _ fun k' => ?_
    dsimp only; split_ifs with all; swap; · exact done k' _
    obtain ⟨-, u', d, q⟩ := (k.good.chain.asked (k.good.chain.sent c.1)).2.2 _ c.2
    cases e.symm.trans d
    have q : (z.W.x z.a).2 z.j = some own := q
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (all z.j (mem_sdiff.1 (k.good.at_honest e)).1)
    have op := k.sealing.own e (by simpa only [q, Option.getD_some] using (testedAll_some k.sealing.apart hx).1)
    obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 (k.good.seals.opened _ op)
    have same : update m.opener h (some v) = m.opener := update_eq_self_iff.2 ev.symm
    dsimp only at ev
    rw [ev]
    refine move rfl rfl ?_
    dsimp only; rw [same]
    split_ifs with w; swap; · exact done k' _
    refine drawsMap (d_steer (givesL g g') _ _ _) (d_steer (givesR g g') _ _ _) fun p => done ?_ _
    have st := Step.steer (P := P) v p no e c.1 c.2 (fun _ w => Option.some.inj (ev.symm.trans w)) w
    rw [same] at st
    exact k'.calm' st
  case tell z =>
    split
    any_goals exact done k _
    rename_i y no e
    split_ifs with c; · exact done spoil _
    refine moves (((lawWith_map ..).trans (congrArg _ ((d_value (P := P.toSetting) (givesL g g') y _).seq _ t))).trans ((PMF.map_bind ..).trans
        (congrArg _ (funext fun v => (congrArg _ ((pad_left g g' P _ _).giveMap _ t)).trans (PMF.pure_map ..)))))
      (((d_value (P := P.toSetting) (givesR g g') y _).seq _ r).trans (congrArg _ (funext fun v => (pad_right g g' P _ _ _).giveMap _ r)))
      fun v => done ?_ _
    have := k.calm (.tell (v + (innerOf g P (y.onValue P) y.j + P.toward (y.onValue P) y.j).2.1) no e c) rfl (fun _ _ _ _ => id) rfl rfl rfl rfl
    rw [k.pads, (live_data e).1]; rw [(live_data e).1] at this; exact this
  case close z v' =>
    split
    any_goals exact done k _
    rename_i y l' no e e'
    refine (Classical.em _).elim (fun c => ?_) fun c => by rw [if_neg c, if_neg c]; exact done k _
    rw [if_pos c, if_pos c]
    refine (Classical.em _).elim (fun q => by rw [if_pos q, if_pos q]; exact done spoil _) fun q => ?_
    rw [if_neg q, if_neg q]
    have rel (v f) (l : m.freed ⊆ f) := k.calm (.close v f no e e' c (fun w => q (.inl w)) (fun w => q (.inr w)) l) rfl
      (fun _ _ _ _ => id) rfl rfl rfl rfl
    have dl := (d_response (P := P.toSetting) (givesL g g') y (κ.share y.j) v' l').bind fun z =>
      (pad_left g g' P (y.onResponse P v') y.j).then' (f := fun p => y.lock P read (fun z => box (.ora (.inl z))) (κ.share y.j) v' l' >>= fun f =>
        padOf P (y.onLock P v' l') y.j >>= fun p' => pure (cut y.B.t.signers (f + p'.2.2.1), z + p.2.2.2))
        ((d_lock (P := P.toSetting) (givesL g g') y (κ.share y.j) v' l').bind fun f => (pad_left g g' P (y.onLock P v' l') y.j).then' (.pure _))
    have dr : Draws (HR g g') ((codeR P κ).close m y v' l' b) _ :=
      (d_response (P := P.toSetting) (givesR g g') y (κ.share y.j) v' l').bind fun z => (pad_right g g' P _ _ _).then'
        ((d_lock (P := P.toSetting) (givesR g g') y (κ.share y.j) v' l').bind fun f => (pad_right g g' P _ _ _).then' (.pure _))
    let bk := (b.pads.send (Falls.Wide.Input.name P) P.among (y.onResponse P v') y.j).send (Falls.Wide.Input.name P) P.among
      (y.onLock P v' l') y.j
    refine moves (r' := fun _ => r) (v := fun v => (v, { b with pads := bk })) (dl.seqMap (·, a) t)
      ((dr r).trans (by simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl)) fun v => ?_
    show J g g' P κ t r (pure (_, ite .., _)) (pure (_, ite .., _))
    dsimp only [bk]
    rw [k.pads, (live_data e).1, ← note_same]
    split_ifs
    · obtain ⟨f, l, w⟩ := note_eq P (sealing P κ) { (m.send P (y.onResponse P v') _).send P (y.onLock P v' l') _ with
        closed := update m.closed (_, v') (some _) } _ l'
      rw [w]; exact done (rel _ f l) _
    · exact done (rel _ _ (List.Subset.refl _)) _
end Graupel.Resets.Wide.Wait
