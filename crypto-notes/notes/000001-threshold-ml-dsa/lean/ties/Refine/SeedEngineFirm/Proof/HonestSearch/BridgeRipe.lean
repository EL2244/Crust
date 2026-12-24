import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeSteps
/-! # What a party holds once it has sent its last message -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys}

/-- The coins of the weights before test c and of the levels up to reply d were good. -/
structure Coins (P : Plan) (views : List Bytes) (c d : ℕ) : Prop where
  weighed : ∀ z, IsRing P z → let t := testAt P z.1 z.2; t.weighed.val < c → Weighed P t (coinsOf views[t.weighed.val]! z.1 t.ring)
  folded : ∀ z, IsRing P z → let t := testAt P z.1 z.2; ∀ l < t.levels.val.length, t.weighed.val + (l + 1) ≤ d →
    Folded P t (coinsOf views[t.weighed.val + (l + 1)]! z.1 t.ring)
theorem bang_snoc {l : List Bytes} {g i} (h : i < l.length) : (l ++ [g])[i]! = l[i]! := by
  rw [bang h, bang (by simp; omega), List.getElem_append_left h]
theorem Coins.snoc {views c d} (h : Coins P views c d) (hc : c ≤ views.length) (hd : d < views.length) (g) : Coins P (views ++ [g]) c d :=
  ⟨fun z r t => by rw [bang_snoc (by omega)]; exact h.weighed z r t, fun z r l hl t => by rw [bang_snoc (by omega)]; exact h.folded z r l hl t⟩
/-- A working party of a batch after s messages. -/
def Track (x : Member) : Prop := x.views.length = x.done + 1 ∧ AllTyped x.plan x.works ∧ ∃ s, (x.stage = .Ready ∧ s = x.done ∨ x.stage = .Sent ∧ s = x.done + 1) ∧
  x.sent.length = s + 1 ∧ Coins x.plan x.views s x.done ∧ (rounds x.plan ≤ s + 1 → Blinded x.plan x.mem)
def Locals (P : Plan) (wait : List (List ℕ)) : Prop := ∀ l ∈ wait, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op
/-- All wires that no reply has moved are there, and all coins were good. -/
structure Ripe (x : Member) : Prop where
  views : rounds x.plan ≤ x.views.length ∧ Coins x.plan x.views (rounds x.plan) (rounds x.plan - 1)
  points : ∀ w < x.plan.nodes.val.length, Left x.plan (rounds x.plan) w → (IsDrawn x.plan w → Early x.plan w ∨ DrawnFrom x.plan w .Blind) →
    (x.mem.points w).There
  shaped : Shaped x.plan x.mem ∧ Locals x.plan x.waiting
  link : ∀ y ∈ x.link, x.plan.link.isSome ∧ y.weights.length = x.plan.ties.val.length
def Held (x : Member) : Prop := (x.phase = .Dead → x.plan.run = false) ∧ (x.stage ≠ .Stopped → x.plan.run = false →
  (x.phase = .Joining → x.sent.length = 1 ∧ x.views.length = 1) ∧ (x.phase = .Working → Track x) ∧
  (x.phase = .Working ∨ x.phase = .Closed ∨ x.phase = .Dead → x.sent.getD (rounds x.plan) [] ≠ [] → Ripe x))
theorem held_stop (h : x.phase = .Dead → x.plan.run = false) : Held x.stop := ⟨h, fun t => absurd rfl t⟩
theorem held_ends {α : Type} {a : Member.Move α} (h : a.2.phase = .Dead → a.2.plan.run = false) (g : ∀ u, a.1 = .ok u → Held a.2) :
    Held (Member.ends a).2 := by
  obtain ⟨_ | u, x⟩ := a
  exacts [held_stop h, g u rfl]
/-- The one check of a batch commits in the round before the last, after all places. -/
theorem batch_tally (h : FirmOk P) (b : P.run = false) : (tallies P).length = 1 ∧ (tallies P)[0]!.commit.val + 1 = rounds P ∧ 2 ≤ rounds P ∧
    ∀ p < P.steps.val.length, (step P p).round.val + 1 < rounds P := by
  obtain ⟨c, e, -, -, r, s, -⟩ := (batch_of h b).tally
  have := (h.tallies.2 c (by simp [e])).rounds.1
  refine ⟨by simp [e], by simpa [e] using r, by omega, fun p hp => ?_⟩
  have := s _ (step_mem hp); omega
theorem late_link (h : FirmOk P) {l : Link} (hl : l ∈ P.link) : l.after.val + 4 < rounds P := by
  have b := in_batch h hl
  obtain ⟨e1, e2, -⟩ := batch_tally h b
  have T := tally_ok h (c := 0) (by omega)
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
  have := ((batch_of h b).flow.link l hl).1
  have := congrArg (·.val) ((T.tests t ht).weighed.2 b)
  have := (T.tests t ht).weighed.1
  omega
theorem Held.mem {m : Mem} {wait σ} (H : Held x) (g : Grows x.plan σ x.mem m) (w : Locals x.plan x.waiting → Locals x.plan wait) :
    Held { x with mem := m, waiting := wait } := ⟨H.1, fun n b =>
  let ⟨j, t, r⟩ := H.2 n b
  ⟨j, fun p => let ⟨a, b, s, c, d, e, f⟩ := t p; ⟨a, b, s, c, d, e, fun q w k => g.points w (f q w k)⟩, fun p s => let R := r p s
    ⟨R.views, fun w a b c => g.points w (R.points w a b c), ⟨g.shaped R.shaped.1, w R.shaped.2⟩, R.link⟩⟩⟩

theorem held_round (G : Good x) (H : Held x) (n : x.now = .Working) {out y} (e : x.round aes k = .ok (.ok out, y)) (G' : Good y) : Held y := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have same : y.plan = x.plan ∧ (y.phase = .Working ∨ y.phase = .Closed) := round_keeps G n e
  refine ⟨fun d => by rcases same.2 with p | p <;> simp [p] at d, fun _ b => ?_⟩
  rw [same.1] at b
  obtain ⟨lv, T, s, st, ls, co, bl⟩ := (H.2 ns b).2.1 ph
  obtain ⟨rd, hd, W, m, w, o, l, ls', t, rfl, g, T', bl'⟩ := round_ok G n b T e
  obtain rfl : s = x.done := (st.resolve_right fun c => nomatch rd.symm.trans c.1).2
  have h := G.1.1
  obtain ⟨e1, e2, e3, e4⟩ := batch_tally h b
  have co' : Coins x.plan x.views (x.done + 1) x.done := ⟨fun z r t => by
    by_cases c : (testAt x.plan z.1 z.2).weighed.val = x.done
    · rw [c]; exact W z r c
    · exact co.weighed z r (by omega), co.folded⟩
  have bl2 : rounds x.plan ≤ x.done + 1 + 1 → Blinded x.plan m := fun q => by
    by_cases c : rounds x.plan ≤ x.done + 1
    · exact fun w k => g.1 w (bl c w k)
    · refine bl' (Option.isSome_iff_ne_none.2 fun z => commit_none z (c := 0) (by omega) (by omega))
  refine ⟨by simp [ph], fun _ => ⟨lv, T', _, .inr ⟨rfl, rfl⟩, by simp [ls], co', bl2⟩, fun _ ne => ?_⟩
  have last : rounds x.plan = x.done + 1 := by
    by_contra c
    exact ne (List.getD_eq_default _ _ (by simp [ls]; omega))
  obtain ⟨-, A⟩ := ((G'.2 nofun).2.2 ph).2.2 rfl
  refine ⟨⟨by dsimp only; omega, by simpa [last] using co'⟩, fun u hu lf dr => ?_, ⟨A.mems.shaped, A.waits.1⟩, fun z hz => ?_⟩
  · have ro := (batch_of h b).ready.1 _ (node_eq hu ▸ List.getElem_mem hu)
    have lf' := lf.mono (show x.done ≤ rounds x.plan by omega)
    dsimp only at *
    rcases op_cases x.plan u with e | e | e | e
    · exact A.mems.points u hu lf' (.inl ⟨e, by dsimp only; omega⟩)
    · exact A.mems.points u hu lf' (.inr (.inl ⟨e, by dsimp only; omega⟩))
    · exact (dr e).elim (fun t => A.mems.points u hu lf' (.inr (.inr t))) (bl2 (by omega) u)
    · exact ((A.waits.2 u hu e lf').resolve_right fun c => by have := c.1; dsimp only at this; omega).1
  · have := A.links.there (by simp [show o = some z from hz])
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 this
    exact ⟨this, A.links.weights z hz l hl (by have := late_link h hl; dsimp only at *; omega)⟩
theorem held_send (G : Good x) (H : Held x) {a} (e : x.send aes k = .ok a) : Held a.2 := by
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e; exact H
  split at e
  · rename_i c
    cases halts_pure.1 e
    have ph := (now_eq c.1 nofun).2
    exact ⟨H.1, fun _ _ => by simp [ph]⟩
  split at e
  · rename_i c
    obtain ⟨ns, ph⟩ := now_eq c nofun
    obtain ⟨t, q⟩ := reveal_keeps x
    generalize x.reveal = r at e q
    obtain ⟨_ | out, y⟩ := r <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
    · exact held_stop H.1
    · exact ⟨H.1, fun _ b => ⟨fun _ => by simpa [Member.ends] using (H.2 ns b).1 ph, by simp [Member.ends, ph], by simp [Member.ends, ph]⟩⟩
  split at e
  · rename_i n
    cases q : x.round aes k with
    | error _ => rw [q] at e; cases e
    | ok z =>
      rw [q] at e
      cases e
      have F := (round_fine G n).2 z q
      obtain ⟨_ | out, y⟩ := z
      · exact held_stop fun d => by rcases (round_keeps G n q).2 with p | p <;> exact nomatch p.symm.trans d
      · exact held_round G H n q (F.2 _ rfl)
  · cases halts_pure.1 e; exact H
theorem held_taken (G : Good x) (H : Held x) (n : x.now = .Working) (b : x.plan.run = false) {reply a} (e : x.taken reply = .ok a)
    (go : a.1 = .ok () ∨ a.2.phase ≠ x.phase) : Held a.2 := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨-, tr, rp⟩ := H.2 ns b
  obtain ⟨lv, T, s, st, ls, co, bl⟩ := tr ph
  obtain ⟨sent, ok, -, g, o, t, p, f, l, more, -, ea, L, f3, w⟩ := taken_ok G n T e go
  obtain rfl : s = x.done + 1 := (st.resolve_left fun c => nomatch sent.symm.trans c.1).2
  have h := G.1.1
  obtain ⟨d, M, wa, -, D, -⟩ := ((G.2 ns).2.2 ph).2.2 sent
  have r := after_read h d ok M.shaped fun w => masks_there M wa h
  obtain ⟨e1, e2, e3, e4⟩ := batch_tally h b
  rw [ea]
  refine ⟨fun _ => b, fun _ _ => ⟨fun q => by rcases f3 with p | p | p <;> simp [p] at q, fun q => ⟨by simp [lv], (w q).1, _, .inl ⟨rfl, rfl⟩, ls,
    ⟨(co.snoc (by omega) (by omega) g).weighed, fun z rz j hj le => ?_⟩, fun q u k => r.points u ?_ (bl q u k)⟩, fun _ ne => ?_⟩⟩
  · by_cases c : (testAt x.plan z.1 z.2).weighed.val + (j + 1) ≤ x.done
    · exact (co.snoc (by omega) (by omega) g).folded z rz j hj c
    dsimp only at le hj ⊢
    have I := IsRing.test (P := x.plan) rz h
    have := I.weighed.1
    have := (test_facts I).2.1
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 ((D.keys z).2 ⟨rz, by omega, by omega⟩)
    subst eu
    rw [show (testAt x.plan (key u).1 (key u).2).weighed.val + (j + 1) = x.done + 1 by omega]
    exact (w q).2 u hu (by simp only [key] at *; omega)
  · rintro ⟨p, hp, -, a, ha, rfl⟩
    obtain ⟨G, i, e, u⟩ := k
    rcases ((flows h).wires p hp a ha).2.2.2.2 with t | t
    · simp only [Early, b, Bool.false_eq_true, if_false] at t
      rcases t with ⟨G', i', e', u'⟩ | ⟨G', i', e', u'⟩ <;> rcases e with e | e <;> rcases e' with e' | e' <;> rw [e] at e' <;> cases e' <;>
        rw [u] at u' <;> cases u'
    · rcases e with e | e <;> simp [e, Local] at t
  · have R := rp (.inl ph) ne
    refine ⟨⟨by have := R.views.1; simp; omega, R.views.2.snoc R.views.1 (by have := R.views.1; omega) g⟩, fun u hu lf dr => r.points u ?_ (R.points u hu lf dr),
      ⟨r.shaped, R.shaped.2⟩, fun z hz => ?_⟩
    · rintro ⟨p, hp, e, a, ha, q⟩
      have := e4 p hp
      have last : rounds x.plan < x.sent.length := by by_contra c; exact ne (List.getD_eq_default _ _ (by dsimp only; omega))
      omega
    · have := L.there (by simp [show o = some z from hz])
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 this
      have last : rounds x.plan < x.sent.length := by by_contra c; exact ne (List.getD_eq_default _ _ (by dsimp only; omega))
      exact ⟨this, L.weights z hz l hl (by have := late_link h hl; omega)⟩
theorem held_take (G : Good x) (H : Held x) {reply a} (e : x.take aes k reply = .ok a) : Held a.2 := by
  unfold Member.take at e
  split at e
  swap
  · cases halts_pure.1 e; exact H
  rename_i c
  obtain ⟨z, q, rfl⟩ : ∃ z, (if x.now = .Joining then x.joining aes k reply else x.taken reply) = .ok z ∧
      a = if z.2.phase = x.phase then Member.ends z else z := by
    generalize (if x.now = .Joining then x.joining aes k reply else x.taken reply) = r at e
    cases r <;> cases e; exact ⟨_, rfl, rfl⟩
  suffices (z.2.phase ≠ .Dead) ∧ (z.1 = .ok () ∨ z.2.phase ≠ x.phase → Held z.2) by
    split
    exacts [held_ends (fun d => absurd d this.1) fun u e => this.2 (.inl e), this.2 (.inr ‹_›)]
  split at q
  · rename_i n
    obtain ⟨ns, ph⟩ := now_eq n nofun
    obtain ⟨-, b, d, -, -, wo, -⟩ := (G.2 ns).1 ph
    obtain ⟨l1, l2⟩ := (H.2 ns b).1 ph
    unfold Member.joining at q
    split at q
    · obtain ⟨t, e'⟩ := takeRoot_keeps x reply
      cases halts_pure.1 q
      rw [e']
      exact ⟨by simp [ph], fun _ => ⟨H.1, fun _ _ => by simp [ph, l1, l2]⟩⟩
    split at q
    · cases halts_pure.1 (need_bind.1 q).2
      have := (batch_tally G.1.1 b).2.2.1
      exact ⟨nofun, fun _ => ⟨nofun, fun _ _ => ⟨nofun, fun _ => ⟨by simp [l2, d], by simp [wo, AllTyped], 0, .inl ⟨rfl, d.symm⟩, l1,
        ⟨fun _ _ t => by omega, fun _ _ _ _ t => by dsimp only at t; omega⟩, fun t => by dsimp only at t; omega⟩,
        fun _ ne => absurd (List.getD_eq_default _ _ (by dsimp only; omega)) ne⟩⟩⟩
    · cases halts_pure.1 q
      exact ⟨nofun, fun _ => ⟨nofun, fun _ _ => by simp⟩⟩
  · have n := c.2.resolve_left ‹_›
    obtain ⟨p1, p2⟩ := taken_phase n q
    refine ⟨p2, fun go => ?_⟩
    cases b : x.plan.run
    · exact held_taken G H n b q go
    · exact ⟨fun d => absurd d p2, fun _ t => by rw [p1, b] at t; cases t⟩
theorem gift_grows (h : FirmOk x.plan) {y} (g : Gift x.toParty y) : ∃ m, x.on y = { x with mem := m } ∧ Grows x.plan x.done x.mem m := by
  cases g with
  | give w ring c d v h i t _ => exact ⟨_, rfl, grows_points (h.1.2.1 ▸ shape_of_isVec i t) fun _ => h.2.2.2⟩
  | «show» p c d v h i t => exact ⟨_, rfl, grows_publics t fun _ => isK_of_isVec i t⟩
  | picks p l h => exact ⟨_, rfl, grows_publics nofun fun r => nomatch h.2.1.2.symm.trans r⟩
  | enter w ring c d v h i t => exact ⟨_, rfl, grows_values t fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t⟩
  | hand p ring c d v h i t => exact ⟨_, rfl, grows_handed t⟩
  | factors i l m => exact (no_factors h m).elim
theorem held_settle (G : Good x) (H : Held x) : Held x.settle.2 := by
  unfold Member.settle
  split
  swap
  · exact held_stop H.1
  rename_i s
  have key (a : Shaped x.plan x.mem) (b : Locals x.plan x.waiting) : Grows x.plan 0 x.mem x.form.mem ∧ Locals x.plan x.form.waiting := by
    have hl : ∀ w ∈ x.waiting[x.done]!, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op := fun w h => b _ (bang_sub h).2 w h
    obtain ⟨g, h1, -⟩ := form_pass (me := x.me) (σ := 0) G.1.1.toFramed _ hl x.mem [] a
    refine ⟨g, fun l hm w hw => ?_⟩
    rcases List.mem_or_eq_of_mem_set hm with c | rfl
    exacts [b l c w hw, hl w ((h1 w hw).resolve_left (by simp))]
  refine ⟨H.1, fun n b => ?_⟩
  obtain ⟨j, t, r⟩ := H.2 n b
  refine ⟨j, fun p => ?_, fun p q => ?_⟩
  · have A := ((G.2 n).2.2 p).2.1 s
    obtain ⟨a, b, s, c, d, e, f⟩ := t p
    exact ⟨a, b, s, c, d, e, fun q w k => (key A.mems.shaped A.waits.1).1.points w (f q w k)⟩
  · have R := r p q
    obtain ⟨g, l⟩ := key R.shaped.1 R.shaped.2
    exact ⟨R.views, fun w a b c => g.points w (R.points w a b c), ⟨g.shaped R.shaped.1, l⟩, R.link⟩
theorem reached_held (h : Member.Reached aes x) : Held x := by
  induction h with
  | start k c s q held P coins x out _ h _ _ e =>
    unfold Member.start at e
    split at e <;> cases e
    exact ⟨nofun, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, nofun, by simp [Member.commit, Member.fresh]⟩⟩
  | «open» k id coins names P x _ h e =>
    unfold Member.open Online.start at e
    split at e
    swap
    · cases e
    rename_i c
    dsimp only at e
    generalize hz : Online.room _ P = z at e
    obtain ⟨m, q⟩ := masks_keeps (aes := aes) (k := k) z 0
    have : z.plan = P := hz ▸ rfl
    generalize Online.masks aes k z 0 = a at e q
    obtain ⟨_ | _, y⟩ := a <;> cases e
    dsimp only at q
    exact ⟨nofun, fun _ b => by simp [Member.fresh, q, this, c.2.1] at b⟩
  | grow x k P r _ h ih =>
    unfold Member.grow
    split
    swap
    · exact ih
    have ph := (now_eq ‹x.now = .Working› nofun).2
    refine held_ends (by simp [ph]) fun u e => ⟨by simp [ph], fun _ b => ?_⟩
    unfold Online.grow at e b
    split at e
    swap
    · cases e
    rename_i c
    rw [if_pos c] at b
    obtain ⟨m, q⟩ := masks_keeps (aes := aes) (k := k) (x.toOnline.room P) x.plan.regions.val.length
    generalize Online.masks aes k _ _ = a at e b q
    obtain ⟨_ | _, y⟩ := a
    · cases e
    · dsimp only at q; subst q
      exact nomatch c.2.2.runs.1.symm.trans b
  | take x k reply a r _ e ih => exact held_take (reached_good r) ih e
  | send x k a r _ e ih => exact held_send (reached_good r) ih e
  | finish x reply a r e ih =>
    unfold Member.finish at e
    dsimp only at e
    iterate 2
      split at e
      · cases halts_pure.1 e; exact ih
    replace e := (need_bind.1 e).2
    split at e <;> cases halts_pure.1 e
    exacts [⟨nofun, fun _ _ => by simp⟩, ih]
  | settle x r ih => exact held_settle (reached_good r) ih
  | stop x _ ih => exact held_stop ih.1
  | close x _ ih =>
    unfold Member.close
    split
    swap
    · exact ih
    have ph := (now_eq ‹x.now = .Working› nofun).2
    exact ⟨nofun, fun n b => ⟨nofun, nofun, fun _ s => let R := (ih.2 n b).2.2 (.inl ph) s; ⟨R.views, R.points, R.shaped, R.link⟩⟩⟩
  | openBatch x _ ih =>
    unfold Member.openBatch
    split
    swap
    · exact ih
    rename_i c
    refine ⟨fun _ => c.1, fun n b => ⟨nofun, nofun, fun _ s => ?_⟩⟩
    have R := (ih.2 n b).2.2 (c.2.elim (fun t => .inl (now_eq (p := .Working) t nofun).2) fun t => .inr (.inl (now_eq (p := .Closed) t nofun).2)) s
    exact ⟨R.views, R.points, ⟨⟨R.shaped.1.points, fun _ _ t => absurd rfl t, R.shaped.1.publics⟩, R.shaped.2⟩, R.link⟩
  | gift x y r g ih => obtain ⟨m, e, g⟩ := gift_grows (reached_good r).1.1 g; rw [e]; exact ih.mem g id
  | pour x t j Q s u r S A ih =>
    unfold Member.pour
    split
    swap
    · exact held_stop ih.1
    rename_i c
    exact held_ends ih.1 fun _ _ => ⟨ih.1, fun _ b => absurd c.2.1 (batch_of (reached_good r).1.1 b).alone.1⟩

end Refine.SeedEngineFirm.Proof.Bridge
