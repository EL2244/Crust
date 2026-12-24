import Refine.SeedEngineFirm.Proof.HonestSearch.Settled
/-! # A batch keeps the weights of its first coin -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys} {m m' : Mem} {rid : Bytes} {o o' : Option Linked} {d : ℕ}

/-- The state of the link is there, and after the first coin it holds the weights that this coin gives. -/
def Drew (P : Plan) (rid : Bytes) (m : Mem) (o : Option Linked) (d : ℕ) : Prop := ∀ l ∈ P.link, ∃ y ∈ o, l.after.val + 1 ≤ d →
  (linkWeigh P rid ⟨[], [], none⟩ m).map (·.weights) = some y.weights
def Weighted (x : Member) : Prop := Live x → x.phase ≠ .Joining → Drew x.plan x.rid x.mem x.link x.done
theorem weigh_any (a b : Linked) : (linkWeigh P rid a m).map (·.weights) = (linkWeigh P rid b m).map (·.weights) := by
  simp only [linkWeigh, Option.map_bind, Option.map_map, comp_def]
theorem weigh_reply (a : Linked) (e : replyAt P m' (coinPlace P 0) = replyAt P m (coinPlace P 0)) : linkWeigh P rid a m' = linkWeigh P rid a m := by
  simp only [linkWeigh, weightTape, coinTape, e]
theorem Drew.keep (h : Drew P rid m o d) (e : ∀ l ∈ P.link, l.after.val + 1 ≤ d → replyAt P m' (coinPlace P 0) = replyAt P m (coinPlace P 0))
    (w : o'.map (·.weights) = o.map (·.weights)) : Drew P rid m' o' d := fun l hl => by
  obtain ⟨y, hy, g⟩ := h l hl
  rw [Option.mem_def.1 hy] at w
  obtain ⟨z, hz, ez⟩ := Option.map_eq_some_iff.1 w
  exact ⟨z, hz, fun t => by rw [weigh_reply _ (e l hl t), g t, ez]⟩
theorem Drew.same (h : Drew P rid m o d) (e : m'.publics = m.publics) (w : o'.map (·.weights) = o.map (·.weights)) : Drew P rid m' o' d :=
  h.keep (fun _ _ _ => by simp only [replyAt, e]) w
/-- A change of a given vector leaves the coin. -/
theorem Drew.given (h : Drew P rid m o d) (F : FirmOk P) {p v} (g : (shown P p).given = true) :
    Drew P rid { m with publics := update m.publics p v } o d := h.keep (fun l hl _ => by
  unfold replyAt
  cases e : (step P (coinPlace P 0)).public with
  | none => rfl
  | some u =>
    refine update_of_ne (fun t => ?_) ..
    have := (F.fresh _ ((link_ok F hl).link.2 0 (by omega)).1 u e).1
    rw [t, g] at this; cases this) rfl

theorem step_weights {y : Party} {a} (e : y.linkStep = .ok a) : a.2.link.map (·.weights) = y.link.map (·.weights) := by
  unfold Party.linkStep at e
  split at e
  · cases e; rfl
  rename_i z ez
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2; split <;> rfl
  split at e
  · obtain ⟨b, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    obtain rfl := halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    rw [ez]; rfl
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2; rw [ez]; rfl
  · cases e; rfl
theorem engine_coin {y z : Party} (C : Core y) (e : y.prepare = .ok (.ok (), z)) : z.link.map (·.weights) = y.link.map (·.weights) := by
  obtain ⟨-, p, -, cl, co⟩ := C
  unfold Party.prepare at e
  split at e
  · cases halts_pure.1 e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_pos (by exact p)] at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  have l := step_weights e1
  split at e
  · next n => cases halts_pure.1 e; exact absurd rfl n
  split at e
  · cases halts_pure.1 e
  refine Eq.trans ?_ l
  split at e <;> obtain ⟨u, e2, e⟩ := halts_bind.1 e <;> cases halts_pure.1 (need_bind.1 e).2
  · unfold Party.weighRows at e2
    split at e2
    · cases halts_pure.1 e2; rfl
    · obtain ⟨b, -, e2⟩ := draws_bind.1 (need_bind.1 e2).2
      cases halts_pure.1 e2; rfl
  · cases halts_pure.1 e2; rfl
theorem round_weights (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (T : AllTyped x.plan x.works) {out}
    (e : x.round aes k = .ok (.ok out, y)) : y.link.map (·.weights) = x.link.map (·.weights) := by
  obtain ⟨s, -⟩ := round_ok G n b T e
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have A := ((G.2 ns).2.2 ph).2.1 s
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_neg (by simp [s])] at e
  obtain ⟨⟨r, z⟩, e1, e⟩ := halts_bind.1 e
  cases r with
  | error _ => cases halts_pure.1 e
  | ok u =>
  have w : z.link.map (·.weights) = x.link.map (·.weights) := by
    unfold Member.prepare at e1
    obtain ⟨⟨r, y⟩, e0, e1⟩ := halts_bind.1 e1
    dsimp only at e1
    split at e1
    · rename_i n; cases halts_pure.1 e1; exact absurd rfl n
    rename_i n
    obtain rfl := not_not.1 n
    have := engine_coin G.1 e0
    obtain ⟨m, w, o, st, rfl, -⟩ := (engine_fine G.1 fun _ => ⟨A.mems, A.waits, A.links⟩).2 _ e0
    obtain ⟨y, e2, e1⟩ := halts_bind.1 e1
    obtain ⟨⟨l, rfl, -⟩, -⟩ := weighs_ok (x := { x with mem := m, waiting := w, link := o, stage := st }) T e2
    obtain ⟨m', -, e1⟩ := halts_bind.1 e1
    cases halts_pure.1 e1
    exact this
  obtain ⟨m, w', o, st, l, rfl, -⟩ := prepare_ok G.1 A T e1
  obtain ⟨⟨r, z⟩, e2, e⟩ := halts_bind.1 e
  obtain ⟨m2, ls, rfl, -⟩ := vectors_ok e2
  cases r with
  | error _ => cases halts_pure.1 e
  | ok v =>
  obtain ⟨⟨r, z⟩, e3, e⟩ := halts_bind.1 e
  obtain ⟨m3, l3, t, rfl, -⟩ := tail_ok e3
  cases r with
  | error _ => cases halts_pure.1 e
  | ok rest =>
  have e := halts_pure.1 e
  rw [if_neg fun c => (batch_of G.1.1 b).alone.1 c.2] at e
  cases e
  exact w
theorem reply_publics {p} (e : Vec) (m : Mem) : (shows P p e m).publics = put (step P p).public e m.publics := by
  simp only [shows]
  congr 1
  exact List.foldlRecOn (motive := fun a : Mem => a.publics = m.publics) _ _ rfl fun c hc a ha => hc
/-- The replies of a round leave those of earlier rounds. -/
theorem after_reply (h : FirmOk x.plan) (hd : x.done < rounds x.plan) (reply) {p} (hp : p < x.plan.steps.val.length)
    (r : (step x.plan p).round.val ≤ x.done) : replyAt x.plan (x.afterPlaces reply) p = replyAt x.plan x.mem p := by
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  unfold replyAt
  cases e : (step x.plan p).public with
  | none => rfl
  | some u =>
    refine List.foldlRecOn (motive := fun a : Mem => a.publics u.val = x.mem.publics u.val) _ _ rfl fun a ha i hi => ?_
    obtain ⟨lt, ri⟩ := mem.1 (bang_mem (List.mem_range.1 ((List.takeWhile_sublist _).subset hi)))
    generalize (places x.plan (x.done + 1))[i]! = q at lt ri
    rw [reply_publics, ← ha]
    cases c : (step x.plan q).public with
    | none => rfl
    | some w =>
      refine update_of_ne (fun t => ?_) ..
      have := (h.fresh p hp u e).2 _ lt (by rw [UScalar.eq_of_val_eq t]; exact c)
      rw [this] at ri; omega
theorem taken_link {reply a} (e : x.taken reply = .ok a) (s : x.stage = .Sent) (len : reply.length = repliedFirm x.plan (x.done + 1) x.me)
    (ok : ¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) : ∃ g,
      Party.weigh { x.toParty with mem := x.afterPlaces reply, g := g, done := x.done + 1, stage := .Ready } = .ok a.2.link := by
  unfold Member.taken at e
  dsimp only at e
  rw [if_neg (not_not.2 s), if_neg (not_not.2 len), if_neg ok] at e
  generalize digest _ _ = g at e
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  obtain ⟨o, e1, e⟩ := halts_bind.1 e
  generalize hy : Member.takeTail _ _ _ = z at e
  obtain ⟨t, p, f, ez, -⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
  refine ⟨g, e1.trans (congrArg _ ?_)⟩
  split at e
  · cases halts_pure.1 e; rw [ez]
  · obtain ⟨r, -, e⟩ := halts_bind.1 e
    cases halts_pure.1 e; dsimp only; rw [ez]

theorem weighted_send (G : Good x) (H : Held x) (S : Weighted x) {a} (e : x.send aes k = .ok a) : Weighted a.2 := fun L => by
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e; exact S L
  split at e
  · next c => cases halts_pure.1 e; exact S ⟨(now_eq (p := .Locked) c.1 nofun).1, L.2⟩
  split at e
  · rename_i c
    obtain ⟨ns, ph⟩ := now_eq c nofun
    obtain ⟨t, q⟩ := reveal_keeps x
    generalize x.reveal = r at e q
    obtain ⟨_ | out, y⟩ := r <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
    exacts [absurd rfl L.1, S ⟨ns, L.2⟩]
  split at e
  swap
  · cases halts_pure.1 e; exact S L
  rename_i n
  obtain ⟨ns, ph⟩ := now_eq n nofun
  cases q : x.round aes k <;> rw [q] at e <;> cases e
  rename_i z
  obtain ⟨⟨out, eo⟩, e'⟩ := live_ends L
  obtain ⟨_, y⟩ := z
  cases eo
  rw [e'] at L ⊢
  have b : x.plan.run = false := (round_keeps G n q).1 ▸ L.2.1
  have T := ((H.2 ns b).2.1 ph).2.1
  have w := round_weights G n b T q
  obtain ⟨-, -, -, m, w', o, l, ls, t, rfl, g, -⟩ := round_ok G n b T q
  exact fun _ => (S ⟨ns, b, .inr (.inl ph)⟩ (by simp [ph])).same g.2 w
theorem weighted_take (G : Good x) (H : Held x) (S : Weighted x) {reply a} (e : x.take aes k reply = .ok a) : Weighted a.2 := fun L => by
  unfold Member.take at e
  split at e
  swap
  · cases halts_pure.1 e; exact S L
  rename_i c
  obtain ⟨z, q, rfl⟩ : ∃ z, (if x.now = .Joining then x.joining aes k reply else x.taken reply) = .ok z ∧
      a = if z.2.phase = x.phase then Member.ends z else z := by
    generalize (if x.now = .Joining then x.joining aes k reply else x.taken reply) = r at e
    cases r <;> cases e; exact ⟨_, rfl, rfl⟩
  obtain ⟨go, L, e'⟩ : (z.1 = .ok () ∨ z.2.phase ≠ x.phase) ∧ Live z.2 ∧ (if z.2.phase = x.phase then Member.ends z else z).2 = z.2 := by
    split at L
    · obtain ⟨⟨_, u⟩, e'⟩ := live_ends L; exact ⟨.inl u, e' ▸ L, by rw [if_pos ‹_›, e']⟩
    · exact ⟨.inr ‹_›, L, by rw [if_neg ‹_›]⟩
  rw [e']
  split at q
  · rename_i n
    obtain ⟨ns, ph⟩ := now_eq n nofun
    obtain ⟨-, b, d, -⟩ := (G.2 ns).1 ph
    unfold Member.joining at q
    split at q
    · obtain ⟨t, e2⟩ := takeRoot_keeps x reply
      cases halts_pure.1 q
      rw [e2]; exact fun n => absurd ph n
    split at q
    · cases halts_pure.1 (need_bind.1 q).2
      exact fun _ l hl => ⟨.start x.plan, by simp [show x.plan.link = some l from hl], fun t => by dsimp only at t; omega⟩
    · cases halts_pure.1 q
      simp [Live] at L
  · have n := c.2.resolve_left ‹_›
    obtain ⟨ns, ph⟩ := now_eq n nofun
    have b : x.plan.run = false := (taken_phase n q).1 ▸ L.2.1
    have h := G.1.1
    obtain ⟨sent, ok, len, g, o, t, p, f, l, more, -, ea, -⟩ := taken_ok G n ((H.2 ns b).2.1 ph).2.1 q go
    obtain ⟨g', ew⟩ := taken_link q sent len ok
    have hd := (((G.2 ns).2.2 ph).2.2 sent).1
    rw [ea] at ew ⊢
    refine fun _ c hc => ?_
    obtain ⟨y, hy, dy⟩ := S ⟨ns, b, .inr (.inl ph)⟩ (by simp [ph]) c hc
    simp only [Party.weigh, Option.mem_def.1 hy] at ew
    split at ew
    · cases e2 : linkWeigh x.plan x.rid y (x.afterPlaces reply) with
      | none => simp [e2, draws, need_bind, Functor.map, Except.map] at ew
      | some u =>
        have := (need_bind.1 ew).2
        rw [e2] at this
        cases this
        exact ⟨u, rfl, fun _ => (weigh_any _ y).trans (by rw [e2]; rfl)⟩
    next no =>
    cases halts_pure.1 ew
    refine ⟨y, rfl, fun le => ?_⟩
    have le : c.after.val + 1 ≤ x.done := by
      by_contra t; exact no ⟨c, hc, by dsimp only at le ⊢; omega⟩
    rw [← dy le]
    exact congrArg _ (weigh_reply _ (after_reply h hd reply ((link_ok h hc).link.2 0 (by omega)).1
      (((batch_of h b).flow.link c hc).2.1.trans_le le)))
theorem reached_weighted (h : Member.Reached aes x) : Weighted x := by
  induction h with
  | start k c s q held P coins x out _ h _ _ e =>
    unfold Member.start at e
    split at e <;> cases e
    exact fun _ n => absurd rfl n
  | «open» k id coins names P x a h e => exact fun L => absurd L.2.1 (by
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
      simp [Member.fresh, q, this, c.2.1])
  | grow x k P r _ h ih =>
    unfold Member.grow
    split
    swap
    · exact ih
    intro L
    obtain ⟨⟨u, e⟩, e'⟩ := live_ends L
    have b := (e' ▸ L).2.1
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
  | take x k reply a r _ e ih => exact weighted_take (reached_good r) (reached_held r) ih e
  | send x k a r _ e ih => exact weighted_send (reached_good r) (reached_held r) ih e
  | finish x reply a r e ih =>
    unfold Member.finish at e
    dsimp only at e
    iterate 2
      split at e
      · cases halts_pure.1 e; exact ih
    replace e := (need_bind.1 e).2
    split at e <;> cases halts_pure.1 e
    exacts [fun L => by simp [Live] at L, ih]
  | settle x r ih =>
    intro L
    unfold Member.settle at L ⊢
    obtain ⟨-, e⟩ := live_ends L
    rw [e] at L ⊢
    split at L
    swap
    · rename_i n; rw [if_neg n]; exact ih L
    rw [if_pos ‹_›]
    exact fun n => (ih L n).same (form_writes x.toParty).1.2 rfl
  | stop x _ ih => exact fun L => absurd rfl L.1
  | close x _ ih =>
    unfold Member.close
    split
    · have ph := (now_eq (p := .Working) ‹_› nofun).2
      exact fun L _ => ih ⟨L.1, L.2.1, .inr (.inl ph)⟩ (by simp [ph])
    · exact ih
  | openBatch x _ ih =>
    unfold Member.openBatch
    split
    swap
    · exact ih
    rename_i c
    have ph : x.phase = .Working ∨ x.phase = .Closed := c.2.imp (fun t => (now_eq (p := .Working) t nofun).2) fun t => (now_eq (p := .Closed) t nofun).2
    exact fun L _ => (ih ⟨L.1, L.2.1, .inr (ph.imp_right .inl)⟩ (by rcases ph with p | p <;> simp [p])).same rfl rfl
  | gift x y r g ih =>
    have F := (reached_good r).1.1
    cases g with
    | «show» p c d v h => exact fun L n => (ih L n).given F h.2.1
    | picks p l h => exact fun L n => (ih L n).given F h.2.1.1
    | factors i l m => exact (no_factors F m).elim
    | _ => exact fun L n => (ih L n).same rfl rfl
  | pour x t j Q s u r S A ih =>
    unfold Member.pour
    split
    swap
    · exact fun L => absurd rfl L.1
    rename_i c
    exact fun L => absurd c.2.1 (batch_of (reached_good r).1.1 ((live_ends L).2 ▸ L).2.1).alone.1

end Refine.SeedEngineFirm.Proof.Bridge
