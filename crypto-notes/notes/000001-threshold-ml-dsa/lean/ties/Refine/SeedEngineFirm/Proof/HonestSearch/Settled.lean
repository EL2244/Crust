import Refine.SeedEngineFirm.Proof.HonestSearch.Course
/-! # A batch keeps its crew, and moved masks stay empty -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys}
variable {m m' : Mem}

/-- A batch that may still be searched. -/
def Live (x : Member) : Prop := x.stage ≠ .Stopped ∧ x.plan.run = false ∧
  (x.phase = .Joining ∨ x.phase = .Working ∨ x.phase = .Closed ∨ x.phase = .Dead)
def Queued (P : Plan) (wait : List (List ℕ)) : Prop := ∀ r : ℕ, ∀ w ∈ wait[r]!, (node P w).ready.val = r ∧ Local (node P w).op
def Moved (P : Plan) (d : ℕ) (m : Mem) : Prop := ∀ p < P.steps.val.length, (step P p).round.val ≤ d → ∀ a ∈ moves (step P p), m.points a.1.val = .none
def Settled (x : Member) : Prop := Live x → x.crew.isSome ∧ Queued x.plan x.waiting ∧ Moved x.plan x.done x.mem
theorem late_given (h : FirmOk P) {i r w} (t : AtLink P i r) (l : Late P w) : (node P w).op = .Given := by
  obtain ⟨L, hL, -⟩ := t
  obtain ⟨d, hd, e⟩ := l
  have D := ((link_ok h hL).dealers d hd).rows
  rcases e with rfl | rfl | rfl | rfl
  exacts [D.1.2, D.2.1.2, D.2.2.1.2, D.2.2.2.2]
theorem Moved.writes {d A} (h : Moved P d m) (w : Writes A m m')
    (n : ∀ p < P.steps.val.length, (step P p).round.val ≤ d → ∀ a ∈ moves (step P p), ¬ A a.1.val) : Moved P d m' :=
  fun p hp r a ha => (w.1 _ (n p hp r a ha)).trans (h p hp r a ha)
theorem not_fresh {y : Party} (h : FirmOk y.plan) (q : Queued y.plan y.waiting) {p} (hp : p < y.plan.steps.val.length)
    (r : (step y.plan p).round.val ≤ y.done) {a} (ha : a ∈ moves (step y.plan p)) : ¬ Fresh y a.1.val := by
  rintro (t | t)
  · obtain ⟨e, l⟩ := q _ _ t
    rcases ((flows h).wires p hp a ha).2.2.2.2 with c | c
    · obtain ⟨G, i, e | e⟩ := c.drawn <;> simp [e, Local] at l
    · omega
  · exact ((flows h).mask_op hp ha).2 (late_given h t.1 t.2)
theorem shows_none (b : P.run = false) (F : Flows P) {p} (hp : p < P.steps.val.length) (e : Vec) (m : Mem) {w} (n : (node P w).op ≠ .Shown)
    (h : m.points w = .none ∨ ∃ a ∈ moves (step P p), a.1.val = w) : (shows P p e m).points w = .none := by
  have out : ∀ a ∈ moves (step P p), w ≠ a.2.val := fun a ha c => n (c ▸ (F.wires p hp a ha).2.2.1)
  simp only [shows, b, Bool.false_eq_true, if_false]
  change (List.foldl _ m (moves (step P p))).points w = _
  generalize moves (step P p) = l at h out
  induction l generalizing m with
  | nil => simpa using h
  | cons a l ih =>
    refine ih _ ?_ fun c hc => out c (.tail _ hc)
    by_cases c : a.1.val = w
    · exact .inl (by subst c; simp [update_of_ne (out a (.head _))])
    · refine h.imp (fun t => ?_) fun ⟨u, hu, e⟩ => ⟨u, (List.mem_cons.1 hu).resolve_left fun t => c (t ▸ e), e⟩
      simpa [update_of_ne (out a (.head _)), update_of_ne (Ne.symm c)] using t
theorem moved_after (h : FirmOk x.plan) (b : x.plan.run = false) (hd : x.done < rounds x.plan) {reply}
    (ok : ¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) (M : Moved x.plan x.done x.mem) :
    Moved x.plan (x.done + 1) (x.afterPlaces reply) := fun p hp r a ha => by
  have F := flows h
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  rw [Member.afterPlaces, List.takeWhile_eq_self_iff.2 fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, List.mem_range.1 hi, c⟩]
  have start : x.mem.points a.1.val = .none ∨ ∃ i ∈ List.range (places x.plan (x.done + 1)).length, (places x.plan (x.done + 1))[i]! = p := by
    by_cases c : (step x.plan p).round.val ≤ x.done
    · exact .inl (M p hp c a ha)
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem.2 ⟨hp, by omega⟩)
      exact .inr ⟨i, List.mem_range.2 hi, (bang hi).trans e⟩
  have lt : ∀ i ∈ List.range (places x.plan (x.done + 1)).length, (places x.plan (x.done + 1))[i]! < x.plan.steps.val.length :=
    fun i hi => (mem.1 (bang_mem (List.mem_range.1 hi))).1
  generalize List.range _ = l at start lt
  generalize x.mem = m at start
  induction l generalizing m with
  | nil => simpa using start
  | cons i l ih =>
    refine ih (fun j hj => lt j (.tail _ hj)) _ ?_
    have one := @shows_none _ b F _ (lt i (.head _)) ((x.openedAt reply i).getD default).1 m _ (F.mask_op hp ha).1
    rcases start with t | ⟨j, hj, e⟩
    · exact .inl (one (.inl t))
    · rcases List.mem_cons.1 hj with rfl | hj
      exacts [.inl (one (.inr ⟨a, e ▸ ha, rfl⟩)), .inr ⟨j, hj, e⟩]
theorem live_ends {α : Type} {a : Member.Move α} (h : Live (Member.ends a).2) : (∃ u, a.1 = .ok u) ∧ (Member.ends a).2 = a.2 := by
  obtain ⟨_ | u, x⟩ := a
  exacts [absurd rfl h.1, ⟨⟨u, rfl⟩, rfl⟩]
theorem early_moved (h : FirmOk P) (m : Mem) : Moved P 0 m := fun p hp r => absurd (round_in (h.steps p hp)).1 (by omega)

theorem settled_send (G : Good x) (H : Held x) (S : Settled x) {a} (e : x.send aes k = .ok a) : Settled a.2 := fun L => by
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
  obtain ⟨w1, w2⟩ := round_writes G n b T q
  obtain ⟨-, -, -, m, w, o, l, ls, t, rfl, -⟩ := round_ok G n b T q
  obtain ⟨s1, s2, s3⟩ := S ⟨ns, b, .inr (.inl ph)⟩
  refine ⟨s1, fun r u hu => s2 r u (w2 r u hu), s3.writes w1 fun p hp r a ha t => t.elim (not_fresh G.1.1 s2 hp r ha) fun t => ?_⟩
  exact absurd (blind_left G.1.1 b t.2 _ p hp a ha rfl) (lt_irrefl _)
theorem settled_take (G : Good x) (H : Held x) (S : Settled x) {reply a} (e : x.take aes k reply = .ok a) : Settled a.2 := fun L => by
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
    obtain ⟨s1, s2, s3⟩ := S ⟨ns, b, .inl ph⟩
    unfold Member.joining at q
    split at q
    · obtain ⟨t, e2⟩ := takeRoot_keeps x reply
      cases halts_pure.1 q
      rw [e2]; exact ⟨s1, s2, s3⟩
    split at q
    · cases halts_pure.1 (need_bind.1 q).2
      exact ⟨s1, s2, d ▸ early_moved G.1.1 _⟩
    · cases halts_pure.1 q
      simp [Live] at L
  · have n := c.2.resolve_left ‹_›
    obtain ⟨ns, ph⟩ := now_eq n nofun
    have b : x.plan.run = false := (taken_phase n q).1 ▸ L.2.1
    obtain ⟨sent, ok, -, g, o, t, p, f, l, more, -, ea, -⟩ := taken_ok G n ((H.2 ns b).2.1 ph).2.1 q go
    obtain ⟨s1, s2, s3⟩ := S ⟨ns, b, .inr (.inl ph)⟩
    rw [ea]
    exact ⟨s1, s2, moved_after G.1.1 b (((G.2 ns).2.2 ph).2.2 sent).1 ok s3⟩
theorem settled_settle (G : Good x) (S : Settled x) : Settled x.settle.2 := fun L => by
  unfold Member.settle at L ⊢
  obtain ⟨-, e⟩ := live_ends L
  rw [e] at L ⊢
  split at L
  swap
  · rename_i n; rw [if_neg n]; exact S L
  rename_i s
  rw [if_pos s]
  obtain ⟨s1, s2, s3⟩ := S L
  obtain ⟨w1, w2⟩ := form_writes x.toParty
  exact ⟨s1, fun r u hu => s2 r u (w2 r u hu), s3.writes w1 fun p hp r a ha t => not_fresh G.1.1 s2 hp r ha (.inl t)⟩
theorem settled_gift (G : Good x) (S : Settled x) {y} (g : Gift x.toParty y) : Settled (x.on y) := by
  cases g with
  | give w ring c d v h i t _ =>
    exact fun L => let ⟨s1, s2, s3⟩ := S L; ⟨s1, s2, fun p hp r a ha =>
      (update_of_ne (fun e : a.1.val = w => ((flows G.1.1).mask_op hp ha).2 (e ▸ h.2.1)) ..).trans (s3 p hp r a ha)⟩
  | factors i l m => exact (no_factors G.1.1 m).elim
  | _ => exact S
theorem settled_start {c s q held coins out} (h : FirmOk P) (e : Member.start aes k c s q held P coins = .ok (x, out)) : Settled x := by
  unfold Member.start at e
  split at e <;> cases e
  refine fun _ => ⟨rfl, fun r w hw => ?_, early_moved h _⟩
  obtain ⟨lt, m⟩ := bang_sub hw
  simp only [Member.commit, Member.fresh, List.length_map, List.length_range] at lt hw
  rw [bang (by simpa using lt), List.getElem_map, List.getElem_range] at hw
  exact of_decide_eq_true (List.mem_filter.1 hw).2
theorem reached_settled (h : Member.Reached aes x) : Settled x := by
  induction h with
  | start k c s q held P coins x out _ h _ _ e => exact settled_start h e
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
    exact fun L => absurd L.2.1 (by simp [Member.fresh, q, this, c.2.1])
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
  | take x k reply a r _ e ih => exact settled_take (reached_good r) (reached_held r) ih e
  | send x k a r _ e ih => exact settled_send (reached_good r) (reached_held r) ih e
  | finish x reply a r e ih =>
    unfold Member.finish at e
    dsimp only at e
    iterate 2
      split at e
      · cases halts_pure.1 e; exact ih
    replace e := (need_bind.1 e).2
    split at e <;> cases halts_pure.1 e
    exacts [fun L => by simp [Live] at L, ih]
  | settle x r ih => exact settled_settle (reached_good r) ih
  | stop x _ ih => exact fun L => absurd rfl L.1
  | close x _ ih =>
    unfold Member.close
    split
    exacts [fun L => ih ⟨L.1, L.2.1, .inr (.inl (now_eq (p := .Working) ‹_› nofun).2)⟩, ih]
  | openBatch x _ ih =>
    unfold Member.openBatch
    split
    swap
    · exact ih
    rename_i c
    exact fun L => ih ⟨L.1, L.2.1, c.2.elim (fun t => .inr (.inl (now_eq (p := .Working) t nofun).2))
      fun t => .inr (.inr (.inl (now_eq (p := .Closed) t nofun).2))⟩
  | gift x y r g ih => exact settled_gift (reached_good r) ih g
  | pour x t j Q s u r S A ih =>
    unfold Member.pour
    split
    swap
    · exact fun L => absurd rfl L.1
    rename_i c
    exact fun L => absurd c.2.1 (batch_of (reached_good r).1.1 ((live_ends L).2 ▸ L).2.1).alone.1

end Refine.SeedEngineFirm.Proof.Bridge
