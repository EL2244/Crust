import MoulinCores.Witness.Wire.FirstBeside.Mirror
import MoulinCores.Witness.Wire.FirstRun.Ending

/-! # The first kind: Release and the verdict beside the clerk -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Beside
open Common Common.KeyOnly Finset Function Classical Ends
open Relay (withG half)
open Outer (noiseAfter Sent cell_lt)
open Wire.Witness.Run (Joint Passed)
open Wire.Witness.Beside (Both release_runs ask_runs)
open Run (jobFor jobFor_eq crew_at desk_crew and_left marked)
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (N : Counts) (key : Key)
  (c : p.Crew) (ν a₀ : Name)

/-- Batch 0 is a pool that all signers have passed. -/
def Pooled (B : Book p) : Prop := (∃ r, B.At 0 r ∧ r.program = .kits) ∧ ∀ j ∈ p.signers c \ C, B.status j 0 = .passed
/-- Check gave *true* on each clean view that waits for Release. -/
def Sure (B : Book p) (V : Vault p) (W : Desk R) : Prop := ∀ a j v, B.phase j a = some (.releasing, v) → Clean C key c B V a v → (a, j) ∈ W.checked
/-- A signer has released on a view that is false, or on which another signer will not release. -/
def Doomed (B : Book p) (V : Vault p) : Prop := (∀ r, B.At a₀.1 r → r.crew = c) ∧ B.agreed a₀ = none ∧ ∃ j ∈ p.signers c \ C, ∃ v,
  B.releases a₀ j = some v ∧ B.phase j a₀ = none ∧ (v.top ≠ (V.tries a₀).arc ∨ v.low ≠ V.low key a₀ v.chal ∨
    ∃ l ∈ p.signers c \ C, B.releases a₀ l ≠ some v ∧ B.phase l a₀ ≠ some (.releasing, v))
def Lost (s : Book p × Vault p) (t : Tally R × State R) : Prop :=
  Run.Last s t ∧ (∃ B, t.2.desk.book = Relay.blank B) ∧ Doomed C key c a₀ s.1 s.2
def Good (s : Book p × Vault p) (t : Tally R × State R) : Prop :=
  Rel panel g C C' N key c ν a₀ s t ∧ Pooled C c s.1 ∧ Sure C key c s.1 s.2 t.2.desk

variable {panel g C C' N key c ν a₀} {H : Bytes → Out} {ε : ℝ} {B B' : Book p} {T : Tally R} {W W' : Desk R} {V V' : Vault p}
  {y : Name → p.Party → Vec 5 Fq} {kp : Name → p.Party → Tag R} {j : p.Party}
theorem Rel.last {s t} (h : Rel panel g C C' N key c ν a₀ s t) : Run.Last s t := ⟨h.1, by rw [h.2.book]⟩
theorem Pooled.next {x r} (h : Pooled C c B) (n : Next C key c x B W r B' V' W') : Pooled C c B' := by
  obtain ⟨⟨q, hq, e⟩, h⟩ := h
  refine ⟨⟨q, ?_, e⟩, fun j hj => n.passed j 0 (h j hj)⟩
  unfold Book.At at *
  rcases n.requests with z | ⟨_, -, z⟩ <;> rw [z]
  · exact hq
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1]; exact hq
theorem support_step {x : Call p} {Φ : x.Reply × Book p → Prop} (h : Outer.Ends Φ (Book.step C N x B)) :
    ∀ r ∈ (onSteps C H N key (.inr x) (B, V)).support, Φ (r.1, r.2.1) := fun r hr => by
  rw [steps_eq] at hr
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h.support _ V o ho

/-- A release on the ideal steps keeps a lost run lost. -/
theorem Doomed.release {n i : ℕ} (h : Doomed C key c (n, i) B V) :
    ∀ r ∈ (onSteps C H N key (.inr (.act n (.release i j))) (B, V)).support, r.2.2 = V ∧ r.2.1.signed = B.signed ∧ Doomed C key c (n, i) r.2.1 V := by
  intro r hr
  have f := support_step (release_facts C N B n i j) r hr
  rcases release_runs C H N key B V n i j with b | ⟨q, B', u, r₀, r', hq, req, re, b, ag⟩ <;> rw [steps_eq, b.2, PMF.pure_map] at hr <;>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  · exact ⟨rfl, rfl, h⟩
  obtain ⟨sg, -, ⟨z, -⟩ | ⟨u', ph, e₁, e₂⟩⟩ := f
  · cases z
  obtain ⟨cr, no, k, hk, v, rk, pk, bad⟩ := h
  have ne : k ≠ j := fun z => by rw [z, ph] at pk; cases pk
  have rk' : B'.releases (n, i) k = some v := by rw [show B'.releases _ _ = _ from e₂ _ _, if_neg fun z => ne z.2]; exact rk
  have bad' : v.top ≠ (V.tries (n, i)).arc ∨ v.low ≠ V.low key (n, i) v.chal ∨
      ∃ l ∈ p.signers c \ C, B'.releases (n, i) l ≠ some v ∧ B'.phase l (n, i) ≠ some (.releasing, v) := by
    refine bad.imp_right (Or.imp_right fun ⟨l, hl, a, b⟩ => ⟨l, hl, ?_, ?_⟩)
    · rw [show B'.releases _ _ = _ from e₂ _ _]; split_ifs with z
      · exact fun w => b (by rw [z.2, ph, Option.some.inj w])
      · exact a
    · rw [show B'.phase _ _ = _ from e₁ _ _]; split_ifs
      exacts [nofun, b]
  refine ⟨rfl, sg, fun r z => cr r (by unfold Book.At at *; rwa [← req]), ?_, k, hk, v, rk', by
    rw [show B'.phase _ _ = _ from e₁ _ _, if_neg fun z => ne z.1]; exact pk, bad'⟩
  by_contra x
  obtain ⟨w, x⟩ := Option.ne_none_iff_exists'.1 x
  rcases ag _ _ x with z | ⟨-, rfl, al, t₁, t₂, -⟩
  · rw [no] at z; cases z
  · rw [cr q hq] at al
    obtain rfl : w = v := Option.some.inj ((al k hk).symm.trans rk')
    rcases bad' with z | z | ⟨l, hl, z, -⟩
    exacts [z t₁, z t₂, z (al l hl)]
/-- A release on messages leaves the vault and the signed messages. -/
theorem wire_release {n i : ℕ} (T : Tally R) (s : State R) (hB : s.desk.book = Relay.blank B) :
    ∀ r ∈ (onClerk panel H g C' N key c ν C (.inr (.act n (.release i j))) (T, s)).support,
      r.2.2.vault = s.vault ∧ r.2.2.desk.book.signed = s.desk.book.signed ∧ ∃ B, r.2.2.desk.book = Relay.blank B := by
  intro r hr
  by_cases ad : s.desk.Admits N (.act n (.release i j))
  · rw [onClerk_call _ _ _ _ _ _ _ _ _ (x := .act n (.release i j)) not_false T ad, hB] at hr
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have f := ((release_facts C N _ n i j).support _ _ o ho).1
    have out {β : Type} (x : β) (s : State R) (a b d) : (outcome panel g C' key C x s a b d).2.vault = s.vault ∧
        (outcome panel g C' key C x s a b d).2.desk.book = s.desk.book := by
      rcases b with _ | ⟨⟨_, _⟩, _⟩
      · rcases d with _ | ⟨_, _, _⟩ <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    simp only [after, out, (note_stays ..).1, hB]
    rcases release_runs C H N key B s.vault n i j with b | ⟨q, B', u, r₀, r', -, -, -, b, -⟩ <;> rw [b.1] at ho <;>
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ho <;> exact ⟨rfl, f, _, rfl⟩
  · rw [onClerk_refused _ _ _ _ _ _ _ _ _ (x := .act n (.release i j)) not_false T ad] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, rfl, B, hB⟩

theorem release_step (F : Fits panel C C' R ε) (hN : 1 ≤ N.tests) {n i : ℕ} (hj : j ∈ p.signers c \ C) {s t}
    (h : Good panel g C C' N key c ν (n, i) s t ∨ Lost C key c (n, i) s t) :
    Joint (fun r r' => Good panel g C C' N key c ν (n, i) r.2 r'.2 ∨ Lost C key c (n, i) r.2 r'.2) (onSteps C H N key (.inr (.act n (.release i j))) s)
      (onClerk panel H g C' N key c ν C (.inr (.act n (.release i j))) t) := by
  obtain ⟨B, V⟩ := s; obtain ⟨T, W, V₀, y, kp⟩ := t
  rcases h with ⟨⟨e, h⟩, po, su⟩ | ⟨⟨e₁, e₂⟩, ⟨B₀, hB⟩, d⟩
  swap
  · refine .indep fun r hr r' hr' => ?_
    obtain ⟨a₁, a₂, a₃⟩ := d.release r hr
    obtain ⟨b₁, b₂, b₃⟩ := wire_release T _ hB r' hr'
    exact .inr ⟨⟨b₁.trans (e₁.trans a₁.symm), b₂.trans (e₂.trans a₂.symm)⟩, b₃, a₁ ▸ a₃⟩
  cases e
  have vault : ∀ r ∈ (onSteps C H N key (.inr (.act n (.release i j))) (B, V)).support, r.2.2 = V := fun r hr => by
    rcases release_runs C H N key B V n i j with b | ⟨_, _, _, _, _, -, -, -, b, -⟩ <;> rw [steps_eq, b.2, PMF.pure_map] at hr <;>
      rw [(PMF.mem_support_pure_iff ..).1 hr]
  by_cases ad : W.Admits N (.act n (.release i j))
  · refine (and_left (and_left (h.step F (x := .act n (.release i j)) ⟨rfl, nofun⟩ ad) (support_step (release_facts C N B n i j))) vault).mono
      fun r r' ⟨⟨⟨_, rel, nx⟩, _, op, f⟩, ev⟩ => .inl ⟨rel, po.next nx, fun a l v ph cl => nx.checked (su a l v ?_ ?_)⟩
    · rcases f with ⟨-, z⟩ | ⟨u, -, z, -⟩
      · exact (show r.2.1 = B from z) ▸ ph
      · rw [show r.2.1.phase _ _ = _ from z _ _] at ph; split_ifs at ph; exact ph
    · rw [Clean, show r.2.1.opens = _ from op, ev] at cl; exact cl
  have un : ((n, i), j) ∉ W.checked := fun z => ad ⟨z, by
    rcases subset_singleton_iff.1 h.tested with e | e
    · exact .inr (by rw [e]; exact hN)
    · exact .inl (e ▸ mem_singleton_self _)⟩
  rw [onClerk_refused _ _ _ _ _ _ _ _ _ (x := .act n (.release i j)) not_false T (s := ⟨W, V, y, kp⟩) ad]
  refine .indep fun r hr r' hr' => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr'
  have f := support_step (release_facts C N B n i j) r hr
  rcases release_runs C H N key B V n i j with b | ⟨q, B', u, r₀, r', hq, req, re, b, ag⟩ <;> rw [steps_eq, b.2, PMF.pure_map] at hr <;>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  · exact .inl ⟨⟨rfl, h⟩, po, su⟩
  obtain ⟨sg, -, ⟨z, -⟩ | ⟨v, ph, e₁, e₂⟩⟩ := f
  · cases z
  have hs := h.sound
  obtain ⟨-, -, nr, told⟩ := hs.phase j _ _ _ ph
  have cut {l} (z : B.releases (n, i) l = some v ∨ B.phase l (n, i) = some (.releasing, v)) : B.opens (n, i) p.last l = some (v.cut p p.last) :=
    (z.elim (fun z => (hs.releases _ _ _ z).1) fun z => (hs.phase l _ _ _ z).2.2.2).2.2.1 _ (Nat.lt_succ_self _)
  have rj : B'.releases (n, i) j = some v := (e₂ _ _).trans (if_pos ⟨rfl, rfl⟩)
  have bad : v.top ≠ (V.tries (n, i)).arc ∨ v.low ≠ V.low key (n, i) v.chal ∨
      ∃ l ∈ p.signers c \ C, B'.releases (n, i) l ≠ some v ∧ B'.phase l (n, i) ≠ some (.releasing, v) := by
    by_contra x
    simp only [not_or, not_not, not_exists, not_and] at x
    refine un (su _ _ v ph ⟨fun l hl => ?_, x.1, x.2.1⟩)
    by_cases z : l = j
    · exact cut (.inr (z ▸ ph))
    · have a₁ : B'.releases (n, i) l = B.releases (n, i) l := (e₂ _ _).trans (if_neg fun w => z w.2)
      have a₂ : B'.phase l (n, i) = B.phase l (n, i) := (e₁ _ _).trans (if_neg fun w => z w.1)
      exact cut (or_iff_not_imp_left.2 fun w => a₂ ▸ x.2.2 l hl (a₁ ▸ w))
  refine .inr ⟨⟨rfl, by rw [show (_ : Book p).signed = B.signed from sg, show W.book = _ from h.book]⟩, ⟨B, h.book⟩,
    fun r z => crew_at h.crew (show B.At n r by unfold Book.At at *; rwa [← req]), ?_, j, hj, v, rj, (e₁ _ _).trans (if_pos ⟨rfl, rfl⟩), bad⟩
  by_contra x
  obtain ⟨w, x⟩ := Option.ne_none_iff_exists'.1 x
  rcases ag _ _ x with z | ⟨-, rfl, al, t₁, t₂, -⟩
  · have := (h.sums.1 (.open _ w) j trivial).1 ((h.agreed _ _ z).1 hj)
    rw [h.book] at this
    exact Option.some_ne_none _ ((show B.releases (n, i) j = _ from this).symm.trans nr)
  · rw [crew_at h.crew hq] at al
    obtain rfl : w = v := Option.some.inj (re.symm.trans rj)
    rcases bad with z | z | ⟨l, hl, z, -⟩
    exacts [z t₁, z t₂, z (al l hl)]

/-- After a complete Open on true values, all that deposits and answers read stands. -/
theorem Tied.opened (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (F : Fits panel C C' R ε) (po : Pooled C c B) {a v q} (hq : B.At a.1 q)
    (al : p.signers c \ C ⊆ T.who (.open a v)) : Opened C c ν ⟨W, V, y, kp⟩ a v q := by
  obtain ⟨j, hj⟩ := honest_nonempty F c
  have sj := (h.sums.1 (.open a v) j trivial).1 (al hj)
  have hq' : W.book.At a.1 q := by rw [h.book]; exact hq
  have en : q.nonce a.2 = ν := congrFun (h.crew q (List.mem_of_getElem? hq)).2 _
  obtain ⟨-, -, n₀, -, n₂, hk⟩ := h.held.sender (l := .open a v) sj hq'
  obtain ⟨n₃, e, -⟩ := hk trivial
  simp only [Label.attempt, Label.kit, en] at n₂ n₃ e
  have z : v.kit.1 = 0 := by rw [e, h.pool]; rfl
  have prog {n r} (hr : W.book.At n r) : W.program n = some (r.program, c) := by
    rw [Desk.program, show W.book.requests[n]? = _ from hr, ← crew_at h.crew (show B.At n r from (h.book ▸ hr : (Relay.blank B).At n r))]; rfl
  obtain ⟨⟨r₀, a₁, a₂⟩, ps⟩ := po
  obtain ⟨r₁, b₁, b₂, -⟩ := h.held.sound.born _ n₂.2
  exact ⟨h.held.kept.active j 0 (by show W.book.status j 0 ≠ _; rw [h.book, show (Relay.blank B).status j 0 = _ from ps j hj]; simp),
    ⟨n₀, n₃.1, n₂.1⟩, ⟨by rw [z, ← a₂]; exact prog (by rw [h.book]; exact a₁), n₃.2, e.symm⟩, ⟨b₂ ▸ prog b₁, n₂.2, en⟩, hq',
    fun l hl => (h.sums.1 (.open a v) l trivial).1 (al hl)⟩

theorem ask_step (F : Fits panel C C' R ε) {n i : ℕ} {s t} (h : Good panel g C C' N key c ν (n, i) s t ∨ Lost C key c (n, i) s t) :
    Joint (fun r r' => (Passed (.act n (.ask i)) r.1 → r'.1 = r.1) ∧ Run.Last r.2 r'.2) (onSteps C H N key (.inr (.act n (.ask i))) s)
      (onClerk panel H g C' N key c ν C (.inr (.act n (.ask i))) t) := by
  obtain ⟨B, V⟩ := s; obtain ⟨T, W, V₀, y, kp⟩ := t
  have la : Run.Last (B, V) (T, (⟨W, V₀, y, kp⟩ : State R)) := h.elim (·.1.last) (·.1)
  obtain ⟨r, B', e, sg, z⟩ := ask_runs C H N key B V n i
  rw [steps_eq, e, PMF.pure_map]
  refine .indep fun u hu r' hr' => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
  simp only [onClerk, under, clerk, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff] at hr'
  obtain ⟨o, ho, rfl⟩ := hr'
  have sm := aside_run panel H g C' N key C (respond_aside ..) _ o ho
  refine ⟨fun b => ?_, sm.1.trans la.1, (congrArg Book.signed sm.2).trans (la.2.trans sg.symm)⟩
  rcases r with _ | _ | r <;> first | exact b.elim | skip
  obtain ⟨v, q, hq, ag, pa, rfl⟩ := z r rfl
  rcases h with ⟨⟨e, h⟩, po, -⟩ | ⟨-, -, -, no, -⟩
  swap
  · rw [show B.agreed (n, i) = none from no] at ag; cases ag
  cases e
  obtain ⟨al, tr⟩ := h.agreed _ _ ag
  have op := h.opened F po (a := (n, i)) hq al
  have job : jobFor key c W V y (.open (n, i) v) = jobAt key W V y c (n, i) ν v.kit := by
    rw [jobFor_eq key c (l := .open (n, i) v) op.request]
    simp only [Ends.jobOf, if_pos (show Masks (Label.open (R := R) (n, i) v) from trivial), desk_crew h.book h.crew (crew_at h.crew hq),
      Label.attempt, Label.kit, op.nonce.2.2]
  obtain ⟨s', run⟩ := respond_run (panel := panel) (H := H) (g := g) (C' := C') (N := N) (key := key) F op (h.fresh.2.2.points ..) (T.sum (.open (n, i) v))
  have mk : marked (⟨W, V, y, kp⟩ : State R) ∅ ∅ = ⟨W, V, y, kp⟩ := by rw [marked, ← h.fresh.1, ← h.fresh.2.1]
  rw [h.last _ _ al, ← mk, run] at ho
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
  rw [job] at tr
  have pa' : Wire.Witness.Passes (jobAt key W V y c (n, i) ν v.kit).base v.mask := by
    simp only [Wire.Witness.Passes, jobAt, Job.base, Fin.val_ofNat, Nat.mod_eq_of_lt (cell_lt _)]; exact pa
  have := answers (g := g) (J := jobAt key W V y c (n, i) ν v.kit) F (n, i) tr pa'
  have kz := known_zero (J := jobAt key W V y c (n, i) ν v.kit) F (h.fresh.2.2.points ..)
  have eo : opened panel g C C' (jobAt key W V y c (n, i) ν v.kit) (n, i) v = ∑ j ∈ p.signers c \ C, sent panel g C C' (jobAt key W V y c (n, i) ν v.kit) j
      (.open (n, i) v) + (kept panel g C C' (jobAt key W V y c (n, i) ν v.kit) v.kit).weigh v := by rw [opened, kz, add_zero]; rfl
  dsimp only at this
  rw [eo, kz, add_zero] at this
  obtain ⟨j, hj⟩ := honest_nonempty F c
  obtain ⟨ro, sta, -⟩ := h.held.kept.sender (l := .release (n, i) v) (op.released j hj)
  obtain ⟨q', tq, -, -, -, no⟩ := h.held.kept.plans _ sta
  rw [h.held.kept.full _ ro q' tq.1, Request.honest,
    crew_at h.crew (show B.At _ q' from (h.book ▸ (show W.book.At _ q' from tq.1) : (Relay.blank B).At _ q'))] at no
  refine congrArg some ?_
  dsimp only
  rw [h.sums.2 (.open (n, i) v) trivial, (h.sums.within h.held h.book h.crew (l := .open (n, i) v) trivial).antisymm al, job]
  refine this.trans ?_
  rw [Wire.Job.verdict, if_pos (show _ ≤ _ from pa'), modq_add, modq_scale]
  exact congrArg (fun u => some (u + _)) no.symm

end MoulinCores.Wire.First.Witness.Beside
