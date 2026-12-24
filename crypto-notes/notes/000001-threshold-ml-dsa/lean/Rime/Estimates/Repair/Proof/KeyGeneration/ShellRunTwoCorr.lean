import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourCorr
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunTwoEnd
open Rime.Estimates.Repair.Still.Keygen.Shell.One
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl Rime.Estimates.Repair.Still.Keygen.Shell.One One
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r : ℕ}
  {S S' : Kept T} {q : Past G} {R : Run G} {u u' : Up T} {b b' : Box' T} {y : Repair.Run G} {a' : Repair.Run G}
  {e : Party G → SecondEntry G × G.W.identity.Sig} {V₁ d pid : Dig} {x : ThirdEntry G} {ps : List (Parcel G)} {tr : List (Fin 64)}
abbrev σsOf (S : Kept T) (R : Run G) : Party G → Dig := fun a => sigmaOf S.1 (R.ms a)
abbrev rssOf (S : Kept T) (R : Run G) : Party G → Dig := fun a => rsOf S.1 (R.ms a)
def runFirst (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (S : Kept T) (R : Run G) (V₁ : Dig)
    (e : Party G → SecondEntry G × G.W.identity.Sig) : Run G :=
  runPre g C' (σsOf S R) (rssOf S R) (v₂' g V₁ e) (toss' g V₁ e).1 (toss' g V₁ e).2 (fun j => (e j).1)
    { R with e₂ := some fun j => (e j).1 } (parties G)
def boxFirst (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (S : Kept T) (R : Run G) (b : Box' T) (V₁ : Dig)
    (e : Party G → SecondEntry G × G.W.identity.Sig) : Box' T :=
  boxPre g C' ld R.ms (σsOf S R) (rssOf S R) (v₂' g V₁ e) (toss' g V₁ e).1 (toss' g V₁ e).2 (fun j => (e j).1)
    { b with seen := some (fun j => (e j).1.coin, (toss' g V₁ e).1, (toss' g V₁ e).2, g (.inl (.a (toss' g V₁ e).1))) } (parties G)
theorem runFirst_ms : (runFirst g C' S R V₁ e).ms = R.ms := rfl
theorem star_first (s : Star g C' ld r S R u b pid V₁) (ex : Ext S S') (h2 : R.e₂ = none)
    (v : Shell.One.Moved S S' (R.ms i) i q (some a') [(y, .two e, .three x ps tr, d)]) (l : q.steps.length = 1) (qi : q.i = i) (hi : Honest i)
    (hu : u'.mine = u.mine) (hl : dealer C' = some ld)
    (hE : ∀ a, Honest a → ∃ E, piecesOf (reads g a) a (rsOf S.1 (R.ms a)) (toss' g V₁ e).2 = some E)
    (hm : (runFirst g C' S R V₁ e).three i = some (x, ps) ∧ ((runFirst g C' S R V₁ e).more i).1 = tr) :
    Star g C' ld r S' (runFirst g C' S R V₁ e) u' (boxFirst g C' ld S R b V₁ e) pid V₁ := by
  have hs (a : Party G) : a ∈ parties G := List.mem_finRange a
  have ne {j} (hj : Honest j) (n : j ≠ i) : R.ms j ≠ R.ms i := fun k => by
    have := s.seat j hj; rw [k, v.old] at this; exact n ((congrArg Prod.fst (Option.some.inj this)).symm.trans qi)
  have nt (j) (k) (hk : k ≠ 1) : nth S'.1 (R.ms j) k = nth S.1 (R.ms j) k := by
    by_cases n : R.ms j = R.ms i
    · rw [n, v.nth']; simp only [nth, steps, v.old, Option.map_some, Option.getD_some]
      rcases hk.lt_or_gt with c | c
      · exact List.getElem?_append_left (by omega)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · exact v.nth n _
  have n1 : nth S'.1 (R.ms i) 1 = some (y, .two e, .three x ps tr, d) := by rw [v.nth', List.getElem?_append_right l.le, l]; rfl
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  have sg : sigmaOf S'.1 = sigmaOf S.1 := funext v.sigma
  refine ⟨s.star, hu ▸ s.mine, later_mono s.later ex, fun j a => ?_, s.view, by rw [rs]; exact s.toss, fun j a => ?_,
    fun j y' e' x' d' a n => s.one j y' e' x' d' a (nt j 0 (by omega) ▸ n), fun j a n => s.one' j a (nt j 0 (by omega) ▸ n), rfl,
    ?_, fun a y' e' x' ps' tr' d' ha n => ?_, (fun k => by simp [runFirst, runPre] at k), fun j => ?_,
    fun j _ a ha => by simp [runFirst, runPre, ha, hs], fun c y' e' z' x' d' hc n => ?_, fun n => s.three' (nt ld 2 (by omega) ▸ n),
    fun a y' e' V' P' x' gid' ha n => ?_, fun a ha n => s.four' a ha (nt a 3 (by omega) ▸ n), s.kept, s.seeds,
    fun a gid' V' P' x' c => by rw [runFirst_ms, nt a 3 (by omega)]; exact s.sealed a gid' V' P' x' c,
    ⟨fun _ _ => ⟨i, hi, by rw [runFirst_ms, n1]; rfl⟩, by simp only [runFirst_ms, nt _ 2 (by omega)]; exact s.first.2.1,
      by simp only [runFirst_ms, nt _ 3 (by omega)]; exact s.first.2.2.1,
      s.first.2.2.2⟩, s.closed, s.img, by rw [v.state]; exact s.named, later_mono s.began ex, s.tossed⟩
  · have := congrArg (·[R.ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ s.seat j a
  · rw [runFirst_ms]
    by_cases n : j = i
    · subst n; exact .inl (by rw [v.alive]; rfl)
    · rw [show alive S'.1 (R.ms j) = _ from v.alive' (ne a n)]; exact s.alive j a
  · intro e'' he''
    have k : some (fun j => (e j).1) = some e'' := he''
    cases k
    refine ⟨v₂' g V₁ e, (eval_view ..).trans rfl, fun a ha => ?_⟩
    intro z
    obtain ⟨E, hEa⟩ := hE a ha
    obtain rfl := pieces_eq hEa
    have ev := eval_made3 (reads g a) (sigmaOf S.1 (R.ms a)) (rsOf S.1 (R.ms a)) (v₂' g V₁ e) (toss' g V₁ e).1 (toss' g V₁ e).2
      (fun j => (e j).1) a
    rw [hEa, Option.map_some] at ev
    refine ⟨m3Of g (σsOf S R) (rssOf S R) (v₂' g V₁ e) (toss' g V₁ e).1 (toss' g V₁ e).2 (fun j => (e j).1) a,
      (outsOf g (σsOf S R) (rssOf S R) (v₂' g V₁ e) (fun j => (e j).1) a).map (·.1),
      ((dealtBy a).map (pieceAt g a (rsOf S.1 (R.ms a)) (toss' g V₁ e).2)).map (·.1),
      fun j => ((outsOf g (σsOf S R) (rssOf S R) (v₂' g V₁ e) (fun j => (e j).1) a)[(above a).idxOf j]?.map (·.2.2)).getD 0,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rs, sg]; exact ev
    · simp only [runFirst, runPre, hs, true_and, if_pos ha]
    · simp only [runFirst, runPre, hs, true_and, if_pos ha]
    · intro j; simp only [runFirst, runPre, hs, true_and, if_pos ha, rs]
    · intro j; simp only [boxFirst, boxPre, hs, true_and, if_pos ha, mem_above]
      rw [sg]
      by_cases c : Honest j ∧ a < j
      · rw [if_pos ⟨c.2, c.1⟩, if_pos c]; rfl
      · rw [if_neg fun k => c ⟨k.2, k.1⟩, if_neg c]
    · intro k
      subst k
      have nl : dealtBy a ≠ [] := List.ne_nil_of_mem ((led_iff hl).2 rfl)
      have pl : Hop.eval (reads g a) (piece (T := T) (at' g (.dealDraw (rsOf S.1 (R.ms a)) (.seed C'))) (toss' g V₁ e).2 C').run =
          some (pieceAt g a (rsOf S.1 (R.ms a)) (toss' g V₁ e).2 C') := (mapM_each 0 hEa).1 C' ((led_iff hl).2 rfl)
      obtain ⟨w, hw⟩ : ∃ w, (m3Of g (σsOf S R) (rssOf S R) (v₂' g V₁ e) (toss' g V₁ e).1 (toss' g V₁ e).2 (fun j => (e j).1) a).images = some w := by
        simp only [m3Of, thirdOf, if_neg nl]; exact ⟨_, rfl⟩
      refine ⟨pieceAt g a (rsOf S.1 (R.ms a)) (toss' g V₁ e).2 C', imsOf g C' a a (rsOf S.1 (R.ms a)) (toss' g V₁ e).2 (toss' g V₁ e).1,
        by simp only [boxFirst, boxPre, hs, if_true], by rw [rs]; exact pl, w, hw, ?_⟩
      simp only [boxFirst, boxPre, hs, if_true, hw, Option.map_some]
  · rw [runFirst_ms] at n
    by_cases n' : a = i
    · subst n'; rw [n1] at n; cases n; exact ⟨rfl, hm.1, hm.2⟩
    · have := (s.two a y' e' x' ps' tr' d' ha (v.nth (ne ha n') 1 ▸ n)).1; rw [h2] at this; cases this
  · by_cases hj : Honest j <;> simp [boxFirst, boxPre, hj, hs, mem_above, s.self j]
  · exfalso
    have := (s.three c y' e' z' x' d' hc (nt c 2 (by omega) ▸ n)).2.1 i hi
    rw [(s.two' h2).1 i] at this; cases this
  · exfalso
    obtain ⟨-, -, -, -, ⟨c, hc⟩, -⟩ := s.four a y' e' V' P' x' gid' ha (nt a 3 (by omega) ▸ n)
    rw [s.seen, h2] at hc; cases hc
theorem star_later (s : Star g C' ld r S R u b pid V₁) (ex : Ext S S') (h2 : R.e₂ = some fun j => (e j).1)
    (v : Shell.One.Moved S S' (R.ms i) i q (some a') [(y, .two e, .three x ps tr, d)]) (l : q.steps.length = 1) (qi : q.i = i) (hi : Honest i)
    (hu : u'.mine = u.mine) (hm : R.three i = some (x, ps) ∧ (R.more i).1 = tr) : Star g C' ld r S' R u' b pid V₁ := by
  have ne {j} (hj : Honest j) (n : j ≠ i) : R.ms j ≠ R.ms i := fun k => by
    have := s.seat j hj; rw [k, v.old] at this; exact n ((congrArg Prod.fst (Option.some.inj this)).symm.trans qi)
  have nt (j) (k) (hk : k ≠ 1) : nth S'.1 (R.ms j) k = nth S.1 (R.ms j) k := by
    by_cases n : R.ms j = R.ms i
    · rw [n, v.nth']; simp only [nth, steps, v.old, Option.map_some, Option.getD_some]
      rcases hk.lt_or_gt with c | c
      · exact List.getElem?_append_left (by omega)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · exact v.nth n _
  have n1 : nth S'.1 (R.ms i) 1 = some (y, .two e, .three x ps tr, d) := by rw [v.nth', List.getElem?_append_right l.le, l]; rfl
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  have sg : sigmaOf S'.1 = sigmaOf S.1 := funext v.sigma
  refine ⟨s.star, hu ▸ s.mine, later_mono s.later ex, fun j a => ?_, s.view, by rw [rs]; exact s.toss, fun j a => ?_,
    fun j y' e' x' d' a n => s.one j y' e' x' d' a (nt j 0 (by omega) ▸ n), fun j a n => s.one' j a (nt j 0 (by omega) ▸ n), s.seen,
    by rw [rs, sg]; exact s.made, fun a y' e' x' ps' tr' d' ha n => ?_, (fun k => by rw [h2] at k; cases k), s.self, s.taken,
    fun c y' e' z' x' d' hc n => s.three c y' e' z' x' d' hc (nt c 2 (by omega) ▸ n), fun n => s.three' (nt ld 2 (by omega) ▸ n),
    fun a y' e' V' P' x' gid' ha n => ?_, fun a ha n => s.four' a ha (nt a 3 (by omega) ▸ n), s.kept, s.seeds,
    fun a gid' V' P' x' c => by rw [nt a 3 (by omega)]; exact s.sealed a gid' V' P' x' c,
    ⟨fun _ _ => ⟨i, hi, by rw [n1]; rfl⟩, by simp only [nt _ 2 (by omega)]; exact s.first.2.1, by simp only [nt _ 3 (by omega)]; exact s.first.2.2.1,
      s.first.2.2.2⟩, s.closed, s.img, by rw [v.state]; exact s.named, later_mono s.began ex, s.tossed⟩
  · have := congrArg (·[R.ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ s.seat j a
  · by_cases n : j = i
    · subst n; exact .inl (by rw [v.alive]; rfl)
    · rw [show alive S'.1 (R.ms j) = _ from v.alive' (ne a n)]; exact s.alive j a
  · by_cases n' : a = i
    · subst n'; rw [n1] at n; cases n; exact ⟨h2, hm.1, hm.2⟩
    · exact s.two a y' e' x' ps' tr' d' ha (v.nth (ne ha n') 1 ▸ n)
  · obtain ⟨a1, a2, a3, a4, a5, h, z, a6, a7, a8⟩ := s.four a y' e' V' P' x' gid' ha (nt a 3 (by omega) ▸ n)
    refine ⟨a1, a2, a3, a4, a5, h, z, a6, a7, ?_⟩
    unfold Shared seedOf at a8 ⊢; rw [rs]; exact a8
def still₂ (b : Box' T) := (b.lost, b.won, b.mine, b.pid, b.made, b.roots, b.macs, b.pads, b.group, b.log, b.links, b.shares, b.seeds,
  b.kem, b.watched, b.toss)
theorem corr_two {σ rs V₂ e₁ rho sid k k'} (c : Corr g C' ld r S (u, b)) (hR : u.run = some R) (ex : Ext S S')
    (v : Shell.One.Moved S S' (R.ms i) i q (some (.three σ rs V₁ V₂ e₁ rho sid k x)) [(y, .two e, .three x ps tr, d)]) (l : q.steps.length = 1)
    (hi : Honest i) (hk : b.kem (R.ms i) = some V₁) {R'} (hms : R'.ms = R.ms) (hn : R'.named = R.named)
    (hrest : R'.rest = R.rest ∨ ∀ j a, Honest j → alive S.1 (R.ms j) = some a → ¬ a matches .four ..)
    (hst : still₂ b' = still₂ b) (hL : ∀ n ∈ b'.past, n ∈ b.past ∨ ∃ j, Honest j ∧ n = R.ms j)
    (hk' : ∀ j, (Honest j → k' j = 0) ∧ (¬ Honest j → k' j = k j))
    (eu : u' = { u with insts := u.insts.set (R.ms i) (i, some (.three 0 0 V₁ V₂ e₁ rho sid k' x)), run := some R' })
    (st' : Star g C' ld r S' R' u' b' pid V₁) (hp : b.pid = some pid) : Corr g C' ld r S' (u', b') := by
  have s := v.state
  obtain ⟨pid', V', -, st⟩ := c.run R hR
  have un := Four.unnamed st hi (by simp [nth, steps, v.old, l])
  simp only [still₂, Prod.mk.injEq] at hst
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hst
  subst eu
  refine ⟨c1 ▸ c.lost, c2 ▸ c.won, by rw [s]; exact c.vk, by rw [s]; exact c.params, by rw [s]; exact c.away,
    by rw [s]; exact c.log, v.fresh, ?_, by rw [s]; simpa using c.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun V x => (c.roots V (c6 ▸ x)).imp fun z y => ⟨foreign_mono y.1 ex, y.2⟩, ?_, ?_, fun x y => later_mono (c.macs x (c7 ▸ y)) ex,
    fun x y => later_mono (c.pads x (c8 ▸ y)) ex, ?_, by rw [s, c11]; exact c.links, by rw [s]; exact c.logs,
    fun R₀ a => by cases a; exact ⟨pid, V₁, by rw [c4]; exact hp, st'⟩, nofun, fun a => by simpa [hR] using (c.toss a).2⟩
  · unfold Twice; rw [v.map (·.one.nonce) fun _ _ => rfl]; exact c.once
  · intro n j z a
    rw [s] at a
    by_cases o : n = R.ms i
    · subst o; simp only [List.getElem?_set_self v.lt] at a; cases a
      refine (List.getElem?_set_self (c.length ▸ v.lt)).trans ?_
      have : OnRun { u with run := some R' } (R.ms i) := ⟨_, rfl, i, hi, by rw [hms]⟩
      simp only [OnRun] at this
      simp only [Option.map_some, blank, OnRun, this, true_and]
      congr 4; funext j; split_ifs with a; exacts [(hk' j).1 a, (hk' j).2 a]
    · simp only [List.getElem?_set_ne (Ne.symm o)] at a
      refine (List.getElem?_set_ne (Ne.symm o)).trans ((c.insts n j z a).trans ?_)
      simp only [OnRun, hR, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some, hms]
      rcases z with _ | _ | _ | _ | _ <;> try rfl
      rcases hrest with hr | h4
      · rw [hr]
      · by_cases c' : ∃ j, Honest j ∧ R.ms j = n
        · obtain ⟨j', hj, rfl⟩ := c'; exact absurd rfl (h4 j' _ hj (by rw [alive, a]; rfl))
        · simp only [Option.map_some, blank, c', false_and, not_false_eq_true, if_true]
  · rw [v.map (fun q => (q.i, q.one)) fun _ _ => rfl]; exact c.firsts
  · rw [v.mine, c3]; exact c.mine
  · rw [c4, s]; refine c.pid.trans ?_; simp only [← List.length_eq_zero_iff, v.length]
  · intro n q' k; obtain ⟨q₀, k, x, y, -⟩ := v.back k; rw [c4, c5, ← x, ← y]; exact c.made n q₀ k
  · intro n k; rw [v.length] at k
    refine ⟨by rw [c5]; exact (c.unmade n k).1, by rw [c14]; exact (c.unmade n k).2.1, fun a => (hL n a).elim (c.unmade n k).2.2
      fun ⟨j, hj, e⟩ => ?_⟩
    have := st.seat j hj; rw [← e] at this
    obtain ⟨q₀, hq, -⟩ := Option.map_eq_some_iff.1 this
    have := (List.getElem?_eq_some_iff.1 hq).1; omega
  · intro q' k; obtain ⟨n, k⟩ := List.getElem?_of_mem k; obtain ⟨q₀, k, -, -, y⟩ := v.back k
    rw [c15]; exact y ▸ c.watched q₀ (List.mem_of_getElem? k)
  · intro n x k
    rw [c14]
    by_cases o : n = R.ms i
    · subst o; rw [v.alive] at k; cases k; exact hk
    · rw [v.alive' o] at k; exact c.kem n x k
  · intro n k
    rcases hL n k with k | ⟨j, hj, e⟩
    · rcases c.past n k with h | h
      · obtain ⟨R₀, x1, j, hj, e⟩ := h; cases hR.symm.trans x1; exact .inl ⟨R', rfl, j, hj, by rw [hms]; exact e⟩
      · by_cases o : n = R.ms i
        · exact .inl ⟨R', rfl, i, hi, by rw [hms, o]⟩
        · exact .inr fun x y => by rw [v.alive' o] at y; exact h x y
    · exact .inl ⟨R', rfl, j, hj, by rw [hms, e]⟩
  · rw [s]
    refine ⟨c.signers.1, fun n x y k k' => ?_⟩
    have := c.signers.2 n x y k k'
    rcases y with y | ⟨gid, j⟩
    · exact ⟨this.1, by rw [s]; exact this.2.1, later_mono this.2.2 ex⟩
    · obtain ⟨-, -, -, -, ⟨R₀, x1, x2, -⟩, -⟩ := this
      cases hR.symm.trans x1; rw [un] at x2; cases x2
end Rime.Estimates.Repair.Still.Keygen.Shell.On
