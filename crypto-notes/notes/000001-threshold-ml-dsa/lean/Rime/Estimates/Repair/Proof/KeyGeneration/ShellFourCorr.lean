import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainCert
open Common.Hop Rime.Estimates.Repair.Still.Keygen.Shell.One
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl Rime.Estimates.Repair.Still.Keygen.Shell.One One
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r w m : ℕ}
  {S S' : Kept T} {q : Past G} {R : Run G} {u : Up T} {b : Box' T} {y : Repair.Run G} {e : Party G → Option Seed} {V gid : Dig} {P : Public G}
  {bx : Box} {x : G.W.identity.Sig} {h : Held G} {k : Party G → Key}
theorem unnamed {pid V₁} (s : Star g C' ld r S R u b pid V₁) (hi : Honest i) (n : nth S.1 (R.ms i) 3 = none) : R.named = false := by
  by_contra a
  have := s.named; rw [if_pos (by simpa using a)] at this
  obtain ⟨_, _, _, c, -⟩ := this; obtain ⟨_, c⟩ := c i hi
  rw [(s.four' i hi n).1] at c; cases c
theorem star_cert {pid V₁ u'} (s : Star g C' ld r S R u b pid V₁) (ex : Ext S S') (v : Shell.One.Moved S S' m i q none [(y, .four e, .certification V P (bx, x), gid)])
    (l : q.steps.length = 3) (qi : q.i = i) (mi : R.ms i = m) (hi : Honest i) (hu : u'.mine = u.mine)
    (h0 : ∀ e' ∈ R.e₄, e' = e) (h4 : ∀ y ∈ b.img, y = P.img) (h6 : ∃ c, b.seen = some (c, P.rho, P.sid, g (.inl (.a P.rho))))
    (h7 : ∃ z, Hop.eval (reads g i) (unbox 0 gid (number i) bx).run = some z ∧ Hop.eval (reads g i) (load P i (keys z)).run = some h)
    {kept : PieceSet G → Key} {ls : List (PieceSet G × Key)} {R' : Run G} {b' : Box' T}
    (eR : R' = { R with e₄ := e, sealed := update R.sealed i (some (gid, V, P, bx)), kept := update R.kept i kept })
    (eb : b' = { b with img := some P.img, shares := update b.shares i (some (h.E, k)), seeds := b.seeds ++ ls, closed := (i, gid, bx.2) :: b.closed })
    (h8 : Shared g C' S' R' b' P.sid i h)
    (h9 : ∀ C, kept C = (if i ∉ C.1 ∧ C ∉ cover C' then seedAt b' C else 0) ∧ (i ∉ C.1 → C ∉ cover C' → ∃ y ∈ b'.seeds, y.1 = C))
    (h10 : ∀ y ∈ ls, y.1 ∉ cover C' ∧ i ∉ y.1.1 ∧ kept y.1 = y.2) : Star g C' ld r S' R' u' b' pid V₁ := by
  subst eR eb
  have ne {j} (hj : Honest j) (n : j ≠ i) : R.ms j ≠ m := fun k => by
    have := s.seat j hj; rw [k, v.old] at this; exact n ((congrArg Prod.fst (Option.some.inj this)).symm.trans qi)
  have nt (j) (k) (hk : k < 3) : nth S'.1 (R.ms j) k = nth S.1 (R.ms j) k := by
    by_cases n : R.ms j = m
    · rw [n, v.nth', List.getElem?_append_left (by omega)]; simp [nth, steps, v.old]
    · exact v.nth n _
  have n3 : nth S'.1 (R.ms i) 3 = some (y, .four e, .certification V P (bx, x), gid) := by
    rw [mi, v.nth', List.getElem?_append_right l.le, l]; rfl
  have o3 : nth S.1 (R.ms i) 3 = none := by simp [nth, steps, mi, v.old, l]
  obtain ⟨f1, f2, f3⟩ := s.four' i hi o3
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  have sg : sigmaOf S'.1 = sigmaOf S.1 := funext v.sigma
  have sa {C : PieceSet G} (hz : ∃ z ∈ b.seeds, z.1 = C) : seedAt { b with
      img := some P.img, shares := update b.shares i (some (h.E, k)), seeds := b.seeds ++ ls, closed := (i, gid, bx.2) :: b.closed } C = seedAt b C := by
    have := seedAt_append b ls C; rw [if_pos hz] at this; exact this
  have sealedOld {a} (ha : Honest a) (c : (R.sealed a).isSome) : a ≠ i := by rintro rfl; rw [f1] at c; cases c
  refine ⟨s.star, hu ▸ s.mine, later_mono s.later ex, fun j a => ?_, s.view, by rw [rs]; exact s.toss, fun j a => ?_,
    fun j y' e' x' d' a n => s.one j y' e' x' d' a (nt j 0 (by omega) ▸ n), fun j a n => s.one' j a (nt j 0 (by omega) ▸ n), s.seen,
    by rw [rs, sg]; exact s.made, fun a y x z ps tr d ha n => s.two a y x z ps tr d ha (nt a 1 (by omega) ▸ n), s.two', s.self, s.taken,
    fun a y x z u d ha n => s.three a y x z u d ha (nt a 2 (by omega) ▸ n), fun n => s.three' (nt ld 2 (by omega) ▸ n),
    fun a y' e' V' P' x' gid' ha n => ?_, fun a ha n => ?_, fun a ha c C => ?_, fun y hy => ?_, fun a gid' V' P' x' c => ?_,
    ⟨?_, ?_, fun _ _ => ⟨i, hi, by rw [n3]; rfl⟩, fun j n => ?_⟩,
    fun c hc => ?_, fun y' hy => ⟨i, gid, V, P, bx, update_self .., Option.some.inj hy⟩, ?_, later_mono s.began ex, s.tossed⟩
  · have := congrArg (·[R.ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ s.seat j a
  · by_cases n : j = i
    · subst n; exact .inr (by simp)
    · rw [show alive S'.1 (R.ms j) = _ from v.alive' (ne a n)]; simpa [update_of_ne n] using s.alive j a
  · by_cases n' : a = i
    · subst n'; rw [n3] at n; cases n
      obtain ⟨z, z1, z2⟩ := h7
      exact ⟨rfl, rfl, update_self .., .head _, h6, h, z, z1, z2, h8⟩
    · rw [show nth S'.1 (R.ms a) 3 = _ from v.nth (ne ha n') 3] at n
      obtain ⟨a1, a2, a3, a4, a5, h', z, a6, a7, a8⟩ := s.four a y' e' V' P' x' gid' ha n
      refine ⟨congrArg some (h0 _ a1).symm, congrArg some (h4 _ a2).symm, (update_of_ne n' ..).trans a3, .tail _ a4, a5, h', z, a6, a7, ?_⟩
      have kp := s.kept a ha (by rw [a3]; rfl)
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := a8
      refine ⟨b1, b2, by simpa only [update_of_ne n'] using b3, fun C => ?_, b5, b6, b7⟩
      rw [b4 C]; unfold seedOf; rw [rs]
      split_ifs with c1 c2
      · rfl
      · rfl
      · exact (sa ((kp C).2 c1 c2)).symm
  · have n' : a ≠ i := by rintro rfl; rw [n3] at n; cases n
    rw [show nth S'.1 (R.ms a) 3 = _ from v.nth (ne ha n') 3] at n
    obtain ⟨a1, a2, a3⟩ := s.four' a ha n
    exact ⟨(update_of_ne n' ..).trans a1, (update_of_ne n' ..).trans a2, by rintro c (_ | ⟨_, hc⟩); exacts [n'.symm, a3 c hc]⟩
  · by_cases n' : a = i
    · subst n'; simp only [update_self]; exact h9 C
    · have c' : (R.sealed a).isSome := by simpa only [update_of_ne n'] using c
      obtain ⟨k1, k2⟩ := s.kept a ha c' C
      simp only [update_of_ne n']
      refine ⟨?_, fun x y => (k2 x y).imp fun z hz => ⟨List.mem_append_left _ hz.1, hz.2⟩⟩
      rw [k1]; split_ifs with hc
      · exact (sa (k2 hc.1 hc.2)).symm
      · rfl
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨c1, a, ha, c, c2, c3⟩ := s.seeds y hy
      have n' := sealedOld ha c
      exact ⟨c1, a, ha, by simpa only [update_of_ne n'] using c, c2, by simpa only [update_of_ne n'] using c3⟩
    · obtain ⟨c1, c2, c3⟩ := h10 y hy
      exact ⟨c1, i, hi, by simp, c2, by simpa using c3⟩
  · by_cases n' : a = i
    · subst n'; cases (update_self ..).symm.trans c; exact ⟨y, e, x, n3⟩
    · have c := (update_of_ne n' ..).symm.trans c
      rw [show nth S'.1 (R.ms a) 3 = _ from v.nth (ne (sealed_of s c).1 n') 3]; exact s.sealed a gid' V' P' x' c
  · simp only [nt _ 1 (by omega)]; exact s.first.1
  · simp only [nt _ 2 (by omega)]; exact s.first.2.1
  · exact (update_of_ne (by rintro rfl; exact n hi) ..).trans (s.first.2.2.2 j n)
  · rcases hc with _ | ⟨_, hc⟩
    · exact ⟨V, P, bx, update_self .., rfl, hi⟩
    · obtain ⟨V', P', x', a⟩ := s.closed c hc; exact ⟨V', P', x', (update_of_ne (f3 c hc) ..).trans a.1, a.2⟩
  · have := s.named; simp only [unnamed s hi o3] at this ⊢; exact this
theorem corr_cert (c : Corr g C' ld r S (u, b)) (hR : u.run = some R) (ex : Ext S S')
    (v : Shell.One.Moved S S' m i q none [(y, .four e, .certification V P (bx, x), gid)]) (l : q.steps.length = 3) (mi : R.ms i = m) (hi : Honest i)
    {kept : PieceSet G → Key} {ls : List (PieceSet G × Key)} {R' b'} (eR : R' = { R with e₄ := e, sealed := update R.sealed i (some (gid, V, P, bx)), kept := update R.kept i kept })
    (eb : b' = { b with img := some P.img, shares := update b.shares i (some (h.E, k)), seeds := b.seeds ++ ls, closed := (i, gid, bx.2) :: b.closed })
    (star : ∀ pid V₁, Star g C' ld r S R u b pid V₁ → Star g C' ld r S' R' { u with insts := u.insts.set m (i, none), run := some R' } b' pid V₁) :
    Corr g C' ld r S' ({ u with insts := u.insts.set m (i, none), run := some R' }, b') := by
  have s := v.state
  obtain ⟨pid, V₁, hp, st⟩ := c.run R hR
  have un := unnamed st hi (by simp [nth, steps, mi, v.old, l])
  have st' := star pid V₁ st
  subst eR eb
  refine ⟨c.lost, c.won, by rw [s]; exact c.vk, by rw [s]; exact c.params, by rw [s]; exact c.away,
    by rw [s]; exact c.log, v.fresh, ?_, by rw [s]; simpa using c.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun V x => (c.roots V x).imp fun z y => ⟨foreign_mono y.1 ex, y.2⟩, ?_, ?_, fun x y => later_mono (c.macs x y) ex,
    fun x y => later_mono (c.pads x y) ex, ?_, by rw [s]; exact c.links, by rw [s]; exact c.logs,
    fun R' a => by cases a; exact ⟨pid, V₁, hp, st'⟩, nofun, fun a => by simpa [hR] using (c.toss a).2⟩
  · unfold Twice; rw [v.map (·.one.nonce) fun _ _ => rfl]; exact c.once
  · intro n j x k
    rw [s] at k
    by_cases o : n = m
    · subst o; simp only [List.getElem?_set_self v.lt] at k; cases k
      exact List.getElem?_set_self (c.length ▸ v.lt)
    · simp only [List.getElem?_set_ne (Ne.symm o)] at k
      have := c.insts n j x k
      refine (List.getElem?_set_ne (Ne.symm o)).trans (this.trans ?_)
      simp only [OnRun, hR, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some]
  · rw [v.map (fun q => (q.i, q.one)) fun _ _ => rfl]; exact c.firsts
  · rw [v.mine]; exact c.mine
  · rw [s]; refine c.pid.trans ?_; simp only [← List.length_eq_zero_iff, v.length]
  · intro n q' k; obtain ⟨q₀, k, x, y, -⟩ := v.back k; rw [← x, ← y]; exact c.made n q₀ k
  · intro n k; rw [v.length] at k; exact c.unmade n k
  · intro q' k; obtain ⟨n, k⟩ := List.getElem?_of_mem k; obtain ⟨q₀, k, -, -, y⟩ := v.back k
    exact y ▸ c.watched q₀ (List.mem_of_getElem? k)
  · intro n x k
    by_cases o : n = m
    · subst o; rw [v.alive] at k; cases k
    · rw [v.alive' o] at k; exact c.kem n x k
  · intro n k
    rcases c.past n k with o | o
    · left; obtain ⟨R₀, h1, j, hj, e⟩ := o; cases hR.symm.trans h1; exact ⟨_, rfl, j, hj, e⟩
    · right; intro x y
      by_cases o' : n = m
      · subst o'; rw [v.alive] at y; cases y
      · rw [v.alive' o'] at y; exact o x y
  · rw [s]
    refine ⟨c.signers.1, fun n x y k k' => ?_⟩
    have := c.signers.2 n x y k k'
    rcases y with y | ⟨gid, j⟩
    · exact ⟨this.1, by rw [s]; exact this.2.1, later_mono this.2.2 ex⟩
    · obtain ⟨-, -, -, -, ⟨R₀, x1, x2, -⟩, -⟩ := this
      cases hR.symm.trans x1; rw [un] at x2; cases x2
end Rime.Estimates.Repair.Still.Keygen.Shell.Four
