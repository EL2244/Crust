import Rime.BoundSessions.Proof.KeyGeneration.ShellFourCase
open Rime.BoundSessions.Keygen.Shell.One
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' named)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.BoundSessions.Keygen.Shell.Three
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One Rime.BoundSessions.Keygen.Shell.Four
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r w m : ℕ}
  {S S' : Kept T} {q : Past G} {R : Run G} {u : Up T} {b : Box' T} {y a : BoundSessions.Run G} {e : Party G → ThirdEntry G} {z : Party G → Parcel G}
  {x : List Seed} {sv : Option Seed} {d : Dig} {tk : List (Party G)} {ps : List ℕ}
theorem star_three {pid V₁ u'} (s : Star g C' ld r S R u b pid V₁) (ex : Ext S S') (v : Shell.One.Moved S S' m i q (some a) [(y, .three e z, .four x, d)])
    (l : q.steps.length = 2) (qi : q.i = i) (mi : R.ms i = m) (hi : Honest i) (hl : Honest ld) (hu : u'.mine = u.mine)
    (all : ∀ j, Honest j → (R.three j).isSome) (h0 : ∀ e' ∈ R.e₃, e' = e) (h1 : ∀ j ∈ tk, j = i ∨ j ∈ b.taken)
    (h2 : i = ld → ∀ σ rs V V₂ e₁ rho sid k w, y = .three σ rs V V₂ e₁ rho sid k w → sv = some (at' g (.dealDraw rs (.opening V₂)))) :
    Star g C' ld r S' { R with e₃ := e, shown := R.shown || i = ld } u'
      { b with taken := tk, past := ps, si := if i = ld then sv else b.si, listed := if i = ld then some fun j => (e j).images else b.listed } pid V₁ := by
  have ne {j} (hj : Honest j) (n : j ≠ i) : R.ms j ≠ m := fun k => by
    have := s.seat j hj; rw [k, v.old] at this; exact n ((congrArg Prod.fst (Option.some.inj this)).symm.trans qi)
  have nt (j) (k) (hk : k ≠ 2) : nth S'.1 (R.ms j) k = nth S.1 (R.ms j) k := by
    by_cases n : R.ms j = m
    · rw [n, v.nth']
      rcases lt_or_gt_of_ne hk with c | c
      · rw [List.getElem?_append_left (by omega)]; simp [nth, steps, v.old]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp only [nth, steps, v.old, Option.map_some, Option.getD_some]
        exact (List.getElem?_eq_none (by omega)).symm
    · exact v.nth n _
  have n2 : nth S'.1 (R.ms i) 2 = some (y, .three e z, .four x, d) := by
    rw [mi, v.nth', List.getElem?_append_right l.le, l]; rfl
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  have sg : sigmaOf S'.1 = sigmaOf S.1 := funext v.sigma
  refine ⟨s.star, hu ▸ s.mine, later_mono s.later ex, fun j a => ?_, s.view, by rw [rs]; exact s.toss, fun j a => ?_,
    fun j y' e' x' d' a n => s.one j y' e' x' d' a (nt j 0 (by omega) ▸ n), fun j a n => s.one' j a (nt j 0 (by omega) ▸ n), s.seen,
    fun a y x z ps tr d ha n => by rw [rs, sg]; exact s.two a y x z ps tr d ha (nt a 1 (by omega) ▸ n),
    fun a ha n => s.two' a ha (nt a 1 (by omega) ▸ n), s.self, fun _ _ => all, fun c y' e' z' x' d' hc n => ?_, fun n => ?_,
    fun a y' e' V' P' x' gid' ha n => by rw [rs]; exact s.four a y' e' V' P' x' gid' ha (nt a 3 (by omega) ▸ n),
    fun a ha n => s.four' a ha (nt a 3 (by omega) ▸ n), fun a gid' V' P' x' c => by rw [nt a 3 (by omega)]; exact s.sealed a gid' V' P' x' c,
    ⟨?_, fun _ _ => ⟨i, hi, by rw [n2]; rfl⟩, ?_, s.first.2.2.2⟩, s.closed, s.img, by rw [v.state]; exact s.named, later_mono s.began ex, s.tossed⟩
  · have := congrArg (·[R.ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ s.seat j a
  · by_cases n : j = i
    · subst n; rw [mi, v.alive]; exact .inl rfl
    · rw [show alive S'.1 (R.ms j) = _ from v.alive' (ne a n)]; exact s.alive j a
  · by_cases n' : c = i
    · subst n'; rw [n2] at n; cases n
      exact ⟨rfl, all, fun k => ⟨by simp [k], if_pos k, fun _ _ _ _ _ _ _ _ _ e => (if_pos k).trans (h2 k _ _ _ _ _ _ _ _ _ e)⟩⟩
    · rw [show nth S'.1 (R.ms c) 2 = _ from v.nth (ne hc n') 2] at n
      obtain ⟨a1, -, a3⟩ := s.three c y' e' z' x' d' hc n
      refine ⟨congrArg some (h0 _ a1).symm, all, fun k => ?_⟩
      have n'' : i ≠ ld := fun o => n' (k.trans o.symm)
      simpa only [n'', if_false, decide_false, Bool.or_false] using a3 k
  · have n' : i ≠ ld := by rintro rfl; rw [n2] at n; cases n
    rw [show nth S'.1 (R.ms ld) 2 = _ from v.nth (ne hl n'.symm) 2] at n
    simpa only [n', if_false, decide_false, Bool.or_false] using s.three' n
  · simp only [nt _ 1 (by omega)]; exact s.first.1
  · simp only [nt _ 3 (by omega)]; exact s.first.2.2.1
theorem corr_three (c : Corr g C' ld r S (u, b)) (hR : u.run = some R) (ex : Ext S S')
    (v : Shell.One.Moved S S' m i q (some a) [(y, .three e z, .four x, d)]) (mi : R.ms i = m) (hi : Honest i) (four : ∃ σ rs V V' rho sid e k got x, a = .four σ rs V V' rho sid e k got x)
    {R' b' si li sh} (eR : R' = { R with e₃ := e, shown := sh }) (eb : b' = { b with taken := tk, past := ps, si := si, listed := li })
    (hp' : ∀ n ∈ ps, n = m ∨ n ∈ b.past) {a'} (ha : a' = blank (fun j => ¬ Honest j) (fun j => R.rest j i) a)
    (star : ∀ pid V₁, Star g C' ld r S R u b pid V₁ → Star g C' ld r S' R' { u with insts := u.insts.set m (i, some a'), run := some R' } b' pid V₁) :
    Corr g C' ld r S' ({ u with insts := u.insts.set m (i, some a'), run := some R' }, b') := by
  have s := v.state
  obtain ⟨pid, V₁, hp, st⟩ := c.run R hR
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
      refine (List.getElem?_set_self (c.length ▸ v.lt)).trans ?_
      rw [ha]
      exact congrArg (fun k => some (i, some (blank k (fun j => R.rest j i) a)))
        (funext fun j => propext (not_congr ⟨fun h => ⟨⟨_, rfl, i, hi, mi⟩, h⟩, And.right⟩))
    · simp only [List.getElem?_set_ne (Ne.symm o)] at k
      have := c.insts n j x k
      refine (List.getElem?_set_ne (Ne.symm o)).trans (this.trans ?_)
      simp only [OnRun, hR, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some]
  · rw [v.map (fun q => (q.i, q.one)) fun _ _ => rfl]; exact c.firsts
  · rw [v.mine]; exact c.mine
  · rw [s]; refine c.pid.trans ?_; simp only [← List.length_eq_zero_iff, v.length]
  · intro n q' k; obtain ⟨q₀, k, x, y, -⟩ := v.back k; rw [← x, ← y]; exact c.made n q₀ k
  · intro n k; rw [v.length] at k
    refine ⟨(c.unmade n k).1, (c.unmade n k).2.1, fun o => (hp' n o).elim (fun o => ?_) (c.unmade n k).2.2⟩
    have := (List.getElem?_eq_some_iff.1 v.old).1; omega
  · intro q' k; obtain ⟨n, k⟩ := List.getElem?_of_mem k; obtain ⟨q₀, k, -, -, y⟩ := v.back k
    exact y ▸ c.watched q₀ (List.mem_of_getElem? k)
  · intro n x k
    by_cases o : n = m
    · subst o; rw [v.alive] at k; cases k; obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := four; rfl
    · rw [v.alive' o] at k; exact c.kem n x k
  · intro n k x y
    by_cases o : n = m
    · subst o; rw [v.alive] at y; cases y; obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := four; trivial
    · rw [v.alive' o] at y; exact c.past n ((hp' n k).resolve_left o) x y
  · rw [s]
    refine ⟨c.signers.1, fun n x y k k' => ?_⟩
    have := c.signers.2 n x y k k'
    rcases y with y | ⟨gid, j⟩
    · exact ⟨this.1, by rw [s]; exact this.2.1, later_mono this.2.2 ex⟩
    · obtain ⟨a1, a2, a3, a4, ⟨R₀, x1, x2, x3⟩, a5⟩ := this
      cases hR.symm.trans x1
      exact ⟨a1, a2, a3, a4, ⟨_, rfl, x2, by rw [v.rs]; exact x3⟩, by rw [s]; exact a5⟩
end Rime.BoundSessions.Keygen.Shell.Three
