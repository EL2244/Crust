import Rime.BoundSessions.Proof.KeyGeneration.ShellFourCorr
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwoEnd
open Rime.BoundSessions.Keygen.Shell.One
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' named)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (mem_above)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r : ℕ}
  {S S' : Kept T} {q : Past G} {R : Run G} {u : Up T} {b : Box' T} {y next : BoundSessions.Run G} {e : Party G → SecondEntry G × G.W.identity.Sig} {V₁ d : Dig}
  {x : ThirdEntry G} {ps : List (Parcel G)} {tr : List (Fin 64)} {L : List ℕ} {ims : List (Vec 6 Fq)} {E : Fin 64 × Pair}
def runTwo (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (R : Run G) (i : Party G) (rs : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig)
    (x : ThirdEntry G) (ps : List (Parcel G)) : Run G :=
  { R with e₂ := some fun j => (e j).1, three := update R.three i (some (x, ps))
           rest := update R.rest i fun j => if i < j then restAt g C' rs i j else [] }
def boxTwo (g : (z : Ora T ⊕ Cell G) → Below T z) (ld : Party G) (b : Box' T) (i : Party G) (σ V₁ : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig)
    (x : ThirdEntry G) (L : List ℕ) (ims : List (Vec 6 Fq)) (E : Fin 64 × Pair) : Box' T := { b with
  seen := some (fun j => (e j).1.coin, (toss' g V₁ e).1, (toss' g V₁ e).2, g (.inl (.a (toss' g V₁ e).1)))
  sent := update b.sent i fun j => if j ∈ above i ∧ Honest j then some (keptAt g i σ (v₂' g V₁ e) e j) else none
  past := L, piece := if i = ld then some (some E) else b.piece
  image := if i = ld then x.images.map (v₂' g V₁ e, ims, ·) else b.image, kidded := i :: b.kidded }
theorem star_two {pid u'} (s : Star g C' ld r S R u b pid V₁) (ex : Ext S S')
    (v : Shell.One.Moved S S' (R.ms i) i q (some next) [(y, .two e, .three x ps tr, d)]) (l : q.steps.length = 1) (qi : q.i = i) (hi : Honest i)
    (hu : u'.mine = u.mine) (h0 : ∀ e' ∈ R.e₂, e' = fun j => (e j).1)
    (hE : i = ld → Hop.eval (reads g i) (piece (T := T) (at' g (.dealDraw q.rs (.seed C'))) (toss' g V₁ e).2 C').run = some E ∧ x.images.isSome) :
    Star g C' ld r S' (runTwo g C' R i q.rs e x ps) u' (boxTwo g ld b i q.sigma V₁ e x L ims E) pid V₁ := by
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
  have o1 : nth S.1 (R.ms i) 1 = none := by simp [nth, steps, v.old, l]
  obtain ⟨f1, f2, f3, f4⟩ := s.two' i hi o1
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  have sg : sigmaOf S'.1 = sigmaOf S.1 := funext v.sigma
  have sn : b.seen.isSome → b.seen = (boxTwo g ld b i q.sigma V₁ e x L ims E).seen := fun k => by
    rw [s.seen, Option.isSome_map] at k; obtain ⟨e', k⟩ := Option.isSome_iff_exists.1 k
    rw [s.seen, k, h0 e' k]; rfl
  refine ⟨s.star, hu ▸ s.mine, later_mono s.later ex, fun j a => ?_, s.view, by rw [rs]; exact s.toss, fun j a => ?_,
    fun j y' e' x' d' a n => s.one j y' e' x' d' a (nt j 0 (by omega) ▸ n), fun j a n => s.one' j a (nt j 0 (by omega) ▸ n), rfl,
    fun a y' e' x' ps' tr' d' ha n => ?_, fun a ha n => ?_, fun j => ?_, fun j k => ?_,
    fun a y x z u d ha n => ?_, fun n => s.three' (nt ld 2 (by omega) ▸ n),
    fun a y' e' V' P' x' gid' ha n => ?_, fun a ha n => s.four' a ha (nt a 3 (by omega) ▸ n),
    fun a gid' V' P' x' c => by erw [nt a 3 (by omega)]; exact s.sealed a gid' V' P' x' c,
    ⟨fun _ _ => ⟨i, hi, by erw [n1]; rfl⟩, ?_, ?_, s.first.2.2.2⟩, s.closed, s.img, ?_, later_mono s.began ex, s.tossed⟩
  · have := congrArg (·[R.ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ s.seat j a
  · by_cases n : j = i
    · subst n; exact .inl (by erw [v.alive]; rfl)
    · erw [v.alive' (ne a n)]; exact s.alive j a
  · rw [rs, sg]
    by_cases n' : a = i
    · subst n'; cases n1.symm.trans n
      have r1 : rsOf S.1 (R.ms a) = q.rs := by simp [rsOf, v.old]
      have r2 : sigmaOf S.1 (R.ms a) = q.sigma := by simp [sigmaOf, v.old]
      refine ⟨rfl, update_self .., fun j => by erw [r1]; simp only [runTwo, update_self], v₂' g V₁ e, eval_view ..,
        fun j => ?_, fun k => ?_⟩
      · erw [r2]; refine (congrFun (update_self ..) j).trans ?_
        simp only [mem_above, and_comm]; rfl
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hE k).2
        refine ⟨E, ims, if_pos k, ?_, z, hz, (if_pos k).trans (by rw [hz]; rfl)⟩
        rintro _ ⟨⟩; erw [r1]; exact (hE k).1
    · obtain ⟨a1, a2, a3, V₂, a4, a5, a6⟩ := s.two a y' e' x' ps' tr' d' ha (v.nth (ne ha n') 1 ▸ n)
      refine ⟨congrArg some (h0 _ a1).symm, (update_of_ne n' ..).trans a2, fun j => (congrFun (update_of_ne n' ..) j).trans (a3 j), V₂, a4,
        fun j => (congrFun (update_of_ne n' ..) j).trans (a5 j), fun k => ?_⟩
      obtain ⟨E', ims', b1, b2, z, b3, b4⟩ := a6 k
      have k' : ¬ i = ld := fun c => n' (k.trans c.symm)
      exact ⟨E', ims', (if_neg k').trans b1, by rw [← sn (by rw [s.seen, a1]; rfl)]; exact b2, z, b3, (if_neg k').trans b4⟩
  · have n' : a ≠ i := by rintro rfl; cases n1.symm.trans n
    obtain ⟨a1, a2, a3, a4⟩ := s.two' a ha (v.nth (ne ha n') 1 ▸ n)
    refine ⟨(update_of_ne n' ..).trans a1, fun j => (congrFun (update_of_ne n' ..) j).trans (a2 j), by simp [boxTwo, n', a3], fun k => ?_⟩
    have k' : ¬ i = ld := fun c => n' (k.trans c.symm)
    exact ⟨(if_neg k').trans (a4 k).1, (if_neg k').trans (a4 k).2⟩
  · by_cases n : j = i
    · subst n; simp [boxTwo, mem_above]
    · exact (congrFun (update_of_ne n ..) j).trans (s.self j)
  · have := s.taken j k i hi; simp [f1] at this
  · have := (s.three a y x z u d ha (nt a 2 (by omega) ▸ n)).2.1 i hi; simp [f1] at this
  · obtain ⟨a1, a2, a3, a4, ⟨c, sid, a5⟩, h, z, a6, a7, a8, a9, a10, a11⟩ := s.four a y' e' V' P' x' gid' ha (nt a 3 (by omega) ▸ n)
    refine ⟨a1, a2, a3, a4, ⟨c, sid, by rw [← sn (by rw [a5]; rfl)]; exact a5⟩, h, z, a6, a7, a8, a9, rs ▸ a10, fun j hj => ?_⟩
    have := a11 j hj
    split_ifs at this ⊢
    · obtain ⟨w, w1, w2⟩ := this
      have n' : min a j ≠ i := fun k => by rw [k, f2] at w1; cases w1
      exact ⟨w, (congrFun (update_of_ne n' ..) _).trans w1, w2⟩
    · exact this
  · simp only [runTwo, nt _ 2 (by omega)]; exact s.first.2.1
  · simp only [runTwo, nt _ 3 (by omega)]; exact s.first.2.2.1
  · rw [v.state]; exact s.named
theorem corr_two {σ rs V₂ e₁ rho sid k k'} (c : Corr g C' ld r S (u, b)) (hR : u.run = some R) (ex : Ext S S')
    (v : Shell.One.Moved S S' (R.ms i) i q (some (.three σ rs V₁ V₂ e₁ rho sid k x)) [(y, .two e, .three x ps tr, d)]) (l : q.steps.length = 1) (hi : Honest i)
    (hk : b.kem (R.ms i) = some V₁) (hL : ∀ n ∈ L, n ∈ b.past ∨ n = R.ms i)
    (h4 : ∀ j a, Honest j → alive S.1 (R.ms j) = some a → ¬ a matches .four ..) {R' b' pid} (hp : b.pid = some pid)
    (eR : R' = runTwo g C' R i q.rs e x ps) (eb : b' = boxTwo g ld b i q.sigma V₁ e x L ims E) {u'}
    (hk' : ∀ j, (Honest j → k' j = 0) ∧ (¬ Honest j → k' j = k j))
    (eu : u' = { u with insts := u.insts.set (R.ms i) (i, some (.three 0 0 V₁ V₂ e₁ rho sid k' x)), run := some R' })
    (st' : Star g C' ld r S' R' u' b' pid V₁) : Corr g C' ld r S' (u', b') := by
  have s := v.state
  obtain ⟨pid', V', -, st⟩ := c.run R hR
  have un := Four.unnamed st hi (by simp [nth, steps, v.old, l])
  subst eR eb eu
  refine ⟨c.lost, c.won, by rw [s]; exact c.vk, by rw [s]; exact c.params, by rw [s]; exact c.away,
    by rw [s]; exact c.log, v.fresh, ?_, by rw [s]; simpa using c.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun V x => (c.roots V x).imp fun z y => ⟨foreign_mono y.1 ex, y.2⟩, ?_, ?_, fun x y => later_mono (c.macs x y) ex,
    fun x y => later_mono (c.pads x y) ex, ?_, by rw [s]; exact c.links, by rw [s]; exact c.logs,
    fun R' a => by cases a; exact ⟨pid, V₁, hp, st'⟩, nofun, fun a => by simpa [hR] using (c.toss a).2⟩
  · unfold Twice; rw [v.map (·.one.nonce) fun _ _ => rfl]; exact c.once
  · intro n j z a
    rw [s] at a
    by_cases o : n = R.ms i
    · subst o; simp only [List.getElem?_set_self v.lt] at a; cases a
      refine (List.getElem?_set_self (c.length ▸ v.lt)).trans ?_
      have : OnRun { u with run := some (runTwo g C' R i q.rs e x ps) } (R.ms i) := ⟨_, rfl, i, hi, rfl⟩
      simp only [OnRun] at this
      simp only [Option.map_some, blank, OnRun, this, true_and]
      congr 4; funext j; split_ifs with a; exacts [(hk' j).1 a, (hk' j).2 a]
    · simp only [List.getElem?_set_ne (Ne.symm o)] at a
      refine (List.getElem?_set_ne (Ne.symm o)).trans ((c.insts n j z a).trans ?_)
      simp only [OnRun, hR, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some, runTwo]
      rcases z with _ | _ | _ | _ | _ <;> try rfl
      by_cases c' : ∃ j, Honest j ∧ R.ms j = n
      · obtain ⟨j', hj, rfl⟩ := c'; exact absurd rfl (h4 j' _ hj (by rw [alive, a]; rfl))
      · simp only [Option.map_some, blank, c', false_and, not_false_eq_true, if_true]
  · rw [v.map (fun q => (q.i, q.one)) fun _ _ => rfl]; exact c.firsts
  · rw [v.mine]; exact c.mine
  · rw [s]; refine c.pid.trans ?_; simp only [← List.length_eq_zero_iff, v.length]
  · intro n q' k; obtain ⟨q₀, k, x, y, -⟩ := v.back k; rw [← x, ← y]; exact c.made n q₀ k
  · intro n k; rw [v.length] at k
    refine ⟨(c.unmade n k).1, (c.unmade n k).2.1, fun a => (hL n a).elim (c.unmade n k).2.2 fun a => ?_⟩
    have := (List.getElem?_eq_some_iff.1 v.old).1; omega
  · intro q' k; obtain ⟨n, k⟩ := List.getElem?_of_mem k; obtain ⟨q₀, k, -, -, y⟩ := v.back k
    exact y ▸ c.watched q₀ (List.mem_of_getElem? k)
  · intro n x k
    by_cases o : n = R.ms i
    · subst o; rw [v.alive] at k; cases k; exact hk
    · rw [v.alive' o] at k; exact c.kem n x k
  · intro n k x y
    by_cases o : n = R.ms i
    · subst o; rw [v.alive] at y; cases y; trivial
    · rw [v.alive' o] at y; exact c.past n ((hL n k).resolve_right o) x y
  · rw [s]
    refine ⟨c.signers.1, fun n x y k k' => ?_⟩
    have := c.signers.2 n x y k k'
    rcases y with y | ⟨gid, j⟩
    · exact ⟨this.1, by rw [s]; exact this.2.1, later_mono this.2.2 ex⟩
    · obtain ⟨-, -, -, -, ⟨R₀, x1, x2, -⟩, -⟩ := this
      cases hR.symm.trans x1; rw [un] at x2; cases x2
end Rime.BoundSessions.Keygen.Shell.On
