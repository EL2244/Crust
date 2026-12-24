import Rime.Mldsa87.Proof.BoxLateCommit
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Tokens (Head realHead lateHead)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn β : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {G : (z : Deep ρ W) → z.Ans} {F : β × Front ρ W (Kept ρ W) → ℝ≥0∞} {F' : β × Front ρ W (Staged ρ W) → ℝ≥0∞} {m : Mid ρ W}
  {n : Fin W.qC} {R : Fin ρ.m → Pair} {w : Fin ρ.K → Vec 8 Fq}
def used (m : Mid ρ W) (n : Fin W.qC) (bk : Book ρ W) (b : Body ρ) : Mid ρ W :=
  ⟨m.k, m.asked, m.img, m.shares, m.lost, bk, ⟨update m.x.1.body n b, m.x.1.head, m.x.1.bares⟩, m.x.2⟩
theorem bodyAt_open (hx : m.x.2 n = .plain R w) (hn : n ∉ m.book.asked) :
    bodyAt O m n = (nonces O m.k.A (.plain R w) 0).map (bodyOf R) := by
  unfold bodyAt bodyOn; rw [hx]; exact if_neg hn
theorem used_bodyAt (hx : m.x.2 n = .plain R w) {bk : Book ρ W} (ha : bk.asked = insert n m.book.asked) (b : Body ρ) :
    bodyAt O (used m n bk b) = update (bodyAt O m) n (PMF.pure b) := by
  funext n'
  by_cases c : n' = n
  · subst c
    rw [update_self]
    unfold bodyAt bodyOn used
    dsimp only
    rw [hx, ha, update_self]
    exact if_pos (mem_insert_self ..)
  · rw [update_of_ne c]
    unfold bodyAt bodyOn used
    dsimp only
    rw [ha, update_of_ne c]
    cases m.x.2 n' with
    | plain R' w' => exact if_congr (by rw [mem_insert, or_iff_right c]) rfl rfl
    | lead => rfl
    | mute => rfl
theorem keep_used (H : Next O G F F') (hx : m.x.2 n = .plain R w) {bk : Book ρ W} (ha : bk.asked = insert n m.book.asked)
    {b : Body ρ} (ok : Inv O (used m n bk b)) (hp : planAt O G (used m n bk b) = planAt O G m) (y : β) :
    mean (piPMF (bodyAt O m)) (fun v => F (y, fillL (used m n bk b) (update v n b))) ≤
      mean (piPMF (planAt O G m)) fun v => F' (y, fillR (used m n bk b) v) :=
  (mean_pure b fun b' => mean (piPMF (bodyAt O m)) fun v => F (y, fillL (used m n bk b) (update v n b'))).ge.trans
    (keep_put H ok _ (used_bodyAt hx ha b) hp y)
theorem used_inv (ok : Inv O m) (hx : m.x.2 n = .plain R w) {bk : Book ρ W} (hb : bk.Ok) (ht : bk.toks = m.book.toks)
    (hs : ∀ n' ≠ n, bk.said n' = m.book.said n') (b : Body ρ) : Inv O (used m n bk b) :=
  ⟨hb, fun n' i S e => ok.lead n' i S (ht ▸ e), fun n' i S e => ok.plain n' i S (ht ▸ e), fun n' e => ok.loaded n' (ht ▸ e),
    fun n' e => (hs n' fun c => by rw [c] at e; cases hx.symm.trans e).trans (ok.quiet n' e), fun n' e => ok.blank n' (ht ▸ e)⟩
theorem planOn_off {A slots x z sh} {said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))} (h : said n = none) (ct : Dig) (f) :
    planOn O A G slots (update said n (some (.inr ct, f))) x z sh = planOn O A G slots said x z sh := by
  funext c
  have e1 : Begun (update said n (some (.inr ct, f))) (.inl c) ↔ Begun said (.inl c) := exists_congr fun n' => exists_congr fun g => by
    by_cases k : n' = n
    · subst k; rw [update_self, h]; exact ⟨nofun, nofun⟩
    · rw [update_of_ne k]
  have e2 (a : Slot ρ W) : known (update said n (some (.inr ct, f))) z a (.inl c) = known said z a (.inl c) := by
    funext j; unfold known
    refine congrArg _ (funext fun n' => ?_)
    by_cases k : n' = n
    · subst k; rw [update_self, h, Option.filter_some, if_neg (by simp)]; rfl
    · rw [update_of_ne k]
  unfold planOn
  cases slots c.1 with
  | none => rw [Option.elim_none, Option.elim_none]
  | some a =>
    rw [Option.elim_some, Option.elim_some]
    unfold rest
    rw [e2]
    by_cases k : (a.full x c.1).isSome ∧ Begun said (.inl c)
    · rw [if_pos k, if_pos ⟨k.1, e1.2 k.2⟩]
    · rw [if_neg k, if_neg fun u => k ⟨u.1, e1.1 u.2⟩]
theorem mean_lone (A : Mat) (y : Img ρ) (u : Mixes ρ) (c : Fin ρ.K → Option Challenge) (N : Pair) (Ψ : (Fin ρ.K → Bool) → ℝ≥0∞) :
    mean (nonces O A y u) (fun z => mean (flags c N fun k => (z k).1) Ψ) =
    mean (each ρ.K fun k => (c k).elim (pure false) fun c => flag ρ .real A c N (y.cell O A k (u k))) Ψ := by
  have e := Rime.Core.each_bind (fun k => member ρ .real A (y.cell O A k (u k)) 0)
    fun k z => (c k).elim (pure false) fun c => Constants.flagLaw ρ.Z ρ.L ρ.lnMZ c N z.1
  refine ((mean_bind ..).symm.trans (congrArg (mean · Ψ) e.symm)).trans (congrArg (fun P => mean (each ρ.K P) Ψ) (funext fun k => ?_))
  cases c k
  · exact PMF.bind_const ..
  · rfl
theorem step_off (n : Fin W.qC) (ct : Dig) (c : Fin ρ.K → Option Challenge) : Step C' O G (.askOff n ct c) := by
  intro m ok _ F F' H
  unfold left right
  rw [mean_map, mean_map]
  rcases hg : (m.book.mayOff n ct).filter (fun _ => ¬ m.lost) with _ | ⟨i, S⟩
  · refine le_trans (mean_congr _ fun v _ => ?_).le ((H none m ok).trans (mean_congr _ fun v _ => ?_).le)
    · rw [held_off_idle (r := fillL m v) hg, mean_pure]
    · rw [staged_off_idle (r := fillR m v) hg, mean_pure]
  have hm := (Option.filter_eq_some_iff.1 hg).1
  obtain ⟨ht, hL, hn, -⟩ := Book.mayOff_iff.1 hm
  obtain ⟨R, w, hx⟩ := ok.plain n i S ht hL
  rw [mean_congr _ fun v _ => held_off (r := fillL m v) hg F, mean_congr _ fun v _ => staged_off (r := fillR m v) hg F']
  refine (mean_comm _ _ _).trans_le (le_of_le_of_eq (mean_mono _ fun stop _ => ?_) (mean_comm _ _ _))
  rw [mean_pi_redraw _ n]
  cases stop
  · let c' (k : Fin ρ.K) := (c k).filter (admissible ρ.filt)
    let Ψ (f : Fin ρ.K → Bool) := mean (piPMF (planAt O G m)) fun v =>
      F' (some (some f), fillR (used m n (m.book.note n (.inr ct) f) ⟨0, 0, 0⟩) v)
    have a (b : Body ρ) : mean (piPMF (bodyAt O m)) (fun v => mean (flags c' (m.share i S) b.x) fun f =>
        F (some (some f), fillL (used m n (m.book.note n (.inr ct) f) b) (update v n b))) ≤ mean (flags c' (m.share i S) b.x) Ψ :=
      (mean_comm _ _ _).trans_le (mean_mono _ fun f _ => keep_used H hx rfl (used_inv ok hx (ok.ok.note_off hm f) rfl
        (fun _ k => update_of_ne k ..) b) (planOn_off (ok.ok.said_none hn) ct f) _)
    refine le_trans (mean_mono _ fun b _ => le_trans (mean_congr _ fun v _ => ?_).le (a b)) (le_of_eq ?_)
    · refine (if_neg Bool.false_ne_true).trans ?_
      rw [show (fillL m (update v n b)).x.body n = b from update_self ..]; rfl
    · rw [bodyAt_open hx hn, mean_map]
      refine (mean_lone m.k.A (.plain R w) 0 c' (m.share i S) Ψ).trans ((mean_comm _ _ _).trans (mean_congr _ fun v _ => ?_))
      refine Eq.trans ?_ (if_neg Bool.false_ne_true).symm
      rw [show (fillR m v).x.img n = .plain R w from hx]; rfl
  · refine mean_le _ fun b _ => le_trans (mean_congr _ fun v _ => if_pos rfl).le (le_trans ?_ (mean_congr _ fun v _ => if_pos rfl).ge)
    exact keep_used H hx rfl (used_inv ok hx (ok.ok.stop (by rw [ht]; rfl)) rfl (fun _ _ => rfl) b)
      (planAt_congr rfl rfl rfl rfl rfl rfl) _
end Rime.Mldsa87.Box.Late
