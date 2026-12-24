import Rime.Mldsa87.Proof.BoxJoinAskGive
import Rime.Mldsa87.Proof.BoxJoinAskLaw
import Rime.Mldsa87.Proof.BoxJoinEasy
open Rime.Constants Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample lawWith_bind lawWith_sample mean_each_map)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
theorem law_pure_bind {Q σ α β : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {t : σ}
    {v : α} (e : lawWith H p t = pure (v, t)) : lawWith H (p >>= f) t = lawWith H (f v) t :=
  (Core.Join.lawWith_bind ..).trans (by rw [e]; exact PMF.pure_bind _ _)
theorem mean_draw {Q σ α β : Type} {R : Q → Type} (H : (x : Q) → σ → PMF (R x × σ)) (q : PMF α) (f : α → Prog Q R β) (t : σ)
    (G : β × σ → ℝ≥0∞) : mean (lawWith H (sample q >>= f) t) G = mean q fun b => mean (lawWith H (f b) t) G := mean_bind ..
theorem law_pick (t : Ideal.State ρ W.qC) (x : Bytes) :
    lawWith (RH C' O g) (pick (fun y => below (.f y)) ρ.filt x) t = pure (pickOf g x, t) := by
  have e (y : Bytes) : lawWith (RH C' O g) (below (.f y)) t = pure (hashAt g y, t) :=
    (lawWith_ask _ (Sum.inl (Ideal.Call.f y)) t).trans (ans_f C' O g y t)
  unfold pick pickOf
  refine (law_pure_bind (v := take 64 (hashAt g x)) ?_).trans ((law_pure_bind (e _)).trans rfl)
  exact (lawWith_map' C' O g t _ _).trans ((congrArg _ (e x)).trans (PMF.pure_map _ _))
section
variable {γ : Type} {t : Ideal.State ρ W.qC} {tk : Fin W.qC} {d : Ideal.Data ρ} (hs : t.slots tk = some d) (mu : Dig)
include hs
theorem law_tests (f : B 9 → Dig → Mixes ρ → Y ρ W γ) :
    lawWith (RH C' O g) (below (.gm (head mu)) >>= fun x => (Common.call (Sum.inr (tk, mu)) : Y ρ W Dig) >>= fun ct =>
      each ρ.K (fun j => below (.digits tk mu j)) >>= fun u => f x ct u) t =
    lawWith (RH C' O g) (f (g (.inr (.gm (head mu)))) (g (.inl (tk, mu))) (digitsAt g (tk, mu))) t := by
  have e := lawWith_each (RH C' O g) t (p := fun j => below (.digits tk mu j)) (v := digitsAt g (tk, mu)) fun j =>
    (lawWith_ask _ (Sum.inl (Ideal.Call.digits tk mu j)) t).trans ((ans_digits C' O g tk mu j t).trans (by rw [hs]; rfl))
  exact (law_pure_bind ((lawWith_ask _ (Sum.inl (Ideal.Call.gm (head mu))) t).trans (ans_gm C' O g _ t))).trans
    ((law_pure_bind ((lawWith_ask _ (Sum.inr (tk, mu)) t).trans (RH_side C' O g _ t))).trans (law_pure_bind e))
theorem law_picks (A : Mat) (total : Parts ρ) (u : Mixes ρ) (f : (Fin ρ.K → Option Pick) → Y ρ W γ) :
    lawWith (RH C' O g) (each ρ.K (fun j => below (.offset tk mu j)) >>= fun y =>
      each ρ.K (fun j => pick (fun y => below (.f y)) ρ.filt (points A total mu y u j)) >>= f) t =
    lawWith (RH C' O g) (f fun j => pickOf g (ptsAt g A total (tk, mu) u j)) t := by
  have e := lawWith_each (RH C' O g) t (p := fun j => below (.offset tk mu j)) (v := fun j => (seedAt g (tk, mu) j).2) fun j =>
    (lawWith_ask _ (Sum.inl (Ideal.Call.offset tk mu j)) t).trans ((ans_offset C' O g tk mu j t).trans (by rw [hs]; rfl))
  exact (law_pure_bind e).trans (law_pure_bind (lawWith_each (RH C' O g) t fun j => law_pick C' O g t _))
end
attribute [local irreducible] pickOf
variable {C' O g} {s : Front ρ W (Wait ρ W)} {k : Relay ρ W} {t : Ideal.State ρ W.qC} {n tk : Fin W.qC} {mu : Dig} {i : Fin ρ.n}
  {a : Slot ρ W} {F : (Call.ask n tk mu : Call ρ W).Reply × Front ρ W (Wait ρ W) → ℝ≥0∞}
  {F' : (Call.ask n tk mu : Call ρ W).Reply × Right ρ W → ℝ≥0∞}
abbrev leftValue (O : Opener ρ Cn) (g : (z : Sp W) → SV W Cn z) (s : Front ρ W (Wait ρ W)) (i : Fin ρ.n) (a : Slot ρ W)
    (F : (Call.ask n tk mu : Call ρ W).Reply × Front ρ W (Wait ρ W) → ℝ≥0∞) : ℝ≥0∞ :=
  let u := digitsAt g (tk, mu); let x := ptsAt g s.k.A a.total (tk, mu) u
  mean (fixed g (late O cellGet s n tk mu i a u x fun j => pickOf g (x j))) F
section
variable (h : Rel C' O g s (k, t)) (hm : s.book.may n tk mu = some (i, a))
  (le : ∀ r s' u', Rel C' O g s' u' → F (r, s') ≤ F' (r, u'))
include h hm le
theorem cont_note (nf : ¬ (a.full s.x.img tk).isSome) : leftValue O g s i a F ≤
    mean (lawWith (RH C' O g) (rightCont k n tk mu i a (digitsAt g (tk, mu))) t) fun r => F' (r.1.1, r.1.2, r.2) := by
  obtain ⟨i₀, S, -, hs⟩ := h.slots tk a (Book.may_iff.1 hm).2.1
  unfold rightCont leftValue late
  dsimp only
  rw [if_neg nf, if_neg (by rw [show k.x = _ from h.img]; exact nf), law_picks C' O g hs, lawWith_map', lawWith_sample, fixed_map,
    fixed_sample, ← show k.A = s.k.A from h.kA, mean_map, mean_map, mean_map]
  exact mean_mono _ fun f _ => le _ _ _ (h.note hm nf f)
theorem cont_full (hf : Facts C' O) (full : (a.full s.x.img tk).isSome) (test : testAt g (tk, mu) = some (digitsAt g (tk, mu))) :
    ∃ v, leftValue O g s i a F ≤ v ∧
      mean (lawWith (RH C' O g) (rightCont k n tk mu i a (digitsAt g (tk, mu))) t) (fun r => F' (r.1.1, r.1.2, r.2)) =
      mean (each ρ.K fun _ => coin O.φ) fun fail => if n = tk ∧ ∃ j, fail j then
        F' (some none, { k with book := k.book.stop n }, { t with used := markOf t tk i none }) else v := by
  obtain ⟨i₀, S, ht, hs⟩ := h.slots tk a (Book.may_iff.1 hm).2.1
  obtain ⟨hn, hi, hl⟩ := h.ok.may_seat hm
  have lead : i = i₀ ↔ n = tk := by
    obtain ⟨l, e, y, -⟩ := h.ok.slot tk a (Book.may_iff.1 hm).2.1
    cases ht.symm.trans e
    exact ⟨fun x => hl.2 (x ▸ y), fun x => (hl.1 x).unique y⟩
  have named : Named tk mu (g (.inr (.gm (head mu)))) := by
    unfold testAt at test; split_ifs at test with c; exact c.1
  unfold rightCont
  dsimp only
  rw [if_pos (by rw [show k.x = _ from h.img]; exact full), lawWith_map', below, lawWith_ask, RH_box, mean_map,
    mean_peek O g t _ tk mu i hs ⟨by rw [show t.lost = _ from h.lost]; nofun, full, hi, (h.used tk i).trans (usedOf_free hm)⟩ named]
  refine ⟨_, ?_, congrArg _ (funext fun fail => if_congr (and_congr_left' lead) rfl rfl)⟩
  have left : leftValue O g s i a F = mean (showsLaw s n tk mu i a
      (ptsAt g s.k.A a.total (tk, mu) (digitsAt g (tk, mu))) (oneAt O g s a (tk, mu))) fun z =>
      F (showsMk s n tk mu i a (ptsAt g s.k.A a.total (tk, mu) (digitsAt g (tk, mu))) (oneAt O g s a (tk, mu)) z) := by
    unfold leftValue late
    dsimp only
    rw [if_pos full]
    rcases e : s.x.plan (tk, mu) with _ | q
    · exact (congrArg (mean · F) ((fixed_map g _ _).trans (congrArg _ (fixed_sample g _)))).trans (mean_map ..)
    · rw [plan_eq h hm e]
      exact (congrArg (mean · F) ((fixed_map g _ _).trans (congrArg _ (fixed_sample g _)))).trans (mean_map ..)
  rw [left, showsLaw, funext (sums_law h hm full _ hf ht), mean_each_map]
  refine mean_mono _ fun z _ => (le _ _ _ (h.give hm full _ test _ z)).trans_eq (congrArg F' (Prod.ext ?_ rfl))
  rw [show k.x = _ from h.img]
  exact congrArg (some <| some ·) (funext fun j => Prod.ext (oneAt_fst _ j hi) rfl)
end
variable (C' O g)
theorem step_ask (hf : Facts C' O) (n tk : Fin W.qC) (mu : Dig) : StepOk C' O g (.ask n tk mu) := by
  rintro s ⟨k, t⟩ F F' h - le
  have may : k.book.may n tk mu = s.book.may n tk mu := by rw [show k.book = _ from h.book]; rfl
  have flt : (s.book.may n tk mu).filter (fun _ => ¬ s.lost) = s.book.may n tk mu := by
    rcases s.book.may n tk mu with _ | x <;> simp [h.live]
  rw [right_eq, mean_map, ih_ask, may]
  simp only [waiting, flt]
  rcases hm : s.book.may n tk mu with _ | ⟨i, a⟩
  · exact pure_le (le _ _ _ h)
  obtain ⟨i₀, S, -, hs⟩ := h.slots tk a (Book.may_iff.1 hm).2.1
  dsimp only
  rw [law_tests C' O g hs, fixed_bind, fixed_tested g (tk, mu)]
  refine (congrArg (mean · F) (PMF.pure_bind _ _)).trans_le ?_
  by_cases c : Named tk mu (g (.inr (.gm (head mu)))) ∧ low ρ.wb (g (.inl (tk, mu))) ∧ narrow (digitsAt g (tk, mu))
  swap
  · rw [if_neg c, show testAt g (tk, mu) = none from if_neg c]; exact pure_le (le _ _ _ h)
  have test : testAt g (tk, mu) = some (digitsAt g (tk, mu)) := if_pos c
  have go : mean (fixed g ((picked s.k.A a.total tk mu (digitsAt g (tk, mu))).via route >>= fun p =>
      late O cellGet s n tk mu i a (digitsAt g (tk, mu)) p.1 p.2)) F = leftValue O g s i a F := by
    rw [fixed_bind, fixed_picked g _ _ (tk, mu)]; exact congrArg (mean · F) (PMF.pure_bind _ _)
  rw [if_pos c, test, Option.elim_some, fixed_bind, fixed_sample, mean_bind]
  refine le_of_le_of_eq ?_ (mean_draw ..).symm
  rw [show (a.full k.x tk).isSome = (a.full s.x.img tk).isSome by rw [show k.x = _ from h.img],
    show k.x n = s.x.img n from congrFun h.img n]
  by_cases y : (a.full s.x.img tk).isSome ∧ n = tk
  · obtain ⟨v, hv, e⟩ := cont_full h hm le hf y.1 test
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 y.1
    have hd := (Option.filter_eq_some_iff.1 hd).1
    have st : (s.x.img n).stops O = coin (1 - (1 - O.φ) ^ ρ.K) := by
      rw [y.2]; cases e : s.x.img tk <;> rw [e] at hd <;> cases hd
      rfl
    rw [if_pos y, mean_pure', if_neg Bool.false_ne_true, e, st]
    obtain ⟨yf, rfl⟩ := y
    simp only [true_and]
    rw [fails_law hf.φ.1 hf.φ.2]
    refine mean_mono _ fun b _ => ?_
    cases b
    · exact go.trans_le hv
    · exact (mean_pure _ _).trans_le (le _ _ _ (h.stop hm (if_pos ⟨yf, rfl⟩).symm))
  rw [if_neg y]
  refine mean_mono _ fun b _ => ?_
  cases b
  swap
  · exact pure_le (le _ _ _ (h.stop hm (if_neg y).symm))
  refine go.trans_le ?_
  by_cases full : (a.full s.x.img tk).isSome
  · obtain ⟨v, hv, e⟩ := cont_full h hm le hf full test
    refine hv.trans_eq (Eq.trans ?_ e.symm)
    simp only [show ¬ n = tk from fun x => y ⟨full, x⟩, false_and, if_false, mean_const]
  · exact cont_note h hm le full
end Rime.Mldsa87.Box.Join
