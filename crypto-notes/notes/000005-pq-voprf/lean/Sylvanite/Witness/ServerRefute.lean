import Sylvanite.Witness.ServerCounts
import Sylvanite.Witness.CountOncePaid
/-! From a winning attacker with zero assumption terms to the failure of a bound of the claims. -/
open ENNReal
namespace Sylvanite.Witness.Counts
open Final Final.Model Final.Scheme Bridge
variable {P : Params} {C₀ : Consts P} {N : Proofs P C₀.hashes} {T : Setting C₀ N} {k : Numbers}
  {Z : Suite} [Nonempty (Fin Z.P.m)] {C : Z.Setup} {red : Reductions Z ℕ}
  {S : Scheme Bytes (RB Bytes Block) ℕ} {good : Bytes → Bytes → Comp Bytes (RB Bytes Block) Bool}
  {n e v : ℕ} {a : ℝ≥0∞}

/-- The named attacker `A` separates a changed scheme from the real one. It stays within `n`; its
advantage is `changed` against the changed scheme and `real` against the real one, where `p` is
allowed; the reductions of the claims gain `terms` from it. Nothing here bounds the time of `A`:
that it is efficient is read from its definition. -/
structure Separates {G : Type} {RG : G → Type} {α : Type} (A : Rom.Adv G RG α) (s : G → List Srv)
    (c : G → List (Cli Unit)) (n : Count) (p changed terms real : ℝ≥0∞) : Prop where
  within : Within A s c n
  wins : p + 1 / 2 ≤ changed
  terms : terms ≤ 1 / 2 ^ 80
  loses : real ≤ p + 1 / 2 ^ 70

/-- The simulator of the POPRF claim. -/
noncomputable abbrev sim₀ (D : Data C₀ N) : Simulator Rom Rom ℕ :=
  (D.spec.simulator D.last D.sim (M := Rom)).mapLeak id

theorem half_le {j : ℕ} (hj : 1 ≤ j) : (1 / 2 : ℝ≥0∞) ≤ 1 - 1 / 2 ^ j := by
  refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (a := 1 / 2 ^ j) (b := 1 / 2 ^ 1) ?_ 1)
  · simp
  · gcongr; norm_num

theorem not_half : ¬ (1 / 2 : ℝ≥0∞) ≤ 1 / 2 ^ 80 := by
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]; simp; norm_num

theorem gap_eq (p p' : PMF Bool) : gap (p true) (p' true) = adv p p' := rfl

section
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak α β : Type} {M : Model Q R}
  {S : Scheme Q R Leak}

theorem does_careful (ident t xs xs' k) : Does (Twice.careful S M ident t xs xs' k) 2 0 :=
  fun w b _ h _ => (Twice.careful_cost (v := Sum.elim (fun _ => 0) w) (fun _ _ => Omu.calls_alone ..)
    (fun _ _ => Omu.calls_alone ..) (fun _ _ => Omu.calls_alone ..) (h t) ..).mono (by simp; omega)

theorem Client.careful {a b f} (c : Client S a b f) (ident t xs xs' k) :
    Model.Hashes (Twice.careful S M ident t xs xs' k) (a + 2 * (b + f)) :=
  (Twice.careful_cost (e := 0) (fun _ _ => Omu.cost_alone (c.validate ..))
    (fun _ _ => Omu.cost_alone (c.blind ..)) (fun _ _ => Omu.cost_alone (c.finalize ..))
    (fun _ => le_rfl) ..).mono (by simp; omega)

theorem all_subst {p : α → Prop} {c : Comp Q R α} (h : Omu.All p c) (g : ∀ q, Comp Q' R' (R q)) :
    Omu.All p (c.subst g) := by
  induction c with
  | pure a => exact h
  | query q k ih => exact .bind _ fun r => ih r (h r)
  | sample p k ih => exact fun b => ih b (h b)

theorem cost_bind_all {w : Q → ℕ} {p : α → Prop} {c : Comp Q R α} {f : α → Comp Q R β} {n m}
    (hc : c.Cost w n) (ha : Omu.All p c) (hf : ∀ a, p a → (f a).Cost w m) :
    (c >>= f).Cost w (n + m) := by
  induction hc with
  | pure a n => exact (hf a ha).mono (by omega)
  | query q k n _ ih => exact Cost.query' (fun r => ih r (ha r)) (by omega)
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (ha b)

end

variable (h : Ready T k)
include h

theorem Ready.omu_le {A} (b : OmuBound (S.play good Rom) S C red k) (d : Does A e 0)
    (hh : Model.Hashes A n) (hn : n ≤ 2 ^ 78) (he : e ≤ 2 ^ 22) :
    S.omuAdv A ≤ k.K * assumed (against C (red.omu 1 A)) + 1 / 2 ^ 80 :=
  (b A _ _ (d.atServers hh le_rfl) Nat.one_pos rfl rfl rfl
    (le_trans (Nat.le_add_right ..) (work_le hn he (by omega) (by omega)))).trans
    ((le_self_add.trans le_self_add).trans (h.all_le _ (q := 0) (q' := 0) (by omega) (by omega)))

theorem Ready.omuAll_le {A} (b : OmuAllBound (S.play good Rom) S C red k) (d : Does A e 0)
    (hh : Model.Hashes A n) (hn : n ≤ 2 ^ 78) (he : e ≤ 2 ^ 22) :
    S.omuAdv A ≤ k.K * assumed (against C (red.prf 1 (S.omu A))) + 1 / 2 ^ 80 :=
  (b A _ _ (d.atServers hh le_rfl) Nat.one_pos
    (le_trans (by omega) (work_le (v := 0) (s := 0) hn he (by omega) (by omega)))).trans
    (le_self_add.trans (h.all_le _ (q' := 0) (Nat.zero_le _) (Nat.zero_le _)))

theorem Ready.poprf_le {A Y} (b : PoprfBound (S.play good Rom) S Y C red k) (d : Does A e 1)
    (hh : Model.Hashes A n) (hn : n ≤ 2 ^ 78) (he : e ≤ 2 ^ 22) :
    S.poprfAdv Y A ≤ k.K * assumed (against C (red.prf 1 A)) + 1 / 2 ^ 80 :=
  (b A _ _ (d.atServers hh le_rfl) Nat.one_pos
    (le_trans (by omega) (work_le (v := 1) (s := 0) hn he (by omega) (by omega)))).trans
    (le_self_add.trans (h.all_le _ (q' := 0) (Nat.zero_le _) (Nat.zero_le _)))

theorem Ready.password_le {A g p s} (b : PasswordBound (S.play good Rom) C red k)
    (d : Within A Pw.srvCalls Pw.cliCalls (few n e v s)) (hn : n ≤ 2 ^ 78) (he : e ≤ 2 ^ 22)
    (hv : v ≤ 1) (hs : s ≤ 2) :
    S.pwAdv g p A ≤ p + (k.K * assumed (against C (red.pw 1 g p A)) + 1 / 2 ^ 80) := by
  refine (b g p A _ _ d Nat.one_pos (le_trans (by omega) (work_le hn he hv hs))).trans ?_
  rw [add_assoc, add_assoc, ← add_assoc (k.server ..)]
  exact add_le_add le_rfl (h.all_le _ hs (Nat.zero_le _))

omit [Nonempty (Fin Z.P.m)] in
theorem Ready.not_popriv1 {A : Rom.Adv Pop1 _ Bool} (d : Within A Pop1.calls (fun _ => []) (few n 0 0 2)) (hn : n ≤ 2 ^ 78)
    (w : 1 / 2 ≤ S.popriv1Adv A) : ¬ Popriv1Bound (S.play good Rom) k := fun b => by
  refine not_half (w.trans ((b A _ _ d (le_trans (Nat.le_add_right ..)
    (work_le hn (by omega) (by omega) le_rfl))).trans ?_))
  refine (mul_le_mul_right (h.client_le le_rfl) _).trans ?_
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]; simp; norm_num

omit h [Nonempty (Fin Z.P.m)] in
theorem absurd_of {K x : ℝ≥0∞} (w : 1 / 2 ≤ a) (z : x = 0) (b : a ≤ K * x + 1 / 2 ^ 80) : False :=
  not_half (by simpa only [z, mul_zero, zero_add] using w.trans b)

omit h [Nonempty (Fin Z.P.m)] in
theorem loses_of {K x p : ℝ≥0∞} (z : x = 0) (b : a ≤ p + (K * x + 1 / 2 ^ 80)) : a ≤ p + 1 / 2 ^ 70 :=
  b.trans (by rw [z, mul_zero, zero_add]; gcongr <;> norm_num)

omit h [Nonempty (Fin Z.P.m)] in
theorem needed_of {x : ℝ≥0∞} (w : 1 - 1 / 2 ^ 70 ≤ a)
    (b : a ≤ x + 1 / 2 ^ 80) : 1 - 1 / 2 ^ 69 ≤ x := by
  refine le_trans ?_ (tsub_le_iff_right.2 (w.trans b))
  rw [tsub_tsub]; refine tsub_le_tsub_left ?_ _
  rw [← toReal_le_toReal (by finiteness) (by finiteness), toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

end Sylvanite.Witness.Counts
