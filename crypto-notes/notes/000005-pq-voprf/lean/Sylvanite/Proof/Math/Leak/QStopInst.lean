import Sylvanite.Proof.Math.Leak.QAimCore
import Sylvanite.Proof.Math.Leak.QAimCount
import Sylvanite.Proof.Math.Leak.QAimOps
import Sylvanite.Proof.Math.Leak.QStopLight
import Sylvanite.Proof.Math.Leak.QStopFail
import Sylvanite.Proof.Math.Leak.QRedInst
import Sylvanite.Proof.Math.Quantum.ListShort
import Sylvanite.Proof.Math.Quantum.StopInst
/-! Pseudorandomness and guessing with leakage and reductions on two lists. -/
open ENNReal
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Sylvanite.Final.QPrfL
open Nizk Consts Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Sylvanite.Cost Leak Setting
open Quantum hiding hon
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {M : Reg Bytes} {α : Type}

theorem CalmL.thin {N : Proofs P C.hashes} {T : Setting C N} {κ : T.PrfKit} {cc cv} (h : CalmL κ cc cv)
    {E : (C.suite N).cl.Thin} (hE : ∀ u, E.Implements (κ.X u)) (π phys) :
    CalmL (κ.swap π (fun _ => E.qext _ _ _) phys) cc cv :=
  have ⟨a, _, _, _, b, c, d, d', e⟩ := h
  ⟨a, _, _, _, b, c, d, d', fun u ctx M _ _ A H j n m h₁ h₂ h₃ h₄ k s L W =>
    (e u ctx M A H j n m h₁ h₂ h₃ h₄ k s L W).trans_eq (by rw [E.pr_qext (hE u)])⟩

theorem ReadyL.frugalM {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N} {kept} {κ : T.PrfKit}
    {ρ E Y c pub K b} [Nonempty (Fin (C.suite N).P.m)] (h : ReadyL L kept κ ρ E Y c pub K b) {G RG β}
    {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} {A : (Qrom M).Adv G RG β}
    {u qH qU qE qF qV qS qN V} (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN)
    (w : qH + 2 ^ 43 * (u + 1) + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + 2 ^ 39 * qS + 2 ^ 5 * qN + 1 ≤ V)
    (ho : ∀ p v n, Owns p v A n → Owns (M := T.qmodel M) p (onStr v) B n) :
    (T.thin ρ E Y c pub).FrugalM T κ.π (makerL L T kept) u (restSL L T B) A V (2 ^ 33 * V) qE := by
  obtain ⟨_, cr, z, z₁, z₂⟩ := h.sizes
  have s := OuterL.slimBoundS h.outer hB
  refine ⟨h.key.starts, fun two m k => ?_, fun p v a n hn two m k => (expS_strings (h.keys.calls u) (fun q => (h.plain q).odd v)
    (p := p) (a := a) (fun l => (owns_restSL (ho (fun | .act I => p I | _ => a)
      (fun b => if Used b then 0 else v b) n (hn.mono_weight ?_)) l).mono_weight ?_)
    (fun l => (s l).eval) two m k).mono_weight ?_⟩
  · have m' := Nat.mul_le_mul_right qS h.outer.cores.main.2
    have r := Nat.mul_le_mul_right qE z₂
    obtain ⟨a₁, a₂, a₃, a₄⟩ := exp_counts (u := u) (d := standIn κ.π) (h.keys.calls u) z z₁
      (by norm_num) s two m k
    refine ⟨a₁.mono (by omega), a₂.mono ?_, a₃, a₄⟩
    clear a₁ a₂ a₃ a₄ s hB ho
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ 43 * (u + 1) = y := ⟨_, rfl⟩
    rw [hy] at w ⊢
    clear hy
    have e : (2 ^ 32 + (cr + cr) + 7) * qE ≤ (2 ^ 33 + 7) * qE := Nat.mul_le_mul_right _ (by omega)
    refine (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left e _) _) _) _).trans ?_
    clear e r
    generalize P.nMain * qS = x at m' ⊢
    norm_num at w ⊢
    omega
  · rintro (((_ | _) | _) | _) <;> exact le_rfl
  · rintro (((_ | _) | _ | _) | _) <;> exact le_rfl
  · rintro ((_ | _ | _ | _ | _) | (_ | _) | _) <;> exact le_rfl

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k)
include s z eβ eW

theorem keys_lazy (E : (C.suite (proofs C.hashes c k)).cl.Thin) (u O) :
    ((iter (mkK (shows C.hashes c k) T) u).subst (via₂ (lazyTyped T.β))).eval O =
      ((iter (mkK (shows C.hashes c k) T) u).subst (via₂ T.β.read)).eval O := by
  have y := T.progAlikeL h f s z eβ eW O
  have a : ∀ {ρ : ∀ q : (C.seeding _).Q, Comp Bytes (RB Bytes Block) ((C.seeding _).R q)}
      {H : ∀ q, TR C (proofs C.hashes c k) q},
      (∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q))) →
      ((iter (mkK (shows C.hashes c k) T) u).subst (via₂ ρ)).eval O =
        ((iter (mkK (shows C.hashes c k) T) u).subst (via₂ fun q => .pure (H (.inr q)))).eval O :=
    fun {ρ H} e => by
      have : ∀ q, (ρ q).eval O = PMF.pure (H (.inr q)) := fun q =>
        (eval_subst_of (H := O) O (fun b => .pure (O b)) (fun _ => rfl) _).symm.trans
          (by rw [TS.read_pure e]; rfl)
      exact (eval_subst_of (H := fun q => H ((into C (proofs C.hashes c k)).img q).1 |> ((into C (proofs C.hashes c k)).img q).2) O _
        (by rintro (_ | _ | _) <;> exact this _) _).trans
        (eval_subst_of _ O _ (by rintro (_ | _ | _) <;> rfl) _).symm
  refine (a (H := lazyFn O T.β) (lazyTyped_at _ O)).trans (Eq.trans (congrArg (Comp.eval O) ?_)
    (a (H := fullFn T.β O) (Seeding.read_at _ _ O)).symm)
  clear a
  change SameP _ _ _
  induction u with
  | zero => exact .pure _
  | succ n ih => exact ih.bind fun _ => (same_mkK T y (fun _ _ => rfl) fun _ _ => rfl).bind fun _ => .pure _

variable {a : ℕ} (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) (κ : T.PrfKit) (π)
  {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃] {Y cc pub} {n b : ℕ}
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  (r : ReadyL (shows C.hashes c k) (keptLazy C c k) (κ.swap π (fun _ => (ok.thin C.hashes hn ha pk).qext _ _ _)
    fun _ => ProofSys.Thin.qext_physical _) (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub n b)
  (hp : ∀ a mat, (pub a mat).Ends fun o => ∀ key, o = some key → ShortPk C k key.π)
include r hp

theorem stopsL (b' : ℕ) (good) (zs : LazySizes C c k) (hT : TS.Tags T)
    (hf : Pr (T.model.run (hon T.sch.fresh.make)) (·.2 = none) ≤ 1 / 2 ^ 230)
    (κ₁ : ∀ u, (regE T (ok.thin C.hashes hn ha pk) (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C _ (u + 1) M ↪ K₂)
    (κ₃ : ∀ u, (M.on (TS.inD T (u + 1) (ok.thin C.hashes hn ha pk) M)).D ↪ K₃) :
    let U := T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub
    let L := shows C.hashes c k
    U.PseudorandomH T π κ₁ κ₂ (makerL L T (keptLazy C c k)) (((T.SL L).lower T.β.lower).play good (Qrom M))
      ((T.SL L).lower T.β.lower) ⟨n, b, b'⟩ (prfOn L T) (simulatorT L T U π hT κ.pick κ₃) ∧
    U.GuessingH T π κ₁ κ₂ (makerL L T (keptLazy C c k)) (((T.SL L).lower T.β.lower).play good (Qrom M))
      ⟨n, b, b'⟩ (guessOn L T) := by
  obtain ⟨_, _, hq, hX, hκ⟩ := r.calm
  have hL := r.outer.cores.ok
  have st : ∀ u (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) Bool) (A : RestS T M Bool) two (m : ℕ+) {V},
      A = restSL (shows C.hashes c k) T B → T.Lazy B → (∀ key, (expG (u := u) T (ok.thin C.hashes hn ha pk) (lazyTyped T.β)
        (standIn π) (makerL (shows C.hashes c k) T (keptLazy C c k)) A two m key).Cost wMulti V) →
      StopsL (shows C.hashes c k) (keptLazy C c k) (κ.swap π (fun _ => (ok.thin C.hashes hn ha pk).qext _ _ _)
        fun _ => ProofSys.Thin.qext_physical _) (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub u B two m
        (expRunG T _ (lazyTyped T.β) (standIn π) (makerL (shows C.hashes c k) T (keptLazy C c k)) (κ₁ u) (κ₂ u) V A two m) := by
    rintro u B _ two m V rfl hB hV
    exact Maker.realizes_single T _ (makerL _ T _) (exp_realizesG T _ (makerL _ T _)
      (eβ ▸ thin_single h f ok hn ha pk) (blockwise h f eβ) (κ₁ u) (κ₂ u) (B := fun Λ => restFromL _ T Λ B)
      (fun _ _ => rfl) two m
      hV hp fun key hk O τ G => val_exp_lazy h f s z eβ eW ok hn ha pk rfl (lazy_makerL h f s z eβ eW hk)
        (fun m => hB.restSL h f s z T eβ eW m) _ two m O τ G)
  refine ⟨⟨fun u V => ?_, fun A x σ q u e l V a hz aq hu he wl w => ?_⟩, fun g p A x σ q u e l V a hz aq hu he wl hl w => ?_⟩
  · have z₀ : SizesR (ok.thin C.hashes hn ha pk) (lazyTyped T.β) (lazySize T.β) 65 (2 ^ 23) (2 ^ 23) := by
      have : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) :=
        Nat.mul_le_mul (by have := zs.cl.2.1; omega) (by have := zs.cB; omega)
      rw [eβ]; exact lazy_sizes h f ok hn ha pk h.e (by have := zs.cl.2.2; omega)
    exact thin_cheapL (κ₃ u) _ r.outer z₀ (lightL_lazy h f zs eβ hL) (by norm_num) r.plain _
  · have a' := hu ▸ qboundL (T := T) a
    have w' := w
    have ql : q ≤ l := by simp only [Count.aim] at wl; omega
    simp only [Count.work] at w'
    have t := r.frugalM (A := A) (V := V) a' (by omega) fun _ _ _ o => o.upA
    have sm := fun two (m : ℕ+) hm => sums_thin _ (l := x.few) r.outer hq r.keys hX r.key a'
      (a'.hash.lite wLite_le) (by simp only [Count.few]; omega) hm
      (st u _ _ two m rfl (T.lazy_up h f s z eβ eW A) (t.aims (aq.mono ql) two m))
    obtain ⟨qa, h₁, h₂⟩ := aim_prfL (L := shows C.hashes c k) (T := T) a aq
    have el : x.eval ≤ l := by have := h₁.trans wl; omega
    have y := random_aimL _ (b' := b') (Y := simulatorT _ T (T.thin (lazyTyped T.β)
      (ok.thin C.hashes hn ha pk) Y cc pub) π hT κ.pick κ₃ u l) r.outer hq r.keys hX hκ good a hz hu he
      (restFromL_nil (L := shows C.hashes c k) (T := T) _ ▸ h₂ []) (h₁.trans wl) w (sm false l el) (sm true e he) (fail_leL hL r.keys.makes _ hf) fun W =>
        thin_aimL (n := 6 * (l : ℕ) + 1) (κ₃ u) (eβ ▸ thin_single h f ok hn ha pk) (TS.singles_bridge h f eβ) (hX _)
          (det_lazyTyped _) (fun _ => rfl) (hu ▸ a.key.mono_weight (by simp)) (q := l)
          (aq.mono ql) (Nat.lt_succ_self _) W (congrFun (TS.gameOf_lazy h f eβ s z eW ok hn ha pk
            (fun m => (T.lazy_up h f s z eβ eW A).restSL h f s z T eβ eW m)
            (keys_lazy h f s z eβ eW (ok.thin C.hashes hn ha pk) _) _ hT _ W).symm)
    exact ⟨y.1, y.2, t.ops fun _ _ _ _ _ x => x.withOps ((thriftyL_lazy h f zs eβ ok hn ha pk).exp_prf r.outer hu a ..)⟩
  · obtain ⟨cF, hF, hC⟩ := r.outer.cores.costs
    have n4 := Nat.mul_le_mul_right x.finish hF
    have w' := w
    have ql : q ≤ l := by simp only [Count.aim] at wl; omega
    simp only [Count.work] at w'
    have a' := pwBoundL (T := T) a
    have e₀ := pwPlain_eq (M := T.qmodel M) (p := p) (g := g) (T.XL (shows C.hashes c k))
      (Calls.upA (ι := T.β.lower) (j := askStr) hl)
    have hB := hu ▸ pwPrf_bound hC a' g p
    have t := r.frugalM (A := A) (V := V) hB (by omega) fun _ _ _ o => e₀ ▸ owns_pwPlainL o.upA g
    have sm := fun two (m : ℕ+) hm => sums_thin _ (l := x.few) r.outer hq r.keys hX r.key hB
      (pwPrf_liteL r.outer a' g p) (by simp only [Count.few]; omega) hm
      (st u _ _ two m rfl (T.lazy_pwPrfL h f s z eβ eW A g p) (t.aims (aq.mono ql) two m))
    obtain ⟨qa, h₁, h₂⟩ := aim_pwL r.outer a aq g p
    have el : x.eval ≤ l := by have := h₁.trans wl; omega
    have o := (thriftyL_lazy h f zs eβ ok hn ha pk).exp_pw (d := standIn π) r.outer hu a hl
    simp only [guessOn, e₀] at o ⊢
    exact ⟨guess_aimL _ r.outer hq r.keys hX hκ r.simKey good a hz hu he
      (restFromL_nil (L := shows C.hashes c k) (T := T) _ ▸ h₂ []) (h₁.trans wl) w
      (sm false l el) (sm true e he), t.ops fun _ _ _ _ _ x => x.withOps (o ..)⟩

end Sylvanite.Final.QPrfL
