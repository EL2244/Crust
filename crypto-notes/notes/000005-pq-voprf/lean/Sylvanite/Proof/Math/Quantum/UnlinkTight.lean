import Sylvanite.Spec.Final.QUnlinkTight
import Sylvanite.Proof.Math.Quantum.DevCount
import Sylvanite.Proof.Math.Quantum.QSuites
import Sylvanite.Proof.Math.Final.UnlinkMarked
import Sylvanite.Proof.Math.Leak.QSecure
import Sylvanite.Proof.Math.Leak.QExtraMain
import Sylvanite.Proof.Math.Sponge.Extra
import Sylvanite.Proof.Math.Sponge.QSecure
/-! `QUnlinkTight` for the verifiable suites. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum Seeding Privacy
open _root_.Sylvanite.Comp hiding pure bind

theorem qtries_ok {e : ℕ} (h : e = 39 ∨ e = 42) :
    (1 + 1026 / 1025 * (2 ^ e : ℝ≥0∞)⁻¹) * (rt (2 ^ e)⁻¹ + rt (2 * (2 ^ num(digestBits))⁻¹)) ^ 2 ≤
      1026 / 1025 * (2 ^ e)⁻¹ := by
  grw [add_sq_le' (2 ^ 20) (by norm_num), rt_sq, rt_sq]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv,
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one]
  rcases h with rfl | rfl <;> set_option exponentiation.threshold 800 in norm_num

theorem qcount_le (p : ℝ≥0∞) (n T : ℕ) (a : ℝ≥0∞) :
    (rt (n * (1026 / 1025 * p) * a) + T * rt (8 * (T * (2 ^ num(digestBits))⁻¹))) ^ 2 ≤
      n * (513 / 512 * p) * a + qcollRest T := by
  refine (add_sq_le' 1024 (by norm_num) _ _).trans (add_le_add ?_ ?_)
  · have : (1 + ((1024 : ℕ) : ℝ≥0∞)⁻¹) * (1026 / 1025) ≤ 513 / 512 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num
    grw [rt_sq, ← this]
    exact le_of_eq (by ring)
  · rw [mul_pow, rt_sq, show (1 + ((1024 : ℕ) : ℝ≥0∞)) * (T ^ 2 * (8 * (T * (2 ^ num(digestBits))⁻¹)))
      = T ^ 3 * (8200 * (2 ^ num(digestBits))⁻¹) by push_cast; ring, qcollRest, div_eq_mul_inv]
    gcongr
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    set_option exponentiation.threshold 800 in norm_num

theorem countCore_apart {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Λ B} {e : ℕ}
    (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {S : Scheme (TQ C N) (TR C N) Λ}
    {X : S.ClientSim} {I} (he : e = 39 ∨ e = 42) (H : Checks checkDig X B I (2 ^ e)⁻¹) (f : S.Free wStr)
    (hs : ∀ k t l, (X.start k t l).Cost wStr 0) (hf : ∀ st r, (X.finish st r).Cost wStr 0)
    (hn : ∀ k d t x, (X.fn k d t x).Cost wStr 0) (M) :
    S.CountCore X (qromT β M) (513 / 512 * (2 ^ e)⁻¹) fun a b => qcollRest (a + b) := by
  intro α A lim qH qL qS qF a hA
  have f := f.simulated (X := X.kept) (fun _ _ _ => (hs ..).map _) (fun _ _ => (hf ..).map _) hn false
  rw [serve_apart β (f.clients lim)]
  exact Kept.countCore_qrom checkDig checkDig_le H (qtries_ok he) (qcount_le _) _ _ lim qH qL qS qF a
    (bound_apart β hA)

theorem QBundle.unlinkTight {Q Leak : Type} {R : Q → Type} {ι : ∀ q, Comp Bytes (RB Bytes Block) (R q)}
    {S : Scheme Q R Leak} {X : S.ClientSim} {good M} {k : Numbers} {w : ℕ}
    (h : QBundle ι S X good M k.b (w + 1))
    (d : S.CountCore X ((Qrom M).via ι) (513 / 512 * (2 ^ k.e)⁻¹) fun a b => qcollRest (a + b)) (good') :
    UnlinkQrom ((S.lower ι).play good' (Qrom M)) S.nOut 0 (w + 2) k := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, z⟩ := h.unpack
  intro R m D len A n U hD a hU
  have t : n.told 0 = n := by simp [Count.told]
  simp only [t] at hU ⊢
  obtain ⟨k1, k2, k3⟩ := z n U 0 (.inl rfl) hU
  have u : (S.lower ι).unlinkProb R D m A = S.unlinkProb R D m (upA ι j A) := by
    simp only [unlinkProb, ← withClients_down ι S, downA_map, downA_wrap, unlink_down, downA_upA e]
  refine u.trans_le ((H.unlink_tight hD h.nOut (a.hash.upA c)
    (a.load.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wLoad, Cli.wLoad]).upA
    (a.start.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wStart, Cli.wStart]).upA
    (a.finish.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wFinish, Cli.wFinish]).upA
    d R).trans ?_)
  have k4 : qcollRest (n.hash + cL * n.load + n.finish) ≤ qcollRest U := by
    unfold qcollRest; gcongr; exact k3
  rw [add_zero, show k.qtries R = R * (513 / 512 * (2 ^ k.e)⁻¹) by
    rw [Numbers.qtries, div_eq_mul_inv _ (2 ^ k.e), mul_assoc], ← qrest_ge]
  refine add_le_add le_rfl ((add_le_add (add_le_add k2 (k1.trans (qrest_mono n w))) k4).trans ?_)
  rw [add_right_comm, add_comm, ← two_mul]
  gcongr; norm_num

variable {Leak Leak' : Type} {S : Scheme Bytes (RB Bytes Block) Leak} {good} {M : Reg Bytes}
  {k : Numbers} {w : ℕ}

theorem UnlinkQrom.mapLeak (f : Leak → Leak') {o} (h : UnlinkQrom (S.play good (Qrom M)) o 0 w k) :
    UnlinkQrom ((S.mapLeak f).play good (Qrom M)) o 0 w k := fun R m D len A n T x a w => by
  have := h R m D len _ n T x (a.seeing (Unlink.relabel f)) w
  simpa only [play, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_unlink f _ _ _)]
    using this

theorem UnlinkQrom.addLeak {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c} (hE : Completes E c)
    (h : UnlinkQrom (S.play good (Qrom M)) S.nOut 0 w k) :
    UnlinkQrom ((S.addLeak E).play good (Qrom M)) S.nOut c w k := fun R m D len A n T x a u => by
  have t : (n.told c).told 0 = n.told c := by simp [Count.told]
  have := h R m D len ((Tell.unlink S.nOut len).told E A) (n.told c) T x (within_unlink hE.cost a) (by simpa only [t] using u)
  simp only [t] at this
  exact ((hE.qtold S good M).unlink R m D len A x).trans_le this

variable {P : Params} {C : Consts P}

theorem Data.qunlinkTight {N : Proofs P C.hashes} {T : Setting C N} {b e o : ℕ} {setup}
    (hS : (C.suite N).SelSound (2 ^ e)⁻¹) (hn : P.nChk ≠ 0) (he : e = 39 ∨ e = 42) (ho : P.nMain = o)
    {K : ℝ≥0∞} {D : Data C N} (h : T.data setup = D) (c : T.QTightCores b) (f : ℕ → Leak) (M) :
    UnlinkQrom (D.qplay f M) o 0 12 ⟨K, b, e⟩ := by
  subst h ho
  exact UnlinkQrom.mapLeak f ((c.bundle M).unlinkTight (k := ⟨K, b, e⟩) (w := 10)
    (countCore_apart T.β (X := clientSim T.W T.Good) he
      (checks T.W T.Good hS hn _ (fun b => (wValidate_cost T.W (cut b)).map _)
        fun b => (loadShort_cost b).map _) (free_typed ..) (free_start T.W T.Good)
      (free_finish T.W T.Good) (fun _ _ _ _ => free_liftR _) M) _)

theorem Data.qunlinkTightL {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F}
    {p : Nizk.KeyCfg P} {T : Setting C (proofs C.hashes c p)} {b e o : ℕ} {setup}
    (hS : (C.suite (proofs C.hashes c p)).SelSound (2 ^ e)⁻¹) (hn : P.nChk ≠ 0)
    (he : e = 39 ∨ e = 42) (ho : P.nMain = o) {K : ℝ≥0∞} {D : Data C (proofs C.hashes c p)}
    (h : T.data setup = D) (a : T.QLeakCores (shows _ c p) b) {Λ}
    {E : View → Comp Bytes (RB Bytes Block) (_ → Λ)} {n} (hE : Completes E n) (M) :
    UnlinkQrom ((D.specL.addLeak E).play D.good (Qrom M)) o n 12 ⟨K, b, e⟩ := by
  subst h ho
  exact UnlinkQrom.addLeak hE ((a.bundle (k := ⟨K, b, e⟩) M).unlinkTight (k := ⟨K, b, e⟩) (w := 10)
    (countCore_apart T.β he (Sylvanite.Leak.checks _ T.W T.Good hS hn) (free_typed ..)
      (Sylvanite.Leak.free_start _ T.W T.Good) (Sylvanite.Leak.free_finish _ T.W T.Good) (fun _ _ _ _ => free_liftR _) M) _)

end Sylvanite.Final
