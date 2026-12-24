import Sylvanite.Spec.Final.UnlinkTight
import Sylvanite.Proof.Math.Final.UnlinkMarked
import Sylvanite.Proof.Math.Final.SecureSuites
import Sylvanite.Proof.Math.Leak.SecureSuites
import Sylvanite.Proof.Math.Leak.ExtraMain
import Sylvanite.Proof.Math.Sponge.Extra
/-! `UnlinkTight` for the verifiable suites. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Scheme Model Suites Final.Dev Privacy
open _root_.Sylvanite.Comp hiding pure bind

theorem Scheme.Closed.unlinkTight {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type} {M : Model Q R}
    {ι : ∀ q, Comp Q R (R' q)} {S : Scheme Q' R' Leak} {X : S.ClientSim} {good l s f v ρ fs fk ε δ}
    (h : Closed M ι S X good l s f v ρ fs fk) (d : S.CountCore X (M.via ι) ε fun a b => δ (a + b))
    (hδ : Monotone δ) (h0 : 0 < S.nOut) (hf : 0 < f) {D : Head → PMF Bytes} {len : Head → ℕ}
    (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) {m qH qL qS qF T : ℕ} (lim : ℕ)
    {A : M.Adv Unlink (Unlink.Ans Leak) ℕ} (hH : Model.Hashes A qH) (hL : Calls A Unlink.wLoad qL)
    (hS : Calls A Unlink.wStart qS) (hF : Calls A Unlink.wFinish qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF ≤ T) : (S.lower ι).unlinkProb lim D m A ≤
      (1 + S.nOut * (lim * ε)) / m + (fk T + (qS * ρ + fs T) + δ T) := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, hl, k'⟩ := h.unpack
  obtain ⟨k1, k2⟩ := k' qH qL qS qF T hT
  have k3 : δ (qH + cL * qL + qF) ≤ δ T := hδ (by
    have := Nat.mul_le_mul_right qL hl
    have := Nat.le_mul_of_pos_left qF hf
    rw [mul_assoc] at hT; omega)
  have : (S.lower ι).unlinkProb lim D m A = S.unlinkProb lim D m (upA ι j A) := by
    simp only [unlinkProb, ← withClients_down ι S, downA_map, downA_wrap, unlink_down, downA_upA e]
  rw [this]
  exact (H.unlink_tight hD h0 (hH.upA c) hL.upA hS.upA hF.upA d lim).trans (by gcongr)

theorem cost_kept {Q R Λ} {S : Scheme Q R Λ} {X : S.ClientSim} {w : Q → ℕ}
    (hv : ∀ pk r, (S.validate pk r).Cost w 0) (hl : ∀ sh r, (S.stored sh r).Cost w 0)
    (hs : ∀ k t l, (X.start k t l).Cost w 0) (hf : ∀ st r, (X.finish st r).Cost w 1)
    (hn : ∀ k d t x, (X.fn k d t x).Cost w 0) (lim q s) :
    ((S.simulated X.kept false).clients lim q s).Cost w (Cli.wFinish q) := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩
  · exact .bind0 (hv ..) fun _ => .pure _ _
  · rw [clients]
    split_ifs
    exacts [.bind0 (hl ..) fun _ => .pure _ _, .pure _ _]
  · rw [clients]
    split
    exacts [.bind0 (((hs ..).map _).map _) fun _ => .pure _ _, .pure _ _]
  · rw [clients]
    split
    swap; · exact .pure _ _
    split_ifs
    · exact .pure _ _
    rename_i a st _ _
    obtain ⟨b, st, fl⟩ := st
    refine .bind (m := 0) (.bind (m := 0) ((hf ..).map _) ?_) fun _ => .pure _ _
    rintro ⟨⟨l, _ | d⟩, st'⟩
    · exact .pure _ _
    exact .bind0 (cost_mapM (fun xd => (hn ..).map _) _) fun _ => .pure _ _

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem countCore {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {Λ}
    {S : Scheme (Bytes ⊕ (C.seeding N).Q) (SumR (RB Bytes Block) (C.seeding N).R) Λ} {X : S.ClientSim}
    {J ε ε'} (h : DevHyp X (romZ β) (fun t => (digs t.2.1).Nodup) J ε) (hε : ε * (1 + ε') ≤ ε')
    (hc : ∀ lim q s, ((S.simulated X.kept false).clients lim q s).Cost wT (Cli.wFinish q)) :
    S.CountCore X (romT β) ε' fun a b => collRest (a + b) := by
  intro α A lim qH qL qS qF a b
  rw [romT_eq_romZ, serve_romZ]
  refine h.count hε A (fun t ht => ?_) a
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ht
  erw [step_romZ]
  refine (coll_le β (Cost.subst (w := Sum.elim Empty.elim wT) ?_
    (Cost.sim ?_ (b.hash.add b.finish) _))).trans ?_
  · rintro (e | q)
    exacts [e.elim, Cost.ask _]
  · rintro ((e | q) | q) s
    · exact e.elim
    · exact ((Cost.ask _).map _).mono (wT_le q)
    · exact (Cost.subst (w' := Sum.elim Empty.elim wT) (fun x => Cost.ask (Q := Empty ⊕ _)
        (R := SumR Empty.elim _) (.inr x)) (hc lim q s)).mono (Nat.zero_add _).ge
  · rw [show (Fintype.card (C.suite N).H.Dig : ℝ≥0∞) = 2 ^ num(digestBits) from Nizk.KeyCfg.card_digest]
    simp only [collRest]; gcongr; exact le_mul_of_one_le_left' one_le_two

theorem tries_ok {e : ℕ} (h : e = 39 ∨ e = 42) :
    ((2 ^ e : ℝ≥0∞)⁻¹ + (Fintype.card Digest : ℝ≥0∞)⁻¹) * (1 + 257 / 256 / 2 ^ e) ≤ 257 / 256 / 2 ^ e := by
  rw [Nizk.KeyCfg.card_digest, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    toReal_mul, toReal_add (by finiteness) (by finiteness), toReal_add (by finiteness) (by finiteness)]
  have : ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹.toReal ≤ 1 / 2 ^ 60 := by
    rw [toReal_inv, toReal_pow, toReal_ofNat, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹.toReal = x at this
  rcases h with rfl | rfl <;> norm_num at this ⊢ <;> linarith

theorem collRest_mono : Monotone fun U => collRest (U + 2 ^ 10) := fun a b h => by
  simp only [collRest]; gcongr

theorem unlinkTight_le (k : Numbers) (q U : ℕ) (x : ℝ≥0∞) :
    x + (collRest U + (q * (2 ^ k.b)⁻¹ + simRest U) + collRest U) ≤ x + k.client q U + 0 := by
  rw [add_zero]
  refine add_le_add le_rfl (le_trans ?_ (client_ge ..))
  calc _ = q * (2 ^ k.b)⁻¹ + simRest U + 2 * collRest U := by ring
    _ ≤ _ := by gcongr; norm_num

theorem Scheme.CountCore.shift {Q R Λ} {M : Model Q R} {S : Scheme Q R Λ} {X ε}
    (h : S.CountCore X M ε fun a b => collRest (a + b)) :
    S.CountCore X M ε fun a b => collRest (a + b + 2 ^ 10) := fun _ A l a b c d x y =>
  (h _ A l a b c d x y).trans (by
    have : a + d ≤ a + d + 2 ^ 10 := Nat.le_add_right ..
    simp only [collRest]; gcongr)

variable {T : Setting C N} {k : Numbers}

section
variable (hS : (C.suite N).SelSound (2 ^ k.e)⁻¹) (hn : P.nChk ≠ 0) (he : k.e = 39 ∨ k.e = 42) (good)
include hS hn he

theorem Setting.ClientCores.unlinkTight (h : T.ClientCores k.b) :
    UnlinkRom ((T.sch.lower T.β.lower).play good Rom) P.nMain 0 k := by
  intro R m D lens A n _ U hD a w
  obtain ⟨U, rfl, w⟩ := Count.split (x := 0) (n := n) (T := U) (by simpa [Count.told] using w)
  have d := countCore (Dev.hyp T.W T.Good T.β hS hn) (tries_ok he) (cost_kept (X := clientSim T.W T.Good)
    (fun pk _ => (Cost.liftR ((wValidate_cost T.W (cut pk)).map _)).map _)
    (fun sh _ => (Cost.liftR ((loadShort_cost sh).map _)).map _)
    (fun k t l => by
      simp only [clientSim]
      split
      swap; · exact .pure _ _
      split_ifs
      · exact .pure _ _
      exact (Cost.liftR (cost_liftZ (Suite.dummyBlind_wHc ..))).map _)
    (Leak.finish_wT T.W T.Good) fun _ _ _ _ => Cost.liftR (Leak.keyFn_wZ T.W T.Good ..))
  exact (h.closed.unlinkTight d.shift collRest_mono h.main.1 (by norm_num) hD R a.hash
    (a.load.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wLoad, Cli.wLoad])
    (a.start.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wStart, Cli.wStart])
    (a.finish.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wFinish, Cli.wFinish])
    (T := U) (by omega)).trans (unlinkTight_le ..)

theorem Setting.LeakCores.unlinkTight {L} (h : T.LeakCores L k.b) :
    UnlinkRom (((T.SL L).lower T.β.lower).play good Rom) P.nMain 0 k := by
  intro R m D lens A n _ U hD a w
  obtain ⟨U, rfl, w⟩ := Count.splitL (x := 0) (n := n) (T := U) (by simpa [Count.told] using w)
  have d := countCore (Leak.devHyp L T.W T.Good T.β hS hn) (tries_ok he)
    (cost_kept (X := Leak.clientSim L T.W T.Good)
    (fun pk _ => (Cost.liftR ((wValidate_cost T.W (cut pk)).map _)).map _)
    (fun sh _ => (Cost.liftR ((loadShort_cost sh).map _)).map _)
    (Leak.start_cases L T.W T.Good (p := fun c => c.Cost wT 0) (fun _ => .pure _ _)
      fun _ _ _ => (Cost.liftR (cost_liftZ (Leak.dummyBlind_wHc L ..))).map _)
    (fun st r => (Leak.finish_wT T.W T.Good st r).map _)
    fun _ _ _ _ => Cost.liftR (Leak.keyFn_wZ T.W T.Good ..))
  exact (h.closed.unlinkTight d.shift collRest_mono h.main.1 (by norm_num) hD R a.hash
    (a.load.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wLoad, Cli.wLoad])
    (a.start.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wStart, Cli.wStart])
    (a.finish.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wFinish, Cli.wFinish])
    (T := U) (by omega)).trans (unlinkTight_le ..)
end

variable {Leak Leak' : Type} {S : Scheme Bytes (RB Bytes Block) Leak} {good}

theorem UnlinkRom.mapLeak (f : Leak → Leak') {o} (h : UnlinkRom (S.play good Rom) o 0 k) :
    UnlinkRom ((S.mapLeak f).play good Rom) o 0 k := fun R m D len A n N T x a w => by
  have := h R m D len _ n N T x (a.seeing (Unlink.relabel f)) w
  simpa only [play, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_unlink f _ _ _)]
    using this

theorem UnlinkRom.addLeak {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c} (hE : Completes E c)
    (h : UnlinkRom (S.play good Rom) S.nOut 0 k) :
    UnlinkRom ((S.addLeak E).play good Rom) S.nOut c k := fun R m D len A n N T x a w =>
  ((told_addLeak S Model.Pointwise.rom (fun H _ => hE.det H) good).unlink R m D len A x).trans_le
    (h R m D len _ (n.told c) N T x (within_unlink hE.cost a) (by simpa [Count.told] using w))

theorem UnlinkRom.perm {Γ : Play Rpm Leak} {Γ' : Play Rom Leak} {l ps pw o c}
    (h : Carries Γ Γ' (Shake.sponge.emul l) (Shake.sponge.limited l) ps pw (2 ^ 57) slack)
    (H : UnlinkRom Γ' o c k) :
    UnlinkTight Γ (fun A n N => WithinP l A (fun _ => []) Unlink.calls n N) o c k slack := by
  intro R m D len A n N T d a b
  have near := h.clients R _ N ((cost_wrap (M := Rpm)
    (k := Scheme.unlink D o m) (p' := fun _ => 2 ^ 57)
    (fun q u => by
      rcases q with l | _ | _ | _ | _ <;> simp only [Scheme.unlink, loadRef]
      · exact ((cost_call _ (by simp [Unlink.calls])).map _).map _
      · exact .sample _ _ _ fun _ => (cost_call _ (by simp [Unlink.calls])).map _
      · exact (cost_call _ (by simp [Unlink.calls])).map _
      · exact .pure ..
      · split
        exacts [.pure .., (Cost.coin _ _).map _]) a.weight {}).map
      fun o => decide (o.2.hidden = some o.1))
  refine near.1.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_)
    ((H R m D len _ n N T d a.viaSim b).trans_eq (add_zero _))) le_rfl)
  exact Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) A {}

section
variable {b e o : ℕ} {setup} (hS : (C.suite N).SelSound (2 ^ e)⁻¹) (hn : P.nChk ≠ 0) (he : e = 39 ∨ e = 42)
  (ho : P.nMain = o) {K : ℝ≥0∞}
include hS hn he ho

theorem Data.unlinkTight {D : Data C N} (h : T.data setup = D) (c : T.ClientCores b) (f : ℕ → Leak) :
    UnlinkRom ((D.spec.mapLeak f).play D.good Rom) o 0 ⟨K, b, e⟩ := by
  subst h ho; exact UnlinkRom.mapLeak f (c.unlinkTight (k := ⟨K, b, e⟩) hS hn he _)
end

theorem Data.unlinkTightL {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F}
    {p : Nizk.KeyCfg P} {T : Setting C (proofs C.hashes c p)} {b e o : ℕ} {setup}
    (hS : (C.suite (proofs C.hashes c p)).SelSound (2 ^ e)⁻¹) (hn : P.nChk ≠ 0) (he : e = 39 ∨ e = 42)
    (ho : P.nMain = o) {K : ℝ≥0∞} {D : Data C _} (h : T.data setup = D)
    (a : T.LeakCores (shows _ c p) b) {E : View → Comp Bytes (RB Bytes Block) (_ → Leak)} {n}
    (hE : Completes E n) : UnlinkRom ((D.specL.addLeak E).play D.good Rom) o n ⟨K, b, e⟩ := by
  subst h ho; exact UnlinkRom.addLeak hE (a.unlinkTight (k := ⟨K, b, e⟩) hS hn he _)

end Sylvanite.Final
