import Sylvanite.Proof.Math.Protocol.Omu.Rom
import Sylvanite.Proof.Math.Ring.Params
/-! The server may answer from extracted witnesses instead of decrypting. -/
open ENNReal
namespace Sylvanite.Suite
open Sylvanite.Comp Privacy Params
variable {S : Suite}

/-- The symbols of key `k`. -/
def symK (k : S.P.Blk → S.P.F) (q : S.SymQ) : S.P.F := S.P.chi (S.P.tagKey k q.1 + q.2)

/-- Every short witness explains what the key decrypts (the conclusion of `Params.decrypt_eq`). -/
def Decrypts (sk : S.ServerKey) : Prop :=
  ∀ h (w : S.P.ClWit) ct, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) → w.Short sk.full h ct →
    ∀ j, decrypt sk.coins.S ct j = w.mu j * S.P.tagKey sk.coins.k h + w.gamma sk.full ct j

theorem eval_symbol (k h μ γ) :
    (S.symbol h μ γ).eval (symK k) = PMF.pure (S.P.chi (μ * S.P.tagKey k h + γ)) := by
  unfold symbol
  split
  · simp [*]
  · rename_i hμ
    simp only [eval_map, eval_ask, PMF.pure_map, symK, ← chi_mul]
    congr 2; field_simp

theorem eval_forFin_pure {Q α : Type} {R : Q → Type} (H : ∀ q, R q) {n : ℕ} (c : Fin n → Comp Q R α)
    (a : Fin n → α) (h : ∀ i, (c i).eval H = PMF.pure (a i)) :
    (forFin c).eval H = PMF.pure a := by
  induction n with
  | zero => simp only [forFin, pure_def, eval_pure]; congr; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [forFin, eval_bind, h, PMF.pure_bind, ih _ (fun i => a i.succ) fun i => h _,
      pure_def, eval_pure]
    congr; exact Fin.cons_self_tail a

theorem respondSym_chi (kid tag ct z) :
    S.respondSym kid tag ct (fun j => S.P.chi (z j)) = S.respond kid tag ct z := by
  unfold respondSym respond
  rw [funext (S.P.chi_fold fun j => z (S.P.chk j))]

theorem get_of_hash (q : S.HQ) (L : S.Logs) :
    ∀ o ∈ ((hash q).run S.rom L).support, o.2.1.get q = some o.1 := by
  simp only [run_hash_rom, PMF.support_map]
  rintro _ ⟨o, ho, rfl⟩
  exact ro_get _ ho

theorem eval_checkSym_key (k kid tag input out L) :
    (S.checkSym kid tag input out L).eval (symK k)
      = ((fun o => decide (o = some out)) <$> S.prf kid k tag input).run S.rom L := by
  simp only [checkSym, prf, onLogs, eval_bind, eval_coin, run_map, run_bind, PMF.bind_map,
    PMF.map_bind, Function.comp_def]
  congr 1; funext o
  cases S.H.toH o.1 with
  | none => simp [PMF.pure_map]
  | some h =>
    simp only [eval_bind, eval_coin, run_bind, PMF.bind_map, PMF.map_bind,
      Function.comp_def, eval_ask, PMF.pure_bind, symK, chi_eq_zero_iff]
    congr 1; funext o
    split <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]

theorem eval_checkAll_key (k kid tag) (l : List (S.H.Input × S.H.Out)) (L) :
    (S.checkAll kid tag l L).eval (symK k) = ((allC (l.map fun io =>
      (fun o => decide (o = some io.2)) <$> S.prf kid k tag io.1)).run S.rom L).map Prod.fst := by
  induction l generalizing L with
  | nil => simp [checkAll, allC, PMF.pure_map]
  | cons io l ih =>
    simp only [checkAll, allC, List.map_cons, eval_bind, eval_checkSym_key, run_bind, PMF.map_bind,
      eval_map, ih, pure_def, run_pure, PMF.pure_map, PMF.map_comp]
    rfl

/-- Some earlier table holds an accepted proof on which extraction fails. -/
def ExtBad (ext : S.Ext) (K : S.P.FullKey) (L : S.cl.L) : Prop :=
  ∃ L', L' <:+ L ∧ ∃ st π, Log.evalLog L' (S.cl.verify st K π) = some true ∧
    ¬ S.RelCl st K (ext L' st K π)

theorem ExtBad.mono {ext : S.Ext} {K} {L L' : S.Logs} (h : ExtBad ext K L.2.1) (hL : Grows L L') :
    ExtBad ext K L'.2.1 := let ⟨M, hM, h⟩ := h; ⟨M, hM.trans hL.2, h⟩

/-- The cached pairs explain what the key decrypts. -/
def SeenOk (sk : S.ServerKey)
    (seen : S.H.Tag → S.P.Ct → Option ((S.P.Slot → S.P.F) × (S.P.Slot → S.P.F)))
    (L : S.Logs) : Prop :=
  ∀ tag ct μγ, seen tag ct = some μγ → ∃ r h, L.1.get (.ht sk.kid tag) = some r ∧
    S.H.toH r = some h ∧ ∀ j, decrypt sk.coins.S ct j = μγ.1 j * S.P.tagKey sk.coins.k h + μγ.2 j

theorem SeenOk.mono {sk : S.ServerKey} {seen} {L L' : S.Logs} (h : SeenOk sk seen L)
    (hL : Grows L L') : SeenOk sk seen L' := fun tag ct μγ e =>
  let ⟨r, t, h1, h2⟩ := h tag ct μγ e; ⟨r, t, hL.1 _ _ h1, h2⟩

/-- The two servers are in step. -/
def InStep (sk : S.ServerKey) (s : (S.H.Tag → ℕ) × S.Logs) (s' : S.ExtState) : Prop :=
  s'.cnt = s.1 ∧ s'.logs = s.2 ∧ SeenOk sk s'.seen s.2

theorem step_le {sk : S.ServerKey} (hk : Decrypts sk) {cp cv} (hc : S.cl.Costs cp cv)
    (ext : S.Ext) (q : S.OQ) (s s') (hs : InStep sk s s')
    (g : S.OR q × (S.H.Tag → ℕ) × S.Logs → ℝ≥0∞) (g' : S.OR q × S.ExtState → ℝ≥0∞)
    (hg : ∀ r t t', InStep sk t t' → g (r, t) ≤ g' (r, t'))
    (h0 : ∀ r t, ExtBad ext sk.full t.2.2.1 → g (r, t) = 0) :
    Ex (compose (S.omuOracle sk) S.rom q s) g
      ≤ Ex ((S.extOracle ext sk.pub q s').eval (symK sk.coins.k)) g' := by
  obtain ⟨n, L⟩ := s
  obtain ⟨_, seen, _⟩ := s'
  obtain ⟨rfl, rfl, hs⟩ := hs
  rename_i n L
  rcases q with q | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · simp only [compose, omuOracle, extOracle, run_map, run_ask, eval_map, eval_coin, ex_map]
    exact ex_mono _ fun o ho => hg _ _ _ ⟨rfl, rfl, hs.mono (rom_grows _ _ _ ho)⟩
  · simp only [compose, omuOracle, extOracle, evaluate, onLogs, run_map, run_bind, eval_bind,
      eval_coin, ex_map, ex_bind, ServerKey.pub]
    refine ex_mono _ fun o₁ ho₁ => ?_
    have g₁ := run_grows _ _ _ ho₁
    have get₁ : o₁.2.1.get (.ht sk.kid tag) = some o₁.1 := get_of_hash _ _ _ ho₁
    cases hh : S.H.toH o₁.1 with
    | none =>
      simpa [ex_pure] using hg _ _ _ (show InStep sk (n, o₁.2) ⟨n, seen, o₁.2⟩ from
        ⟨rfl, rfl, hs.mono g₁⟩)
    | some h =>
      simp only [run_bind, eval_bind, eval_coin, ex_bind]
      refine ex_mono _ fun o₂ ho₂ => ?_
      have g₂ := run_grows _ _ _ ho₂
      cases hb : o₂.1 with
      | false =>
        simpa [ex_pure] using hg _ _ _ (show InStep sk (n, o₂.2) ⟨n, seen, o₂.2⟩ from
          ⟨rfl, rfl, hs.mono (g₁.trans g₂)⟩)
      | true =>
        simp only [if_true, run_map, ex_map, pure_def, run_pure, ex_pure, Bool.not_true,
          Bool.false_eq_true, if_false, eval_bind, ex_bind, eval_coin, eval_pure, Option.isSome]
        by_cases hbad : ExtBad ext sk.full o₂.2.2.1
        · exact (ex_le_of_le _ fun o ho =>
            (h0 _ (_, o.2) (hbad.mono (run_grows _ _ o ho))).le).trans zero_le
        have hver : Log.evalLog o₂.2.2.1
            (S.cl.verify ⟨sk.kid, tag, h, req.ct⟩ sk.full req.π) = some true := by
          rw [run_liftCl_rom, PMF.support_map] at ho₂
          obtain ⟨o, ho, rfl⟩ := ho₂
          exact hb ▸ evalLog_of_run _ (hc.det _ _ _) _ _ ho
        have hw : S.RelCl ⟨sk.kid, tag, h, req.ct⟩ sk.full
            (ext o₂.2.2.1 ⟨sk.kid, tag, h, req.ct⟩ sk.full req.π) := by
          by_contra hw
          exact hbad ⟨_, List.suffix_refl _, _, _, hver, hw⟩
        generalize hμ : (seen tag req.ct).getD _ = μγ
        have hz : ∀ j, decrypt sk.coins.S req.ct j
            = μγ.1 j * S.P.tagKey sk.coins.k h + μγ.2 j := by
          subst hμ
          cases hsn : seen tag req.ct with
          | none => exact hk h _ _ (S.H.toH_short _ _ hh) hw
          | some μγ =>
            obtain ⟨r, h', e₁, e₂, e₃⟩ := hs _ _ _ hsn
            obtain rfl : r = o₁.1 := Option.some.inj ((g₁.1 _ _ e₁).symm.trans get₁)
            obtain rfl : h' = h := Option.some.inj (e₂.symm.trans hh)
            exact e₃
        rw [eval_forFin_pure _ _ (fun j => S.P.chi (decrypt sk.coins.S req.ct j))
          fun j => by rw [eval_symbol, hz], ex_pure, respondSym_chi]
        refine ex_mono _ fun o₃ ho₃ => hg _ _ _ ⟨rfl, rfl, fun t c μγ' e => ?_⟩
        have g₃ := run_grows _ _ _ ho₃
        dsimp only at e
        split at e
        · rename_i htc
          obtain ⟨rfl, rfl⟩ := htc
          obtain rfl := Option.some.inj e
          exact ⟨_, h, (g₂.trans g₃).1 _ _ get₁, hh, hz⟩
        · exact hs.mono (g₁.trans (g₂.trans g₃)) _ _ _ e
  · simp only [compose, omuOracle, extOracle, direct, run_map, run_bind, eval_map, eval_checkSym_key,
      ex_map, ex_bind, pure_def, run_pure, ex_pure, ServerKey.pub]
    exact ex_mono _ fun o ho => hg _ _ _ ⟨rfl, rfl, hs.mono (run_grows _ _ o ho)⟩

open Classical in
/-- A win of the real game without a failed extraction is at most as likely as a win of the game with extraction. -/
theorem omuPlay_le_of_good {sk : S.ServerKey} (hk : Decrypts sk) {cp cv} (hc : S.cl.Costs cp cv)
    (ext : S.Ext) (A : S.OmuAdv) (L : S.Logs) :
    Pr ((S.omuPlay A sk).run S.rom L) (fun o => o.1 = true ∧ ¬ ExtBad ext sk.full o.2.2.1)
      ≤ Pr ((S.extPlay A ext sk.pub L).eval (symK sk.coins.k)) (· = true) := by
  simp only [omuPlay, extPlay, run_bind, eval_bind, pr_bind_ex, run_sim, eval_sim, ex_map]
  refine ex_run_le _ _ (InStep sk) (fun s => ExtBad ext sk.full s.2.2.1) ?_
    (step_le hk hc ext) _ _ ?_ ?_ _ _ _ ⟨rfl, rfl, fun _ _ _ e => by simp at e⟩
  · intro q s hs o ho
    simp only [compose, PMF.support_map] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    exact hs.mono (run_grows _ _ o ho)
  · rintro fg ⟨n, L⟩ ⟨_, seen, _⟩ ⟨rfl, rfl, -⟩
    dsimp only
    split
    · rw [eval_checkAll_key, Pr_map]
      exact Pr_mono _ fun _ _ h => h.1
    · exact (pr_eq_zero (by simp)).le.trans zero_le
  · intro fg t ht
    exact pr_eq_zero fun o ho h => h.2 (ht.mono (run_grows _ _ _ ho))

end Sylvanite.Suite
