import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
import Sylvanite.Proof.Math.Protocol.Omu.Main
/-!
Lemmas for one-more unforgeability against quantum forgers: costs of the calls of the game with witnesses, the keys
that KeyGen returns, and the hypotheses of the theorem.
-/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q}

/-! ### Calls of the game with witnesses -/

section
variable {w : S.HS → ℕ} (hw : ∀ q, w (.inl (.inl q)) = 0) {a : ℕ} (ha : ∀ s, w (.inr s) = a)
include hw ha

omit ha in
theorem cost_hashL (q : S.HQ) : (liftL (hash q) : S.SymM _).Cost w 0 :=
  (cost_hash (w := fun q => w (.inl q)) hw q).liftL

omit hw in
theorem cost_symR {α} {c : S.Sym α} {n : ℕ} (h : c.QBound n) : (liftR c : S.SymM α).Cost w (a * n) :=
  Cost.liftR (by simpa only [ha, mul_one] using h.smul a)

theorem cost_checkMS (kid tag input out) : (checkMS kid tag input out).Cost w a := by
  refine (cost_hashL hw _).bind' (m := a) (fun r => ?_) (by omega)
  split
  · refine (cost_hashL hw _).bind' (m := a) (fun r => ?_) (by omega)
    refine (cost_symR ha (Cost.ask _)).bind' (m := 0) (fun F => ?_) (by omega)
    split
    exacts [.pure _ _, (cost_hashL hw _).map _]
  · exact .pure _ _

theorem cost_witServer (k : S.Pub) (q s) : (witServer k q s).Cost w
    (Sum.elim (fun q => w (.inl q))
      (fun y => a * ((S.P.nMain + S.P.nChk) * y.wE + y.wV)) q) := by
  rcases q with q | ⟨tag, ct, w'⟩ | ⟨tag, input, out⟩
  · exact (Cost.ask (w := fun q => w (.inl q)) q).liftL.map _
  · refine (cost_hashL hw _).bind' (m := a * (S.P.nMain + S.P.nChk)) (fun r => ?_)
      (by simp [WitQ.wE, WitQ.wV])
    split
    · split
      · exact .pure _ _
      refine (cost_symR ha (forFin_qbound _ fun j => symbol_qbound ..)).bind (m := 0) fun c => ?_
      refine Cost.bind (n := 0) (m := 0) (Cost.liftL ?_) fun _ => .pure _ _
      unfold respondSym
      dsimp only
      split
      exacts [.pure _ _,
        (cost_hash (w := fun q => w (.inl q)) hw _).bind (m := 0) fun _ => .pure _ _]
    · exact .pure _ _
  · exact ((cost_checkMS hw ha ..).map _).mono (by simp [WitQ.wE, WitQ.wV])

theorem cost_checksMS (kid tag) (l : List (S.H.Input × S.H.Out)) :
    (allC (l.map fun io => checkMS kid tag io.1 io.2)).Cost w (a * l.length) := by
  induction l with
  | nil => exact .pure _ _
  | cons io l ih =>
    exact (cost_checkMS hw ha ..).bind' (fun _ => ih.bind (m := 0) fun _ => .pure _ _)
      (by simp [mul_add, add_comm])
end

theorem cost_under {Q Y Y' σ α : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q}
    {k : ∀ y, σ → Comp Y' RY' (RY y × σ)} {a : ℕ} {w : Y → ℕ} {w' : Y' → ℕ}
    (hk : ∀ y s, (k y s).Cost w' (w y)) {c : Prog R M Y RY α} {n : ℕ}
    (hc : c.Cost (weight a w) n) (s) : (c.sim (under k) s).Cost (weight a w') n := by
  refine Cost.sim (fun x s => ?_) hc s
  rcases x with o | y
  · cases o <;> exact (Cost.ask (w := weight a w') (R := SumR OpR RY') _).map _
  · exact (hk y s).liftR

theorem Ends.liftR {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
    {c : Comp Q' R' α} (h : c.Ends P) : (liftR c : Comp (Q ⊕ Q') (SumR R R') α).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem witServer_cnt (k : S.Pub) (x : Op S.R M ⊕ (S.Q ⊕ S.WitQ)) (s) :
    (under (witServer k) x s).Ends fun o => ∀ t,
      o.2.cnt t ≤ s.cnt t + weight 0 (Sum.elim (fun _ => 0) WitQ.wE) x := by
  rcases x with o | q | ⟨tag, ct, w'⟩ | ⟨tag, input, out⟩
  · exact Ends.bind' _ fun _ => .pure _ fun _ => Nat.le_add_right _ _
  · exact Ends.liftR (Ends.bind' _ fun _ => .pure _ fun _ => le_rfl)
  · refine Ends.liftR (Ends.bind' _ fun r => ?_)
    split
    · split
      · exact .pure _ fun _ => Nat.le_add_right _ _
      refine Ends.bind' _ fun c => Ends.bind' _ fun _ => .pure _ fun t => ?_
      by_cases ht : t = tag <;> simp [ht, weight, WitQ.wE]
    · exact .pure _ fun _ => Nat.le_add_right _ _
  · exact Ends.liftR (Ends.bind' _ fun _ => .pure _ fun _ => le_rfl)

theorem WAdv.play_bounded {A : S.WAdv M} {qH qE qV : ℕ} (hA : A.Bounded qH qE qV) :
    A.play.Bounded qH (S.symQueries qE qV) := fun k => by
  obtain ⟨hH, hE, hV⟩ := hA k
  refine ⟨(cost_under (fun y s => (cost_witServer (a := 0) (fun _ => rfl) (fun _ => rfl) k y s).mono
    (by rcases y with (q | q | q) | y <;> simp)) hH _).bind (m := 0) ?_, ?_⟩
  · rintro ⟨_ | fg, s⟩
    · exact .pure _ _
    dsimp only
    split
    · exact ((cost_checksMS (a := 0) (fun _ => rfl) (fun _ => rfl) ..).mono (by simp)).liftR
    · exact .pure _ _
  have h0 : (A k).Cost (weight 0 (Sum.elim (fun _ => 0)
      fun y => 1 * ((S.P.nMain + S.P.nChk) * y.wE + y.wV)))
      ((S.P.nMain + S.P.nChk) * qE + qV) := by
    convert (hE.smul (S.P.nMain + S.P.nChk)).add hV using 1
    funext x; rcases x with (I | q) | q | y <;> simp [weight]
  have h1 := cost_under (cost_witServer (w := Sum.elim (fun _ => 0) fun _ => 1) (a := 1)
    (fun _ => rfl) (fun _ => rfl) k) h0 ⟨fun _ => 0, fun _ _ => none⟩
  have h2 := Ends.sim_measure WState.cnt (witServer_cnt k) hE ⟨fun _ => 0, fun _ _ => none⟩
  unfold symQueries
  rw [mul_comm qE]
  refine h1.bind_ends h2 ?_
  rintro ⟨_ | fg, s⟩ hs
  · exact .pure _ _
  dsimp only
  split
  · next h =>
    refine ((cost_checksMS (a := 1) (fun _ => rfl) (fun _ => rfl) ..).mono ?_).liftR
    rw [h.1, one_mul]
    have := hs fg.1
    simp only [zero_add] at this
    gcongr
  · exact .pure _ _

/-! ### The keys that KeyGen returns -/

open Classical in
theorem keyGen_ends : S.keyGen.Ends fun o => ∀ sk, o = some sk →
    sk.pk.mat = sk.coins.pub sk.A ∧ sk.coins.K2 := by
  have h : S.keyAttempt.Ends fun o => ∀ sk, o = some sk →
      sk.pk.mat = sk.coins.pub sk.A ∧ sk.coins.K2 := by
    refine .sample _ _ fun seed => Ends.bind' (hash (.expA seed)) fun r => ?_
    split
    · refine .sample _ _ fun c => ?_
      change Ends _ (if _ then _ else _)
      split
      · exact .pure _ nofun
      rename_i hc
      refine .sample _ _ fun m => Ends.bind' (liftPk _) fun o => ?_
      split
      · exact Ends.bind' (hash _) fun _ => .pure _ (by rintro _ ⟨⟩; exact ⟨rfl, (not_not.1 hc).2⟩)
      · exact .pure _ nofun
    · exact .pure _ nofun
  unfold keyGen
  induction S.P.keyTries with
  | zero => exact .pure _ nofun
  | succ n ih => exact h.bind fun o ho => by cases o; exacts [ih, .pure _ ho]

theorem keyGen_cl_nil : ∀ o ∈ (S.keyGen.run S.rom S.noLogs).support, o.2.2.1 = [] := fun o ho => by
  rw [run_outCl, PMF.support_map] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  simpa using run_ro_length _ (qbound_outCl cost_keyGen_cl _) _ _ ho

/-! ### The hypotheses of the theorem -/

variable {E : S.QExtractor} {X : S.pk.Sim} {Z : PMF X.Z} {r : S.P.MatA → PMF S.H.RA}
  {cp' cv' qH qE qV T₀ : ℕ} {dl cm δ : ℕ → ℕ → ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞} {Ck : ℝ≥0∞}
  {b : ℕ → ℕ → ℕ → ℝ≥0∞} {A : S.QOmuAdv M}

/-- What the theorem asks of a suite, its extractor and its simulator. -/
structure QOmuHyp (E : S.QExtractor) (X : S.pk.Sim) (Z : PMF X.Z) (r : S.P.MatA → PMF S.H.RA)
    (cp' cv' : ℕ) (dl cm δ : ℕ → ℕ → ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) (Ck : ℝ≥0∞)
    (b : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  noWrap : S.P.NoWrap
  extracts : E.Sound S.RelCl dl cm
  key : QKeyHyp X Z r cp' cv' δ φ Ck
  ideal : S.G9Le b

variable [Nonempty (Fin S.P.m)]

omit [Nonempty (Fin S.P.m)] in
theorem OmuHyp.qKey {C : S.Setup} {cp cv : ℕ} {ε δ' : ℕ → ℝ≥0∞} {ε₁ εT : ℝ≥0∞}
    (h : OmuHyp C cp cv cp' cv' ε δ' φ Ck ε₁ εT) (hz : C.X.ZKFirst S.HonPk δ) :
    QKeyHyp C.X C.Z C.resample cp' cv' δ φ Ck :=
  ⟨h.pkCosts, hz, h.mono, h.hides, h.expands, h.key⟩

end Sylvanite.Suite
