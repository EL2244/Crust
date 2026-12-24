import Sylvanite.Proof.Math.Quantum.ThinLink
import Sylvanite.Proof.Math.Quantum.Omu
/-! The reductions of the one-more theorem as algorithms on two short lists, and what they cost. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q T D β Y : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {DT : Finset T}
  [DecidableEq T] [Fintype D] [Nonempty D] [∀ q, Nonempty (R q)] [DecidableEq Q]
  [∀ q, Fintype (R q)] (S : Carve R T D) (hD : S.Dom M DT) {K₁ K₂ : Type} [LinearOrder K₁]
  [LinearOrder K₂] (κ₁ : DT ↪ K₁) (κ₂ : M.D ↪ K₂)

/-- Programs with the same value under every outer function give the same algorithm in law, so a
subroutine may be replaced by one that reads fewer outer values. -/
theorem Carve.algo_congr {c c' : TProg R M T D β Y RY Bool} {n} (h : c.Cost wQuery n)
    (h' : c'.Cost wQuery n) (G) (e : ∀ H, S.val hD H G c = S.val hD H G c') (L) :
    (S.algo hD κ₁ κ₂ (2 * n + 1) (2 * n + 1) c L).den.eval G =
      (S.algo hD κ₁ κ₂ (2 * n + 1) (2 * n + 1) c' L).den.eval G := by
  rw [S.eval_algo hD κ₁ κ₂ h, S.eval_algo hD κ₁ κ₂ h']
  exact out_congr_eval fun H => Final.ext_of_ex (by rw [S.ex_ops, S.ex_ops, e])

/-- How many operations each call takes. An operation is one instrument: an operation of the
adversary, a reflection or a read on one list entry, the adversary's query circuit fed from the
lists and tables, or a measurement of the inner list. `w` weighs the other calls. -/
def opCount (w : Y → ℕ) : TQry R M T D β Y → ℕ
  | .inl (.inl (.inl (.query _))) => 5
  | .inr y => w y
  | _ => 1

theorem cost_acts {Q₂ K α : Type} {R₂ : Q₂ → Type} [∀ q, Nonempty (R₂ q)] {D₂ : Finset Q₂}
    [LinearOrder K] (κ : M.D ↪ K) (n₁ : ℕ) {a b : ℕ} {w : Y → ℕ}
    {v : Op R₂ (Reg.withList R κ n₁ D₂) ⊕ Y → ℕ} (h₁ : ∀ I, v (.inl (.act I)) = a)
    (h₂ : ∀ q, v (.inl (.query q)) = b) (h₃ : ∀ y, v (.inr y) = w y)
    {c : CProg β R R₂ M D₂ Y RY α} {n}
    (h : c.Cost (Sum.elim (Price.op ⟨a, a, a, b, a, a⟩) w) n) : (c.runS κ n₁).Cost v n := by
  refine Cost.subst (fun x => ?_) h
  rcases x with (_ | _ | _ | _ | _ | _) | y
  case inr => exact (Cost.ask _).mono (h₃ y).le
  case oracle => exact (Cost.ask _).mono (h₂ _).le
  all_goals exact .query' (n := 0) (fun _ => .pure _ _) (h₁ _).le

/-- With `a = 1` the number of operations, with `a = 0` the calls `Y` alone. -/
theorem Carve.cost_algo (a : ℕ) (w : Y → ℕ) {c : TProg R M T D β Y RY Bool} {n}
    (h : c.Cost (fun x => a * opCount (fun _ => 0) x + Sum.elim (fun _ => 0) w x) n) (n₁ n₂ L) :
    (S.algo hD κ₁ κ₂ n₁ n₂ c L).Cost (Sum.elim (fun _ => a) w) n := by
  refine Cost.map (cost_acts (M := Reg.withList (M := M.on DT) (fun _ => D) κ₁ n₁ M.D) κ₂ n₂ (a := a) (b := a) (w := w) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (Quantum.cost_ops ⟨a, a, a, a, a, a⟩ w (cost_acts κ₁ n₁
      (v := Price.prog ⟨a, a, a, a, a, a⟩ w) (a := a) (b := 2 * a + a)
      (w := Sum.elim (fun _ => a) w) (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) <;> rfl)
      (S.cost_ops hD _ _ (h.mono_weight fun x => ?_))) _)) _
  rcases x with (((_ | _) | _ | _) | _) | _ <;> simp [Price.thin, opCount]
  omega

/-- The two lists take `n (a + b + 1)` qubits each, for inputs of `a` and values of `b` bits. -/
theorem card_lists {n a₁ b₁ a₂ b₂ : ℕ} (h₁ : DT.card ≤ 2 ^ a₁) (h₁' : Fintype.card D ≤ 2 ^ b₁)
    (h₂ : M.D.card ≤ 2 ^ a₂) (h₂' : ∀ q, Fintype.card (R q) ≤ 2 ^ b₂) :
    Fintype.card (Reg.withList (M := Reg.withList (M := M.on DT) (fun _ => D) κ₁ n M.D) R κ₂ n
      (∅ : Finset Empty)).W ≤
      Fintype.card M.W * 2 ^ (n * (a₁ + b₁ + 1) + n * (a₂ + b₂ + 1)) := by
  have e₁ := SDb.card_le_pow (M := M.on DT) (R := fun _ => D) (κ := κ₁) (T := n) h₁ fun _ => h₁'
  have e₂ := SDb.card_le_pow (M := Reg.withList (M := M.on DT) (fun _ => D) κ₁ n M.D) (κ := κ₂)
    (T := n) h₂ fun _ => h₂' _
  rw [pow_add, ← mul_assoc]
  refine (Fintype.card_congr (Equiv.refl _)).trans_le ((Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_congr (Equiv.refl _)).trans_le ((Fintype.card_prod _ _).trans_le
      (Nat.mul_le_mul le_rfl e₁))) e₂))

end Quantum

namespace Seeding
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Nonempty A]
  (β : Bridge Bq A Z.Q Z.R) (E : S.cl.Thin) {M : Reg Bq}
  {v : TQry (RB Bq A) M E.T E.D E.Tab S.SymQ → ℕ} {a b s : ℕ}
  (hr : ∀ q, v (.inl (.inl (.inr q))) = a) (hm : ∀ g, v (.inl (.inr g)) = b)
  (hy : ∀ y, v (.inr y) = s)

theorem qbound_read (q : Z.Q) : (β.read q).QBound (Fintype.card (β.I q)) := by
  have : ∀ l, (β.readList q l).QBound l.length := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih => exact .query' (fun _ => ih.map _) (by simp [add_comm])
  exact ((this Finset.univ.toList).map _).mono (by simp)

include hr in
theorem cost_reads {α} {p : Comp (E.T ⊕ Bq) (SumR (fun _ => E.D) (RB Bq A)) α} {n}
    (h : p.QBound n) : (TProg.reads (RY := fun _ => S.P.F) p).Cost v (a * n) :=
  Cost.subst (fun q => (Cost.ask _).mono (by simp [hr])) (h.smul a)

/-- How many strings the server reads: for one hash, for a verification and for `aux`. -/
structure Sizes (iH cv ca : ℕ) : Prop where
  ht : ∀ k t, Fintype.card (β.I (.inl (.inl (.ht k t)))) ≤ iH
  h1 : ∀ k t x, Fintype.card (β.I (.inl (.inl (.h1 k t x)))) ≤ iH
  h2 : ∀ k t x y, Fintype.card (β.I (.inl (.inl (.h2 k t x y)))) ≤ iH
  hc : ∀ k t c y z, Fintype.card (β.I (.inl (.inl (.hc k t c y z)))) ≤ iH
  verify : ∀ st K π, (S.cl.verify st K π).Cost (fun q => Fintype.card (β.I (.inl (.inr (.inl q))))) cv
  aux : ∀ st K π, (E.aux st π).Cost (fun q => Fintype.card (β.I (.inl (.inr (.inl q))))) ca ∨
    S.cl.verify st K π = pure false

/-- The same for a reading function `ρ` that asks `sz q` strings for `q`. -/
structure SizesR (ρ : ∀ q : Z.Q, Comp Bq (RB Bq A) (Z.R q)) (sz : Z.Q → ℕ) (iH cv ca : ℕ) : Prop where
  read : ∀ q, (ρ q).QBound (sz q)
  pos : ∀ q, 0 < sz q
  ht : ∀ k t, sz (.inl (.inl (.ht k t))) ≤ iH
  h1 : ∀ k t x, sz (.inl (.inl (.h1 k t x))) ≤ iH
  h2 : ∀ k t x y, sz (.inl (.inl (.h2 k t x y))) ≤ iH
  hc : ∀ k t c y z, sz (.inl (.inl (.hc k t c y z))) ≤ iH
  verify : ∀ st K π, (S.cl.verify st K π).Cost (fun q => sz (.inl (.inr (.inl q)))) cv
  aux : ∀ st K π, (E.aux st π).Cost (fun q => sz (.inl (.inr (.inl q)))) ca ∨
    S.cl.verify st K π = pure false

variable {β E} {iH cv ca : ℕ} {ρ : ∀ q : Z.Q, Comp Bq (RB Bq A) (Z.R q)} {sz : Z.Q → ℕ}

theorem Sizes.toR (z : Sizes β E iH cv ca) :
    SizesR E β.read (fun q => Fintype.card (β.I q)) iH cv ca :=
  ⟨qbound_read β, fun _ => Fintype.card_pos, z.ht, z.h1, z.h2, z.hc, z.verify, z.aux⟩

variable (z : SizesR E ρ sz iH cv ca)
include hr hy z

theorem cost_lowerS {α} {c : S.SymM α} {n}
    (h : c.Cost (Sum.elim (fun q => a * sz (.inl q)) fun _ => s) n) :
    (lowerS E ρ c).Cost v n := by
  refine Cost.subst (fun x => ?_) h
  rcases x with q | y
  exacts [cost_reads E hr (z.read _).liftR, (Cost.ask _).mono (hy y).le]

omit hr hy z in
theorem cost_hq (q : S.HQ) (h : sz (.inl (.inl q)) ≤ iH) :
    (liftL (hash q) : S.SymM _).Cost
      (Sum.elim (fun q => a * sz (.inl q)) fun _ => s) (a * iH) :=
  ((Cost.ask (w := fun q : S.Q => a * sz (.inl q)) (.inl q)).mono
    (Nat.mul_le_mul_left _ h)).liftL

omit hr hy in
theorem cost_check (kid tag i o) : (checkMS kid tag i o).Cost
    (Sum.elim (fun q => a * sz (.inl q)) fun _ => s) (3 * (a * iH) + s) := by
  refine (cost_hq _ (z.ht ..)).bind' (m := 2 * (a * iH) + s) (fun r => ?_) (by omega)
  split
  · refine (cost_hq _ (z.h1 ..)).bind' (m := a * iH + s) (fun r => ?_) (by omega)
    refine (cost_symR (a := s) (fun _ => rfl) (Cost.ask _)).bind' (m := a * iH) (fun F => ?_) (by omega)
    split
    exacts [.pure _ _, (cost_hq _ (z.h2 ..)).map _]
  · exact .pure _ _

omit hr hy in
theorem cost_answer (k : S.Pub) (tag ct w st) : (witServer k (.inr (.eval tag ct w)) st).Cost
    (Sum.elim (fun q => a * sz (.inl q)) fun _ => s)
    (2 * (a * iH) + s * (S.P.nMain + S.P.nChk)) := by
  refine (cost_hq _ (z.ht ..)).bind' (m := s * (S.P.nMain + S.P.nChk) + a * iH) (fun r => ?_) (by omega)
  split
  · split
    · exact .pure _ _
    refine (cost_symR (a := s) (fun _ => rfl) (forFin_qbound _ fun j => symbol_qbound ..)).bind'
      (m := a * iH) (fun c => ?_) (by simp)
    refine Cost.bind (m := 0) (Cost.liftL ?_) fun _ => .pure _ _
    unfold respondSym
    dsimp only
    split
    exacts [.pure _ _, ((Cost.ask (w := fun q : S.Q => a * sz (.inl q)) _).mono
      (Nat.mul_le_mul_left _ (z.hc ..))).bind (m := 0) fun _ => .pure _ _]
  · exact .pure _ _

omit hr hy in
theorem qbound_at (q) : (E.read (fun q => ρ (.inl (.inr (.inl q)))) q).QBound
    (sz (.inl (.inr (.inl q)))) := by
  unfold ProofSys.Thin.read
  cases E.src q with
  | none => exact (z.read _).liftR
  | some t => exact ((Cost.ask _).map _).mono (z.pos _)

variable (a b s iH cv ca) in
/-- What each call of the forger costs: `a` for a read, `b` for a measurement, `s` for a symbol. -/
noncomputable def wCall (sz : Z.Q → ℕ) (v : Op (RB Bq A) M → ℕ) :
    (Op (RB Bq A) M ⊕ (Bq ⊕ Z.Q)) ⊕ S.OQ → ℕ
  | .inl (.inl o) => v o
  | .inl (.inr (.inl _)) => a * 2
  | .inl (.inr (.inr q)) => a * sz q
  | .inr (.hash q) => a * sz (.inl q)
  | .inr (.eval ..) => a * (3 * iH + (cv + ca)) + b + s * (S.P.nMain + S.P.nChk)
  | .inr (.check ..) => 3 * (a * iH) + s

include hm in
theorem cost_serveS (k : S.Pub) (x st) : (serveS β E ρ k x st).Cost v
    (wCall a b s iH cv ca sz (fun o => v (.inl (.inl (.inl o)))) x) := by
  have rd : ∀ q, (readS β E ρ (.inr q)).QBound (sz q) := by
    rintro ((q | q | q) | q)
    case inl.inr.inl => exact qbound_at z q
    all_goals exact (z.read _).liftR
  rcases x with (o | b | q) | q | ⟨tag, req⟩ | ⟨tag, i, o⟩
  · exact (Cost.ask _).map _
  · refine (cost_reads E hr (Cost.bind (n := 1) (m := 1) (Cost.ask _).liftR fun r => ?_)).map _
    cases (carve β E).src b
    exacts [.pure _ _, (Cost.ask _).map _]
  · exact (cost_reads E hr (rd q)).map _
  · exact (cost_reads E hr (rd _)).map _
  · refine (cost_reads E hr ((z.read _).mono (z.ht ..)).liftR).bind'
      (m := a * cv + (a * ca + b) + (2 * (a * iH) + s * (S.P.nMain + S.P.nChk)))
      (fun r => ?_) (by simp only [wCall]; nlinarith)
    split
    swap; · exact .pure _ _
    refine Cost.bind ?_ fun o => ?_
    · rename_i h _
      unfold ProofSys.Thin.check
      rcases z.aux ⟨k.kid, tag, h, req.ct⟩ k.full req.π with ha | ha
      · refine (cost_reads E hr (Cost.subst (qbound_at z) (z.verify ..))).bind fun b => ?_
        split
        · refine (cost_reads E hr (Cost.liftR (Cost.subst (fun q => z.read _) ha))).bind fun xs => ?_
          exact ((Cost.ask _).mono (hm _).le).map _
        · exact .pure _ _
      · rw [ha]; exact .pure _ _
    · rcases o with _ | _ | w
      exacts [.pure _ _, .pure _ _, (cost_lowerS hr hy z (cost_answer z ..)).map _]
  · exact (cost_lowerS hr hy z ((cost_check z ..).map _)).map _

omit hr hy z in
theorem serveS_cnt (k : S.Pub) (x st) : (serveS β E ρ (M := M) k x st).Ends fun o => ∀ r, o = some r →
    ∀ t, r.2.cnt t ≤ st.cnt t + Sum.elim (fun _ => 0) OQ.wE x := by
  have sub : ∀ {α} {P : α → Prop} {c : S.SymM α}, c.Ends P → (lowerS E ρ (M := M) c).Ends P :=
    fun h => by
      induction h with
      | pure a ha => exact .pure _ ha
      | query q k _ ih => exact Ends.bind' _ ih
      | sample p k _ ih => exact .sample _ _ ih
  have keep : ∀ {α} {r : α × S.WState} {a : α} {n}, some (a, st) = some r →
      ∀ t, r.2.cnt t ≤ st.cnt t + n := by rintro _ _ _ _ ⟨⟩ t; exact Nat.le_add_right _ _
  rcases x with (o | q) | q | ⟨tag, req⟩ | ⟨tag, i, o⟩
  iterate 3 exact Ends.bind' _ fun _ => .pure _ fun _ => keep
  · refine Ends.bind' _ fun r => ?_
    split
    swap; · exact .pure _ fun _ => keep
    refine Ends.bind' _ ?_
    rintro (_ | _ | w)
    · exact .pure _ nofun
    · exact .pure _ fun _ => keep
    refine Ends.bind (P := fun o => ∀ t, o.2.cnt t ≤ st.cnt t + 1) (sub (Ends.bind' _ fun r => ?_))
      fun o h => .pure _ (by rintro _ ⟨⟩; exact h)
    split
    · split
      · exact .pure _ fun _ => Nat.le_add_right _ _
      refine Ends.bind' _ fun c => Ends.bind' _ fun _ => .pure _ fun t => ?_
      by_cases ht : t = tag <;> simp [ht]
    · exact .pure _ fun _ => Nat.le_add_right _ _
  · exact Ends.bind (P := fun o => o.2 = st) (sub (Ends.bind' _ fun _ => .pure _ rfl))
      fun o h => .pure _ (by rintro _ ⟨⟩ t; rw [h]; exact Nat.le_add_right _ _)

include hm in
/-- The forger's calls, and one test for each claimed output. -/
theorem cost_playS (k : S.Pub) {B n qE}
    (h : Cost (wCall a b s iH cv ca sz fun o => v (.inl (.inl (.inl o)))) B n)
    (hE : Cost (Sum.elim (fun _ => 0) OQ.wE) B qE) :
    (playR β E ρ k B).Cost v (n + (3 * (a * iH) + s) * (qE * S.P.nMain + 1)) := by
  have h2 : ∀ st, (B.simE (serveS β E ρ k) st).Ends fun o => ∀ r, o = some r →
      ∀ t, r.2.cnt t ≤ st.cnt t + qE := by
    clear h
    induction hE with
    | pure a n => exact fun st => .pure _ (by rintro _ ⟨⟩ t; exact Nat.le_add_right _ _)
    | sample p c n _ ih => exact fun st => .sample _ _ fun b => ih b st
    | query x c n _ ih =>
      refine fun st => (serveS_cnt k x st).bind ?_
      rintro (_ | o) ho
      · exact .pure _ nofun
      · exact (ih o.1 o.2).mono fun _ e r hr t => (e r hr t).trans (by have := ho o rfl t; omega)
  refine (Cost.simE (cost_serveS hr hm hy z k) h _).bind_ends (h2 _) ?_
  rintro (_ | ⟨fg, st⟩) hs
  · exact .pure _ _
  dsimp only
  split
  swap; · exact .pure _ _
  next h =>
    have : ∀ l : List (S.H.Input × S.H.Out), (allC (l.map fun io => checkMS k.kid fg.1 io.1 io.2)).Cost
        (Sum.elim (fun q => a * sz (.inl q)) fun _ => s)
        ((3 * (a * iH) + s) * l.length) := fun l => by
      induction l with
      | nil => exact .pure _ _
      | cons io l ih =>
        exact (cost_check z ..).bind' (fun _ => ih.bind (m := 0) fun _ => .pure _ _)
          (by simp [mul_add, add_comm])
    refine (cost_lowerS hr hy z (this _)).mono ?_
    rw [h.1]
    have := hs _ rfl fg.1
    simp only [zero_add] at this
    gcongr

end Seeding

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {E : (C.suite N).cl.Thin}
  {M : Reg Bytes} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : (carve β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) {iH cv ca : ℕ} (z : Sizes β E iH cv ca)
  {B : TypedForger (qromT β M)} {qH qE qV : ℕ} (hB : B.Bounded qH qE qV)
include z hB

omit z in
theorem queries_playR {ρ sz} (z : SizesR E ρ sz iH cv ca) (k : (C.suite N).Pub) :
    (playR β E ρ k (B k.pk k.π)).Cost wQuery qH :=
  (cost_playS (a := 0) (b := 0) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z k
    ((hB k.pk k.π).1.mono_weight fun x => by
      rcases x with ((_ | _) | _ | _) | _ | _ | _ <;> simp [wCall, wQuery]; exact le_rfl)
    (hB k.pk k.π).2.1).mono (by simp)

theorem queries_playS (k : (C.suite N).Pub) : (playS β E k (B k.pk k.π)).Cost wQuery qH :=
  queries_playR hB z.toR k

end Final
end Sylvanite
