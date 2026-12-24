import Sylvanite.Proof.Math.Quantum.ExpKit
import Sylvanite.Proof.Math.Quantum.PrfKeysExp
/-! The typed search and the search on strings as handlers into Kraus programs. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type}
  (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (g : (C.suite N).SymQ → (C.suite N).P.F)
  (τ : ∀ x, EntR (C.suite N) u x) (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q)
  (Hr : ∀ q, T.β.SideR q) (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (i : Fin u) (two : Bool)

abbrev VL (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) := List (Sess (C.suite N) u × (C.suite N).H.Dig)
/-- The register of the extractor. -/
noncomputable def regX (M : Reg Bytes) : Reg (Q₂ C N) := E.reg (R₂ C N) (regF T M)
noncomputable abbrev dTree (M : Reg Bytes) := (E.carve (R₂ := R₂ C N)).dom (regF T M)
noncomputable abbrev dChk (M : Reg Bytes) := (reg K (regX T E M)).left.D
noncomputable abbrev regB (M : Reg Bytes) :=
  regN E.TD M (dTree T E M) (dChk T E K M) (regF T M).D.toRight
abbrev BT (M : Reg Bytes) := Bas (RC (C.suite N) u) (regB T E K M)
abbrev WT (u : ℕ) (M : Reg Bytes) := WX (C.suite N) u (RR C N) (regX T E M)
abbrev ST (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) :=
  VL C N u × Log (HC (C.suite N) u) (RC (C.suite N) u)
abbrev HT (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) :=
  (ℕ × ST C N u) ⊕ Bool
abbrev HS (u : ℕ) := (ℕ × VL C N u × LE E u) ⊕ Bool

theorem splits : Splits (regE T E u M).D (dTree T E M) (dChk T E K M) where
  l := Finset.inl_mem_disjSum.trans ((dom_F T ((carve T.β E).dom_dom M) _).trans
    (E.carve.dom_dom _ _).symm)
  r := by simp [dChk, Suite.QPrf.reg]

noncomputable abbrev un (ψ : Vec (BT T E K M)) : Vec (BE T E u M) := unn (splits T E K) ψ

/-! ### Typed -/

noncomputable abbrev eT := eK (RR := RR C N) (M := regX T E M) K H g
noncomputable def hT : ∀ x : WT T E u M, ST C N u → KProg (BT T E K M) (WXR x × ST C N u) :=
  kcomp (exec K (outsOf τ) (etaOf τ) G i) (eT T E K g H)

/-- The test at the call where the typed search stops. -/
noncomputable def finP (x : Option (WT T E u M)) : EProg K (RR C N) (regX T E M) Bool :=
  if two then ecall K (.inl (.inr (knownChunks x))) >>= fun l => syms K (test2 i x l)
  else ecall K (.inl (.inl (.inl (.act (Instr.readOut (regX T E M).W))))) >>= fun j =>
    syms K (test1 K (etaOf τ) i x ((Fintype.equivFin _).symm j))
noncomputable def finT (x : WT T E u M) (s : ST C N u) :
    KProg (BT T E K M) Bool := Prod.fst <$> (finP T E K τ i two (some x)).sim (eT T E K g H) s.2

noncomputable def actT (I : Instr (regX T E M).W) : KProg (BT T E K M) (Fin I.n) :=
  .query ⟨I.n, fun j => onW (I.K j)⟩ .pure
noncomputable def idleT : ∀ x : WT T E u M, KProg (BT T E K M) (WXR x)
  | .act I => actT T E K I
  | .qry .. => pure ()
  | .ask .. => pure (Classical.arbitrary _)
  | .srv q => pure (by cases q <;> exact Classical.arbitrary _)
noncomputable def restT : ∀ x : Op (R₂ C N) (regX T E M) ⊕ (Q₂ C N ⊕ PQ (C.suite N) u),
    KProg (BT T E K M) (SumR OpR (SumR (R₂ C N) (PR _ u)) x)
  | .inl (.act I) => actT T E K I
  | .inl (.query _) => pure ()
  | .inr (.inl _) => pure (Classical.arbitrary _)
  | .inr (.inr q) => pure (by cases q <;> exact Classical.arbitrary _)

noncomputable def wT : WT T E u M → ℕ := if two then w2 else w1
noncomputable def haltT := halt (wT T E two) (hT (M := M) T E K G g τ H i) (finT T E K g τ H i two) (idleT T E K)

noncomputable def wireE : ∀ x : Op (R₂ C N) (regX T E M) ⊕ (Q₂ C N ⊕ PQ (C.suite N) u),
    St (C.suite N) u → Comp (WT T E u M) WXR (Option (SumR OpR (SumR (R₂ C N) (PR _ u)) x × St (C.suite N) u))
  | .inr (.inr y), s => open Classical in if y = .corrupt i then pure none else
      some <$> wire K (.inr (.inr y)) s
  | x, s => some <$> wire K x s

noncomputable def κT := keptBy Sum.getRight? (wireE (M := M) T E K i) (haltT T E K G g τ H i two) (restT T E K)
noncomputable def κV := kcomp (E.stepAt (M := regF T M) Hc ctx) (κT T E K G g τ H i two)

/-! ### On strings, and properties of both handlers -/

noncomputable abbrev kS := kM (M := M) T E g τ (strOf T Hc H Hr)
noncomputable def hS : ∀ x : WF C N u M, VL C N u × LE E u →
    KProg (BE T E u M) (WFR x × VL C N u × LE E u) :=
  kcomp (execF T E K G T.β.read ctx i) (kS T E g τ Hc H Hr)
noncomputable def finS (x : WF C N u M) (s : VL C N u × LE E u) : KProg (BE T E u M) Bool :=
  Prod.fst <$> (finalE T E K i two x).sim (kS T E g τ Hc H Hr) s.2
noncomputable def actS (I : Instr M.W) : KProg (BE T E u M) (Fin I.n) :=
  .query ⟨I.n, fun j => onW (M := regE T E u M) (I.K j)⟩ .pure
noncomputable def idleS : ∀ x : WF C N u M, KProg (BE T E u M) (WFR x)
  | .inl (_, .inl (.inl (.act I))) => actS T E I
  | .inl (_, .inl (.inl (.query _))) => pure ()
  | .inl (_, .inl (.inr q)) => pure (Classical.arbitrary (TR C N q))
  | .inl (_, .inr _) => pure none
  | .inr q => pure (by cases q <;> exact Classical.arbitrary _)
noncomputable def restS' : ∀ x : FQ C N u M, KProg (BE T E u M) (FR x)
  | .inl (.inl (.act I)) => actS T E I
  | .inl (.inl (.query _)) => pure ()
  | .inl (.inr q) => pure (Classical.arbitrary (TR C N q))
  | .inr (.inl _) => pure none
  | .inr (.inr q) => pure (by cases q <;> exact Classical.arbitrary _)
noncomputable def haltS := halt (wStop T two) (hS (M := M) T E K G g τ Hc H Hr ctx i)
  (finS T E K g τ Hc H Hr i two) (idleS T E)
noncomputable def κS := keptBy Sum.getRight? (wireF (M := M) K i) (haltS T E K G g τ Hc H Hr ctx i two)
  (restS' T E)

theorem keeps_idleT (x) : Keeps (idleT (M := M) T E K x) := by
  cases x; exacts [.act (nsq_onW _), .pure _, .pure _, .pure _]
theorem keeps_restT (x) : Keeps (restT (M := M) T E K x) := by
  rcases x with (_ | _) | _ | _; exacts [.act (nsq_onW _), .pure _, .pure _, .pure _]
theorem keeps_idleS (x) : Keeps (idleS (u := u) (M := M) T E x) := by
  rcases x with ⟨_, ((_ | _) | _) | _⟩ | _
  exacts [.act (nsq_onW (M := regE T E u M) _), .pure _, .pure _, .pure _, .pure _]
theorem keeps_restS (x) : Keeps (restS' (u := u) (M := M) T E x) := by
  rcases x with ((_ | _) | _) | _ | _
  exacts [.act (nsq_onW (M := regE T E u M) _), .pure _, .pure _, .pure _, .pure _]

theorem absorbs_haltT : Absorbs Sum.getRight? (haltT (M := M) T E K G g τ H i two) :=
  absorbs_halt _ _ _ (keeps_idleT T E K)
theorem absorbs_haltS : Absorbs Sum.getRight? (haltS (M := M) T E K G g τ Hc H Hr ctx i two) :=
  absorbs_halt _ _ _ (keeps_idleS T E)
theorem absorbs_κT : Absorbs (·.2.getRight?) (κT (M := M) T E K G g τ H i two) :=
  absorbs_keptBy _ (absorbs_haltT T E K G g τ H i two) (keeps_restT T E K)
theorem absorbs_κS : Absorbs (·.2.getRight?) (κS (M := M) T E K G g τ Hc H Hr ctx i two) :=
  absorbs_keptBy _ (absorbs_haltS T E K G g τ Hc H Hr ctx i two) (keeps_restS T E)
theorem absorbs_κV : Absorbs (·.2.2.getRight?) (κV (M := M) T E K G g τ Hc H ctx i two) :=
  fun x s b F φ e hF => by
    refine (wp_map ..).trans ?_
    exact (absorbs_κT T E K G g τ H i two).sim (fun a t b φ e => hF _ _ b φ e) _ () s.2 b φ e

/-- A call at which the run does not stop. -/
theorem halt_go {B X σ} [Fintype B] {RX : X → Type} {w : X → ℕ} {h : ∀ x, σ → KProg B (RX x × σ)} {fin idle}
    {x n} (e : w x = 0 ∨ n ≠ 0) (s) : halt w h fin idle x (.inl (n, s)) =
      (fun o => (o.1, .inl (n - min 1 (w x), o.2))) <$> h x s := by
  rw [halt.eq_def]; dsimp only
  split_ifs with a
  · simp [a]
  · cases n with
    | zero => simp [a] at e
    | succ n => rw [min_eq_left (Nat.one_le_iff_ne_zero.2 a)]; rfl

theorem wp_κT (x) (hx : ∀ j, x ≠ .inr (.inr j)) (s F ψ) : wp (κT (M := M) T E K G g τ H i two x s) F ψ =
    wp ((wire K x s.1).sim (haltT T E K G g τ H i two) s.2) (fun o => F (o.1.1, o.1.2, o.2)) ψ := by
  rcases x with o | q | y
  exacts [(wp_bind ..).trans (wp_sim_map ..), (wp_bind ..).trans (wp_sim_map ..), absurd rfl (hx _)]

theorem wp_κT_act (I st n V L F ψ) :
    wp (κT (M := M) T E K G g τ H i two (.inl (.act I)) (st, .inl (n, V, L))) F ψ =
      ∑ j, F (j, st, .inl (n, V, L)) (onW (M := regB T E K M) (I.K j) ψ) := by
  rw [wp_κT (hx := fun _ h => by cases h)]
  erw [wp_sim_map, sim_ask, haltT, halt_go (.inl (by cases two <;> rfl))]
  cases two <;> rfl

/-- Both runs go on, with the same counter and list and with matching tables. -/
def RelH (La : Log E.T E.TD) (a : HT C N u) (a' : HS E u) : Prop :=
  ∃ n V Lb L, a = .inl (n, V, Lb) ∧ a' = .inl (n, V, L, ()) ∧ Quantum.Both La Lb L
def RelF (s : (Log E.T E.TD × Bool) × St (C.suite N) u × HT C N u) (s' : St (C.suite N) u × HS E u) :
    Prop := s.2.1 = s'.1 ∧ RelH E s.1.1 s.2.2 s'.2

end Sylvanite.Final.QPrf
