import RobustTables.Proof.PassesJoined.Within
import RobustTables.Proof.Blame.InsidePeeps

/-! # The calls of the cheaters of the ideal run, under fixed functions -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open RobustTables.Knitting (tower_prove talked)
open RobustTables.Sworn (foldl_masks)
open RobustTables.Knitting (proved)
namespace Peeping
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {M : Set Item} {T : X.Asked} {n : Count} {t : X.State} {F : X.Front}
  {v : Name → Fin 256 → Short} {told : p.Party → Prop} {R : J.R.Track × Seats J C}

/-- Functions for the game on accounts alone, with the same lower part. -/
def asSworn (g : Fns J C) : Sworn.Fns J.Y C | .inl z => low g z | .inr z => (Ledger.Extra.law z).support_nonempty.some
theorem onPeep_eq : onPeep U Q key g M = Blame.onPeep U.1 Q key (asSworn g) M := rfl
variable (U w Q key g M F v) in
/-- The host of the calls of the cheaters and of the steps of runs. -/
def onAsk : (x : Asks J C) → (J.R.Track × Seats J C) × X.Asked × Ideal X → PMF (x.Val × (J.R.Track × Seats J C) × X.Asked × Ideal X) :=
  under (onPeep U Q key g M) (turning U w (extras g) F v)
theorem ask_lift {α : Type} (x : Peeps X α) (u : X.Asked × Ideal X) :
    lawWith (onAsk U w Q key g M F v) (lift x) (R, u) = (lawWith (onPeep U Q key g M) x u).map fun r => (r.1, R, r.2) := by
  induction x generalizing u with
  | ret a => exact (PMF.pure_map (fun r : α × X.Asked × Ideal X => (r.1, R, r.2)) (a, u)).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext fun c => ih c u)
  | ask z k ih =>
    show lawWith _ (call (R := Asks.Val) (.inl z) >>= fun r => lift (k r)) _ = _
    have e : onAsk U w Q key g M F v (.inl z) (R, u) = (onPeep U Q key g M z u).map fun r => (r.1, R, r.2) := by
      simp only [onAsk, under, turning, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    rw [lawWith_call_seq, e, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem ask_still {α : Type} {x : Peeps X α} {u u' : X.Asked × Ideal X} {a} (h : lawWith (onPeep U Q key g M) x u = .pure (a, u')) :
    lawWith (onAsk U w Q key g M F v) (lift x) (R, u) = .pure (a, R, u') := by rw [ask_lift, h, PMF.pure_map]
theorem ask_turn (x : J.R.Turn C) (u : X.Asked × Ideal X) : lawWith (onAsk U w Q key g M F v) (own (V := Course.Turn.Reply) x) (R, u) =
    (fixed (mid g).links (stepping U w (readied F) v R.1 R.2 x)).map fun r => (r.1.1, (r.1.2.1, r.2), u) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [onAsk, under, turning, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
/-- The answer to a call on the oracles of runs. -/
def chainOf (c : Links J C) (K : J.R.Track) (z : J.R.Extra C) : Option z.Val := if ∃ b x, z = .inl (.name (b, x)) ∧ K.offers b = none then none else some (c z)
theorem ask_chain (B : J.Board) (z : J.R.Extra C) (u : X.Asked × Ideal X) :
    lawWith (onAsk U w Q key g M F v) ((ports (extras g) told B).chain z) (R, u) = .pure (chainOf (mid g).links R.1 z, R, u) := by
  refine (ask_turn (.ask z) u).trans ?_
  rw [stepping, chainOf]
  simp only [Course.running]
  split_ifs
  · exact PMF.pure_map _ _
  · cases z <;> exact PMF.pure_map _ _
theorem inner_chain (B : J.Board) (z : J.R.Extra C) (N : Note J C) (s : Low J C) :
    ∃ K, lawWith (inner U w Q key g) ((falsePorts B).chain z) (N, s, ()) = .pure (chainOf (mid g).links s.1.1.2.1 z, N, (s.1, K), ()) := by
  have := inner_play U w Q key g N s (.inr (.ask z))
  rw [below_ask] at this
  rw [chainOf]
  split_ifs at this ⊢
  exacts [⟨_, this.trans (PMF.pure_map _ _)⟩, ⟨_, this.trans (PMF.pure_map _ _)⟩]
/-- The records after a step, on both sides. -/
theorem recorded_both {Z Z' σ σ' : Type} {V : Z → Type} {V' : Z' → Type} {H : (z : Z) → σ → PMF (V z × σ)} {H' : (z : Z') → σ' → PMF (V' z × σ')}
    {E : Ports J C Z V} {E' : Ports J C Z' V'} {u : σ} {u' : σ'} {P : σ → Prop} (i : P u)
    (h : ∀ z, ∃ a s, lawWith H (E.chain z) u = .pure (a, s) ∧ lawWith H' (E'.chain z) u' = .pure (a, u') ∧ P s) (B : J.Board) (x : J.R.Turn C) (r : x.Reply) :
    ∃ K s, lawWith H (Knit.recorded E B x r) u = .pure (K, s) ∧ lawWith H' (Knit.recorded E' B x r) u' = .pure (K, u') ∧ P s := by
  cases x with
  | start j b y =>
    cases r with
    | none => exact ⟨_, u, rfl, rfl, i⟩
    | some m =>
      obtain ⟨a, s, e, e', k⟩ := h (.inl (.name (b, y)))
      simp only [Knit.recorded]
      exact ⟨_, s, by rw [lawWith_map, e, PMF.pure_map], by rw [lawWith_map, e', PMF.pure_map], k⟩
  | reply j b y =>
    cases r with
    | none => exact ⟨_, u, rfl, rfl, i⟩
    | some m =>
      simp only [Knit.recorded]
      cases B.records j b with
      | none => exact ⟨_, u, rfl, rfl, i⟩
      | some d =>
        obtain ⟨a, s, e, e', k⟩ := h (.inl (.step (d.now.said.length + 1) d.now.last y))
        simp only [Option.elim_some]
        exact ⟨_, s, by rw [lawWith_map, e, PMF.pure_map], by rw [lawWith_map, e', PMF.pure_map], k⟩
  | root j b y => cases r <;> exact ⟨_, u, rfl, rfl, i⟩
  | _ => exact ⟨_, u, rfl, rfl, i⟩

/-! ## Steps of runs -/
/-- The party of the step is ready. -/
def Able (F : X.Front) : J.R.Turn C → Prop
  | .start j b _ | .reply j b _ | .root j b _ | .list j b _ => F.stage j b = .ready
  | _ => True
theorem stepping_readied {F' : X.Front} (e : F'.names = F.names) {x : J.R.Turn C} (h : Able F x) (K S) :
    stepping U w F v K S x = stepping U w (readied F') v K S x := by
  have a : (readied F').names = F.names := e
  have a' (y) : (readied F').at' y = F.at' y := by simp only [Front.at', a]
  have batch (j b) (h : F.stage j b = .ready) {β : Type 1} (no : β) (f) : Course.onBatch F (blanked v) K j b no f = Course.onBatch (readied F') (blanked v) K j b no f := by
    have s : (readied F').stage j b = .ready := rfl
    simp only [Course.onBatch, a', h, s]
  unfold stepping
  congr 2
  cases x with
  | ask | fix => rfl
  | offer => simp only [Course.running, a]
  | _ =>
    simp only [Course.running]
    exact batch _ _ h _ _
section General
variable {Z Z' σ α : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {c : Prog Z V α}
theorem post_serve (h : Safely (fun _ => True) P c) (k : (x : Z) → σ → Prog Z' V' (V x × σ)) (s : σ) : Safely (fun _ => True) (fun r => P r.1) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b) s
  | ask x c ih => exact (safely_any (k x s)).bind fun r _ => ih r.1 (h.2 r.1) r.2
theorem post_via (h : Safely (fun _ => True) P c) (k : (x : Z) → Prog Z' V' (V x)) : Safely (fun _ => True) P (c.via k) := by
  induction c with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact (safely_any (k x)).bind fun r _ => ih r (h.2 r)
theorem post_fixed (h : Safely (fun _ => True) P c) (f : (z : Z) → V z) : ∀ a ∈ (fixed f c).support, P a := by
  induction c with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact h
  | draw l c ih => intro a ha; obtain ⟨b, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (h b) a ha
  | ask x c ih => exact ih _ (h.2 _)
end General
/-- A list alone gives a pass. -/
theorem no_pass {x : J.R.Turn C} (h : ∀ j b E, x ≠ .list j b E) (c : Links J C) (K S) : ∀ r ∈ (fixed c (stepping U w F v K S x)).support, r.1.2.2 = none := by
  refine post_fixed (post_via (post_serve (P := fun r : x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight) => r.2.2 = none) ?_ _ _) _) c
  cases x with
  | list => exact (h _ _ _ rfl).elim
  | ask => exact (safely_any _).map fun _ _ => rfl
  | fix => exact rfl
  | offer => exact Blame.Safely.ite (fun _ => (safely_any _).map fun _ _ => rfl) fun _ => rfl
  | start j b y =>
    simp only [Course.running, Course.onBatch]
    split
    · exact Blame.Safely.ite (fun _ => Blame.Safely.ite (fun _ => (safely_any _).bind fun _ _ => (safely_any _).bind fun _ _ => rfl) fun _ => rfl) fun _ => rfl
    · rfl
  | reply j b y =>
    simp only [Course.running, Course.onBatch]
    split
    · refine Blame.Safely.ite (fun _ => ?_) fun _ => rfl
      split
      · exact Blame.Safely.ite (fun _ => (safely_any _).bind fun _ _ => Blame.Safely.ite (fun _ => rfl) fun _ =>
          Blame.Safely.ite (fun _ => (safely_any _).bind fun _ _ => rfl) fun _ => (safely_any _).bind fun _ _ => rfl) fun _ => rfl
      · rfl
    · rfl
  | root j b y =>
    simp only [Course.running, Course.onBatch]
    split
    · refine Blame.Safely.ite (fun _ => ?_) fun _ => rfl
      split
      · exact (safely_any _).map fun _ _ => rfl
      · rfl
    · rfl

/-! ## The ports -/
variable {B : J.Board}
theorem port_world (src : X.Sources) (runs side) : lawWith (onAsk U w Q key g M F v) ((ports (extras g) told B).world src runs side) (R, T, n, t) =
    .pure (falseOf C (low g) (keysIn g) B src runs side, R, T, n + (0, 0, src.disputes.length), t) := by
  have fold (l : List X.Dispute) (W : X.World) (n : Count) : lawWith (onAsk U w Q key g M F v)
      (l.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> lift (peer (.masks d))) W) (R, T, n, t) =
      .pure (l.foldl (fun (W : X.World) d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (low g) (.inr d) e else 0 }) W,
        R, T, n + (0, 0, l.length), t) := by
    induction l generalizing W n with
    | nil => exact congrArg (fun m => PMF.pure (W, R, T, m, t)) (add_zero n).symm
    | cons d l ih =>
      rw [List.foldlM_cons, lawWith_seq, lawWith_map, ask_still (Blame.Peeping.peer_masks (g := asSworn g) d), PMF.pure_map, PMF.pure_bind]
      refine (ih _ _).trans (congrArg (fun m => PMF.pure (_, R, T, m, t)) ?_)
      rw [add_assoc, List.length_cons]
      exact congrArg (n + ·) (Prod.ext rfl (Prod.ext rfl (Nat.add_comm _ _)))
  simp only [ports]
  rw [lawWith_map, fold, foldl_masks, PMF.pure_map]
  rfl
theorem port_statement {j} {c : X.Fore ⊕ X.Aft} (h : ∀ y ∈ (Ledger.sourcesOf c).items, y ∈ M) : ∃ T' k, k ≤ 1 ∧ lawWith (onAsk U w Q key g M F v)
    (Ledger.statement (ports (extras g) told B).early (ports (extras g) told B).late B.front j c) (R, T, n, t) =
      .pure (Sworn.statementOf J.Y (low g) B.front j c, R, T', n + (0, k, 0), t) := by
  rcases c with (⟨a, K, s, y⟩ | _) | _ | _
  · refine ⟨update T (.blend a K s) (some (low g (.inr (.inl (.blend a K s))))), 1, le_rfl, ?_⟩
    simp only [Ledger.statement, ports, lawWith_map]
    erw [ask_still (Blame.Peeping.peer_early (g := asSworn g) _)]; exact PMF.pure_map _ _
  · exact ⟨T, 0, zero_le_one, congrArg (fun m => PMF.pure (_, R, T, m, t)) (add_zero n).symm⟩
  · refine ⟨T, 1, le_rfl, ?_⟩
    simp only [Ledger.statement, ports, lawWith_map]
    erw [ask_still (Blame.Peeping.peer_late (g := asSworn g) (z := .lanes ..) trivial)]; exact PMF.pure_map _ _
  · refine ⟨T, 1, le_rfl, ?_⟩
    simp only [Ledger.statement, ports, lawWith_map]
    erw [ask_still (Blame.Peeping.peer_late (g := asSworn g) (z := .weights _) h)]; exact PMF.pure_map _ _
theorem port_more {z : J.More C} (h : ∀ l e k, z ≠ .pad l e k) (u) :
    lawWith (onAsk U w Q key g M F v) ((ports (extras g) told B).extra (.inl z)) u = .pure (more g z, u) := by
  cases z with
  | pad l e k => exact (h l e k rfl).elim
  | _ => rfl
theorem port_prove (L b u j st S h) : lawWith (tower (fun z => pure ((extras g).2 z)) (onAsk U w Q key g M F v)) (act (.prove j st S h)) (L, b, u) =
    (talked (fun r d e => more g (.step r d e)) S st).map fun m => (m, proved L j st S h m, b, u) :=
  tower_prove _ _ L b u (fun _ _ _ => rfl) ..
end Peeping

end RobustTables.Passes.Onward
