import Aggregate.Outer.Proof.Keyed
import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Outer.Proof.Quantum.Root
import Aggregate.Outer.Proof.Shadow
open Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Compressed

/-! # Compilation: the proof -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop.Compile Aggregate.Iop.Chains Aggregate.Iop.Oracle Aggregate.Bridge
open scoped ENNReal

variable {C V α : Type} [Fintype V] [Nonempty V]

theorem ends_leaves : ∀ (p : Common.Prog C (fun _ => V) α) (D : DB C V),
    Common.Leaves (fun r => Ends r.2 p r.1 ∧ D.Within r.2) (p.serve orc D)
  | .ret a, D => ⟨rfl, fun _ _ h => h⟩
  | .draw μ k, D => fun b => leaves_mono (ends_leaves (k b) D) fun r ⟨h1, h2⟩ => ⟨⟨b, h1⟩, h2⟩
  | .ask c k, D => by
    show Common.Leaves _ ((orc c D).bind fun r => (k r.1).serve orc r.2)
    cases hc : D c with
    | some v =>
      rw [orc_some hc]
      exact leaves_mono (ends_leaves (k v) D) fun r ⟨h1, h2⟩ => ⟨⟨v, h2 _ _ hc, h1⟩, h2⟩
    | none =>
      rw [orc_none hc]
      intro v
      exact leaves_mono (ends_leaves (k v) (D.put c v)) fun r ⟨h1, h2⟩ =>
        ⟨⟨v, h2 _ _ (Bridge.put_self D c v), h1⟩, fun c' u hu => h2 _ _ (within_put hc v _ _ hu)⟩

theorem step_le {Stmt Wit Pf : Type} (rel : Stmt → Wit → Prop) (verify : Stmt → Pf → Common.Prog C (fun _ => V) Prop)
    (extract : (C → Option V) → Stmt → Pf → Wit) (Bad : DB C V → Prop)
    (hlink : ∀ x π R, Ends R (verify x π) True → ¬ rel x (extract R x π) → Bad R) (x : Stmt) (π : Pf) (log : DB C V) :
    wp (((verify x π).serve orc log).bind fun r => .ret (r.1 ∧ ¬ rel x (extract r.2 x π))) ind ≤
      wp ((verify x π).serve orc log) fun r => ind (Bad r.2) := by
  rw [wp_bind]
  refine wp_leaves (ends_leaves _ _) fun r ⟨hends, _⟩ => ?_
  simp only [wp_ret]
  refine ind_mono fun ⟨hok, hb⟩ => ?_
  have : Ends r.2 (verify x π) True := by
    have e : r.1 = True := propext ⟨fun _ => trivial, fun _ => hok⟩
    rw [← e]; exact hends
  exact hlink _ _ _ this hb

variable [Fintype C] {Stmt : Type} (X : Compiled C V Stmt) {S : SysFR C V} {N : NumsFR} {c : ℕ}

theorem classical_bound (hM : MeetsFR S N) (hN : N.Ok) (hX : X.Fails c fun _ D => S.sys.PP D) :
    X.system.Extracts fun n => (n + c) * N.κ + (n + c) ^ 2 * N.r2 / 2 := by
  intro n P hP
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let _ : AddCommGroup V := (Fintype.equivFin V).addCommGroup
  have h1 : X.system.cheats (fun x w => ¬ X.rel x w) P ≤
      (wp ((P.bind fun y => X.verify y.1 y.2).serve orc fun _ => none) fun r => ind (S.sys.PP r.2)).toReal := by
    unfold ProofSystem.cheats
    rw [chance_eq]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _)) ?_
    change wp (((P.serve orc fun _ => none).bind fun y : (Stmt × X.Pf) × DB C V =>
      ((X.verify y.1.1 y.1.2).serve orc y.2).bind fun r =>
      .ret (r.1 ∧ ¬ X.rel y.1.1 (X.extract r.2 r.2 y.1.1 y.1.2)))) ind ≤ _
    rw [serve_bind, wp_bind, wp_bind]
    exact wp_mono _ fun y => step_le X.rel X.verify (fun R => X.extract R R) S.sys.PP
      (fun x π R h1 h2 => hX.2 x π R R h1 (fun _ _ h => h) h2) y.1.1 y.1.2 y.2
  refine h1.trans ?_
  obtain ⟨P₀, hcap, hle⟩ := derandomize S.sys.PP _ (n + c) (fun _ => none) (Aggregate.calls_bind hP fun y => hX.1 y.1 y.2)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
  rw [ENNReal.toReal_ofReal (val_nonneg _ _ _), val_empty]
  have hz := (ob_zero _ _ Unit 0 S N (fun _ _ => N.κ) P₀ one 0 (n + c) hM hN hM.last hcap mass_one).1
  have hlk := lucky_le_calls (luck := fun _ _ => N.κ) hN.1 (fun _ _ => le_rfl) hcap mass_one
  push_cast at hz hlk
  linarith

theorem quantum_bound (hM : MeetsFR S N) (hN : N.Ok) (hX : X.Fails c fun _ D => S.sys.PP D) [AddCommGroup V] {a e : ℝ}
    (ha : 0 < a) (he : 0 < e) :
    Quantum.QExtracts X.system X.extract fun q d n => yFR N q d (n + c) ((n + c) * N.κ) a e ^ 2 := by
  intro W _ K P ψ q d n hP hψ
  obtain ⟨P₀, hcap, hle⟩ := derandomizeQ (fun _ D => S.sys.PP D)
    (fun x => x.1.2 ∧ ¬ X.rel x.1.1.1 (X.extract x.2.1 x.2.2 x.1.1.1 x.1.1.2))
    (Quantum.andThen (fun y => X.verify y.1 y.2) P) q d (n + c) (Quantum.start ψ) (fun _ => none)
    (caps_andThen (fun y => hX.1 y.1 y.2) P q d n hP.2) (Quantum.held_empty _)
    (leaves_mono (leaves_andThen _ P _ _) fun x h2 hw hf => by
      rw [eq_true hf.1] at h2
      exact hX.2 _ _ _ _ h2 hw hf.2)
  rw [Quantum.total_start hψ, ENNReal.ofReal_one, one_mul] at hle
  rw [chance_eq]
  have hlk := lucky_le_calls (luck := fun _ _ => N.κ) hN.1 (fun _ _ => le_rfl) hcap hψ
  have hb := (Flow.ob_lift _ _ W K S N (fun _ _ => N.κ) P₀ ψ q d (n + c) a e hM hN
    (fun _ D' j _ h => hM.last D' j h) hcap hψ ha he).trans (yFR_mono N q d (n + c) hlk ha he)
  push_cast at hb
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (measuredFrom_nonneg _ _ _ _) (le_trans (le_of_eq ?_) hle)) hb
  exact wp_bind _ _ _

theorem Proof.compile_chains : CompileChains := fun _ _ _ _ _ _ _ _ X _ hM hN hX =>
  ⟨classical_bound X hM hN hX, fun _ _ ha he => quantum_bound X hM hN hX ha he⟩

theorem ends_via {C C' V α : Type} (φ : C → C') {R : DB C' V} {a : α} : ∀ {p : Common.Prog C (fun _ => V) α},
    Ends R (p.via fun c => Common.call (R := fun _ => V) (φ c)) a → Ends (R ∘ φ) p a
  | .ret _, h => h
  | .draw _ _, ⟨x, h⟩ => ⟨x, ends_via φ h⟩
  | .ask _ _, ⟨v, hv, h⟩ => ⟨v, hv, ends_via φ h⟩

theorem calls_via {C C' V α : Type} (φ : C → C') : ∀ {p : Common.Prog C (fun _ => V) α} {n : ℕ},
    p.Calls (fun _ => true) n → (p.via fun c => Common.call (R := fun _ => V) (φ c)).Calls (fun _ => true) n
  | .ret _, _, h => h
  | .draw _ _, _, h => fun b => calls_via φ (h b)
  | .ask _ _, _, h => ⟨h.1, fun v => calls_via φ (h.2 v)⟩

theorem Proof.compile : Compile := by
  intro T I _ _ _ _ _ G N Stmt X key c hR hN hX
  obtain ⟨hM, hP⟩ := keyedCalls _ _ I G.system (· = Label.keys) N hN (by rintro _ rfl h; cases h)
    (fun c p h => by cases c <;> first | (cases p <;> rfl) | cases h) (root_step T G N hR hN).1
  have view_eq (k : I) (D : DB (Option I × Iop.Compile.Cell T) T.Val) :
      view (S := G.system) (· = Label.keys) k D = D ∘ keyCell k := funext fun c => by
    cases c <;> simp [view, place, tag, keyCell, Iop.Compile.Game.system, Cell.label]
  refine compile_chains _ _ _ N _ (X.keyed key) (c + 1) hM hN ⟨fun x π => ⟨Nat.le_add_left _ _, fun u =>
    ⟨(hX.1 x π).1, fun w => calls_via _ ((hX.1 x π).2 u)⟩⟩, ?_⟩
  rintro x π R D ⟨u, hu, w, hv, h1⟩ hw h2
  have hw' : DB.Within (R ∘ keyCell (key w)) (D ∘ keyCell (key w)) := fun c v h => hw _ v h
  refine hP (key w) D ?_
  rw [view_eq]
  refine (hX.2 x π _ _ ⟨u, hu, ends_via _ h1⟩ hw' ?_).elim (root_accept T G N _ _ hR hw').1 Or.inl
  simpa only [hu, hv, Option.bind_some, Option.elim_some] using h2

end Aggregate.Outer
