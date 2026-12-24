import Gyre.Async.Quantum.Proof.Hashed.Steps
open Gyre.Async.Coupling Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Near
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical Filter
open Gyre.Async.Base.Cover (Loc near read_near uniform)
open Gyre.Async.Base.CoverRun (stage_ret stage_ask)
variable {L : Type} [Field L] [Algebra Fq L] {T α σ : Type} {l : Filter T} {t₀ : T}

theorem stage_script (k : (x : Call₂ (V L)) → σ → x.Reply × σ) (f : α) : ∀ (as : List (Act ℕ (V L))) s n,
    stage k (script f as) s n = ⟨script f (as.drop n), (as.take n).foldl (fun s a => (k (.old (.act a)) s).2) s⟩
  | [], s, n => by rw [script, stage_ret, List.drop_nil, List.take_nil]; rfl
  | _ :: _, _, 0 => rfl
  | a :: as, s, n + 1 => by rw [script, stage_ask, stage_script k f as]; rfl
theorem head_script (f f' : α) (as : List (Act ℕ (V L))) (s : σ) :
    (⟨script f as, s⟩ : Cfg _ Call₂.Reply α σ).head = (⟨script f' as, s⟩ : Cfg _ Call₂.Reply α σ).head := by
  cases as <;> rfl
theorem resolves_script (f : α) : ∀ as : List (Act ℕ (V L)), Resolves (script f as) (script f as)
  | [] => rfl
  | _ :: as => ⟨_, rfl, fun _ => resolves_script f as⟩
theorem evalQ_loc {Q β γ : Type} {R : Q → Type} {k : T → (x : Q) → σ → R x × σ} (hk : ∀ x s, Loc l t₀ fun t => k t x s) (d : γ)
    {f : T → β → Coin.Prog Q R γ} (hf : ∀ b s, Loc l t₀ fun t => evalQ (k t) d (f t b) s) :
    ∀ (p : Coin.Prog Q R β) s, Loc l t₀ fun t => evalQ (k t) d (p.bind (f t)) s
  | .ret b, s => hf b s
  | .coin .., _ => .const _
  | .ask x c, s => Loc.app (fun t (r : R x × σ) => evalQ (k t) d ((c r.1).bind (f t)) r.2) (hk x s) (evalQ_loc hk d hf _ _)
theorem plainS_loc (u : Public) (H) {t : T → ℕ → ℕ → ℕ → Fq} {β : T → ℕ → Blank} {ρ : T → ℕ → Vec 14 Bool}
    (ht : ∀ κ i, Loc l t₀ fun z => t z κ i) (hβ : ∀ κ, Loc l t₀ fun z => β z κ) (hρ : ∀ k, Loc l t₀ fun z => ρ z k) (x g) :
    Loc l t₀ fun z => plainS u ⟨H, t z, β z, ρ z⟩ x g := by
  cases x with
  | hash => exact .of_all fun _ => rfl
  | commit κ => filter_upwards [(hβ κ).ev, (hρ g.count).ev] with z e1 e2; simp only [plainS, e1, e2]
  | omega κ => filter_upwards [(hβ κ).ev] with z e; simp only [plainS, e]
  | tee κ => filter_upwards [(hβ κ).ev] with z e; simp only [plainS, e]
  | step κ i => filter_upwards [(ht κ i).ev] with z e; simp only [plainS, e]
  | message κ i => filter_upwards [(hβ κ).ev, (ht κ i).ev] with z e1 e2; simp only [plainS, e1, e2]

variable [Fintype L]
inductive Jx (L : Type)
  | h (x : Place (V L)) | g (x : Place (V L)) | m (x : MulCall (V L)) | r (x : SaltName (V L)) | p (x : PadName L)
  | t (x : ℕ × ℕ) | k (x : ℕ) | c (x : ℕ)
abbrev Jx.Ans : Jx L → Type
  | .h _ => V L | .g _ => V L | .m _ => V L | .r _ => Fin (2 ^ 256) | .p _ => V L
  | .t _ => Fin 137077 → Fq | .k _ => Raw | .c _ => Vec 14 Bool
instance (i : Jx L) : Finite i.Ans := by cases i <;> infer_instance
variable (E : Coupling.Env L) (H : Bytes → Common.Out)
def simz (z : (i : Jx L) → i.Ans) (g : Rec L × Coupling.ISt) (a : Act ℕ (V L)) : Rec L × Coupling.ISt :=
  let r := evalQ (plainS E.u ⟨H, fun κ i => nth (z (.t (κ, i))), fun κ => (z (.k κ)).blank, fun k => z (.c k)⟩)
    (Fallback.blankOf (.old (.act a)), g.1) (E.p.answer E.u H (fun x => z (.h x)) (fun x => z (.g x)) (fun x => z (.m x))
      (fun x => (z (.r x)).val) (fun x => z (.p x)) (.old (.act a)) g.1) g.2
  (r.1.2, r.2)
theorem simz_loc (z₀ : (i : Jx L) → i.Ans) (g a) : Loc (near z₀) z₀ fun z => simz E H z g a := by
  have h1 (x) := read_near z₀ (.h x)
  have h2 (x) := read_near z₀ (.g x)
  have h3 (x) := read_near z₀ (.m x)
  have h4 (x) := (read_near z₀ (.r x)).comp Fin.val
  have h5 (x) := read_near z₀ (.p x)
  have hk := plainS_loc E.u H (fun κ i => (read_near z₀ (.t (κ, i))).comp nth) (fun κ => (read_near z₀ (.k κ)).comp Raw.blank)
    fun k => read_near z₀ (.c k)
  refine Loc.comp (fun r : (Option (Seen L) × Rec L) × Coupling.ISt => (r.1.2, r.2)) ?_
  simp only [Setup.answer]
  refine Loc.app (fun (z : (i : Jx L) → i.Ans) (q : Game.Sim (Rec L)) => evalQ
      (plainS E.u ⟨H, fun κ i => nth (z (.t (κ, i))), fun κ => (z (.k κ)).blank, fun k => z (.c k)⟩) _ (q.bind fun m =>
        let σ' := E.p.move (fun x => z (.h x)) (E.p.open fun x => (z (.r x)).val) (E.p.play E.u H (fun x => z (.h x))
          (fun x => z (.g x)) (fun x => z (.m x)) (fun x => z (.p x)) m) a m.σ
        .ret (σ'.map fun σ' => (E.p.hide σ', []), { m with σ := σ'.getD m.σ })) g.2)
    (Cover.ahead_loc (H := H) E.p E.u h1 h2 h3 h4 h5 g.1 a) (evalQ_loc hk _ (fun m s => ?_) _ _)
  exact (Cover.play_loc (H := H) E.p E.u h1 h2 h3 (Cover.open_loc E.p h4) h5 m a m.σ).comp fun σ' =>
    (((σ'.map fun σ' => (E.p.hide σ', []), { m with σ := σ'.getD m.σ }) : Option (Seen L) × Rec L), s)
theorem fold_loc (z₀ : (i : Jx L) → i.Ans) : ∀ (as : List (Act ℕ (V L))) g, Loc (near z₀) z₀ fun z => as.foldl (simz E H z) g
  | [], _ => .const _
  | a :: as, g => Loc.app (fun z g' => as.foldl (simz E H z) g') (simz_loc E H z₀ g a) (fold_loc z₀ as _)
def packS {I : Idx L} (ω : Ω I) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) : (i : Jx L) → i.Ans
  | .h x => τ x | .g x => ω.τ' x | .m x => υ x | .r x => table I.R ω.1.2.2.2.2.1 x | .p x => ω.π x
  | .t x => table I.T ω.2.1 x | .k x => table I.K ω.2.2.1 x | .c x => ω.ρ x
attribute [local irreducible] Setup.answer in
theorem covers_sim (as : List (Act ℕ (V L))) : ∃ (S₀ : Finset (Place (V L))) (M₀ : Finset (MulCall (V L))),
    ∀ I : Idx L, I.H = H → S₀ ⊆ I.S → M₀ ⊆ I.M → ∀ f, CoversSim E I (script f as) := by
  obtain ⟨J, hJ⟩ := uniform (f := fun z => as.inits.map fun y => y.foldl (simz E H z) (rec0, ist0))
    fun z₀ => Loc.map fun y => fold_loc E H z₀ y _
  refine ⟨J.preimage .h (fun _ _ _ _ e => by cases e; rfl), J.preimage .m (fun _ _ _ _ e => by cases e; rfl),
    fun I hH hS hM f ω τ υ e1 e2 n => ?_⟩
  have e := hJ (packS ω ω.τ ω.υ) (packS ω τ υ) fun i hi => by
    cases i
    case h x => exact (e1 x (hS (Finset.mem_preimage.2 hi))).symm
    case m x => exact (e2 x (hM (Finset.mem_preimage.2 hi))).symm
    all_goals rfl
  rw [simAt, stage_script, stage_script]
  subst hH
  have := List.map_inj_left.1 e (as.take n) (List.mem_inits _ _ |>.2 (List.take_prefix n as))
  refine congrArg _ (Eq.trans ?_ (this.trans ?_))
  · unfold simH
    rw [plain_eq]
    rfl
  · rw [plain_eq]
    rfl
theorem long_script (as : List (Act ℕ (V L))) : ∃ I₀ : Idx L, ∀ I : Idx L, I.H = H → Under I₀ I → ∀ f : Forgery,
    Enough E I (script f as) ∧ Covers E I (script f as) ∧ CoversSim E I (script f as) := by
  let f₀ : Forgery := ⟨[], [], 0, fun _ => false⟩
  obtain ⟨I₁, h₁⟩ := long_real₃ E H (script f₀ as)
  obtain ⟨S₀, M₀, h₂⟩ := covers_sim E H as
  refine ⟨{ I₁ with S := I₁.S ∪ S₀, M := I₁.M ∪ M₀ }, fun I hH ⟨hS, hM, hR, hP, hT, hK, hC⟩ f => ?_⟩
  obtain ⟨k1, k2⟩ := h₁ I hH (Finset.union_subset_left hS) (Finset.union_subset_left hM) hR hP hT hK hC _ (resolves_script f₀ as)
  refine ⟨⟨k1.1, fun ω n => ?_⟩, fun τ τ₁ υ υ₁ ς ς₁ π π₁ a1 a2 a3 a4 a5 a6 n => ?_,
    h₂ I hH (Finset.union_subset_right hS) (Finset.union_subset_right hM) f⟩
  · have k := k1.2 ω n
    simp only [realAt, stage_script] at k ⊢
    rwa [head_script f f₀]
  · have k := k2 τ τ₁ υ υ₁ ς ς₁ π π₁ a1 a2 a3 a4 a5 a6 n
    simp only [stage_script, Cfg.mk.injEq, true_and] at k ⊢
    exact k
end Gyre.Async.Hashed.Near
