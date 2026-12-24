import MoulinHelped.Adaptive.Counted.Proof.TopLaw
import MoulinHelped.Adaptive.Counted.Proof.Bound
import MoulinHelped.Adaptive.Counted.Proof.PlanSteps
/-! # The steps over the book as the top of the chain, and the layers that end a chain -/
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof MoulinHelped.Counted.Join
open Cost.Data (code)
open MoulinHelped.Counted.Programs (port_tagged lift joint Returns Yields Never limit_same sends_more)
open MoulinHelped.Counted.Programs.Flat (comp_run step_comp keeps_below)
open MoulinHelped.Counted.Forgery (Piece)
open Quantum (Same)
variable {G : Setup} {k : Kit G}

def noCall : (x : Call G) → x.Reply
  | .h _ => 0 | .a _ => 0 | .tie .. => 0
  | .start .. | .reply .. | .abort _ | .look | .next .. | .sign .. | .watch _ | .fall _ | .fastSign .. | .fastNext .. | .peek .. => num 0
abbrev upper (G : Setup) (all : Bool) (M : ℕ) := (limited' (Stored.steps G all) Counted.Call.isOra M noCall).comp (Stored.book G)
theorem note_tagged {β φ} : MoulinHelped.Counted.Programs.Tagged (notePort (G := G) β φ) Stored.Note.isOra := fun x u h => by
  cases x with
  | box x => exact (port_tagged : MoulinHelped.Counted.Programs.Tagged (boxPort β φ) _) x u h
  | fresh | coins | marked => obtain ⟨_, rfl, -⟩ := h; exact ⟨_, rfl, by simp [Val.fst, Stored.Note.isOra]⟩
  | mark | bump => obtain ⟨_, _, rfl, -⟩ := h; exact ⟨_, rfl, by simp [tuple, Val.fst, Stored.Note.isOra]⟩
  | recoin => obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨_, rfl, by simp [tuple, Val.fst, Stored.Note.isOra]⟩
theorem upper_cert (s : StepsCert k) (b : BookCert k) (all : Bool) {M : ℕ} (hM : M < 2 ^ 290) : ∃ M₀ : Reduction, M₀.size ≤ 2 ^ 33 + 2 ^ 22 ∧
    ∀ E β π [Lends E G k β π] δ, Gauss E δ π → ∀ φ u, let ψ := bookPrices.at π φ; ∃ S,
    Top E δ M₀ Counted.Call.isOra (callPort β 0 (replyBits β (4 * M))) (upper G all M)
      (ontoPort E (boxPort β φ) 64 (Sum.elim Empty.elim Empty.elim) (joint (fun e => e.elim) fun e => e.elim)) S (sized β) any (output β)
      (stepPrice.at π ψ + lift) (prepaid G M π ψ + 344) (endPrice.at π ψ + 34 + u) u := by
  obtain ⟨M₁, z₁, s⟩ := s all
  obtain ⟨M₂, z₂, b⟩ := b
  refine ⟨MoulinHelped.Counted.Programs.below (M₁.limited' M (.num 0)) M₂, ?_, fun E β π L δ D φ u => ?_⟩
  · have := MoulinHelped.Counted.Programs.size_cap (M := M₁) (c := .num 0) hM (by decide)
    exact (MoulinHelped.Counted.Programs.size_below ..).trans (by omega)
  obtain ⟨S₂, b⟩ := b E β π δ (fun _ => D) φ 0 u (by norm_num)
  obtain ⟨ψ, e⟩ : ∃ ψ, bookPrices.at π φ = ψ := ⟨_, rfl⟩
  obtain ⟨S₁, s⟩ := s E β π δ (fun _ => D) ψ M (u + 16) hM
  rw [e] at b ⊢
  have one : 1 ≤ replyBits β (4 * M) := Nat.mul_pos (by omega) (by omega)
  have c := MoulinHelped.Counted.Programs.counted (U := callPort β (stepPrice.at π ψ + 2 ^ 20 + 330) (replyBits β (4 * M))) (d := noCall) (c := .num 0)
    (fee := fun _ => stepPrice.at π ψ) s hM (fun x _ h _ => by
      cases x <;> first | exact absurd rfl h | exact ⟨_, _, rfl, ⟨rfl, one⟩, by decide⟩ | exact ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩)
    fun _ => le_rfl
  have t : Top E δ _ Counted.Call.isOra (callPort β 0 (replyBits β (4 * M))) _ _ _ _ _ _ (stepPrice.at π ψ + 2 ^ 20 + 330) _ _ _ :=
    ⟨fun _ _ h => h.2.1, c⟩
  exact ⟨_, (t.below b note_tagged le_rfl).more (by unfold lift; omega) (by omega) (by omega)⟩

attribute [local irreducible] Common.Sends
theorem upper_same (law : Stored.SameLaw) (fit : G.Fit) (all : Bool) {M} {A : Counted.Adversary G Win} (h : Common.Sends Counted.Call.isOra A M) :
    let D := (trimmedFalls G all).run ((Counted.front G Win).run A)
    Common.Sends MoulinMajority.IdealSigner.Call.isOra D (32 * (M + 2)) ∧ ∀ i, Same (D i) ((upper G all M).run A i) := by
  obtain ⟨⟨_, r⟩, _, _, _, -, m⟩ := profilesFalls G
  refine ⟨?_, fun i => (law G all A fit).trans ?_⟩
  · rw [run_trimmedFalls]
    refine (Hop.tools.passes _ _ _ _ _ _ _ _ _ _ _ id (Hop.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1).2.1 _ _ (m.own (by omega) ?_)
    unfold Common.Sends at h ⊢; exact fun i => Law.calls_map.2 (calls_front (fun z => by rw [act_isOra]) h i)
  · rw [comp_run]; exact step_comp (limit_same h) (fun _ => Moulin.Counted.Same.refl _) i
section
variable {I' Q' α' : Type} {R' : Q' → Type} {L : Layer Unit (Counted.Call.Reply (G := G)) Win I' R' α'}
/-- The layer L answers each query as ansOf does. -/
structure Passes (L : Layer Unit (Counted.Call.Reply (G := G)) Win I' R' α') (hash : Bytes → Prog (Q' ⊕ L.Z) (Two R' L.V) Out)
    (spot : Piece → L.Z) (f : (z : Piece) → L.V (spot z) → z.Ans) (key : L.σ → Shared.Gauss.Key × Mat) (set : L.σ → Chain.Cover) : Prop where
  h : ∀ y s, L.host (.h y) s = ((set s y).elim (hash y) pure).bind fun r => .ret (r, s)
  a : ∀ rho s A F, Yields L s A F (.a rho) (if rho = (key s).1 then (key s).2 else f (.a rho) (F _))
  tie : ∀ sid ω l s A F, Yields L s A F (.tie sid ω l) (f (.tie sid ω l) (F _))
theorem Passes.same {hash spot f key set} (h : Passes L hash spot f key set) (A i) : Same (L.run A i) ((MoulinHelped.Counted.Join.flat L Counted.Call.isOra fun s =>
    ansOf hash (fun z => f z <$> call (R := Two R' L.V) (.inr (spot z))) (key s).1 (key s).2 (set s)).run A i) :=
  flat_same (A := A) (i := i) fun z s o => by
    cases z with
    | h y => exact .inl (h.h y s)
    | a rho => exact .inr fun F => ⟨_, h.a rho s _ F, Returns.map (Returns.ite id .ret (.own .ret)) _⟩
    | tie sid ω l => exact .inr fun F => ⟨_, h.tie sid ω l s _ F, Returns.map (.own .ret) _⟩
    | _ => cases o
theorem passes_chain {J γ all κ M N first} {out : Chain.Claim → Chain.State → γ} {first' : I' → _} :
    Passes (chain (J := J) G.caps κ N (upper G all M) first out first') (fun y => call (R := Two _ _) (.inl y)) (fun z => .inl (.inr z)) (fun _ => id)
      (fun s => (rhoOf s.1.2.2.2.1, s.1.2.2.1)) (·.2.2.set) :=
  ⟨fun y s => chain_h (x := Counted.Call.h y) (s := s) (g := id) rfl,
    fun rho s _ _ => (chain_ora (x := Counted.Call.a rho) (s := s) (z := .a rho) (g := id) rfl (core_a rho) :),
    fun sid ω l s _ _ => (chain_ora (x := Counted.Call.tie sid ω l) (s := s) (z := .tie sid ω) (g := fun r => r l) rfl (core_tie sid ω) :)⟩
variable {I α σ : Type} {hash : Bytes → Prog Q' R' Out} {first : I' → Prog Q' R' (I × σ)} {last : α' → σ → Prog Q' R' α}
theorem Passes.bottom {L : Layer Unit (Counted.Call.Reply (G := G)) Win I Hash α'} {spot f key set}
    (h : Passes L (fun y => call (R := Two Hash L.V) (.inl y)) spot f key set) {x : Bytes → Q'} {g : ∀ y, R' (x y) → Out} :
    Passes (L.comp (bottom (fun y => .ask (x y) fun r => .ret (g y r)) first last)) (fun y => .ask (.inl (x y)) fun r => .ret (g y r))
      (fun z => .inl (spot z)) f (fun s => key s.1) fun s => set s.1 := by
  refine ⟨fun y s => ?_, fun _ _ _ _ => .comp (h.a ..), fun _ _ _ _ _ _ => .comp (h.tie ..)⟩
  change _ <$> (L.host (.h y) s.1).serve _ _ = _
  rw [h.h]
  cases set s.1 y <;> rfl
theorem bottom_run (A : I → Prog Bytes Hash α') (i : I') :
    (bottom hash first last).run A i = first i >>= fun y => (A y.1).via hash >>= fun a => last a y.2 := by
  have e (p : Prog Bytes Hash α') (s : σ) : p.serve (fun y s => (·, s) <$> down (hash y)) s = (·, s) <$> down (p.via hash) := by
    induction p with
    | ret => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih =>
      simp only [Prog.serve, Prog.via, down, ← bind_eq, bind_map_left] at ih ⊢
      simp only [ih, bind_eq, Cost.via_bind]; exact (bind_bind _ _ _).symm
  have d : (down (first i) >>= fun y => (A y.1).serve (fun y s => (·, s) <$> down (hash y)) y.2 >>= fun r => down (last r.1 r.2)) =
      down (first i >>= fun y => (A y.1).via hash >>= fun a => last a y.2) := by
    simp only [e, bind_map_left]; simp only [down, bind_eq, Cost.via_bind]
  refine (congrArg (Common.aside _) d).trans ?_
  exact (congrArg (Prod.fst <$> ·) (keeps_below ..)).trans ((bind_bind _ _ _).trans (Sim.bind_ret _))
end
end MoulinHelped.Adaptive.Code
