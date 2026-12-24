import Common.Hops.Proof.LawPlay
import MoulinHelped.Counted.Witness.Library
import MoulinHelped.Proof.Game.Real.WLiftPos
import MoulinHelped.Proof.Packed.Base
import MoulinHelped.Witness.OnBytes.Spec
open Common.Hop Cost MoulinHelped.ByteMove.Wit
noncomputable section
namespace MoulinHelped.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Common (Layer Game Nothing)
open Moulin.Proof.Box (X)
open MoulinHelped.ByteMove.Wit (Γ St Tab Fair Answers lift_fixed_sub_lazy)
variable {G : Setup} {α : Type}

section
variable {I Q β I' Q' α' β' I'' Q'' α'' β'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
def relast (L : Layer I R α I' R' α') (last : β → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) β') : Layer I R β I' R' β' :=
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, last⟩
theorem relast_inner (L : Layer I R α I' R' α') (l : β → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) β') {Z₀ : Type} (V₀ : Z₀ → Type) :
    (relast L l).inner V₀ = L.inner V₀ := by funext y s; cases y <;> rfl
theorem relast_comp (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (l : β → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) β')
    (l' : β' → L'.σ → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) β'') : (relast L l).comp (relast L' l') =
    relast (L.comp L') fun a s => (l a s.1).serve (L'.inner L.V) s.2 >>= fun r => right (l' r.1 r.2) := by
  unfold Layer.comp; rw [relast_inner]; rfl
end
variable (k : Kit G)
theorem core_relast (last : α → State G → X Bool) : core last =
    relast (core (G := G) fun (_ : Unit) _ => pure true) fun a z => (last a z.2).via fun y => .ask (.inr y) .ret := by
  unfold core relast; congr
theorem bytes_relast (last : α → State G → X Bool) : ∃ l, onBytes k last = relast (Γ k) l ∧
    ∀ a (s : St k) b, last a s.1.2.2.2 = pure b → l a s = pure b := by
  have w : wire k α = relast (wire k Unit) fun a _ => pure a := rfl
  have v : vault (G := G) false (Party G → Bytes) α = relast (vault false _ Unit) fun a _ => pure a := rfl
  have z : (safe k true).comp (kemGame k) = relast ((safe k true).comp (kemGame k)) ((safe k true).comp (kemGame k)).last := rfl
  refine ⟨_, by unfold onBytes above; rw [core_relast, w, v, relast_comp, relast_comp, z, relast_comp]; rfl, fun a s b e => ?_⟩
  show Prog.bind (Prog.serve _ (right (right (Prog.via _ (last a s.1.2.2.2)))) _) _ = _
  rw [e]; rfl

inductive Mv (G : Setup) | roster (ρ : ℕ) (d : Bytes) | start (j : Party G) (d : Bytes) | reply (c : ℕ) (u v : Bytes)
def Mv.call : Mv G → BlockCall G | roster ρ d => .committee ρ d | start j d => .start j d | reply c u v => .reply c u v
def Mv.real : Mv G → ByteMove G | roster ρ d => .committee ρ d | start j d => .start j d | reply c u v => .reply c u v
def tells (a : α) : List (Mv G) → Prog (BlockCall G) BlockCall.Reply α | [] => .ret a | m :: l => .ask m.call fun _ => tells a l
def tellsReal (a : α) : List (Mv G) → Prog (ByteMove G) ByteMove.Reply α | [] => .ret a | m :: l => .ask m.real fun _ => tellsReal a l
theorem blocks_tells (a : α) (l : List (Mv G)) (i) : (byBlocks α).run (fun _ => tells a l) i = tellsReal a l := by
  suffices h : ∀ T, Prod.fst <$> ((tells a l).serve (byBlocks α).host () >>= fun r => (byBlocks α).last r.1 r.2).serve
    (keeps (byBlocks (G := G) α).ν) T = tellsReal a l from h _
  induction l with
  | nil => exact fun _ => rfl
  | cons m l ih => intro T; cases m <;> exact congrArg (Prog.ask _) (funext fun _ => ih T)
inductive Trail (g : ByteMove.Wit.Tab k) : St k → List (Mv G) → St k → Prop
  | nil (s) : Trail g s [] s
  | cons {s m r s' l s''} : Answers k g s (Mv.real m) r s' → Trail g s' l s'' → Trail g s (m :: l) s''
variable {k} {g : ByteMove.Wit.Tab k}
theorem Trail.snoc {s s' s'' l m r} (p : Trail k g s l s') (a : Answers k g s' (Mv.real m) r s'') : Trail k g s (l ++ [m]) s'' := by
  induction p with
  | nil s => exact .cons a (.nil _)
  | cons b _ ih => exact .cons b (ih a)
theorem Trail.serve (a : α) {s s' l} (p : Trail k g s l s') :
    (a, s') ∈ (fixed g ((tellsReal a l).serve (fun x st => raise ((Γ k).host x st)) s)).support := by
  induction p with
  | nil s => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | @cons s m r s' l s'' h _ ih =>
    show _ ∈ (fixed g (raise ((Γ k).host m.real s) >>= fun q =>
      (tellsReal a l).serve (fun x st => raise ((Γ k).host x st)) q.2)).support
    rw [fixed_bind]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(r, s'), h, ih⟩
theorem win_pos (hg : Fair k g) {pk s₀ s l} (h0 : (pk, s₀) ∈ (fixed g (raise ((Γ k).first ()))).support) (p : Trail k g s₀ l s)
    {last : α → State G → X Bool} {a : α} (e : last a s.1.2.2.2 = pure true) : 0 < win k last fun _ => tells a l := by
  obtain ⟨f, e₁, e₂⟩ := bytes_relast k last
  rw [win, funext (blocks_tells a l), e₁, chance_eq]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff]
  refine lift_fixed_sub_lazy (V := (Γ k).V) g hg _ _ (fun _ _ h => by simp at h) ?_
  show true ∈ (fixed g (raise ((Γ k).first ()) >>= fun y =>
    (tellsReal a l).serve (fun x st => raise ((Γ k).host x st)) y.2 >>= fun r => raise (f r.1 r.2))).support
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(pk, s₀), h0, ?_⟩
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(a, s), p.serve a, ?_⟩
  rw [e₂ a s true e]
  exact (PMF.mem_support_pure_iff _ _).2 rfl

abbrev none' : Quantum.Regs := ⟨Unit, Unit, Unit, 0⟩
def tree (a : α) : List (Mv G) → Quantum.Tree none' (BlockCall G) BlockCall.Reply α | [] => .ret a | m :: l => .ask m.call fun _ => tree a l
def foe (a : α) (l : List (Mv G)) : Quantum G α := ⟨none', fun _ => 1, fun _ => tree a l⟩
theorem foe_shadow (a : α) (l : List (Mv G)) : (foe a l).shadow = fun _ => tells a l := by
  funext i
  show (tree a l).shadow _ = _
  induction l with
  | nil => rfl
  | cons m l ih => exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem Mv.no_ora (m : Mv G) : m.call.isOra = false := by cases m <;> rfl
theorem foe_caps (a : α) (l : List (Mv G)) : (foe a l).Caps BlockCall.isOra 1 0 0 0 := by
  refine ⟨by
    show ∑ _ : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp, fun i => ?_⟩
  show (tree a l).Caps _ _ 0 0 0
  induction l with
  | nil => trivial
  | cons m l ih => exact ⟨by rw [m.no_ora]; rfl, fun _ => by rw [Nat.zero_sub]; exact ih⟩
theorem tells_calls (a : α) {o : BlockCall G → Bool} : ∀ {l : List (Mv G)} {n}, l.countP (fun m => o m.call) ≤ n → Law.Calls o (tells a l) n
  | [], _, _ => trivial
  | m :: l, n, h => by
    rw [List.countP_cons] at h
    exact ⟨by cases e : o m.call <;> simp_all; omega, fun _ => tells_calls a (by cases e : o m.call <;> simp_all; omega)⟩
theorem tells_brief [Data α] {x : Caps} {a : α} {l : List (Mv G)} (h : l.length ≤ x.M) (h' : ∀ m ∈ l, (Data.code m.call).size ≤ x.B)
    (ha : (Data.code a).size ≤ x.B) : Brief x fun _ => tells a l := by
  refine ⟨fun _ => tells_calls a (List.countP_le_length.trans h), fun _ => ⟨tells_calls a ?_, ?_⟩⟩
  · exact (List.countP_eq_zero.2 fun m hm => by simpa using fun _ => h' m hm).le
  · clear h h'
    induction l with
    | nil => exact ha
    | cons m l ih => exact ⟨le_rfl, fun _ => ih⟩
end MoulinHelped.Counted.Witness
