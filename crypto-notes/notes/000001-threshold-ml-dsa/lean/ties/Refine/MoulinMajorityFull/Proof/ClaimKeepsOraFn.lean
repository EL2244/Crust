import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraBase
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem via_map {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {γ δ : Type} (h : (x : Q) → Prog Q' R' (R x)) (f : γ → δ)
    (p : Prog Q R γ) : Prog.via h (f <$> p) = f <$> Prog.via h p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih =>
    show (h x).bind (fun r => Prog.via h (f <$> k r)) = ((h x).bind fun r => Prog.via h (k r)).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun r => (ih r).trans (Law.map_eq _ _))
theorem via_bind {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {γ δ : Type} (h : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R γ) (g : γ → Prog Q R δ) : Prog.via h (p.bind g) = (Prog.via h p).bind fun a => Prog.via h (g a) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih =>
    show (h x).bind (fun r => Prog.via h ((k r).bind g)) = ((h x).bind fun r => Prog.via h (k r)).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext ih)
theorem via_via {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {γ : Type}
    (h : (x : Q) → Prog Q' R' (R x)) (H : (y : Q') → Prog Q'' R'' (R' y)) (p : Prog Q R γ) :
    Prog.via H (Prog.via h p) = Prog.via (fun x => Prog.via H (h x)) p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => rw [Prog.via, via_bind]; exact congrArg _ (funext ih)

theorem wire_fn (k : Kit G) (f : Fun) (ws : Wires G) :
    (wire k α).host (.fn f) ws = (fun r => (r, ws)) <$> (callFun f).via (fun y => Prog.ask (Sum.inl y) Prog.ret) :=
  via_map _ _ _

def VcO (y : Vault G) : Prop := (∃ z, y = .ora z) ∨ ∃ f h, y = Vault.sec (.ask f) h
def vcFn (last : α → State G → X Bool) (w : GameState G) : (y : Vault G) →
    Prog (SecretCall G ⊕ ((vault (G := G) false (Party G → Bytes) α).comp (core last)).Z)
      (Two SecretCall.Reply ((vault (G := G) false (Party G → Bytes) α).comp (core last)).V) (Vault.Reply y)
  | .ora z => Prog.ask (Sum.inr (Sum.inr z)) Prog.ret
  | .sec x _ => Prog.ask (Sum.inl x) Prog.ret
  | y => Prod.fst <$> ((vault false _ α).comp (core last)).host y ((), w)
theorem vc_keep (last : α → State G → X Bool) (w : GameState G) (y : Vault G) (hy : VcO y) :
    ((vault (G := G) false (Party G → Bytes) α).comp (core last)).host y ((), w) = (fun r => (r, (), w)) <$> vcFn last w y := by
  rcases hy with ⟨z, rfl⟩ | ⟨f, hf, rfl⟩
  · refine (comp_host_fwd (vault false (Party G → Bytes) α) (core last) (Vault.ora z) (Sum.inl (StepCall.move (.online (.ora z)))) id
      () w (vault_ora (G := G) (α := α) z)).trans ?_
    rw [core_ora]
    rfl
  · exact (comp_host_fwd (vault false (Party G → Bytes) α) (core last) (Vault.sec (.ask f) hf) (Sum.inr (SecretCall.ask f)) id () w rfl).trans rfl
theorem callFun_asks (f : Fun) :
    AsksOnly (Sum.elim (VcO (G := G)) fun (_ : Empty) => True) ((callFun (G := G) f).via fun y =>
      (Prog.ask (Sum.inl y) Prog.ret : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) (Vault.Reply y))) := by
  cases f with
  | hash y => exact ⟨Or.inr ⟨_, _, rfl⟩, fun _ => trivial⟩
  | prf key l y => exact ⟨Or.inr ⟨_, _, rfl⟩, fun _ => trivial⟩
  | g s y =>
    refine ⟨Or.inr ⟨_, _, rfl⟩, fun r => ?_⟩
    show AsksOnly _ (Prog.via _ (if h : _ then _ else _))
    split
    · exact ⟨Or.inl ⟨_, rfl⟩, fun _ => trivial⟩
    · trivial
theorem bind_ret_ora {Q : Type} {R : Q → Type} {γ : Type} (p : Prog Q R γ) : p.bind Prog.ret = p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem above_fn (k : Kit G) (last : α → State G → X Bool) (f : Fun) (ws : Wires G) (w : GameState G) :
    (above k last).host (.fn f) (ws, (), w) =
      (fun r => (r, ws, (), w)) <$> (callFun f).via (fun y => right (V₀ := (wire k α).V) (vcFn last w y)) := by
  refine (comp_host_prog (wire k α) ((vault false (Party G → Bytes) α).comp (core last)) (.fn f) ws ((), w) _ VcO
    (vcFn last w) (wire_fn k f ws) (callFun_asks f) (vc_keep last w)).trans ?_
  rw [via_via]
  refine congrArg _ (congrArg (Prog.via · (callFun f)) (funext fun y => ?_))
  exact bind_ret_ora _
theorem asksOnly_bind {Q : Type} {R : Q → Type} {γ δ : Type} {o : Q → Prop} (p : Prog Q R γ) (g : γ → Prog Q R δ)
    (hp : AsksOnly o p) (hg : ∀ a, AsksOnly o (g a)) : AsksOnly o (p.bind g) := by
  induction p with
  | ret a => exact hg a
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem asksOnly_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {γ : Type} {o : Q → Prop} {o' : Q' → Prop}
    (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R γ) (hp : AsksOnly o p) (hh : ∀ x, o x → AsksOnly o' (h x)) :
    AsksOnly o' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact asksOnly_bind _ _ (hh x hp.1) fun r => ih r (hp.2 r)
theorem via_congr {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {γ : Type} {o : Q → Prop} (h h' : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R γ) (hp : AsksOnly o p) (e : ∀ x, o x → h x = h' x) : p.via h = p.via h' := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg₂ Prog.bind (e x hp.1) (funext fun r => ih r (hp.2 r))

def sfFn (k : Kit G) (sfl : (safeFed k).σ) (rg : (kemGame k).σ) : (x : SecretCall G) →
    Prog (Empty ⊕ ((safeFed k).comp (kemGame k)).Z) (Two Nothing ((safeFed k).comp (kemGame k)).V) (SecretCall.Reply x)
  | .ask f => Prog.ask (Sum.inr (Sum.inl f)) Prog.ret
  | x => Prod.fst <$> ((safeFed k).comp (kemGame k)).host x (sfl, rg)
theorem sf_keep (k : Kit G) (sfl : (safeFed k).σ) (rg : (kemGame k).σ) (x : SecretCall G) (hx : ∃ f, x = .ask f) :
    ((safeFed k).comp (kemGame k)).host x (sfl, rg) = (fun r => (r, sfl, rg)) <$> sfFn k sfl rg x := by
  obtain ⟨f, rfl⟩ := hx
  exact (comp_host_side (safeFed k) (kemGame k) (SecretCall.ask f) f id sfl rg rfl).trans rfl
theorem callFun_asks0 (f : Fun) : AsksOnly (VcO (G := G)) (callFun (G := G) f) := by
  cases f with
  | hash y => exact ⟨Or.inr ⟨_, _, rfl⟩, fun _ => trivial⟩
  | prf key l y => exact ⟨Or.inr ⟨_, _, rfl⟩, fun _ => trivial⟩
  | g s y =>
    refine ⟨Or.inr ⟨_, _, rfl⟩, fun r => ?_⟩
    show AsksOnly _ (if h : _ then _ else _)
    split
    · exact ⟨Or.inl ⟨_, rfl⟩, fun _ => trivial⟩
    · trivial
theorem onBytesFed_fn (k : Kit G) (last : LayerOutput G β → State G → X Bool) (f : Fun) (ws : Wires G) (w : GameState G)
    (sfl : (safeFed k).σ) (rg : (kemGame k).σ) :
    (onBytesFed k last).host (.fn f) ((ws, (), w), (sfl, rg)) = (fun r => (r, (ws, (), w), (sfl, rg))) <$>
      ((callFun f).via (fun y => right (V₀ := (wire k (LayerOutput G β)).V) (vcFn last w y))).via
        (innerKept (V₀ := (above k last).V) ((safeFed k).comp (kemGame k)) (sfFn k sfl rg)) := by
  refine comp_host_prog (above k last) ((safeFed k).comp (kemGame k)) (.fn f) (ws, (), w) (sfl, rg) _ (fun x => ∃ f', x = .ask f')
    (sfFn k sfl rg) (above_fn k last f ws w) ?_ (sf_keep k sfl rg)
  refine asksOnly_via _ _ (callFun_asks0 f) fun y hy => ?_
  rcases hy with ⟨z, rfl⟩ | ⟨f', hf, rfl⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨⟨f', rfl⟩, fun _ => trivial⟩
def rightH {G₀ Z Z₀ : Type} {RG : G₀ → Type} {V : Z → Type} (V₀ : Z₀ → Type) :
    (y : G₀ ⊕ Z) → Prog (G₀ ⊕ Z₀ ⊕ Z) (Two RG (Two V₀ V)) (Two RG V y)
  | .inl g => Prog.ask (Sum.inl g) Prog.ret
  | .inr z => Prog.ask (Sum.inr (Sum.inr z)) Prog.ret
theorem right_eq_via {G₀ Z Z₀ : Type} {RG : G₀ → Type} {V : Z → Type} {V₀ : Z₀ → Type} {γ : Type}
    (p : Prog (G₀ ⊕ Z) (Two RG V) γ) : right (V₀ := V₀) p = p.via (rightH V₀) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg (Prog.ask _) (funext ih)
    · exact congrArg (Prog.ask _) (funext ih)
theorem gate_fn (k : Kit G) (out : β → D G (Bool × Win)) (f : Fun) (d : Hosts G) :
    (approvalLayer k out).host (.inr (.fn f)) d = Prog.ask (Sum.inl (ByteMove.fn f)) fun v => Prog.ret (v, d) := rfl
theorem relay_fn (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (f : Fun) (s : St G) :
    (relayPlain k N fin).layer.host (.fn f) s = Prog.ask (Sum.inl (Sum.inr (ByteMove.fn f))) fun v => Prog.ret (v, s) := rfl
end Refine.MoulinMajorityFull
