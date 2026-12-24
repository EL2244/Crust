import Refine.MoulinMajorityFull.Proof.ClaimFedGame
import Refine.MoulinMajorityFull.Proof.ClaimTie
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
theorem comp_host_fwd {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (x : Q) (y : Q') (g : R' y → R x)
    (s : L.σ) (s' : L'.σ) (h : L.host x s = Prog.ask (Sum.inl y) fun r => Prog.ret (g r, s)) :
    (L.comp L').host x (s, s') = (fun p => (g p.1, s, p.2)) <$> right (L'.host y s') := by
  simp only [Layer.comp, Law.nest, h, Prog.serve, Layer.inner]
  rw [Law.map_eq, Law.bind_assoc]
  rfl
theorem comp_host_side {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (x : Q) (z : L.Z) (g : L.V z → R x)
    (s : L.σ) (s' : L'.σ) (h : L.host x s = Prog.ask (Sum.inr z) fun v => Prog.ret (g v, s)) :
    (L.comp L').host x (s, s') = Prog.ask (Sum.inr (Sum.inl z)) fun v => Prog.ret (g v, s, s') := by
  simp only [Layer.comp, Law.nest, h, Prog.serve, Layer.inner]
  rfl

def AsksOnly {Q : Type} {R : Q → Type} {γ : Type} (o : Q → Prop) : Prog Q R γ → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, AsksOnly o (k b)
  | .ask x k => o x ∧ ∀ r, AsksOnly o (k r)
def innerKept {I' Q' α' I'' Q'' α'' Z₀ : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}
    (L' : Layer I' R' α' I'' R'' α'') (q : (y : Q') → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (R' y)) :
    (y : Q' ⊕ Z₀) → Prog (Q'' ⊕ Z₀ ⊕ L'.Z) (Two R'' (Two V₀ L'.V)) (Two R' V₀ y)
  | .inl y => right (V₀ := V₀) (q y)
  | .inr z => Prog.ask (Sum.inr (Sum.inl z)) Prog.ret
theorem serve_keep {Q' Q'' α' I' I'' α'' Z₀ σ γ : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}
    (L' : Layer I' R' α' I'' R'' α'') (s' : L'.σ) (o : Q' → Prop) (q : (y : Q') → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (R' y))
    (h' : ∀ y, o y → L'.host y s' = (fun r => (r, s')) <$> q y) (sv : σ) (P : Prog (Q' ⊕ Z₀) (Two R' V₀) γ)
    (hP : AsksOnly (Sum.elim o fun _ => True) P) :
    ((fun r => (r, sv)) <$> P).serve (L'.inner V₀) s' = (fun r => ((r, sv), s')) <$> P.via (innerKept (V₀ := V₀) L' q) := by
  induction P with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hP b))
  | ask y k ih =>
    rcases y with y | z
    · show Prog.serve _ (Prog.ask (Sum.inl y) fun a => _) s' = _
      simp only [Prog.serve, Layer.inner, Prog.via, innerKept]
      rw [h' y hP.1, right_map, Law.map_bind, Law.map_eq, Law.bind_assoc]
      refine congrArg _ (funext fun r => ?_)
      have := ih r (hP.2 r)
      simp only [Law.map_eq] at this
      exact this
    · show Prog.serve _ (Prog.ask (Sum.inr z) fun a => _) s' = _
      simp only [Prog.serve, Layer.inner, Prog.via, innerKept]
      show Prog.ask _ _ = Prog.ask _ _
      refine congrArg _ (funext fun r => ?_)
      have := ih r (hP.2 r)
      simp only [Law.map_eq] at this
      exact this
theorem comp_host_prog {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (x : Q) (s : L.σ) (s' : L'.σ)
    (P : Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (o : Q' → Prop) (q : (y : Q') → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (R' y))
    (h : L.host x s = (fun r => (r, s)) <$> P) (hP : AsksOnly (Sum.elim o fun _ => True) P)
    (h' : ∀ y, o y → L'.host y s' = (fun r => (r, s')) <$> q y) :
    (L.comp L').host x (s, s') = (fun r => (r, s, s')) <$> P.via (innerKept (V₀ := L.V) L' q) := by
  simp only [Layer.comp, Law.nest, h]
  rw [serve_keep L' s' o q h' s P hP]
  simp only [Law.map_eq, Law.bind_assoc]
  rfl

variable {G : Setup} {α β : Type}
theorem core_ora (last : α → State G → X Bool) (z : Ora) (w : GameState G) :
    (core last).host (.inl (StepCall.move (.online (.ora z)))) w = Prog.ask (Sum.inr z) fun v => Prog.ret (v, w) := rfl
theorem vault_ora (z : Ora) :
    (vault (G := G) false (Party G → Bytes) α).host (Vault.ora z) () =
      Prog.ask (Sum.inl (Sum.inl (StepCall.move (.online (.ora z))))) fun v => Prog.ret (v, ()) := rfl
theorem wire_ora (k : Kit G) (z : Ora) (ws : Wires G) :
    (wire k α).host (.ora z) ws = Prog.ask (Sum.inl (Vault.ora z)) fun v => Prog.ret (v, ws) := rfl
theorem gate_ora (k : Kit G) (out : β → D G (Bool × Win)) (z : Ora) (d : Hosts G) :
    (approvalLayer k out).host (.inr (.ora z)) d = Prog.ask (Sum.inl (ByteMove.ora z)) fun v => Prog.ret (v, d) := rfl
theorem relay_ora (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (z : Ora) (s : St G) :
    (relayPlain k N fin).layer.host (.ora z) s = Prog.ask (Sum.inl (Sum.inr (ByteMove.ora z))) fun v => Prog.ret (v, s) := rfl

theorem above_ora (k : Kit G) (last : α → State G → X Bool) (z : Ora) (ws : Wires G) (w : GameState G) :
    (above k last).host (.ora z) (ws, (), w) = Prog.ask (Sum.inr (Sum.inr (Sum.inr z))) fun v => Prog.ret (v, ws, (), w) := by
  have e1 := comp_host_fwd (wire k α) ((vault false (Party G → Bytes) α).comp (core last)) (.ora z) (Vault.ora z) id ws ((), w)
    (wire_ora k z ws)
  have e2 := comp_host_fwd (vault false (Party G → Bytes) α) (core last) (Vault.ora z) (Sum.inl (StepCall.move (.online (.ora z)))) id () w
    (vault_ora (G := G) (α := α) z)
  refine e1.trans ?_
  rw [e2, core_ora]
  rfl
theorem onBytesFed_ora (k : Kit G) (last : LayerOutput G β → State G → X Bool) (z : Ora) (ws : Wires G)
    (w : GameState G) (s' : ((safeFed k).comp (kemGame k)).σ) :
    (onBytesFed k last).host (.ora z) ((ws, (), w), s') =
      Prog.ask (Sum.inr (Sum.inl (Sum.inr (Sum.inr z)))) fun v => Prog.ret (v, (ws, (), w), s') :=
  comp_host_side (above k last) ((safeFed k).comp (kemGame k)) (.ora z) (Sum.inr (Sum.inr z)) id (ws, (), w) s'
    (above_ora k last z ws w)
theorem gateOn_ora (k : Kit G) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool)
    (z : Ora) (d : Hosts G) (ws : Wires G) (w : GameState G) (s' : ((safeFed k).comp (kemGame k)).σ) :
    ((approvalLayer k out).comp (onBytesFed k last)).host (.inr (.ora z)) (d, (ws, (), w), s') =
      Prog.ask (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr z))))) fun v => Prog.ret (v, d, (ws, (), w), s') := by
  refine (comp_host_fwd (approvalLayer k out) (onBytesFed k last) (.inr (.ora z)) (ByteMove.ora z) id d ((ws, (), w), s')
    (gate_ora k out z d)).trans ?_
  rw [onBytesFed_ora]
  rfl
theorem besideOn_ora (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (z : Ora) (s : St G) (d : Hosts G) (ws : Wires G)
    (w : GameState G) (s' : ((safeFed k).comp (kemGame k)).σ) :
    (besideOn k (relayPlain k N fin) out last).host (.ora z) (s, d, (ws, (), w), s') =
      Prog.ask (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr z)))))) fun v => Prog.ret (v, s, d, (ws, (), w), s') := by
  refine (comp_host_fwd (relayPlain k N fin).layer ((approvalLayer k out).comp (onBytesFed k last)) (.ora z) (Sum.inr (ByteMove.ora z))
    id s (d, (ws, (), w), s') (relay_ora k N fin z s)).trans ?_
  rw [gateOn_ora]
  rfl
theorem besideProg_ora (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (z : Ora) (u : Fin 3 → Sixty)
    (t : (beside k (relayPlain k N fin) out last).σ) :
    (besideProg k (relayPlain k N fin) out last).step (.ora z) u t = Prog.ask (Sum.inl z : Point) fun v => Prog.ret (v, t) := by
  obtain ⟨s, d, ⟨ws, ⟨⟩, w⟩, sf, rg⟩ := t
  show (fun r => (r.1, feedOut k _ out last r.2)) <$> (Hop.raise ((besideOn k (relayPlain k N fin) out last).host (.ora z)
    (s, d, (ws, (), w), (sf, List.ofFn u), rg))).via (toPoint k _ out last) = _
  erw [besideOn_ora k N fin out last z s d ws w ((sf, List.ofFn u), rg)]
  rfl
end Refine.MoulinMajorityFull
