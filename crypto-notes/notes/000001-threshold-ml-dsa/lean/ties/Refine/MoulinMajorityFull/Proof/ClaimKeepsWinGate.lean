import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraFn
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinLast
import Moulin.Proof.Chain.GateInst
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

section
variable {I' Q' α' Z₀ γ : Type} {R' : Q' → Type} {V₀ : Z₀ → Type}
theorem bind_congr_supp {γ δ : Type} (d : PMF γ) (f f' : γ → PMF δ) (h : ∀ b ∈ d.support, f b = f' b) :
    d.bind f = d.bind f' := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ d.support
  · rw [h b hb]
  · rw [(PMF.apply_eq_zero_iff d b).2 hb, zero_mul, zero_mul]
theorem distWith_inner_calls (M : Game I' R' α') (gU : (z : Z₀) → V₀ z) (g : (z : M.Z) → M.V z) (a : (y : Q') → R' y)
    (o : Q' → Bool) (s : M.σ) (hM : ∀ y, o y = true → fixed (ans1 g) (M.host y s) = PMF.pure (a y, s))
    (P : Prog Q' R' γ) (hP : Law.Calls (fun y => !o y) P 0) :
    lawWith (innerDist M gU g) (P.via fun y => (.ask (.inl y) .ret : Prog (Q' ⊕ Z₀) (Two R' V₀) (R' y))) s =
      (fixed a P).map (·, s) := by
  induction P with
  | ret a => simp [Prog.via, lawWith, fixed, PMF.pure_map]
  | draw d k ih =>
    simp only [Prog.via, lawWith, fixed, PMF.map_bind]
    exact bind_congr_supp _ _ _ fun b hb => ih b (hP b hb)
  | ask y k ih =>
    have hy : o y = true := by have := hP.1; cases h : o y <;> simp_all
    show (fixed (ans1 g) (M.host y s)).bind (fun r => lawWith (innerDist M gU g) ((k r.1).via _) r.2) = _
    rw [hM y hy, PMF.pure_bind]
    exact ih (a y) (by have := hP.2 (a y); simpa [hy] using this)
end

theorem onBytes_ora (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (z : Ora)
    (os : (onBytes k last).σ) :
    fixed (ans1 (gOn k last X)) ((onBytes k last).host (.ora z) os) = PMF.pure (X.ora z, os) := by
  obtain ⟨⟨ws, ⟨⟩, w⟩, sb⟩ := os
  rw [show (onBytes k last).host (.ora z) ((ws, (), w), sb) = ((above k last).comp ((safe k true).comp (kemGame k))).host (.ora z)
    ((ws, (), w), sb) from rfl]
  rw [comp_host_side (above k last) ((safe k true).comp (kemGame k)) (.ora z) (Sum.inr (Sum.inr z)) id (ws, (), w) sb
    (above_ora k last z ws w)]
  rfl

def sfPlain (k : Kit G) (sb : ((safe k true).comp (kemGame k)).σ) : (x : SecretCall G) →
    Prog (Empty ⊕ ((safe k true).comp (kemGame k)).Z) (Two Nothing ((safe k true).comp (kemGame k)).V) (SecretCall.Reply x)
  | .ask f => Prog.ask (Sum.inr (Sum.inl f)) Prog.ret
  | x => Prod.fst <$> ((safe k true).comp (kemGame k)).host x sb
theorem sfPlain_keep (k : Kit G) (sb : ((safe k true).comp (kemGame k)).σ) (x : SecretCall G) (hx : ∃ f, x = .ask f) :
    ((safe k true).comp (kemGame k)).host x sb = (fun r => (r, sb)) <$> sfPlain k sb x := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨sf, rg⟩ := sb
  exact (comp_host_side (safe k true) (kemGame k) (SecretCall.ask f) f id sf rg rfl).trans rfl
theorem onBytes_fn_prog (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (f : Fun) (ws : Wires G) (w : GameState G)
    (sb : ((safe k true).comp (kemGame k)).σ) :
    (onBytes k last).host (.fn f) ((ws, (), w), sb) = (fun r => (r, (ws, (), w), sb)) <$>
      ((callFun f).via (fun y => right (V₀ := (wire k (LayerOutput G β)).V) (vcFn last w y))).via
        (innerKept (V₀ := (above k last).V) ((safe k true).comp (kemGame k)) (sfPlain k sb)) := by
  refine comp_host_prog (above k last) ((safe k true).comp (kemGame k)) (.fn f) (ws, (), w) sb _ (fun x => ∃ f', x = .ask f')
    (sfPlain k sb) (above_fn k last f ws w) ?_ (sfPlain_keep k sb)
  refine asksOnly_via _ _ (callFun_asks0 f) fun y hy => ?_
  rcases hy with ⟨z, rfl⟩ | ⟨f', hf, rfl⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨⟨f', rfl⟩, fun _ => trivial⟩

theorem fixed_fnProg (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (f : Fun) (w : GameState G)
    (sb : ((safe k true).comp (kemGame k)).σ) :
    fixed (ans1 (gOn k last X)) (((callFun f).via (fun y => right (V₀ := (wire k (LayerOutput G β)).V) (vcFn last w y))).via
        (innerKept (V₀ := (above k last).V) ((safe k true).comp (kemGame k)) (sfPlain k sb))) = PMF.pure (X.call f) := by
  cases f with
  | hash y => rfl
  | prf key l y => rfl
  | g s y =>
    by_cases hc : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (Moulin.Engine.nth x.2.1)), le 2 x.2.2]
    · simp only [callFun, Tables.call, dif_pos hc]; rfl
    · simp only [callFun, Tables.call, dif_neg hc]; rfl
theorem onBytes_fn (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (f : Fun)
    (os : (onBytes k last).σ) :
    fixed (ans1 (gOn k last X)) ((onBytes k last).host (.fn f) os) = PMF.pure (X.call f, os) := by
  obtain ⟨⟨ws, ⟨⟩, w⟩, sb⟩ := os
  erw [onBytes_fn_prog k last f ws w sb, fixed_fmap, fixed_fnProg, PMF.pure_map]
  rfl

theorem calls_map0 {Q γ δ : Type} {R : Q → Type} {o : Q → Bool} (f : γ → δ) (p : Prog Q R γ) (h : Law.Calls o p 0) :
    Law.Calls o (f <$> p) 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have e : (o x).toNat = 0 := Nat.le_zero.1 h.1
    refine ⟨h.1, fun r => ?_⟩
    have := h.2 r
    rw [e] at this ⊢
    exact ih r this
def realAns (X : Tables) : (y : ByteMove G) → ByteMove.Reply y
  | .ora z => X.ora z
  | .fn f => X.call f
  | .committee .. | .outside .. | .start .. | .reply .. | .abort .. | .sign .. | .hedge .. | .refused .. => none
theorem onBytes_oracle (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (y : ByteMove G)
    (hy : y.isOra = true) (os : (onBytes k last).σ) :
    fixed (ans1 (gOn k last X)) ((onBytes k last).host y os) = PMF.pure (realAns X y, os) := by
  cases y with
  | ora z => exact onBytes_ora k last X z os
  | fn f => exact onBytes_fn k last X f os
  | _ => simp [ByteMove.isOra] at hy

theorem won_test (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (a : α) (t : Beside k N fin out last)
    (v : β) (hfin : fin a t.1 = pure v) (hout : Law.Calls (fun y : ByteMove G => !y.isOra) (out v t.2.1) 0) :
    (fedQ k N fin out last).won X a t ↔
      ((fixed (realAns X) ((fun r => ((v, r.1.getD (false, .shareModQ 0 0), r.2) : LayerOutput G β)) <$> out v t.2.1)).bind
        fun told => fixed (fun z => X.ora z) (last told t.state)) true = 1 := by
  rw [won_gate k N fin out last X a t v hfin]
  rw [show (approvalLayer k out).last v t.2.1 = ((fun r => ((v, r.1.getD (false, .shareModQ 0 0), r.2) : LayerOutput G β)) <$> out v t.2.1).via
    fun y => .ask (.inl y) .ret from rfl]
  erw [distWith_inner_calls (onBytes k last) (fun e => Empty.elim e) (gOn k last X) (realAns X) (fun y => y.isOra) t.2.2
    (fun y hy => onBytes_oracle k last X y hy t.2.2) _ ?_]
  · rw [PMF.map, PMF.bind_bind]
    simp only [Function.comp, PMF.pure_bind]
    rfl
  · exact calls_map0 _ _ hout
end Refine.MoulinMajorityFull
