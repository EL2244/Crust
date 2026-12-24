import Quant.Count.Base
/-! Laws for families of algorithms. -/
namespace MlDsa.Quant.Cnt
open Skel Skel.Q Skel.Dist Classical
open Problems (Sb)
variable {X Y Q A Q' A' α β τ : Type} {R : Reg X Y} {ok : A → Prop} {ok' : A' → Prop} {sm : Prop} {k m n : Nat}

theorem W.set {F : Sb → QP R Q A α} (h : W ok sm k F) (c : Key) (s : Str) : W ok sm k fun sb => F (setAt sb c s) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | meas I _ ih => exact .meas I ih
  | qry u _ ih => exact .qry u ih
  | more _ h ih => exact .more ih h
  | same a _ h ih => exact .same a ih fun _ => h _
  | read c' h ih =>
    by_cases e : c' = c
    · subst e; exact .more (h s) (Nat.le_succ _)
    · exact .read c' fun s' => by simpa only [set_set _ c c' s s' e] using ih s'
  | call a σ h _ ih =>
    exact .call a (fun s' b => σ (if a b = c then s else s') b)
      (fun s' b => ⟨(h _ b).1, by rw [(h _ b).1]; exact (h _ b).2⟩) ih
theorem W.bindP {p : α → Prop} {P : Sb → Prog Q A α} {K : Sb → α → QP R Q A β} (h : VP ok m P) (hp : ∀ sb, RetsK ok p (P sb))
    (hK : ∀ a, p a → W ok sm n (K · a)) : W ok sm (m + n) fun sb => (QP.ofProg (P sb)).bind (K sb) := by
  induction h generalizing K with
  | ret x => exact .more (hK x (hp sb0)) (by omega)
  | ask q _ ih => exact .ask q fun a ha => ih a ha (fun sb => hp sb a ha) hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb (fun sb => hp sb b hb) hK
  | more _ h ih => exact .more (ih hp hK) (by omega)
  | read c _ ih => exact .more (.read c fun s => ih s (fun _ => hp _) fun a ha => (hK a ha).set c s) (by omega)
theorem W.ofProg {P : Sb → Prog Q A α} (h : VP ok m P) : W ok sm m fun sb => (QP.ofProg (P sb) : QP R Q A α) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | more _ h ih => exact .more ih h
  | read c _ ih => exact .read c ih
theorem same_step {P P' : Prog Q A α} (h : PE P P') (K : α → QP R Q A β) :
    Same ((QP.ofProg P).bind K) ((QP.ofProg P').bind K) := by
  refine ⟨fun g v σ st s f => ?_, fun c cq n b => bud_back h.2 fun a p => bud_fore b ?_⟩
  · rw [QP.born_ofProg_bind, QP.born_ofProg_bind, Prog.E_run_bind, Prog.E_run_bind]
    exact h.1 σ st s _
  · unfold wt at p ⊢
    rw [h.1]; exact p
/-- A family of wrappers, each step of which has the meaning of a family with c q reads, and then a last program. -/
theorem W.viaFin {T : Sb → QP R Q A α} (h : W ok False n T) {c : Q → Nat} (hb : ∀ sb, (T sb).Budget c 0 m)
    {f : Sb → τ → Q → Prog Q' A' (A × τ)} (u : τ → Table X Y)
    (hf : ∀ t q, ∃ P : Sb → Prog Q' A' (A × τ), VP ok' (c q) P ∧ (∀ sb, RetsK ok' (fun r => ok r.1) (P sb)) ∧
      ((∀ sb, f sb t q = P sb) ∨ sm ∧ ∀ sb, PE (f sb t q) (P sb)))
    {fin : Sb → α × τ → QP R Q' A' β} (hfin : ∀ r, W ok' sm k (fin · r)) (t : τ) :
    W ok' sm (n + m + k) fun sb => ((T sb).via (f sb) u t).bind (fin sb) := by
  induction h generalizing m t f fin with
  | ret x => exact .more (hfin (x, t)) (by omega)
  | @ask n q g _ ih =>
    obtain ⟨P, h1, h2, h3⟩ := hf t q
    have cq : c q ≤ m := (hb sb0).1
    have a : W ok' sm (c q + (n + (m - c q) + k)) fun sb => (QP.ofProg (P sb)).bind fun r =>
        ((g sb r.1).via (f sb) u r.2).bind (fin sb) :=
      W.bindP h1 h2 fun r hr => ih r.1 hr (fun sb => (hb sb).2 r.1) hf hfin r.2
    have e : ∀ sb, ((QP.ask q (g sb)).via (f sb) u t).bind (fin sb) =
        (QP.ofProg (f sb t q)).bind fun r => ((g sb r.1).via (f sb) u r.2).bind (fin sb) := fun sb => QP.bind_assoc ..
    simp only [e]
    rcases h3 with h3 | ⟨s, h3⟩
    · simp only [h3]; exact .more a (by omega)
    · exact .same s (.more a (by omega)) fun sb => same_step (h3 sb) _
  | coin d _ ih => exact .coin d fun b x => ih b x (fun sb => hb sb b x) hf hfin t
  | meas I _ ih => exact .meas I fun o => ih o (fun sb => hb sb o) hf hfin t
  | qry v _ ih => exact .qry (v ++ u t) (ih (fun sb => (hb sb).2) hf hfin t)
  | more _ h ih => exact .more (ih hb hf hfin t) (by omega)
  | same a => exact a.elim
  | read c' _ ih =>
    refine .more (.read c' fun s => ih s (fun _ => hb _) (f := fun sb => f (setAt sb c' s)) (fun t q => ?_)
      (fun r => (hfin r).set c' s) t) (by omega)
    obtain ⟨P, h1, h2, h3⟩ := hf t q
    exact ⟨fun sb => P (setAt sb c' s), h1.set c' s, fun _ => h2 _, h3.imp (fun a _ => a _) fun a => ⟨a.1, fun _ => a.2 _⟩⟩
  | call a σ h _ ih => exact .more (.call a σ h (ih (fun sb => hb sb ()) hf hfin t)) (by omega)
theorem W.via {T : Sb → QP R Q A α} (h : W ok False n T) {c : Q → Nat} (hb : ∀ sb, (T sb).Budget c 0 m)
    {f : Sb → τ → Q → Prog Q' A' (A × τ)} (u : τ → Table X Y) (hf : ∀ t q, VP ok' (c q) (f · t q))
    (hr : ∀ sb t q, RetsK ok' (fun r => ok r.1) (f sb t q)) (g : α × τ → β) (t : τ) :
    W ok' False (n + m) fun sb => ((T sb).via (f sb) u t).map g :=
  h.viaFin hb u (fun t q => ⟨_, hf t q, fun sb => hr sb t q, .inl fun _ => rfl⟩) (k := 0) (fun r => .ret (g r)) t
end MlDsa.Quant.Cnt
