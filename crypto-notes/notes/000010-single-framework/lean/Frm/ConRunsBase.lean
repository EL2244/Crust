import Frm.ConRevGen
import Frm.ConStep
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical
variable {α β γ σ Q A Pt HX HY : Type}

/-- For each member of the list in turn, run f and keep its result. -/
noncomputable def gather (f : Pt → Prog Q A β) (b : β) : List Pt → Prog Q A (Pt → β)
  | [] => .ret fun _ => b
  | j :: l => (f j).bind fun x => (gather f b l).map fun g => put g j x

def Sure (d : Dist α) (R : α → Prop) : Prop := ∀ g : α → Rat, (∀ r, R r → g r = 1) → d.E g = 1
theorem Sure.of {d : Dist α} {R : α → Prop} (m : d.mass = 1) (h : ∀ r, d.Supp r → R r) : Sure d R :=
  fun g hg => (E_congr_supp fun r s => hg r (h r s)).trans m
theorem Sure.mono {d : Dist α} {R R' : α → Prop} (h : Sure d R) (e : ∀ r, R r → R' r) : Sure d R' :=
  fun g hg => h g fun r c => hg r (e r c)
theorem Sure.via {d : Dist α} {e : Dist β} {R : β → Prop} {R' : α → Prop} (φ : β → α) (h : ∀ g, d.E g = e.E fun r => g (φ r))
    (s : Sure e R) (c : ∀ r, R r → R' (φ r)) : Sure d R' := fun g hg => (h g).trans (s _ fun r x => hg _ (c r x))
theorem Sure.at {d : Dist α} {R : α → Prop} (a : α) (h : ∀ g, d.E g = g a) (c : R a) : Sure d R := fun g hg => (h g).trans (hg a c)
variable {st : Step σ Q A} {s : σ}
theorem Sure.ret {x : α} {R : α × σ → Prop} (h : R (x, s)) : Sure ((Prog.ret x).run st s) R := .at _ (E_ret _ _ _) h
theorem Sure.bind {T : Prog Q A α} {f : α → Prog Q A β} {R : α × σ → Prop} {R' : β × σ → Prop} (h : Sure (T.run st s) R)
    (hf : ∀ r, R r → Sure ((f r.1).run st r.2) R') : Sure ((T.bind f).run st s) R' :=
  fun g hg => (E_run_bind _ _ _ _ _).trans (h _ fun r c => hf r c g hg)
theorem Sure.map {T : Prog Q A α} {f : α → β} {R' : β × σ → Prop} (h : Sure (T.run st s) fun r => R' (f r.1, r.2)) :
    Sure ((T.map f).run st s) R' := h.bind fun _ c => .ret c
theorem Sure.ask {q : Q} {k : A → Prog Q A β} {R : A × σ → Prop} {R' : β × σ → Prop} (h : Sure (st s q) R)
    (hf : ∀ r, R r → Sure ((k r.1).run st r.2) R') : Sure ((Prog.ask q k).run st s) R' :=
  fun g hg => (E_ask _ _ _ _ _).trans (h _ fun r c => hf r c g hg)
theorem Sure.ask1 {q : Q} {k : A → Prog Q A β} {R' : β × σ → Prop} (a : A) (s' : σ) (h : ∀ g, (st s q).E g = g (a, s'))
    (hf : Sure ((k a).run st s') R') : Sure ((Prog.ask q k).run st s) R' :=
  Sure.ask (R := (· = (a, s'))) (.at _ h rfl) fun _ c => c ▸ hf
theorem Sure.coin {d : Dist γ} {k : γ → Prog Q A β} {R' : β × σ → Prop} (h : d.mass = 1)
    (hf : ∀ x, Sure ((k x).run st s) R') : Sure ((Prog.coin d k).run st s) R' :=
  fun g hg => (E_coin _ _ _ _ _).trans ((E_congr _ fun x => hf x g hg).trans h)

theorem Sure.gather (f : Pt → Prog Q A β) (b : β) (I : σ → Prop) (Pre : Pt → σ → Prop) (Post : Pt → β → σ → Prop) (l : List Pt)
    (hl : l.Nodup) (hf : ∀ j ∈ l, ∀ s, I s → Pre j s → Sure ((f j).run st s) fun r => I r.2 ∧ Post j r.1 r.2 ∧
      ∀ i, i ≠ j → (Pre i s → Pre i r.2) ∧ ∀ y, Post i y s → Post i y r.2) (s : σ) (hI : I s) (hp : ∀ j ∈ l, Pre j s) :
    Sure ((gather f b l).run st s) fun r => I r.2 ∧ (∀ j ∈ l, Post j (r.1 j) r.2) ∧ ∀ i, i ∉ l → ∀ y, Post i y s → Post i y r.2 := by
  induction l generalizing s with
  | nil => exact .ret ⟨hI, nofun, fun _ _ _ c => c⟩
  | cons j l ih =>
    have hn := List.nodup_cons.1 hl
    refine (hf j List.mem_cons_self s hI (hp j List.mem_cons_self)).bind fun r c => .map ?_
    refine (ih hn.2 (fun i hi => hf i (List.mem_cons_of_mem _ hi)) r.2 c.1 fun i hi =>
      (c.2.2 i fun e => hn.1 (e ▸ hi)).1 (hp i (List.mem_cons_of_mem _ hi))).mono fun u d => ⟨d.1, fun i hi => ?_, fun i hi y e => ?_⟩
    · by_cases e : i = j
      · subst e; show Post i (put u.1 i r.1 i) _; rw [put_self]; exact d.2.2 i hn.1 _ c.2.1
      · show Post i (put u.1 j r.1 i) _; rw [put_ne _ _ e]; exact d.2.1 i ((List.mem_cons.1 hi).resolve_left e)
    · exact d.2.2 i (fun x => hi (List.mem_cons_of_mem _ x)) y ((c.2.2 i fun x => hi (x ▸ List.mem_cons_self)).2 y e)

def Agrees (h : HX → HY) (τ : Table HX HY) : Prop := ∀ x y, look τ x = some y → h x = y
def Sub (τ τ' : Table HX HY) : Prop := ∀ h, Agrees h τ' → Agrees h τ
def _root_.Frm.HP.det (h : HX → HY) : HP HX HY α → α
  | .ret a => a
  | .ask x k => (k (h x)).det h
theorem sure_lazy {uY : List HY} (hY : uY ≠ []) (τ : Table HX HY) (x : HX) :
    Sure (lazy uY τ x) fun r => Sub τ r.2 ∧ ∀ h, Agrees h r.2 → h x = r.1 := by
  refine .of ?_ fun r c => ⟨fun h a z y e => a z y ((lazy_keep c).2 z y e), fun h a => a _ _ (lazy_keep c).1⟩
  unfold lazy; split
  · exact mass_pure _
  · exact (Unif.map_mass _ _).trans (mass_unif hY)
theorem sure_hp {uY : List HY} (hY : uY ≠ []) (p : HP HX HY α) (τ : Table HX HY) :
    Sure (p.prog.run (lazy uY) τ) fun r => Sub τ r.2 ∧ ∀ h, Agrees h r.2 → p.det h = r.1 := by
  induction p generalizing τ with
  | ret a => exact .ret ⟨fun _ c => c, fun _ _ => rfl⟩
  | ask x k ih =>
    refine .ask (sure_lazy hY τ x) fun r c => (ih r.1 r.2).mono fun u d => ⟨fun h a => c.1 h (d.1 h a), fun h a => ?_⟩
    show (k (h x)).det h = _
    rw [c.2 h (d.1 h a)]; exact d.2 h a
theorem agrees_some (τ : Table HX HY) (y0 : HY) : Agrees (fun x => (look τ x).getD y0) τ := fun x y e => by simp [e]
theorem Sure.out {T : Prog Q A Bool} {S : Sys Q A} (h : Sure S.init fun s => Sure (T.run S.step s) fun r => r.1 = true) :
    (T.out S).Pr id = 1 :=
  (E_out T S _).trans (h _ fun s c => c _ fun r e => by rw [e]; rfl)

end Frm.Con
