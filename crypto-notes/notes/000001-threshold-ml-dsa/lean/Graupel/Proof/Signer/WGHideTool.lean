import Graupel.Proof.Gauss.Key.NameTool
import Graupel.Proof.Layer.Box.Spec
open Common.Hop Graupel.Proof.Hops.Keygen
noncomputable section
namespace Graupel.Proof.Signer.W.Up.Hide
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops Graupel.Proof.Hops.Keygen
variable {Q Z Z₁ Z' E H W α β γ σ τ Y : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  {VW : W → Type}

abbrev With (V : Z → Type) (E Y : Type) := Prog (Z ⊕ E) (Two V fun _ : E => Y)
def left {V₂ : Z' → Type} (p : Prog Z V β) : Prog (Z ⊕ Z') (Two V V₂) β := p.via fun z => call (Sum.inl z)
def route (a : (z : Z) → Prog Z' V' (V z)) (r : E → Prog Z' V' Y) :
    (y : Z ⊕ E) → Prog Z' V' (Two V (fun _ : E => Y) y)
  | .inl z => a z
  | .inr e => r e
theorem via_self (p : Prog Z V β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem left_route (a : (z : Z) → Prog Z' V' (V z)) (r : E → Prog Z' V' Y) (p : Prog Z V β) :
    (left p : With V E Y β).via (route a r) = p.via a :=
  (Keygen.via_via ..).trans (congrArg (Prog.via · p) (funext fun z => Keygen.via_call (route a r) (.inl z)))

def Once (hd : E → H) : With V E Y β → (H → Prop) → (β → (H → Prop) → Prop) → Prop
  | .ret b, U, P => P b U
  | .draw _ k, U, P => ∀ b, Once hd (k b) U P
  | .ask (.inl _) k, U, P => ∀ b, Once hd (k b) U P
  | .ask (.inr e) k, U, P => ¬ U (hd e) ∧ ∀ b, Once hd (k b) (fun h => U h ∨ h = hd e) P
variable {hd : E → H}
theorem once_bind {p : With V E Y β} {f : β → With V E Y γ} {U} {P : β → (H → Prop) → Prop} {P' : γ → (H → Prop) → Prop}
    (h : Once hd p U P) (h' : ∀ b U', P b U' → Once hd (f b) U' P') : Once hd (p >>= f) U P' := by
  induction p generalizing U with
  | ret a => exact h' a U h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with z | e
    · exact fun b => ih b (h b)
    · exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem once_map {p : With V E Y β} {f : β → γ} {U} {P : β → (H → Prop) → Prop} {P' : γ → (H → Prop) → Prop}
    (h : Once hd p U P) (h' : ∀ b U', P b U' → P' (f b) U') : Once hd (f <$> p) U P' := once_bind h h'
theorem once_left {p : Prog Z V β} {P : β → Prop} (h : Leaves P p) (U) :
    Once hd (left p : With V E Y β) U fun b U' => P b ∧ U' = U := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)

theorem on_route (tl : Tools) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z')
    (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z) (s : σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : Unit → Prog Q R α) :
    (Game.on ν' (pure ((), s)) (fun x s => (h x s).via fun z => m z <$> call (e z))
      fun a s => (l a s).via fun z => m z <$> call (e z)).chance A = (Game.on ν (pure ((), s)) h l).chance A :=
  on_via (fun z => m z <$> call (e z)) (fun p => tl.tables.1 _ _ _ _ _ ν ν' e m p inj law) (pure ((), s)) h l A
theorem on_begin (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (A : Unit → Prog Q R α) : (Game.on ν (begin (pure ()) fun _ : Unit => s) h l).chance A =
      (Game.on ν (pure ((), s)) h l).chance A := by
  rw [chance_on, chance_on]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.pure_bind () _)

section
variable (νW : (w : W) → PMF (VW w)) (cell : E → W) (post : (e : E) → VW (cell e) → Prog Z V Y)
def reading : (y : Z ⊕ E) → Prog (W ⊕ Z) (Two VW V) (Two V (fun _ : E => Y) y) :=
  route (fun z => call (Sum.inr z)) fun e => .ask (.inl (cell e)) fun n => second (post e n)
def listing (fresh : Bool) (w : W) (l : List W) : Prog W VW (VW w × List W) :=
  (·, w :: l) <$> if fresh then sample (νW w) else call w
theorem leaves_side (fresh : Bool) (p : Prog Z V β) (t : List W) :
    Leaves (·.2 = t) ((second p : Prog (W ⊕ Z) (Two VW V) β).serve (under V (listing νW fresh)) t) := by
  rw [second, Keygen.serve_via, Keygen.serve_still (e := fun z => call (Sum.inl z)) fun _ => rfl]
  exact leaves_map _ fun _ => rfl
theorem once_list (hc : ∀ e e', cell e = cell e' → hd e = hd e') (fresh : Bool) {p : With V E Y β} {U}
    {P : β → (H → Prop) → Prop} (o : Once hd p U P) (t : List W) (n : t.Nodup) (u : ∀ e, cell e ∈ t → U (hd e)) :
    Leaves (fun r => ∃ U', P r.1 U' ∧ r.2.Nodup ∧ ∀ e, cell e ∈ r.2 → U' (hd e))
      ((p.via (reading cell post)).serve (under V (listing νW fresh)) t) := by
  induction p generalizing U t with
  | ret a => exact ⟨U, o, n, u⟩
  | draw q k ih => exact fun b => ih b (o b) t n u
  | ask y k ih =>
    rcases y with z | e
    · exact fun b => ih b (o b) t n u
    · refine leaves_bind (P := fun r : VW (cell e) × List W => r.2 = cell e :: t)
        (leaves_via _ (leaves_map _ fun _ => rfl)) fun r hr => ?_
      refine (serve_bind' _ (second (post e r.1)) _ r.2).symm ▸ leaves_bind (leaves_side νW fresh _ _) fun y hy => ?_
      refine ih y.1 (o.2 _) y.2 ?_ fun e' k => ?_
      · rw [hy, hr]; exact List.nodup_cons.2 ⟨fun k => o.1 (u e k), n⟩
      · rw [hy, hr] at k
        exact (List.mem_cons.1 k).elim (fun k => .inr (hc _ _ k)) fun k => .inl (u e' k)
def given (fresh : Bool) : (y : W ⊕ Z) → Prog (Z ⊕ W) (Two V VW) (Two VW V y)
  | .inl w => second (if fresh then sample (νW w) else call w)
  | .inr z => call (Sum.inl z)
theorem given_fst (fresh : Bool) (p : Prog (W ⊕ Z) (Two VW V) β) (t : List W) :
    Prod.fst <$> p.serve (under V (listing νW fresh)) t = p.via (given νW fresh) := by
  refine serve_fst (fun y t => ?_) p t
  rcases y with w | z
  · cases fresh <;> rfl
  · rfl
theorem given_side (fresh : Bool) (p : Prog Z V β) :
    (second p : Prog (W ⊕ Z) (Two VW V) β).via (given νW fresh) = left p := Keygen.via_via ..
variable {νW cell post}
theorem once_fresh (tl : Tools) (ν : (z : Z) → PMF (V z)) (hc : ∀ e e', cell e = cell e' → hd e = hd e') (s₀ : σ)
    (host : (x : Q) → σ → With V E Y (R x × σ)) (last : α → σ → Prog Z V Bool) (Inv : σ → Prop) (Used : σ → H → Prop)
    (init : Inv s₀) (step : ∀ x s, Inv s → Once hd (host x s) (Used s) fun r U => Inv r.2 ∧ ∀ h, U h → Used r.2 h)
    (A : Unit → Prog Q R α) :
    (Game.on (laws ν νW) (pure ((), s₀)) (fun x s => (host x s).via (route (fun z => call (Sum.inl z))
      fun e => .ask (.inr (cell e)) fun n => left (post e n))) fun a s => left (last a s)).chance A =
    (Game.on ν (pure ((), s₀)) (fun x s => (host x s).via (route call fun e => .draw (νW (cell e)) (post e))) last).chance A := by
  have box (fresh : Bool) : (once νW fresh).chance ((atop ν (pure ()) (fun _ : Unit => s₀)
      (fun x s => (host x s).via (reading cell post)) fun a s => second (last a s)).run A) =
      (Game.on (laws ν νW) (pure ((), s₀)) (fun x s => ((host x s).via (reading cell post)).via (given νW fresh))
        fun a s => left (last a s)).chance A := by
    rw [← on_begin]
    refine box_atop (H := listing νW fresh) (fun s t => Inv s ∧ t.Nodup ∧ ∀ e, cell e ∈ t → Used s (hd e)) _ _
      (fun _ => ⟨init, .nil, fun _ k => nomatch k⟩) (fun x s t j => ⟨given_fst .., ?_⟩)
      (fun a s t j => ⟨(given_fst ..).trans (given_side ..), ?_⟩) A
    · exact leaves_mono (once_list νW cell post hc fresh (step x s j.1) t j.2.1 j.2.2)
        fun r ⟨U, a, b, c⟩ => ⟨a.1, b, fun e k => a.2 _ (c e k)⟩
    · exact leaves_mono (leaves_side νW fresh _ t) fun r k => k ▸ j.2.1
  have e := tl.renames.2 W VW νW ((atop ν (pure ()) (fun _ : Unit => s₀)
    (fun x s => (host x s).via (reading cell post)) fun a s => second (last a s)).run A)
  rw [box, box] at e
  rw [← on_route tl (ν := ν) (ν' := laws ν νW) Sum.inl (fun _ => id) Sum.inl_injective (fun _ => PMF.map_id _) s₀ _ last A]
  refine Eq.trans ?_ (e.trans ?_)
  · refine congrArg (fun h => (Game.on _ _ h _).chance A) (funext₂ fun x s => ?_)
    rw [Keygen.via_via]
    refine congrArg (Prog.via · _) (funext fun y => ?_)
    rcases y with z | e
    · rfl
    · exact congrArg (Prog.ask (Sum.inr (cell e))) (funext fun n => (given_side νW false _).symm)
  · refine congrArg (fun h => (Game.on _ _ h _).chance A) (funext₂ fun x s => ?_)
    rw [Keygen.via_via, Keygen.via_via]
    refine congrArg (Prog.via · _) (funext fun y => ?_)
    rcases y with z | e
    · rfl
    · exact congrArg (Prog.draw (νW (cell e))) (funext fun n => given_side νW true _)
end
end Graupel.Proof.Signer.W.Up.Hide
