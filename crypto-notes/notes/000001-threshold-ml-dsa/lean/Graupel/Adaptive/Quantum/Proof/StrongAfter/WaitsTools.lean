import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # Two layers in three stages, for any verdict -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Stage
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Adaptive.After.Steady (Early before cacheOf)
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Falls.Wide (Setting Memory Dealt Table')
open Graupel.Falls.Wide.Steady (Cache Extra serve)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {Q Q' Z Z' X X' σ σ' α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator}
  (S : Source) (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
section
variable (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
/-- The last stage, for the handle and the loaded value h. -/
abbrev lastly (code : X → Setting E → Dealt → Wide.Code (Two R V) E σ) (extra : X → Setting E → Extra (Two R V) E σ) (s₀ : σ) (ok : σ → Prop)
    (h : Digest × X) := Adaptive.Strong.ended (named F h.1) n N fin
  (Wide.Steady.vault (named F h.1) n N true ν up (code h.2) (extra h.2) s₀ ok) id up ok
variable (code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ) (extra₀ : Setting E → Extra (Two R V) E σ)
  (code : X → Setting E → Dealt → Wide.Code (Two R V) E σ) (extra : X → Setting E → Extra (Two R V) E σ) (s₀ : σ) (ok : σ → Prop)
  (load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ × Cache))
/-- The layer with this verdict, written in three stages. -/
def inStages : Layer (Public engine) (Asked S E) α Unit R Bool :=
    staged (σ := (Digest × X) × Dealt × Memory E × σ × Cache) (τ := Dealt × Memory E × σ) ν
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (lastly F n N fin ν up code extra s₀ ok s.1).host x s.2)
      (fun o s => (lastly F n N fin ν up code extra s₀ ok s.1).last o s.2) false
      (fun _ => (fun y => (blank y.1, y.2)) <$> (Wide.vault F n N true ν up code₀ s₀ ok).first ())
      (fun x s => let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
        (fun r => (r.1, s.1, r.2)) <$> before P (code₀ P s.1) (extra₀ P) x s.2)
      (fun c s => (fun y => (y.1, (put s.1.1 y, s.1.2), s.2)) <$> sample (S.draw c (Tamper.above s.1.1)))
      fun d s => let K := picked d s.2.1.book.marked
        (fun r => (d.passes s.1.1, (handle F n N d (d.table (.above s.1.1.table)), r.1), (d.low s.1.1, s.1.2 + d.shares),
          { s.2.1 with keys := K }, r.2)) <$> load K s.2.2
theorem worth_eq (M : Fix Unit R Bool) (g : (z : Z) → V z) (B) :
    (M.under (ended S F n N fin (Steady.vault S F n N true ν up code₀ extra₀ code extra s₀ ok load) id up ok) g).worth B =
      (M.under (inStages S F n N fin ν up code₀ extra₀ code extra s₀ ok load) g).worth B :=
  congrArg (fun l => (M.under (Release.relast (Steady.vault S F n N true ν up code₀ extra₀ code extra s₀ ok load) l) g).worth B)
    (show _ = (inStages S F n N fin ν up code₀ extra₀ code extra s₀ ok load).last from
      funext₂ fun _ s => by rcases s with _ | ⟨_ | _, _⟩ <;> rfl)
end
variable {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)}
section
variable {code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ}
  {extra₀ : Setting E → Extra (Two R V) E σ} {code : X → Setting E → Dealt → Wide.Code (Two R V) E σ} {extra : X → Setting E → Extra (Two R V) E σ}
  {s₀ : σ} {ok : σ → Prop} {load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ × Cache)}
  {code₀' : Setting E → Dealt → Wide.Code (Two R' V') E σ'} {extra₀' : Setting E → Extra (Two R' V') E σ'}
  {code' : X' → Setting E → Dealt → Wide.Code (Two R' V') E σ'} {extra' : X' → Setting E → Extra (Two R' V') E σ'} {s₀' : σ'}
  {ok' : σ' → Prop} {load' : Picked → σ' → Prog (Q' ⊕ Z') (Two R' V') (X' × σ' × Cache)}
theorem rest_lastly (M : Fix Unit R Bool) (g : (z : Z) → V z) (h : Digest × X) (p) (s : Dealt × Memory E × σ × Cache) (t) :
    rest (σ := (Digest × X) × Dealt × Memory E × σ × Cache) (beside g M.host) M.fin
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (lastly F n N fin ν up code extra s₀ ok s.1).host x s.2)
      (fun o s => (lastly F n N fin ν up code extra s₀ ok s.1).last o s.2) p (h, s) t =
      val (M.under (lastly F n N fin ν up code extra s₀ ok h) g).host (M.under (lastly F n N fin ν up code extra s₀ ok h) g).fin p (s, t) :=
  rest_kept (σ := Dealt × Memory E × σ × Cache) _ _ (fun h => (lastly F n N fin ν up code extra s₀ ok h).host)
    (fun h => (lastly F n N fin ν up code extra s₀ ok h).last) h p s t
attribute [local irreducible] Tamper.Change.passes in
/-- The layers follow each other before the change, and after the two loads their last stages are in order. -/
theorem vault_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (early : ∀ P κ, Early (code₀ P κ) (extra₀ P) (simJudge (beside g M.host) (beside g' M'.host)) (code₀' P κ) (extra₀' P) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (load (picked d C) s) (load' (picked d C) s') fun a a' w => ∀ h κ p,
        let L := M.under (lastly F n N fin ν up code extra s₀ ok (h, a.1)) g
        let L' := M'.under (lastly F n N fin ν' up' code' extra' s₀' ok' (h, a'.1)) g'
        val L.host L.fin p ((κ, fresh C (picked d C), a.2), w.1) ≤ val L'.host L'.fin p ((κ, fresh C (picked d C), a'.2), w.2)) (B) :
    (M.under (ended S F n N fin (Steady.vault S F n N true ν up code₀ extra₀ code extra s₀ ok load) id up ok) g).worth B ≤
      (M'.under (ended S F n N fin (Steady.vault S F n N true ν' up' code₀' extra₀' code' extra' s₀' ok' load') id up' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := inStages S F n N fin ν up code₀ extra₀ code extra s₀ ok load
  let L' := inStages S F n N fin ν' up' code₀' extra₀' code' extra' s₀' ok' load'
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, .inl (false, κ, fresh ∅, s₀)) ∧ b.2 = .inl (false, κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w := by
    have s := Judge.Still.start (j := j) (T := fun _ => Rel ∅ s₀ s₀') (fun _ _ _ _ r => r) ups 0 (t₀, t₀') start
    refine j.map (j.map (j.bind s (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, s₀) ∧ b.2 = (κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, s₀) ∧ b.2 = (κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
    all_goals rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
  refine (worth_eq ..).trans_le (le_of_le_of_eq ?_ (worth_eq ..).symm)
  refine (Up.first_under M L g _).trans_le (le_of_le_of_eq ?_ (Up.first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, r⟩
  refine staged_val M g M' g' (fun _ a b w => ∃ κ C s s', #C < n ∧ a = (κ, fresh C, s) ∧ b = (κ, fresh C, s') ∧ Rel C s s' w) zero
    ?_ ?_ ?_ _ _ _ _ _ _ ⟨κ, ∅, _, _, n1, rfl, rfl, r⟩
  · rintro _ x _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    refine j.map ((early _ κ).serve ⟨F, n, N, .above κ.1.table⟩ (k := 0) x few r) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨u, C', few, rfl, rfl, r⟩
    exact ⟨u, κ, C', _, _, few, rfl, rfl, r⟩
  · rintro c _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    exact j.draw _ fun y _ => j.ret ⟨rfl, _, C, s, s', few, rfl, rfl, r⟩
  · rintro d _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    refine j.map (loads C d s s' w few r) fun a a' w l u => ⟨u, fun p => ?_⟩
    let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
    exact (rest_lastly F n N fin M g (h, a.1) p (κ', fresh C (picked d C), a.2) w.1).trans_le ((l h κ' p).trans_eq
      (rest_lastly F n N fin M' g' (h, a'.1) p (κ', fresh C (picked d C), a'.2) w.2).symm)
end
/-- A code that reads the table T first runs as the code on the table that T covers. -/
theorem under_ahead {code : Setting E → Dealt → Wide.Code (Two R V) E σ} {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
    (M : Fix Unit R Bool) (T : Tab V) (e : ∀ z, (up z).via (Falls.ahead T) = up z) (g : (z : Z) → V z) (p s) :
    let L := M.under (Adaptive.Strong.ended F n N fin (Wide.Steady.vault F n N true ν up (fun P κ => (code P κ).via (Falls.ahead T))
      (fun P => (extra P).via (Falls.ahead T)) s₀ ok) id up ok) g
    let L' := M.under (Adaptive.Strong.ended F n N fin (Wide.Steady.vault F n N true ν up code extra s₀ ok) id up ok) (cover T g)
    val L.host L.fin p s = val L'.host L'.fin p s := by
  intro L L'
  have a (x) (s : (Dealt × Memory E × σ × Cache) × M.σ) : L.host x s = L'.host x s := by
    let P : Setting E := ⟨F, n, N, .above s.1.1.1.table⟩
    show PMF.map _ (lawWith (beside g M.host) (_ <$> serve P ((code P s.1.1).via (Falls.ahead T)) ((extra P).via (Falls.ahead T)) x s.1.2) _) =
      PMF.map _ (lawWith (beside (cover T g) M.host) (_ <$> serve P (code P s.1.1) (extra P) x s.1.2) _)
    rw [← Wide.Steady.serve_via]
    refine congrArg _ ((lawWith_map ..).trans ((congrArg _ (lawWith_ahead ..)).trans (Eq.symm ?_)))
    exact lawWith_map ..
  have b (o) (s : (Dealt × Memory E × σ × Cache) × M.σ) : L.fin o s = L'.fin o s := by
    have u (p : Prog Top (Sign.Top.Ans engine) Bool) : p.via up = (p.via up).via (Falls.ahead T) := by rw [Common.via_via, funext e]
    show avg (lawWith (beside g M.host) (_ <$> Prog.via up _) _) _ = avg (lawWith (beside (cover T g) M.host) (_ <$> Prog.via up _) _) _
    rw [lawWith_map, lawWith_map, ← lawWith_ahead, ← u]; rfl
  exact congrArg₂ (val · · p s) (funext₂ a) (funext₂ b)
section
variable {up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)} {code : Setting E → Dealt → Wide.Code (Two R Table'.Ans) E σ}
  {extra : Setting E → Extra (Two R Table'.Ans) E σ} {s₀ : σ} {ok : σ → Prop} {enter : Gate.Values → σ → Prog (Q ⊕ Table') (Two R Table'.Ans) σ}
  {up' : (z : Top) → Prog (Q' ⊕ Table') (Two R' Table'.Ans) (z.Ans engine)} {code' : Setting E → Dealt → Wide.Code (Two R' Table'.Ans) E σ'}
  {extra' : Setting E → Extra (Two R' Table'.Ans) E σ'} {s₀' : σ'} {ok' : σ' → Prop}
  {enter' : Gate.Values → σ' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) σ'}
/-- Two layers that load pads and values. After the change the layers with no change run on the covered tables. -/
theorem loaded_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g g' : (z : Table') → z.Ans) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop) (plain : ∀ W z, (up z).via (ahead (written W)) = up z)
    (plain' : ∀ W z, (up' z).via (ahead (written W)) = up' z)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (early : ∀ P κ, Early (code P κ) (extra P) (simJudge (beside g M.host) (beside g' M'.host)) (code' P κ) (extra' P) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → let K := picked d C
      (simJudge (beside g M.host) (beside g' M'.host)).J w (enter (valuesOf g K) s) (enter' (valuesOf g' K) s') fun a a' w => ∀ h κ p,
        let L := M.under (Adaptive.Strong.ended (named F h) n N fin
          (Wide.Steady.vault (named F h) n N true Table'.law up code extra s₀ ok) id up ok) (covered g K)
        let L' := M'.under (Adaptive.Strong.ended (named F h) n N fin
          (Wide.Steady.vault (named F h) n N true Table'.law up' code' extra' s₀' ok') id up' ok') (covered g' K)
        val L.host L.fin p ((κ, fresh C K, a, cacheOf g K), w.1) ≤ val L'.host L'.fin p ((κ, fresh C K, a', cacheOf g' K), w.2)) (B) :
    (M.under (ended S F n N fin (Steady.loaded S F n N true up code extra s₀ ok enter) id up ok) g).worth B ≤
      (M'.under (ended S F n N fin (Steady.loaded S F n N true up' code' extra' s₀' ok' enter') id up' ok') g').worth B := by
  refine vault_le S F n N fin M M' g g' e e' n1 zero Rel ups early start (fun C d s s' w few r G G' l => ?_) B
  refine (congrArg (avg · G) (Steady.law_load ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (Steady.law_load ..)).symm)
  rw [avg_map, avg_map]
  refine loads C d s s' w few r _ _ fun a b u => l _ _ fun h κ p => ?_
  exact (under_ahead _ n N fin M _ (plain _) g p _).trans_le ((u h κ p).trans_eq (under_ahead _ n N fin M' _ (plain' _) g' p _).symm)
end
end Graupel.Adaptive.After.Strong.Stage
