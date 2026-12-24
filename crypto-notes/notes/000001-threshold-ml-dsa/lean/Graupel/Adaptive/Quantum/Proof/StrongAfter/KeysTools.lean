import Graupel.Adaptive.Quantum.Proof.Strong.KeysTools
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # Layers in three stages with any verdict: simulations and own calls -/
noncomputable section
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (sided)
open Graupel.Adaptive.Strong (Verdict)
open scoped ENNReal
variable {Q Q' Z Z' X X' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Graupel.Evaluator}

namespace Graupel.Falls.Wide.Steady.Ended
open Graupel.Adaptive
variable (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
/-- A code that reads the table T first runs as the code on the table that T covers. -/
theorem under_ahead (M : Fix Unit R Bool) (T : Tab V) (e : ∀ z, (up z).via (Falls.ahead T) = up z) (g : (z : Z) → V z) (p s) :
    let L := M.under (closing F n N fin ν up (fun P κ => (code P κ).via (Falls.ahead T)) (fun P => (extra P).via (Falls.ahead T)) s₀ ok) g
    let L' := M.under (closing F n N fin ν up code extra s₀ ok) (cover T g)
    val L.host L.fin p s = val L'.host L'.fin p s := by
  intro L L'
  have a (x) (s : (Dealt × Memory E × σ × Cache) × M.σ) : L.host x s = L'.host x s := by
    let P : Setting E := ⟨F, n, N, .above s.1.1.1.table⟩
    show PMF.map _ (lawWith (beside g M.host) (_ <$> serve P ((code P s.1.1).via (Falls.ahead T)) ((extra P).via (Falls.ahead T)) x s.1.2) _) =
      PMF.map _ (lawWith (beside (cover T g) M.host) (_ <$> serve P (code P s.1.1) (extra P) x s.1.2) _)
    rw [← serve_via]
    refine congrArg _ ((lawWith_map ..).trans ((congrArg _ (lawWith_ahead ..)).trans (Eq.symm ?_)))
    exact lawWith_map ..
  have b (o) (s : (Dealt × Memory E × σ × Cache) × M.σ) : L.fin o s = L'.fin o s := by
    have u (p : Prog Top (Sign.Top.Ans engine) Bool) : p.via up = (p.via up).via (Falls.ahead T) := by rw [via_via, funext e]
    show avg (lawWith (beside g M.host) (_ <$> Prog.via up _) _) _ = avg (lawWith (beside (cover T g) M.host) (_ <$> Prog.via up _) _) _
    rw [lawWith_map, lawWith_map, ← lawWith_ahead, ← u]; rfl
  exact congrArg₂ (val · · p s) (funext₂ a) (funext₂ b)
/-- A simulation from any related states, which may stop where the left game is lost. -/
theorem vault_from (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (κ : Dealt)
    (Rel : Memory E → σ × Cache → σ' × Cache → M.σ × M'.σ → Prop) (gone : M.σ → Prop)
    (stays : ∀ x t, gone t → ∀ r ∈ (M.host x t).support, gone r.2) (lost : ∀ b t, gone t ∨ b = false → M.fin b t = 0)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (done : ∀ m s s' t t' (b : Bool), Rel m s s' (t, t') → M.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s.1)) t ≤
      M'.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok' s'.1)) t')
    (step : ∀ x m s s' w, Rel m s s' w → ¬ m.bad → ¬ gone w.1 → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (serve (setting F n N κ) (code (setting F n N κ) κ) (extra (setting F n N κ)) x (m, s))
      (serve (setting F n N κ) (code' (setting F n N κ) κ) (extra' (setting F n N κ)) x (m, s'))
      fun a b w' => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel a.2.1 a.2.2 b.2.2 w')
    (p) (m : Memory E) (s s' t t') (r : Rel m s s' (t, t')) :
    val (M.under (closing F n N fin ν up code extra s₀ ok) g).host (M.under (closing F n N fin ν up code extra s₀ ok) g).fin p ((κ, m, s), t) ≤
    val (M'.under (closing F n N fin ν' up' code' extra' s₀' ok') g').host (M'.under (closing F n N fin ν' up' code' extra' s₀' ok') g').fin p
      ((κ, m, s'), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := closing F n N fin ν up code extra s₀ ok; let L' := closing F n N fin ν' up' code' extra' s₀' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel m s s' w
  have keeps {γ : Type} (p : Prog (Q ⊕ Z) (Two R V) γ) {t} (d : gone t) : ∀ r ∈ (lawWith (beside g M.host) p t).support, gone r.2 :=
    lawWith_inv (Inv := gone) (fun y t d r u => by
      rcases y with x | z
      · exact stays x t d r u
      · cases (PMF.mem_support_pure_iff ..).1 u; exact d) p d
  have := worth_le (I := Unit) ⟨_, .pure ((), (κ, m, s), t), (M.under L g).host, (M.under L g).fin⟩
    ⟨_, .pure ((), (κ, m, s'), t'), (M'.under L' g').host, (M'.under L' g').fin⟩
    (fun a b => Both a.1 b.1 (a.2, b.2)) (fun a => a.1.2.1.bad ∨ gone a.2) ?_ ?_ (.pure (.inr ⟨rfl, m, s, s', rfl, rfl, r⟩)) ?_ ?_ fun _ => p
  · simp only [Up.Fix.worth, avg_pure] at this; exact this
  · rintro x ⟨⟨κ, m, s⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have st := lawWith_leaves (leaves_bind (steady_step _ (code (setting F n N κ) κ) (extra (setting F n N κ)) x m s)
      (f := fun r => pure (r.1, κ, r.2)) (P' := fun r => Step _ m r.2.2.1) fun _ => id) t u h'
    exact d.imp st.flags.1 fun c => keeps _ c u h'
  · rintro o ⟨⟨κ, m, s⟩, t⟩ d
    refine le_antisymm ((avg_le_avg fun r u => (lost r.1 r.2 (d.symm.imp (fun c => keeps _ c r u) fun c => ?_)).le).trans
      (avg_const ..).le) zero_le
    exact lawWith_leaves (P := (· = false)) (leaves_map _ fun b => by simp [id, show m.bad = true from c]) t r u
  · rintro x ⟨_, t⟩ ⟨_, t'⟩ ⟨m, s, s', rfl, rfl, r⟩ d
    have := j.map (f := fun r => (r.1, κ, r.2)) (f' := fun r => (r.1, κ, r.2)) (post := fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w)
      (step x m s s' (t, t') r (fun c => d (.inl c)) fun c => d (.inr c))
      fun a b _ r => ⟨r.1, a.2.1, a.2.2, b.2.2, rfl, by rw [r.2.1], r.2.2⟩
    exact .map (Sim.mono (R₀ := fun a b => a.1.1 = b.1.1 ∧ Both a.1.2 b.1.2 (a.2, b.2)) this fun _ _ r => .inr r)
  · rintro o ⟨_, t⟩ ⟨_, t'⟩ ⟨m, s, s', rfl, rfl, r⟩ -
    have u := Judge.Still.via (j := j) (T := fun _ => Rel m s s') (fun _ _ _ _ r => r) (ups _) (fin (setting F n N κ) κ m o) 0 (t, t') r
    refine j.map (post := fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2) u ?_ (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    exact done m s s' t t' b r
end Graupel.Falls.Wide.Steady.Ended

namespace Graupel.Adaptive.After.Strong.Upper
open Common (onBelow)
open Graupel.Adaptive.After.Steady (Early cacheOf)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Edge View Rates Follows Goes)
open Graupel.Falls.Wide.Steady (Cache Extra Reads message message_follows serve_message oracle_via weigh_ahead message_via)
open Graupel.Falls.Wide.Steady.Ended (closing still_plain)
open Graupel.Tamper (above)
section
variable (S : Source) (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
/-- The layer vault in three stages with the verdict fin, written as a layer in stages. -/
def closed (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ) (extra₀ : Setting E → Extra (Two R V) E σ)
    (code : X → Setting E → Dealt → Wide.Code (Two R V) E σ) (extra : X → Setting E → Extra (Two R V) E σ) (s₀ : σ) (ok : σ → Prop)
    (load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ × Cache)) : Layer (Public engine) (Asked S E) α Unit R Bool :=
  let L (h : Digest × X) := closing (named F h.1) n N fin ν up (code h.2) (extra h.2) s₀ ok
  staged (σ := (Digest × X) × Dealt × Memory E × σ × Cache) (τ := Dealt × Memory E × σ) ν
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) false
    (fun _ => (fun y => (blank y.1, y.2)) <$> (Wide.vault F n N true ν up code₀ s₀ ok).first ())
    (fun x s => let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
      (fun r => (r.1, s.1, r.2)) <$> Steady.before P (code₀ P s.1) (extra₀ P) x s.2)
    (fun c s => (fun y => (y.1, (put s.1.1 y, s.1.2), s.2)) <$> sample (S.draw c (above s.1.1)))
    fun d s => let K := picked d s.2.1.book.marked
      (fun r => (d.passes s.1.1, (handle F n N d (d.table (.above s.1.1.table)), r.1), (d.low s.1.1, s.1.2 + d.shares),
        { s.2.1 with keys := K }, r.2)) <$> load K s.2.2
/-- The same for a code that reads the pads of picked pairs from a part of the tables. -/
def laden (up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)) (code : Setting E → Dealt → Wide.Code (Two R Table'.Ans) E σ)
    (extra : Setting E → Extra (Two R Table'.Ans) E σ) (s₀ : σ) (ok : σ → Prop)
    (enter : Gate.Values → σ → Prog (Q ⊕ Table') (Two R Table'.Ans) σ) :=
  closed S F n N fin Table'.law up code extra (fun W P κ => (code P κ).via (ahead (written W))) (fun W P => (extra P).via (ahead (written W)))
    s₀ ok fun K s => padsAt K >>= fun W => valuesAt K >>= fun v => (W, ·, fun e => (v e).getD 0) <$> enter v s
variable {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ}
  {extra₀ : Setting E → Extra (Two R V) E σ} {code : X → Setting E → Dealt → Wide.Code (Two R V) E σ} {extra : X → Setting E → Extra (Two R V) E σ}
  {s₀ : σ} {ok : σ → Prop} {load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ × Cache)}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)}
  {code₀' : Setting E → Dealt → Wide.Code (Two R' V') E σ'} {extra₀' : Setting E → Extra (Two R' V') E σ'}
  {code' : X' → Setting E → Dealt → Wide.Code (Two R' V') E σ'} {extra' : X' → Setting E → Extra (Two R' V') E σ'} {s₀' : σ'}
  {ok' : σ' → Prop} {load' : Picked → σ' → Prog (Q' ⊕ Z') (Two R' V') (X' × σ' × Cache)}
theorem ended_eq : ended S F n N fin (Steady.vault S F n N true ν up code₀ extra₀ code extra s₀ ok load) id up ok =
    closed S F n N fin ν up code₀ extra₀ code extra s₀ ok load :=
  congrArg (Release.relast (Steady.vault S F n N true ν up code₀ extra₀ code extra s₀ ok load))
    (funext₂ fun _ s => by rcases s with _ | ⟨_ | _, _⟩ <;> rfl :
      _ = (closed S F n N fin ν up code₀ extra₀ code extra s₀ ok load).last)
theorem rest_vault (M : Fix Unit R Bool) (g : (z : Z) → V z) (h : Digest × X) (p) (s : Dealt × Memory E × σ × Cache) (t) :
    let L (h : Digest × X) := closing (named F h.1) n N fin ν up (code h.2) (extra h.2) s₀ ok
    rest (σ := (Digest × X) × Dealt × Memory E × σ × Cache) (beside g M.host) M.fin
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) p (h, s) t =
      val (M.under (L h) g).host (M.under (L h) g).fin p (s, t) :=
  rest_kept (σ := Dealt × Memory E × σ × Cache) _ _
    (fun h : Digest × X => (closing (named F h.1) n N fin ν up (code h.2) (extra h.2) s₀ ok).host)
    (fun h : Digest × X => (closing (named F h.1) n N fin ν up (code h.2) (extra h.2) s₀ ok).last) h p s t
attribute [local irreducible] Tamper.Change.passes in
/-- Two layers over two boxes at fixed tables. They follow each other before the change, and after the two loads the layers
with no change are in order from the new memory. -/
theorem closed_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (early : ∀ P κ, Early (code₀ P κ) (extra₀ P) (simJudge (beside g M.host) (beside g' M'.host)) (code₀' P κ) (extra₀' P) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (load (picked d C) s) (load' (picked d C) s') fun a a' w => ∀ h κ p,
        let L := M.under (closing (named F h) n N fin ν up (code a.1) (extra a.1) s₀ ok) g
        let L' := M'.under (closing (named F h) n N fin ν' up' (code' a'.1) (extra' a'.1) s₀' ok') g'
        val L.host L.fin p ((κ, fresh C (picked d C), a.2), w.1) ≤ val L'.host L'.fin p ((κ, fresh C (picked d C), a'.2), w.2)) (B) :
    (M.under (closed S F n N fin ν up code₀ extra₀ code extra s₀ ok load) g).worth B ≤
      (M'.under (closed S F n N fin ν' up' code₀' extra₀' code' extra' s₀' ok' load') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := closed S F n N fin ν up code₀ extra₀ code extra s₀ ok load
  let L' := closed S F n N fin ν' up' code₀' extra₀' code' extra' s₀' ok' load'
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, .inl (false, κ, fresh ∅, s₀)) ∧ b.2 = .inl (false, κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w := by
    have s := Judge.Still.start (j := j) (T := fun _ => Rel ∅ s₀ s₀') (fun _ _ _ _ r => r) ups 0 (t₀, t₀') start
    refine j.map (j.map (j.bind s (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, s₀) ∧ b.2 = (κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, s₀) ∧ b.2 = (κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
    all_goals rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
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
    exact (rest_vault F n N fin M g (h, a.1) p (κ', fresh C (picked d C), a.2) w.1).trans_le ((l h κ' p).trans_eq
      (rest_vault F n N fin M' g' (h, a'.1) p (κ', fresh C (picked d C), a'.2) w.2).symm)
/-- The own calls of such a layer, for weights w on all its calls. A request, a choice or a change costs at most p, and the
relations say that the last number pays for k more. -/
theorem closed_own {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (u p : ℕ) (n1 : 1 ≤ n)
    (Rel₀ : ℕ → Finset Party → σ → σ → ℕ → Prop) (Rel : X → ℕ → View → σ → σ → ℕ → Prop)
    (less₀ : ∀ k k' C s s' w, k ≤ k' → Rel₀ k' C s s' w → Rel₀ k C s s' w) (less : ∀ x k k' v s s' w, k ≤ k' → Rel x k' v s s' w → Rel x k v s s' w)
    (ups₀ : ∀ z, (countJudge w).Still (Rel₀ · ∅ s₀ s₀) u (up z) (up z)) (ups : ∀ x v s s' z, (countJudge w).Still (Rel x · v s s') u (up z) (up z))
    (mark : ∀ P κ C i k s s' m, i ∉ C → Rel₀ (k + p) C s s' m →
      (countJudge w).J m ((code₀ P κ).mark i s) ((code₀ P κ).mark i s') fun a a' w => a.1 = a'.1 ∧ Rel₀ k (insert i C) a.2 a'.2 w)
    (step : ∀ x P κ (y : Wide.Call E) (m : Memory E) k s s' v left, ¬ y.isOra → Rel x (k + p) m.view s s' left →
      Spent w (message P (code x P κ) (extra x P) y (m, s, v)) left fun a left => ∃ s', Rel x k a.2.1.view a.2.2.1 s' left)
    (start : ∀ k, Rel₀ k ∅ s₀ s₀ k)
    (loads : ∀ C d k s s' m, Rel₀ (k + p) C s s' m → Spent w (load (picked d C) s) m fun a m => ∃ s', Rel a.1 k (picked d C, []) a.2.1 s' m)
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {B : Asking S E α} {m : ℕ} (hB : Sends (isOra S) B m) :
    (closed S F n N fin ν up code₀ extra₀ code extra s₀ ok load).Own (isOra S) c B (11 * u + p * m) := by
  refine own_run (closed S F n N fin ν up code₀ extra₀ code extra s₀ ok load) (isOra S) (w := fun _ => p) le (fun k s m => match s with
      | .inl t => ∃ C s', #C < n ∧ t.2.2.1 = fresh C ∧ Rel₀ k C t.2.2.2 s' m
      | .inr t => ∃ s', Rel t.2.1.2 k t.2.2.2.1.view t.2.2.2.2.1 s' m) (b := 8 * u) (K := p * m) ?_ ?_ ?_
    (fun i => costs_sends (hB i) p fun _ _ => le_rfl) fun _ => ?_
  · rintro _ _ (_ | _) _ u
    exacts [fun ⟨C, s', a, b, r⟩ => ⟨C, s', a, b, less₀ _ _ _ _ _ _ u r⟩, fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ u r⟩]
  · rintro ((x | d) | c) k (⟨b, κ, _, s⟩ | ⟨b, h, κ, m, s, v⟩) left hx
    · rintro ⟨C, s', few, rfl, r⟩
      refine spent_map (spent_map (Steady.marks ⟨F, n, N, .above κ.1.table⟩ (q := extra₀ _) (q' := extra₀ ⟨F, n, N, .above κ.1.table⟩) (j := countJudge w) (Rel := Rel₀) less₀
        (mark _ κ) (k := k) (s' := s') hx few r)
        (P' := fun (a : _ × Dealt × Memory E × σ) m => ∃ C s', #C < n ∧ a.2.2.1 = fresh C ∧ Rel₀ k C a.2.2.2 s' m) ?_) fun _ _ u => u
      exact fun _ _ ⟨b, _, C', few, u, _, r⟩ => ⟨C', _, few, u, r⟩
    · rintro ⟨s', r⟩
      have := step h.2 ⟨named F h.1, n, N, .above κ.1.table⟩ κ x m k s s' v left hx r
      rw [← serve_message _ _ _ hx] at this
      exact spent_map (spent_map (spent_map this
        (P' := fun (a : _ × Dealt × Memory E × σ × Cache) m => ∃ s', Rel h.2 k a.2.2.1.view a.2.2.2.1 s' m) fun _ _ v => v)
        (P' := fun (a : _ × (Digest × X) × Dealt × Memory E × σ × Cache) m => ∃ s', Rel a.2.1.2 k a.2.2.2.1.view a.2.2.2.2.1 s' m)
        fun _ _ u => u) fun _ _ u => u
    · rintro ⟨C, s', few, rfl, r⟩
      cases b
      · exact ⟨C, s', few, rfl, less₀ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
      · exact spent_map (spent_map (loads C d k s s' left r)
          (P' := fun (a : _ × (Digest × X) × Dealt × Memory E × σ × Cache) m => ∃ s', Rel a.2.1.2 k a.2.2.2.1.view a.2.2.2.2.1 s' m)
          fun _ _ u => u) fun _ _ u => u
    · exact fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
    · rintro ⟨C, s', few, rfl, r⟩
      cases b
      exacts [fun _ _ => ⟨C, s', few, rfl, less₀ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩, ⟨C, s', few, rfl, less₀ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩]
    · exact fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
  · rintro o (_ | ⟨_ | _, h, κ, m, s, v⟩) left r
    exacts [trivial, trivial, r.elim fun s' r => Whole.costs_map (Spent.costs (still_plain (j := countJudge w)
      (T := (Rel h.2 · m.view s s')) (fun _ _ _ => less _ _ _ _ _ _ _) (ups _ _ _ _) (plain _ _ _ o) 0 left (by simpa using r)))]
  · have := start (8 * u + p * m + 3 * u)
    rw [show 11 * u + p * m = 8 * u + p * m + 3 * u by omega]
    exact spent_map (spent_map (Spent.bind (Judge.Still.start (j := countJudge w) (T := (Rel₀ · ∅ s₀ s₀))
      (fun _ _ _ => less₀ _ _ _ _ _ _) ups₀ (8 * u + p * m) _ this)
      (P' := fun (a : _ × Dealt × Memory E × σ) k => a.2.2 = (fresh ∅, s₀) ∧ Rel₀ (8 * u + p * m) ∅ s₀ s₀ k) fun _ _ ⟨_, v⟩ _ _ => ⟨rfl, v.2⟩)
      (P' := fun (a : _ × Dealt × Memory E × σ) k => a.2.2 = (fresh ∅, s₀) ∧ Rel₀ (8 * u + p * m) ∅ s₀ s₀ k) fun _ _ u => u)
      fun ⟨_, _, _⟩ _ ⟨u, v⟩ => by cases u; exact ⟨∅, s₀, n1, rfl, v⟩
end
section
variable (S : Source) (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
  {up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)} {code : Setting E → Dealt → Wide.Code (Two R Table'.Ans) E σ}
  {extra : Setting E → Extra (Two R Table'.Ans) E σ} {s₀ : σ} {ok : σ → Prop} {enter : Gate.Values → σ → Prog (Q ⊕ Table') (Two R Table'.Ans) σ}
  {up' : (z : Top) → Prog (Q' ⊕ Table') (Two R' Table'.Ans) (z.Ans engine)} {code' : Setting E → Dealt → Wide.Code (Two R' Table'.Ans) E σ'}
  {extra' : Setting E → Extra (Two R' Table'.Ans) E σ'} {s₀' : σ'} {ok' : σ' → Prop}
  {enter' : Gate.Values → σ' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) σ'}
theorem loaded_eq : ended S F n N fin (Steady.loaded S F n N true up code extra s₀ ok enter) id up ok =
    laden S F n N fin up code extra s₀ ok enter := ended_eq ..
/-- Two such layers. After the change the layers with no change run on the covered tables. -/
theorem laden_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g g' : (z : Table') → z.Ans) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop) (plain : ∀ W z, (up z).via (ahead (written W)) = up z)
    (plain' : ∀ W z, (up' z).via (ahead (written W)) = up' z)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (early : ∀ P κ, Early (code P κ) (extra P) (simJudge (beside g M.host) (beside g' M'.host)) (code' P κ) (extra' P) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → let K := picked d C
      (simJudge (beside g M.host) (beside g' M'.host)).J w (enter (valuesOf g K) s) (enter' (valuesOf g' K) s') fun a a' w => ∀ h κ p,
        let L := M.under (closing (named F h) n N fin Table'.law up code extra s₀ ok) (covered g K)
        let L' := M'.under (closing (named F h) n N fin Table'.law up' code' extra' s₀' ok') (covered g' K)
        val L.host L.fin p ((κ, fresh C K, a, cacheOf g K), w.1) ≤ val L'.host L'.fin p ((κ, fresh C K, a', cacheOf g' K), w.2)) (B) :
    (M.under (laden S F n N fin up code extra s₀ ok enter) g).worth B ≤
      (M'.under (laden S F n N fin up' code' extra' s₀' ok' enter') g').worth B := by
  refine closed_le S F n N fin M M' g g' e e' n1 zero Rel ups early start (fun C d s s' w few r G G' l => ?_) B
  refine (congrArg (avg · G) (Steady.law_load ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (Steady.law_load ..)).symm)
  rw [avg_map, avg_map]
  refine loads C d s s' w few r _ _ fun a b u => l _ _ fun h κ p => ?_
  exact (Wide.Steady.Ended.under_ahead _ n N fin M _ (plain _) g p _).trans_le ((u h κ p).trans_eq
    (Wide.Steady.Ended.under_ahead _ n N fin M' _ (plain' _) g' p _).symm)
/-- The own calls below such a layer, for weights w on the calls below. -/
theorem laden_own {w : Q → ℕ} {c : Q → Bool} (le : ∀ y, (c y).toNat ≤ w y) (u p : ℕ) (n1 : 1 ≤ n) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (less : ∀ k k' v s s' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w) (more : ∀ k v s s' w w', w ≤ w' → Rel k v s s' w → Rel k v s s' w')
    (ups : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') u (up z) (up z))
    (mark : ∀ P κ i, Wide.Moves (countJudge (sided w 0)) Rel (fun _ => none, []) p ((code P κ).mark i) ((code P κ).mark i))
    (step : ∀ P κ (y : Wide.Call E) (m : Memory E) k s s' v left, ¬ y.isOra → Rel (k + p) m.view s s' left →
      Spent (sided w 0) (message P (code P κ) (extra P) y (m, s, v)) left fun a left => ∃ s', Rel k a.2.1.view a.2.2.1 s' left)
    (start : ∀ k, Rel k (fun _ => none, []) s₀ s₀ k)
    (loads : ∀ K v k s s' m, Rel (k + p) (fun _ => none, []) s s' m → Spent (sided w 0) (enter v s) m fun a m => ∃ s', Rel k (K, []) a s' m)
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {B : Asking S E α} {m : ℕ} (hB : Sends (isOra S) B m) :
    (laden S F n N fin up code extra s₀ ok enter).Own (isOra S) (onBelow c) B (11 * u + p * m) := by
  refine closed_own S F n N fin (w := sided w 0) (by rintro (x | z); exacts [le x, le_rfl]) u p n1 (fun k _ => Rel k (fun _ => none, []))
    (fun _ => Rel) (fun _ _ _ => less _ _ _) (fun _ => less) (ups _ _ _) (fun _ => ups) (fun P κ _ i k s s' m _ => mark P κ i k s s' m)
    (fun W P κ y m k s s' v left hy r => ?_) start (fun C d k s s' m r => ?_) plain hB
  · rw [← message_via]; exact spent_ahead _ (step P κ y m k s s' v left hy r)
  · have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
    have a : (countJudge (sided w 0)).Still (· ≤ ·) 0 (padsAt (R := R) (picked d C)) (padsAt (picked d C)) :=
      still_everywhere le fun _ => .elim (.pure le _) fun _ => (Wide.side_free w _).map _
    have b : (countJudge (sided w 0)).Still (· ≤ ·) 0 (valuesAt (R := R) (picked d C)) (valuesAt (picked d C)) :=
      still_everywhere le fun _ => .elim (.pure le _) fun _ => (Wide.side_free w _).map _
    exact Spent.bind (a m m le_rfl) fun W m' ⟨_, u⟩ => Spent.bind (b m m' u.2) fun v m'' ⟨_, u⟩ =>
      spent_map (loads (picked d C) v k s s' m'' (more _ _ _ _ _ _ u.2 r)) fun _ _ u => u
end
end Graupel.Adaptive.After.Strong.Upper
