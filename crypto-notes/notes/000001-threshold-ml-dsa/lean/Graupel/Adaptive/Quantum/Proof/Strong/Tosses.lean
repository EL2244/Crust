import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # For any verdict: the coin of a list is fresh -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof Graupel.Falls.Judge Graupel.Proof.Up
open Graupel.Falls.Wide.Steady (Cache Extra serve steady_step claimPart calls_own tossing_profile tossing_own)
open Graupel.Release (relast)
open scoped ENNReal
namespace TossHop
variable {Q Q' σ σ' α : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}
/-- A last step with no marked call adds nothing to the own calls. -/
theorem own_relast {I I' β γ : Type} (L : Layer I R β I' R' γ) {last : α → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) γ} {o c} (b : β)
    (h : ∀ a s, Law.Calls c (last a s) 0) {A : I → Prog Q R α} {k} (u : L.Own o c (fun i => (fun _ => b) <$> A i) k) :
    (relast L last).Own o c A k := by
  have mine (p : Prog Q R α) : ∀ s k, L.Mine o c ((fun _ => b) <$> p) s k → (relast L last).Mine o c p s k := by
    induction p with
    | ret a => exact fun s k _ => Law.calls_mono (h a s) (Nat.zero_le _)
    | draw d f ih => exact fun s k u y m => ih y s k (u y m)
    | ask x f ih =>
      intro s k u
      replace u : L.Mine o c (.ask x fun r => (fun _ => b) <$> f r) s k := u
      unfold Layer.Mine at u
      show if o x then ∀ r, (relast L last).Mine o c (f r) s k else
        Law.Spends c (L.host x s) k fun r m => (relast L last).Mine o c (f r.1) r.2 m
      split_ifs at u ⊢
      exacts [fun r => ih r s k (u r), u.imp fun r m e => ih _ _ _ e]
  exact fun i => (u i).imp fun y m e => mine _ _ _ e
theorem cells_free {β : Type} {c : Q → Bool} (p : Prog Top (Sign.Top.Ans engine) β) :
    Law.Calls (onBelow c) (p.via fun z => Wide.table (R := R) (.top z)) 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, fun _ => ih _⟩
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Wide.Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Wide.Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
section
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
  (Rel : Dealt → Memory E → σ × Cache → σ' × Cache → M.σ × M'.σ → Prop) (gone : M.σ → Prop)
  (stays : ∀ x t, gone t → ∀ r ∈ (M.host x t).support, gone r.2) (lost : ∀ b t, gone t ∨ b = false → M.fin b t = 0)
  (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (Up.beside g M.host) (Up.beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
  (last : ∀ κ m s s' t t' (b : Bool), Rel κ m s s' (t, t') → M.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s.1)) t ≤
    M'.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok' s'.1)) t')
  (step : ∀ κ x m s s' w, Rel κ m s s' w → ¬ m.bad → ¬ gone w.1 → (simJudge (Up.beside g M.host) (Up.beside g' M'.host)).J w
    (serve (Steady.setting F n N κ) (code (Steady.setting F n N κ) κ) (extra (Steady.setting F n N κ)) x (m, s))
    (serve (Steady.setting F n N κ) (code' (Steady.setting F n N κ) κ) (extra' (Steady.setting F n N κ)) x (m, s'))
    fun a b w' => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel κ a.2.1 a.2.2 b.2.2 w')
include stays lost ups last step
/-- The simulation with lost states from related states, for this verdict. -/
theorem ended_from {κ m s s' t t'} (r : Rel κ m s s' (t, t')) (p) :
    val (M.under (ended F n N fin (Wide.Steady.vault F n N true ν up code extra s₀ ok) id up ok) g).host
      (M.under (ended F n N fin (Wide.Steady.vault F n N true ν up code extra s₀ ok) id up ok) g).fin p ((κ, m, s), t) ≤
    val (M'.under (ended F n N fin (Wide.Steady.vault F n N true ν' up' code' extra' s₀' ok') id up' ok') g').host
      (M'.under (ended F n N fin (Wide.Steady.vault F n N true ν' up' code' extra' s₀' ok') id up' ok') g').fin p ((κ, m, s'), t') := by
  let j := simJudge (Up.beside g M.host) (Up.beside g' M'.host)
  let L := ended F n N fin (Wide.Steady.vault F n N true ν up code extra s₀ ok) id up ok
  let L' := ended F n N fin (Wide.Steady.vault F n N true ν' up' code' extra' s₀' ok') id up' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ κ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel κ m s s' w
  have keeps {γ : Type} (p : Prog (Q ⊕ Z) (Two R V) γ) {t} (d : gone t) : ∀ r ∈ (lawWith (Up.beside g M.host) p t).support, gone r.2 :=
    lawWith_inv (Inv := gone) (fun y t d r u => by
      rcases y with x | z
      · exact stays x t d r u
      · cases (PMF.mem_support_pure_iff ..).1 u; exact d) p d
  have := worth_le (I := Unit) ⟨_, .pure ((), ((κ, m, s), t)), (M.under L g).host, (M.under L g).fin⟩
    ⟨_, .pure ((), ((κ, m, s'), t')), (M'.under L' g').host, (M'.under L' g').fin⟩ (fun a b => Both a.1 b.1 (a.2, b.2))
    (fun a => a.1.2.1.bad ∨ gone a.2) ?_ ?_ (.pure (.inr ⟨rfl, κ, m, s, s', rfl, rfl, r⟩)) ?_ ?_ fun _ => p
  · simp only [Up.Fix.worth, avg_pure] at this; exact this
  · rintro x ⟨⟨κ, m, s⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have st := lawWith_leaves (leaves_bind (steady_step _ (code (Steady.setting F n N κ) κ) (extra (Steady.setting F n N κ)) x m s)
      (f := fun r => pure (r.1, κ, r.2)) (P' := fun r => Wide.Step _ m r.2.2.1) fun _ => id) t u h'
    exact d.imp st.flags.1 fun c => keeps _ c u h'
  · rintro o ⟨⟨κ, m, s⟩, t⟩ d
    refine le_antisymm ((avg_le_avg fun r u => (lost r.1 r.2 (d.symm.imp (fun c => keeps _ c r u) fun c => ?_)).le).trans
      (avg_const ..).le) zero_le
    exact lawWith_leaves (P := (· = false)) (leaves_map _ fun b => by simp [id, show m.bad = true from c]) t r u
  · rintro x ⟨_, t⟩ ⟨_, t'⟩ ⟨κ, m, s, s', rfl, rfl, r⟩ d
    have := j.map (f := fun r => (r.1, κ, r.2)) (f' := fun r => (r.1, κ, r.2)) (post := fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w)
      (step κ x m s s' (t, t') r (fun c => d (.inl c)) fun c => d (.inr c))
      fun a b _ r => ⟨r.1, κ, a.2.1, a.2.2, b.2.2, rfl, by rw [r.2.1], r.2.2⟩
    exact .map (Sim.mono (R₀ := fun a b => a.1.1 = b.1.1 ∧ Both a.1.2 b.1.2 (a.2, b.2)) this fun _ _ r => .inr r)
  · rintro o ⟨_, t⟩ ⟨_, t'⟩ ⟨κ, m, s, s', rfl, rfl, r⟩ -
    have u := Still.via (j := j) (T := fun _ => Rel κ m s s') (fun _ _ _ _ r => r) (ups _) (fin (Steady.setting F n N κ) κ m o) 0 (t, t') r
    refine j.map (post := fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2) u ?_ (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    exact last κ m s s' t t' b r
/-- The same from the start. -/
theorem ended_lost {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (start : ∀ κ, Rel κ .start (s₀, 0) (s₀', 0) (t₀, t₀')) (B) :
    (M.under (ended F n N fin (Wide.Steady.vault F n N true ν up code extra s₀ ok) id up ok) g).worth B ≤
      (M'.under (ended F n N fin (Wide.Steady.vault F n N true ν' up' code' extra' s₀' ok') id up' ok') g').worth B := by
  let j := simJudge (Up.beside g M.host) (Up.beside g' M'.host)
  let L := ended F n N fin (Wide.Steady.vault F n N true ν up code extra s₀ ok) id up ok
  let L' := ended F n N fin (Wide.Steady.vault F n N true ν' up' code' extra' s₀' ok') id up' ok'
  have s := Still.start (j := j) (T := fun _ w => w = (t₀, t₀')) (fun _ _ _ _ r => r) (ups _) 0 (t₀, t₀') rfl
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, κ, .start, s₀, 0) ∧ b.2 = (κ, .start, s₀', 0) ∧ w = (t₀, t₀') := by
    refine j.map (mid := fun a b w => ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ w = (t₀, t₀')) (j.bind s ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
    · rintro _ ⟨i, _⟩ _ ⟨κ, rfl, rfl, rfl⟩
      exact ⟨κ, rfl, rfl, rfl⟩
  refine (first_under M L g _).trans_le (le_of_le_of_eq ?_ (first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, ⟨⟩⟩
  exact ended_from F n N fin M M' g g' Rel gone stays lost ups last step (start κ) _
end
open Graupel.Falls.Wide.Steady in
/-- From the ideal game on coins to the game with fresh coins. -/
theorem claimed (one : 1 ≤ n) (B) :
    (Toss.Steady.ideal Wide.coins).chance ((tossing F n N fin).run B) ≤ (realPads F n N fin).chance B := by
  have : ∀ z, Countable (((Strong.tossing F n N fin).comp (Toss.Steady.ideal Wide.coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  let W := claimPart F n N true
  let part : Up.Part (Strong.realPads F n N fin) ((Strong.tossing F n N fin).comp (Toss.Steady.ideal Wide.coins)).ν :=
    { e := W.e, m := W.m, inj := W.inj, law := W.law }
  rw [← chance_comp]
  refine Up.compare' (.self _) part B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  have same (z : Table') (a : ∀ p, z ≠ .coin p) (c : ∀ p, z ≠ .fresh p) : part.pull g z = g (.inl z) := by
    cases z <;> first | rfl | exact absurd rfl (a _) | exact absurd rfl (c _)
  refine ended_lost F n N fin (Exit.boxAt fun z => g (.inr z)) bottom (fun z => g (.inl z)) (part.pull g)
    (fun κ m s s' w => s.2 = s'.2 ∧ Good (Steady.setting F n N κ) m ∧ Exit.Calm (Steady.setting F n N κ) m s.1 s'.1 w.1) (·.bad)
    Exit.bad_stays (fun v t d => ?_) (fun _ z => Exit.cells same (.top z)) (fun κ m s s' t _ v r => indB_le ?_) ?_ rfl rfl
    (fun _ => ⟨rfl, good_start one, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨rfl, nofun⟩⟩) B
  · rcases d with d | rfl <;> simp [indB, *]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.2.2.1.1, ← r.2.2.2.1]; tauto
  · rintro κ x m ⟨s, v⟩ ⟨s', _⟩ ⟨t, _⟩ ⟨rfl, G, r⟩ live d
    exact Exit.step same (fun _ => rfl) (fun _ => rfl) x G live r d v
theorem own {B : Asker E α} {m : ℕ} (h : Sends Wide.Call.isOra B m) {c : Toss.Steady.Call Wide.coins → Bool}
    (l : ∀ x, c x → x.isLook ∨ x.reads) : (tossing F n N fin).Own Wide.Call.isOra (onBelow c) B (2 * m) :=
  own_relast (Wide.Steady.tossing F n N true) none
    (fun _ _ => Law.calls_map.2 (cells_free _)) (tossing_own F n N true (fun i => Law.calls_map.2 (h i)) l)
end TossHop
theorem tosses : Tosses := fun E F n N α fin B one _ _ _ v m pos gains sends => by
  have pr : (tossing F n N fin).Profile Wide.Call.isOra Toss.Steady.Call.isLook (max · 2) := tossing_profile F n N true
  have κ : Dealt := ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)
  have passed := (passes _ _ _ _ _ _ _ _ (tossing F n N fin) _ _ _ pr).1 ⟨(κ, .start, .start .start fun _ => [], 0)⟩ B v (2 * m)
    (TossHop.own F n N fin sends fun _ => .inl) gains
  have near := Toss.Steady.bound Wide.coins _ (v.under (max · 2) (2 * m)) (2 * m) (fun _ _ _ _ h => pos _ _ _ _ h) passed
    (calls_own pr (by rintro (_ | _ | _ | _ | _) h <;> first | rfl | cases h) (TossHop.own F n N fin sends fun _ => .inr) ())
  simp only [Gains.under, show max 1 2 = 2 from rfl, show 2 * m + 1 * (2 * m) = 4 * m by omega] at near
  exact Common.chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (TossHop.claimed F n N fin one B) _) le_rfl near
end Graupel.Adaptive.Strong
