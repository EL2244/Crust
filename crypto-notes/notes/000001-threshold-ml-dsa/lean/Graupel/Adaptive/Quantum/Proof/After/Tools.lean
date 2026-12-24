import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.CoinTools
import Graupel.Adaptive.Quantum.Proof.Pads
/-! # Tools for the layers in three stages with steady oracle calls -/
noncomputable section
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (sided)
open scoped ENNReal
variable {Q Q' Z Z' X X' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Graupel.Evaluator}

namespace Graupel.Falls.Wide.Steady
open Graupel.Adaptive
/-! ## Routes -/
section
variable (r : (x : Q) → Prog Q' R' (R x)) (P : Setting E) (c : Code R E σ) (q : Extra R E σ)
theorem oracle_via (t : Reads R) (m : Memory E) (z : Query) : (t.oracle P m z).via r = (t.via r).oracle P m z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals first | rfl | exact Common.via_map ..
  simp only [Reads.oracle]
  split_ifs
  swap; · rfl
  rcases x with _ | _ | ⟨i, t, u, x⟩
  · rfl
  · rfl
  · cases u <;> first | rfl | exact via_elim ..
theorem gather_via (m : Memory E) : ∀ l s, (gather c m l s).via r = gather (c.via r) m l s
  | [], _ => rfl
  | e :: l, s => by
    simp only [gather, Common.via_bind, gather_via m l]
    split_ifs; exacts [congrArg (· >>= _) (Common.via_map ..), rfl]
theorem message_via (x s) : (message P c q x s).via r = message P (c.via r) (q.via r) x s := by
  simp only [message, Common.via_bind, Code.serve_via, Common.via_map]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg _ ?_
  split_ifs; exacts [gather_via .., rfl]
theorem serve_via (x s) : (serve P c q x s).via r = serve P (c.via r) (q.via r) x s := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact (Common.via_map ..).trans (congrArg _ (oracle_via ..))
  · rw [serve_message _ _ _ hx, serve_message _ _ _ hx, message_via]
end
/-- Reading a table first adds no weight. -/
theorem weigh_ahead {o : Q → Bool} {k : ℕ} (T : Tab V) {p : Prog (Q ⊕ Z) (Two R V) α} {n} (h : Weigh o k p n) : Weigh o k (p.via (Falls.ahead T)) n := by
  have less {p : Prog (Q ⊕ Z) (Two R V) α} : ∀ {n m}, Weigh o k p n → n ≤ m → Weigh o k p m := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw p f ih => exact fun h _ => h
    | ask x f ih =>
      rcases x with x | z
      · exact fun h l => ⟨h.1, h.2.1.trans l, fun r => ih r (h.2.2 r) (by omega)⟩
      · exact fun h l => ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
  induction p generalizing n with
  | ret a => trivial
  | draw d f ih => exact h
  | ask y f ih =>
    rcases y with x | z
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · show Weigh o k (Falls.ahead T (.inr z) >>= _) n
      simp only [Falls.ahead]
      cases T z
      exacts [⟨h.1, fun r => ih r (h.2 r)⟩, less (ih _ (h.2 _)) (Nat.sub_le ..)]

/-! ## Two layers from a later start -/
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
/-- A code that reads the table T first runs as the code on the table that T covers. -/
theorem under_ahead (M : Fix Unit R Bool) (T : Tab V) (e : ∀ z, (up z).via (Falls.ahead T) = up z) (g : (z : Z) → V z) (p s) :
    let L := M.under (vault F n N rel ν up (fun P κ => (code P κ).via (Falls.ahead T)) (fun P => (extra P).via (Falls.ahead T)) s₀ ok) g
    let L' := M.under (vault F n N rel ν up code extra s₀ ok) (cover T g)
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
    have u (t o l) : Up.forges t up o l = (Up.forges t up o l).via (Falls.ahead T) := by rw [via_forges, funext e]
    show avg (lawWith (beside g M.host) (_ <$> Up.forges _ up o _) _) _ =
      avg (lawWith (beside (cover T g) M.host) (_ <$> Up.forges _ up o _) _) _
    rw [lawWith_map, lawWith_map, ← lawWith_ahead, ← u]
  exact congrArg₂ (val · · p s) (funext₂ a) (funext₂ b)
/-- The simulation of vault_lost from any related states. With gone empty and the two last premises of step unread, it is
that of vault_steps. -/
theorem vault_from (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (κ : Dealt)
    (Rel : Memory E → σ × Cache → σ' × Cache → M.σ × M'.σ → Prop) (gone : M.σ → Prop)
    (stays : ∀ x t, gone t → ∀ r ∈ (M.host x t).support, gone r.2) (lost : ∀ b t, gone t ∨ b = false → M.fin b t = 0)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (fin : ∀ m s s' t t' (b : Bool), Rel m s s' (t, t') → M.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s.1)) t ≤
      M'.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok' s'.1)) t')
    (step : ∀ x m s s' w, Rel m s s' w → ¬ m.bad → ¬ gone w.1 → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (serve (setting F n N κ) (code (setting F n N κ) κ) (extra (setting F n N κ)) x (m, s))
      (serve (setting F n N κ) (code' (setting F n N κ) κ) (extra' (setting F n N κ)) x (m, s'))
      fun a b w' => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel a.2.1 a.2.2 b.2.2 w')
    (p) (m : Memory E) (s s' t t') (r : Rel m s s' (t, t')) :
    val (M.under (vault F n N rel ν up code extra s₀ ok) g).host (M.under (vault F n N rel ν up code extra s₀ ok) g).fin p ((κ, m, s), t) ≤
    val (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').host (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').fin p
      ((κ, m, s'), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code extra s₀ ok; let L' := vault F n N rel ν' up' code' extra' s₀' ok'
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
    exact lawWith_leaves (P := (· = false)) (leaves_map _ fun b => by simp [show m.bad = true from c]) t r u
  · rintro x ⟨_, t⟩ ⟨_, t'⟩ ⟨m, s, s', rfl, rfl, r⟩ d
    have := j.map (f := fun r => (r.1, κ, r.2)) (f' := fun r => (r.1, κ, r.2)) (post := fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w)
      (step x m s s' (t, t') r (fun c => d (.inl c)) fun c => d (.inr c))
      fun a b _ r => ⟨r.1, a.2.1, a.2.2, b.2.2, rfl, by rw [r.2.1], r.2.2⟩
    exact .map (Sim.mono (R₀ := fun a b => a.1.1 = b.1.1 ∧ Both a.1.2 b.1.2 (a.2, b.2)) this fun _ _ r => .inr r)
  · rintro o ⟨_, t⟩ ⟨_, t'⟩ ⟨m, s, s', rfl, rfl, r⟩ -
    have u := Judge.Still.forges (j := j) (T := fun _ => Rel m s s') (fun _ _ _ _ r => r) (ups _) κ.1.table o
      (if rel then m.freed else m.mus) 0 (t, t') r
    refine j.map (post := fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2) u ?_ (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    exact fin m s s' t t' b r
end Graupel.Falls.Wide.Steady

namespace Graupel.Adaptive.After.Steady
open Common (onBelow)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Edge View Rates Follows Goes)
open Graupel.Falls.Wide.Steady (Cache Extra Reads message message_follows serve_message oracle_via weigh_ahead message_via)
/-! ## Before the change -/
section
variable (P : Setting E) (c : Wide.Code R E σ) (q : Extra R E σ) (j : Judge R R') (c' : Wide.Code R' E σ') (q' : Extra R' E σ')
  (Rel : ℕ → Finset Party → σ → σ' → j.W → Prop) (o b : ℕ)
/-- The parts of two codes that run before the change keep the relation, which may read the corrupted parties, for the price
o of an oracle call and b of a corruption. -/
structure Early : Prop where
  less : ∀ k k' C s s' w, k ≤ k' → Rel k' C s s' w → Rel k C s s' w
  reads : ∀ C s s', Wide.Steady.Agree j (Rel · C s s') o (q.reads (fresh C) s 0) (q'.reads (fresh C) s' 0) fun _ => none
  mark : ∀ C i k s s' w, i ∉ C → Rel (k + b) C s s' w →
    j.J w (c.mark i s) (c'.mark i s') fun a a' w => a.1 = a'.1 ∧ Rel k (insert i C) a.2 a'.2 w
theorem before_other {x : Wide.Call E} (h : ¬ x.isOra) (s) : before P c q x s = beforeChange P c x s := by
  cases x <;> first | rfl | exact absurd rfl h
variable {c q j c' q' Rel o b}
/-- A request that is no oracle call. -/
theorem marks (less : ∀ k k' C s s' w, k ≤ k' → Rel k' C s s' w → Rel k C s s' w)
    (mark : ∀ C i k s s' w, i ∉ C → Rel (k + b) C s s' w →
      j.J w (c.mark i s) (c'.mark i s') fun a a' w => a.1 = a'.1 ∧ Rel k (insert i C) a.2 a'.2 w)
    {x : Wide.Call E} (hx : ¬ x.isOra) {C k s s' w} (few : #C < P.n) (r : Rel (k + b) C s s' w) :
    j.J w (before P c q x (fresh C, s)) (before P c' q' x (fresh C, s')) fun a a' w => a.1 = a'.1 ∧
      ∃ C', #C' < P.n ∧ a.2.1 = fresh C' ∧ a'.2.1 = fresh C' ∧ Rel k C' a.2.2 a'.2.2 w := by
  have low := less _ _ _ _ _ _ (Nat.le_add_right k _) r
  cases x
  case ora => exact absurd rfl hx
  case mark i =>
    rw [before_other _ _ _ hx, before_other _ _ _ hx, before_mark, before_mark]
    split_ifs with u
    · exact j.map (mark C i k s s' w u.1 r) fun _ _ _ e =>
        ⟨congrArg some e.1, _, by rw [card_insert_of_notMem u.1]; exact u.2, rfl, rfl, e.2⟩
    · exact j.ret ⟨rfl, C, few, rfl, rfl, low⟩
  all_goals exact j.ret ⟨rfl, C, few, rfl, rfl, low⟩
theorem Early.serve (h : Early c q j c' q' Rel o b) (x : Wide.Call E) {C k s s' w} (few : #C < P.n)
    (r : Rel (k + if x.isOra then o else b) C s s' w) :
    j.J w (before P c q x (fresh C, s)) (before P c' q' x (fresh C, s')) fun a a' w => a.1 = a'.1 ∧
      ∃ C', #C' < P.n ∧ a.2.1 = fresh C' ∧ a'.2.1 = fresh C' ∧ Rel k C' a.2.2 a'.2.2 w := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact j.map ((h.reads C s s').oracle P (fresh C) (fun _ _ _ => h.less _ _ _ _ _ _) _ k w r) fun _ _ _ e => ⟨e.1, C, few, rfl, rfl, e.2⟩
  · exact marks P h.less h.mark hx few (by rwa [if_neg hx] at r)
end

/-! ## Whole layers -/
section
variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ}
  {extra₀ : Setting E → Extra (Two R V) E σ} {code : X → Setting E → Dealt → Wide.Code (Two R V) E σ} {extra : X → Setting E → Extra (Two R V) E σ}
  {s₀ : σ} {ok : σ → Prop} {load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ × Cache)}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)}
  {code₀' : Setting E → Dealt → Wide.Code (Two R' V') E σ'} {extra₀' : Setting E → Extra (Two R' V') E σ'}
  {code' : X' → Setting E → Dealt → Wide.Code (Two R' V') E σ'} {extra' : X' → Setting E → Extra (Two R' V') E σ'} {s₀' : σ'}
  {ok' : σ' → Prop} {load' : Picked → σ' → Prog (Q' ⊕ Z') (Two R' V') (X' × σ' × Cache)}
theorem rest_vault (M : Fix Unit R Bool) (g : (z : Z) → V z) (h : Digest × X) (p) (s : Dealt × Memory E × σ × Cache) (t) :
    let L (h : Digest × X) := Wide.Steady.vault (named F h.1) n N rel ν up (code h.2) (extra h.2) s₀ ok
    rest (σ := (Digest × X) × Dealt × Memory E × σ × Cache) (beside g M.host) M.fin
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) p (h, s) t =
      val (M.under (L h) g).host (M.under (L h) g).fin p (s, t) :=
  rest_kept (σ := Dealt × Memory E × σ × Cache) _ _
    (fun h : Digest × X => (Wide.Steady.vault (named F h.1) n N rel ν up (code h.2) (extra h.2) s₀ ok).host)
    (fun h : Digest × X => (Wide.Steady.vault (named F h.1) n N rel ν up (code h.2) (extra h.2) s₀ ok).last) h p s t
attribute [local irreducible] Tamper.Change.passes in
/-- Two layers over two boxes at fixed tables. They follow each other before the change, and after the two loads the layers
with no change are in order from the new memory. -/
theorem vault_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (early : ∀ P κ, Early (code₀ P κ) (extra₀ P) (simJudge (beside g M.host) (beside g' M'.host)) (code₀' P κ) (extra₀' P) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (load (picked d C) s) (load' (picked d C) s') fun a a' w => ∀ h κ p,
        let L := M.under (Wide.Steady.vault (named F h) n N rel ν up (code a.1) (extra a.1) s₀ ok) g
        let L' := M'.under (Wide.Steady.vault (named F h) n N rel ν' up' (code' a'.1) (extra' a'.1) s₀' ok') g'
        val L.host L.fin p ((κ, fresh C (picked d C), a.2), w.1) ≤ val L'.host L'.fin p ((κ, fresh C (picked d C), a'.2), w.2)) (B) :
    (M.under (vault S F n N rel ν up code₀ extra₀ code extra s₀ ok load) g).worth B ≤
      (M'.under (vault S F n N rel ν' up' code₀' extra₀' code' extra' s₀' ok' load') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault S F n N rel ν up code₀ extra₀ code extra s₀ ok load
  let L' := vault S F n N rel ν' up' code₀' extra₀' code' extra' s₀' ok' load'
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
    exact (rest_vault F n N rel M g (h, a.1) p (κ', fresh C (picked d C), a.2) w.1).trans_le ((l h κ' p).trans_eq
      (rest_vault F n N rel M' g' (h, a'.1) p (κ', fresh C (picked d C), a'.2) w.2).symm)
theorem vault_profile {o' : Q → Bool} {c : ℕ → ℕ} (h₀ : ∀ P m s z k, Weigh o' k (((extra₀ P).reads m s 0).oracle P m z) (c k))
    (h : ∀ x P m s v z k, Weigh o' k (((extra x P).reads m s v).oracle P m z) (c k)) :
    (vault S F n N rel ν up code₀ extra₀ code extra s₀ ok load).Profile (isOra S) o' c := by
  rintro ((x | _) | _) s hx <;> try cases hx
  cases x <;> try cases hx
  rcases s with s | s
  · exact ⟨_, (Functor.map_map ..).trans (Functor.map_map ..), fun k => h₀ _ _ _ _ k⟩
  · exact ⟨_, (Functor.map_map ..).trans ((Functor.map_map ..).trans (Functor.map_map ..)), fun k => h _ _ _ _ _ _ k⟩
/-- The own calls of such a layer, for weights w on all its calls. A request, a choice or a change costs at most p, and the
relations say that the last number pays for k more. -/
theorem vault_own {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (u p : ℕ) (n1 : 1 ≤ n)
    (Rel₀ : ℕ → Finset Party → σ → σ → ℕ → Prop) (Rel : X → ℕ → View → σ → σ → ℕ → Prop)
    (less₀ : ∀ k k' C s s' w, k ≤ k' → Rel₀ k' C s s' w → Rel₀ k C s s' w) (less : ∀ x k k' v s s' w, k ≤ k' → Rel x k' v s s' w → Rel x k v s s' w)
    (ups₀ : ∀ z, (countJudge w).Still (Rel₀ · ∅ s₀ s₀) u (up z) (up z)) (ups : ∀ x v s s' z, (countJudge w).Still (Rel x · v s s') u (up z) (up z))
    (mark : ∀ P κ C i k s s' m, i ∉ C → Rel₀ (k + p) C s s' m →
      (countJudge w).J m ((code₀ P κ).mark i s) ((code₀ P κ).mark i s') fun a a' w => a.1 = a'.1 ∧ Rel₀ k (insert i C) a.2 a'.2 w)
    (step : ∀ x P κ (y : Wide.Call E) (m : Memory E) k s s' v left, ¬ y.isOra → Rel x (k + p) m.view s s' left →
      Spent w (message P (code x P κ) (extra x P) y (m, s, v)) left fun a left => ∃ s', Rel x k a.2.1.view a.2.2.1 s' left)
    (start : ∀ k, Rel₀ k ∅ s₀ s₀ k)
    (loads : ∀ C d k s s' m, Rel₀ (k + p) C s s' m → Spent w (load (picked d C) s) m fun a m => ∃ s', Rel a.1 k (picked d C, []) a.2.1 s' m)
    {B : Asker S E} {m : ℕ} (hB : Sends (isOra S) B m) :
    (vault S F n N rel ν up code₀ extra₀ code extra s₀ ok load).Own (isOra S) c B (11 * u + p * m) := by
  refine own_run (vault S F n N rel ν up code₀ extra₀ code extra s₀ ok load) (isOra S) (w := fun _ => p) le (fun k s m => match s with
      | .inl t => ∃ C s', #C < n ∧ t.2.2.1 = fresh C ∧ Rel₀ k C t.2.2.2 s' m
      | .inr t => ∃ s', Rel t.2.1.2 k t.2.2.2.1.view t.2.2.2.2.1 s' m) (b := 8 * u) (K := p * m) ?_ ?_ ?_
    (fun i => costs_sends (hB i) p fun _ _ => le_rfl) fun _ => ?_
  · rintro _ _ (_ | _) _ u
    exacts [fun ⟨C, s', a, b, r⟩ => ⟨C, s', a, b, less₀ _ _ _ _ _ _ u r⟩, fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ u r⟩]
  · rintro ((x | d) | c) k (⟨b, κ, _, s⟩ | ⟨b, h, κ, m, s, v⟩) left hx
    · rintro ⟨C, s', few, rfl, r⟩
      refine spent_map (spent_map (marks ⟨F, n, N, .above κ.1.table⟩ (q := extra₀ _) (q' := extra₀ ⟨F, n, N, .above κ.1.table⟩) (j := countJudge w) (Rel := Rel₀) less₀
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
    exacts [trivial, trivial, r.elim fun s' r => Whole.costs_map (Spent.costs (Judge.Still.forges (j := countJudge w)
      (T := (Rel h.2 · m.view s s')) (fun _ _ _ => less _ _ _ _ _ _ _) (ups _ _ _ _) _ o _ 0 left (by simpa using r)))]
  · have := start (8 * u + p * m + 3 * u)
    rw [show 11 * u + p * m = 8 * u + p * m + 3 * u by omega]
    exact spent_map (spent_map (Spent.bind (Judge.Still.start (j := countJudge w) (T := (Rel₀ · ∅ s₀ s₀))
      (fun _ _ _ => less₀ _ _ _ _ _ _) ups₀ (8 * u + p * m) _ this)
      (P' := fun (a : _ × Dealt × Memory E × σ) k => a.2.2 = (fresh ∅, s₀) ∧ Rel₀ (8 * u + p * m) ∅ s₀ s₀ k) fun _ _ ⟨_, v⟩ _ _ => ⟨rfl, v.2⟩)
      (P' := fun (a : _ × Dealt × Memory E × σ) k => a.2.2 = (fresh ∅, s₀) ∧ Rel₀ (8 * u + p * m) ∅ s₀ s₀ k) fun _ _ u => u)
      fun ⟨_, _, _⟩ _ ⟨u, v⟩ => by cases u; exact ⟨∅, s₀, n1, rfl, v⟩
end
/-- The price of a request that is no oracle call, from codes that follow each other under a count. -/
theorem message_spent {w : Q → ℕ} {P : Setting E} {c : Wide.Code R E σ} {q : Extra R E σ} {Rel : ℕ → View → σ → σ → ℕ → Prop} {ρ : Rates}
    (h : Follows (countJudge w) c c Rel ρ) (value : ∀ v e, Wide.Moves (countJudge w) Rel v 0 (c.value e) (c.value e)) {a b p : ℕ}
    (before : ∀ x m, Goes (countJudge w) Rel (Memory.view m) a (q.before x m) (q.before x m))
    (after : ∀ x m, Goes (countJudge w) Rel (Memory.view m) b (q.after x m) (q.after x m))
    (price : b + (128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g) + a ≤ p) (y : Wide.Call E) (m : Memory E) (k s s' v left) (hy : ¬ y.isOra)
    (r : Rel (k + p) m.view s s' left) :
    Spent w (message P c q y (m, s, v)) left fun a left => ∃ s', Rel k a.2.1.view a.2.2.1 s' left :=
  Spent.mono (message_follows (P := P) h value y (before y) (after y) m k s s' v left
    (h.less _ _ _ _ _ _ (by rw [Rates.of, if_neg hy]; omega) r)) fun _ _ ⟨b, v⟩ => ⟨b.2.2.1, v.2.2.2⟩

/-! ## Layers that load the pads and values of picked pairs -/
section
variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool)
  {up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)} {code : Setting E → Dealt → Wide.Code (Two R Table'.Ans) E σ}
  {extra : Setting E → Extra (Two R Table'.Ans) E σ} {s₀ : σ} {ok : σ → Prop} {enter : Gate.Values → σ → Prog (Q ⊕ Table') (Two R Table'.Ans) σ}
  {up' : (z : Top) → Prog (Q' ⊕ Table') (Two R' Table'.Ans) (z.Ans engine)} {code' : Setting E → Dealt → Wide.Code (Two R' Table'.Ans) E σ'}
  {extra' : Setting E → Extra (Two R' Table'.Ans) E σ'} {s₀' : σ'} {ok' : σ' → Prop}
  {enter' : Gate.Values → σ' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) σ'}
/-- The first cache at the table g. -/
def cacheOf (g : (z : Table') → z.Ans) (K : Picked) : Cache := fun e => (valuesOf g K e).getD 0
/-- At a fixed table the load gives the pads and values of this table. -/
theorem law_load {τ : Type} (K : Picked) (s : σ) (g) (H : (x : Q) → τ → PMF (R x × τ)) (t) :
    lawWith (beside g H) (padsAt K >>= fun W => valuesAt K >>= fun v => (W, ·, fun e => (v e).getD 0) <$> enter v s) t =
      (lawWith (beside g H) (enter (valuesOf g K) s) t).map fun r => ((padsOf g K, r.1, cacheOf g K), r.2) := by
  rw [lawWith_seq, law_padsAt, PMF.pure_bind, lawWith_seq, law_valuesAt, PMF.pure_bind, lawWith_map]; rfl
/-- Two such layers. After the change the layers with no change run on the covered tables. -/
theorem loaded_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g g' : (z : Table') → z.Ans) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop) (plain : ∀ W z, (up z).via (ahead (written W)) = up z)
    (plain' : ∀ W z, (up' z).via (ahead (written W)) = up' z)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (early : ∀ P κ, Early (code P κ) (extra P) (simJudge (beside g M.host) (beside g' M'.host)) (code' P κ) (extra' P) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → let K := picked d C
      (simJudge (beside g M.host) (beside g' M'.host)).J w (enter (valuesOf g K) s) (enter' (valuesOf g' K) s') fun a a' w => ∀ h κ p,
        let L := M.under (Wide.Steady.vault (named F h) n N rel Table'.law up code extra s₀ ok) (covered g K)
        let L' := M'.under (Wide.Steady.vault (named F h) n N rel Table'.law up' code' extra' s₀' ok') (covered g' K)
        val L.host L.fin p ((κ, fresh C K, a, cacheOf g K), w.1) ≤ val L'.host L'.fin p ((κ, fresh C K, a', cacheOf g' K), w.2)) (B) :
    (M.under (loaded S F n N rel up code extra s₀ ok enter) g).worth B ≤
      (M'.under (loaded S F n N rel up' code' extra' s₀' ok' enter') g').worth B := by
  refine vault_le S F n N rel M M' g g' e e' n1 zero Rel ups early start (fun C d s s' w few r G G' l => ?_) B
  refine (congrArg (avg · G) (law_load ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (law_load ..)).symm)
  rw [avg_map, avg_map]
  refine loads C d s s' w few r _ _ fun a b u => l _ _ fun h κ p => ?_
  exact (Wide.Steady.under_ahead _ n N rel M _ (plain _) g p _).trans_le ((u h κ p).trans_eq
    (Wide.Steady.under_ahead _ n N rel M' _ (plain' _) g' p _).symm)
theorem loaded_profile {o' : Q → Bool} {c : ℕ → ℕ} (h : ∀ P m s v z k, Weigh o' k (((extra P).reads m s v).oracle P m z) (c k)) :
    (loaded S F n N rel up code extra s₀ ok enter).Profile (isOra S) o' c :=
  vault_profile S F n N rel (fun P m s z k => h P m s 0 z k) fun W P m s v z k => by
    have := weigh_ahead (written W) (h P m s v z k)
    rwa [oracle_via] at this
/-- The own calls below such a layer, for weights w on the calls below. -/
theorem loaded_own {w : Q → ℕ} {c : Q → Bool} (le : ∀ y, (c y).toNat ≤ w y) (u p : ℕ) (n1 : 1 ≤ n) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (less : ∀ k k' v s s' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w) (more : ∀ k v s s' w w', w ≤ w' → Rel k v s s' w → Rel k v s s' w')
    (ups : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') u (up z) (up z))
    (mark : ∀ P κ i, Wide.Moves (countJudge (sided w 0)) Rel (fun _ => none, []) p ((code P κ).mark i) ((code P κ).mark i))
    (step : ∀ P κ (y : Wide.Call E) (m : Memory E) k s s' v left, ¬ y.isOra → Rel (k + p) m.view s s' left →
      Spent (sided w 0) (message P (code P κ) (extra P) y (m, s, v)) left fun a left => ∃ s', Rel k a.2.1.view a.2.2.1 s' left)
    (start : ∀ k, Rel k (fun _ => none, []) s₀ s₀ k)
    (loads : ∀ K v k s s' m, Rel (k + p) (fun _ => none, []) s s' m → Spent (sided w 0) (enter v s) m fun a m => ∃ s', Rel k (K, []) a s' m)
    {B : Asker S E} {m : ℕ} (hB : Sends (isOra S) B m) :
    (loaded S F n N rel up code extra s₀ ok enter).Own (isOra S) (onBelow c) B (11 * u + p * m) := by
  refine vault_own S F n N rel (w := sided w 0) (by rintro (x | z); exacts [le x, le_rfl]) u p n1 (fun k _ => Rel k (fun _ => none, []))
    (fun _ => Rel) (fun _ _ _ => less _ _ _) (fun _ => less) (ups _ _ _) (fun _ => ups) (fun P κ _ i k s s' m _ => mark P κ i k s s' m)
    (fun W P κ y m k s s' v left hy r => ?_) start (fun C d k s s' m r => ?_) hB
  · rw [← message_via]; exact spent_ahead _ (step P κ y m k s s' v left hy r)
  · have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
    have a : (countJudge (sided w 0)).Still (· ≤ ·) 0 (padsAt (R := R) (picked d C)) (padsAt (picked d C)) :=
      still_everywhere le fun _ => .elim (.pure le _) fun _ => (Wide.side_free w _).map _
    have b : (countJudge (sided w 0)).Still (· ≤ ·) 0 (valuesAt (R := R) (picked d C)) (valuesAt (picked d C)) :=
      still_everywhere le fun _ => .elim (.pure le _) fun _ => (Wide.side_free w _).map _
    exact Spent.bind (a m m le_rfl) fun W m' ⟨_, u⟩ => Spent.bind (b m m' u.2) fun v m'' ⟨_, u⟩ =>
      spent_map (loads (picked d C) v k s s' m'' (more _ _ _ _ _ _ u.2 r)) fun _ _ u => u
end
end Graupel.Adaptive.After.Steady
