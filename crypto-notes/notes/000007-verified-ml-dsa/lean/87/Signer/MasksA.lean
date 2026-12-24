import Signer.Early
import Signer.MaskDef
import Orc.Octets
/-! The service for masks: comparisons, budgets, and values that are drawn early. -/
namespace MlDsa.Signer.Sd.Mk
open Skel Skel.Q Skel.Dist Classical
open Problems (Y)
open Cover (Rets)

section general
variable {X Z α β γ I : Type} [DecidableEq X] {R : Reg X Z}
theorem pv_map' (h : X → Z) (g : β → Rat) (P : Prog X Z α) (f : α → β) : pv h g (P.map f) = pv h (fun a => g (f a)) P :=
  pv_bind h g P _
theorem pv_nn (h : X → Z) {g : α → Rat} (hg : ∀ a, 0 ≤ g a) (P : Prog X Z α) : 0 ≤ pv h g P := by
  induction P with
  | ret x => exact hg x
  | ask x k ih => exact ih _
  | coin d k ih => exact E_nonneg _ ih
theorem pv_of_gives {h : X → Z} (g : α → Rat) {U : Prog X Z α} {a : α} (e : Gives h U a) : pv h g U = g a := by
  induction U with
  | ret b => exact congrArg g (Eq.symm e)
  | ask x k ih => exact ih _ e
  | coin d k ih => exact e.elim
theorem look_in {τ : Table X Z} {x : X} {y : Z} (h : look τ x = some y) : (x, y) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    unfold look at h
    split at h
    · next c => cases h; cases c; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem layer' [DecidableEq I] {μ : Dist (X → Z)} {D : Dist β} (e₀ : I → β) (T : I → β → Table X Z) {K : List I} (hn : K.Nodup)
    (hK : ∀ k ∈ K, ∀ F : (X → Z) → Rat, μ.E F = D.E fun b => μ.E fun h => F (over (T k b) h)) (F : (X → Z) → Rat) :
    μ.E F = (prodF (fun _ => D) e₀ K).E fun φ => μ.E fun h => F (over (K.flatMap fun k => T k (φ k)) h) := by
  induction K generalizing F with
  | nil => simp only [prodF, E_pure, List.flatMap_nil]; rfl
  | cons k K ih =>
    have hk := List.nodup_cons.1 hn
    simp only [prodF, E_bind, E_map, List.flatMap_cons, setAt_self, over_append]
    rw [hK k List.mem_cons_self F]
    refine E_congr _ fun b => ?_
    rw [ih hk.2 (fun j hj => hK j (List.mem_cons_of_mem _ hj)) fun h => F (over (T k b) h)]
    refine E_congr _ fun φ => E_congr _ fun h => ?_
    have : (K.flatMap fun j => T j (setAt φ k b j)) = K.flatMap fun j => T j (φ j) := by
      rw [List.flatMap_def, List.flatMap_def]
      exact congrArg _ (List.map_congr_left fun j hj => by rw [setAt_ne φ b fun (e : j = k) => hk.1 (e ▸ hj)])
    rw [this]
theorem layer_one' {uZ : List Z} (hY : Full uZ) (y0 : Z) {zs : List X} (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (F : (X → Z) → Rat) :
    (tabs uZ y0 zs).E F = (unif uZ).E fun y => (tabs uZ y0 zs).E fun h => F (over [(x, y)] h) := by
  rw [tabs_resample hY y0 hn hx F, E_comm]
  refine E_congr _ fun y => E_congr _ fun h => congrArg F ?_
  rw [over_cons]; rfl
theorem free_budget {Q A : Type} (P : Prog Q A α) : Prog.Budget (fun _ => 0) P 0 := by
  induction P with
  | ret x => trivial
  | ask x k ih => exact ⟨Nat.le_refl _, ih⟩
  | coin d k ih => exact fun b _ => ih b
/-- A mean of values is a mean over tables. -/
theorem val_mean {uZ : List Z} (hY : Full uZ) (D : Dist γ) (T : γ → QP R X Z Bool) (T' : QP R X Z Bool)
    (H : ∀ h, D.E (fun d => ev h ind (T d) R.v0) = ev h ind T' R.v0) : D.E (fun d => val uZ [] (T d)) = val uZ [] T' := by
  rw [← val_coin]
  have a := Quant.val_le (a := 1) (κ := 0) hY (by decide) (T := .coin D T) (T' := T') fun h => by
    rw [Rat.one_mul, Rat.add_zero]; exact le_of_eq' (H h)
  have b := Quant.val_le (a := 1) (κ := 0) hY (by decide) (T := T') (T' := .coin D T) fun h => by
    rw [Rat.one_mul, Rat.add_zero]; exact le_of_eq' (H h).symm
  rw [Rat.one_mul, Rat.add_zero] at a b
  exact Rat.le_antisymm a b
end general

variable {P β β' Γ I δ : Type} {G : Reg XQ Y}
theorem ev_served (h : XQ → Y) (pre : Nat → P → Orc β) (msk) (B : QP G (MQ P) MA Bool) (v : G.V) :
    ev h ind (served pre msk B) v = ev h (fun r => ind r.1) (B.via (svc pre msk) (fun _ => []) ⟨[], none, 0⟩) v :=
  ev_bind_ofProg h ind _ (fun a : Bool × MSt P β => .ret a.1) v
/-- Seeds that are related and masks that compare. -/
theorem served_le (h : XQ → Y) {pre : Nat → P → Orc β} {pre' : Nat → P → Orc β'} {msk : β → Nat → Orc (Nat → Int)}
    {msk' : β' → Nat → Orc (Nat → Int)} (Rb : β → β' → Prop)
    (hp : ∀ i p g g', (∀ b b', Rb b b' → g b ≤ g' b') → pv h g (pre i p) ≤ pv h g' (pre' i p))
    (hm : ∀ b b' j g, Rb b b' → j < 1024 → pv h g (msk b (7 * j)) ≤ pv h g (msk' b' (7 * j)))
    (B : QP G (MQ P) MA Bool) (v : G.V) : ev h ind (served pre msk B) v ≤ ev h ind (served pre' msk' B) v := by
  rw [ev_served, ev_served]
  refine Quant.ev_via_le h h (fun (t : MSt P β) (t' : MSt P β') => t.used = t'.used ∧ t.κ = t'.κ ∧ (∃ j, t.κ = 7 * j) ∧
    ∀ b, t.cur = some b → ∃ b', t'.cur = some b' ∧ Rb b b') (fun _ _ _ => rfl) (fun t t' q g g' k h0 hg => ?_)
    (fun _ => ind_nonneg _) (fun _ _ _ _ => Rat.le_refl) B ⟨rfl, rfl, ⟨0, rfl⟩, fun _ e => by cases e⟩ v
  obtain ⟨u, c, κ⟩ := t
  obtain ⟨u', c', κ'⟩ := t'
  obtain ⟨rfl, rfl, ⟨j, rfl⟩, hc⟩ : u = u' ∧ κ = κ' ∧ (∃ j, κ = 7 * j) ∧ ∀ b, c = some b → ∃ b', c' = some b' ∧ Rb b b' := k
  cases q with
  | xof p => exact hg _ _ _ ⟨rfl, rfl, ⟨j, rfl⟩, hc⟩
  | begin p =>
    simp only [svc]
    split
    · exact Rat.le_refl
    · rw [pv_map', pv_map']
      exact hp _ _ _ _ fun b b' r => hg _ _ _ ⟨rfl, rfl, ⟨0, rfl⟩, fun a e => ⟨b', rfl, by cases e; exact r⟩⟩
  | next =>
    cases c with
    | none => exact pv_nn h h0 _
    | some b =>
      obtain ⟨b', rfl, r⟩ := hc b rfl
      simp only [svc]
      split
      · next l =>
        rw [pv_map', pv_map']
        exact Rat.le_trans (pv_mono h (fun y => hg _ _ _ ⟨rfl, rfl, ⟨j + 1, by show 7 * j + 7 = _; omega⟩,
          fun a e => ⟨b', rfl, by cases e; exact r⟩⟩) _) (hm b b' j _ r (by omega))
      · exact Rat.le_refl

theorem served_cl {pre : Nat → P → Orc β} {msk : β → Nat → Orc (Nat → Int)} {a q m : Nat}
    (hp : ∀ i p, Prog.Budget (fun _ => 1) (pre i p) 0) (hm : ∀ b κ, Prog.Budget (fun _ => 1) (msk b κ) a)
    {B : QP G (MQ P) MA Bool} (hq : B.Budget MQ.isXof 0 q) (hn : B.Budget MQ.isNext 0 m) :
    (served pre msk B).Budget (fun _ => 1) 0 (q + a * m) := by
  refine (QP.Budget.via _ (fun t c => ?_) (hq.add (hn.scale a)) _).map _
  cases c with
  | xof p => exact ⟨Nat.le_add_right _ _, fun _ => trivial⟩
  | begin p =>
    simp only [svc]
    split
    · exact fun b _ => b.elim
    · exact (Orc.budget_map (hp _ _) _).mono (Nat.zero_le _)
  | next =>
    simp only [svc]
    split
    · split
      · exact (Orc.budget_map (hm _ _) _).mono (by simp [MQ.isXof, MQ.isNext])
      · exact fun b _ => b.elim
    · exact fun b _ => b.elim
theorem served_q {pre : Nat → P → Orc β} {msk : β → Nat → Orc (Nat → Int)} {s : Nat} {B : QP G (MQ P) MA Bool}
    (hs : B.Budget (fun _ => 0) 1 s) : (served pre msk B).Budget (fun _ => 0) 1 s :=
  (QP.Budget.via _ (fun _ _ => free_budget _) hs _).map _
theorem mskS_budget (y : Y) (κ : Nat) : Prog.Budget (fun _ => 1) (mskS y κ) 70 :=
  Orc.budget_map (Orc.budget_map (Orc.budget_mapM (k := 10) (fun _ => Orc.budget_hash _ _ 640) (List.range 7)) _) _

/-- Seeds from a store, at places that are new for each call. -/
theorem early_pre {μ : Dist Γ} {D : Dist β} {ok : I → Prop} {get : Γ → I → β} {set : Γ → I → β → Γ} (H : Places μ D ok get set)
    (h : XQ → Y) (msk : β → Nat → Orc (Nat → Int)) (ix : Nat → P → I) (used : List P → I → Prop) {n : Nat}
    (new : ∀ l p, p ∉ l → l.length < n → ok (ix l.length p) ∧ ¬ used l (ix l.length p) ∧ used (p :: l) (ix l.length p))
    (grow : ∀ l p j, used l j → used (p :: l) j) {B : QP G (MQ P) MA Bool} (hn : B.Budget MQ.isBegin 0 n) (v : G.V) :
    μ.E (fun Φ => ev h ind (served (fun i p => .ret (get Φ (ix i p))) msk B) v) =
      ev h ind (served (fun _ _ => .coin D .ret) msk B) v := by
  simp only [ev_served]
  refine early H h (fun Φ => svc (fun i p => .ret (get Φ (ix i p))) msk) _ (fun t => used t.used)
    (fun t m => t.used.length + m ≤ n) MQ.isBegin (fun t m m' a b => by omega) (fun t q m k => ?_) _ B hn (by simp) v
  cases q with
  | xof p => exact .inl ⟨.ask p fun y => .ret (.inl y, t), fun _ => ⟨by simpa [MQ.isBegin] using k, fun _ a => a⟩,
      fun _ _ => rfl, fun _ => rfl⟩
  | begin p =>
    by_cases c : p ∈ t.used
    · exact .inl ⟨Prog.fail, Cover.rets_fail _, fun _ _ => by simp only [svc, if_pos c], fun _ => by simp only [svc, if_pos c]⟩
    · have k' : t.used.length + (1 + m) ≤ n := k
      obtain ⟨a, b, d⟩ := new t.used p c (by omega)
      refine .inr ⟨ix t.used.length p, fun y => .ret (.inr fun _ => 0, ⟨p :: t.used, some y, 0⟩), a, b,
        fun y => ⟨⟨by show (p :: t.used).length + m ≤ n; rw [List.length_cons]; omega, fun j => grow _ p j⟩, d⟩,
        fun _ _ => by simp only [svc, if_neg c]; rfl, fun _ => by simp only [svc, if_neg c]; rfl⟩
  | next =>
    refine .inl ⟨svc (fun _ _ => .coin D .ret) msk t .next, ?_, fun _ _ => rfl, fun _ => rfl⟩
    have k' : t.used.length + (0 + m) ≤ n := k
    simp only [svc]
    split
    · split
      · exact Cover.rets_map _ fun _ => ⟨by show t.used.length + m ≤ n; omega, fun _ a => a⟩
      · exact Cover.rets_fail _
    · exact Cover.rets_fail _

/-- Masks from a store with a place for each call and attempt. -/
theorem early_msk {n : Nat} {μ : Dist Γ} {D : Dist δ} {ok : Fin (n + 1) × Nat → Prop} {get : Γ → _ → δ} {set : Γ → _ → δ → Γ}
    (H : Places μ D ok get set) (hok : ∀ i j, j < 1024 → ok (i, j)) (h : XQ → Y) (mk : δ → Nat → Int)
    {B : QP G (MQ P) MA Bool} (hn : B.Budget MQ.isBegin 0 n) (v : G.V) :
    μ.E (fun Φ => ev h ind (served (fun i _ => .ret (Fin.ofNat (n + 1) i)) (fun i κ => .ret (mk (get Φ (i, κ / 7)))) B) v) =
      ev h ind (served (fun i _ => .ret (Fin.ofNat (n + 1) i)) (fun _ _ => .coin D fun b => .ret (mk b)) B) v := by
  simp only [ev_served]
  refine early H h (fun Φ => svc (fun i _ => .ret (Fin.ofNat (n + 1) i)) fun i κ => .ret (mk (get Φ (i, κ / 7)))) _
    (fun t k => k.1.val + 1 < t.used.length ∨ k.1.val + 1 = t.used.length ∧ 7 * k.2 < t.κ)
    (fun t m => t.used.length + m ≤ n ∧ (∃ j, t.κ = 7 * j) ∧ ∀ b, t.cur = some b → b.val + 1 = t.used.length) MQ.isBegin
    (fun t m m' a b => ⟨by omega, b.2⟩) (fun t q m k => ?_) _ B hn ⟨by simp, ⟨0, rfl⟩, fun _ e => by cases e⟩ v
  cases q with
  | xof p => exact .inl ⟨.ask p fun y => .ret (.inl y, t), fun _ => ⟨⟨by simpa [MQ.isBegin] using k.1, k.2⟩, fun _ a => a⟩,
      fun _ _ => rfl, fun _ => rfl⟩
  | begin p =>
    have k' : t.used.length + (1 + m) ≤ n := k.1
    refine .inl ⟨svc (fun i _ => .ret (Fin.ofNat (n + 1) i)) (fun _ _ => .coin D fun b => .ret (mk b)) t (.begin p), ?_,
      fun _ _ => rfl, fun _ => rfl⟩
    simp only [svc]
    split
    · exact Cover.rets_fail _
    · refine ⟨⟨by show (p :: t.used).length + m ≤ n; rw [List.length_cons]; omega, ⟨0, rfl⟩, fun b e => ?_⟩, fun j a => ?_⟩
      · cases e
        show t.used.length % (n + 1) + 1 = (p :: t.used).length
        rw [Nat.mod_eq_of_lt (by omega), List.length_cons]
      · exact .inl (by show _ < (p :: t.used).length; rw [List.length_cons]; omega)
  | next =>
    obtain ⟨u, c, κ⟩ := t
    obtain ⟨k1, ⟨j, rfl⟩, k3⟩ : u.length + (0 + m) ≤ n ∧ (∃ j, κ = 7 * j) ∧ ∀ b, c = some b → b.val + 1 = u.length := k
    cases c with
    | none => exact .inl ⟨Prog.fail, Cover.rets_fail _, fun _ _ => rfl, fun _ => rfl⟩
    | some b =>
      have e := k3 b rfl
      by_cases l : 7 * j < 7168
      · refine .inr ⟨(b, j), fun y => .ret (.inr (mk y), ⟨u, some b, 7 * j + 7⟩), hok _ _ (by omega),
          fun a => by dsimp only at a; omega,
          fun y => ⟨⟨⟨by show u.length + m ≤ n; omega, ⟨j + 1, by show 7 * j + 7 = _; omega⟩, k3⟩, fun i a => ?_⟩,
            .inr ⟨e, by show 7 * j < 7 * j + 7; omega⟩⟩, fun _ _ => ?_, fun _ => ?_⟩
        · dsimp only at a ⊢; omega
        · simp only [svc, if_pos l, Nat.mul_div_cancel_left j (show 0 < 7 by decide)]; rfl
        · simp only [svc, if_pos l]; rfl
      · exact .inl ⟨Prog.fail, Cover.rets_fail _, fun _ _ => by simp only [svc, if_neg l], fun _ => by simp only [svc, if_neg l]⟩
end MlDsa.Signer.Sd.Mk
