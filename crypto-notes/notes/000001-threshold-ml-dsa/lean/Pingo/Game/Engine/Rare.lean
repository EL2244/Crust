import Pingo.Game.Engine.Tools
import Pingo.Engine.Proof.Quiet
/-! Repeated bytes and clashes of names are rare. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open Pingo.Engine.Proof (Tb Clean clean_ro ro_extends ro_holds)
open scoped ENNReal
variable {G : Setting} {α : Type}

theorem rare_still {p : Prog G.Hash (Hash.Ans G) α} (hp : p.Calls (fun _ => true) 0) (T : Tb G) :
    ∀ r ∈ (lawWith (ro (Hash.law G)) p T).support, r.2 = T := by
  induction p with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw p k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) r hr
  | ask x k ih => exact absurd hp.1 (by simp)

theorem rare_once {p : Prog G.Hash (Hash.Ans G) α} {b : Bool} (hp : p.Calls (fun _ => true) b.toNat) {T : Tb G} (hc : Clean T)
    {k : ℕ} (hk : Tab.size T ≤ k) :
    mean (lawWith (ro (Hash.law G)) p T) (fun r => ind (¬ Clean r.2)) ≤ (k * b.toNat : ℕ) / Fintype.card G.Dg := by
  cases b with
  | false => exact mean_le _ fun r hr => by rw [rare_still hp T r hr, ind_neg (not_not.2 hc)]; exact zero_le
  | true =>
    induction p with
    | ret a => exact mean_le _ fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr, ind_neg (not_not.2 hc)]; exact zero_le
    | draw p f ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b))
    | ask x f ih =>
      refine (mean_bind _ _ _).le.trans (le_trans (mean_mono _ fun r _ => mean_le _ fun y hy => ?_)
        (by simpa using clean_ro hc hk x))
      rw [rare_still (hp.2 r.1) r.2 y hy]

theorem engine_calls (c : G.Call) (s : G.Real) : (engine c s).Calls (fun _ => true) c.hashes.toNat := by
  cases c with
  | hash z => exact ⟨le_rfl, fun _ => trivial⟩
  | draw i =>
    refine Prog.Calls.map ?_
    unfold Runs.draw
    split_ifs
    · exact fun _ => trivial
    · trivial
  | start i ν x =>
    simp only [engine]
    split_ifs
    · split
      · trivial
      · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  | reply i ν e =>
    simp only [engine]
    split
    · split_ifs
      · refine Prog.Calls.bind_le (a := 1) (b := 0) ?_ (fun o => ?_) le_rfl
        · unfold advance
          split
          · trivial
          · exact ⟨le_rfl, fun _ => trivial⟩
        · split <;> trivial
      · trivial
    · trivial
  | verdict i ν y =>
    simp only [engine]
    split
    · split_ifs <;> trivial
    · trivial
  | _ => trivial

theorem engine_name {i ν x} {s : G.Real} {T : Tb G} {r} (hr : r ∈ (lawWith (ro (Hash.law G)) (engine (.start i ν x) s) T).support)
    {a : G.Dg × G.Out} (e : r.1.1 = some a) : r.2 (.name x) = some a.1 := by
  simp only [engine] at hr
  split_ifs at hr
  · split at hr
    · obtain rfl := mem_lawWith_pure.1 hr; cases e
    · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      cases e
      exact ro_holds hy
  · obtain rfl := mem_lawWith_pure.1 hr; cases e

theorem engine_repeat (i : G.Party) (s : G.Real) (T : Tb G) {D : Set (G.Party × G.Nonce)} {d : ℕ} (hd : D.encard ≤ d) :
    mean (lawWith (ro (Hash.law G)) (engine (.draw i) s) T) (fun r => ind (∃ ν, r.1.1 = some ν ∧ (i, ν) ∈ D)) ≤
      d / Fintype.card G.Nonce := by
  simp only [engine, mean_lawWith_map]
  unfold Runs.draw
  split_ifs
  · simp only [mean_lawWith_map, mean_lawWith_sample, Option.some.injEq, exists_eq_left']
    exact mean_unif_set {ν | (i, ν) ∈ D} d
      ((Set.encard_le_encard_of_injOn (f := fun ν => (i, ν)) (fun _ h => h) fun _ _ _ _ e => (Prod.mk.inj e).2).trans hd)
  · simp [mean_lawWith_pure, ind]

/-- The record agrees with the table, and both are small. -/
structure Kept' (u : Watch G × G.Real × Tb G) (k d : ℕ) : Prop where
  names : ∀ y ∈ u.1.names, u.2.2 (.name y.1) = some y.2
  size : Tab.size u.2.2 ≤ k
  drawn : u.1.drawn.encard ≤ d

/-- The flag is set, or two calls gave one digest. -/
def Spoilt (u : Watch G × G.Real × Tb G) : Prop := u.1.bad ∨ ¬ Clean u.2.2

/-- The state after a step with the result `r` of the engine. -/
def rareAfter (c : G.Call) (w : Watch G) (r : (Call.Ans G c × G.Real) × Tb G) : Watch G × G.Real × Tb G :=
  (w.note c r.1.1, r.1.2, r.2)

theorem rare_mean (c : G.Call) (u : Watch G × G.Real × Tb G) (φ : Call.Ans G c × Watch G × G.Real × Tb G → ℝ≥0∞) :
    mean (watched (σ := G.Real × Tb G) G.real.answer c u) φ =
      mean (lawWith (ro (Hash.law G)) (engine c u.2.1) u.2.2) fun r => φ (r.1.1, rareAfter c u.1 r) :=
  (mean_map _ _ _).trans (mean_map _ _ _)

theorem Kept'.step {u : Watch G × G.Real × Tb G} {k d : ℕ} (h : Kept' u k d) {c : G.Call} {r}
    (hr : r ∈ (lawWith (ro (Hash.law G)) (engine c u.2.1) u.2.2).support) :
    Kept' (rareAfter c u.1 r) (k + c.hashes.toNat) (d + c.draws.toNat) ∧
      (¬ u.1.bad → Spoilt (rareAfter c u.1 r) → ¬ Clean r.2 ∨ ∃ i, ∃ e : c = .draw i, ∃ ν, HEq r.1.1 (some ν) ∧ (i, ν) ∈ u.1.drawn) := by
  have ext : ∀ z a, u.2.2 z = some a → r.2 z = some a :=
    lawWith_inv (h := ro (Hash.law G)) (Inv := fun T : Tb G => ∀ z a, u.2.2 z = some a → T z = some a)
      (fun _ _ hT _ hy z a e => ro_extends hy z a (hT z a e)) _ (fun _ _ e => e) r hr
  have size : Tab.size r.2 ≤ (k + c.hashes.toNat : ℕ) :=
    (ro_table_grows _ (engine_calls c u.2.1).law (fun _ => rfl) _ r hr).trans (by push_cast; exact add_le_add_left h.size _)
  have old : ∀ y ∈ u.1.names, r.2 (.name y.1) = some y.2 := fun y hy => ext _ _ (h.names y hy)
  have more : u.1.drawn.encard ≤ (d + c.draws.toNat : ℕ) := h.drawn.trans (by exact_mod_cast Nat.le_add_right _ _)
  have same : u.1.note c r.1.1 = u.1 → Kept' (rareAfter c u.1 r) (k + c.hashes.toNat) (d + c.draws.toNat) ∧
      (¬ u.1.bad → Spoilt (rareAfter c u.1 r) →
        ¬ Clean r.2 ∨ ∃ i, ∃ e : c = .draw i, ∃ ν, HEq r.1.1 (some ν) ∧ (i, ν) ∈ u.1.drawn) := fun e => by
    unfold rareAfter Spoilt
    rw [e]
    exact ⟨⟨old, size, more⟩, fun n s => .inl (s.resolve_left n)⟩
  cases c with
  | draw i =>
    rcases e : r.1.1 with _ | ν
    · exact e ▸ same (by rw [e]; rfl)
    · unfold rareAfter Spoilt
      rw [e]
      refine ⟨⟨old, size, ?_⟩, fun n s => s.elim (fun s => .inr ⟨i, rfl, ν, .rfl, s.resolve_left n⟩) .inl⟩
      exact (Set.encard_insert_le _ _).trans (by push_cast; exact add_le_add_left h.drawn _)
  | start i ν x =>
    rcases e : r.1.1 with _ | a
    · exact e ▸ same (by rw [e]; rfl)
    · have new := engine_name hr e
      unfold rareAfter Spoilt
      rw [e]
      refine ⟨⟨fun y hy => hy.elim (fun k => k ▸ new) (old y), size, more⟩, fun n s => .inl (s.elim (fun s hc => ?_) id)⟩
      obtain ⟨y, ne, hy⟩ := s.resolve_left n
      exact ne (Hash.name.inj (hc _ _ _ _ (old _ hy) new rfl))
  | _ => exact same rfl

theorem rare_run {p : Prog G.Call (Call.Ans G) α} {m n k d : ℕ} (hm : Law.Calls Call.hashes p m) (hn : Law.Calls Call.draws p n)
    {u : Watch G × G.Real × Tb G} (h : Kept' u k d) :
    mean (lawWith (watched (σ := G.Real × Tb G) G.real.answer) p u) (fun r => ind r.2.1.bad) ≤
      ind (Spoilt u) + ((n * (d + n) : ℕ) / Fintype.card G.Nonce + (m * (k + m) : ℕ) / Fintype.card G.Dg) := by
  induction p generalizing m n k d u with
  | ret a => exact (mean_pure _ _).le.trans (le_add_right (ind_mono .inl))
  | draw p f ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hm b hb) (hn b hb) h)
  | ask c f ih =>
    by_cases sp : Spoilt u
    · rw [ind_pos sp]; exact (mean_ind_le_one _ _).trans le_self_add
    rw [ind_neg sp, zero_add]
    refine (mean_bind _ _ _).le.trans ((rare_mean c u _).le.trans ?_)
    refine (mean_mono _ fun r hr => ih r.1.1 (hm.2 _) (hn.2 _) (h.step hr).1).trans ?_
    rw [mean_add_const]
    have bad : mean (lawWith (ro (Hash.law G)) (engine c u.2.1) u.2.2) (fun r => ind (Spoilt (rareAfter c u.1 r))) ≤
        (k * c.hashes.toNat : ℕ) / Fintype.card G.Dg + (d * c.draws.toNat : ℕ) / Fintype.card G.Nonce := by
      refine (mean_ind_mono _ fun r hr => (h.step hr).2 fun b => sp (.inl b)).trans ((mean_ind_or_le _ _ _).trans
        (add_le_add (rare_once (engine_calls c _) (not_not.1 fun b => sp (.inr b)) h.size) ?_))
      cases c with
      | draw i =>
        refine le_trans (mean_ind_mono _ ?_) (by simpa [Call.draws] using engine_repeat i u.2.1 u.2.2 h.drawn)
        rintro r - ⟨_, ⟨⟩, ν, e, hν⟩
        exact ⟨ν, eq_of_heq e, hν⟩
      | _ => exact mean_le _ fun r _ => by rw [ind_neg (by rintro ⟨_, ⟨⟩, -⟩)]; exact zero_le
    refine (add_le_add_left bad _).trans ?_
    have key : ∀ (a b m : ℕ), b ≤ m → ∀ N : ℝ≥0∞, (a * b : ℕ) / N + ((m - b) * (a + b + (m - b)) : ℕ) / N ≤ (m * (a + m) : ℕ) / N :=
      fun a b m hb N => by
        rw [← ENNReal.add_div, ← Nat.cast_add]
        refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
        simp only [Nat.add_sub_cancel_left]
        nlinarith [Nat.zero_le (b * b), Nat.zero_le (b * m)]
    refine le_trans (le_of_eq ?_) (add_le_add (key d _ n hn.1 _) (key k _ m hm.1 _))
    ring

theorem rare {G : Setting} {α : Type} (p : Prog G.Call (Call.Ans G) α) {Q N : ℕ} (hQ : Law.Calls Call.hashes p Q)
    (hN : Law.Calls Call.draws p N) : mean (G.real.law (p.serve watch {})) (fun r => ind r.2.bad) ≤
      N ^ 2 / Fintype.card G.Nonce + Q ^ 2 / Fintype.card G.Dg := by
  rw [Env.mean_law]
  refine mean_le _ fun s hs => ?_
  obtain ⟨t, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  refine (mean_lawWith_serve _ _ _ _ _ _).le.trans ?_
  rw [under_watch]
  refine (rare_run (k := 0) (d := 0) (u := ({}, ⟨t, none, fun _ _ => .unused⟩, fun _ => none)) hQ hN
    ⟨fun _ h => False.elim h, by simp [Tab.size, Tab.dom], by simp⟩).trans (le_of_eq ?_)
  rw [ind_neg fun h => h.elim id fun h => h fun _ _ _ _ e => nomatch e]
  simp [sq]
end Pingo.Game.Engine
