import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyCalls
import Ml87.Glaze.Centred.Game.Proof.Pool.LateHop
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyShape` at the constants of ML-DSA-87.
/-! # The law of one call of the lower layers -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))

theorem law_coin (x : CoinOp Γ) (t : LowSt Γ) : ∀ r ∈ (low C (.inl x) t).support, r.2.2.2 = t.2.2 := by
  let c : PadOp Γ ⊕ Rest Γ → ℕ := Sum.elim 0 1
  have part (p id i n) : Paid c (part (R := Rest.Ans (Γ := Γ)) C p id i n) 0 :=
    Late.paid_map (Late.paid_members0 fun _ => Late.paid_call le_rfl)
  have paid : Paid c (coinLayer (R := Rest.Ans) C true (.inl x) t.1) 0 := by
    cases x <;> unfold coinLayer <;> (try unfold cell) <;> repeat' first
      | exact Late.paid_pure _ _ | exact part .. | exact Late.paid_call le_rfl | exact Late.paid_sample _ _
      | refine Late.paid_elim ?_ fun _ => ?_ | refine Late.paid_ite ?_ ?_ | refine Late.paid_each0 fun _ => ?_ | refine Late.paid_map ?_
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨_, -, e⟩ := Paid.inv (h := lateBase C true true) (Inv := fun n b => n = 0 ∧ b.2 = t.2.2) (fun x b n le ⟨n0, e⟩ r hr => by
    rcases x with x | x
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨by omega, e⟩
    · exact absurd (le.trans n0.le) (by simp [c])) paid ⟨rfl, rfl⟩ y hy
  exact e

/-- The tables of a state. -/
structure Is (t : LowSt Γ) (names : Name Γ → Option B32) (table : Point Γ → Option Dig) (made : Name Γ → Option (Ext × Dig))
    (T : Tab (Ora₂.Ans (Γ := Γ))) : Prop where
  names : t.sec.names = names
  table : t.sec.table = table
  made : t.sec.made = made
  toss : t.toss.table = T
/-- The law of the state after a call that fits, and of the mark whether the call is stale. -/
inductive Shape (K : Set Dig) (t : LowSt Γ) : LowOp Γ → PMF (LowSt Γ × Prop) → Prop
  | still {y p} : (∀ r ∈ p.support, Is r.1 t.sec.names t.sec.table t.sec.made t.toss.table ∧ ¬ r.2) → Shape K t y p
  | ask {z} {g : Dig → LowSt Γ × Prop} : t.sec.table z = none →
      (∀ d, Is (g d).1 t.sec.names (update t.sec.table z (some d)) t.sec.made t.toss.table ∧ ((g d).2 ↔ d ∈ K ∪ Digs t)) →
      Shape K t (.inr (.inr (.inl (.ask z)))) ((Common.unif Dig).map g)
  | make {h x} {g : Dig → LowSt Γ × Prop} :
      (∀ d, Is (g d).1 t.sec.names t.sec.table (update t.sec.made h (some (x, d))) t.toss.table ∧ ((g d).2 ↔ d ∈ K ∪ Digs t)) →
      Shape K t (.inr (.inr (.inl (.make h x)))) ((Common.unif Dig).map g)
  | shows {h x d} {g : B32 → LowSt Γ × Prop} : t.sec.names h = none → t.sec.made h = some (x, d) →
      (∀ a, Is (g a).1 (update t.sec.names h (some a)) (update t.sec.table (h, x, a) (some d)) t.sec.made t.toss.table ∧
        ((g a).2 ↔ a ∈ Tried t h)) → Shape K t (.inr (.inr (.inl (.show h)))) ((Common.unif B32).map g)
  | read {z : Ora₂ Γ} {g : z.Ans → LowSt Γ × Prop} : t.toss.table z = none →
      (∀ v, Is (g v).1 t.sec.names t.sec.table t.sec.made (update t.toss.table z (some v)) ∧
        ((g v).2 ↔ ∃ d ∈ digestOf z v, d ∈ K ∪ Digs t)) → Shape K t (.inr (.inr (.inr (.ask z)))) (z.law.map g)
  | fix {id tr sn l size off} {g : Dig → LowSt Γ × Prop} :
      (∀ d, Is (g d).1 t.sec.names t.sec.table t.sec.made (update t.toss.table (.toss tr sn id l) (some d)) ∧ ((g d).2 ↔ d ∈ K ∪ Digs t)) →
      Shape K t (.inr (.inr (.inr (.fix id tr sn l size off)))) ((Common.unif Dig).map g)

theorem shape_read (K : Set Dig) (t : LowSt Γ) (z : Ora₂ Γ) (f : z.Ans × TossSt Γ → TossSt Γ) (hf : ∀ r, (f r).table = r.2.table) :
    Shape K t (.inr (.inr (.inr (.ask z)))) ((t.toss.read z).map fun r =>
      ((t.1, t.keys, t.sec, f r), t.toss.table z = none ∧ ∃ d ∈ digestOf z r.1, d ∈ K ∪ Digs t)) := by
  rw [TossSt.read, PMF.map_comp]
  rcases e : t.toss.table z with _ | v
  · rw [ro_none _ e, PMF.map_comp]
    exact .read e fun v => ⟨⟨rfl, rfl, rfl, hf _⟩, by simp⟩
  · rw [ro_some _ e, PMF.pure_map]
    refine .still fun r hr => ?_
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨⟨rfl, rfl, rfl, hf _⟩, by simp⟩
theorem shape (K : Set Dig) {y : LowOp Γ} {t : LowSt Γ} (hf : Fits y t) :
    Shape K t y ((low C y t).map fun r => (r.2, Stale K y t r)) := by
  rcases y with x | x | x | x
  · refine .still fun r hr => ?_
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have e := law_coin C x t w hw
    exact ⟨⟨congrArg (·.1.names) e, congrArg (·.1.table) e, congrArg (·.1.made) e, congrArg (·.2.table) e⟩, id⟩
  · refine .still fun r hr => ?_
    rw [low_key, PMF.map_comp] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
  · rw [low_sec, PMF.map_comp]
    cases x with
    | ask z =>
      rw [late_ask, secHost, PMF.map_comp]
      rcases e : t.sec.table z with _ | v
      · rw [Late.ro_new _ e, PMF.map_comp]
        exact .ask e fun v => ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [Stale, e]⟩
      · rw [ro_some _ e, PMF.pure_map]
        refine .still fun r hr => ?_
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [Stale, e]⟩
    | make h x => rw [late_make x hf.1 hf.2, PMF.map_comp]; exact .make fun d => ⟨⟨rfl, rfl, rfl, rfl⟩, .rfl⟩
    | «show» h =>
      obtain ⟨⟨x, d⟩, e⟩ := Option.ne_none_iff_exists'.1 hf.2
      rw [late_show hf.1, PMF.map_comp]
      exact .shows hf.1 e fun a => ⟨⟨rfl, by simp [SecSt.named, e], rfl, rfl⟩, .rfl⟩
    | seen =>
      rw [late_seen, PMF.pure_map]
      refine .still fun r hr => ?_
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
  · rw [low_toss, PMF.map_comp]
    cases x with
    | ask z =>
      cases z
      case link seed => rw [tossHost, PMF.map_comp]; exact shape_read K t _ _ fun _ => rfl
      case tossOut seed l n =>
        rw [tossHost]; split
        on_goal 1 => split_ifs
        · refine .still fun r hr => ?_
          rw [PMF.map_comp] at hr
          obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [Stale, digestOf]⟩
        all_goals exact shape_read K t _ (·.2) fun _ => rfl
      all_goals exact shape_read K t _ (·.2) fun _ => rfl
    | fix id tr sn l size off =>
      rw [tossHost]; split_ifs with c
      · rw [PMF.map_comp]; exact .fix fun d => ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [Stale, c.2]⟩
      · rw [PMF.pure_map]
        refine .still fun r hr => ?_
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun n => c ⟨rfl, n.1⟩⟩
    | ready _ seed ok =>
      rw [tossHost, PMF.pure_map]
      refine .still fun r hr => ?_
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

variable {C} {K : Set Dig}
/-- An invariant that reads the budget holds at the end of a run whose calls fit. -/
theorem Ok.inv {Inv : ℕ → LowSt Γ → Prop → Prop}
    (hi : ∀ y t f n p, Shape K t y p → price y t ≤ n → Inv n t f → ∀ r ∈ p.support, Inv (n - price y t) r.1 (f ∨ r.2))
    {p : Low Γ α} {t : LowSt Γ} {n : ℕ} {f : Prop} (hp : Ok C p t n) (hs : Inv n t f) :
    ∀ r ∈ (lawWith (watched C K) p (t, f)).support, ∃ m, Inv m r.2.1 r.2.2 := by
  induction p generalizing t n f with
  | ret a => intro r hr; exact ⟨n, by rwa [mem_lawWith_pure.1 hr]⟩
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b hl) hs r hb
  | ask y k ih =>
    intro r hr; obtain ⟨w, hw, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact ih v.1 (hp.2.2 v hv) (hi y t f n _ (shape C K hp.1) hp.2.1 hs _ ((PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩)) r hb
/-- A potential that rises by at most `δ` for each unit of the price. -/
theorem Ok.potential {Inv : ℕ → LowSt Γ → Prop → Prop} {Ψ : LowSt Γ → Prop → ℝ≥0∞} {δ : ℝ≥0∞}
    (hi : ∀ y t f n p, Shape K t y p → price y t ≤ n → Inv n t f → ∀ r ∈ p.support, Inv (n - price y t) r.1 (f ∨ r.2))
    (hh : ∀ y t f n p, Shape K t y p → price y t ≤ n → Inv n t f → mean p (fun r => Ψ r.1 (f ∨ r.2)) ≤ Ψ t f + price y t * δ)
    {p : Low Γ α} {t : LowSt Γ} {n : ℕ} {f : Prop} (hp : Ok C p t n) (hs : Inv n t f) :
    mean (lawWith (watched C K) p (t, f)) (fun r => Ψ r.2.1 r.2.2) ≤ Ψ t f + n * δ := by
  induction p generalizing t n f with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) hs)
  | ask y k ih =>
    have sh := shape C K hp.1
    refine (mean_bind _ _ _).le.trans ?_
    rw [watched, mean_map]
    refine (mean_mono _ fun v hv => ih v.1 (hp.2.2 v hv)
      (hi y t f n _ sh hp.2.1 hs _ ((PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩))).trans ?_
    have := hh y t f n _ sh hp.2.1 hs
    rw [mean_map] at this
    rw [mean_add_const]
    refine (add_le_add_left this _).trans (le_of_eq ?_)
    rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.2.1]

end Glaze.Game.Hybrid.Links
