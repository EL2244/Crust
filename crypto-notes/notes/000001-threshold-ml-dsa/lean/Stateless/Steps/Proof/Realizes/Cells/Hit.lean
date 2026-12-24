import Stateless.Steps.Proof.Realizes.Cells.Base
/-! # Hidden salts

No answer reads a salt. While no two points gave one value, each call with a salt in it names at most one hidden salt, and the
table has at most `Q` such calls. -/
noncomputable section
namespace Stateless.Steps.Ops.Cells
open Classical Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)
variable {P : Setup} {Cl : Table P → B64 → Inst P → Prop}

/-- The points of coins. -/
def Coin : Pt P → Prop | .pub (.weights ..) | .pub (.point ..) => True | _ => False
theorem Coin.out : ∀ {y : Pt P}, Coin y → ∀ v, y.out v = none
  | .pub (.weights ..), _, _ | .pub (.point ..), _, _ => rfl
/-- The answer `r` sets the point `x`, and at most coins beside it. -/
def Sets (T : Table P) (x : Pt P) (r : Pt.Reply P x × Table P) : Prop :=
  (∀ v, T x = some v → r.1 = v) ∧ ∀ y, ¬ Coin y → r.2 y = update T x (some r.1) y
theorem sets_one {x : Pt P} {T : Table P} {r} (h : r ∈ (lawWith (ro (Pt.law P)) (call x) T).support) : Sets T x r := by
  rw [lawWith_call] at h
  exact ⟨(mem_ro _ h).2, fun y _ => by rw [(mem_ro _ h).1]⟩
theorem sets_two (x : Pt P) (c : Pt.Reply P x → Pt P) (hc : ∀ v, Coin (c v)) {T : Table P} {r}
    (h : r ∈ (lawWith (ro (Pt.law P)) (call x >>= fun v => call (c v) >>= fun _ => pure v) T).support) : Sets T x r := by
  obtain ⟨a, ha, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨b, hb, h⟩ := mem_lawWith_seq.1 h
  rw [lawWith_call] at ha hb
  obtain rfl := mem_lawWith_pure.1 h
  refine ⟨(mem_ro _ ha).2, fun y hy => ?_⟩
  show b.2 y = _
  rw [(mem_ro _ hb).1, update_of_ne (fun e : y = c a.1 => hy (e ▸ hc _)), (mem_ro _ ha).1]
theorem mem_step {x : Pt P} {T : Table P} {r} (h : r ∈ (lawWith (ro (Pt.law P)) x.step T).support) : Sets T x r := by
  cases x with
  | pub x =>
    cases x with
    | start s VP => exact sets_two (.pub (.start s VP)) (fun v => .pub (.weights VP v)) (fun _ => trivial) h
    | chain s V m => exact sets_two (.pub (.chain s V m)) (fun v => .pub (.point v)) (fun _ => trivial) h
    | _ => exact sets_one h
  | hs VP i =>
    simp only [Pt.step] at h
    by_cases hi : i = 0
    · simp only [if_pos hi] at h; exact sets_two (.hs VP i) (fun v => .pub (.weights VP v)) (fun _ => trivial) h
    · simp only [if_neg hi] at h; exact sets_two (.hs VP i) (fun v => .pub (.point v)) (fun _ => trivial) h
  | _ => exact sets_one h

/-- In a run that is not bad, no two points gave one value. -/
theorem base_inj (x : Base P) (β : Tabs P) (hβ : ¬ β.bad → Inj β.T) : ∀ r ∈ (base Cl x β).support, ¬ r.2.bad → Inj r.2.T := by
  intro r hr
  rcases x with x | x | x <;> obtain ⟨r, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  swap; · exact hβ
  swap; · exact hβ
  intro nb y y' v v' h e e' o o'
  obtain ⟨nb, nd, -⟩ : ¬ β.bad ∧ ¬ Dup β.T x r.1 ∧ Safe Cl r.2 := by simpa only [not_or, not_not] using nb
  obtain ⟨old, new⟩ := mem_step hs
  replace e := (new y fun c => by rw [c.out] at o; cases o).symm.trans e
  replace e' := (new y' fun c => by rw [c.out] at o'; cases o').symm.trans e'
  rcases hx : β.T x with _ | w
  · have fresh {y v} (hy : y ≠ x) (e : β.T y = some v) (o : y.out v = some h) (o' : x.out r.1 = some h) : False :=
      nd ⟨hx, h, o', .inl ⟨y, v, e, .inl o⟩⟩
    by_cases a : y = x <;> by_cases a' : y' = x
    · rw [a, a']
    · subst a; rw [update_self] at e; cases e; rw [update_of_ne a'] at e'; exact (fresh a' e' o' o).elim
    · subst a'; rw [update_self] at e'; cases e'; rw [update_of_ne a] at e; exact (fresh a e o o').elim
    · rw [update_of_ne a] at e; rw [update_of_ne a'] at e'; exact hβ nb _ _ _ _ _ e e' o o'
  · rw [old w hx, ← hx, update_eq_self] at e e'
    exact hβ nb _ _ _ _ _ e e' o o'

/-- The points with a salt in them. -/
def Salted : Pt P → Prop | .pub (.prover ..) | .pub (.start ..) | .pub (.chain ..) => True | _ => False
theorem Salted.facts : ∀ {y : Pt P}, Salted y → ¬ Coin y ∧ y.counts
  | .pub (.prover ..), _ | .pub (.start ..), _ | .pub (.chain ..), _ => ⟨id, rfl⟩
/-- The count of such points in the table. -/
def salted (T : Table P) : ℕ∞ := {y | Salted y ∧ T y ≠ none}.encard
theorem base_salted (x : Base P) (β : Tabs P) :
    ∀ r ∈ (base Cl x β).support, salted r.2.T ≤ salted β.T + (1 * (counted x).toNat : ℕ) := by
  intro r hr
  rcases x with x | x | x <;> obtain ⟨r, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  swap; · exact le_self_add
  swap; · exact le_self_add
  have old {y : Pt P} (hy : Salted y ∧ r.2 y ≠ none) (ne : y ≠ x) : Salted y ∧ β.T y ≠ none :=
    ⟨hy.1, by have := hy.2; rwa [(mem_step hs).2 y hy.1.facts.1, update_of_ne ne] at this⟩
  by_cases hx : Salted x
  · refine le_trans (Set.encard_le_encard (t := insert x {y | Salted y ∧ β.T y ≠ none}) fun y hy =>
      (eq_or_ne y x).imp_right (old hy))
      ((Set.encard_insert_le _ x).trans (by simp [counted, hx.facts.2, salted]))
  · exact (Set.encard_le_encard fun y hy => old hy fun e => hx (e ▸ hy.1)).trans le_self_add

/-- The point `y` names the hidden salt `u.1` and holds the value `u.2` in its place. -/
def Aims (L : Log P) (T : Table P) (y : Pt P) (u : Salt × B32) : Prop :=
  (∃ z V sh, y = .pub (.prover z V (some (u.2, sh))) ∧ L.names (.inl (z, V)) = some u.1) ∨
  (∃ VP, y = .pub (.start u.2 VP) ∧ L.names (.inr VP) = some u.1) ∨
  ∃ h m VP i, y = .pub (.chain u.2 h m) ∧ T (.hs VP i) = some h ∧ L.names (.inr VP) = some u.1
theorem Aims.salted {L : Log P} {T y u} (a : Aims L T y u) : Salted y := by
  rcases a with ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ <;> trivial
theorem Aims.unique {L : Log P} {T y u u'} (i : Inj T) (a : Aims L T y u) (a' : Aims L T y u') : u = u' := by
  obtain ⟨nm, s⟩ := u; obtain ⟨nm', s'⟩ := u'
  rcases a with ⟨_, _, _, rfl, e⟩ | ⟨_, rfl, e⟩ | ⟨_, _, _, _, rfl, t, e⟩ <;>
    rcases a' with ⟨_, _, _, c, e'⟩ | ⟨_, c, e'⟩ | ⟨_, _, _, _, c, t', e'⟩ <;> cases c
  iterate 2 cases e.symm.trans e'; rfl
  cases i _ _ _ _ _ t t' rfl rfl
  cases e.symm.trans e'; rfl
/-- The guesses of hidden salts in the table. -/
def guesses (L : Log P) (T : Table P) : Set (Salt × B32) := {u | ∃ y, T y ≠ none ∧ Aims L T y u}
theorem guesses_le (L : Log P) {T : Table P} (i : Inj T) : (guesses L T).encard ≤ salted T := by
  have pick (u : guesses L T) : ∃ y : {y | Salted y ∧ T y ≠ none}, Aims L T y u := by
    obtain ⟨u, y, hy, a⟩ := u; exact ⟨⟨y, a.salted, hy⟩, a⟩
  choose f hf using pick
  exact Function.Embedding.encard_le ⟨f, fun u u' e => Subtype.ext ((hf u).unique i (e ▸ hf u'))⟩

theorem _root_.Stateless.Steps.Ops.hit_bound : HitBound := fun P J held Cl _ _ _ e p t Q hp => by
  refine mean_hidden J held e p t (E := fun σ => ¬ σ.2.bad ∧ Hit σ.1.1 σ.2.T σ.2.C)
    (F := fun L T b C => if b then 0 else ∑' u : guesses L T, chance (.salt u.1.1) (· = u.1.2) C) (fun L T b => ?_) fun r hr => ⟨?_, ?_⟩
  · split_ifs
    exacts [Even.const _, Even.tsum fun u => even_chance _ _]
  · rintro ⟨nb, s, nm, hC, h⟩
    have : (nm, s) ∈ guesses r.1.2.1.1 r.2.T := by
      rcases h with ⟨y, V, sh, a, b⟩ | ⟨VP, a, b⟩ | ⟨h, m, VP, i, a, b⟩
      exacts [⟨_, a, .inl ⟨y, V, sh, rfl, b⟩⟩, ⟨_, a, .inr (.inl ⟨VP, rfl, b⟩)⟩, ⟨_, a, .inr (.inr ⟨h, m, VP, i, rfl, b⟩)⟩]
    rw [if_neg nb]
    refine le_trans ?_ (ENNReal.le_tsum (⟨_, this⟩ : guesses _ _))
    exact ((chance_some (E := (· = s)) hC).trans (ind_pos rfl)).ge
  · split_ifs with nb
    · exact zero_le
    have inj := lawWith_inv (Inv := fun β : Tabs P => ¬ β.bad → Inj β.T) base_inj _ (fun _ _ _ _ _ _ e => by cases e) r hr nb
    have few := lawWith_grows (μ := fun β : Tabs P => salted β.T) base_salted (both_cost J held e hp _).law _ r hr
    have : (guesses r.1.2.1.1 r.2.T).encard ≤ Q := (guesses_le _ inj).trans (by simpa [salted, St.init] using few)
    calc _ = ∑' _ : guesses r.1.2.1.1 r.2.T, (1 / 2 ^ 256 : ℝ≥0∞) :=
          tsum_congr fun u => (chance_none (z := .salt u.1.1) (if_pos trivial)).trans (mean_B32 _)
      _ = (guesses r.1.2.1.1 r.2.T).encard * (1 / 2 ^ 256) := ENNReal.tsum_set_const _ _
      _ ≤ Q / 2 ^ 256 := by
          rw [← mul_one_div (Q : ℝ≥0∞)]; gcongr; exact_mod_cast this
end Stateless.Steps.Ops.Cells
