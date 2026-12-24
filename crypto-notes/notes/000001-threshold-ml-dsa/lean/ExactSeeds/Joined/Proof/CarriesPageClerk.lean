import ExactSeeds.Joined.Proof.CarriesPageEngine
import ExactSeeds.Joined.Proof.CarriesPageTape
/-! # The calls of the second batch do not raise the worth -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Paging
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (User Hash Adv Both Call user adversary put front)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via middle)
open Page (Lasts Same Under Mild Soft Bounds ask_same ask_name ask_go went mem_under adversary_req note_gives handed mean_opens)
open scoped ENNReal

namespace Data
variable {D : Data}
theorem Θ_same (k : D.Keeper) {u u' : Under D.J D.h} (e : Same u.1.2 u'.1.2) : D.Θ k u' ≤ D.Θ k u := by
  unfold Θ Ψ
  split_ifs
  exacts [mean_mono _ fun o _ => calm (.of_eq rfl) (fun _ => rfl) (fun _ _ => id) e, le_rfl]
variable (D) in
/-- The list of inputs is `l`, and all books hold the first input while it is the only one. -/
def Tag (l : List D.S.E.Name) (k : D.Keeper) : Prop := k.names = l ∧ (l = [D.first] → ∀ j, ∀ B ∈ k.books j, B.x = D.first)
variable (D) in
/-- The worth, while the list of inputs is `l`. -/
def Θ' (l : List D.S.E.Name) (k : D.Keeper) (u : Under D.J D.h) : ℝ≥0∞ := if D.Tag l k then D.Θ k u else ⊤
variable {l : List D.S.E.Name} (k : D.Keeper)
theorem ask_bounds {x} (m : Soft x) : Bounds D.below (D.Θ' l k) (ask D.J D.h D.W x) fun _ => D.Θ' l k := fun u =>
  mean_le _ fun r hr => by
    unfold Θ'
    split_ifs
    exacts [Θ_same k (ask_same m u r hr), le_rfl]
theorem engine_bounds (c : D.S.E.Call) (ok : ∀ i x p, c ≠ .start i x p) :
    Bounds D.below (D.Θ' l k) (k.engine D.W c) fun r => D.Θ' l r.2 := fun u => by
  by_cases e : D.Tag l k
  swap
  · exact le_top.trans (if_neg e).ge
  refine le_trans (mean_mono _ fun r hr => ?_) ((engine_le k c (fun i x p e => absurd e (ok i x p)) u).trans (if_pos e).ge)
  obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
  exact (if_pos e).le
theorem ends_bounds (i n B out) (hB : l = [D.first] → B.x = D.first) : Bounds D.below (D.Θ' l k) (k.ends D.W i n B out) fun r => D.Θ' l r.2 := by
  have fold (xs : List (Protocol.Ask D.Γ.N (rule D.J D.h))) (h : ∀ x ∈ xs, Mild x) (y) :
      Bounds D.below (D.Θ' l k) (xs.foldlM (fun _ x => ask D.J D.h D.W (.plain x)) y) fun _ => D.Θ' l k := by
    induction xs generalizing y with
    | nil => exact .pure fun _ => le_rfl
    | cons x xs ih =>
      rw [List.foldlM_cons]
      exact (ask_bounds k (x := .plain x) (h x List.mem_cons_self)).bind fun _ => ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _
  refine (ask_bounds k (by exact trivial)).bind fun _ => (fold _ (fun x hx => ?_) _).bind fun _ => .pure fun u => ?_
  swap
  · by_cases e : D.Tag l k
    swap
    · exact le_top.trans (if_neg e).ge
    refine (if_pos ⟨e.1, fun c j B' h => ?_⟩).le.trans (if_pos e).ge
    have h : B' ∈ update k.books i ((k.books i).set n { B with out := out }) j := h
    by_cases d : j = i
    · subst d
      rw [update_self] at h
      exact (List.mem_or_eq_of_mem_set h).elim (e.2 c j B') fun d => d ▸ hB c
    · rw [update_of_ne d] at h
      exact e.2 c j B' h
  cases out with
  | none => cases hx
  | some o =>
    simp only [Option.elim_some, unused, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> trivial
theorem other_bounds {c : D.S.Calls} (ok : Other c) : Bounds D.below (D.Θ' l k) (clerk D.W c k) fun r => D.Θ' l r.2 := by
  have wait {t : Prop} [Decidable t] {i} {n : ℕ} {f : D.S.Book → D.G.Caller (rule D.J D.h) D.W (D.S.Answer × D.Keeper)}
      (hf : ∀ B, (l = [D.first] → B.x = D.first) → Bounds D.below (D.Θ' l k) (f B) fun r => D.Θ' l r.2) :
      Bounds D.below (D.Θ' l k) (if t then (k.books i)[n]?.elim (pure (.refused, k)) f else pure (.refused, k))
        fun r => D.Θ' l r.2 := by
    split
    · by_cases e : D.Tag l k
      swap
      · exact fun _ => le_top.trans (if_neg e).ge
      cases y : (k.books i)[n]?
      exacts [.pure fun _ => le_rfl, hf _ fun c => e.2 c i _ (List.mem_of_getElem? y)]
    · exact .pure fun _ => le_rfl
  rcases c with (z | z) | c
  · exact engine_bounds k _ (by rintro _ _ _ ⟨⟩)
  · exact ok.elim
  cases c <;> simp only [Other] at ok <;> simp only [clerk]
  case closeAttempt i x =>
    cases item (k.books i) x
    exacts [.pure fun _ => le_rfl, .map (ask_bounds k (by exact trivial))]
  case draw => exact (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨y, _⟩ => by cases y <;> exact .pure fun _ => le_rfl
  case verdict =>
    exact wait fun B hB => (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨_, k⟩ =>
      (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨_, k⟩ => ends_bounds k _ _ _ _ hB
  all_goals
    refine wait fun B hB => (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨y, k⟩ => ?_
    cases y
    exacts [ends_bounds k _ _ _ _ hB, .pure fun _ => le_rfl, .pure fun _ => le_rfl]

variable (D) in
/-- The same data, with another claim on whether the ideal game has a second batch. -/
@[reducible] def withBlank (b : Prop) : Data := { D with blank := b }
variable (D) in
/-- The list of inputs holds the first one alone, or also the second one. -/
def Named (k : D.Keeper) : Prop := D.Tag [D.first] k ∨ ∃ p ∈ D.ν, p.1 ∈ k.names
variable (D) in
/-- The worth of a state. The ideal game has no second batch while the list of inputs holds the first one alone. -/
def top (v : Right D.J D.h D.a) : ℝ≥0∞ := if D.Named v.1 then (D.withBlank (v.1.names = [D.first])).Θ v.1 v.2 else ⊤
abbrev host (D : Data) := right D.J D.h D.H D.E D.C 2 D.a D.s D.hid
theorem other_le {c : D.S.Calls} (ok : Other c) (v : Right D.J D.h D.a) : mean (D.host c v) (fun r => D.top r.2) ≤ D.top v := by
  by_cases n : D.Named v.1
  swap
  · exact le_top.trans (if_neg n).ge
  have tag : D.Tag v.1.names v.1 := ⟨rfl, fun c => n.elim (fun t => t.2 rfl) fun ⟨p, hp, m⟩ =>
    absurd (by simpa [c] using m) (D.apart p hp)⟩
  rw [top, if_pos n]
  refine (mean_map ..).le.trans (le_trans (mean_mono _ fun r _ => ?_)
    ((other_bounds (D := D.withBlank (v.1.names = [D.first])) (l := v.1.names) v.1 ok v.2).trans (if_pos tag).le))
  by_cases e : D.Tag v.1.names r.1.2
  · refine le_trans ?_ (if_pos e).ge
    have n' : D.Named r.1.2 := Or.imp (fun t : D.Tag [D.first] v.1 => t.1 ▸ e) (fun c => e.1 ▸ c) n
    rw [top]; dsimp only; rw [if_pos n', e.1]
  · exact le_top.trans (if_neg e).ge
/-- The ideal game gets the request of the batch. -/
theorem Θ_name {b : Prop} (hb : b) {u u' : Under D.J D.h}
    (e : u'.1.2 = { u.1.2 with batches := u.1.2.batches ++ [⟨secondOf D.x D.z, false, false, false⟩] }) :
    (D.withBlank False).Θ k u' ≤ (D.withBlank b).Θ k u := by
  unfold Θ Ψ
  by_cases p : D.Paged k.inner.pages
  swap
  · exact le_top.trans (if_neg p).ge
  refine (if_pos p).le.trans (le_trans (mean_mono _ fun o _ => ?_) (if_pos p).ge)
  by_cases c : (D.withBlank b).Kept o (k.inner.desk, u)
  swap
  · exact le_top.trans (if_neg c).ge
  obtain ⟨T, l, one, req, go, -, -⟩ := c.fine.batches
  have one : u.1.2.batches = T :: l := one
  have len : u.1.2.batches.length = 1 := c.fine.blank hb
  obtain rfl : l = [] := by simpa [one] using len
  have n : ¬ Next u.1.2 := by simp [Next, one]
  have n' : ¬ Next u'.1.2 := by simp [Next, e, one]
  have c' : (D.withBlank False).Kept o (k.inner.desk, u') := ⟨c.table, c.past, c.records, c.held,
    ⟨⟨T, [⟨secondOf D.x D.z, false, false, false⟩], by simp [e, one], req, go, le_rfl, by simp⟩, fun c => (n' c).elim,
      by rw [e]; exact c.fine.rest, fun _ => by rw [e]; exact c.fine.early n, False.elim⟩, fun _ => n'⟩
  rw [Φ, Φ, if_pos c, if_pos c', value, value]
  simp only [n, n', and_false, if_false, le_refl]
theorem start_le {i x rid} (ν : D.ν = some (x, rid)) (v : Right D.J D.h D.a) :
    mean (D.host (.inr (.start i x)) v) (fun r => D.top r.2) ≤ D.top v := by
  obtain ⟨k, u⟩ := v
  by_cases n : D.Named k
  swap
  · exact le_top.trans (if_neg n).ge
  refine mean_le _ fun r hr => ?_
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  clear hr
  simp only [clerk] at hy
  cases hq : D.S.request x (k.names.idxOf x) fun rid => k.number i <$> byName (k.books i) rid with
  | none => rw [hq] at hy; obtain rfl := mem_lawWith_pure.1 hy; exact le_rfl
  | some q =>
    rw [hq] at hy
    obtain ⟨⟨⟨a, k'⟩, u₁⟩, h₁, hy⟩ := mem_lawWith_seq.1 hy
    have both := engine_start (D := D.withBlank (k.names = [D.first])) k (D.S.holder i) x () ⟨rid, ν⟩ u ((a, k'), u₁) h₁
    obtain ⟨le, e⟩ := both
    dsimp only at le e hy
    subst e
    clear h₁
    rcases a with _ | ⟨rid', macs⟩
    · obtain rfl := mem_lawWith_pure.1 hy; exact le_rfl
    have other {l : List D.S.E.Name} (hl : x ∈ l) : l ≠ [D.first] := fun c => D.apart _ ν (by simpa [c] using hl)
    have fin {l : List D.S.E.Name} (hl : x ∈ l) {u₂ : Under D.J D.h} (h₂ : ∀ k₀ : D.Keeper, (D.withBlank False).Θ k₀ u₂ ≤
        (D.withBlank (k.names = [D.first])).Θ k₀ u₁) {k₀ : D.Keeper} {u₃ : Under D.J D.h} (s : Same u₂.1.2 u₃.1.2) (e : k₀.names = l)
        (i : k₀.inner = k'.inner ∨ k₀.inner = k.inner) : D.top (k₀, u₃) ≤ D.top (k, u₁) := by
      rw [top, top, if_pos n, if_pos (.inr ⟨_, ν, e ▸ hl⟩), show (k₀.names = [D.first]) = False from eq_false (e ▸ other hl)]
      refine ((Θ_same (D := D.withBlank False) k₀ s).trans (h₂ k₀)).trans ?_
      rcases i with i | i
      · exact le_of_eq_of_le (by unfold Θ; rw [i]) le
      · exact le_of_eq (by unfold Θ; rw [i])
    dsimp only at hy
    split_ifs at hy with m
    · rw [pure_bind] at hy
      obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      have h₂ (k₀ : D.Keeper) : (D.withBlank False).Θ k₀ u₁ ≤ (D.withBlank (k.names = [D.first])).Θ k₀ u₁ := by
        rw [show (k.names = [D.first]) = False from eq_false (other m)]
      have s := ask_same (by exact trivial) _ z hz
      split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
      exacts [fin m h₂ s rfl (.inl rfl), fin m h₂ s rfl (.inr rfl)]
    · obtain ⟨nil, books⟩ : D.Tag [D.first] k := n.resolve_right fun ⟨p, hp, c⟩ => m (by cases ν.symm.trans hp; exact c)
      obtain rfl : q = secondOf D.x D.z := by
        rw [List.idxOf_eq_length m, nil] at hq
        refine D.asks _ ν _ (fun n hn => ?_) q hq
        obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hn
        unfold Clerk.number
        cases y : (k.books i)[b]? with
        | none => rfl
        | some B => simp [nil, books rfl i B (List.mem_of_getElem? y)]
      obtain ⟨z₀, h₀, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨z₁, h₁, rfl⟩ := mem_lawWith_map.1 h₀
      obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      have h₂ (k₀ : D.Keeper) := Θ_name k₀ nil (ask_name _ _ z₁ h₁)
      have s := ask_same (by exact trivial) _ z hz
      split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
      exacts [fin (by simp) h₂ s rfl (.inl rfl), fin (by simp) h₂ s rfl (.inr rfl)]

end Data
end ExactSeeds.Joined.Proof.Carry.Paging
