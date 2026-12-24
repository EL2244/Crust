import ExactSeeds.Prep.Statement.Hidden
import ExactSeeds.Proof.BatchRounds
/-! # The preparation shows no value without results and spoils -/
noncomputable section
namespace ExactSeeds.Prep.Proof
open Classical Finset Function ExactSeeds.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (User Hash user adversary)
open scoped BigOperators ENNReal

theorem blind : Blind := fun G _ M N L B A ρ s v v' hid car made out => by
  refine congrArg (fun z : G.Func => (pure z : Prog G.Hash (Hash.Ans G) G.Func)) ?_
  simp only [bare, Option.map_map]
  congr 1
  funext i n
  cases s.stand i n <;> rfl

namespace Hide
/-- Two hosts whose answers keep a relation give one view to each program that makes no marked call. -/
theorem mean_rel {Q α σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    {Rel : σ → σ' → Prop} {bad : Q → Bool} (step : ∀ x, bad x = false → ∀ u u', Rel u u' → ∀ F F',
      (∀ a w w', Rel w w' → F (a, w) = F' (a, w')) → mean (h x u) F = mean (h' x u') F')
    (φ : α → ℝ≥0∞) (p : Prog Q R α) (hp : p.Calls bad 0) {u u'} (r : Rel u u') :
    (mean (lawWith h p u) fun z => φ z.1) = mean (lawWith h' p u') fun z => φ z.1 := by
  induction p generalizing u u' with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b (hp b) r)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have b : bad x = false := by have := hp.1; cases e : bad x <;> simp_all
    exact step x b u u' r _ _ fun a w w' r => ih a (by simpa using hp.2 a) r

variable {G : Setting} [G.Chosen]
def mute : G.Stand → G.Stand | .passed _ => .over | y => y
def plain (R : G.Record) : G.Record := { R with car := 0 }
def tags (m : (k : G.S) → G.Out k → Option (Option G.Address × (G.kind k).P)) (k : G.S) (o : G.Out k) := (m k o).map (·.1)
/-- The states agree but for carried values, values of outputs and results. -/
structure Like (s s' : G.Func) : Prop where
  rest : s' = { s with stand := s'.stand, records := s'.records, made := s'.made }
  stand : ∀ i n, mute (s.stand i n) = mute (s'.stand i n)
  records : ∀ r, (s.records r).map plain = (s'.records r).map plain
  made : ∀ g, (s.made g).map tags = (s'.made g).map tags
variable {s s' : G.Func}
theorem plain_eq {R R' : G.Record} (h : plain R = plain R') : ∃ c, R' = { R with car := c } := by
  cases R; cases R'; cases h; exact ⟨_, rfl⟩
theorem Like.record (h : Like s s') (r) : (s.records r = none ∧ s'.records r = none) ∨
    ∃ R c, s.records r = some R ∧ s'.records r = some { R with car := c } := by
  have := h.records r
  cases e : s.records r <;> cases e' : s'.records r <;> rw [e, e'] at this <;> try cases this
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨c, rfl⟩ := plain_eq (Option.some.inj this)
    exact .inr ⟨_, c, rfl, rfl⟩
theorem Like.stands (h : Like s s') (i n) : s.stand i n = s'.stand i n ∨ (mute (s.stand i n) = .over ∧ mute (s'.stand i n) = .over) := by
  have := h.stand i n
  cases e : s.stand i n <;> cases e' : s'.stand i n <;> rw [e, e'] at this <;> simp_all [mute]
theorem Like.free (h : Like s s') (g) : s.made g = none ↔ s'.made g = none := by
  have := h.made g
  cases e : s.made g <;> cases e' : s'.made g <;> simp_all
theorem put_rel {β : Type} {f : β → β} {t t' : G.H → ℕ → β} (h : ∀ i n, f (t i n) = f (t' i n)) {y y'} (e : f y = f y') (i n j m) :
    f (Setting.put t i n y j m) = f (Setting.put t' i n y' j m) := by
  unfold Setting.put
  by_cases a : j = i
  · subst a
    by_cases b : m = n
    · simp only [b, update_self, e]
    · simp only [update_self, update_of_ne b, h]
  · simp only [update_of_ne a, h]
theorem update_rel {β γ : Type} {f : β → γ} {t t' : G.Dg → Option β} (h : ∀ r, (t r).map f = (t' r).map f) {y y'} (e : f y = f y')
    (r m) : (update t r (some y) m).map f = (update t' r (some y') m).map f := by
  by_cases a : m = r
  · simp only [a, update_self, Option.map_some, e]
  · simp only [update_of_ne a, h]
theorem Like.bare (h : Like s s') : bare s = bare s' := by
  rw [h.rest]
  simp only [Prep.bare]
  congr 1
  · exact funext fun i => funext fun n => h.stand i n
  · funext r
    rcases h.record r with ⟨a, b⟩ | ⟨R, c, a, b⟩ <;> rw [a, b] <;> rfl
  · funext g
    have := h.made g
    cases e : s.made g <;> cases e' : s'.made g <;> simp_all
end Hide
end ExactSeeds.Prep.Proof
