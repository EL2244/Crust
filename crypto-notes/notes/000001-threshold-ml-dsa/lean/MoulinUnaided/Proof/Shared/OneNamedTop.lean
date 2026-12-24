import MoulinUnaided.Proof.Shared.OneNamedLaw
import MoulinUnaided.Proof.Whole.Committees.EndsPart
import MoulinUnaided.Proof.Whole.Committees.ToldCount
import MoulinUnaided.Proof.Whole.Committees.ToldPart
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.OnKeys
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
open Common.Hop (val)
open Shared.Gauss.Tool
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Shares Cross)
open MoulinUnaided.Whole.DigestLayer.Handed.Side (spare kept_tab left_tab whole_start)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {p₀ : P}
variable {last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool}
variable {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop} {view : ∀ x, Λ.σ x → View G It}
  {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop}

def Fresh (u : (Option P × All G It Λ) × Tab Λ.V) : Prop := u.1.1 = none → u.1.2 = ⟨[], ∅, Side.start Λ⟩
variable (p₀ A Y nb S Good view Has) in
def rest (u : (Option P × All G It Λ) × Tab Λ.V) : ℝ≥0∞ :=
  if u.1.1.isSome then spare A Y nb S Good view Has (lines (seen p₀ u))
  else if u.1.2 = ⟨[], ∅, Side.start Λ⟩ then ENNReal.ofReal ((n + 1) * nb ^ 2 / 2 ^ 512) else ⊤
variable (hG : G.Ok) (hA : ∀ p, (A p).Ok ∧ Splits (A p) B) (hY : Y.Ok B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hB
theorem kept_start (p T) : Handed.Kept A Y nb route S Good view Has ((p, ⟨[], ∅, Side.start Λ⟩), T) :=
  have h := whole_start (A := A) (Y := Y) (nb := nb) (route := placed route []) (p := p) hB
  ⟨⟨fun x => kept_tab (Γ := Λ.at x) T (h.kept x), h.split⟩, fun _ => nofun⟩
theorem spare_start (p T) : spare A Y nb S Good view Has (lines ((p, ⟨[], ∅, Side.start Λ⟩), T)) ≤
    ENNReal.ofReal ((n + 1) * nb ^ 2 / 2 ^ 512) := by
  have k₀ := kept_start (A := A) (Y := Y) (nb := nb) (route := fun _ _ => none) hB p T
  refine (sum_le_sum (g := fun _ => ENNReal.ofReal (nb ^ 2 / 2 ^ 512)) fun x _ => ?_).trans (le_of_eq ?_)
  · rw [Seeded.left, if_pos (k₀.whole.kept x), if_neg (by rintro (h | ⟨_, h, _⟩); exacts [h .nil, nomatch h]),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    simp [Side.start, Book.empty]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, ENNReal.ofReal_mul (by positivity),
      ← Nat.cast_succ, ENNReal.ofReal_natCast]
theorem early_stays {y : Handed.Call B Λ} {u : (Option P × All G It Λ) × Tab Λ.V} (c : u.1.1.isSome ∨ y.isOra) (e : u.1.1 = none) (keep p) :
    ∀ r ∈ ((starting B A Y nb route Λ keep p).law y (seen p₀ u)).support, r.2.1.2 = u.1.2 := by
  intro r hr
  replace c := c.resolve_left (by simp [e])
  rcases y with _ | _ | y | _ <;> try cases c
  exact congrArg Prod.snd (Handed.law_free hB y r hr)
theorem ended_stays {x} (y) (u) (h : x ∈ u.1.2.ended) : ∀ r ∈ ((atop B A Y nb route Λ p₀ last).law y u).support,
    x ∈ r.2.1.2.ended ∧ r.2.1.2.lines x = u.1.2.lines x := by
  intro r hr
  rcases y with y | p
  · by_cases c : u.1.1.isSome ∨ y.isOra
    · rw [law_taken false p₀ c] at hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact Handed.ended_stays hB y (seen p₀ u) h r' hr'
    · rw [law_idle c] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨h, rfl⟩
  · rw [law_name] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨h, rfl⟩
include hG hA hY
theorem kept_step {u} (h : Handed.Kept A Y nb route S Good view Has (seen p₀ u)) (f : Fresh u) (y) :
    ∀ r ∈ ((atop B A Y nb route Λ p₀ last).law y u).support, Handed.Kept A Y nb route S Good view Has (seen p₀ r.2) ∧ Fresh r.2 := by
  intro r hr
  rcases y with y | p
  · by_cases c : u.1.1.isSome ∨ y.isOra
    · rw [law_taken false p₀ c] at hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have k := h.step hG hA hY hB y r' hr'
      have m : r'.2.1.1 = u.1.1.getD p₀ := member_stays r' hr'
      exact ⟨show Handed.Kept _ _ _ _ _ _ _ _ ((u.1.1.getD p₀, r'.2.1.2), r'.2.2) from m ▸ k, fun e => (early_stays hB c e _ _ r' hr').trans (f e)⟩
    · rw [law_idle c] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨h, f⟩
  · rw [law_name] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨⟨_ | q, s⟩, T⟩ := u
    · cases (f rfl : s = _)
      exact ⟨kept_start hB p T, nofun⟩
    · exact ⟨h, nofun⟩
theorem rest_falls (y u) : avg ((atop B A Y nb route Λ p₀ last).law y u) (fun r => rest A Y nb p₀ S Good view Has r.2) ≤
    rest A Y nb p₀ S Good view Has u := by
  rcases y with y | p
  · by_cases c : u.1.1.isSome ∨ y.isOra
    · rw [law_taken false p₀ c, Hyb.avg_map]
      obtain ⟨⟨_ | q, s⟩, T⟩ := u
      · refine (avg_le_avg fun r hr => le_of_eq ?_).trans (avg_const _ _).le
        have e : r.2.1.2 = s := early_stays hB c rfl _ _ r hr
        simp only [rest, e]; rfl
      · refine le_trans (avg_le_avg fun r hr => le_of_eq ?_) (spare_falls (route := route) (keep := false) (p := p₀) hG hA hY hB y ((q, s), T))
        have m : r.2.1.1 = q := member_stays r hr
        exact congrArg (fun q => spare A Y nb S Good view Has ((q, r.2.1.2.lines), r.2.2)) m.symm
    · rw [law_idle c]
      exact (avg_pure ..).le
  · rw [law_name]
    refine (avg_pure ..).trans_le ?_
    obtain ⟨⟨_ | q, s⟩, T⟩ := u
    · by_cases e : s = ⟨[], ∅, Side.start Λ⟩
      · subst e
        exact (spare_start hB p T).trans (if_pos rfl).ge
      · exact le_top.trans (if_neg e).ge
    · exact le_rfl
omit hG hA hY hB

theorem chance_atop (X) : ENNReal.ofReal ((atop B A Y nb route Λ p₀ last).chance X) =
    Hop.val (atop B A Y nb route Λ p₀ last).law (atop B A Y nb route Λ p₀ last).fin (X ()) ((none, ⟨[], ∅, Side.start Λ⟩), fun _ => none) := by
  rw [Hop.valued]
  exact avg_pure ..
theorem parts : Parts := fun G It Pad Share Long P Q α σ₀ n R _ _ _ _ _ _ B A Y nb route Λ S hG hA hY hB p₀ ask X keep sh hk => by
  choose Good view Has hB using hB
  have nn {J Q' γ : Type} {R' : Q' → Type} (Γ : Game J R' γ) (Y) : 0 ≤ Γ.chance Y := ENNReal.toReal_nonneg
  have n0 : 0 ≤ finds B A Y nb route Λ p₀ X := nn _ _
  have n1 : 0 ≤ ∑ x, (Λ.at x).chance ((others B A Y nb route Λ p₀ ask x).run X) := sum_nonneg fun _ _ => nn _ _
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg n0 (by positivity)) n1)).1 ?_
  rw [ENNReal.ofReal_add (add_nonneg n0 (by positivity)) n1, ENNReal.ofReal_add n0 (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => nn _ _, finds, game, chance_atop, chance_atop]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun x _ => others_le (last := fun _ _ _ => pure true) sh x (hk · x)
    (fun y u => ended_stays hB y u) X))
  let Γ := game B A Y nb route Λ p₀ keep
  let f₁ (_ : α) (u : (Option P × All G It Λ) × Tab Λ.V) := let p := u.1.1.getD p₀; indB (decide ((A p).Collides
    ((A p).found ((List.finRange (n + 1)).flatMap fun x => (u.1.2.lines x).1.1.hashed (A p) B))))
  let f₂ (_ : α) (u : (Option P × All G It Λ) × Tab Λ.V) := ∑ x, indB (decide (u.1.2.lines x).1.1.Nonced)
  let f₃ (a : α) (u : (Option P × All G It Λ) × Tab Λ.V) :=
    ∑ x, if keep ∨ x ∉ u.1.2.ended then (Λ.at x).fin a ((u.1.2.lines x).2, u.2) else 0
  refine (val_le_rel (h := Γ.law) (fin := Γ.fin) (h' := Γ.law) (fin' := fun a s => f₁ a s + f₂ a s + f₃ a s)
    (fun s t => s = t ∧ Handed.Kept A Y nb route S Good view Has (seen p₀ s) ∧ Fresh s) ?_ ?_ _ _ _
    ⟨rfl, kept_start hB _ _, fun _ => rfl⟩).trans ?_
  · rintro a u _ ⟨rfl, hu, -⟩
    by_cases hl : Cross B A (u.1.1.getD p₀) (u.1.2.lines · |>.1.1) ∨ ∃ x, (u.1.2.lines x).1.1.Lost (A (u.1.1.getD p₀)) B
    · refine (PMF.coe_le_one _ _).trans (le_add_right ?_)
      by_cases hn : ∃ x, (u.1.2.lines x).1.1.Nonced
      · obtain ⟨x, hn⟩ := hn
        refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ x)))
        simp [hn, indB]
      by_cases hc : (A (u.1.1.getD p₀)).Collides ((A (u.1.1.getD p₀)).found ((List.finRange (n + 1)).flatMap fun x =>
        (u.1.2.lines x).1.1.hashed (A (u.1.1.getD p₀)) B))
      · simp [f₁, hc, indB]
      exact (hu.whole.clean (hA _).1 (apart_of (hA _).1 hc) (not_exists.1 hn) hl).elim
    · refine le_add_left ?_
      simp only [Γ, f₃, Game.fin, hl, decide_false, Bool.or_false, id_map']
      exact (Lines.Ends.any_le ..).trans ((Lines.Ends.sum_filter ..).trans (Fin.sum_univ_def _).symm).le
  · rintro x s _ F F' ⟨rfl, hs⟩ h
    exact avg_le_avg fun r hr => h _ _ _ ⟨rfl, kept_step hG hA hY hB hs.1 hs.2 x r hr⟩
  rw [val_add, val_add]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) (le_of_eq (Hyb.avg_sum ..))
  · refine congrArg (Hop.val _ · _ _) (funext fun a => funext fun s => ?_)
    simp only [f₁, Game.fin]
    cases decide ((A (s.1.1.getD p₀)).Collides _) <;> simp [indB, raise, Prog.via, pure, lazy_ret]
  · refine (val_le_falls (rest A Y nb p₀ S Good view Has) (fun a s => ?_) (rest_falls hG hA hY hB) _ _).trans (if_pos rfl).le
    have one (p : P) : f₂ a s ≤ spare A Y nb S Good view Has (lines ((p, s.1.2), s.2)) := sum_le_sum fun x _ => by
      unfold Seeded.left; split_ifs with h h' <;> simp [indB, *]
    unfold rest
    split_ifs with h h'
    exacts [one _, (one p₀).trans (h' ▸ spare_start hB p₀ s.2), le_top]

theorem passing : Passing := fun G It Pad Share Long P Q α σ₀ n R _ _ _ _ _ _ B A Y nb route Λ p₀ ask x m c ha h1 h2 hc hz => by
  obtain ⟨⟨ans, r⟩, a, b, -⟩ := Handed.passing G It Pad Share Long P Q α σ₀ Unit n R B A Y nb route Λ (.pure ()) (fun _ => p₀) ask x m c
    ha h1 h2 hc hz
  have steps {d w} (h : (Handed.others B A Y nb route Λ (.pure ()) (fun _ => p₀) ask x).Steps (Handed.Call.isOra B Λ) d (fun _ => True) w) :
      (others B A Y nb route Λ p₀ ask x).Steps (isOra B Λ) d (fun _ => True) w := by
    refine ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩
    rintro (y | p) s hy -
    swap; · exact trivial
    simp only [others, host]
    split_ifs
    swap; · exact trivial
    exact Law.spends_map.2 (Law.spends_map.1 (h.host y (s.1.getD p₀, s.2) hy trivial))
  refine ⟨⟨fun t => fun | .inl y => ans t y | .inr _ => pure (), ?_, ?_⟩, steps a, steps b⟩
  · rintro s (y | p) hy
    swap; · cases hy
    have e := congrArg (Functor.map fun r : y.Reply × P × All G It Λ => (r.1, s.1, r.2.2)) (r.host (s.1.getD p₀, s.2) y hy)
    exact (if_pos (.inr hy)).trans ((Functor.map_map ..).symm.trans (e.trans (Functor.map_map ..)))
  · rintro t (y | p) k hy
    exacts [r.weigh t y k hy, nomatch hy]
end MoulinUnaided.Whole.DigestLayer.OnKeys
