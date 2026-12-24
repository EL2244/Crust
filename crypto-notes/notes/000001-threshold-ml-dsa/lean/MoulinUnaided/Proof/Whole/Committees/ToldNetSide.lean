import MoulinUnaided.Proof.Whole.Committees.ToldNetDraws
open Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Side
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares chain_on lost_on splits_on wide_line wide_div eq_wide apart_old apart_new apart_ok alike_apart)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

variable {s : St G It Λ} {T : Tab Λ.V} {x : Fin (n + 1)}
variable (hG : G.Ok) (hS : ∀ q, Splits (A q) B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hG hS hB
include Y in
theorem fit_start : Fit A nb route S Good Has p (start Λ) := by
  refine ⟨fun x => ?_, fun _ => nofun, fun _ => nofun, fun ⟨_, _, _, _, ⟨_, h, _⟩, _⟩ => nomatch h⟩
  refine ((lawful_at (Y := Y) (nb := nb) hG hS hB p x).init ((), ((.empty, fun _ => []), Λ.init x), fun _ => none) ?_).1
  simp only [Pairwise.below, Bridge.lawM_ofLaw, map_pure]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩
omit hG hS hB in
theorem books_alone {s' : St G It Λ} {u T'} (h : ∀ x, (s' x).1 = (s x).1) :
    (marks A Y nb route S Good view Has).root (u, (q, s'), T') = (marks A Y nb route S Good view Has).root (u, (q, s), T) ∧
    (Sight.tabled (τ := Tab Λ.V) (sight B A Y Λ S)).logged (u, (q, s'), T') = (sight B A Y Λ S).tabled.logged (u, (q, s), T) := by
  have e (ρ) : home s' ρ = home s ρ :=
    congrArg (fun b : Fin (n + 1) → Seeded.Book G It => if h : ∃ x, (b x).1.Owns ρ then h.choose else 0) (funext h)
  exact ⟨funext fun d => by simp only [marks]; rw [e, h], by simp only [Sight.tabled, sight, Seeded.sight, h]⟩
theorem fits_lines (y t k π o) : let V := Sight.tabled (τ := Tab Λ.V) (sight B A Y Λ S); let z := (V.fitted (x, y) t k π o).2
    (marks A Y nb route S Good view Has).root z = (marks A Y nb route S Good view Has).root o.2 ∧ V.logged z = V.logged o.2 ∧
      V.sealed z.2 = V.sealed o.2.2 := by
  obtain ⟨r, u, ⟨q, s⟩, T⟩ := o
  have h := ((lawful_at (Y := Y) (nb := nb) hG hS hB q x).fits y t k π (r, (), s x, T)).2.2
  have same := books_update (s := s) (refit_book (A := A) (Y := Y) (q := q) (S := S) y t k π (r.1, s x))
  have := books_alone (A := A) (Y := Y) (nb := nb) (route := route) (S := S) (Good := Good) (view := view) (Has := Has) (q := q) (u := u)
    (T := T) (T' := T) same
  refine ⟨this.1, this.2, ?_⟩
  · funext d i j
    show ∑ x', (Seeded.sight (I := Unit) (A q) Y (on B (S x'))).sealed
        (Function.update s x ((Seeded.sight (I := Unit) (A q) Y (on B (S x))).refit y t k π (r.1, s x)).2 x') d i j =
      ∑ x', (Seeded.sight (I := Unit) (A q) Y (on B (S x'))).sealed (s x') d i j
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases e : x' = x
    · subst e; rw [Function.update_self]; exact congrFun (congrFun (congrFun h d) i) j
    · simp only [Function.update_of_ne e]
theorem lawful_lines : Lawful (Pairwise.below (starting B A Y nb route Λ p)) 0 (marks A Y nb route S Good view Has) := by
  have good (z) (hz : (marks A Y nb route S Good view Has).Good z) :
      ∃ q s T, z = (q, (q, s), T) ∧ Fit A nb route S Good Has q s := ⟨_, _, _, Prod.ext hz.1 rfl, hz.2⟩
  refine ⟨fun r hr => ?_, fun y ⟨⟨q, s⟩, T⟩ hz r hr => ?_,
    fun y t k π r ⟨⟨q, s⟩, T⟩ => (lost_iff (books_update (refit_book ..))).2,
    fun ⟨x, y⟩ z hz => ?_, fun ⟨x, y⟩ v z a hz => ?_,
    fun y z hz => ?_, fun ⟨x, y⟩ v z a hz => ?_, fun ⟨x, y⟩ t k π π' o h => ?_,
    fun ⟨x, y⟩ => fits_lines hG hS hB y, fun ⟨x, y⟩ v z a hz => ?_⟩
  · have e : distM 0 (Pairwise.below (starting B A Y nb route Λ p)).init = .pure ((p, ()), (p, start Λ), fun _ => none) := by
      simp only [Pairwise.below, Bridge.lawM_ofLaw]; exact PMF.pure_map ..
    rw [e] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨⟨rfl, fit_start (Y := Y) hG hS hB⟩, fun c => ⟨rfl, rfl, List.not_mem_nil⟩, fun _ ⟨_, _, h, _⟩ => List.not_mem_nil h,
      fun _ _ => dif_neg fun ⟨_, _, h, _⟩ => nomatch h⟩
  · obtain ⟨e, le⟩ := grows_lines hB y r (of_below hr)
    exact hz.imp (fun h => e ▸ cross_mono le h) fun ⟨x, h⟩ => ⟨x, e ▸ (le x).lost h⟩
  any_goals obtain ⟨q, s, T, rfl, h⟩ := good z hz
  · intro r hr
    replace hr : r ∈ (run (starting B A Y nb route Λ p) ((fun z : Seeded.Book G It × View G It => (aim (A q) B Y z.1 z.2 y).map (spread x)) <$>
      Common.Coin.call (Call.book x)) ((q, s), T)).support := hr
    rw [run_map, run_call, law_book_lines hB, PMF.pure_map] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    refine (Classical.em _).imp_right fun hl => ⟨still_same h, rfl, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact aimed_lines h (Seeded.aimed (Λ := Λ.at x) hG (h.fine x).sound (fun l => hl (.inr ⟨x, (lost_on _ _ _).1 l⟩)) ((aim_on ..).trans hb))
  · intro ha o ho
    rw [goes_up hB] at ho
    split_ifs at ho with had
    swap; · cases (PMF.mem_support_pure_iff _ _).1 ho; exact .inr (went_nothing h a)
    replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain ⟨o, ho, rfl⟩ := ho
    refine (Classical.em _).imp_right fun hl => ?_
    obtain ⟨h1, le, h2⟩ := gone hG hS hB h had ho hl
    cases ha
    exact went_lines h h2 (le_update le) (fun x' e => Function.update_of_ne e ..) (by rwa [Function.update_self])
  · intro hy r hr
    cases y <;> try cases hy
    obtain ⟨_, _, T'⟩ := r
    cases law_free_lines hB _ _ (of_below hr)
    exact .inr (still_same h)
  · exact fresh_lines hG hS hB h y v a
  · rw [eq_up, eq_up, (lawful_at (Y := Y) (nb := nb) hG hS hB _ x).reads y t k π π' _ h]
  · exact stores_lines hG hS hB h y v a
end MoulinUnaided.Whole.DigestLayer.Handed.Side
