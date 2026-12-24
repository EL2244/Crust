import MoulinUnaided.Proof.Whole.Committees.LinesPartKept
import MoulinUnaided.Proof.Whole.Committees.StayBase
import MoulinUnaided.Proof.Whole.Committees.StayPartOthers
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
variable {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop} {view : ∀ x, Λ.σ x → View G It}
  {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

theorem any_le {Z ι : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : ι → Prog (Empty ⊕ Z) (Two Nothing V) Bool) (l : List ι) (T) :
    lazy ν (raise (l.anyM f)) T true ≤ (l.map fun i => lazy ν (raise (f i)) T true).sum := by
  induction l generalizing T with
  | nil => exact (PMF.pure_apply_of_ne false true nofun).le
  | cons i l ih =>
    have e : raise ((i :: l).anyM f) = raise (f i) >>= fun b => raise (match b with | true => pure true | false => l.anyM f) :=
      raise_bind _ _
    rw [e, lazy_bind, List.map_cons, List.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl (ih T))
    rw [← extraT (raise (f i)) (raise (l.anyM f)) T, lazy_eq_map (raise (f i)), PMF.map,
      PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    obtain ⟨_ | _, T'⟩ := r
    exacts [mul_le_mul_right le_add_self _, mul_le_mul_right le_self_add _]

abbrev lines (u : (P × All G It Λ) × Tab Λ.V) : (P × St G It Λ) × Tab Λ.V := ((u.1.1, u.1.2.lines), u.2)
variable (A nb route S Good view Has) in
structure Kept (u : (P × All G It Λ) × Tab Λ.V) : Prop where
  whole : Whole A nb (placed route u.1.2.born) S Good view Has (lines u)
  born : Born u.1.2.born u.1.2.lines
variable (hG : G.Ok) (hA : ∀ p, (A p).Ok ∧ Splits (A p) B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hG hA hB
theorem Kept.step {u} (h : Kept A nb route S Good view Has u) (y) :
    ∀ r ∈ ((starting B A nb route Λ p).law y u).support, Kept A nb route S Good view Has r.2 := by
  obtain ⟨⟨q, s⟩, T⟩ := u
  intro r hr
  rcases law_cases (A := A) (nb := nb) (route := route) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
  · obtain ⟨a, z, T'⟩ := r
    cases e _ hr
    exact ⟨⟨fun x => kept_tab (Γ := Λ.at x) T' (h.whole.kept x), h.whole.split⟩, h.born⟩
  obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨r, hr, rfl⟩)
  rw [← e']
  have h1 := h.whole.step hG hA hB _ r' hr'
  have h2 := h.born.step hB r' hr'
  exact ⟨⟨h1.kept, fun x z hz ρ e => (placed_births (h2 x z hz ρ e)).trans (h1.split.routed x z hz ρ e), h1.split.apart⟩, h2⟩
theorem spare_falls (y u) : avg ((starting B A nb route Λ p).law y u) (fun r => spare A nb S Good view Has (lines r.2)) ≤
    spare A nb S Good view Has (lines u) := by
  obtain ⟨⟨q, s⟩, T⟩ := u
  rcases law_cases (A := A) (nb := nb) (route := route) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
  · refine (avg_le_avg fun r hr => ?_).trans (avg_const _ _).le
    obtain ⟨a, z, T'⟩ := r
    cases e _ hr
    exact (sum_congr rfl fun x _ => left_tab ..).le
  rw [← Tool.Hyb.avg_map _ Prod.snd (fun u => spare A nb S Good view Has (lines u)), e, Tool.Hyb.avg_map]
  exact Lines.spare_falls hG hA hB _ _
omit hG hA hB

theorem parts : Parts := fun G It Pad Share Long P Q α σ₀ n R _ _ _ _ _ _ B A nb route Λ S hG hA hB κ μ par ask X sh => by
  choose Good view Has hB using hB
  have nn {J Q' γ : Type} {R' : Q' → Type} (Γ : Game J R' γ) (Y) : 0 ≤ Γ.chance Y := ENNReal.toReal_nonneg
  have n0 : 0 ≤ finds B A nb route Λ μ par X := nn _ _
  have n1 : 0 ≤ ∑ x, (Λ.at x).chance ((others B A nb route Λ μ par ask x).run X) := sum_nonneg fun _ _ => nn _ _
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg n0 (by positivity)) n1)).1 ?_
  rw [ENNReal.ofReal_add (add_nonneg n0 (by positivity)) n1, ENNReal.ofReal_add n0 (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => nn _ _, finds, game, chance_drawn, chance_drawn]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun x _ => others_le (fun _ _ _ => pure true) sh x X))
  rw [← avg_const μ (ENNReal.ofReal _), ← Tool.Hyb.avg_sum, ← Tool.Hyb.avg_add, ← Tool.Hyb.avg_add]
  refine Tool.Hyb.avg_mono _ fun k => ?_
  let Γ := starting B A nb route Λ (par k)
  let f₁ (_ : α) (u : (P × All G It Λ) × Tab Λ.V) := indB (decide ((A u.1.1).Collides
    ((A u.1.1).found ((List.finRange (n + 1)).flatMap fun x => (u.1.2.lines x).1.hashed (A u.1.1) B))))
  let f₂ (_ : α) (u : (P × All G It Λ) × Tab Λ.V) := ∑ x, indB (decide (u.1.2.lines x).1.Nonced)
  let f₃ (a : α) (u : (P × All G It Λ) × Tab Λ.V) := ∑ x, (Λ.at x).fin a ((u.1.2.lines x).2, u.2)
  have k₀ : Kept A nb route S Good view Has ((par k, ⟨[], start Λ⟩), fun _ => none) := ⟨whole_start hB, fun _ => nofun⟩
  refine (val_le_rel (h := Γ.law) (fin := Γ.fin) (h' := Γ.law) (fin' := fun a s => f₁ a s + f₂ a s + f₃ a s)
    (fun s t => s = t ∧ Kept A nb route S Good view Has s) ?_ ?_ _ _ _ ⟨rfl, k₀⟩).trans ?_
  · rintro a u _ ⟨rfl, hu⟩
    by_cases hl : Cross B A u.1.1 (u.1.2.lines · |>.1) ∨ ∃ x, (u.1.2.lines x).1.Lost (A u.1.1) B
    · refine (PMF.coe_le_one _ _).trans (le_add_right ?_)
      by_cases hn : ∃ x, (u.1.2.lines x).1.Nonced
      · obtain ⟨x, hn⟩ := hn
        refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ x)))
        simp [hn, indB]
      by_cases hc : (A u.1.1).Collides ((A u.1.1).found ((List.finRange (n + 1)).flatMap fun x => (u.1.2.lines x).1.hashed (A u.1.1) B))
      · simp [f₁, hc, indB]
      exact (hu.whole.clean (hA _).1 (apart_of (hA _).1 hc) (not_exists.1 hn) hl).elim
    · refine le_add_left ?_
      simp only [Γ, f₃, Game.fin, hl, decide_false, Bool.or_false, id_map']
      exact (any_le ..).trans (Fin.sum_univ_def _).symm.le
  · rintro x s _ F F' ⟨rfl, hs⟩ h
    exact avg_le_avg fun r hr => h _ _ _ ⟨rfl, hs.step hG hA hB x r hr⟩
  rw [val_add, val_add]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) (le_of_eq (Tool.Hyb.avg_sum ..))
  · refine congrArg (Hop.val _ · _ _) (funext fun a => funext fun s => ?_)
    simp only [f₁, Game.fin, drawn]
    cases decide ((A s.1.1).Collides _) <;> simp [indB, raise, Prog.via, pure, lazy_ret]
  · refine (val_le_falls (fun u => spare A nb S Good view Has (lines u)) (fun a s => sum_le_sum fun x _ => ?_)
      (spare_falls hG hA hB) _ _).trans ?_
    · unfold left; split_ifs with h h' <;> simp [indB, *]
    · refine (sum_le_sum (g := fun _ => ENNReal.ofReal (nb ^ 2 / 2 ^ 512)) fun x _ => ?_).trans (le_of_eq ?_)
      · rw [left, if_pos (k₀.whole.kept x), if_neg (by rintro (h | ⟨_, h, _⟩); exacts [h .nil, nomatch h]),
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        simp [start, Book.empty]
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, ENNReal.ofReal_mul (by positivity),
          ← Nat.cast_succ, ENNReal.ofReal_natCast]
end MoulinUnaided.Whole.DigestLayer.Lines.Stay
