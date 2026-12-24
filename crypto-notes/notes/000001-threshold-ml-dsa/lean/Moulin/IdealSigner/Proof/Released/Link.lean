import Moulin.IdealSigner.Proof.Released.Ghost
/-! # The link between the two simulators, and the calls other than a commitment -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Chain (eCell swapped)
open Shared.Gauss.Core (support_fixed)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest

/-- A state of the first simulator, with the opened attempts, the distribution of their verdicts and the owners of points. -/
structure Ghost where
  (i : Instance × LateSeed) (σ : State) (T : Table) (B : Book) (l : List Slot) (law : Slot → PMF (Fp × Bool)) (own : Owner)
def Ghost.left (j : Ghost) : Held × Book := ((j.i, j.σ, j.T), j.B)
def Ghost.at (j : Ghost) (V : Verdicts) : Mid := ((j.i, (zero V j.σ, upper j.own V j.T), V), j.σ.log.length, lowerT j.own V j.T)
def Ghost.right (j : Ghost) : PMF Mid := (draws (0, false) j.law j.l).map j.at
def Fits (B : Book) (a : Slot) (p : PMF (Fp × Bool)) : Stage → Prop
  | .made => False
  | .opened _ => p = joint a.1.2
  | .tested _ _ v => p = (coin (publicChance a.1.2.row v)).map (v, ·)
  | .spent => ∃ x, p = .pure x ∧ (x.2 = true → ∀ e ∈ B.opened a, e ∈ B.released)
variable (C : Caps)
structure Ghost.Inv (j : Ghost) : Prop where
  fine : Fine j.i.1.1.2
  sound : Sound C j.i.1 (j.σ, j.T)
  nodup : j.l.Nodup
  inside : ∀ a ∈ j.l, ∃ τ, j.σ.attempt a.1 a.2 = some τ ∧ Fits j.B a (j.law a) τ.stage
  outside : ∀ a ∉ j.l, ∀ τ, j.σ.attempt a.1 a.2 = some τ → τ.stage = .made
  owned : ∀ y a, j.own y = some a → a ∈ j.l ∧ ∃ m mu r, j.B.opened a = some (m, mu) ∧ mu.length = 64 ∧ y = mu ++ r
def factor (n : ℕ) : ℝ≥0∞ := (ENNReal.ofReal 0.393)⁻¹ * .ofReal swapped ^ (C.attempts - n)
def slack (n : ℕ) : ℝ≥0∞ := (C.attempts - n : ℕ) * (.ofReal swapped * ((16 * C.attempts : ℕ) * .ofReal eCell))
variable (G : Both)
/-- The bound that the link carries, for tests F on the left and F' on the right. -/
def Carried {β : Type} (F : β × Held × Book → ℝ≥0∞) (F' : β × Mid → ℝ≥0∞) : Prop := ∀ y (j : Ghost), j.Inv C →
  F (y, j.left) ≤ factor C j.σ.log.length * mean j.right (fun t => F' (y, t)) + slack C j.σ.log.length
def Steps (x : Call) : Prop := ∀ (F : x.Reply × Held × Book → ℝ≥0∞) (F' : x.Reply × Mid → ℝ≥0∞), (∀ r, F r ≤ 1) → Carried C F F' →
  ∀ j : Ghost, j.Inv C → mean (fixed (drop G) (bookHost C x j.left)) F ≤
    factor C j.σ.log.length * mean j.right (fun t => mean (mid C true G x t) F') + slack C j.σ.log.length
theorem mean_book (x : Call) (j : Ghost) (F) : mean (fixed (drop G) (bookHost C x j.left)) F =
    mean (fixed (drop G) (IdealSigner.simulate C j.i.1 j.i.2 x (j.σ, j.T))) fun y =>
      F (y.1, (j.i, y.2), j.B.note y.2.1.log.head? x y.1) := by
  simp only [bookHost, simHost, fixed_map, mean_map, Ghost.left]
theorem mean_right (j : Ghost) (φ) : mean j.right φ = mean (draws (0, false) j.law j.l) fun V => φ (j.at V) := mean_map ..

theorem steps_other {x : Call} (hx : Other x) : Steps C G x := fun F F' _ H j I => by
  simp only [mean_book, mean_right, Ghost.at, mid_other C true G hx.1, other_spare C hx, fixed_map, other_zero C _ _ _ hx, mean_map,
    other_note hx]
  rw [mean_comm, ← mean_mul, ← mean_add_const]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨r, σ, T⟩ := y
  obtain ⟨a, b, -⟩ := support_fixed _ (quiet C _ _ x hx.1 _) _ hy
  have c := support_fixed _ (other_grows C _ _ hx _ _) _ hy
  dsimp only at a b c
  subst b
  have := H r { j with σ := σ } ⟨I.fine, support_fixed _ (sound C _ _ x _ I.sound) _ hy, I.nodup, fun a ha => ?_, fun a ha τ h => ?_, I.owned⟩
  · simpa only [mean_right, Ghost.at, Ghost.left, a] using this
  · obtain ⟨τ, e, f⟩ := I.inside a ha
    exact ⟨τ, (c _ _).elim (·.trans e) fun z => (nomatch e.symm.trans z.1), f⟩
  · exact (c _ _).elim (fun z => I.outside a ha τ (z ▸ h)) fun z => z.2 τ h

/-- An opened attempt moves to a new stage. -/
theorem Ghost.Inv.move {C} {j : Ghost} (I : j.Inv C) {no k τ} (h : j.σ.attempt no k = some τ) (m : (no, k) ∈ j.l) (s : Stage) (p)
    (B : Book) (e : B.opened = j.B.opened) (sub : j.B.released ⊆ B.released) (f : Fits B (no, k) p s) :
    Ghost.Inv C { j with σ := j.σ.setAttempt no k { τ with stage := s }, B := B, law := update j.law (no, k) p } := by
  refine ⟨I.fine, ⟨I.sound.key, I.sound.written, I.sound.few, I.sound.cap⟩, I.nodup, fun a ha => ?_, fun a ha x hx => ?_,
    fun y a o => e ▸ I.owned y a o⟩
  · obtain ⟨x, hx, fx⟩ := I.inside a ha
    by_cases c : a = (no, k)
    · subst c; exact ⟨_, by rw [attempt_set, hx, Option.map_some, if_pos rfl], by dsimp only; rwa [update_self]⟩
    · refine ⟨x, by rw [attempt_set, hx, Option.map_some, if_neg c], ?_⟩
      dsimp only; rw [update_of_ne c]
      revert fx; cases x.stage <;> try exact id
      exact fun ⟨z, a, b⟩ => ⟨z, a, fun t d hd => sub (b t d (e ▸ hd))⟩
  · rw [attempt_set, Option.map_eq_some_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [if_neg fun c : a = (no, k) => ha (c ▸ m)]; exact I.outside a ha z hz
theorem Ghost.Inv.held {C} {j : Ghost} (I : j.Inv C) {no k τ} (h : j.σ.attempt no k = some τ) (n : τ.stage ≠ .made) :
    (no, k) ∈ j.l ∧ Fits j.B (no, k) (j.law (no, k)) τ.stage := by
  have m : (no, k) ∈ j.l := by_contra fun c => n (I.outside _ c τ h)
  obtain ⟨x, hx, f⟩ := I.inside _ m
  exact ⟨m, Option.some.inj (hx.symm.trans h) ▸ f⟩
theorem snd_map {v : Fp} {p : PMF Bool} {x} (h : x ∈ (p.map (v, ·)).support) : x.1 = v := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl

theorem blank_mk (V a x E r b e y s) : blank V a ⟨x, E, r, b, e, y, s⟩ = ⟨x, E, r, b, e, if (V a).2 then y else 0, s⟩ := by
  unfold blank; split <;> rfl
theorem steps_test (no k c) : Steps C G (.test no k c) := fun F F' _ H j I => by
  have same := H none j I
  rw [mean_book]
  simp only [mean_right, Ghost.at, mid_other C true G (x := .test no k c) nofun, spareHost, simulate, IdealSigner.simulate,
    zero_attempt, map_pure, fixed_pure, PMF.pure_map, mean_pure] at same ⊢
  rcases h : j.σ.attempt no k with _ | ⟨x, E, r, a, e, y, _ | p | _ | _⟩ <;>
    simp only [Option.map_some, Option.map_none, blank_mk, fixed_map, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, mean_map] <;>
    try exact same
  obtain ⟨m, f⟩ := I.held h nofun
  let j' (v) : Ghost := { j with
    σ := j.σ.setAttempt no k ⟨x, E, r, a, e, y, .tested p c v⟩, law := update j.law (no, k) ((coin (publicChance no.2.row v)).map (v, ·)) }
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) ((mean_draws_show (0, false) I.nodup m f Prod.fst (fun _ _ => snd_map)
    fun v V => F' (some v, (j' v).at V)).symm.trans (congrArg _ (funext fun V => ?_))))
  · rw [← mean_mul, ← mean_add_const]
    refine mean_mono _ fun v _ => ?_
    have := H (some v) (j' v) (I.move h m (.tested p c v) _ j.B rfl (fun _ => id) rfl)
    rw [mean_right] at this; exact this
  · simp only [j', Ghost.at, zero_set', blank_mk]; rfl
theorem steps_release (no k) : Steps C G (.release no k) := fun F F' _ H j I => by
  have same := H none j I
  rw [mean_book]
  simp only [mean_right, Ghost.at, mid_other C true G (x := .release no k) nofun, spareHost, simulate, IdealSigner.simulate,
    zero_attempt, map_pure, fixed_pure, PMF.pure_map, mean_pure] at same ⊢
  rcases h : j.σ.attempt no k with _ | ⟨x, E, r, a, e, y, _ | _ | ⟨_ | p, c, v⟩ | _⟩ <;>
    simp only [Option.map_some, Option.map_none, blank_mk, fixed_pure, mean_pure] <;> try exact same
  obtain ⟨m, f⟩ := I.held h nofun
  by_cases hc : p.c = c
  swap; · simp only [if_neg hc, fixed_pure, mean_pure]; exact same
  simp only [if_pos hc, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure]
  let j' (z : Bool) : Ghost := { j with
    σ := j.σ.setAttempt no k ⟨x, E, r, a, e, y, .spent⟩, law := update j.law (no, k) (.pure (v, z))
    B := j.B.note j.σ.log.head? (.release no k) (some (if z then some y.1 else none)) }
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) ((mean_draws_show (0, false) I.nodup m (f := fun z => .pure (v, z)) f Prod.snd
    (fun _ _ h => by rw [(PMF.mem_support_pure_iff ..).1 h])
    fun z V => F' (some (if z then some y.1 else none), (j' z).at V)).symm.trans (congrArg _ (funext fun V => ?_))))
  · rw [← mean_mul, ← mean_add_const]
    refine mean_mono _ fun z _ => ?_
    have := H (some (if z then some y.1 else none)) (j' z) (I.move h m .spent _ _ ?_ ?_ ⟨_, rfl, ?_⟩)
    · rw [mean_right] at this; exact this
    · cases z <;> rfl
    · cases z; exacts [fun _ => id, List.subset_append_right ..]
    · rintro (rfl : z = true) d hd; exact List.mem_append_left _ (Option.mem_toList.2 hd)
  · simp only [j', Ghost.at, zero_set', blank_mk]
    by_cases z : (V (no, k)).2 = true <;> simp only [z, if_true, if_false] <;> rfl
end Moulin.IdealSigner.Released
