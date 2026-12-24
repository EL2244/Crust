import Moulin.IdealSigner.Proof.Strong.Redraw
/-! # The link between the first and the third simulator, and the calls other than a commitment -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Chain (eCell swapped)
open Shared.Gauss.Core (support_fixed)
open Released (Slot Verdicts Both drop laid Fine joint zero blank draws Other factor other_layers other_grows other_spare attempt_set
  zero_attempt zero_set' blank_mk mean_draws_show fixed_sample)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest

/-- What the third simulator hides of an attempt: v and b, the coin and the values left over. -/
abbrev Hidden := (Fp × Bool) × Bool × Values
def hidden (p : PMF (Fp × Bool)) : PMF Hidden := p.bind fun y => (unif (Bool × Values)).map (y, ·)
theorem hidden_bind {β : Type} (p : PMF β) (f : β → PMF (Fp × Bool)) : hidden (p.bind f) = p.bind fun b => hidden (f b) := PMF.bind_bind ..
theorem hidden_fst {p x} (h : x ∈ (hidden p).support) : x.1 ∈ p.support := by
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact hy
structure Ghost where
  (i : Instance × LateSeed) (σ : State) (T : Table) (B : Book) (l : List Slot) (law : Slot → PMF Hidden)
  (own : Bytes → Option (Slot × Fin 16)) (vals : Slot → Values)
variable (g : Fixed)
/-- The value of the hash under a written point. -/
def dead (own : Bytes → Option (Slot × Fin 16)) (vals : Slot → Values) (W : Slot → Hidden) (y : Bytes) : Option Out :=
  (own y).bind fun c => if (W c.1).1.2 ∧ (marks (plainH g) (W c.1).2.1 (vals c.1) (W c.1).2.2 c.2).isSome then
    some ((swap (plainH g) (W c.1).2.1 (vals c.1, (W c.1).2.2)).2 c.2) else none
def Ghost.upper (j : Ghost) (W : Slot → Hidden) : Table := fun y => if (dead g j.own j.vals W y).isSome then j.T y else none
def Ghost.lower (j : Ghost) (W : Slot → Hidden) : Table := fun y => (dead g j.own j.vals W y).or (j.T y)
def Ghost.left (j : Ghost) : Held × Book := ((j.i, j.σ, j.T), j.B)
def Ghost.at (j : Ghost) (W : Slot → Hidden) : Mid :=
  ((j.i, (zero (fun a => (W a).1) j.σ, j.upper g W), fun a => (W a).1), j.σ.log.length, j.lower g W)
def blankHidden : Hidden := ((0, false), false, default)
def Ghost.right (j : Ghost) : PMF Mid := (draws blankHidden j.law j.l).map (j.at g)
def Fits (B : Book) (a : Slot) (p : PMF Hidden) (q : Prop) : Stage → Prop
  | .made => False
  | .opened k => p = hidden (joint a.1.2) ∧ (k.isSome → q)
  | .tested k _ v => p = hidden ((coin (publicChance a.1.2.row v)).map (v, ·)) ∧ (k.isSome → q)
  | .spent => ∃ x, p = hidden (.pure x) ∧ (x.2 = true → q ∧ ∀ e ∈ B.opened a, e ∈ B.released)
variable (C : Caps)
structure Ghost.Inv (j : Ghost) : Prop where
  fine : Fine j.i.1.1.2
  sound : Sound C j.i.1 (j.σ, j.T)
  nodup : j.l.Nodup
  len : j.l.length = j.σ.log.length
  inside : ∀ a ∈ j.l, ∃ τ, j.σ.attempt a.1 a.2 = some τ ∧ Fits j.B a (j.law a) (first (plainH g) (j.vals a)).isSome τ.stage
  outside : ∀ a ∉ j.l, ∀ τ, j.σ.attempt a.1 a.2 = some τ → τ.stage = .made
  owned : ∀ y a k, j.own y = some (a, k) → a ∈ j.l ∧ j.T y = some (j.vals a k) ∧
    ∃ mu r, mu.length = 64 ∧ y = mu ++ r ∧ ∀ e ∈ j.B.opened a, e.mu = mu
  entry : ∀ a ∈ j.l, ∀ k, first (plainH g) (j.vals a) = some k → ∃ e ∈ j.B.opened a, e.ct = take 48 (j.vals a k)
  once : ∀ y y' c, j.own y = some c → j.own y' = some c → y = y'
  apart : ∀ a ∈ j.l, ∀ a' ∈ j.l, a ≠ a' → ∀ k k', take 48 (j.vals a k) ≠ take 48 (j.vals a' k')
theorem Ghost.Inv.seen {g C} {j : Ghost} (I : j.Inv g C) (W) : seenH (laid g (j.lower g W)) (j.upper g W) = seenH g j.T := by
  funext y
  simp only [seenH, laid, Ghost.upper, Ghost.lower]
  rcases e : dead g j.own j.vals W y with _ | v
  · rfl
  · obtain ⟨⟨a, k⟩, c, -⟩ := Option.bind_eq_some_iff.1 e
    rw [(I.owned y a k c).2.1]; rfl
def slack (n : ℕ) : ℝ≥0∞ := (C.attempts - n : ℕ) *
  (.ofReal swapped * ((16 * C.attempts : ℕ) * .ofReal eCell) + 16 * ((16 * C.attempts : ℕ) / 2 ^ (8 * 48)))
variable (G : Both)
def Carried {β : Type} (F : β × Held × Book → ℝ≥0∞) (F' : β × Mid → ℝ≥0∞) : Prop := ∀ y (j : Ghost), j.Inv (drop G) C →
  F (y, j.left) ≤ factor C j.σ.log.length * mean (j.right (drop G)) (fun t => F' (y, t)) + slack C j.σ.log.length
def Steps (x : Call) : Prop := ∀ (F : x.Reply × Held × Book → ℝ≥0∞) (F' : x.Reply × Mid → ℝ≥0∞), (∀ r, F r ≤ 1) → Carried C G F F' →
  ∀ j : Ghost, j.Inv (drop G) C → mean (fixed (drop G) (bookHost C x j.left)) F ≤
    factor C j.σ.log.length * mean (j.right (drop G)) (fun t => mean (mid C true G x t) F') + slack C j.σ.log.length
theorem mean_book (x : Call) (j : Ghost) (F) : mean (fixed g (bookHost C x j.left)) F =
    mean (fixed g (IdealSigner.simulate C j.i.1 j.i.2 x (j.σ, j.T))) fun y => mean (fixed g (readEntry x y.1 y.2)) fun e =>
      F (y.1, (j.i, y.2), j.B.note e x y.1) := by
  simp only [bookHost, simHost, fixed_bind, fixed_map, mean_bind, mean_map, Ghost.left]
theorem mean_book' {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (j : Ghost) (F) : mean (fixed g (bookHost C x j.left)) F =
    mean (fixed g (IdealSigner.simulate C j.i.1 j.i.2 x (j.σ, j.T))) fun y => F (y.1, (j.i, y.2), j.B.note none x y.1) := by
  rw [mean_book]
  refine congrArg _ (funext fun y => ?_)
  cases x <;> first | exact (hx _ _ _ _ _ rfl).elim | exact mean_pure ..
theorem mean_right (j : Ghost) (φ) : mean (j.right g) φ = mean (draws blankHidden j.law j.l) fun W => φ (j.at g W) := mean_map ..
theorem other_note {x : Call} (hx : Other x) (B : Book) (e r) : B.note e x r = B := by
  cases x <;> first | rfl | exact (hx.1 _ _ _ _ _ rfl).elim | exact (hx.2.2 _ _ rfl).elim

theorem steps_other {x : Call} (hx : Other x) : Steps C G x := fun F F' _ H j I => by
  rw [mean_book' _ _ hx.1]
  simp only [mean_right, Ghost.at, mid_other C true G hx.1, other_spare C hx, fixed_map, other_layers C _ _ _ hx _ _ (I.seen _), mean_map,
    other_note hx]
  rw [mean_comm, ← mean_mul, ← mean_add_const]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨r, σ, T⟩ := y
  obtain ⟨a, b, -⟩ := support_fixed _ (quiet C _ _ x hx.1 _) _ hy
  have c := support_fixed _ (other_grows C _ _ hx _ _) _ hy
  dsimp only at a b c
  subst b
  have := H r { j with σ := σ } { I with
    sound := support_fixed _ (sound C _ _ x _ I.sound) _ hy, len := I.len.trans (congrArg _ a.symm)
    inside := fun a ha => ?_, outside := fun a ha τ h => ?_ }
  · rw [mean_right] at this
    simp only [Ghost.at, Ghost.left, a] at this; exact this
  · obtain ⟨τ, e, f⟩ := I.inside a ha
    exact ⟨τ, (c _ _).elim (·.trans e) fun z => (nomatch e.symm.trans z.1), f⟩
  · exact (c _ _).elim (fun z => I.outside a ha τ (z ▸ h)) fun z => z.2 τ h

theorem Ghost.Inv.move {g C} {j : Ghost} (I : j.Inv g C) {no k τ} (h : j.σ.attempt no k = some τ) (m : (no, k) ∈ j.l) (s : Stage) (p)
    (B : Book) (e : B.opened = j.B.opened) (sub : j.B.released ⊆ B.released)
    (f : Fits B (no, k) p (first (plainH g) (j.vals (no, k))).isSome s) :
    Ghost.Inv g C { j with σ := j.σ.setAttempt no k { τ with stage := s }, B := B, law := update j.law (no, k) p } := by
  refine { I with
    sound := ⟨I.sound.key, I.sound.written, I.sound.few, I.sound.cap⟩, inside := fun a ha => ?_, outside := fun a ha x hx => ?_
    owned := fun y a k o => e ▸ I.owned y a k o, entry := fun a ha k o => e ▸ I.entry a ha k o }
  · obtain ⟨x, hx, fx⟩ := I.inside a ha
    by_cases c : a = (no, k)
    · subst c; exact ⟨_, by rw [attempt_set, hx, Option.map_some, if_pos rfl], by dsimp only; rwa [update_self]⟩
    · refine ⟨x, by rw [attempt_set, hx, Option.map_some, if_neg c], ?_⟩
      dsimp only; rw [update_of_ne c]
      revert fx; cases x.stage <;> try exact id
      exact fun ⟨z, a, b⟩ => ⟨z, a, fun t => ⟨(b t).1, fun d hd => sub ((b t).2 d (e ▸ hd))⟩⟩
  · rw [attempt_set, Option.map_eq_some_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [if_neg fun c : a = (no, k) => ha (c ▸ m)]; exact I.outside a ha z hz
theorem Ghost.Inv.held {g C} {j : Ghost} (I : j.Inv g C) {no k τ} (h : j.σ.attempt no k = some τ) (n : τ.stage ≠ .made) :
    (no, k) ∈ j.l ∧ Fits j.B (no, k) (j.law (no, k)) (first (plainH g) (j.vals (no, k))).isSome τ.stage := by
  have m : (no, k) ∈ j.l := by_contra fun c => n (I.outside _ c τ h)
  obtain ⟨x, hx, f⟩ := I.inside _ m
  exact ⟨m, Option.some.inj (hx.symm.trans h) ▸ f⟩
theorem steps_test (no k c) : Steps C G (.test no k c) := fun F F' _ H j I => by
  have same := H none j I
  rw [mean_book' _ _ (by intros; nofun)]
  simp only [mean_right, Ghost.at, mid_other C true G (x := .test no k c) nofun, Released.spareHost, Released.simulate,
    IdealSigner.simulate, zero_attempt, map_pure, fixed_pure, PMF.pure_map, mean_pure] at same ⊢
  rcases h : j.σ.attempt no k with _ | ⟨x, E, r, a, e, y, _ | p | _ | _⟩ <;>
    simp only [Option.map_some, Option.map_none, blank_mk, fixed_map, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, mean_map] <;>
    try exact same
  obtain ⟨m, f, q⟩ := I.held h nofun
  let j' (v) : Ghost := { j with
    σ := j.σ.setAttempt no k ⟨x, E, r, a, e, y, .tested p c v⟩
    law := update j.law (no, k) (hidden ((coin (publicChance no.2.row v)).map (v, ·))) }
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) ((mean_draws_show blankHidden I.nodup m (f.trans (hidden_bind ..)) (·.1.1)
    (fun _ _ h => Released.snd_map (hidden_fst h)) fun v W => F' (some v, (j' v).at (drop G) W)).symm.trans (congrArg _ (funext fun W => ?_))))
  · rw [← mean_mul, ← mean_add_const]
    refine mean_mono _ fun v _ => ?_
    have := H (some v) (j' v) (I.move h m (.tested p c v) _ j.B rfl (fun _ => id) ⟨rfl, q⟩)
    rw [mean_right] at this; exact this
  · simp only [j', Ghost.at, zero_set', blank_mk]; rfl
theorem steps_release (no k) : Steps C G (.release no k) := fun F F' _ H j I => by
  have same := H none j I
  rw [mean_book' _ _ (by intros; nofun)]
  simp only [mean_right, Ghost.at, mid_other C true G (x := .release no k) nofun, Released.spareHost, Released.simulate,
    IdealSigner.simulate, zero_attempt, map_pure, fixed_pure, PMF.pure_map, mean_pure] at same ⊢
  rcases h : j.σ.attempt no k with _ | ⟨x, E, r, a, e, y, _ | _ | ⟨_ | p, c, v⟩ | _⟩ <;>
    simp only [Option.map_some, Option.map_none, blank_mk, fixed_pure, mean_pure] <;> try exact same
  obtain ⟨m, f, q⟩ := I.held h nofun
  by_cases hc : p.c = c
  swap; · simp only [if_neg hc, fixed_pure, mean_pure]; exact same
  simp only [if_pos hc, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure]
  let j' (z : Bool) : Ghost := { j with
    σ := j.σ.setAttempt no k ⟨x, E, r, a, e, y, .spent⟩, law := update j.law (no, k) (hidden (.pure (v, z)))
    B := j.B.note none (.release no k) (some (if z then some y.1 else none)) }
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) ((mean_draws_show blankHidden I.nodup m (f := fun z => hidden (.pure (v, z)))
    (f.trans (hidden_bind ..)) (·.1.2) (fun _ _ h => by rw [(PMF.mem_support_pure_iff ..).1 (hidden_fst h)])
    fun z W => F' (some (if z then some y.1 else none), (j' z).at (drop G) W)).symm.trans (congrArg _ (funext fun W => ?_))))
  · rw [← mean_mul, ← mean_add_const]
    refine mean_mono _ fun z _ => ?_
    have := H (some (if z then some y.1 else none)) (j' z) (I.move h m .spent _ _ ?_ ?_ ⟨_, rfl, ?_⟩)
    · rw [mean_right] at this; exact this
    · cases z <;> rfl
    · cases z; exacts [fun _ => id, List.subset_append_right ..]
    · rintro (rfl : z = true); exact ⟨q rfl, fun d hd => List.mem_append_left _ (Option.mem_toList.2 hd)⟩
  · simp only [j', Ghost.at, zero_set', blank_mk]
    by_cases z : (W (no, k)).1.2 = true <;> simp only [z, if_true, if_false] <;> rfl
end Moulin.IdealSigner.Strong
