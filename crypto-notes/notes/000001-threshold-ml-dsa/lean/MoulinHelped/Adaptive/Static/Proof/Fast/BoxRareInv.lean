-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxRareInv`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxRareBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief.Hid
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {l : Trail G} {b : Box G} {c x : Call G} {d : Transcript G} {s n : Transcript G → Vals} {τ : ℕ}

structure St (G : Setup) where (b : Box G) (act : Transcript G → Option (Call G × (ℕ → Prop) × Prop)) (T : Finset (ℕ × ℕ))
variable (t : St G) (δ : Noise G)
def St.sh (d : Transcript G) : Vals := (t.act d).elim 0 fun a => vec a.1 a.2.1 δ
def St.ns (d : Transcript G) : Vals := (t.act d).elim 0 fun a => if a.2.2 then vec a.1 a.2.1 δ else 0
def St.lift : Box G := shift (t.sh δ) (t.ns δ) t.b
def St.K : PMF (Box G × Bool) := (unif (Noise G)).map fun δ => (t.lift δ, false)
def St.Φ : ℝ≥0∞ := (G.maxRuns * 32 - #t.T : ℕ) * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹
def Sure (l : Trail G) (b : Box G) (x : Call G) (τ : ℕ) : Prop := b.True x τ ∧ Whole l x.first
structure Inv (l : Trail G) (t : St G) : Prop where
  good : Good l
  marked : Marked l t.b
  act : ∀ d a, t.act d = some a → (.inr a.1, true) ∈ l ∧ a.1.dg = d ∧ stage a.1.step = 2 ∧ Lead d a.1.seat ∧ (t.b.pads d).isSome ∧
    (∀ τ ∈ a.1.live, a.2.1 τ ∨ Sure l t.b a.1 τ) ∧ (a.2.2 → Whole l d)
  all : ∀ x : Call G, (.inr x, true) ∈ l → stage x.step = 2 → Lead x.dg x.seat → ∃ a, t.act x.dg = some a
  passed : ∀ x : Call G, (.inr x, true) ∈ l → stage x.step = 3 → Lead x.dg x.seat → ∀ τ ∈ x.live, Sure l t.b x τ
  paid : ∀ p ∈ t.T, p.1 < G.maxRuns ∧ p.2 < 32 ∧ ∃ x : Call G, ∃ r, (.inr x, r) ∈ l ∧ stage x.step = 3 ∧ Lead x.dg x.seat ∧ x.no = p.1 ∧ p.2 ∈ x.ts
variable {t δ}

theorem Whole.cons (e) (w : Whole l d) : Whole (e :: l) d := fun j hj => (w j hj).cons e
theorem true_congr {b' : Box G} (k : 1 ≤ stage x.step) (e : b'.notes x.first = b.notes x.first) : b'.True x τ ↔ b.True x τ := by
  unfold Box.True Box.err
  rw [Nat.sub_add_cancel k, show back x.dg (stage x.step) = x.first from rfl, e]
theorem Sure.keep {b' : Box G} {e} (k : 1 ≤ stage x.step) (h : ∀ d, Whole l d → b'.notes d = b.notes d) (S : Sure l b x τ) :
    Sure (e :: l) b' x τ := ⟨(true_congr k (h _ S.2)).2 S.1, Whole.cons e S.2⟩
theorem not_whole (o : Ok l (.inr c)) : ¬ Whole l c.dg := fun w => o.fresh (w _ o.1.seat.1)
theorem sends_notes (o : Ok l (.inr c)) (u v : Vals) : ∀ d, Whole l d → (b.sends c u v).2.notes d = b.notes d := fun d w => by
  have : d ≠ c.dg := fun e => not_whole o (e ▸ w)
  show (if b.Last c then update b.notes c.dg _ else b.notes) d = _
  split_ifs
  exacts [update_of_ne this .., rfl]
theorem sends_marked (m : Marked l b) (u v : Vals) : Marked ((.inr c, true) :: l) (b.sends c u v).2 := fun j d => by
  rw [sent_cons, ← m j d]
  show (update b.marks c.seat (update (b.marks c.seat) c.dg (some _)) j d).isSome ↔ _
  by_cases e : j = c.seat
  · subst e; by_cases e' : d = c.dg
    · subst e'; simp
    · simp [update_of_ne e', Ne.symm e']
  · simp [update_of_ne e, Ne.symm e]
theorem sends_pads (u v : Vals) (h : d = c.dg ∨ (b.pads d).isSome) : ((b.sends c u v).2.pads d).isSome := by
  show (update b.pads c.dg (some _) d).isSome
  by_cases e : d = c.dg
  · subst e; simp
  · rw [update_of_ne e]; exact h.resolve_left e
theorem Inv.quiet (I : Inv l t) {z : Ask G} {r : Bool} (o : Ok l z) (q : ∀ c, (z, r) ≠ (.inr c, Bool.true)) {b' : Box G} {T' : Finset (ℕ × ℕ)}
    (e : b'.marks = t.b.marks ∧ b'.pads = t.b.pads ∧ b'.notes = t.b.notes)
    (hT : ∀ p ∈ T', p ∈ t.T ∨ p.1 < G.maxRuns ∧ p.2 < 32 ∧ ∃ x : Call G, z = .inr x ∧ stage x.step = 3 ∧ Lead x.dg x.seat ∧ x.no = p.1 ∧ p.2 ∈ x.ts) :
    Inv ((z, r) :: l) ⟨b', t.act, T'⟩ := by
  have old {x : Call G} (h : (.inr x, Bool.true) ∈ (z, r) :: l) : (.inr x, Bool.true) ∈ l := (List.mem_cons.1 h).resolve_left fun h => q x h.symm
  have nt : ∀ d, Whole l d → b'.notes d = t.b.notes d := fun d _ => by rw [e.2.2]
  refine ⟨⟨o, I.good⟩, fun j d => ?_, fun d a h => ?_, fun x h => I.all x (old h), fun x h k L τ hτ => (I.passed x (old h) k L τ hτ).keep (by omega) nt,
    fun p hp => ?_⟩
  · show (b'.marks j d).isSome ↔ _
    rw [e.1, I.marked]; exact ⟨(·.cons _), fun ⟨x, h, e⟩ => ⟨x, old h, e⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := I.act d a h
    exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4, by show (b'.pads d).isSome; rwa [e.2.1],
      fun τ hτ => (h6 τ hτ).imp_right (·.keep (by omega) nt), fun D => Whole.cons _ (h7 D)⟩
  · rcases hT p hp with h | ⟨h1, h2, x, rfl, h⟩
    · obtain ⟨h1, h2, x, r', hx, h⟩ := I.paid p h; exact ⟨h1, h2, x, r', List.mem_cons_of_mem _ hx, h⟩
    · exact ⟨h1, h2, x, r, List.mem_cons_self, h⟩
theorem Inv.sends (I : Inv l t) (o : Ok l (.inr c)) (u v : Vals) (a : Option (Call G × (ℕ → Prop) × Prop))
    (ha : ∀ y ∈ a, (y.1 = c ∨ (.inr y.1, Bool.true) ∈ l) ∧ y.1.dg = c.dg ∧ stage y.1.step = 2 ∧ Lead c.dg y.1.seat ∧
      (∀ τ ∈ y.1.live, y.2.1 τ ∨ Sure l t.b y.1 τ) ∧ (y.2.2 → t.b.Last c))
    (some' : (t.act c.dg).isSome ∨ stage c.step = 2 ∧ Lead c.dg c.seat → a.isSome)
    (pass : stage c.step = 3 → Lead c.dg c.seat → ∀ τ ∈ c.live, Sure l t.b c τ) :
    Inv ((.inr c, Bool.true) :: l) ⟨(t.b.sends c u v).2, update t.act c.dg a, t.T⟩ := by
  have nt := sends_notes (b := t.b) o u v
  refine ⟨⟨o, I.good⟩, sends_marked I.marked u v, fun d y h => ?_, fun x h k L => ?_, fun x h k L τ hτ => ?_, fun p hp => ?_⟩
  · by_cases e : d = c.dg
    · subst e
      obtain ⟨h1, h2, h3, h4, h6, h7⟩ := ha y (by simpa using h)
      refine ⟨h1.elim (fun e => e ▸ List.mem_cons_self) (List.mem_cons_of_mem _), h2, h3, h4, sends_pads u v (.inl rfl),
        fun τ hτ => (h6 τ hτ).imp_right (·.keep (by omega) nt), fun D j hj => sent_cons.2 ?_⟩
      by_cases ej : j = c.seat
      exacts [.inl ⟨rfl, ej.symm, rfl⟩, .inr (I.marked.last.1 (h7 D) j (mem_erase.2 ⟨ej, hj⟩))]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := I.act d y (by simpa [update_of_ne e] using h)
      exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4, sends_pads u v (.inr h5), fun τ hτ => (h6 τ hτ).imp_right (·.keep (by omega) nt),
        fun D => Whole.cons _ (h7 D)⟩
  · by_cases e : x.dg = c.dg
    · show ∃ y, update t.act c.dg a x.dg = some y
      rw [e, update_self, ← Option.isSome_iff_exists]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact some' (.inr ⟨k, L⟩)
      · exact some' (.inl (Option.isSome_iff_exists.2 (e ▸ I.all x h k L)))
    · show ∃ y, update t.act c.dg a x.dg = some y
      rw [update_of_ne e]
      exact I.all x ((List.mem_cons.1 h).resolve_left fun h => e (by cases h; rfl)) k L
  · rcases List.mem_cons.1 h with h | h
    · cases h; exact (pass k L τ hτ).keep (by omega) nt
    · exact (I.passed x h k L τ hτ).keep (by omega) nt
  · obtain ⟨h1, h2, x, r', hx, h⟩ := I.paid p hp; exact ⟨h1, h2, x, r', List.mem_cons_of_mem _ hx, h⟩

theorem chain (g : Good l) {r} (h : (.inr c, r) ∈ l) : ∀ k ≤ stage c.step, ∃ y : Call G, ∃ r', (.inr y, r') ∈ l ∧ y.dg = back c.dg k ∧
    stage y.step + k = stage c.step
  | 0, _ => ⟨c, r, h, rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨y, r', hy, e, s⟩ := chain g h k (by omega)
    obtain ⟨z, hz, F⟩ := g.follows hy (by omega)
    exact ⟨z, true, hz, by rw [F.2.2.1, e, back_back], by have := F.2.2.2.1; omega⟩
theorem Inv.none (I : Inv l t) (o : Ok l (.inr c)) {k} (hk : k ≤ stage c.step) (h2 : stage c.step ≠ k + 2) : t.act (back c.dg k) = Option.none := by
  have g : Good ((.inr c, Bool.true) :: l) := ⟨o, I.good⟩
  obtain ⟨y, r, hy, e, s⟩ := chain g List.mem_cons_self k hk
  rcases ha : t.act (back c.dg k) with _ | a
  · rfl
  obtain ⟨h1, h3, h4, -⟩ := I.act _ a ha
  have := (g.same hy (List.mem_cons_of_mem _ h1) (e.trans h3.symm)).2
  rw [this] at s; omega
theorem ns_fst (d k) : (t.ns δ d k).1 = 0 := by
  unfold St.ns; rcases t.act d with _ | a
  · rfl
  · dsimp only [Option.elim]; split_ifs <;> rfl
theorem sh_none (h : t.act d = none) : t.sh δ d = 0 := by rw [St.sh, h]; rfl
theorem ns_none (h : t.act d = none) : t.ns δ d = 0 := by rw [St.ns, h]; rfl
theorem Inv.err (I : Inv l t) (o : Ok l (.inr c)) {k} (hk : k + 1 ≤ stage c.step) (h2 : stage c.step ≠ k + 3) :
    (t.lift δ).err c k = t.b.err c k := by rw [St.lift, shift_err, ns_none (I.none o hk h2), sub_zero]
theorem Inv.true (I : Inv l t) (o : Ok l (.inr c)) (k : 1 ≤ stage c.step) : (t.lift δ).True c τ ↔ t.b.True c τ := by
  unfold Box.True; rw [I.err o (by omega) (by omega)]
theorem ite_iff {V : Type} {p p' : Prop} {i : Decidable p} {i' : Decidable p'} {a e : V} (h : p ↔ p') : @ite V p i a e = @ite V p' i' a e :=
  @if_congr V p p' i i' _ _ _ _ h rfl rfl
theorem Inv.ideal (I : Inv l t) (o : Ok l (.inr c)) (u : Vals) : Brief.ideal c (t.lift δ) u = Brief.ideal c t.b u := by
  have e {k} := I.err (δ := δ) (k := k) o
  have tr {τ} := I.true (δ := δ) (τ := τ) o
  unfold Brief.ideal
  rcases hs : c.step with _ | _ | _ | _ | gv | gv | _ <;> rw [hs] at e tr <;> try rfl
  · refine congrArg (cut _) (funext fun k => Prod.ext rfl (ite_iff ?_))
    rw [tr (show 1 ≤ 2 by decide), e (k := 0) (show 1 ≤ 2 by decide) (show 2 ≠ 3 by decide)]
  · have p (g) : ((t.lift δ).err c 0 g).1 = (t.b.err c 0 g).1 := by rw [St.lift, shift_err, Pi.sub_apply, Prod.fst_sub, ns_fst, sub_zero]
    refine congrArg (cut _) (funext fun k => ite_iff ?_)
    simp only [tr (show 1 ≤ 3 by decide), e (k := 1) (show 2 ≤ 3 by decide) (show 3 ≠ 4 by decide), p]
theorem ideal_add (k2 : stage c.step = 2) (e : x.dg = c.dg ∧ x.step = c.step) {A} (hA : ∀ τ, A τ → ¬ b.True c τ) (u : Vals) :
    ideal c b (u + vec x A δ) = ideal c b u + vec x A δ := by
  have lv : x.live = c.live := by rw [Call.live, Call.live, Call.ts, Call.ts, e.1, e.2]
  unfold ideal
  rcases hs : c.step with _ | _ | _ | _ | gv | gv | _ <;> rw [hs] at k2 <;> try cases k2
  funext k
  refine Prod.ext ?_ ?_
  · simp only [cut, Pi.add_apply, Prod.fst_add, vec_fst, add_zero]
  · simp only [cut, Pi.add_apply, Prod.snd_add]
    by_cases o : x.Own k ∧ A (tryAt x k)
    · have h1 := o.1.1
      have h2 := hA _ o.2
      rw [lv, e.1] at h1
      rw [tryAt, lv, e.1] at h2
      rw [if_pos h1, if_pos h1, if_neg fun h => h2 h.1, if_neg fun h => h2 h.1]
    · simp only [vec_off o, add_zero]; congr
theorem Inv.whole_first (I : Inv l t) (o : Ok l (.inr c)) (k2 : stage c.step = 2) (L : t.b.Last c) : Whole l c.first := by
  obtain ⟨y, hy, F⟩ := o.2.2.2 (by omega)
  have w : Whole l y.dg := fun j hj => by
    rw [F.2.2.1] at hj ⊢
    by_cases e : j = c.seat
    · exact ⟨y, hy, F.1.trans e.symm, F.2.2.1⟩
    obtain ⟨z, hz, rfl, ez⟩ := I.marked.last.1 L j (mem_erase.2 ⟨e, hj⟩)
    obtain ⟨z', hz', F'⟩ := I.good.follows hz (by rw [((o.2.2.1 z _ hz).same ez).2]; omega)
    exact ⟨z', hz', F'.1, ez ▸ F'.2.2.1⟩
  have := I.good.whole_back hy (by have := F.2.2.2.1; omega) w
  rw [F.2.2.1, back_back] at this
  rwa [Call.first, k2]
theorem true_follows (F : c.Follows x) (k : 2 ≤ stage c.step) : b.True x τ ↔ b.True c τ := by
  have s := F.2.2.2.1
  have e : b.err x (stage x.step - 1) = b.err c (stage c.step - 1) := by
    unfold Box.err
    rw [F.2.2.1, back_back, show 1 + (stage x.step - 1 + 1) = stage c.step - 1 + 1 by omega,
      show stage c.step - 1 = 1 + (stage x.step - 1) by omega]
    simp [back, List.getD_eq_getElem?_getD, add_comm]
  unfold Box.True; rw [e, F.ts]
theorem true_same (e : x.dg = c.dg ∧ x.step = c.step) : (b.True x τ ↔ b.True c τ) ∧ x.live = c.live ∧ x.first = c.first := by
  simp only [Box.True, Box.err, Call.live, Call.ts, Call.first, e.1, e.2, and_self]
end MoulinHelped.Adaptive.Brief.Hid
