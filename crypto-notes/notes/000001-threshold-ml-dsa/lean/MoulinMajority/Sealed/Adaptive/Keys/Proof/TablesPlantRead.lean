import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesPlantBase
import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesKeeps
/-! # Keys as names in the box: each read has one answer on both sides -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Adaptive.Sealed.Thin (pair_comm)
open MoulinMajority.Linking.Name (rest Known)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {m : ℕ} {W : Gear G} {c : Ghost G} {late : Bool} {s s' : Chest G} {F : List (Party G)} {a : Shown G} {b : Aux G m}
  {t : Names G m} {T : Tab (Below G)} {T' : Tab (Both G m)} {l : Nums G m} {o : ℝ≥0∞ → ℝ≥0∞ → Prop}
attribute [local irreducible] pairOf

/-- Each hidden name has one handle of its pair, listed with the first record of the name. -/
structure Listed (s : Chest G) (l : Nums G m) : Prop where
  mem : ∀ e ∈ l, e.1 ∈ s.named ∧ e.1.hidden ∧ e.2.1.1 = pairOf e.1.i e.1.j
  inj : ∀ e ∈ l, ∀ e' ∈ l, e.2 = e'.2 → e = e'
  first : ∀ e ∈ l, slot l (sign e.1) = some e
  all : ∀ z ∈ s.named, z.hidden → (slot l (sign z)).isSome
/-- The two ends of a hidden name read the same two points. -/
theorem twin_points (h : Inv W c s) (sound : Sound s.ring) {z z' : Named G} (m : z ∈ s.named) (m' : z' ∈ s.named) (u : z.hidden) (u' : z'.hidden)
    (e : (z.i, z.j, z.h) = (z'.j, z'.i, z'.h)) : z.theirs = z'.mine := by
  obtain ⟨ei, ej, eh⟩ : z.i = z'.j ∧ z.j = z'.i ∧ z.h = z'.h := by simpa using e
  obtain ⟨n, y, a₁, a₂, a₃, a₄, a₅⟩ := (h.fine z' m').sent u'
  refine Prod.ext ?_ (by rw [(h.fine z m).theirs, (h.fine z' m').mine, ei, ej, eh])
  rcases (h.fine z m).taken u with w | ⟨n', y', b₁, b₂, b₃⟩
  · exact (sound.2 y (List.mem_of_getElem? a₂) (by rwa [a₄, a₅, ← ei, ← ej, ← eh])).elim
  · obtain ⟨l, e₁⟩ := List.getElem?_eq_some_iff.1 a₂; obtain ⟨l', e₂⟩ := List.getElem?_eq_some_iff.1 b₁
    obtain rfl : n = n' := (List.Nodup.getElem_inj_iff sound.1 (hi := by simpa using l) (hj := by simpa using l')).1 (by
      rw [List.getElem_map, List.getElem_map, e₁, e₂, a₅, b₂, ei, ej, eh])
    cases a₂.symm.trans b₁
    rw [b₃ (a₃.trans ej.symm), a₁]
/-- The key behind a hidden name is the name of its handle. -/
theorem known_value (h : Inv W c s) (sound : Sound s.ring) (n : Listed s l) {z e y κ} (m : z ∈ s.named) (u : z.hidden) (w : slot l (sign z) = some e)
    (k : Set late κ T T' e y) : Known (belowLaw G) (Chest.value peek z) y T := by
  obtain ⟨-, -, p, q, -, -, k₁, k₂⟩ := k
  obtain ⟨w₁, w₂⟩ := slot_some w
  obtain ⟨m', u', -⟩ := n.mem e w₁
  obtain ⟨w₂, w₃⟩ := Prod.mk.inj w₂
  rcases pair_cases w₂ with v | v <;> obtain ⟨v₁, v₂⟩ := Prod.mk.inj v
  · obtain rfl := h.once _ m' _ m (by rw [v₁, v₂, w₃])
    exact joined_plant p y q ▸ k₂.bind (k₁.bind (Known.pure _ _))
  · rw [← joined_plant p y q, joined_comm, Chest.value, twin_points h sound m m' u u' (by rw [v₁, v₂, w₃]), ← twin_points h sound m' m u' u (by rw [v₁, v₂, w₃])]
    exact k₁.bind (k₂.bind (Known.pure _ _))
theorem point_shown {g : OnBytes.Ring G} {k y n} (e : (g.point true k y).1 = .inr n) : n ∈ g.shown := by
  unfold OnBytes.Ring.point at e
  cases w : g.shown.find? fun n => true ∧ ∃ c ∈ g.made[n]?, c.key = k ∧ c.ct ∈ OnBytes.tails y with
  | none => rw [w] at e; cases e
  | some n' => rw [w] at e; cases e; exact List.mem_of_find?_eq_some w
theorem finding_late {H N X : Type} {may : H → X → Prop} {t : List (H × N)} {y u} {P : H × N → Bool} (h : ∀ p, P p ↔ p.2 = y ∧ may p.1 u) :
    finding may true t y u = t.find? P := by
  rw [finding, if_pos rfl, show P = fun p => decide (p.2 = y ∧ may p.1 u) from funext fun p => Bool.eq_iff_iff.2 ((h p).trans decide_eq_true_iff.symm)]
theorem ask_other {m : Type → Type 1} {k : Vault G} {rd : (c : Cell G) → m c.Ans} {rest : (x : Point G) → m x.Ans} {y u} (h : y ≠ k.keys.1 u.pair) :
    k.ask rd rest (.keyed y u) = rest (.keyed y u) := by simp only [Vault.ask]; exact if_neg fun d => h d.2.2
theorem tie_atom (mean : Mean o) (h : Inv W c s) (sound : Sound s.ring) (n : Listed s b.nums) (f : s.vault.fallen ⊆ F) {x} (y : Atom G) (fit : Fit s x y) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) ((plain late).run s a y) (boxRun side (askIn late t) (evalIn late) s b y) := by
  have down {e} (m : e ∈ b.nums) (u : e.1.i ∈ s.vault.fallen ∨ e.1.j ∈ s.vault.fallen) : Sealed.Opened F e.2.1.1 :=
    (n.mem e m).2.2 ▸ pair_opened (u.imp (f ·) (f ·))
  cases y with
  | ora z => exact tie_free mean (z := .inr z) ⟨nofun, nofun, nofun⟩ nofun
  | cell y => exact tie_free mean (z := .inl (.inl y)) ⟨fun _ _ e => by cases e; exact fit, nofun, nofun⟩ nofun
  | extra y =>
    refine tie_free mean (z := .inl (.inr y)) ⟨nofun, fun k u e => ?_, fun _ _ e => by cases e; exact fit.elim⟩ fun _ _ e => by cases e; exact fit.elim
    cases e; cases u
    · cases fit
    · cases fit.1
    · cases fit
  | half k y =>
    refine tie_point mean (fun _ e => .inl (point_shown e)) fun e m w => down m ?_
    obtain ⟨n', y', e₁, e₂, e₃, e₄, -⟩ := (h.fine _ (n.mem e m).1).sent (n.mem e m).2.1
    obtain ⟨_, e', u⟩ := (h.shown n').1 (point_shown (w ▸ e₁))
    cases e₂.symm.trans e'; rwa [e₃, e₄] at u
  | value z =>
    refine (tie_point mean (fun k e => .inr ⟨z, fit.1, .inl (Prod.ext e rfl)⟩) fun e m w => ?_).bind fun _ =>
      (tie_point mean (fun k e => .inr ⟨z, fit.1, .inr (Prod.ext e rfl)⟩) fun e m w => down m ?_).bind fun _ => .pure _
    · have := input_inj W (h.fine _ (n.mem e m).1).ne (((h.fine _ (n.mem e m).1).mine.symm.trans (congrArg Prod.snd w)).trans (h.fine z fit.1).mine)
      exact (fit.2 (h.once _ (n.mem e m).1 _ fit.1 this ▸ (n.mem e m).2.1)).elim
    · have := input_inj W (h.fine _ (n.mem e m).1).ne (((h.fine _ (n.mem e m).1).mine.symm.trans (congrArg Prod.snd w)).trans (h.fine z fit.1).theirs)
      obtain ⟨v₁, v₂, -⟩ : e.1.i = z.j ∧ e.1.j = z.i ∧ e.1.h = z.h := by simpa using this
      rw [v₁, v₂]; exact ((h.fine z fit.1).down fit.2).symm
  | keyed y u =>
    intro K K' k T T' w
    have := w.lists
    simp only [plain, boxRun, askIn]
    cases late
    · obtain rfl : a = [] := this
      exact tie_base mean y u K K' k T T' w
    rw [finding_late (P := fun p => p.2 = y ∧ may p.1 u) fun _ => decide_eq_true_iff]
    rcases Many.find_both (P := fun z => z.1.1 = u.pair ∧ z.2 = y) (P' := fun p => p.2 = y ∧ may p.1 u) this (fun z p ⟨v, e, e₁, e₂⟩ => by
      rw [← v, ← e₂, may, (n.mem e (slot_some e₁).1).2.2, ← (slot_some e₁).2]; exact decide_eq_decide.2 and_comm) with ⟨e, e'⟩ | ⟨z, p, e, e', -, d, d₁, d₂⟩
    · rw [e, e']; exact tie_base mean y u K K' k T T' w
    · rw [e, e']
      have v := List.find?_some e
      replace v := (of_decide_eq_true v).1
      rw [Option.elim_some, Option.elim_some, ← d₂]
      exact tie_own mean n.inj (v ▸ d₁) K K' k T T' w
  | use z u =>
    obtain ⟨e, w⟩ := Option.isSome_iff_exists.1 (n.all z fit.1 fit.2.1)
    have p : may e.2 u := (n.mem e (slot_some w).1).2.2.trans ((congrArg Prod.fst (slot_some w).2).trans fit.2.2.1.symm)
    simp only [plain, boxRun, w, Option.elim_some, dif_pos p, evalIn]
    cases late
    swap
    · exact tie_own mean n.inj (fit.2.2.1 ▸ w)
    intro K K' k T T' v
    obtain ⟨y, q⟩ := v.set e (slot_some w).1
    rw [if_neg nofun, if_neg nofun, LawfulMonad.bind_assoc, known_then (known_value h sound n fit.1 fit.2.1 w q), ask_other fun d => q.2.1 rfl (d.trans (congrArg _ p.symm))]
    exact (congrArg (· true) (lazy_ask_some (ν := bothLaw G m) (z := .inr (.name e.2)) (fun y => .ask (.inr (.base y u)) K') q.1)).symm ▸ tie_base mean y u K K' k T T' v

/-! ## A fall shows names -/
/-- One name is shown, and the stream at its first point is set. -/
def setting (b : Aux G m) (z : Named G) : Prog _ (Up G m) (Aux G m) := (slot b.nums (sign z)).elim (pure b) fun e =>
  .ask (.inl (.show e.2)) fun y => do
    let v ← raw (fun z => .ask (.inr z) .ret) e.1.theirs; let u ← raw (fun z => .ask (.inr z) .ret) e.1.mine
    pure { b with fixed := b.fixed ++ [(e.1.mine, plant u y v)] }
theorem shown_all (h : Inv W c s) (sound : Sound s.ring) (L : List (Named G)) (u : ∀ z ∈ L, z ∈ s.named ∧ z.hidden) : ∀ a b (t : Names G m), Listed s b.nums →
    Tabs late s F a b t T T' → ∃ d b' t', Known (belowLaw G) (L.mapM fun z => (sign z, ·) <$> Chest.value peek z) d T ∧
      Known (bothLaw G m) ((L.foldlM setting b).serve (below late) t) (b', t') T' ∧ b'.nums = b.nums ∧ Tabs late s F (if late then a ++ d else a) b' t' T T' ∧
      ∀ e ∈ b.nums, (b.fixed.lookup e.1.mine).isSome ∨ e.1 ∈ L → (b'.fixed.lookup e.1.mine).isSome := by
  induction L with
  | nil => exact fun a b t _ w => ⟨[], b, t, Known.pure _ _, Known.pure _ _, rfl, by simpa using w, fun _ _ v => v.resolve_right nofun⟩
  | cons z L ih =>
    intro a b t n w
    obtain ⟨m, hid⟩ := u z (.head _)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (n.all z m hid)
    obtain ⟨y, q⟩ := w.set e (slot_some he).1
    have kv := known_value h sound n m hid he q
    obtain ⟨q₁, -, p, v, k₁, k₂, -, k₄⟩ := q
    obtain ⟨d, b', t', d₁, d₂, d₃, d₄, d₅⟩ := ih (fun z m => u z (.tail _ m)) (if late then a ++ [(sign z, y)] else a)
      { b with fixed := b.fixed ++ [(e.1.mine, plant p y v)] } (t ++ [(e.2, y)]) n { w with
        right := fun x m => (List.mem_append.1 m).elim (w.right x) fun m => by cases List.mem_singleton.1 m; exact k₄
        there := fun e m o => lookup_left (w.there e m o)
        lists := by
          have := w.lists
          cases late
          exacts [this, List.rel_append this (.cons ⟨rfl, e, he, rfl⟩ .nil)] }
    refine ⟨(sign z, y) :: d, b', t', ?_, ?_, d₃, by cases late <;> simpa using d₄, fun e' m' o => d₅ e' m' ?_⟩
    · rw [List.mapM_cons]; exact (kv.map _).bind (d₁.bind (Known.pure _ _))
    · rw [List.foldlM_cons, MoulinMajority.Sessions.serve_bind']
      refine Known.bind (b := (_, t ++ [(e.2, y)])) ?_ d₂
      rw [setting, he, Option.elim_some]
      refine Known.bind (ν := bothLaw G _) (p := .ask (.inr (.name e.2)) fun y : Dig => .ret (y, t ++ [(e.2, y)])) (Known.ask q₁ _) ?_
      simp only [MoulinMajority.Sessions.serve_bind', raw_below, bind_map_left]
      exact k₂.bind (k₁.bind (Known.pure _ _))
    · rcases o with o | o
      · exact .inl (lookup_left o)
      rcases List.mem_cons.1 o with o | o
      · cases (o ▸ n.first e' m').symm.trans he; exact .inl lookup_last
      · exact .inr o
end MoulinMajority.Adaptive.Sealed.Keys.Veiled
