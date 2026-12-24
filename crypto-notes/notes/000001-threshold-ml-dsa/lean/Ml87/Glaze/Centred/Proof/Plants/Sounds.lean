import Ml87.Glaze.Centred.Proof.Plants.SoundsTools
import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.Sounds` at the constants of ML-DSA-87.
/-! # A sound state seldom fails -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Sounding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
open Order (Reach Table world_pub reach_peek reach_stop)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}

/-! ## Cells under agree -/
section
variable {E σ : Type} {RE : E → Type} {H : (x : E) → σ → PMF (RE x × σ)} {p : Prog (Sub π Γ E) (Sub.Ans RE) α}
def calm : Sub π Γ E → ℕ | .safe (.put ..) | .safe (.use _ _ (.agree ..)) => 1 | _ => 0
theorem calm_puts (h : Paid calm p 0) : Paid puts p 0 := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih =>
    refine ⟨le_trans ?_ h.1, fun r => (ih r ((h.2 r).mono (Nat.sub_le ..))).mono (Nat.zero_le _)⟩
    unfold puts; split <;> [rfl; exact Nat.zero_le _]
/-- The cells under agree stay, but for those that `K` names. -/
def Stay (K : Dig → Party Γ.ρ → Party Γ.ρ → Prop) (T T' : Table π Γ R₀) : Prop :=
  ∀ sid salt a b y, ¬ K sid a b → T' (.cell sid (.agree salt a b y)) = T (.cell sid (.agree salt a b y))
theorem calm_stay (h : Paid calm p 0) (K) (s : Safe π Γ R₀ × σ) : Reach (world C 5 z u H) p s fun _ s' => Stay K s.1.2 s'.1.2 := by
  induction p generalizing s with
  | ret a => exact .pure fun _ _ _ _ _ _ => rfl
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b hb) s r hr
  | ask y f ih =>
    refine (Reach.call (P := fun _ s' => Stay K s.1.2 s'.1.2) fun r hr => ?_).seq fun a s₁ e => (ih a ((h.2 a).mono (Nat.sub_le ..)) s₁).mono
      fun _ _ e' _ _ _ _ _ k => (e' _ _ _ _ _ k).trans (e _ _ _ _ _ k)
    by_cases c : ∃ x, y = .safe x ∧ Loud x
    swap
    · exact fun _ _ _ _ _ _ => world_unwatched (fun x e l => c ⟨x, e, l⟩) hr _ one_ne_zero
    obtain ⟨x, rfl, c⟩ := c
    unfold Loud at c; split at c
    · rw [world_pub] at hr; obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e
      intro _ _ _ _ _ _; simp [(mem_ro _ ha).1]
    · cases h.1
    · cases h.1
    · cases c
end
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ} {X : Fin R → Full Γ} {m m' : Mach π D R} {T T' : Table π Γ R₀} {Q k k' : ℕ}
  {w : Safe π Γ R₀ × Outer D R} {i : Party Γ.ρ} {run : ℕ}
abbrev W (test) (C : Finset (Party Γ.ρ)) (n Qr) (z : Stock Γ π R₀) (u) (X : Fin R → Full Γ) := under (D := D) test C n Qr 5 z u X
theorem calm_fetch {cm} {y : Use Γ.ρ} (h : calm (E := Ext D R) (π := π) (.safe (.use i cm y)) = 0) : Paid calm (fetch C i cm y : Code π D R _) 0 :=
  .ite (.call h.le) (.next (.call le_rfl) fun _ => by cases y <;> exact .call le_rfl)
theorem puts_fetch {cm} {y : Use Γ.ρ} : Paid puts (fetch C i cm y : Code π D R _) 0 := .ite (.call le_rfl) (.next (.call le_rfl) fun _ => by cases y <;> exact .call le_rfl)
/-- A read under agree fills no cell but its own. -/
theorem fetch_stay {cm sid salt a b y} (e : (w.1.1.sec (i, cm)).sid = some sid) : Reach (W test C n Qr z u X) (fetch C i cm (.agree salt a b y)) w
    fun _ w' => w'.1.1 = w.1.1 ∧ Stay (fun s a' b' => s = sid ∧ a' = a ∧ b' = b) w.1.2 w'.1.2 := by
  refine .and (fun r hr => ((Keeps.fetch ..).ends hr).2) ?_
  unfold fetch; split
  · refine .call fun r hr => ?_
    simp only [W, under, world_use] at hr; split at hr
    · obtain ⟨c, hc, f⟩ := (PMF.mem_support_map_iff ..).1 hr; cases f
      intro s _ a' b' _ k
      rw [e] at hc; dsimp only; rw [(mem_ro _ hc).1]
      exact update_of_ne (fun f => k (by cases f; exact ⟨rfl, rfl, rfl⟩)) ..
    · cases (PMF.mem_support_pure_iff ..).1 hr
  · refine calm_stay ?_ _ w
    exact .next (.call le_rfl) fun _ => .call le_rfl
/-- An empty cell meets a given string seldom. -/
theorem fetch_guess {cm sid salt l y} (v : B32) (hi : i ∉ C) (hl : l ∉ C) (e : (w.1.1.sec (i, cm)).sid = some sid) (free : w.1.2 (.cell sid (.agree salt l i y)) = none) :
    Risk (W test C n Qr z u X) (fetch C i cm (.agree salt l i y)) w (1 / 2 ^ 256) fun a _ => a ≠ v := by
  rw [fetch, if_pos (by simp [Use.group, hi, hl]), Risk, safe, val_call]
  simp only [W, under, world_use]; split
  · rw [e, Option.getD_some, ro_none _ free, mean_map, mean_map]
    refine (mean_mono _ fun a _ => ind_mono not_not.1).trans (((mean_ind_eq (Common.unif B32) v).trans (unif_apply v)).trans_le (le_of_eq ?_))
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 ^ 32 = 2 ^ 256 by norm_num, Nat.cast_pow, Nat.cast_ofNat, one_div]
  · exact (mean_pure ..).trans_le zero_le

/-! ## The invariant -/
variable (C) in
structure Good (Q k : ℕ) (m : Mach π D R) (T : Table π Γ R₀) : Prop where
  clean : Clean C Q k m (digestAt T)
  cells : ∀ sid salt a b y, T (.cell sid (.agree salt a b y)) ≠ none → (sid, a, b) ∈ m.told ∨ (sid, b) ∈ m.checked
  once : ¬ m.twice
  sent : ¬ m.forged
theorem Good.cells' (h : Good C Q k m T) {K} (e : Stay K T T') (t : m.told ⊆ m'.told) (c : m.checked ⊆ m'.checked)
    (new : ∀ sid a b, K sid a b → (sid, a, b) ∈ m'.told ∨ (sid, b) ∈ m'.checked) (sid salt a b y) (f : T' (.cell sid (.agree salt a b y)) ≠ none) :
    (sid, a, b) ∈ m'.told ∨ (sid, b) ∈ m'.checked :=
  (Classical.em (K sid a b)).elim (new _ _ _) fun k => (h.cells sid salt a b y (e _ _ _ _ _ k ▸ f)).imp (@t _) (@c _)
/-- The chance of a fault for each point. -/
def rate (Q : ℕ) : ℝ≥0∞ := 1 / 2 ^ 256 + 2 * (Q / 2 ^ 512)
theorem le_rate (k : ℕ) : k * (Q / 2 ^ 512 : ℝ≥0∞) ≤ k * rate Q := by rw [rate, two_mul]; gcongr; exact le_add_self.trans le_add_self
/-- The call keeps the invariant, but for a small chance. -/
def Keeping (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (X : Fin R → Full Γ) (Q k : ℕ) (y : Inner π Γ) (m : Mach π D R) (w : Safe π Γ R₀ × Outer D R) : Prop :=
  Risk (W test C n Qr z u X) (answer test C U 1 z X y m) w (cost y * rate Q) fun r w' => Good C Q k (r.2.after C y r.1) w'.1.2
theorem plain {y} (h : Good C Q (k + cost y) m w.1.2) (c : Paid calm (answer test C U 1 z X y m) 0)
    (e : Reach (W test C n Qr z u X) (answer test C U 1 z X y m) w fun r _ => Alike m r.2)
    (a : ∀ v (m' : Mach π D R) (T : Table π Γ R₀), Good C Q k m' T → Good C Q k (m'.after C y v) T) : Keeping test C U n Qr z u X Q k y m w :=
  (((h.clean.run (calm_puts c) (Paying.answer y)).both (calm_stay c (fun _ _ _ => False) w)).both e).mono (le_rate _) fun r _ g => a _ _ _ <| by
    rw [g.2]; exact ⟨g.1.1.same le_rfl rfl rfl rfl rfl rfl, h.cells' g.1.2 le_rfl le_rfl nofun, h.once, h.sent⟩
theorem Good.note (h : Good C Q k m T) (y) : Good C Q k (m.note y) T := by cases y <;> exact ⟨h.1.same le_rfl rfl rfl rfl rfl rfl, h.2, h.3, h.4⟩
theorem calm_asking (c) (x : Ask₅ Γ π) : Paid calm (asking C 1 c x m) 0 := by cases x <;> exact .map _ (.register ..)

/-! ## The calls that change what the invariant reads -/
theorem keeps_toss (h : Good C Q (k + 1) m w.1.2) : Keeping test C U n Qr z u X Q k (.act i run .toss) m w := by
  have few : {c | w.1.2 (.pub (.coin i c)) ≠ none}.encard ≤ Q := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun c => (w.1.2 (.pub (.coin i c))).getD 0) (fun c hc => ?_) fun c hc c' hc' e => ?_) (le_self_add.trans (h.clean.room none))
    · obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 hc; exact .inl ⟨.coin i c, by simp [digestAt, e]⟩
    · obtain ⟨d, f⟩ := Option.ne_none_iff_exists'.1 hc; obtain ⟨d', f'⟩ := Option.ne_none_iff_exists'.1 hc'
      simp only [f, f', Option.getD_some] at e
      cases h.clean.apart (.coin i c) (.coin i c') d f (e ▸ f'); rfl
  refine ((Risk.sample (P := fun c w' => w' = w ∧ w.1.2 (.pub (.coin i c)) = none) ((mean_mono _ fun c _ => ind_mono fun a b => a ⟨rfl, b⟩).trans (hits few))).bind
    fun c _ g => g.1 ▸ Risk.map (((read_risk (.coin i c) h.clean).both (calm_stay (.call le_rfl) (fun _ _ _ => False) w)).mono le_rfl fun cm w' a => ?_)).mono
    (by simp [cost, rate, two_mul]) fun _ _ => id
  obtain ⟨f, miss⟩ := a.1.2 g.2
  refine ⟨{ a.1.1 with tossed := ?_ }, h.cells' a.2 le_rfl le_rfl nofun, fun t => t.elim h.once fun t => ?_, h.sent⟩
  · rintro l d (e | e)
    exacts [by cases e; exact ⟨c, f⟩, a.1.1.tossed l d e]
  · exact miss cm rfl (.inl ((h.clean.tossed i cm t).elim fun c e => ⟨_, e⟩))
theorem Clean.numbered {d} (h : Clean C Q (k + 1) m d) {sid cms coins O o} (lists : ∀ l, ∀ y ∈ O l, y.2.cms = cms)
    (ok : o ≠ none → ∀ l ∈ C, ∀ x, d (.coin l x) = some (cms l) → x = coins l) (e₁ : m'.number = update m.number sid o) (e₂ : m'.opened = update m.opened sid O)
    (e₃ : m'.coins = update m.coins sid coins) (e₄ : m'.echo = m.echo) (e₅ : m'.tossed = m.tossed) : Clean C Q k m' d := by
  refine ⟨h.apart, fun s num l hl j y hy x a => ?_, e₄ ▸ h.echo, e₅ ▸ h.tossed, fun p => room_insert (t := p.elim 0 cms) (h.room p) ?_⟩
  · rw [e₁] at num; rw [e₂] at hy; rw [e₃]
    by_cases c : s = sid
    · subst c; rw [update_self] at num hy ⊢; exact ok num l hl x (lists j y hy ▸ a)
    · rw [update_of_ne c] at num hy ⊢; exact h.coins s num l hl j y hy x a
  · rintro x (a | ⟨l, hl, ⟨s, j, y, hy, num, a⟩ | a⟩)
    · exact .inr (.inl a)
    · rw [e₁] at num; rw [e₂] at hy
      by_cases c : s = sid
      · subst c; rw [update_self] at hy; cases hl; exact .inl (by rw [a, lists j y hy]; rfl)
      · rw [update_of_ne c] at num hy; exact .inr (.inr ⟨l, hl, .inl ⟨s, j, y, hy, num, a⟩⟩)
    · exact .inr (.inr ⟨l, hl, .inr (e₄ ▸ a)⟩)
theorem keeps_coin {r : Run π Γ.ρ} (h : Good C Q (k + cost (.act i run (.coin r))) m w.1.2) (t : Tidy C m w.1.1) (f : w.1.1.Fine C 5) (al : m.Allows C n Qr (.act i run (.coin r))) :
    Keeping test C U n Qr z u X Q k (.act i run (.coin r)) m w := by
  obtain ⟨-, hi, -, new, -, same⟩ := al
  have free : m.number r.sid = none := by_contra fun c => let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 c; (t.number _ _ e).2.1 i hi new
  have cl := h.clean.same (k := k + 1) (Nat.add_le_add_left (one_le_two.trans le_add_self) _) rfl rfl rfl rfl rfl
  refine .sure ?_
  simp only [answer, acting, show ¬ 2 ≤ 1 by omega, if_false, pure_bind]
  generalize (m.secrets (i, r.cm)).coin = c
  have lists (l y) (e : y ∈ update (m.opened r.sid) i (some (c, r)) l) : y.2.cms = r.cms := by
    by_cases d : l = i
    · subst d; simp only [update_self, Option.mem_def, Option.some.injEq] at e; rw [← e]
    · rw [update_of_ne d] at e; exact same l y e
  have empty (l) (hl : l ∈ C) : update (m.opened r.sid) i (some (c, r)) l = none := by
    rw [update_of_ne fun d : l = i => hi (d ▸ hl)]
    refine by_contra fun d => ?_
    obtain ⟨y, d⟩ := Option.ne_none_iff_exists'.1 d
    have o := (f.owner ..).1 (t.owner ▸ (t.opened _ _ _ d).2.1)
    exact (f.stage l y.2.cm).1 (by have := (f.stage l y.2.cm).2.1 (by simp [o]); omega) hl
  generalize update (m.opened r.sid) i (some (c, r)) = O at lists empty
  refine (show Reach _ _ w fun _ w' => w' = w by unfold stopIf; split <;> [exact reach_stop _ _; exact .pure rfl]).seq fun _ _ e => e ▸ .map ?_
  unfold numbering; split
  swap
  · exact .pure ⟨cl.numbered (o := none) lists nofun (free ▸ (update_eq_self ..).symm) rfl (update_eq_self ..).symm rfl rfl, h.cells, h.once, h.sent⟩
  next g =>
  refine (reach_peek w).seq fun S _ s => ?_
  rw [if_neg (by omega), s.1, s.2]
  refine .pure ⟨cl.numbered lists (fun _ l hl x a => ?_) rfl rfl rfl rfl rfl, h.cells, h.once, h.sent⟩
  obtain ⟨l', e', hl'⟩ := Keys.anyOf_some (P := (· ∈ univ \ C)) (a := i) (by simpa using hi)
  obtain ⟨y', o', c'⟩ := g.1 l' (by simpa using hl')
  simp only [update_self, Option.mem_def] at o'
  simp only [update_self, empty l hl, Option.elim_none, e', o', Option.bind_some, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', c', shown, if_true]
  rw [Keys.anyOf_eq (a := x) a fun x' q => by cases h.clean.apart (.coin l x') (.coin l x) _ q a; rfl, Option.getD_some]
theorem keeps_open {r : Run π Γ.ρ} (h : Good C Q (k + cost (.act i run (.open r))) m w.1.2) : Keeping test C U n Qr z u X Q k (.act i run (.open r)) m w := by
  have le : k + 1 ≤ k + cost (.act i run (.open r)) := by simp only [cost]; omega
  refine .sure ?_
  simp only [answer, acting, fixing, le_refl, if_true, show ¬ 4 ≤ 1 by omega, if_false]
  split
  swap
  · exact .pure ⟨h.1.same (by omega) rfl rfl rfl rfl rfl, h.2, h.3, h.4⟩
  refine (Reach.seq (P' := fun m' w' => Good C Q k m' w'.1.2) (reach_peek w) fun S _ s => s.1 ▸ s.2 ▸ .pure ?_).seq fun _ _ g => .pure ⟨g.1.same (m' := Mach.after ..) le_rfl rfl rfl rfl rfl rfl, g.2, g.3, g.4⟩
  refine ⟨{ h.clean with echo := fun sid e he l hl x a => ?_, room := fun o => room_insert (t := o.elim 0 r.coms) (le_trans (by gcongr) (h.clean.room o)) ?_ }, h.2, h.3, h.4⟩
  · by_cases d : sid = r.sid
    swap
    · simp only [update_of_ne d] at he; exact h.clean.echo sid e he l hl x a
    subst d
    simp only [update_self, Option.mem_def, Option.some.injEq] at he; subst he
    simp only [if_pos hl]
    rw [Keys.anyOf_eq (a := x) a fun x' q => by cases h.clean.apart (.commit r.sid l x') (.commit r.sid l x) _ q a; rfl, Option.getD_some]
  · rintro x (a | ⟨l, hl, a | ⟨sid, e, he, a⟩⟩)
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨l, hl, .inl a⟩)
    · by_cases d : sid = r.sid
      · subst d; simp only [update_self, Option.mem_def, Option.some.injEq] at he; cases hl; exact .inl (by rw [a, ← he]; rfl)
      · simp only [update_of_ne d] at he; exact .inr (.inr ⟨l, hl, .inr ⟨sid, e, he, a⟩⟩)
theorem keeps_agree {r : Run π Γ.ρ} {l} (h : Good C Q (k + cost (.act i run (.agree r l))) m w.1.2) (e : (w.1.1.sec (i, r.cm)).sid = some r.sid) :
    Keeping test C U n Qr z u X Q k (.act i run (.agree r l)) m w :=
  .map (((h.clean.run puts_fetch (Paying.fetch ..)).both (fetch_stay e)).mono (le_rate _) fun _ _ g => ⟨g.1.same le_rfl rfl rfl rfl rfl rfl,
    h.cells' g.2.2 (Set.subset_insert ..) le_rfl fun _ _ _ ⟨a, b, c⟩ => .inl (.inl (by rw [a, b, c]; rfl)), h.once, h.sent⟩)
theorem serve_fixed {Q₁ Q₂ σ : Type} {V₁ : Q₁ → Type} {V₂ : Q₂ → Type} {h : (x : Q₁) → σ → Prog Q₂ V₂ (V₁ x × σ)} {g : (x : Q₁) → Prog Q₂ V₂ (V₁ x)} {s}
    (e : ∀ x, h x s = (·, s) <$> g x) (p : Prog Q₁ V₁ α) : p.serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => simp only [Prog.serve, Prog.via, e, Law.map_bind, ih]; exact (Law.bind_assoc ..).symm
variable (C) in
/-- The reads of the test under agree. -/
def inward (i : Party Γ.ρ) (r : Run π Γ.ρ) (d : Deal Γ.ρ) (l : Party Γ.ρ) : Code π D R B32 :=
  if l ∈ univ.erase i then fetch C i r.cm (.agree r.salt l i (commonSum d {i, l})) else pure 0
theorem check_eq {r : Run π Γ.ρ} {v} : answer test C U 1 z X (.act i run (.check r v)) m =
    (fun y => (∀ l ≠ i, y l = v l, m)) <$> each _ (inward C i r (m.secrets (i, r.cm)).key) := by
  simp only [answer, acting]
  rw [serve_fixed (g := fun l => fetch C i r.cm (.agree r.salt l i (commonSum (m.secrets (i, r.cm)).key {i, l}))) fun _ => rfl, forMembers, via_each, Functor.map_map]
  simp only [via_ite, via_call, via_pure]; rfl
theorem inward_stay {r : Run π Γ.ρ} {d} (e : (w.1.1.sec (i, r.cm)).sid = some r.sid) (K : Party Γ.ρ → Prop) (l) (hl : K l) (w' : Safe π Γ R₀ × Outer D R)
    (a : w'.1.1 = w.1.1 ∧ Stay (fun s a b => s = r.sid ∧ K a ∧ b = i) w.1.2 w'.1.2) :
    Reach (W test C n Qr z u X) (inward C i r d l) w' fun _ w' => w'.1.1 = w.1.1 ∧ Stay (fun s a b => s = r.sid ∧ K a ∧ b = i) w.1.2 w'.1.2 := by
  unfold inward; split
  · exact (fetch_stay (a.1 ▸ e)).mono fun _ _ b => ⟨b.1.trans a.1, fun _ _ _ _ _ c => (b.2 _ _ _ _ _ fun d => c ⟨d.1, by rw [d.2.1]; exact hl, d.2.2⟩).trans (a.2 _ _ _ _ _ c)⟩
  · exact .pure a
theorem inward_guess {r : Run π Γ.ρ} {v : Party Γ.ρ → B32} {d} (h : Good C Q k m w.1.2) (e : (w.1.1.sec (i, r.cm)).sid = some r.sid) (hi : i ∉ C) (new : (r.sid, i) ∉ m.checked) :
    Risk (W test C n Qr z u X) (each _ (inward C i r d)) w (1 / 2 ^ 256) fun y _ => ¬ ((∀ l ≠ i, y l = v l) ∧ ∃ l ∉ C, l ≠ i ∧ (r.sid, l, i) ∉ m.told) := by
  by_cases c : ∃ l ∉ C, l ≠ i ∧ (r.sid, l, i) ∉ m.told
  swap
  · exact .sure (Reach.any.mono fun _ _ _ d => c d.2)
  obtain ⟨l, hl, ne, out⟩ := c
  refine (Risk.each (G := (· ≠ v l)) l (fun j w' d => inward_stay e (· ≠ l) j d w') (fun w' a => ?_) ⟨rfl, fun _ _ _ _ _ _ => rfl⟩).mono le_rfl fun _ _ a b => a (b.1 l ne)
  rw [inward, if_pos (by simpa using ne)]
  exact fetch_guess _ hi hl (a.1 ▸ e) ((a.2 _ _ _ _ _ (by simp)).trans (by_contra fun d => (h.cells _ _ _ _ _ d).elim out new))
theorem inward_reads {r : Run π Γ.ρ} {d} (h : Clean C Q (k + Γ.ρ.N * 2) m (digestAt w.1.2)) : Risk (W test C n Qr z u X) (each _ (inward C i r d)) w
    ((Γ.ρ.N * 2 : ℕ) * (Q / 2 ^ 512)) fun _ w' => Clean C Q k m (digestAt w'.1.2) :=
  Clean.run (p := each _ (inward C i r d)) (.each (n := 0) fun _ => .ite puts_fetch (.pure _)) (.each fun _ => .ite (Paying.fetch ..) (.pure _)) h
theorem keeps_check {r : Run π Γ.ρ} {v} (h : Good C Q (k + cost (.act i run (.check r v))) m w.1.2) (e : (w.1.1.sec (i, r.cm)).sid = some r.sid) (hi : i ∉ C)
    (new : (r.sid, i) ∉ m.checked) : Keeping test C U n Qr z u X Q k (.act i run (.check r v)) m w := by
  rw [Keeping, check_eq]
  generalize (m.secrets (i, r.cm)).key = d
  have pos : (1 : ℝ≥0∞) ≤ (Γ.ρ.N : ℕ) := by exact_mod_cast i.pos
  refine Risk.map ((((inward_reads (k := k) (h.clean.same (by simp [cost, mul_comm]) rfl rfl rfl rfl rfl)).and (inward_guess (v := v) h e hi new)).both (reach_each (fun l => inward_stay e (fun _ => True) l trivial) ⟨rfl, fun _ _ _ _ _ _ => rfl⟩)).mono ?_ fun _ _ a => ?_)
  · simp only [cost, rate, mul_add, Nat.cast_mul, Nat.cast_ofNat]
    generalize (1 / 2 ^ 256 : ℝ≥0∞) = a, (Q / 2 ^ 512 : ℝ≥0∞) = b
    rw [add_comm]
    exact add_le_add (le_mul_of_one_le_left' (one_le_mul one_le_two pos)) (by rw [mul_comm (2 : ℝ≥0∞)]; gcongr; exact le_mul_of_one_le_left' one_le_two)
  · exact ⟨a.1.1.same (m' := Mach.after ..) le_rfl rfl rfl rfl rfl rfl,
      h.cells' a.2.2 le_rfl (Set.subset_insert ..) fun _ _ _ ⟨a, _, c⟩ => .inr (.inl (by rw [a, c])), h.once, fun d => d.elim h.sent a.1.2⟩

/-! ## All calls -/
theorem keeps {y} (h : Good C Q (k + cost y) m w.1.2) (t : Tidy C m w.1.1) (f : w.1.1.Fine C 5) (al : m.Allows C n Qr y) : Keeping test C U n Qr z u X Q k y m w := by
  have still (hy : ¬ y.moves) (e : ∀ m', Effect C m m' y → Alike m m') : Reach (W test C n Qr z u X) (answer test C U 1 z X y m) w fun r _ => Alike m r.2 :=
    fun r hr => e _ ((keeps_answer y hy).ends hr).1
  have same {m m' : Mach π D R} {T : Table π Γ R₀} (g : Good C Q k m T) (e₁ : m'.number = m.number) (e₂ : m'.opened = m.opened) (e₃ : m'.coins = m.coins) (e₄ : m'.echo = m.echo)
      (e₅ : m'.tossed = m.tossed) (e₆ : m'.told = m.told) (e₇ : m'.checked = m.checked) (e₈ : m'.twice = m.twice) (e₉ : m'.forged = m.forged) : Good C Q k m' T :=
    ⟨g.1.same le_rfl e₁ e₂ e₃ e₄ e₅, e₆ ▸ e₇ ▸ g.2, e₈ ▸ g.3, e₉ ▸ g.4⟩
  have sid {i} {r : Run π Γ.ρ} (e : m.Mine i r) : (w.1.1.sec (i, r.cm)).sid = some r.sid := (f.owner ..).1 (t.owner ▸ e.1)
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact plain h (.map _ (.call le_rfl)) (still nofun fun _ => id) fun _ _ _ => id
  · exact plain h (.map _ (.call le_rfl)) (still nofun fun _ => id) fun _ _ _ g => g.note y
  · exact plain h (calm_asking c x) (still nofun fun _ => id) fun _ _ _ g => by cases x <;> exact same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rotate_left
  · exact plain h trivial (still nofun fun _ => id) fun _ _ _ => id
  · exact plain h (.map _ (.of_calls (o := (· matches .safe _)) (Prog.Calls.accepts (k := 0) (fun _ => .call_zero rfl _) ..)
      fun x e => by cases x <;> simp_all [calm])) (still nofun fun _ => id) fun _ _ _ => id
  have stop (P v) : Paid calm (stopIf P v : Code π D R _) 0 := .ite (.map _ (.call le_rfl)) trivial
  cases x with
  | toss => exact keeps_toss h
  | coin r => exact keeps_coin h t f al
  | «open» r => exact keeps_open h
  | agree r l => exact keeps_agree h (sid al.2.2.1)
  | check r v => exact keeps_check h (sid al.2.2.1) al.2.1 al.2.2.2.2
  | ora y => exact plain h (.map _ (.call le_rfl)) (still nofun fun _ => id) fun _ _ _ g => g.note y
  | describe => exact plain h (calm_asking (some i) .describe) (still nofun fun _ => id) fun _ _ _ => id
  | deal | greet => exact plain h (.next (stop ..) fun _ => .map _ (.call le_rfl)) (Reach.any.seq fun _ _ _ => .map (Reach.any.mono fun _ _ _ => rfl)) <|
      fun _ _ _ g => same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | take => exact plain h (.map _ (.call le_rfl)) (.map (Reach.any.mono fun _ _ _ => rfl)) fun _ _ _ => id
  | meet =>
    refine plain h (.map _ (.call le_rfl)) (.map (Reach.any.mono fun _ _ _ => rfl)) fun _ _ _ g => ?_
    simp only [Mach.after]; split <;> exact same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | draw r coins =>
    refine plain h ?_ (still nofun fun _ => id) fun _ _ _ g => same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simp only [answer, acting, le_refl, one_le_two, if_true]
    exact .next (.call le_rfl) fun _ => .next (.call le_rfl) fun _ => .next (stop ..) fun _ => .next (.across 0 (fun _ => .ite (.pure _) (calm_fetch rfl)) le_rfl) fun _ =>
      .next (.across 0 (fun _ => .ite (.pure _) (.map _ (calm_fetch rfl))) le_rfl) fun _ => .pure _
  | commit r =>
    refine plain h ?_ (still nofun fun _ => id) fun _ _ _ g => same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simp only [answer, acting, le_refl, one_le_two, if_true, show ¬ 4 ≤ 1 by omega, if_false]
    exact .next (.sample _) fun _ => .next (.members 0 (fun _ => .ite (.pure _) (calm_fetch rfl)) le_rfl) fun _ => .next (.sample _) fun _ => .map _ (.call le_rfl)
  | store r lst kid v x =>
    refine plain h ?_ (still nofun fun _ => id) fun _ _ _ g => same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simp only [answer, acting, le_refl, if_true, show 1 ≤ 4 by omega]
    exact .next (.call le_rfl) fun _ => .next (.call le_rfl) fun _ => .next (stop ..) fun _ => .map _ (.each (n := 0) fun _ => calm_fetch rfl)
  | sign => exact plain h (.map _ (.closed _)) (still nofun fun _ => id) fun _ _ _ => id
  | verify => exact plain h trivial (still nofun fun _ => id) fun _ _ _ => id
  | load => exact plain h trivial (still nofun fun _ => id) fun _ _ _ g => same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | session kid y =>
    refine plain h (.elim trivial fun _ => .map _ (.quiet _ (fun x _ => ?_) m)) (still nofun fun _ => id) fun _ _ _ g => same g rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases x <;> [exact .map _ (.call le_rfl); exact calm_asking ..]
theorem _root_.Glaze.Game.Generated.Plants.sounds : Sounds := by
  intro Γ π D test C U n Qr R R₀ z u p Q _ _ _ _ paid h
  rw [worth, worth, ← mean_add_const]
  refine mean_mono _ fun X _ => (follows (I := fun k s t => s = t ∧ Neat C 5 s ∧ Good C Q k s.1 s.2.1.2) (pot := fun k _ _ => k * rate Q) (fun _ => ind_le_one _)
    (fun _ => ind_le_one _) (fun _ _ _ _ _ => le_self_add) ?_ paid ⟨rfl, neat_start, ⟨?_, nofun, nofun, nofun, fun o => ?_⟩, fun _ _ _ _ _ c => (c rfl).elim, id, id⟩).trans
    (add_le_add_right (le_of_eq_of_le (by rw [rate, mul_add, mul_one_div, ← mul_assoc, mul_div_assoc', mul_comm _ 2, mul_assoc, ← sq]) (by gcongr; norm_num)) _)
  · rintro y k s _ G G' le ⟨rfl, neat, good⟩ one next
    have risk : mean (h X y s) (Sum.elim (fun _ => 0) fun r => ind (¬ Good C Q (k - cost y) r.2.1 r.2.2.1.2)) ≤ cost y * rate Q := by
      refine (mean_atop ..).trans_le ?_
      rw [machine]; split
      · exact Risk.sure (P := fun (r : _ × Mach π D R) w => Good C Q (k - cost y) r.2 w.1.2) (Order.reach_stop _ _)
      · next c => exact (val_map ..).trans_le (keeps (by rwa [Nat.sub_add_cancel le]) neat.1 neat.2 (not_not.1 fun d => c ⟨le_rfl, d⟩))
    rw [alarmed, mean_map, ← Nat.sub_add_cancel le, Nat.cast_add, add_mul, ← add_assoc, ← mean_add_const]
    refine le_trans ?_ (add_le_add_right risk _)
    rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    rcases r with b | r
    · exact le_self_add.trans le_self_add
    by_cases g : Good C Q (k - cost y) r.2.1 r.2.2.1.2
    · simp only [Sum.elim_inr, if_neg (not_not.2 (⟨g.1.apart, g.1.coins, g.1.echo, g.once, g.sent⟩ : Sound C r.2))]
      exact (next _ _ _ ⟨rfl, neat.step le_rfl y r hr, g⟩).trans le_self_add
    · refine le_trans ?_ ((ind_pos g).ge.trans le_add_self)
      simp only [Sum.elim_inr]; split <;> [exact ind_le_one _; exact one _]
  · intro y _ _ a; cases y <;> cases a
  · rw [show used _ _ o = ∅ from Set.eq_empty_of_forall_notMem ?_, Set.encard_empty, zero_add]
    rintro x (⟨y, a⟩ | ⟨_, _, ⟨_, _, _, a, _⟩ | ⟨_, _, a, _⟩⟩)
    · cases y <;> cases a
    all_goals cases a

end Glaze.Game.Generated.Plants.Sounding
