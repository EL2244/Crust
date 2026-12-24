import Ml87.Glaze.Centred.Proof.Plants.Pays
import Ml87.Glaze.Centred.Proof.Plants.OrderedTools
-- A copy of `Glaze.Centred.Proof.Plants.SoundsTools` at the constants of ML-DSA-87.
/-! # A sound state: results that fail seldom, and digests in the table -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Sounding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
open Order (Reach Table world_pub)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}

/-! ## Results that fail seldom -/
section
variable {Q σ : Type} {V : Q → Type} (W : Host V σ)
/-- The run reaches a result that fails `P` with chance at most `e`. -/
def Risk (p : Prog Q V α) (s : σ) (e : ℝ≥0∞) (P : α → σ → Prop) : Prop := val W (fun _ => 0) p (fun r => ind (¬ P r.1 r.2)) s ≤ e
variable {W} {p : Prog Q V α} {s : σ} {e e' : ℝ≥0∞} {P P' : α → σ → Prop} {S : β → σ → Prop}
theorem Risk.sure (h : Reach W p s P) : Risk W p s e P :=
  (val_mono_on p fun r hr => (ind_neg (not_not.2 (h r hr))).le).trans (val_le p (fun _ => zero_le) fun _ => zero_le)
theorem Risk.bind {f : α → Prog Q V β} (h : Risk W p s e P) (hf : ∀ a s, P a s → Risk W (f a) s e' S) : Risk W (p >>= f) s (e + e') S := by
  rw [Risk, val_seq]
  refine (val_mono (F' := fun r => ind (¬ P r.1 r.2) + e') p fun r => ?_).trans ((val_add ..).trans (add_le_add_left h _))
  by_cases a : P r.1 r.2
  · exact (hf _ _ a).trans le_add_self
  · exact (val_le _ (fun _ => zero_le) fun _ => ind_le_one _).trans ((ind_pos a).ge.trans le_self_add)
theorem Risk.mono (h : Risk W p s e P) (le : e ≤ e') (i : ∀ a s, P a s → P' a s) : Risk W p s e' P' :=
  (val_mono p fun _ => ind_mono (mt (i _ _))).trans (h.trans le)
theorem Risk.first {f : α → Prog Q V β} (h : Risk W p s e P) (hf : ∀ a s, P a s → Reach W (f a) s S) : Risk W (p >>= f) s e S :=
  (h.bind (e' := 0) fun a s x => .sure (hf a s x)).mono (add_zero e).le fun _ _ => id
theorem Risk.next {f : α → Prog Q V β} (h : Reach W p s P) (hf : ∀ a s, P a s → Risk W (f a) s e S) : Risk W (p >>= f) s e S :=
  ((Risk.sure (e := 0) h).bind hf).mono (zero_add e).le fun _ _ => id
theorem Risk.map {f : α → β} (h : Risk W p s e fun a s => S (f a) s) : Risk W (f <$> p) s e S := (val_map ..).trans_le h
theorem Risk.and (h : Risk W p s e P) (h' : Risk W p s e' P') : Risk W p s (e + e') fun a s => P a s ∧ P' a s := by
  refine le_trans ?_ (add_le_add h h')
  rw [val, val, val, ← mean_add]
  exact mean_mono _ fun r _ => by cases r <;> [exact zero_le; exact (ind_mono not_and_or.1).trans (ind_or_le ..)]
theorem Risk.both (h : Risk W p s e P) (h' : Reach W p s P') : Risk W p s e fun a s => P a s ∧ P' a s :=
  (h.and (.sure (e := 0) h')).mono (add_zero e).le fun _ _ => id
theorem Risk.sample {l : PMF α} (h : mean l (fun a => ind (¬ P a s)) ≤ e) : Risk W (sample l) s e P := (val_sample l).trans_le h
/-- One pass of a loop fails seldom, and the passes before it keep `I`. -/
theorem Risk.each {k : ℕ} {f : Fin k → Prog Q V α} {I : σ → Prop} {G : α → Prop} (k₀ : Fin k) (keep : ∀ j s, j ≠ k₀ → I s → Reach W (f j) s fun _ => I)
    (one : ∀ s, I s → Risk W (f k₀) s e fun a _ => G a) (i : I s) : Risk W (each k f) s e fun v _ => G (v k₀) := by
  induction k generalizing s with
  | zero => exact k₀.elim0
  | succ k ih =>
    cases k₀ using Fin.cases with
    | zero => exact (one s i).first fun _ _ g => Reach.any.seq fun _ _ _ => .pure g
    | succ k₀ => exact .next (keep 0 s (Fin.succ_ne_zero _).symm i) fun _ _ i =>
        (ih k₀ (fun j s h => keep j.succ s fun c => h (Fin.succ_injective _ c)) one i).first fun _ _ g => .pure g
theorem reach_each {k : ℕ} {f : Fin k → Prog Q V α} {I : σ → Prop} (keep : ∀ j s, I s → Reach W (f j) s fun _ => I) (i : I s) : Reach W (each k f) s fun _ => I := by
  induction k generalizing s with
  | zero => exact .pure i
  | succ k ih => exact (keep 0 s i).seq fun _ _ i => (ih (fun j => keep j.succ) i).seq fun _ _ i => .pure i
end

/-! ## The points that the proof watches -/
def weight : Ora₅ π Γ.ρ → ℕ | .coin .. | .view _ | .commit .. | .list .. | .id _ => 1 | _ => 0
def watch : Low π Γ R₀ → ℕ | .pub y => weight y | .cell _ (.agree ..) => 1 | _ => 0
theorem unwatched {p : OnLow π Γ R₀ α} (hp : Paid watch p 0) (T : Table π Γ R₀) : ∀ r ∈ (lawWith (ro Low.law) p T).support, ∀ y, watch y ≠ 0 → r.2 y = T y := by
  induction p generalizing T with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ _ => rfl
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b hb) T r hr
  | ask x k ih =>
    intro r hr y hy; obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih a.1 ((hp.2 _).mono (Nat.sub_le ..)) a.2 r hr y hy).trans ?_
    rcases e : T x with _ | v
    · rw [ro_none _ e] at ha; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      exact update_of_ne (fun c : y = x => hy (by rw [c]; exact Nat.le_zero.1 hp.1)) ..
    · rw [ro_some _ e] at ha; cases (PMF.mem_support_pure_iff ..).1 ha; rfl
variable {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
def Loud : Chan π Γ → Prop | .pub _ | .put .. | .use _ _ (.agree ..) => True | _ => False
theorem code_unwatched {y : Chan π Γ} (hy : ¬ Loud y) (b) : Paid watch (code C 5 z u y b) 0 := by
  have pad (i j cm e) : Paid watch (padAt C 5 z u i j cm e) 0 := .elim (.call le_rfl) fun _ => .ite (.call le_rfl) (.call le_rfl)
  have tag (i j cm e x) : Paid watch (tagAt C 5 z u i j cm e x) 0 := .elim (.call le_rfl) fun _ => .ite (.call le_rfl) (.call le_rfl)
  have same (s i j e x) : Paid watch (sameAt C 5 z u s i j e x) 0 := .elim (.call le_rfl) fun _ => .ite (.call le_rfl) (.call le_rfl)
  have root (s sid G) : Paid watch (rootAt (R₀ := R₀) (π := π) (Γ := Γ) 5 s sid G) 0 := .ite (.ite (.call le_rfl) (.pure _)) (.call le_rfl)
  cases y with
  | pub => exact (hy trivial).elim
  | peek | put => trivial
  | root => exact .map _ (.call le_rfl)
  | use i cm y => cases y <;> first | exact (hy trivial).elim | exact .map _ (.call le_rfl)
  | deal i cm count =>
    refine .next (.sample _) fun _ => .next (.members 0 (fun x => ?_) le_rfl) fun _ => .pure _
    by_cases h : x ∉ C ∧ count < R₀ <;> simp only [h, dif_pos, dif_neg, not_false_eq_true, and_self] <;>
      refine .next (by first | exact .pure _ | exact .closed _) fun _ => ?_ <;> refine .ite (.next (.sample _) fun _ => ?_) (.next (pad ..) fun _ => ?_) <;>
      exact .ite (.next (.sample _) fun _ => .pure _) (.next (tag ..) fun _ => .pure _)
  | take => exact .next (.members 0 (fun _ => .ite (.pure _) (.next (tag ..) fun _ => .ite (.map _ (pad ..)) (.pure _))) le_rfl) fun _ => .pure _
  | greet => exact .next (.each (n := 0) fun _ => root ..) fun _ => .next (.members 0 (fun _ => .elim (.pure _) fun _ => .ite (.sample _) (same ..)) le_rfl) fun _ => .pure _
  | meet => exact .next (.members 0 (fun _ => .ite (.elim (.pure _) fun _ => .ite (.next (root ..) fun _ => .next (root ..) fun _ => .next (.pure _) fun _ => .pure _)
      (.next (.pure _) fun _ => .pure _)) (.elim (.pure _) fun _ => .next (root ..) fun _ => .next (same ..) fun _ => .pure _)) le_rfl) fun _ => .pure _
variable {E σ : Type} {RE : E → Type} {H : (x : E) → σ → PMF (RE x × σ)}
/-- Calls that neither write, read a public point nor read a cell under agree leave the watched points. -/
theorem world_unwatched {y : Sub π Γ E} (hy : ∀ x, y = .safe x → ¬ Loud x) {s r}
    (hr : .inr r ∈ (world C 5 z u H y s).support) : ∀ x, watch x ≠ 0 → r.2.1.2 x = s.1.2 x := by
  rcases y with y | x | v
  · simp only [world] at hr; split at hr
    · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases e
      have run (ha : a ∈ ((lawWith (ro Low.law) (code C 5 z u y s.1.1) s.1.2).map fun r => (r.1.1, r.1.2, r.2)).support) :
          ∀ x, watch x ≠ 0 → a.2.2 x = s.1.2 x := by
        obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact unwatched (code_unwatched (hy _ rfl) _) _ c hc
      cases y with
      | put => exact (hy _ rfl trivial).elim
      | peek => cases (PMF.mem_support_pure_iff ..).1 ha; exact fun _ _ => rfl
      | _ => exact run ha
    · cases (PMF.mem_support_pure_iff ..).1 hr
  · obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e; exact fun _ _ => rfl
  · cases (PMF.mem_support_pure_iff ..).1 hr
theorem world_use (i cm) (y : Use Γ.ρ) (s : Safe π Γ R₀ × σ) : world C 5 z u H (.safe (.use i cm y)) s = if s.1.1.Open C R₀ (.use i cm y) then
    (ro Low.law (.cell ((s.1.1.sec (i, cm)).sid.getD 0) y) s.1.2).map fun r => .inr (r.1, (s.1.1, r.2), s.2) else .pure (.inl false) := by
  simp only [world, step, code, low, le_refl, if_true, lawWith_map, lawWith_call, PMF.map_comp]; rfl

/-! ## Digests -/
def digest : (y : Ora₅ π Γ.ρ) → y.Ans → Option Dig | .coin .., a | .view _, a | .commit .., a | .list .., a | .id _, a => some a | _, _ => none
def who : Ora₅ π Γ.ρ → Option (Party Γ.ρ) | .coin l _ | .commit _ l _ => some l | _ => none
theorem digestAt_eq (T : Table π Γ R₀) (y) : digestAt T y = (T (.pub y)).bind (digest y) := by
  cases y <;> simp only [digestAt] <;> (cases T _ <;> rfl)
theorem digestAt_update {T : Table π Γ R₀} {y y' : Ora₅ π Γ.ρ} {a d} (h : digestAt (update T (.pub y) (some a)) y' = some d) :
    y' = y ∧ digest y a = some d ∨ y' ≠ y ∧ digestAt T y' = some d := by
  rw [digestAt_eq] at h
  by_cases e : y' = y
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, h⟩
  · rw [update_of_ne (by simpa using e), ← digestAt_eq] at h; exact .inr ⟨e, h⟩
theorem digestAt_congr {T T' : Table π Γ R₀} (h : ∀ x, watch x ≠ 0 → T' x = T x) : digestAt T' = digestAt T :=
  funext fun y => by cases y <;> first | rfl | exact h _ one_ne_zero
/-- The digests that a fresh value must miss. -/
def used (m : Mach π D R) (d : Ora₅ π Γ.ρ → Option Dig) (o : Option (Party Γ.ρ)) : Set Dig := {x | (∃ y, d y = some x) ∨
  ∃ l ∈ o, (∃ sid i, ∃ y ∈ m.opened sid i, m.number sid ≠ none ∧ x = y.2.cms l) ∨ ∃ sid, ∃ e ∈ m.echo sid, x = e.1 l}
variable (C) in
/-- The digests `d` are sound, and `n` more fit into `Q`. -/
structure Clean (Q n : ℕ) (m : Mach π D R) (d : Ora₅ π Γ.ρ → Option Dig) : Prop where
  apart : ∀ y y' x, d y = some x → d y' = some x → y = y'
  coins : ∀ sid, m.number sid ≠ none → ∀ l ∈ C, ∀ i, ∀ y ∈ m.opened sid i, ∀ c, d (.coin l c) = some (y.2.cms l) → c = m.coins sid l
  echo : ∀ sid, ∀ e ∈ m.echo sid, ∀ l ∈ C, ∀ x, d (.commit sid l x) = some (e.1 l) → x = e.2 l
  tossed : ∀ i cm, (i, cm) ∈ m.tossed → ∃ c, d (.coin i c) = some cm
  room : ∀ o, (used m d o).encard + n ≤ Q
variable {Q n k : ℕ} {m m' : Mach π D R} {d} {T : Table π Γ R₀}
theorem Clean.same (h : Clean C Q n m d) (le : k ≤ n) (e₁ : m'.number = m.number) (e₂ : m'.opened = m.opened) (e₃ : m'.coins = m.coins) (e₄ : m'.echo = m.echo)
    (e₅ : m'.tossed = m.tossed) : Clean C Q k m' d :=
  ⟨h.apart, by rw [e₁, e₂, e₃]; exact h.coins, e₄ ▸ h.echo, e₅ ▸ h.tossed, fun o => le_trans (by unfold used; rw [e₁, e₂, e₄]; gcongr) (h.room o)⟩
theorem room_insert {A B : Set Dig} {t : Dig} (h : A.encard + (n + 1 : ℕ) ≤ Q) (g : B ⊆ insert t A) : B.encard + n ≤ Q := by
  refine le_trans ((add_le_add_left ((Set.encard_le_encard g).trans (Set.encard_insert_le ..)) _).trans ?_) h
  rw [add_assoc]; gcongr; norm_cast; omega
/-- A fresh value that misses the digests in use. -/
theorem Clean.fresh (h : Clean C Q (n + 1) m (digestAt T)) {y : Ora₅ π Γ.ρ} (free : T (.pub y) = none) {a} (miss : ∀ x ∈ digest y a, x ∉ used m (digestAt T) (who y)) :
    Clean C Q n m (digestAt (update T (.pub y) (some a))) := by
  have old {y' x} (e : digestAt T y' = some x) : digest y a ≠ some x := fun b => miss x b (.inl ⟨y', e⟩)
  refine ⟨fun y₁ y₂ x a b => ?_, fun sid num l hl i r hr c a => ?_, fun sid e he l hl x a => ?_, fun i cm a => ?_, fun o => ?_⟩
  · obtain ⟨e₁, a⟩ | ⟨e₁, a⟩ := digestAt_update a <;> obtain ⟨e₂, b⟩ | ⟨e₂, b⟩ := digestAt_update b
    exacts [e₁.trans e₂.symm, (old b a).elim, (old a b).elim, h.apart _ _ x a b]
  · obtain ⟨e₁, a⟩ | ⟨-, a⟩ := digestAt_update a
    exacts [(miss _ a (.inr ⟨l, e₁ ▸ rfl, .inl ⟨sid, i, r, hr, num, rfl⟩⟩)).elim, h.coins sid num l hl i r hr c a]
  · obtain ⟨e₁, a⟩ | ⟨-, a⟩ := digestAt_update a
    exacts [(miss _ a (.inr ⟨l, e₁ ▸ rfl, .inr ⟨sid, e, he, rfl⟩⟩)).elim, h.echo sid e he l hl x a]
  · obtain ⟨c, hc⟩ := h.tossed i cm a
    have ne : (Low.pub (.coin i c) : Low π Γ R₀) ≠ .pub y := fun e => by cases e; cases free.symm.trans hc
    exact ⟨c, (update_of_ne ne _ T).trans hc⟩
  · refine room_insert (t := (digest y a).getD 0) (h.room o) ?_
    rintro x (⟨y', b⟩ | b)
    · obtain ⟨-, b⟩ | ⟨-, b⟩ := digestAt_update b
      exacts [.inl (by rw [b]; rfl), .inr (.inl ⟨y', b⟩)]
    · exact .inr (.inr b)
theorem hits {S : Set Dig} (h : S.encard ≤ Q) : mean (Common.unif Dig) (fun x => ind (x ∈ S)) ≤ Q / 2 ^ 512 := card_Dig ▸ mean_unif_set S Q h
theorem misses (y : Ora₅ π Γ.ρ) {S : Set Dig} (h : S.encard ≤ Q) : mean y.law (fun a => ind (¬ ∀ x ∈ digest y a, x ∉ S)) ≤ Q / 2 ^ 512 := by
  cases y with
  | coin | view | commit | list | id => exact (mean_mono _ fun a _ => ind_mono fun c => not_not.1 fun b => c fun x e => by cases e; exact b).trans (hits h)
  | _ => exact mean_le _ fun a _ => (ind_neg (not_not.2 fun x e => by cases e)).trans_le zero_le
/-- A read finds its value, or draws one that misses the digests in use. -/
theorem read_risk (y : Ora₅ π Γ.ρ) {s : Safe π Γ R₀ × σ} (h : Clean C Q (n + 1) m (digestAt s.1.2)) :
    Risk (world C 5 z u H) (call (R := Sub.Ans RE) (.safe (.pub y))) s (Q / 2 ^ 512) fun a s' => Clean C Q n m (digestAt s'.1.2) ∧
      (s.1.2 (.pub y) = none → s'.1.2 (.pub y) = some a ∧ ∀ x ∈ digest y a, x ∉ used m (digestAt s.1.2) (who y)) := by
  rw [Risk, val_call, world_pub, mean_map]
  rcases e : s.1.2 (.pub y) with _ | v
  · rw [ro_none _ e, mean_map]
    exact (mean_mono _ fun a _ => ind_mono (mt fun c => ⟨h.fresh e c, fun _ => ⟨update_self (Low.pub y) (some a) s.1.2, c⟩⟩)).trans (misses y (le_self_add.trans (h.room _)))
  · rw [ro_some _ e, mean_pure]
    exact (ind_neg (not_not.2 ⟨h.same (Nat.le_succ _) rfl rfl rfl rfl rfl, nofun⟩)).trans_le zero_le
def puts : Sub π Γ E → ℕ | .safe (.put ..) => 1 | _ => 0
/-- A program that writes nothing keeps the digests sound, but for a small chance at each read. -/
theorem Clean.run {p : Prog (Sub π Γ E) (Sub.Ans RE) α} (hp : Paid puts p 0) (hk : Paid Sub.cost p k) {s : Safe π Γ R₀ × σ} (h : Clean C Q (n + k) m (digestAt s.1.2)) :
    Risk (world C 5 z u H) p s (k * (Q / 2 ^ 512)) fun _ s' => Clean C Q n m (digestAt s'.1.2) := by
  induction p generalizing k s with
  | ret a => exact .sure (.pure (h.same (Nat.le_add_right ..) rfl rfl rfl rfl rfl))
  | draw l f ih => exact (val_draw ..).trans_le (mean_le _ fun b hb => ih b (hp b hb) (hk b hb) h)
  | ask y f ih =>
    have le := hk.1
    have one : Risk (world C 5 z u H) (call y) s (y.cost * (Q / 2 ^ 512)) fun _ s' => Clean C Q (n + (k - y.cost)) m (digestAt s'.1.2) := by
      have still (e : ∀ r, .inr r ∈ (world C 5 z u H y s).support → digestAt r.2.1.2 = digestAt s.1.2) :
          Risk (world C 5 z u H) (call y) s (y.cost * (Q / 2 ^ 512)) fun _ s' => Clean C Q (n + (k - y.cost)) m (digestAt s'.1.2) :=
        .sure (.call fun r hr => e r hr ▸ h.same (by omega) rfl rfl rfl rfl rfl)
      by_cases c : ∃ x, y = .safe x ∧ Loud x
      swap
      · exact still fun r hr => digestAt_congr (world_unwatched (fun x e l => c ⟨x, e, l⟩) hr)
      obtain ⟨x, rfl, c⟩ := c
      unfold Loud at c; split at c
      swap
      · cases hp.1
      · exact (read_risk _ (h.same (by simp only [Sub.cost, Chan.cost] at le ⊢; omega) rfl rfl rfl rfl rfl)).mono (by simp [Sub.cost, Chan.cost]) fun _ _ => And.left
      · refine still fun r hr => ?_
        rw [world_use] at hr; split at hr
        · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e
          funext y; simp [digestAt_eq, (mem_ro _ ha).1]
        · cases (PMF.mem_support_pure_iff ..).1 hr
      · cases c
    refine (one.bind fun a s h => ih a ((hp.2 a).mono (Nat.sub_le ..)) (hk.2 a) h).mono (le_of_eq ?_) fun _ _ => id
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]

end Glaze.Game.Generated.Plants.Sounding
