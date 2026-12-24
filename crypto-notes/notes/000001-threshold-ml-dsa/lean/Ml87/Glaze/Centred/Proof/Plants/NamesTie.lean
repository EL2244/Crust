import Ml87.Glaze.Centred.Proof.Plants.NamesTweak
-- A copy of `Glaze.Centred.Proof.Plants.NamesTie` at the constants of ML-DSA-87.
/-! # The name of a key: how the levels 4 and 5 are tied -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n₀ : Numbers}
  {Qr Q n : ℕ} {X : Fin R → Full Γ} {κ : Fin R → PairKeys Γ.ρ} {m m' : Mach π D R} {b b' : Notes π Γ.ρ} {TL TR TL' TR' : Table π Γ R₀}
variable {a aL aR aL' aR' : Extra D R}

def Apart : Low π Γ R₀ → Prop | .cell _ (.pair ..) => True | _ => False
/-- The tables differ only at the cells of pair keys. -/
def Twin (TL TR : Table π Γ R₀) : Prop := ∀ y, ¬ Apart y → TL y = TR y
theorem Apart.hot {y : Low π Γ R₀} (h : Apart y) : Hot y := by rcases y with _ | _ | _ | ⟨_, y⟩ <;> [exact h.elim; exact h.elim; exact h.elim; cases y <;> exact h]
theorem Twin.lay (h : Twin TL TR) : lay TL TR = TL := funext fun y => by
  unfold Naming.lay; split
  exacts [rfl, (h y fun c => ‹¬ _› c.hot).symm]
variable (C) in
/-- The tables hold the pair keys `K` under the name `kid`. -/
def Holds (K : PairKeys Γ.ρ) (b : Notes π Γ.ρ) (TL TR : Table π Γ R₀) (sid kid : Dig) : Prop := ∀ i ∉ C, ∀ l,
  (l ∉ C → TL (.cell sid (.pair kid {i, l})) = some (K (min i l) (max i l))) ∧ (l ∈ C → ∃ cm x, (b.sec (i, cm)).sid = some sid ∧
    TR (.pub (.root sid {i, l} (among (b.sec (i, cm)).seeds {i, l}))) = some x ∧ TR (.pub (.pair kid {i, l} x)) = some (K (min i l) (max i l)))
variable (C X) in
structure Tie (Q n : ℕ) (κ : Fin R → PairKeys Γ.ρ) (m : Mach π D R) (aL aR : Extra D R) (b : Notes π Γ.ρ) (TL TR : Table π Γ R₀) : Prop where
  twin : Twin TL TR
  stored : ∀ i kid, (i, kid) ∈ m.kept → aL.stored i kid = aR.stored i kid
  pairs : ∀ kid G x, TR (.pub (.pair kid G x)) ≠ none → kid ∈ aR.named
  cells : ∀ sid kid G, TL (.cell sid (.pair kid G)) ≠ none → kid ∈ aR.named
  ids : ∀ x, TR (.pub (.id x)) ≠ none → x ∈ aR.asked
  room : aR.named.encard + n ≤ Q
  seeded : ∀ sid k s, m.number sid = some k → m.seed sid = some s → s.2 = (X k).1.1
  fixed : ∀ sid k e u t, m.number sid = some k → m.echo sid = some e → outcome (X k).1.1.2 (m.ops C sid) = some (u, t) → ∃ salt lst kid,
    m.seed sid = some (salt, (X k).1.1) ∧ TR (.pub (.list sid e.1)) = some lst ∧ TR (.pub (.id ⟨sid, lst, salt, (X k).1.1.1, u, t⟩)) = some kid ∧ Holds C (κ k) b TL TR sid kid
variable (X) in
/-- The notes that the tie reads, after a call that fixes no list. -/
structure Next (m m' : Mach π D R) : Prop where
  echo : m'.echo = m.echo
  parts : m'.parts = m.parts
  number : ∀ sid k, m.number sid = some k → m'.number sid = some k
  seed : ∀ sid s, m.seed sid = some s → m'.seed sid = some s
  new : ∀ sid k s, m'.number sid = some k → m'.seed sid = some s → m.number sid = some k ∧ (m.seed sid = some s ∨ s.2 = (X k).1.1)
theorem Next.same (e₁ : m'.echo = m.echo) (e₂ : m'.parts = m.parts) (e₃ : m'.number = m.number) (e₄ : m'.seed = m.seed) : Next X m m' :=
  ⟨e₁, e₂, fun _ _ h => e₃ ▸ h, fun _ _ h => e₄ ▸ h, fun _ _ _ h h' => ⟨e₃ ▸ h, .inl (e₄ ▸ h')⟩⟩
/-- Names with a list have a number. -/
def Echoed (m : Mach π D R) : Prop := ∀ sid, m.echo sid ≠ none → m.number sid ≠ none
theorem Next.back (nx : Next X m m') (ech : Echoed m) {sid k} (h : m'.number sid = some k) (e : m'.echo sid ≠ none) : m.number sid = some k := by
  obtain ⟨k', c⟩ := Option.ne_none_iff_exists'.1 (ech sid (nx.echo ▸ e))
  rw [c, ← h, nx.number _ _ c]
/-- The pair keys of the deals with a list come from `κ`, and the others from `κ'`. -/
def mix (m : Mach π D R) (κ κ' : Fin R → PairKeys Γ.ρ) (k : Fin R) : PairKeys Γ.ρ := if ∃ sid, m.number sid = some k ∧ m.echo sid ≠ none then κ k else κ' k
theorem Next.mix (nx : Next X m m') (ech : Echoed m) : mix m' κ = mix m κ := funext fun _ => funext fun _ => if_congr
  ⟨fun ⟨sid, p, q⟩ => ⟨sid, nx.back ech p q, nx.echo ▸ q⟩, fun ⟨sid, p, q⟩ => ⟨sid, nx.number _ _ p, nx.echo ▸ q⟩⟩ rfl rfl
theorem Holds.stays {K sid kid} (h : Holds C K b TL TR sid kid) (fine : b.Fine C 5) (st : Stays C (b, TR) (b', TR'))
    (pair : ∀ G x v, TR (.pub (.pair kid G x)) = some v → TR' (.pub (.pair kid G x)) = some v)
    (cell : ∀ G v, TL (.cell sid (.pair kid G)) = some v → TL' (.cell sid (.pair kid G)) = some v) : Holds C K b' TL' TR' sid kid := fun i hi l =>
  ⟨fun c => cell _ _ ((h i hi l).1 c), fun c => let ⟨cm, x, p, q, r⟩ := (h i hi l).2 c; let ⟨_, f, g⟩ := st fine
    ⟨cm, x, (g _ _ p).1, by rw [(g _ _ p).2]; exact f _ _ trivial q, pair _ _ _ r⟩⟩
theorem Tie.grow {n' : ℕ} (h : Tie C X Q n κ m aL aR b TL TR) (nx : Next X m m') (ech : Echoed m) (fine : b.Fine C 5) (twin : Twin TL' TR') (st : Stays C (b, TR) (b', TR'))
    (pair : ∀ kid G x v, TR (.pub (.pair kid G x)) = some v → TR' (.pub (.pair kid G x)) = some v)
    (cell : ∀ sid kid G v, TL (.cell sid (.pair kid G)) = some v → TL' (.cell sid (.pair kid G)) = some v)
    (stored : ∀ i kid, (i, kid) ∈ m'.kept → aL'.stored i kid = aR'.stored i kid)
    (pairs : ∀ kid G x, TR' (.pub (.pair kid G x)) ≠ none → TR (.pub (.pair kid G x)) ≠ none ∨ kid ∈ aR'.named)
    (cells : ∀ sid kid G, TL' (.cell sid (.pair kid G)) ≠ none → TL (.cell sid (.pair kid G)) ≠ none ∨ kid ∈ aR'.named)
    (ids : ∀ x, TR' (.pub (.id x)) ≠ none → TR (.pub (.id x)) ≠ none ∨ x ∈ aR'.asked) (named : aR.named ⊆ aR'.named) (asked : aR.asked ⊆ aR'.asked)
    (room : aR'.named.encard + n' ≤ Q) : Tie C X Q n' κ m' aL' aR' b' TL' TR' where
  twin := twin
  stored := stored
  pairs kid G x c := (pairs kid G x c).elim (fun d => named (h.pairs _ _ _ d)) id
  cells sid kid G c := (cells sid kid G c).elim (fun d => named (h.cells _ _ _ d)) id
  ids x c := (ids x c).elim (fun d => asked (h.ids _ d)) id
  room := room
  seeded sid k s p q := let ⟨p', q'⟩ := nx.new sid k s p q; q'.elim (h.seeded sid k s p') id
  fixed sid k e u t p q o := by
    obtain ⟨salt, lst, kid, s₁, s₂, s₃, s₄⟩ := h.fixed sid k e u t (nx.back ech p (by simp [q])) (nx.echo ▸ q) (by rwa [show m'.ops C sid = m.ops C sid from funext fun _ => by simp only [Mach.ops, nx.echo, nx.parts]] at o)
    exact ⟨salt, lst, kid, nx.seed _ _ s₁, (st fine).2.1 _ _ trivial s₂, (st fine).2.1 _ _ trivial s₃, s₄.stays fine st (pair kid) (cell sid kid)⟩
theorem room_le {N N' : Set Dig} {c : ℕ} (h : N.encard + n ≤ Q) (le : c ≤ n) (g : N' = N ∨ 1 ≤ c ∧ ∃ kid, N' = insert kid N) : N'.encard + (n - c : ℕ) ≤ Q := by
  refine le_trans ?_ h
  obtain rfl | ⟨pos, kid, rfl⟩ := g
  · gcongr; exact_mod_cast Nat.sub_le ..
  · refine (add_le_add_left (Set.encard_insert_le ..) _).trans ?_
    rw [add_assoc]; gcongr; norm_cast; omega
/-- After a calm program. -/
theorem Tie.calm {n' : ℕ} (h : Tie C X Q n κ m aL aR b TL TR) (nx : Next X m m') (ech : Echoed m) (fine : b.Fine C 5) (hot : ∀ y, Hot y → TR' y = TR y)
    (st : Stays C (b, TR) (b', TR')) (stored : ∀ i kid, (i, kid) ∈ m'.kept → aL'.stored i kid = aR'.stored i kid) (named : aR.named ⊆ aR'.named)
    (asked : aR.asked ⊆ aR'.asked) (room : aR'.named.encard + n' ≤ Q) : Tie C X Q n' κ m' aL' aR' b' (lay TL TR') TR' :=
  h.grow nx ech fine (fun y c => by unfold lay; split; exacts [(h.twin y c).trans (hot y ‹_›).symm, rfl]) st (fun _ _ _ _ e => (hot _ (by trivial)).trans e)
    (fun _ _ _ _ e => (if_pos trivial).trans e) stored (fun _ _ _ c => .inl fun d => c ((hot _ (by trivial)).trans d)) (fun _ _ _ c => .inl fun d => c ((if_pos trivial).trans d))
    (fun _ c => .inl fun d => c ((hot _ (by trivial)).trans d)) named asked room
theorem calm_le {p : Code π D R β} (hp : Calm R₀ True p) (tw : Twin TL TR) {F F' : β × Safe π Γ R₀ × σ → ℝ≥0∞} {e o}
    (h : ∀ r, .inr r ∈ (ends (world C 5 z u H) p ((b, TR), o)).support → (∀ y, Hot y → r.2.1.2 y = TR y) → Stays C (b, TR) r.2.1 →
      F (r.1, (r.2.1.1, lay TL r.2.1.2), r.2.2) ≤ F' r + e) :
    val (world C 5 z u H) early₁ p F ((b, TL), o) ≤ val (world C 5 z u H) early₁ p F' ((b, TR), o) + e := by
  rw [← tw.lay, val_lay hp]
  exact (val_mono_on _ fun r hr => h r hr (reach_cold hp _ r hr) (reach_stays p _ r hr)).trans (val_add ..)

/-! ## One call -/
variable (test C U z) in
/-- A call that comes in order. -/
def go (j : ℕ) (X : Fin R → Full Γ) (y : Inner π Γ) (m : Mach π D R) : Code π D R (y.Ans × Mach π D R) :=
  (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U j z X y m
variable (C X) in
/-- The values of the rest of a run at the two levels. -/
structure Ahead (Q n : ℕ) (FL : (β × Mach π D R) × Safe π Γ R₀ × σ → ℝ≥0∞) (FR : (Fin R → PairKeys Γ.ρ) → (β × Mach π D R) × Safe π Γ R₀ × σ → ℝ≥0∞) (e : ℝ≥0∞) : Prop where
  one : ∀ r, FL r ≤ 1
  left : ∀ r, Blind fun s => FL (r, s)
  right : ∀ κ r, Blind fun s => FR κ (r, s)
  le : ∀ r κ m aL aR b TL TR o, Tie C X Q n κ m aL aR b TL TR →
    FL ((r, tweak m aL), (b, TL), o) ≤ mean (Common.unif _) (fun κ' => FR (mix m κ κ') ((r, tweak m aR), (b, TR), o)) + e
variable (test C U n₀ Qr z u H X) in
def Step (y : Inner π Γ) : Prop := ∀ Q n κ (m : Mach π D R) aL aR b TL TR o FL FR e, cost y ≤ n → Tie C X Q n κ m aL aR b TL TR → Tidy C (tweak m aR) b → b.Fine C 5 →
  m.Fits C n₀ Qr y → Ahead C X Q (n - cost y) FL FR e → val (world C 5 z u H) early₁ (go C z test U 4 X y (tweak m aL)) FL ((b, TL), o) ≤
    mean (Common.unif _) (fun κ' => val (world C 5 z u H) early₁ (go C z test U 5 (rekey X (mix m κ κ')) y (tweak m aR)) (FR (mix m κ κ')) ((b, TR), o)) +
      (e + cost y * (Q / 2 ^ 512))
theorem echoed (h : Tidy C (tweak m a) b) : Echoed m := fun sid c => ((h.echo sid).2 c).1
/-- Both levels run one calm program. -/
theorem both_le {p : Code π D R β} (hp : Calm R₀ True p) (tw : Twin TL TR) {n' : ℕ} {o e} {FL FR} (ah : Ahead (β := α) C X Q n' FL FR e) {pL} {pR : (Fin R → PairKeys Γ.ρ) → Code π D R (α × Mach π D R)} {v : β → α} {mm : β → Mach π D R}
    {f g : β → Extra D R} (eL : pL = (fun r => (v r, tweak (mm r) (f r))) <$> p) (eR : ∀ κ', pR κ' = (fun r => (v r, tweak (mm r) (g r))) <$> p) {μ : (Fin R → PairKeys Γ.ρ) → Fin R → PairKeys Γ.ρ}
    (h : ∀ r, .inr r ∈ (ends (world C 5 z u H) p ((b, TR), o)).support → (∀ y, Hot y → r.2.1.2 y = TR y) → Stays C (b, TR) r.2.1 →
      mix (mm r.1) κ = μ ∧ Tie C X Q n' κ (mm r.1) (f r.1) (g r.1) r.2.1.1 (lay TL r.2.1.2) r.2.1.2) :
    val (world C 5 z u H) early₁ pL FL ((b, TL), o) ≤
      mean (Common.unif (Fin R → PairKeys Γ.ρ)) (fun κ' => val (world C 5 z u H) early₁ (pR κ') (FR (μ κ')) ((b, TR), o)) + e := by
  simp only [eL, eR, val_map]
  rw [← val_mean]
  exact calm_le hp tw fun r hr hot st => (h r hr hot st).1 ▸ ah.le _ _ _ _ _ _ _ _ _ (h r hr hot st).2
theorem next_plain {y : Inner π Γ} (hy : Plain y) (tidy : Tidy C (tweak m a) b) (fit : m.Fits C n₀ Qr y) {s r}
    (hr : .inr r ∈ (ends (world C 5 z u H) (answer test C U 4 z X y m) s).support) : Next X m (r.1.2.after C y r.1.1) ∧ (r.1.2.after C y r.1.1).kept = m.kept := by
  have same {m' : Mach π D R} (e : Alike m m') : Next X m m' ∧ m'.kept = m.kept := by rw [e]; exact ⟨.same rfl rfl rfl rfl, rfl⟩
  have eff (h) := ((keeps_answer y h).ends hr).1
  have chan (h : Leaves (·.2 = m) (answer test C U 4 z X y m)) : r.1.2 = m := ends_leaves h hr
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact same (eff Bool.false_ne_true)
  · exact hy.elim
  · have := same (eff Bool.false_ne_true); cases x <;> exact ⟨⟨this.1.1, this.1.2, this.1.3, this.1.4, this.1.5⟩, this.2⟩
  rotate_left
  · exact same (eff Bool.false_ne_true)
  · exact same (eff Bool.false_ne_true)
  cases x with
  | ora | «open» | store | session => exact hy.elim
  | take => rw [chan (lv_map (lv_all _ fun _ => rfl))]; exact same (.refl m)
  | deal | greet => rw [chan (lv_seq _ fun _ => lv_map (lv_all _ fun _ => rfl))]; exact ⟨.same rfl rfl rfl rfl, rfl⟩
  | meet => rw [chan (lv_map (lv_all _ fun _ => rfl))]; simp only [Mach.after]; split <;> exact ⟨.same rfl rfl rfl rfl, rfl⟩
  | coin r' =>
    obtain ⟨c, ⟨e, -⟩ | ⟨-, free, lt, coins, e⟩⟩ := eff Bool.false_ne_true <;> simp only [Mach.after, e]
    · exact ⟨.same rfl rfl rfl rfl, trivial⟩
    refine ⟨⟨rfl, rfl, fun sid k h => (update_of_ne (fun c => by simp [c, free] at h) ..).trans h, fun _ _ h => h, fun sid k s h h' => ⟨?_, .inl h'⟩⟩, trivial⟩
    exact (update_of_ne (fun c => by subst c; exact tidy.seed _ (by simp [tweak, show m.seed _ = some s from h']) free) ..).symm.trans h
  | draw r' coins =>
    have fits : ¬ ∀ k ∈ m.number r'.sid, r'.a ≠ (shows C U X k).1 := ends_leaves (P := fun _ => ¬ ∀ k ∈ m.number r'.sid, r'.a ≠ (shows C U X k).1) (by
      simp only [answer, acting, show 1 ≤ 4 by omega, if_true]
      refine lv_seq _ fun _ => lv_seq _ fun _ => lv_bind (P := fun _ => ¬ ∀ k ∈ m.number r'.sid, r'.a ≠ (shows C U X k).1) ?_ fun _ h => lv_all _ fun _ => h
      unfold stopIf; split
      · exact fun e => e.elim
      · next d => exact fun c => d (.inr ⟨by omega, c⟩)) hr
    have e : Alike m r.1.2 := eff Bool.false_ne_true
    simp only [Mach.after]; rw [e]
    refine ⟨⟨rfl, rfl, fun _ _ h => h, fun sid s h => ?_, fun sid k s h h' => ⟨h, ?_⟩⟩, rfl⟩ <;> by_cases c : sid = r'.sid
    · subst c; exact (update_self ..).trans (congrArg _ (fit.2.2.2.2.2.2 s h).symm)
    · exact (update_of_ne c ..).trans h
    · subst c; cases (update_self ..).symm.trans h'
      exact .inr (by_contra fun d => fits fun k' e' => by cases h.symm.trans e'; exact d)
    · exact .inl ((update_of_ne c ..).symm.trans h')
  | _ => have := same (eff Bool.false_ne_true); exact ⟨⟨this.1.1, this.1.2, this.1.3, this.1.4, this.1.5⟩, this.2⟩
theorem step_plain {y : Inner π Γ} (hy : Plain y) : Step C z u H test U n₀ Qr X y := fun Q n κ m aL aR b TL TR o FL FR e le tie tidy fine fit ah => by
  have eq (j) (hj : j = 4 ∨ j = 5) (κ a) : go C z test U j (rekey X κ) y (tweak m a) =
      (fun r => (r.1, tweak (r.2.after C y r.1) (grow a y))) <$> answer test C U 4 z X y m := by
    simp only [go, answer_tweak hj hy, Functor.map_map, after_tweak hy]
  refine (both_le (κ := κ) (calm_answer hy) tie.twin ah (eq 4 (.inl rfl) (fun k => (X k).1.2.2) aL) (fun _ => eq 5 (.inr rfl) _ aR) fun r hr hot st => ?_).trans (by gcongr; exact le_self_add)
  obtain ⟨nx, kept⟩ := next_plain hy tidy fit hr
  have g (a : Extra D R) : (grow a y).stored = a.stored ∧ (grow a y).asked = a.asked ∧ ((grow a y).named = a.named ∨ 1 ≤ cost y ∧ ∃ kid, (grow a y).named = insert kid a.named) := by
    unfold grow; split
    exacts [⟨rfl, rfl, .inr ⟨le_rfl, _, rfl⟩⟩, ⟨rfl, rfl, .inl rfl⟩]
  refine ⟨nx.mix (echoed tidy), tie.calm nx (echoed tidy) fine hot st (fun i kid h => ?_) ?_ (g aR).2.1.ge (room_le tie.room le (g aR).2.2)⟩
  · rw [(g _).1, (g _).1]; exact tie.stored i kid (kept ▸ h)
  · obtain e | ⟨-, kid, e⟩ := (g aR).2.2 <;> rw [e]
    exact Set.subset_insert ..

end Glaze.Game.Generated.Plants.Naming
