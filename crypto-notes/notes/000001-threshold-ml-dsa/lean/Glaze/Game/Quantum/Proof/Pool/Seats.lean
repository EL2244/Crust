import Glaze.Game.Quantum.Proof.Pool.Desk
/-! # What the upper layer asks of a desk, and how the scene moves -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Sides (Obeys)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qr : ℕ}

/-- At most Qr seats make commitments, a secret opens after it was made, and the list of a party holds its own commitments. -/
structure Scene.Fine (Qr : ℕ) (w : Scene Γ) : Prop where
  few : ∃ A : Finset (B32 × Party Γ.ρ), #A ≤ Qr ∧ ∀ h, w.made h ≠ none → h.2 ∈ A
  shown : ∀ h ∈ w.shown, w.made h ≠ none
  sheet : ∀ k id i, w.sheet k id i ≠ none ↔ (kind k, id, i) ∈ w.shown
  own : ∀ k id i p, w.sheet k id i = some p → i ∈ p.set ∧ ∀ k', w.made (kind k', id, i) = some (p.cms k' i)
  late : ∀ id i p, w.sheet true id i = some p → ∃ p', w.sheet false id i = some p' ∧ p'.set = p.set ∧ p'.lines = p.lines
/-- Party i opens its secret of kind k in the pool id, and holds the list p from then on. -/
structure Scene.Opens (Qr : ℕ) (w w' : Scene Γ) (k : Bool) (id : B32) (i : Party Γ.ρ) (p : Sheet Γ) : Prop where
  (before : w.Fine Qr) (after : w'.Fine Qr) (new : w.sheet k id i = none) (now : w'.sheet k id i = some p)
  (made : w'.made = w.made) (shown : w'.shown = insert (kind k, id, i) w.shown)
  other : ∀ k' id' i', (k', id', i') ≠ (k, id, i) → w'.sheet k' id' i' = w.sheet k' id' i'
/-- The calls that a desk gets outside steps 2 and 4. A commitment is made once, and a salt opens once. Each takes one from the budget. -/
def allowed : PadOp Γ ⊕ Rest Γ → Scene Γ × ℕ → Prop
  | .inr (.inl (.ora _)), _ | .inr (.inl (.pub _)), _ | .inr (.inr (.inl .seen)), _ | .inr (.inr (.inr (.fix ..))), _ => False
  | .inr (.inr (.inl (.make h _))), g => g.1.made h = none ∧ h ∉ g.1.shown ∧ 1 ≤ g.2
  | .inr (.inr (.inl (.show h))), g => h.1 = 2 ∧ g.1.made h ≠ none ∧ h ∉ g.1.shown ∧ 1 ≤ g.2
  | _, _ => True
def moved : (x : PadOp Γ ⊕ Rest Γ) → Two (fun _ => Coin) Rest.Ans x → Scene Γ × ℕ → Scene Γ × ℕ
  | .inr (.inr (.inl (.make h _))), v, g => ({ g.1 with made := update g.1.made h (some v) }, g.2 - 1)
  | .inr (.inr (.inl (.show h))), _, g => ({ g.1 with shown := insert h g.1.shown }, g.2 - 1)
  | _, _, g => g
/-- Each seat belongs to a member that took its coins, and seats are counted by joins. -/
structure Tidy (Qr : ℕ) (u : Up Γ) (c : CoinSt Γ) : Prop where
  seat : ∀ i id p, u.seats i id = some p → i ∈ p.set ∧ (∃ q, c.coins id = some q ∧ i ∈ q.taken) ∧ (2 ≤ p.step → p.lines i = p.own ∧ u.tr ≠ none)
  few : ∃ A : Finset (B32 × Party Γ.ρ), #A ≤ u.joins.length ∧ ∀ i id, u.seats i id ≠ none → (id, i) ∈ A
  cap : u.joins.length ≤ Qr
/-- The calls that pass through the upper layer. -/
def Passing : Mid Γ → Prop | .ora _ | .ora₂ _ | .pool _ _ _ (.pool2 ..) | .pool _ _ _ (.pool4 ..) => False | _ => True
def toll : Mid Γ → ℕ | .ask _ _ (.enter ..) => 2 | .pool .. => 1 | _ => 0
variable {u : Up Γ} {c : CoinSt Γ}
theorem tidy_start : Tidy (Γ := Γ) Qr {} {} := ⟨fun _ _ _ e => (nomatch e), ⟨∅, le_rfl, fun _ _ e => (e rfl).elim⟩, Nat.zero_le _⟩
namespace Seated
/-- What one seat gives to the scene. -/
def madeAt (p : Seat Γ) (k : Fin 3) : Option Dig := if ![1, 1, 5] k ≤ p.step then some (![p.own.2.1, p.own.2.2, p.commit] k) else none
def sheetAt (tr : Bytes) (p : Seat Γ) : Bool → Option (Sheet Γ)
  | false => if 2 ≤ p.step then some ⟨tr, p.set, p.lines, p.size, 0, 0⟩ else none
  | true => if 4 ≤ p.step then some ⟨tr, p.set, p.lines, p.size, p.seed, p.links⟩ else none
theorem made_eq (h : Label Γ) : (scene u).made h = (u.seats h.2.2 h.2.1).bind (madeAt · h.1) := rfl
theorem shown_iff (h : Label Γ) : h ∈ (scene u).shown ↔ ∃ p, u.seats h.2.2 h.2.1 = some p ∧ ![2, 4, 6] h.1 ≤ p.step := Iff.rfl
theorem sheet_eq (k id i) : (scene u).sheet k id i = (u.seats i id).bind (sheetAt (u.tr.getD []) · k) := by
  cases k <;> simp only [scene, sheetAt] <;> rcases u.seats i id with _ | p <;> simp only [Option.filter, Option.bind] <;>
    first | rfl | (split_ifs <;> simp_all)
theorem scene_ext {w w' : Scene Γ} (a : ∀ h, w.made h = w'.made h) (b : ∀ h, h ∈ w.shown ↔ h ∈ w'.shown) (c : ∀ k id i, w.sheet k id i = w'.sheet k id i) :
    w = w' := by
  cases w; cases w'
  exact congr (congr (congrArg Scene.mk (funext a)) (Set.ext b)) (funext fun k => funext₂ (c k))
theorem sheet_low {tr} {p : Seat Γ} (l : p.step < 2) (k) : sheetAt tr p k = none := by
  cases k <;> exact if_neg (by omega)
variable {u' : Up Γ} {i : Party Γ.ρ} {id : B32} {p p' : Seat Γ}
theorem seats_sit (s : u'.seats = (u.sit i id p').seats) (i' id') : u'.seats i' id' = if (id', i') = (id, i) then some p' else u.seats i' id' := by
  rw [s, Hybrid.Up.sit]
  by_cases a : i' = i
  · subst a; by_cases b : id' = id <;> simp [b]
  · simp [a]
/-- One seat changes. -/
theorem scene_sit (s : u'.seats = (u.sit i id p').seats) (tr : u'.tr = u.tr) {w : Scene Γ}
    (a : ∀ k, w.made (k, id, i) = madeAt p' k) (b : ∀ k, (k, id, i) ∈ w.shown ↔ ![2, 4, 6] k ≤ p'.step)
    (c : ∀ k, w.sheet k id i = sheetAt (u.tr.getD []) p' k) (a' : ∀ h, h.2 ≠ (id, i) → w.made h = (scene u).made h)
    (b' : ∀ h, h.2 ≠ (id, i) → (h ∈ w.shown ↔ h ∈ (scene u).shown)) (c' : ∀ k id' i', (id', i') ≠ (id, i) → w.sheet k id' i' = (scene u).sheet k id' i') :
    w = scene u' := by
  refine scene_ext (fun ⟨k, id', i'⟩ => ?_) (fun ⟨k, id', i'⟩ => ?_) fun k id' i' => ?_ <;> by_cases e : (id', i') = (id, i)
  · cases e; rw [made_eq, seats_sit s, if_pos rfl]; exact a k
  · rw [made_eq, seats_sit s, if_neg e]; exact a' _ e
  · cases e; rw [shown_iff, seats_sit s, if_pos rfl, b]; simp
  · rw [shown_iff, seats_sit s, if_neg e]; exact b' _ e
  · cases e; rw [sheet_eq, seats_sit s, if_pos rfl, tr]; exact c k
  · rw [sheet_eq, seats_sit s, if_neg e, tr, ← sheet_eq]; exact c' _ _ _ e
theorem made_at (e : u.seats i id = some p) (k) : (scene u).made (k, id, i) = madeAt p k := by rw [made_eq, e]; rfl
theorem shown_at (e : u.seats i id = some p) (k) : (k, id, i) ∈ (scene u).shown ↔ ![2, 4, 6] k ≤ p.step := by rw [shown_iff, e]; simp
theorem sheet_at (e : u.seats i id = some p) (k) : (scene u).sheet k id i = sheetAt (u.tr.getD []) p k := by rw [sheet_eq, e]; rfl
/-- The seat moves, and its part of the scene stays. -/
theorem scene_stay (e : u.seats i id = some p) (s : u'.seats = (u.sit i id p').seats) (tr : u'.tr = u.tr) (a : ∀ k, madeAt p k = madeAt p' k)
    (b : ∀ k : Fin 3, ![2, 4, 6] k ≤ p.step ↔ ![2, 4, 6] k ≤ p'.step) (c : ∀ k, sheetAt (u.tr.getD []) p k = sheetAt (u.tr.getD []) p' k) : scene u = scene u' :=
  scene_sit s tr (fun k => (made_at e k).trans (a k)) (fun k => (shown_at e k).trans (b k)) (fun k => (sheet_at e k).trans (c k))
    (fun _ _ => rfl) (fun _ _ => .rfl) fun _ _ _ _ => rfl
theorem tidy_sit (t : Tidy Qr u c) (e : u.seats i id = some p) (s : u'.seats = (u.sit i id p').seats) (j : u'.joins = u.joins) (tr : u'.tr = u.tr)
    (set : p'.set = p.set) (own : 2 ≤ p'.step → p'.lines i = p'.own ∧ u.tr ≠ none) : Tidy Qr u' c := by
  refine ⟨fun i' id' q hq => ?_, t.few.imp fun A h => ⟨j ▸ h.1, fun i' id' hq => ?_⟩, j ▸ t.cap⟩ <;> rw [seats_sit s] at hq <;> split_ifs at hq with d
  · cases d; cases hq; exact ⟨set ▸ (t.seat _ _ _ e).1, (t.seat _ _ _ e).2.1, tr ▸ own⟩
  · exact tr ▸ t.seat _ _ _ hq
  · cases d; exact h.2 _ _ (e ▸ nofun)
  · exact h.2 _ _ hq
theorem tidy_same (t : Tidy Qr u c) (s : u'.seats = u.seats) (j : u'.joins = u.joins) (tr : u.tr ≠ none → u'.tr = u.tr) : Tidy Qr u' c ∧ scene u = scene u' := by
  refine ⟨⟨fun i id q hq => ?_, s ▸ j ▸ t.few, j ▸ t.cap⟩, scene_ext (fun h => by rw [made_eq, made_eq, s]) (fun h => by rw [shown_iff, shown_iff, s]) fun k id i => ?_⟩
  · obtain ⟨a, b, d⟩ := t.seat i id q (s ▸ hq)
    exact ⟨a, b, fun l => ⟨(d l).1, (tr (d l).2).symm ▸ (d l).2⟩⟩
  · rw [sheet_eq, sheet_eq, s]
    rcases e : u.seats i id with _ | p
    · rfl
    · by_cases l : 2 ≤ p.step
      · rw [tr ((t.seat _ _ _ e).2.2 l).2]
      · exact (sheet_low (by omega) k).trans (sheet_low (by omega) k).symm
theorem tidy_tr (t : Tidy Qr u c) (tr : Bytes) : Tidy Qr { u with tr := some (u.tr.getD tr) } c ∧ scene u = scene { u with tr := some (u.tr.getD tr) } :=
  tidy_same t rfl rfl fun h => by cases e : u.tr; exacts [(h e).elim, rfl]

/-! ## The coins -/
def Grows (c c' : CoinSt Γ) : Prop := ∀ id q, c.coins id = some q → ∃ q', c'.coins id = some q' ∧ q.taken ⊆ q'.taken
theorem Grows.same {c' : CoinSt Γ} (e : c'.coins = c.coins) : Grows c c' := fun _ q h => ⟨q, e ▸ h, Subset.rfl⟩
theorem Grows.trans {c' c'' : CoinSt Γ} (h : Grows c c') (h' : Grows c' c'') : Grows c c'' := fun id q e =>
  let ⟨q', e', s⟩ := h id q e; let ⟨q'', e'', s'⟩ := h' id q' e'; ⟨q'', e'', s.trans s'⟩
theorem tidy_grow {c' : CoinSt Γ} (t : Tidy Qr u c) (g : Grows c c') : Tidy Qr u c' :=
  ⟨fun i id p e => let ⟨a, ⟨q, b, m⟩, d⟩ := t.seat i id p e; let ⟨q', b', s⟩ := g id q b; ⟨a, ⟨q', b', s m⟩, d⟩, t.few, t.cap⟩
section Rules
variable {Q γ α β : Type} {R : Q → Type} {ok : Q → γ → Prop} {next : (x : Q) → R x → γ → γ}
/-- The program leaves the ghost state as it is. -/
def Quiet (ok : Q → γ → Prop) (next : (x : Q) → R x → γ → γ) (p : Prog Q R α) : Prop := ∀ g, Obeys ok next (fun _ g' => g' = g) p g
theorem Quiet.skip {p : Prog Q R α} {f : α → Prog Q R β} {E g} (h : Quiet ok next p) (k : ∀ a, Obeys ok next E (f a) g) : Obeys ok next E (p >>= f) g :=
  (h g).bind fun a _ e => e ▸ k a
theorem Quiet.ends {p : Prog Q R α} {f : α → β} {E : β → γ → Prop} {g} (h : Quiet ok next p) (k : ∀ a, E (f a) g) : Obeys ok next E (f <$> p) g :=
  h.skip (f := fun a => pure (f a)) k
theorem Quiet.map {p : Prog Q R α} {f : α → β} (h : Quiet ok next p) : Quiet ok next (f <$> p) := fun _ => h.ends fun _ => rfl
theorem Quiet.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Quiet ok next (f i)) : Quiet ok next (each n f) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun _ => (h 0).skip fun _ => (ih fun i => h i.succ).skip fun _ => rfl
theorem Quiet.members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ l, Quiet ok next (f l)) : Quiet ok next (forMembers S d f) :=
  .each fun l => by split; exacts [h l, fun _ => rfl]
end Rules
/-- The same rules above the coins. -/
def allowedLow : CoinOp Γ ⊕ Rest Γ → Scene Γ × ℕ → Prop | .inl _, _ => True | .inr y, g => allowed (.inr y) g
def movedLow : (x : CoinOp Γ ⊕ Rest Γ) → Two CoinOp.Ans Rest.Ans x → Scene Γ × ℕ → Scene Γ × ℕ | .inl _, _, g => g | .inr y, r, g => moved (.inr y) r g
theorem took (S B) : ∀ r ∈ (ideal₂ (· ∈ C) (some i) (.take id S B) { coins := c.coins }).support, Grows c { c with coins := r.2.coins } ∧
    (r.1 ≠ none → i ∈ S ∧ (∀ q, c.coins id = some q → i ∉ q.taken) ∧ ∃ q, r.2.coins id = some q ∧ i ∈ q.taken) := by
  intro r hr
  simp only [ideal₂] at hr
  rcases e : c.coins id with _ | q <;> simp only [e] at hr
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨.same rfl, fun h => (h rfl).elim⟩
  split_ifs at hr with d
  · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    refine ⟨fun id' q' e' => ?_, fun _ => ⟨d.2.2.1, fun q' e' => Option.some_injective _ e' ▸ d.2.2.2, _, update_self .., mem_insert_self ..⟩⟩
    by_cases a : id' = id
    · subst a; obtain rfl := Option.some_injective _ (e.symm.trans e'); exact ⟨_, update_self .., subset_insert ..⟩
    · exact ⟨q', (update_of_ne a ..).trans e', Subset.rfl⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨.same rfl, fun h => (h rfl).elim⟩
theorem obeys_coins (x) (c : CoinSt Γ) {g} (h : allowedLow x g) :
    Obeys allowed moved (fun r g' => g' = movedLow x r.1 g ∧ Grows c r.2) (coinLayer (R := Rest.Ans) C false x c) g := by
  have pad (y : PadOp Γ) : Quiet allowed moved (Hybrid.padCall (R := Rest.Ans) y) := fun _ => ⟨trivial, fun _ => rfl⟩
  have part (p id i n) : Quiet allowed moved (Hybrid.part (R := Rest.Ans) C p id i n) := .map (.members fun _ => pad _)
  rcases x with (⟨id, S, B, last, named⟩ | ⟨i, id, S, B⟩ | _ | ⟨i, id, n⟩ | ⟨i, id, n⟩ | _) | x
  · refine fun r hr => ⟨rfl, fun id' q e => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs with d
    · exact ⟨q, (update_of_ne (by rintro rfl; exact Option.some_ne_none _ (e.symm.trans d.2.1)) ..).trans e, Subset.rfl⟩
    · exact ⟨q, e, Subset.rfl⟩
  · exact fun r hr => ⟨rfl, (took S B r hr).1⟩
  · exact (pad _).ends fun _ => ⟨rfl, .same rfl⟩
  · rw [coinLayer]
    rcases c.coins id with _ | p
    · exact ⟨rfl, .same rfl⟩
    · rw [Option.elim_some]; split
      exacts [(part _ _ _ _).ends fun _ => ⟨rfl, .same rfl⟩, ⟨rfl, .same rfl⟩]
  · rw [coinLayer]
    rcases c.coins id with _ | p
    · exact ⟨rfl, .same rfl⟩
    · rw [Option.elim_some]; split_ifs
      exacts [(Quiet.each fun _ => part _ _ _ _).ends fun _ => ⟨rfl, .same rfl⟩, ⟨rfl, .same rfl⟩]
  · exact ⟨rfl, .same rfl⟩
  · exact ⟨h, fun _ => ⟨rfl, .same rfl⟩⟩
theorem obeys_low {α : Type} {p : Hybrid.Low Γ α} {E g} (h : Obeys allowedLow movedLow E p g) (c : CoinSt Γ) :
    Obeys allowed moved (fun r g' => E r.1 g' ∧ Grows c r.2) (p.serve (coinLayer (R := Rest.Ans) C false) c) g := by
  induction p generalizing c g with
  | ret a => exact ⟨h, .same rfl⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) c
  | ask x k ih =>
    exact (obeys_coins x c h.1).bind fun r _ e => e.1 ▸ (ih r.1 (h.2 r.1) r.2).imp fun _ _ v => ⟨v.1, e.2.trans v.2⟩

/-! ## The upper layer -/
/-- The end of a call: a tidy state, its scene, and what is left of the budget. -/
def Done (Qr : ℕ) (c : CoinSt Γ) (m : ℕ) {α : Type} (r : α × Up Γ) (g : Scene Γ × ℕ) : Prop := Tidy Qr r.2 c ∧ g.1 = scene r.2 ∧ m ≤ g.2
theorem done_same {α : Type} {a : α} {m n} (t : Tidy Qr u c) (s : u'.seats = u.seats) (j : u'.joins = u.joins) (tr : u'.tr = u.tr) (l : m ≤ n) :
    Done Qr c m (a, u') (scene u, n) := ⟨(tidy_same t s j fun _ => tr).1, (tidy_same t s j fun _ => tr).2, l⟩
theorem quiet_coin (x : CoinOp Γ) : Quiet allowedLow movedLow (Hybrid.coin x) := fun _ => ⟨trivial, fun _ => rfl⟩
theorem obeys_pooling (t : Tidy Qr u c) (e : u.seats i id = some p) (tr) {x : In₂ Γ} (h : Passing (.pool i tr id x)) {n : ℕ} (l : 1 ≤ n) :
    Obeys allowedLow movedLow (Done Qr c (n - 1)) (Hybrid.pooling C i tr id p u x) (scene u, n) := by
  have same {a : Option (Said₂ Γ)} : Done Qr c (n - 1) (a, u) (scene u, n) := done_same t rfl rfl rfl (Nat.sub_le ..)
  have old := (t.seat _ _ _ e).2.2
  cases x <;> simp only [Hybrid.pooling]
  case pool2 => exact h.elim
  case pool4 => exact h.elim
  case pool3 =>
    refine Quiet.skip (.members fun _ _ => ⟨trivial, fun _ => rfl⟩) fun _ => ?_
    split_ifs with d
    · refine ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨tidy_sit t e rfl rfl rfl rfl fun _ => old d.1.ge, ?_, Nat.sub_le ..⟩⟩⟩⟩
      refine scene_stay e rfl rfl (fun k => ?_) (fun k => ?_) fun k => ?_
      · fin_cases k <;> simp [madeAt, d.1]
      · fin_cases k <;> simp [d.1]
      · cases k <;> simp [sheetAt, d.1]
    · exact same
  case pool5 =>
    refine Quiet.skip (.members fun _ _ => ⟨trivial, fun _ => rfl⟩) fun _ => ?_
    split_ifs with d
    · refine Quiet.skip (fun _ => ⟨trivial, fun _ => rfl⟩) fun _ => Quiet.skip (.each fun _ _ => ⟨trivial, fun _ => rfl⟩) fun _ =>
        Quiet.skip (fun _ => ⟨trivial, fun _ => rfl⟩) fun _ => Quiet.skip (.members fun _ _ => ⟨trivial, fun _ => rfl⟩) fun _ =>
        ⟨⟨?_, ?_, l⟩, fun v => ⟨tidy_sit t e rfl rfl rfl rfl fun _ => old (by omega), ?_, le_rfl⟩⟩
      · exact (made_at e 2).trans (by simp [madeAt, d.1])
      · exact fun s => by simpa [d.1] using (shown_at e 2).1 s
      · refine scene_sit rfl rfl (fun k => ?_) (fun k => (shown_at e k).trans ?_) (fun k => (sheet_at e k).trans ?_) (fun h n => ?_) (fun _ _ => .rfl) fun _ _ _ _ => rfl
        · show update (scene u).made _ _ _ = _
          fin_cases k <;> simp [made_at e, madeAt, d.1]
        · fin_cases k <;> simp [d.1]
        · cases k <;> simp [sheetAt, d.1]
        · exact update_of_ne (by rintro rfl; exact n rfl) ..
    · exact same
  case pool6 =>
    split_ifs with d
    · refine ⟨⟨rfl, ?_, ?_, l⟩, fun v => ⟨tidy_sit t e rfl rfl rfl rfl fun _ => old (by omega), ?_, le_rfl⟩⟩
      · exact fun s => by simpa [madeAt, d.1] using (made_at e 2).symm.trans s
      · exact fun s => by simpa [d.1] using (shown_at e 2).1 s
      · refine scene_sit rfl rfl (fun k => (made_at e k).trans ?_) (fun k => ?_) (fun k => (sheet_at e k).trans ?_) (fun _ _ => rfl) (fun h n => ?_) fun _ _ _ _ => rfl
        · fin_cases k <;> simp [madeAt, d.1]
        · show _ ∈ insert _ (scene u).shown ↔ _
          fin_cases k <;> simp [shown_at e, d.1]
        · cases k <;> simp [sheetAt, d.1]
        · exact Set.mem_insert_iff.trans (or_iff_right (by rintro rfl; exact n rfl))
    · exact same
  case pool7 =>
    have late {s : ℕ} (d : p.step = 6) (m : 6 ≤ s) : Done Qr c (n - 1) (some (Said₂.inner (Γ := Γ) .done), u.sit i id { p with step := s }) (scene u, n) := by
      refine ⟨tidy_sit t e rfl rfl rfl rfl fun _ => old (by omega), scene_stay e rfl rfl (fun k => ?_) (fun k => ?_) fun k => ?_, Nat.sub_le ..⟩
      · fin_cases k <;> simp [madeAt, d, show 1 ≤ s by omega, show 5 ≤ s by omega]
      · fin_cases k <;> simp [d] <;> omega
      · cases k <;> simp [sheetAt, d, show 2 ≤ s by omega, show 4 ≤ s by omega]
    refine Quiet.skip (.members fun _ _ => ⟨trivial, fun _ => rfl⟩) fun _ => ?_
    split_ifs with d
    exacts [⟨trivial, fun _ => ⟨trivial, fun _ => late d.1 (by omega)⟩⟩, late d.1 (by omega), same]
  all_goals exact same
theorem obeys_asking (t : Tidy Qr u c) (sent x) (j : ∀ id S B, x ≠ .join id S B) {n : ℕ} (l : toll (.ask i sent x) ≤ n) :
    Obeys allowedLow movedLow (Done Qr c (n - toll (.ask i sent x))) (Hybrid.asking C Qa Qr i sent x u) (scene u, n) := by
  have same {α : Type} {a : α} {m} : Done Qr c (n - m) (a, u) (scene u, n) := done_same t rfl rfl rfl (Nat.sub_le ..)
  rcases x with ⟨id, S, B⟩ | ⟨id, _⟩ | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _, m, _⟩
  · exact absurd rfl (j _ _ _)
  all_goals
    simp only [Hybrid.asking, Ask.pool]
    rcases e : u.seats i id with _ | p
    · exact same
    try dsimp only
  · split_ifs with d
    · have l : 2 ≤ n := l
      have none (k : Fin 3) : (scene u).made (k, id, i) = none := (made_at e k).trans (by fin_cases k <;> simp [madeAt, d])
      have hid (k : Fin 3) : (k, id, i) ∉ (scene u).shown := fun s => by have := (shown_at e k).1 s; fin_cases k <;> simp [d] at this
      refine fun r _ => ⟨⟨none 0, hid 0, by omega⟩, fun v => ⟨⟨(update_of_ne (a' := (0, id, i)) (by simp) (some v) _).trans (none 1), hid 1, show 1 ≤ n - 1 by omega⟩, fun v' =>
        ⟨tidy_sit t e rfl rfl rfl rfl fun h => absurd h (by simp), ?_, le_rfl⟩⟩⟩
      refine scene_sit rfl rfl (fun k => ?_) (fun k => (shown_at e k).trans ?_) (fun k => (sheet_at e k).trans ?_) (fun h n => ?_) (fun _ _ => .rfl) fun _ _ _ _ => rfl
      · show update (update (scene u).made _ _) _ _ _ = _
        fin_cases k <;> simp [none, madeAt]
      · fin_cases k <;> simp [d]
      · exact (sheet_low (by omega) k).trans (sheet_low (by simp) k).symm
      · exact (update_of_ne (by rintro rfl; exact n rfl) ..).trans (update_of_ne (by rintro rfl; exact n rfl) ..)
    · exact same
  · exact same
  · exact same
  · split; exacts [⟨trivial, fun _ => same⟩, same]
  · split; exacts [⟨trivial, fun _ => same⟩, same]
  · split
    · refine ⟨trivial, fun _ => ⟨trivial, fun _ => ?_⟩⟩
      show Done _ _ _ (_, ite ..) _
      split; exacts [done_same t rfl rfl rfl (Nat.sub_le ..), same]
    · exact same
  · split
    · rcases sent m with _ | _
      exacts [same, ⟨trivial, fun _ => same⟩]
    · exact same
end Seated
open Seated
theorem Tidy.fine (t : Tidy Qr u c) : (scene u).Fine Qr := by
  have open' {k id i p} (e : (scene u).sheet k id i = some p) : ∃ q, u.seats i id = some q ∧ 2 ≤ q.step ∧ p.set = q.set ∧ p.lines = q.lines := by
    rw [sheet_eq] at e
    obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 e
    cases k <;> simp only [sheetAt] at b <;> split_ifs at b <;> cases b <;> exact ⟨q, a, by omega, rfl, rfl⟩
  refine ⟨t.few.imp fun A h => ⟨h.1.trans t.cap, fun x m => h.2 _ _ fun e => m (by rw [made_eq, e]; rfl)⟩, fun ⟨k, id, i⟩ ⟨p, e, l⟩ => ?_, fun k id i => ?_,
    fun k id i p e => ?_, fun id i p e => ?_⟩
  · rw [made_at e, madeAt, if_pos (by fin_cases k <;> simp at l ⊢ <;> omega)]; nofun
  · rw [sheet_eq, shown_iff]
    rcases u.seats i id with _ | p <;> cases k <;> simp [sheetAt, kind, Nat.succ_le_iff]
  · obtain ⟨q, a, l, s, b⟩ := open' e
    refine ⟨s ▸ (t.seat _ _ _ a).1, fun k' => (made_at a _).trans ?_⟩
    cases k' <;> simp [madeAt, kind, Sheet.cms, b, ((t.seat _ _ _ a).2.2 l).1, show 1 ≤ q.step by omega]
  · obtain ⟨q, a, l, s, b⟩ := open' e
    exact ⟨_, (sheet_at a false).trans (if_pos l), s.symm, b.symm⟩
theorem obeys_upper {x : Mid Γ} (h : Passing x) (t : Tidy Qr u c) {n : ℕ} (l : toll x ≤ n) :
    Obeys allowed moved (fun r g => Tidy Qr r.1.2 r.2 ∧ g.1 = scene r.1.2 ∧ n - toll x ≤ g.2)
      ((upper C Qa Qr x u).serve (coinLayer (R := Rest.Ans) C false) c) (scene u, n) := by
  have low {α : Type} {p : Hybrid.Low Γ (α × Up Γ)} {c c' : CoinSt Γ} {m g} (e : Obeys allowedLow movedLow (Done Qr c m) p g) (s : Grows c c') :
      Obeys allowed moved (fun r g => Tidy Qr r.1.2 r.2 ∧ g.1 = scene r.1.2 ∧ m ≤ g.2) (p.serve (coinLayer (R := Rest.Ans) C false) c') g :=
    (obeys_low e c').imp fun _ _ v => ⟨tidy_grow v.1.1 (s.trans v.2), v.1.2⟩
  have same {α : Type} {a : α} {m} : Done Qr c (n - m) (a, u) (scene u, n) := done_same t rfl rfl rfl (Nat.sub_le ..)
  by_cases j : ∃ i sent id S B, x = .ask i sent (.join id S B)
  · obtain ⟨i, sent, id, S, B, rfl⟩ := j
    rw [upper, Hybrid.asking]
    split
    case isFalse => exact same
    split
    case isFalse => exact same
    rename_i cap
    rw [serve_seq, Hybrid.coin, serve_call]
    intro r hr
    obtain ⟨grow, new⟩ := took S B r hr
    obtain ⟨_ | v, z⟩ := r
    · exact low (p := pure (false, u)) same grow
    obtain ⟨m, fresh, taken⟩ := new nofun
    have none : u.seats i id = none := by
      rcases e : u.seats i id with _ | p
      exacts [rfl, let ⟨q, a, b⟩ := (t.seat _ _ _ e).2.1; (fresh q a b).elim]
    refine low (c := { c with coins := z.coins }) (Quiet.skip (.each fun _ => .members fun _ => ?_) fun _ => ⟨⟨fun i' id' q hq => ?_, ?_, cap.2⟩, ?_, Nat.sub_le ..⟩) (.same rfl)
    · split; exacts [fun _ => ⟨trivial, fun _ => rfl⟩, (quiet_coin _).map]
    · rw [seats_sit rfl] at hq
      split_ifs at hq with d
      · cases d; cases hq; exact ⟨m, taken, fun l => absurd l (by simp)⟩
      · exact (tidy_grow t grow).seat _ _ _ hq
    · obtain ⟨A, a, b⟩ := t.few
      refine ⟨insert (id, i) A, (card_insert_le ..).trans (Nat.succ_le_succ a), fun i' id' hq => ?_⟩
      rw [seats_sit rfl] at hq
      split_ifs at hq with d
      exacts [d ▸ mem_insert_self .., mem_insert_of_mem (b _ _ hq)]
    · refine scene_sit rfl rfl (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun _ _ => rfl) (fun _ _ => .rfl) fun _ _ _ _ => rfl
      · rw [made_eq, none]; fin_cases k <;> simp [madeAt]
      · rw [shown_iff, none]; fin_cases k <;> simp
      · rw [sheet_eq, none]; exact (sheet_low (by simp) k).symm
  refine low (c := c) ?_ (.same rfl)
  cases x with
  | ora z => exact h.elim
  | ora₂ z => exact h.elim
  | key => exact ⟨trivial, fun _ => same⟩
  | mask => exact ⟨trivial, fun _ => same⟩
  | ask i sent x => rw [upper]; split; exacts [obeys_asking t _ _ (fun _ _ _ e => j ⟨_, _, _, _, _, by rw [e]⟩) l, same]
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : u.seats i id with _ | p
      · exact same
      · rw [(tidy_tr t tr).2]; exact obeys_pooling (tidy_tr t tr).1 e _ (by cases x <;> exact h) l
    · exact same
  | ideal k x =>
    simp only [upper]; split
    · split
      exacts [⟨trivial, fun _ => same⟩, ⟨trivial, fun _ => same⟩, fun _ _ => done_same t rfl rfl rfl (Nat.sub_le ..)]
    · exact same
  | _ => exact same
/-- A seat opens a secret. -/
theorem Seated.opens {u' : Up Γ} {i id k} {p p' : Seat Γ} {x} (t : Tidy Qr u c) (e : u.seats i id = some p) (s : u'.seats = (u.sit i id p').seats)
    (j : u'.joins = u.joins) (tr : u'.tr = u.tr) (set : p'.set = p.set) (own : p'.lines i = p'.own ∧ u.tr ≠ none) (a : ∀ k, madeAt p k = madeAt p' k)
    (b : ∀ k' : Fin 3, k' = kind k ∨ ![2, 4, 6] k' ≤ p.step ↔ ![2, 4, 6] k' ≤ p'.step) (new : sheetAt (u.tr.getD []) p k = none)
    (now : sheetAt (u.tr.getD []) p' k = some x) (other : sheetAt (u.tr.getD []) p (!k) = sheetAt (u.tr.getD []) p' (!k)) :
    Tidy Qr u' c ∧ (scene u).Opens Qr (scene u') k id i x := by
  have t' := tidy_sit t e s j tr set fun _ => own
  let w : Scene Γ := ⟨(scene u).made, insert (kind k, id, i) (scene u).shown, fun k' id' i' => if (k', id', i') = (k, id, i) then some x else (scene u).sheet k' id' i'⟩
  have eq : w = scene u' := by
    refine scene_sit s tr (fun k => (made_at e k).trans (a k)) (fun k' => ?_) (fun k' => ?_) (fun _ _ => rfl) (fun h n => ?_) fun _ _ _ n => ?_
    · simp only [w, Set.mem_insert_iff, shown_at e, Prod.mk.injEq, and_true, b]
    · by_cases d : k' = k
      · subst d; exact (if_pos rfl).trans now.symm
      · obtain rfl : k' = !k := by cases k <;> cases k' <;> simp_all
        exact (if_neg (by simp)).trans ((sheet_at e _).trans other)
    · exact Set.mem_insert_iff.trans (or_iff_right (by rintro rfl; exact n rfl))
    · exact if_neg fun d => n (congrArg Prod.snd d)
  refine ⟨t', t.fine, t'.fine, (sheet_at e k).trans new, ?_, ?_, ?_, fun _ _ _ n => ?_⟩ <;> rw [← eq]
  exacts [if_pos rfl, if_neg n]
theorem opens_second (t : Tidy Qr u c) {i id p lines} (tr) (e : u.seats i id = some p) (step : p.step = 1) (own : lines i = p.own) :
    Tidy Qr (second u i tr id p lines) c ∧
    (scene u).Opens Qr (scene (second u i tr id p lines)) false id i ⟨u.tr.getD tr, p.set, lines, p.size, 0, 0⟩ := by
  rw [(tidy_tr t tr).2]
  refine Seated.opens (p' := { p with step := 2, lines }) (tidy_tr t tr).1 e rfl rfl rfl rfl ⟨own, nofun⟩ (fun k => ?_) (fun k => ?_) ?_ rfl ?_
  · fin_cases k <;> simp [madeAt, step]
  · fin_cases k <;> simp [kind, step]
  · simp [sheetAt, step]
  · simp [sheetAt, step]
theorem opens_fourth (t : Tidy Qr u c) {i id p} (tr links) (e : u.seats i id = some p) (step : p.step = 3) :
    Tidy Qr (fourth u i tr id p links) c ∧
    (scene u).Opens Qr (scene (fourth u i tr id p links)) true id i ⟨u.tr.getD tr, p.set, p.lines, p.size, p.seed, links⟩ := by
  rw [(tidy_tr t tr).2]
  refine Seated.opens (p' := { p with step := 4, links }) (tidy_tr t tr).1 e rfl rfl rfl rfl ⟨((t.seat _ _ _ e).2.2 (by omega)).1, nofun⟩
    (fun k => ?_) (fun k => ?_) ?_ rfl ?_
  · fin_cases k <;> simp [madeAt, step]
  · fin_cases k <;> simp [kind, step]
  · simp [sheetAt, step]
  · simp [sheetAt, step]

end Glaze.Game.Quantum.Pool.Seeds
