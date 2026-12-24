import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Base
/-! # From the game over three parts to the game over the tables: an order, cut into its phases -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message)
open Graupel.Release (Entry)
open scoped ENNReal
variable {Λ : Tools} (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (e : Spare) (P : Stand) (a b : Coins)

/-! ## The end of an order -/
abbrev Result (Λ : Tools) := Option Message × Option Secrets × Seat Λ
variable (k : Desk Λ) (B : Option (Finset Party)) (g : Config (scheme F T N)) (l : List Entry) (i : Party) (o : Order Λ)
/-- The state of the layer once party i has sent from the new state s. -/
def sent (s : Seat Λ) (V : Vault Λ) : Desk Λ :=
  { k with seats := update k.seats i s, vault := V, said := update k.said i (update (k.said i) s.round (s.hist, s.view)) }
def stores (p : Secrets) : Config (scheme F T N) := ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩
/-- The state over the parts after the step with the result r and the store w. -/
def endL (r : Result Λ) (w : Store Λ) : Laid Λ T N F := (if r.2.1.isSome then some (B.getD k.fallen) else B, k.named,
  update k.seats i r.2.2, w, r.2.1.elim g (stores T N F g i), l)
/-- The rest of the order over the tables, after the step with the result r and the store V. -/
def endR (r : Result Λ) (V : Vault Λ) : Over Λ Ask.Ans (Option Message × Mid Λ T N F) :=
  if r.1.isSome ∧ ¬ k.Sound N h i o r.2.2 V then pure (none, stopped k i V, g, l) else
  match r.1, r.2.1 with
  | some m, some p => if k.handle.isSome then pure (some m, sent k i r.2.2 V, stores T N F g i p, l) else
      (fun _ => (some m, { sent k i r.2.2 V with handle := p.handle }, stores T N F g i p, l)) <$> k.keys N h e call
  | some m, none => if i ≠ h then pure (some m, sent k i r.2.2 V, g, l) else do
      let x ← if (k.seats i).round = 30 then searched N h r.2.2 else pure k.commits
      if (k.seats i).round = 30 then opening h r.2.2 ((k.seats i).view.check (k.seats i).held + V.pad)
      pure (some m, { sent k i r.2.2 V with commits := x, dealt := k.dealt || r.2.2.round = 24 }, g, l)
  | none, _ => pure (none, { k with seats := update k.seats i r.2.2, vault := V }, g, l)
/-- The two steps end alike, and the rest of the order gives tied states. -/
def Ends (n : ℕ) (r : Result Λ × Store Λ × Lower Λ) (r' : Result Λ × Vault Λ × Tables Λ) : Prop :=
  ∀ u ∈ (lawWith tables (endR T N h F e k g l i o r'.1 r'.2.1) r'.2.2).support,
    r.1.1 = u.1.1 ∧ Tie T N h F e P a b n (endL T N F k B g l i r.1 r.2.1, r.2.2) (u.1.2, u.2)
variable {T N h loads F e P a b k B g l i o}
theorem order_on {whole : Bool} {n : ℕ} {ε : ℝ≥0∞} {x : Lower Λ} {y : Tables Λ} (fell : k.fallen = fallen T N F g) (hi : i ∈ honest N k.fallen)
    (c : Coupled (Ends T N h F e P a b k B g l i o n) 1 ε
      (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) ((k.seats i).step T N loads o) (k.vault.store, x))
      (lawWith (storeR N h e P k.fallen) ((k.seats i).step T N loads o) (k.vault, y))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tie T N h F e P a b n r.2 r'.2) 1 ε
      (left T N h loads F e P a b whole (.inl (.order i o)) ((B, k.named, k.seats, k.vault.store, g, l), x))
      (right T N h loads F e P whole (.inl (.order i o)) ((k, g, l), y)) := by
  intro φ φ' one le
  have eL : mean (left T N h loads F e P a b whole (.inl (.order i o)) ((B, k.named, k.seats, k.vault.store, g, l), x)) φ =
      mean (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) ((k.seats i).step T N loads o) (k.vault.store, x))
        fun r => φ (r.1.1, endL T N F k B g l i r.1 r.2.1, r.2.2) := by
    rw [left, under, mean_map, laid, ← fell, if_neg (not_not.2 hi), mean_lawWith_map, mean_lawWith_serve]; rfl
  have eR : mean (right T N h loads F e P whole (.inl (.order i o)) ((k, g, l), y)) φ' =
      mean (lawWith (storeR N h e P k.fallen) ((k.seats i).step T N loads o) (k.vault, y)) fun r =>
        mean (lawWith tables (endR T N h F e k g l i o r.1 r.2.1) r.2.2) fun u => φ' (u.1.1, u.1.2, u.2) := by
    rw [right, under, mean_map, middle, if_neg (not_not.2 hi), mean_lawWith_seq, Desk.step, mean_lawWith_map, mean_lawWith_serve]
    refine congrArg _ (funext fun r => congrArg (mean · _) (congrArg (lawWith tables · _) ?_))
    obtain ⟨⟨m, p, s⟩, V, t⟩ := r
    dsimp only [endR]
    by_cases u : m.isSome ∧ ¬ k.Sound N h i o s V
    · rw [if_pos u, if_pos u]; rfl
    rw [if_neg u, if_neg u]
    rcases m with _ | m
    · rfl
    rcases p with _ | p <;> simp only [Option.isSome_some, if_true, update_self, sent] <;> rfl
  rw [eL, eR]
  exact c _ _ (fun _ => one _) fun r r' m => le_mean _ fun u hu => le _ _ (m u hu)

/-! ## Parts of the relation under gains -/
/-- Tags, with the cells of X left out. -/
def TagsBut (k : Desk Λ) (X : Secret Λ → Prop) (t : Streams Λ) : Prop := ∀ n i j x d, i ∉ k.fallen → j ∉ k.fallen →
  t (.inl ((n, min i j, max i j), j, i, .tag x d)) ≠ none → X (.inl ((n, min i j, max i j), j, i, .tag x d)) ∨
  n = names k j i ∧ Made k j d x ∨ (k.seats i).round = 0 ∨ 23 ≤ (k.seats i).round ∧ d.2.length < (k.seats i).hist.2.length
section
variable {S X : Secret Λ → Prop} {x x' : Lower Λ} {y y' : Tables Λ} {q : Prop}
theorem Tags.but (t : Tags k x.2.2.1) : TagsBut k X x.2.2.1 := fun n i j z d u v m => .inr (t n i j z d u v m)
theorem TagsBut.gain (t : TagsBut k X x.2.2.1) (c : Gains S x x' y y') (s : ∀ n i j z d, S (.inl (n, j, i, .tag z d)) →
    X (.inl (n, j, i, .tag z d))) : TagsBut k X x'.2.2.1 := fun n i j z d u v m => by
  rcases c.cells (.inl ((n, min i j, max i j), j, i, .tag z d)) with ⟨m', -⟩ | ⟨m', -⟩
  exacts [t n i j z d u v (m' ▸ m), .inl (s _ _ _ _ _ m')]
theorem Views.mono {o o' : Answers} (c : ∀ z u, o z = some u → o' z = some u) {d : List (Λ.Past ⊕ Part)} {ι w} (v : Views o d ι w) :
    Views o' d ι w := by
  induction v with
  | start past => exact .start past
  | next _ t ih => exact .next ih (One.takes_mono c t)
theorem Orderly.gain {o o' : Answers} (r : Orderly N h k B o) (c : ∀ z u, o z = some u → o' z = some u) : Orderly N h k B o' :=
  { r with sent := fun j ι d w m => { r.sent j ι d w m with view := (r.sent j ι d w m).view.mono c } }
theorem Cells.gain (r : Cells T N h F e P a b k B q g x.2.2.1 x.2.2.2 y.2) (c : Gains S x x' y y') (s : ∀ z, S z → ¬ Apart N h k B z) :
    Cells T N h F e P a b k B q g x'.2.2.1 x'.2.2.2 y'.2 := by
  have off {z} (m : Apart N h k B z) := c.off fun u => s z u m
  rw [c.used]
  refine ⟨fun z m => c.same (r.same z m), fun z m u => (off m).2.trans (r.blind z m u), fun m => ⟨(r.masks m).1, fun z =>
    (off (z := .inr (.masks z h)) rfl).1.trans ((r.masks m).2 z)⟩, fun m => ⟨(r.errors m).1, fun z d =>
    (off (z := .inr (.errors z h d)) rfl).1.trans ((r.errors m).2 z d)⟩, fun j m => ⟨(r.coins j m).1, fun d z =>
    (off (z := .inr (.coinKey j d z)) m).1.trans ((r.coins j m).2 d z)⟩, fun j m => ⟨(r.deals j m).1, fun z u =>
    (off (z := .inl z) (.inl ⟨j, m, u⟩)).1.trans ((r.deals j m).2 z u)⟩, fun B' m z u => ?_, fun z u v =>
    (off (z := .inl z) (.inr (.inl u))).1.trans (r.blank z u v), r.fresh, r.secrets⟩
  rw [(off (z := .inl z) (.inr (.inr u))).1, (off (z := .inl z) (.inr (.inr u))).2]
  exact r.keys B' m z u
end

/-! ## The middle of an order -/
variable (T N h F e P a b k B g i) in
/-- The relation in the middle of an order to party i, where the store is V and the tags at cells of X are not yet placed. -/
structure Midway (X : Secret Λ → Prop) (n : ℕ) (x : Lower Λ) (V : Vault Λ) (y : Tables Λ) : Prop where
  fell : k.fallen = fallen T N F g
  mem : i ∈ honest N k.fallen
  vault : V = { k.vault with opened := V.opened }
  answers : y.1 = x.1
  hashes : ∀ z, y.2 (.inl z) = x.2.1.1 z
  size : {z | x.2.1.1 z ≠ none}.encard ≤ n
  order : Orderly N h k B x.1
  tags : TagsBut k X x.2.2.1
  prints : Prints N h k B x.2.1.1 x.2.1.2
  cells : Cells T N h F e P a b k B False g x.2.2.1 x.2.2.2 y.2
section
variable {S X : Secret Λ → Prop} {n : ℕ} {x x' : Lower Λ} {y y' : Tables Λ} {V : Vault Λ}
theorem Core.midway (c : Core T N h F e P a b k B g n x y) (fell : k.fallen = fallen T N F g) (hi : i ∈ honest N k.fallen) :
    Midway T N h F e P a b k B g i X n x k.vault y := ⟨fell, hi, rfl, c.answers, c.hashes, c.size, c.order, c.tags.but, c.prints, c.cells⟩
theorem Midway.quiet (c : Midway T N h F e P a b k B g i X n x V y) (q : Quiet S x x' y y') (s : ∀ z, S z → ¬ Apart N h k B z)
    (t : ∀ n i j z d, S (.inl (n, j, i, .tag z d)) → X (.inl (n, j, i, .tag z d))) : Midway T N h F e P a b k B g i X n x' V y' :=
  ⟨c.fell, c.mem, c.vault, q.gains.answers.1, fun z => (q.right z).trans ((c.hashes z).trans (congrFun q.left z).symm), q.left ▸ c.size,
    c.order.gain q.gains.answers.2, c.tags.gain q.gains t, q.left ▸ q.gains.vowed ▸ c.prints, c.cells.gain q.gains s⟩
theorem Midway.store (c : Midway T N h F e P a b k B g i X n x V y) : V.store = k.vault.store := by rw [c.vault]
end

/-! ## The phases -/
variable (T N h loads F e P a b) in
/-- After the tests on the reply p, with the points z and the new view v, the rest of the step ends alike. -/
def Finishes (k : Desk Λ) (i : Party) : Prop := ∀ B g l n x V y p sealed tags z v,
  Midway T N h F e P a b k B g i (Tested k i) n x V y → Heard N k i (Part.cut N p) V x.2.1.1 →
  Takes (part x.1) (k.seats i).view (k.seats i).round ((Part.cut N p).reply 0 0 0 0 0) v →
  Seat.Passes T N loads { k.seats i with points := z } v (k.seats i).round →
  Coupled (Ends T N h F e P a b k B g l i (.reply p sealed tags) (n + 128)) 1 ((n + 128 : ℕ) / 2 ^ 512)
    (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen))
      (Keygen.Links.Counts.finish T N loads (k.seats i) z (Part.cut N p) sealed v) (k.vault.store, x))
    (lawWith (storeR N h e P k.fallen) (Keygen.Links.Counts.finish T N loads (k.seats i) z (Part.cut N p) sealed v) (V, y))
/-- The rest of a step from one of the rounds of S. -/
def Speaks (S : ℕ → Prop) : Prop := All fun Λ T N h loads _ F e P a b => ∀ (k : Desk Λ) i, S (k.seats i).round →
  Finishes T N h loads F e P a b k i
/-- The sum of the points is alike in both games, once the echo of round 28 has passed. -/
def Gathers : Prop := All fun Λ T N h _ _ F e P a b => ∀ (k : Desk Λ) i B g n x V y p,
  Midway T N h F e P a b k B g i (Tested k i) n x V y → Heard N k i p V x.2.1.1 → (k.seats i).round = 28 →
  Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = k.vault.store ∧ r'.2.1 = V ∧ Midway T N h F e P a b k B g i (Tested k i) n r.2.2 V r'.2.2 ∧
      r.2.2.2.1.1 = x.2.1.1)
    (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) ((k.seats i).gather T N) (k.vault.store, x))
    (lawWith (storeR N h e P k.fallen) ((k.seats i).gather T N) (V, y))
/-- The order to begin. -/
def Begins : Prop := All fun Λ T N h loads _ F e P a b => ∀ (k : Desk Λ) i B g l n x y name past names keys,
  Midway T N h F e P a b k B g i (fun _ => False) n x k.vault y → (k.seats i).round = 22 →
  Exact (Ends T N h F e P a b k B g l i (.begin name past names keys) n)
    (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) ((k.seats i).step T N loads (.begin name past names keys)) (k.vault.store, x))
    (lawWith (storeR N h e P k.fallen) ((k.seats i).step T N loads (.begin name past names keys)) (k.vault, y))
end Graupel.Adaptive.Keygen.Wire.Guard
