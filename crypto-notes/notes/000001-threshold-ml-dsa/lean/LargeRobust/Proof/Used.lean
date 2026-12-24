import LargeRobust.Proof.Shown
import LargeRobust.Proof.Blame
import SeedEngine.Proof.Sharing

/-! # Rules on the calls of the vault, with the replies that can occur under a fixed hash -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit Plus pickAt)
open LargeTables (Profile Listing Long)
open OutsideTables (After Runs)
variable {p : Profile} {W : Wires p}

variable (W) in
/-- What the calls have made and shown. A coin is own if (D2) showed it first, and a value holds whether a complete Number showed it first. -/
structure Used where
  (made : Set Item := ∅) (committed : Set Name := ∅) (tries : ℕ := 0)
  shifts : p.Toss × Listing p × ℕ → Option Plus := fun _ => none
  (coins : Name → Option p.Toss := fun _ => none) (own : Set Name := ∅) (lists : Name → Option (Listing p) := fun _ => none)
  (values : Name → Option (Name × Chal × W.F × Bool) := fun _ => none) (verdicts : Name → Option (Option (Vec 5 Fq)) := fun _ => none)
namespace Used
variable (Q : ℕ) (H : Bytes → Out) (k : Public) (u : Used W)
/-- The list stands in the vault below, on the attempt a and the kit κ. -/
def Below (l : Listing p) (a κ : Name) : Prop := u.lists l.coin = some l ∧ l.coin ∉ u.own ∧ (head l).attempt = a ∧ (head l).kit = κ
/-- The number D and the challenge c are the true ones of a list below. -/
def Live (a κ : Name) (c : Chal) (D : Long) : Prop := ∃ l t y s, u.Below l a κ ∧ u.coins l.coin = some t ∧ u.values κ = some (a, c, y, true) ∧ D = W.tr y ∧
  u.shifts (t, l, 0) = some s ∧ pickAt (p := p.base) H k l.msg (head l).commit s = some c
def Allows : Ask W → Prop
  | .nonce a => .attempt a ∉ u.made | .kit κ => .kit κ ∉ u.made | .coin n => .coin n ∉ u.made
  | .commit a D s => .attempt a ∈ u.made ∧ a ∉ u.committed ∧ u.tries < Q ∧ #D ≤ p.f ∧ s.Sums D a
  | .complete l => u.lists l.coin = none ∧ l.positions.length = 1 ∧ (∀ y ∈ all l, y ∈ u.made) ∧ (head l).attempt ∈ u.committed ∧
      (u.coins l.coin = none → u.values (head l).kit = none) ∧ ∀ n l', u.lists n = some l' → ¬ Shares l l'
  | .toss n => .coin n ∈ u.made
  | .number a κ c done => .attempt a ∈ u.made ∧ .kit κ ∈ u.made ∧ (∀ z ∈ u.values κ, z.1 = a ∧ z.2.1 = c) ∧ (u.values κ = none → done → Fit c ∧ ∃ l, u.Below l a κ)
  | .verdict a κ c D | .bit a κ c D => u.Live H k a κ c D
  | .response a c => ∃ κ D z, u.Live H k a κ c D ∧ u.verdicts a = some (some z)
  | .onP _ a κ c .. => ∃ y d, u.values κ = some (a, c, y, d)
  | .onB _ a κ D .. => (∃ c, u.Live H k a κ c D) ∧ u.verdicts a ≠ none
  | _ => True
def tossed (n : Name) (t : p.Toss) : Used W := { u with coins := update u.coins n (some t), own := if u.coins n = none then insert n u.own else u.own }
def completed (l : Listing p) (t : p.Toss) : Used W := { u with coins := update u.coins l.coin (some t), lists := update u.lists l.coin (some l) }
def valued (a κ : Name) (c : Chal) (y : W.F) (d : Bool) : Used W := { u with values := update u.values κ (some ((u.values κ).getD (a, c, y, d))) }
def judged (a : Name) (z : Option (Vec 5 Fq)) : Used W := { u with verdicts := update u.verdicts a (some z) }
/-- The replies that agree with what has shown, and the record after them. -/
def Gives : (x : Ask W) → x.Reply → Used W → Prop
  | .key, r, u' => (r = none ∨ r = some k) ∧ u' = u
  | .nonce a, _, u' => u' = { u with made := insert (.attempt a) u.made }
  | .kit κ, _, u' => u' = { u with made := insert (.kit κ) u.made }
  | .coin n, _, u' => u' = { u with made := insert (.coin n) u.made }
  | .commit a .., _, u' => u' = { u with committed := insert a u.committed, tries := u.tries + 1 }
  | .plus t l i, y, u' => (∀ y' ∈ u.shifts (t, l, i), y = y') ∧ u' = { u with shifts := update u.shifts (t, l, i) (some y) }
  | .complete l, t, u' => (∀ t' ∈ u.coins l.coin, t = t') ∧ u' = u.completed l t
  | .toss n, t, u' => (∀ t' ∈ u.coins n, t = t') ∧ u' = u.tossed n t
  | .number a κ c d, y, u' => (∀ z ∈ u.values κ, y = z.2.2.1) ∧ u' = u.valued a κ c y d
  | .verdict a .., z, u' => (∀ z' ∈ u.verdicts a, z = z') ∧ u' = u.judged a z
  | .bit a .., b, u' => ∃ z, (∀ z' ∈ u.verdicts a, z = z') ∧ (b ↔ z ≠ none) ∧ u' = u.judged a z
  | .response .., _, u' => u' = u
  | .onP j _ κ _ G P, b, u' => (∀ z ∈ u.values κ, b ↔ P.eval (W.pts.x j) = W.pts.fill W.slot G z.2.2.1 0 j) ∧ u' = u
  | .onB j a _ _ G R, b, u' => (∀ z ∈ u.verdicts a, b ↔ R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE G (if z ≠ none then 1 else 0) 0 j) ∧ u' = u
end Used
variable (W) in
def ruled (Q : ℕ) (H : Bytes → Out) (k : Public) : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) (Used W)
  | .inl x, u, Φ => Φ (H x) u
  | .inr x, u, Φ => u.Allows Q H k x ∧ ∀ r u', u.Gives k x r u' → Φ r u'
theorem ruled_mono {Q H k} : (ruled W Q H k).Mono := by
  rintro (x | x) s Φ Φ' h a
  exacts [h _ _ a, ⟨a.1, fun r u' e => h _ _ (a.2 r u' e)⟩]

namespace Used
variable {Q : ℕ} {H : Bytes → Out} {k : Public} {u u' : Used W}
/-- What has shown stays. -/
structure Le (u u' : Used W) : Prop where
  (made : u.made ⊆ u'.made) (shifts : ∀ z y, u.shifts z = some y → u'.shifts z = some y) (coins : ∀ n t, u.coins n = some t → u'.coins n = some t)
  (lists : ∀ n l, u.lists n = some l → u'.lists n = some l) (values : ∀ κ z, u.values κ = some z → u'.values κ = some z)
  (verdicts : ∀ a z, u.verdicts a = some z → u'.verdicts a = some z) (own : ∀ n, u.coins n ≠ none → n ∈ u'.own → n ∈ u.own)
theorem keep {X Y : Type} [DecidableEq X] {f : X → Option Y} {x x' y y'} (h : ∀ z ∈ f x, y = z) (e : f x' = some y') : update f x (some y) x' = some y' := by
  rw [update_apply]; split_ifs with w; exacts [congrArg some (h y' (w ▸ e)), e]
theorem Le.refl : u.Le u := ⟨subset_rfl, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
theorem le_valued {a κ c y d} : u.Le (u.valued a κ c y d) := { Le.refl with values := fun _ _ => keep (f := u.values) fun z e => by rw [show u.values κ = some z from e]; rfl }
theorem le_tossed {n t} (g : ∀ t' ∈ u.coins n, t = t') : u.Le (u.tossed n t) := { Le.refl with
  coins := fun _ _ => keep g
  own := fun m a b => by
    simp only [tossed] at b; split_ifs at b with e
    · exact b.resolve_left (by rintro rfl; exact a e)
    · exact b }
theorem le_judged {a z} (g : ∀ z' ∈ u.verdicts a, z = z') : u.Le (u.judged a z) := { Le.refl with verdicts := fun _ _ => keep g }
theorem Gives.le {x r} (a : u.Allows Q H k x) (g : u.Gives k x r u') : u.Le u' := by
  cases x with
  | key | onP | onB => exact g.2 ▸ .refl
  | response => exact (show u' = u from g) ▸ .refl
  | nonce | kit | coin => cases g; exact { Le.refl with made := Set.subset_insert .. }
  | commit => cases g; exact { Le.refl with }
  | plus => exact g.2 ▸ { Le.refl with shifts := fun _ _ => keep g.1 }
  | complete => exact g.2 ▸ { Le.refl with coins := fun _ _ => keep g.1, lists := fun _ _ => keep (f := u.lists) (by simp [a.1]) }
  | toss => exact g.2 ▸ le_tossed g.1
  | number => exact g.2 ▸ le_valued
  | verdict => exact g.2 ▸ le_judged g.1
  | bit => obtain ⟨z, a, -, rfl⟩ := g; exact le_judged a
theorem Live.up {a κ c D} (h : u.Live H k a κ c D) (le : u.Le u') : u'.Live H k a κ c D :=
  let ⟨l, t, y, s, b, x₁, x₂, x₃, x₄, x₅⟩ := h
  ⟨l, t, y, s, ⟨le.lists _ _ b.1, fun z => b.2.1 (le.own _ (by simp [x₁]) z), b.2.2⟩, le.coins _ _ x₁, le.values _ _ x₂, x₃, le.shifts _ _ x₄, x₅⟩
/-- What the rules keep. -/
structure Tidy (u : Used W) : Prop where
  lists : ∀ n l, u.lists n = some l → l.coin = n ∧ l.positions.length = 1 ∧ u.coins n ≠ none ∧ ∀ n' l', u.lists n' = some l' → Shares l l' → l' = l
  coins : ∀ n, u.coins n ≠ none → .coin n ∈ u.made ∧ (u.lists n ≠ none ∨ n ∈ u.own)
  values : ∀ κ z, u.values κ = some z → .attempt z.1 ∈ u.made ∧ .kit κ ∈ u.made
  verdicts : ∀ a, u.verdicts a ≠ none → ∃ κ c D, u.Live H k a κ c D
  committed : ∀ a ∈ u.committed, .attempt a ∈ u.made
theorem Tidy.first : Tidy (H := H) (k := k) ({} : Used W) := by constructor <;> simp
theorem Tidy.live_one (h : u.Tidy (H := H) (k := k)) {a κ c D κ' c' D'} (x : u.Live H k a κ c D) (y : u.Live H k a κ' c' D') : κ' = κ ∧ c' = c ∧ D' = D := by
  obtain ⟨l, t, v, s, b, -, x₂, rfl, -⟩ := x; obtain ⟨l', t', v', s', b', -, y₂, rfl, -⟩ := y
  obtain ⟨-, o, -, one⟩ := h.lists _ l b.1
  obtain rfl := one _ l' b'.1 ⟨_, attempt_mem o, b.2.2.1.trans b'.2.2.1.symm ▸ attempt_mem (h.lists _ l' b'.1).2.1⟩
  obtain rfl := b.2.2.2.symm.trans b'.2.2.2
  cases x₂.symm.trans y₂; exact ⟨rfl, rfl, rfl⟩
theorem Tidy.next (h : u.Tidy (H := H) (k := k)) {x r} (a : u.Allows Q H k x) (g : u.Gives k x r u') : u'.Tidy (H := H) (k := k) := by
  have le := g.le a
  have base (e₁ : u'.lists = u.lists) (e₂ : u'.coins = u.coins) (e₃ : u'.own = u.own) (e₄ : ∀ κ z, u'.values κ = some z → .attempt z.1 ∈ u'.made ∧ .kit κ ∈ u'.made)
      (e₅ : ∀ a, u'.verdicts a ≠ none → ∃ κ c D, u.Live H k a κ c D) (e₆ : ∀ a ∈ u'.committed, .attempt a ∈ u.made) : u'.Tidy (H := H) (k := k) :=
    ⟨e₁ ▸ e₂ ▸ h.lists, fun n z => e₁ ▸ e₃ ▸ (h.coins n (e₂ ▸ z)).imp_left (le.made ·), e₄, fun a z => let ⟨κ, c, D, w⟩ := e₅ a z; ⟨κ, c, D, w.up le⟩,
      fun a z => le.made (e₆ a z)⟩
  have vals κ z e := (h.values κ z e).imp (le.made ·) (le.made ·)
  have judge {b κ c D z} (l : u.Live H k b κ c D) (b') (e : (u.judged b z).verdicts b' ≠ none) : ∃ κ c D, u.Live H k b' κ c D := by
    by_cases w : b' = b
    exacts [⟨κ, c, D, w ▸ l⟩, h.verdicts b' (by simpa [judged, w] using e)]
  have up b e := (h.verdicts b e).imp fun _ => Exists.imp fun _ => Exists.imp fun _ z => Live.up z le
  cases x with
  | key | onP | onB => exact g.2 ▸ h
  | response => exact (show u' = u from g) ▸ h
  | nonce | kit | coin => cases g; exact base rfl rfl rfl vals h.verdicts h.committed
  | commit => cases g; exact base rfl rfl rfl vals h.verdicts fun b e => e.elim (· ▸ a.1) (h.committed b)
  | plus => obtain ⟨-, rfl⟩ := g; exact base rfl rfl rfl vals h.verdicts h.committed
  | verdict => obtain ⟨-, rfl⟩ := g; exact base rfl rfl rfl vals (judge a) h.committed
  | bit => obtain ⟨z, -, -, rfl⟩ := g; exact base rfl rfl rfl vals (judge a) h.committed
  | number b κ c d =>
    obtain ⟨-, rfl⟩ := g
    refine base rfl rfl rfl (fun κ' z e => ?_) h.verdicts h.committed
    simp only [valued, update_apply] at e; split_ifs at e with w
    · subst w; cases e
      rcases e : u.values κ' with _ | z
      exacts [⟨a.1, a.2.1⟩, h.values _ z e]
    · exact h.values _ z e
  | toss n =>
    obtain ⟨-, rfl⟩ := g
    refine ⟨fun m l e => (h.lists m l e).imp_right (.imp_right (.imp_left fun z => ?_)), fun m z => ?_, h.values, up, h.committed⟩
    · obtain ⟨t, z⟩ := Option.ne_none_iff_exists'.1 z; simp [le.coins _ _ z]
    · simp only [tossed, update_apply] at z ⊢
      by_cases w : m = n
      · subst w; refine ⟨a, ?_⟩; split_ifs with e; exacts [.inr (.inl rfl), (h.coins m e).2]
      · rw [if_neg w] at z; refine (h.coins m z).imp_right (.imp_right fun e => ?_); split_ifs; exacts [.inr e, e]
  | complete l =>
    obtain ⟨-, rfl⟩ := g
    refine ⟨fun m l' e => ?_, fun m z => ?_, h.values, up, h.committed⟩
    · simp only [completed, update_apply] at e ⊢; split_ifs at e ⊢ with w
      · cases e; refine ⟨w.symm, a.2.1, nofun, fun n' l' e s => ?_⟩
        split_ifs at e; exacts [(Option.some.inj e).symm, (a.2.2.2.2.2 n' l' e s).elim]
      · obtain ⟨x₁, x₂, x₃, x₄⟩ := h.lists m l' e
        refine ⟨x₁, x₂, x₃, fun n' l'' e' s => ?_⟩
        split_ifs at e'; exacts [(a.2.2.2.2.2 m l' e (Option.some.inj e' ▸ s.symm)).elim, x₄ n' l'' e' s]
    · simp only [completed, update_apply] at z ⊢; split_ifs at z ⊢ with w
      exacts [⟨w ▸ a.2.2.1 _ (coin_mem l), .inl nofun⟩, h.coins m z]
end Used

/-- A polynomial of degree f through more than f true points has the true value and all true points. -/
theorem true_of_points {R : Type} [CommRing R] (π : SeedEngine.Points p.Party R) {a : R} (ha : π.Slot a) {G B : Finset p.Party} (hB : #B = p.f) (hG : p.f < #G)
    {P : R[X]} (hP : P.natDegree ≤ p.f) {v : R} (h : ∀ j ∈ G, P.eval (π.x j) = π.fill a B v 0 j) : P.eval a = v ∧ ∀ j, P.eval (π.x j) = π.fill a B v 0 j := by
  obtain ⟨T, d, e, f⟩ := (SeedEngine.Proof.fills _ _ π a ha B v 0).1
  obtain rfl := eq_of_points π G hP (hB ▸ d) hG fun j hj => (h j hj).trans (f j trivial).symm
  exact ⟨e, fun j => f j trivial⟩

end LargeRobust
