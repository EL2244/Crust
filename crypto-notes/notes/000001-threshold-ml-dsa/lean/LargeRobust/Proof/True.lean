import LargeRobust.Proof.Tied
import LargeTables.Proof.Signer.Ruled.Table

/-! # The true vault gives replies that agree with what has shown; parts (c) and (d) of the lemma on votes -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Plus KeyTest lookUp)
open LargeTables (Profile Listing Long Kit index statistic)
open LargeTables.Signer.Ruled (withHash look_mem lookUp_eq)
open OutsideTables (After Runs)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {key : Key} {u u' : Used W} {V V' : Vault W} {α : Type}

theorem passes_cell (K : Kit) (D : Long) : K.Passes (cell D).val ↔ K.Passes (index D) := by
  have e : ((cell D).val : ℤ) = index D % 128 := by
    have := Int.emod_nonneg (index D) (show (128 : ℤ) ≠ 0 by norm_num)
    simp only [cell, Fin.ofNat]; omega
  unfold Kit.Passes; rw [e]; omega
theorem tr_withTrace (one : W.tr W.one = 1) (y : W.F) (D : Long) : W.tr (withTrace y D) = D := by
  rw [withTrace, map_add, map_nsmul, one, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, add_sub_cancel]
/-- The verdict of a kit. -/
def judge (key : Key) (K : Kit) (μ : Vec 5 Fq) (c : Chal) (D : Long) : Option (Vec 5 Fq) := if K.Passes (index D) then some (μ + modq (scale c key.2.1)) else none
theorem judge_ne {K μ c D} : judge key K μ c D ≠ none ↔ K.Passes (index D) := by simp [judge]
attribute [local irreducible] index statistic MoulinTables.pickAt
variable (H key) in
structure Agrees (u : Used W) (V : Vault W) : Prop where
  (shifts : u.shifts = V.base.shifts) (coins : ∀ n t, u.coins n = some t → V.base.coins n = t)
  values : ∀ κ z, u.values κ = some z → V.value key z.1 κ z.2.1 = z.2.2.1
  verdicts : ∀ a z κ c D, u.verdicts a = some z → u.Live H key.pub a κ c D → z = judge key (V.base.kits κ) (V.base.masks a) c D
theorem Used.Live.made {k a κ c D} (t : u.Tidy (H := H) (k := k)) (l : u.Live H k a κ c D) : .attempt a ∈ u.made ∧ .kit κ ∈ u.made :=
  let ⟨_, _, _, _, _, _, e, _⟩ := l; t.values _ _ e
namespace Agrees
variable (t : u.Tidy (H := H) (k := key.pub)) (h : Agrees H key u V)
include t h
/-- The record grows, and the vault keeps what was made. -/
theorem next (t' : u'.Tidy (H := H) (k := key.pub)) (le : u.Le u') (shifts : u'.shifts = V'.base.shifts)
    (a : ∀ a, .attempt a ∈ u.made → V'.base.nonces a = V.base.nonces a ∧ V'.base.masks a = V.base.masks a)
    (b : ∀ κ, .kit κ ∈ u.made → V'.base.kits κ = V.base.kits κ ∧ V'.fill κ = V.fill κ) (c : ∀ n, .coin n ∈ u.made → V'.base.coins n = V.base.coins n)
    (coins : ∀ n x, u'.coins n = some x → u.coins n = some x ∨ V'.base.coins n = x) (values : ∀ κ z, u'.values κ = some z → u.values κ = some z ∨ V'.value key z.1 κ z.2.1 = z.2.2.1)
    (verdicts : ∀ a z, u'.verdicts a = some z → u.verdicts a = some z ∨ ∃ κ c D, u.Live H key.pub a κ c D ∧ z = judge key (V.base.kits κ) (V.base.masks a) c D) :
    Agrees H key u' V' := by
  refine ⟨shifts, fun n x e => (coins n x e).elim (fun z => (c n (t.coins n (by simp [z])).1).trans (h.coins n x z)) id, fun κ z e => (values κ z e).elim (fun w => ?_) id,
    fun x z κ c' D e l => ?_⟩
  · rw [← h.values κ z w, Vault.value, Vault.value, (a _ (t.values κ z w).1).1, (b _ (t.values κ z w).2).1, (b _ (t.values κ z w).2).2]
  · obtain ⟨κ', c'', D', l', rfl⟩ : ∃ κ c D, u.Live H key.pub x κ c D ∧ z = judge key (V.base.kits κ) (V.base.masks x) c D := (verdicts x z e).elim
      (fun w => let ⟨κ, c, D, l⟩ := t.verdicts x (by simp [w]); ⟨κ, c, D, l, h.verdicts x z κ c D w l⟩) id
    obtain ⟨rfl, rfl, rfl⟩ := t'.live_one l (l'.up le)
    rw [(a _ (l'.made t).1).2, (b _ (l'.made t).2).1]
theorem step {x : Ask W} (al : u.Allows Q H key.pub x) : ∀ r ∈ (Vault.answer key x V).support, ∃ u', u.Gives key.pub x r.1 u' ∧ Agrees H key u' r.2 := by
  have go {r u' V'} (g : u.Gives key.pub x r u') shifts a b c coins values verdicts : ∃ u', u.Gives key.pub x r u' ∧ Agrees H key u' V' :=
    ⟨u', g, h.next t (t.next al g) (g.le al) shifts a b c coins values verdicts⟩
  have new {X Y : Type} [DecidableEq X] {f : X → Option Y} {x y} {P : X → Y → Prop} (z : P x y) (x' y') (e : update f x (some y) x' = some y') : f x' = some y' ∨ P x' y' := by
    rw [update_apply] at e; split_ifs at e with w; exacts [.inr (by cases e; exact w ▸ z), .inl e]
  intro r hr
  cases x <;> simp only [Vault.answer, Vault.below, LargeTables.Vault.answer, bind, pure, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff, lookUp_eq] at hr
  case key => obtain ⟨_, rfl, rfl⟩ := hr; exact ⟨u, ⟨by dsimp only; split_ifs <;> simp, rfl⟩, h⟩
  case nonce a =>
    obtain ⟨_, ⟨x, -, μ, -, rfl⟩, rfl⟩ := hr
    have ne {b} (e : .attempt b ∈ u.made) : b ≠ a := by rintro rfl; exact al e
    exact go rfl h.shifts (fun b e => ⟨update_of_ne (ne e) .., update_of_ne (ne e) ..⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => .inl) (fun _ _ => .inl) fun _ _ => .inl
  case kit a =>
    obtain ⟨y, -, _, ⟨x, -, rfl⟩, rfl⟩ := hr
    have ne {b} (e : .kit b ∈ u.made) : b ≠ a := by rintro rfl; exact al e
    exact go rfl h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun b e => ⟨update_of_ne (ne e) .., update_of_ne (ne e) ..⟩) (fun _ _ => rfl) (fun _ _ => .inl) (fun _ _ => .inl) fun _ _ => .inl
  case coin a =>
    obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hr
    exact go rfl h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun b e => update_of_ne (by rintro rfl; exact al e) ..) (fun _ _ => .inl) (fun _ _ => .inl)
      fun _ _ => .inl
  case commit =>
    obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hr
    exact go rfl h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => .inl) (fun _ _ => .inl) fun _ _ => .inl
  case plus κ l i =>
    obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := hr
    refine go ⟨fun y' e => ?_, rfl⟩ (by rw [← h.shifts]) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => .inl) (fun _ _ => .inl) fun _ _ => .inl
    exact look_mem hy y' (h.shifts ▸ e)
  case complete l =>
    obtain ⟨_, rfl, rfl⟩ := hr
    exact go ⟨h.coins _, rfl⟩ h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (new (P := fun n x => V.base.coins n = x) rfl) (fun _ _ => .inl)
      fun _ _ => .inl
  case toss n =>
    subst hr
    exact go ⟨h.coins _, rfl⟩ h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (new (P := fun n x => V.base.coins n = x) rfl) (fun _ _ => .inl)
      fun _ _ => .inl
  case number a κ c d =>
    subst hr
    refine go ⟨fun z e => by rw [← h.values κ z e, (al.2.2.1 z e).1, (al.2.2.1 z e).2], rfl⟩ h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)
      (fun _ _ => .inl) (new (P := fun κ (z : Name × Chal × W.F × Bool) => V.value key z.1 κ z.2.1 = z.2.2.1) ?_) fun _ _ => .inl
    rcases e : u.values κ with _ | z; exacts [rfl, h.values κ z e]
  case verdict a κ c D =>
    obtain ⟨_, rfl, rfl⟩ := hr
    exact go ⟨fun z e => (h.verdicts a z κ c D e al).symm, rfl⟩ h.shifts (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => .inl)
      (fun _ _ => .inl) (new (P := fun a z => ∃ κ c D, u.Live H key.pub a κ c D ∧ z = judge key (V.base.kits κ) (V.base.masks a) c D) ⟨κ, c, D, al, rfl⟩)
  case bit a κ c D =>
    subst hr
    exact go ⟨judge key (V.base.kits κ) (V.base.masks a) c D, fun z e => (h.verdicts a z κ c D e al).symm, by simp [judge, Vault.Bit, passes_cell], rfl⟩ h.shifts
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => .inl) (fun _ _ => .inl)
      (new (P := fun a z => ∃ κ c D, u.Live H key.pub a κ c D ∧ z = judge key (V.base.kits κ) (V.base.masks a) c D) ⟨κ, c, D, al, rfl⟩)
  case response => subst hr; exact ⟨u, rfl, h⟩
  case onP j a κ c G P =>
    subst hr; obtain ⟨y, d, e⟩ := al
    exact ⟨u, ⟨fun z e' => by cases e.symm.trans e'; rw [h.values κ _ e], rfl⟩, h⟩
  case onB j a κ D G R =>
    subst hr; obtain ⟨⟨c, l⟩, -⟩ := al
    exact ⟨u, ⟨fun z e => by rw [h.verdicts a z κ c D e l]; simp [judge, Vault.Bit, passes_cell], rfl⟩, h⟩
end Agrees
theorem Agrees.first : Agrees H key ({} : Used W) {} := ⟨rfl, nofun, nofun, nofun⟩
theorem true_run {Φ : α → Used W → Prop} {c : Code W α} (h : Runs (ruled W Q H key.pub) Φ c u) (t : u.Tidy (H := H) (k := key.pub)) (a : Agrees H key u V) :
    ∀ r ∈ (lawWith (withHash H (Vault.answer key)) c V).support, ∃ u', Φ r.1 u' ∧ Agrees H key u' r.2 := by
  induction c generalizing u V with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨u, h, a⟩
  | draw q k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (h y) t a r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact ih _ h t a r hr
    · obtain ⟨u', g, a'⟩ := a.step t h.1 y hy
      exact ih _ (h.2 _ _ g) (t.next h.1 g) a' r hr
theorem keeper_fixed (key : Key) : (fun x s => fixed (V := fun _ => Out) H (keeper (W := W) key x s)) = withHash H (Vault.answer key) := by
  funext x s; rcases x with x | x
  · rfl
  · exact fixed_sample H _
theorem true_end (ok : Bounded W C C') (A : Adversary W α) : ∀ e ∈ (fixed H ((around C C' Q A).serve (keeper key) {})).support,
    ∃ u, (e.1.2.Sound C ∧ Tied C' H key.pub e.1.2 u) ∧ Agrees H key u e.2 := by
  rw [MoulinCores.Hash.fixed_served, keeper_fixed]
  exact true_run (around_ruled ok A) .first .first
theorem trueBurn : TrueBurn := fun _ _ _ _ _ _ A H key ok e he v q w => by
  obtain ⟨u, ⟨hs, h⟩, a⟩ := true_end ok A e he
  obtain ⟨r, y, c, P, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, -⟩ := h.true_burn hs ok q w
  have := a.values _ _ x₇
  exact ⟨⟨r, x₁, x₂⟩, ((hs.records _ r x₁).numbered _ x₃).2.1, x₄.trans (congrArg some (a.coins _ _ (h.records _ r x₁).coin).symm), c, x₅, P, x₆,
    x₈.trans this.symm, fun j => (x₉ j).trans (by rw [this])⟩
theorem Agrees.passes (a : Agrees H key u V) {x κ c D z} (l : u.Live H key.pub x κ c D) (e : u.verdicts x = some (some z)) : V.Bit κ (W.tr (V.value key x κ c)) := by
  have j := a.verdicts _ _ _ _ _ e l
  obtain ⟨_, _, y, _, -, -, e₂, e₃, -⟩ := l
  have v : V.value key x κ c = y := a.values _ _ e₂
  rw [v, Vault.Bit, passes_cell, ← e₃]
  exact judge_ne.1 (j ▸ Option.some_ne_none z)
theorem onlyPasses : OnlyPasses := fun _ _ _ _ _ _ A H key ok e he v m => by
  obtain ⟨u, ⟨hs, h⟩, a⟩ := true_end ok A e he
  obtain ⟨r, y, c, z, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h.only_passes hs ok (hs.released v m)
  exact ⟨⟨r, x₁, x₂⟩, ((hs.records _ r x₁).numbered _ x₃).2.1, x₄.trans (congrArg some (a.coins _ _ (h.records _ r x₁).coin).symm), c, x₅, a.passes x₆ x₇⟩

end LargeRobust
