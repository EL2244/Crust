import Ogive.Proof.Three.KeysLaw
/-! # What the table of seals, covers and common masks holds, and the keys of one Release -/
noncomputable section
namespace Ogive.Three.Proof.KeysStep
open Classical Finset Function Common Common.Hop Three.Front CoreTie BareStep HalvesStep
variable {Γ : Setting}

/-- Each cell that was read belongs to a Release on its label, and the keys that were sent are the parties' values on each table over T. -/
structure Covered (g : Table Γ) (A : Mat) (β : Books Γ) (e : Extra Γ) (w : Written Γ) (T : Tab (Cell.Ans (Γ := Γ))) : Prop where
  pure : Pure' Loud T
  seals : ∀ a b lb, (T (sealCell a b lb)).isSome → ∃ d c, e.lbs (b, d) = some c ∧ c.2.2 = lb
  covers : ∀ pid G lb, (T (.str pid G (.cover lb))).isSome → ∃ j d c, e.lbs (j, d) = some c ∧ c.2.2 = lb
  masks : ∀ S pid lb, (T (.bld S pid lb)).isSome → ∃ j d c, e.lbs (j, d) = some c ∧ c.2.2 = lb ∧ (β.sealed (j, d)).isSome
  keys : ∀ d l q y c g', β.lists (l.more.S q, d) = some l → β.gave (l.more.S q, d) = some y → e.lbs (l.more.S q, d) = some c → Over Loud g T g' →
    y.keys = Hop.eval g' (low .late A w (covered l.pid l.more.S q c.2.2))
variable {g g' : Table Γ} {A : Mat} {β β' : Books Γ} {e e' : Extra Γ} {w w' : Written Γ} {T T' : Tab (Cell.Ans (Γ := Γ))}
theorem covered_kept (k : Kept β w w') {pid S q lb} : Hop.eval g (low .late A w' (covered pid S q lb)) = Hop.eval g (low .late A w (covered pid S q lb)) := by
  rw [eval_low, eval_low, (settled_covered (β := β)).seen_eq .late A g k]
theorem Covered.frame (f : Frame β e β' e') (k : Kept β w w') (h : Covered g A β e w T) : Covered g A β' e' w' T := by
  refine ⟨h.pure, by rw [f.lbs]; exact h.seals, by rw [f.lbs]; exact h.covers, by rw [f.lbs, f.sealed]; exact h.masks, fun d l q y c g' h₁ h₂ h₃ o => ?_⟩
  rw [f.gave] at h₂; rw [f.lbs] at h₃
  rw [(f.same _ d (by rw [h₂]; rfl)).1] at h₁
  rw [covered_kept k]; exact h.keys d l q y c g' h₁ h₂ h₃ o
theorem eval_keys {pid} {S : Seats Γ} {p l lb} (h : l ≠ p) :
    Hop.eval g (low .late A w (covered pid S p lb)) l = (g (sealCell (S l) (S p) lb) : Key) + Hop.eval g (cover A w pid S (l + 1) lb) := by
  simp only [low_covered, eval_each, if_neg h, keyCode, eval_bind, eval_map, eval_cell]
theorem eval_sealOf {S : Seats Γ} {l lb} :
    Hop.eval g (low .late A w (sealOf S l lb)) = (g (sealCell (S l) (S (l + 1)) lb) : Key) + g (sealCell (S l) (S (l + 2)) lb) := by
  simp only [low_sealOf, eval_bind, eval_map, eval_cell]
theorem three_places {l p q : Fin 3} (a : p ≠ l) (b : q ≠ l) (c : p ≠ q) : l + 1 = p ∧ l + 2 = q ∨ l + 1 = q ∧ l + 2 = p := by revert l p q; decide
theorem two_keys (a : Key) : a + a = 0 := funext fun _ => CharTwo.add_self_eq_zero _
variable {i : Γ.Party} {d pb : Hash} {key l} {P : Pool Γ} {x pk} {c : Told Γ × ℕ × Hash} {v : Way}
theorem keys_of (k : Calls v β e i d key l P x pk pb c) (h : Covered g A β e w T) (m : v.named = false) (last : LastOn e d P c.2.2) {q} (ne : q ≠ P.p)
    (hq : P.S q ≠ Γ.u) : ∃ y, β.gave (P.S q, d) = some y ∧ ∀ g', Over Loud g T g' → y.keys = Hop.eval g' (low .late A w (covered l.pid P.S q c.2.2)) := by
  obtain ⟨h₁, h₂, -, -, y, hy⟩ := k.last m last ne hq
  exact ⟨y, hy, fun g' o => by simpa only [k.set] using h.keys d l q y c g' (by rwa [k.set]) (by rwa [k.set]) (by rwa [k.set]) o⟩
/-- The keys as a function of uniform ones. -/
def shaped (g : Table Γ) (A : Mat) (w : Written Γ) (β : Books Γ) (e : Extra Γ) (P : Pool Γ) (d lb : Hash) (q : Fin 3) (κ : Key) : Key :=
  if q = P.p then 0 else if P.S q = Γ.u ∧ LastOn e d P lb then Hop.eval g (low .late A w (sealOf P.S q lb)) + β.keysFor P.S d q else κ
theorem key_law (k : Calls v β e i d key l P x pk pb c) (h : Covered g A β e w T) (m : v.named = false) (q : Fin 3) :
    anew (Cell.law true) (Unread Loud T) (fillOf g T) (if q = P.p then pure 0 else keyCode A w l.pid P.S P.p c.2.2 q) =
      (unif Key).map (shaped g A w β e P d c.2.2 q) := by
  have inj := seated_inj k.seated
  have me : P.S P.p ≠ Γ.u := k.own ▸ k.honest
  by_cases qp : q = P.p
  · rw [if_pos qp, show shaped g A w β e P d c.2.2 q = const _ 0 from funext fun _ => if_pos qp, PMF.map_const]; rfl
  rw [if_neg qp]
  by_cases hu : P.S q = Γ.u
  swap
  · rw [show shaped g A w β e P d c.2.2 q = id from funext fun _ => (if_neg qp).trans (if_neg fun a => hu a.1), PMF.map_id]
    refine anew_seal ⟨⟨hu, me⟩, Option.not_isSome_iff_eq_none.1 fun s => ?_⟩
    obtain ⟨d', c', a, b⟩ := h.seals _ _ _ s
    obtain ⟨-, -, -, -, -, -, q', ne, e', -⟩ := k.other m a b
    exact ne (inj e')
  have hid : Hidden P.S (q + 1) := (hidden_at k.seated hu _).2 rfl
  have ns : ¬ Loud (sealCell (P.S q) (P.S P.p) c.2.2) := fun a => a.1 hu
  by_cases last : LastOn e d P c.2.2
  swap
  · rw [show shaped g A w β e P d c.2.2 q = id from funext fun _ => (if_neg qp).trans (if_neg fun a => last a.2), PMF.map_id]
    refine anew_cover (fun a => ns a.1) hid ⟨trivial, Option.not_isSome_iff_eq_none.1 fun s => last fun q' a b => ?_⟩
    obtain ⟨j, d', c', h₁, h₂⟩ := h.covers _ _ _ s
    obtain ⟨rfl, rfl, -, -, -, -, q₀, ne, rfl, hj⟩ := k.other m h₁ h₂
    have : q' = q₀ := by
      have a₁ : q' ≠ q := fun e => b (e ▸ hu)
      have a₂ : q₀ ≠ q := fun e => hj (e ▸ hu)
      revert a a₁ a₂ ne qp; generalize P.p = p; clear * -; revert q' q q₀ p; decide
    rw [this, h₁]; rfl
  obtain ⟨o, oq, op⟩ : ∃ o : Fin 3, o ≠ q ∧ o ≠ P.p := by revert qp; generalize P.p = p; clear * -; revert q p; decide
  have ho : P.S o ≠ Γ.u := fun e => oq (inj (e.trans hu.symm))
  obtain ⟨y, hy, val⟩ := keys_of k h m last op ho
  have val' (g') (ov : Over Loud g T g') : y.keys q = (g (sealCell (P.S q) (P.S o) c.2.2) : Key) + g' (coverCell l.pid P.S (q + 1) c.2.2) := by
    rw [val g' ov, eval_keys oq.symm, cover_hidden hid, eval_cell, ov.2 (sealCell (P.S q) (P.S o) c.2.2) fun a => a.1 hu]
  have ov := over_fill (g := g) h.pure
  have read : ¬ Unread Loud T (coverCell l.pid P.S (q + 1) c.2.2) := fun un => by
    have := val' (update (fillOf g T) (coverCell l.pid P.S (q + 1) c.2.2) ((fillOf g T (coverCell l.pid P.S (q + 1) c.2.2) : Key) + 1))
      ⟨fun z a hz => by rw [update_of_ne fun e => by subst e; rw [un.2] at hz; cases hz]; exact ov.1 z a hz,
        fun z n => by rw [update_of_ne fun e => n (by subst e; trivial)]; exact ov.2 z n⟩
    rw [update_self, val' _ ov, add_right_inj, left_eq_add] at this
    exact one_ne_zero (α := ZMod 2) (congrFun this 0)
  have kf : β.keysFor P.S d q = y.keys q := by
    have : univ.filter (fun q' => q' ≠ q ∧ P.S q' ≠ Γ.u) = {P.p, o} := by
      ext q'; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← hu, inj.ne_iff, and_self]
      revert qp oq op; generalize P.p = p; clear * -; revert q q' o p; decide
    rw [Books.keysFor, this, sum_pair op.symm, k.own, k.new, hy]; exact zero_add _
  rw [show shaped g A w β e P d c.2.2 q = const _ _ from funext fun _ => (if_neg qp).trans (if_pos ⟨hu, last⟩), PMF.map_const, kf, val' _ ov, eval_sealOf]
  simp only [keyCode, cover_hidden hid, anew_bind, anew_map, cell, anew_call, if_neg read, if_neg fun a : Unread Loud T _ => ns a.1, PMF.pure_bind, PMF.pure_map,
    ov.2 _ ns]
  refine congrArg _ ?_
  rcases three_places (Ne.symm qp) oq op.symm with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · rw [add_assoc, ← add_assoc (g (sealCell (P.S q) (P.S o) c.2.2) : Key), two_keys, zero_add]
  · rw [add_comm (g (sealCell (P.S q) (P.S o) c.2.2) : Key), add_assoc, ← add_assoc (g (sealCell (P.S q) (P.S o) c.2.2) : Key), two_keys, zero_add]
/-- **The keys of a Release,** along the paths on the lazy table. -/
theorem keys_le (k : Calls v β e i d key l P x pk pb c) (h : Covered g A β e w T) (m : v.named = false) :
    Le (lazyT (Cell.law true) ((low .late A w (covered l.pid P.S P.p c.2.2)).via (fixOff Loud g)) T) (unif (Fin 3 → Key)) fun r κ =>
      (r.1 = fun q => shaped g A w β e P d c.2.2 q (κ q)) ∧ Grown Loud (ForKeys P.S P.p c.2.2) T r.2 ∧
        ∀ g', Over Loud g r.2 g' → Hop.eval g' (low .late A w (covered l.pid P.S P.p c.2.2)) = r.1 := by
  obtain ⟨U, o⟩ := once_keys (A := A) (w := w) (pid := l.pid) (lb := c.2.2) (p := P.p) (sp := Unread Loud T) (g := fillOf g T) k.seated fun _ a => a.1
  have := le_anew (ν := Cell.law true) h.pure only_keys o
  rw [anew_keys _ (key_law k h m)] at this
  exact le_unmap this
end Ogive.Three.Proof.KeysStep
