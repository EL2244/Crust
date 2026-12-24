import Glaze.Finer.Game.Proof.Generated.WireSealsChannelsTie
-- A copy of `Glaze.Game.Proof.Generated.WireSealsChannelsReads` for cells of 11 bits and more signers.
/-! # Reads of the tables, side by side -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Join
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {z : Stock π R₀}
  {d d' : Desk π test} {t t' : Tabs Γ} {M : Name Γ → Option Part}

theorem up_self {ι : Type} {β : ι → Type} {_ : DecidableEq ι} (a : ι) (v : β a) (f : ∀ a, β a) : update f a v a = v := update_self ..
theorem up_ne {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {a a' : ι} (h : a ≠ a') (v : β a') (f : ∀ a, β a) : update f a' v a = f a := update_of_ne h ..
theorem Keyed.grow {T : Tab (Ora₆.Ans (ρ := Γ.ρ))} {y a v i l κ} (n : T y = none) (h : Keyed C z d T v i l κ) : Keyed C z d (update T y (some a)) v i l κ := by
  obtain ⟨p, q, w, x, e⟩ := h
  refine ⟨p, q, w, x, ?_⟩
  unfold keyOf at e ⊢
  rw [up_ne (by rintro rfl; rw [n] at e; cases e)]; exact e
theorem Keyed.mask {T : Tab (Ora₆.Ans (ρ := Γ.ρ))} {κ' v' a b r v i l κ} : Keyed C z d (update T (.mask κ' v' a b) r) v i l κ ↔ Keyed C z d T v i l κ := by
  have this (x s) : keyOf C z (update T (.mask κ' v' a b) r) x s = keyOf C z T x s := up_ne (fun h => by cases h) ..
  simp only [Keyed, this]
/-- A point that is no mask under the key of a mixed pair. -/
def Loose (z : Stock π R₀) (C : Finset (Party Γ.ρ)) (d : Desk π test) (t : Tabs Γ) (y : Ora₆ Γ.ρ) : Prop :=
  ∀ κ v, ∀ i ∉ C, ∀ l ∈ C, y = .mask κ v (min i l) (max i l) →
    (∃ κ' ≠ κ, Keyed C z d t.six v i l κ') ∨ owner d v i = none ∧ (i, (v i).digest) ∈ d.seen
theorem Tie.read (h : Tie C z d t M t') {y} (hy : Loose z C d t y) :
    Le (fun r r' => r.1 = r'.1 ∧ Tie C z d r.2 M r'.2 ∧ r.2.six y = some r.1) (t.read y) (t'.read y) := by
  have e : t'.six y = t.six y := h.six y fun κ v i l k q => by
    rcases hy κ v i k.1 l k.2.1 q with ⟨κ', a, b⟩ | ⟨a, -⟩
    · exact a (b.inj k)
    · obtain ⟨-, -, _, b, -⟩ := k; rw [a] at b; cases b
  unfold Tabs.read
  rcases n : t.six y with _ | a
  · rw [ro_none _ n, ro_none _ (e.trans n), PMF.map_comp, PMF.map_comp]
    refine Le.maps _ fun a => ⟨rfl, ⟨h.five, fun y' q => ?_, fun κ v i l k => ?_, fun v i p l q k => ?_, h.masks, h.pads, h.dealt, h.seen⟩, by dsimp only [comp]; rw [up_self]⟩
    · dsimp only [comp]; by_cases c : y' = y
      · subst c; rw [up_self, up_self]
      · rw [up_ne c, up_ne c]; exact h.six y' fun κ v i l k => q κ v i l (k.grow n)
    · dsimp only [comp] at k ⊢
      by_cases c : y = .mask κ v (min i l) (max i l)
      · subst c; rw [Keyed.mask] at k
        rcases hy κ v i k.1 l k.2.1 rfl with ⟨κ', a, b⟩ | ⟨a, -⟩
        · exact absurd (b.inj k) a
        · obtain ⟨-, -, _, b, -⟩ := k; rw [a] at b; cases b
      rw [up_ne (Ne.symm c)]
      by_cases o : ∃ κ', Keyed C z d t.six v i l κ'
      · obtain ⟨κ', o⟩ := o; rw [k.inj (o.grow n)]; exact h.bound _ _ _ _ o
      · have := h.unread v i k.1 l k.2.1 (not_exists.1 o)
        rw [this.1]; by_contra x
        obtain ⟨-, -, _, b, -⟩ := k; rw [(this.2 κ x).1] at b; cases b
    · have := h.unread v i p l q fun κ x => k κ (x.grow n)
      refine ⟨this.1, fun κ x => ?_⟩
      dsimp only [comp] at x; by_cases c : y = .mask κ v (min i l) (max i l)
      · exact (hy κ v i p l q c).resolve_left fun ⟨κ', _, b⟩ => k κ' (b.grow n)
      · rw [up_ne (Ne.symm c)] at x; exact this.2 κ x
  · rw [ro_some _ n, ro_some _ (e.trans n), PMF.pure_map, PMF.pure_map]; exact Le.pures ⟨rfl, h, n⟩
abbrev H (C : Finset (Party Γ.ρ)) (z : Stock π R₀) := low C 4 z
theorem sim_ask {x y : Chan Γ} {P : x.Ans × Tabs Γ → y.Ans × Tabs Γ → Prop} (h : Le P (H C z x t) (H C z y t')) : Sim (H C z) (ask x) (ask y) t t' P :=
  Sim.call h
theorem Tie.pub (h : Tie C z d t M t') {y} (hy : Loose z C d t y) :
    Sim (H C z) (ask (.pub y)) (ask (.pub y)) t t' fun r r' => r.1 = r'.1 ∧ Tie C z d r.2 M r'.2 :=
  sim_ask ((h.read hy).mono fun _ _ _ x => ⟨x.1, x.2.1⟩)
theorem Tie.hash (h : Tie C z d t M t') (y) : Sim (H C z) (ask (.hash y)) (ask (.hash y)) t t' fun r r' => r.1 = r'.1 ∧ Tie C z d r.2 M r'.2 :=
  sim_ask (by
    simp only [low, h.five]; exact Le.maps _ fun _ => ⟨rfl, rfl, h.six, h.bound, h.unread, h.masks, h.pads, h.dealt, h.seen⟩)
theorem Tie.mixed (h : Tie C z d t M t') (v) {i l} (p : i ∉ C) (q : l ∈ C) : Sim (H C z) (d.mixed v i l) (d.mixed v i l) t t' fun r r' =>
    r.1 = r'.1 ∧ Tie C z d r.2 M r'.2 ∧ (∀ κ ∈ r.1, Keyed C z d r.2.six v i l κ) ∧ (r.1 = none → owner d v i = none) := by
  show Sim _ ((owner d v i).elim _ _) ((owner d v i).elim _ _) _ _ _
  rcases o : owner d v i with _ | y
  · exact Sim.pure ⟨rfl, h, fun _ e => (by cases e), fun _ => rfl⟩
  · have c : ¬ ((named v i l).2.1 ∉ C ∧ (named v i l).2.2 ∉ C) := fun c => (mixed_mem (i := i) q).elim c.1 c.2
    refine Sim.map (sim_ask ?_) fun r r' (x : r.1 = r'.1 ∧ Tie C z d r.2 M r'.2 ∧ keyOf C z r.2.six (named v i l) (y.2 l) = some r.1) =>
      ⟨congrArg some x.1, x.2.1, fun κ e => (by cases e; exact ⟨p, q, y, o, x.2.2⟩), fun e => by cases e⟩
    simp only [low, if_neg c, Tabs.keyAt, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, or_self, false_and, if_false]
    exact h.read (y := point C z (named v i l) (y.2 l)) fun _ _ _ _ _ _ e => by cases e
theorem Tie.padded (h : Tie C z d t M t') (v) {i} (p : i ∉ C) (P) :
    Sim (H C z) (d.pads C v i P) (d.pads C v i P) t t' fun r r' => r.1 = r'.1 ∧ Tie C z d r.2 M r'.2 := by
  refine Sim.map (Sim.each (I := fun t t' => Tie C z d t M t') (fun k t t' h => ?_) h) fun r r' x => ⟨by rw [x.1], x.2⟩
  dsimp only; split_ifs with c
  · exact (h.mixed v p c.1).bind fun r r' x => x.1 ▸ x.2.1.pub fun _ _ _ _ _ _ e => by cases e
  · exact Sim.pure ⟨rfl, h⟩

/-! ## Masks -/
/-- The state of the second run. -/
def swap (d : Desk π test) (M : Name Γ → Option Part) (o : Prop) : Desk π test := { d.setBoard { d.board with masks := M } with odd := o }
def Bad (d : Desk π test) : Prop := d.clash ∨ d.odd
def Rel (C : Finset (Party Γ.ρ)) (z : Stock π R₀) (d : Desk π test) (t : Tabs Γ) (d' : Desk π test) (t' : Tabs Γ) : Prop :=
  ∃ M o, d' = swap d M o ∧ Tie C z d t M t'
theorem law_mask (c l v o) : lawWith (H C z) ((swap d M o).ideal C (some c) (.mask v l)) t' = (M (named v c l)).elim
    ((Common.unif Part).map fun a => ((a, swap d (@update _ _ (fun a b => propDecidable (a = b)) M (named v c l) (some a)) o), t')) fun a => pure ((a, swap d M o), t') := by
  show lawWith _ (_ <$> _ <$> cell M (named v c l) _) _ = _
  unfold cell
  cases M (named v c l) with
  | none => exact ext_mean fun φ => by simp only [Option.elim_none, mean_lawWith_map, mean_lawWith_sample, mean_map]; rfl
  | some a => rfl
theorem Tie.boundMask (h : Tie C z d t M t') {κ v i l c l' o} (k : Keyed C z d t.six v i l κ) (e : named v c l' = named v i l) :
    Sim (H C z) (ask (.pub (.mask κ v (min i l) (max i l)))) ((swap d M o).ideal C (some c) (.mask v l')) t t' fun r r' => r.1 = r'.1.1 ∧ Rel C z d r.2 r'.1.2 r'.2 := by
  rw [Sim, law_mask, e, ask, lawWith_call]
  have b := h.bound _ _ _ _ k
  simp only [low, Tabs.read]
  rcases m : M (named v i l) with _ | a <;> rw [m] at b
  · rw [ro_none _ b, PMF.map_comp]
    have same {κ' v' i' l'} (k' : Keyed C z d t.six v' i' l' κ') (x : named v' i' l' = named v i l) : κ' = κ ∧ v' = v ∧ i' = i ∧ l' = l := by
      simp only [named, Prod.mk.injEq] at x
      obtain ⟨rfl, rfl⟩ := mixed_inj k'.1 k.1 k'.2.1 k.2.1 x.2.1 x.2.2
      obtain rfl := x.1; exact ⟨k'.inj k, rfl, rfl, rfl⟩
    refine Le.maps _ fun a => ⟨rfl, _, o, rfl, h.five, fun y q => ?_, fun κ' v' i' l' k' => ?_, fun v' i' p l' q k' => ?_, fun x p q => ?_, h.pads, h.dealt, h.seen⟩ <;>
      dsimp only [comp] at *
    · simp only [Keyed.mask] at q; rw [up_ne (q _ _ _ _ k)]; exact h.six y q
    · rw [Keyed.mask] at k'
      by_cases x : named v' i' l' = named v i l
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := same k' x; rw [up_self, up_self]
      · rw [up_ne x, up_ne fun y => x (by injection y with _ a b c; simp [named, a, b, c])]; exact h.bound _ _ _ _ k'
    · simp only [Keyed.mask] at k'
      have x : named v' i' l' ≠ named v i l := fun x => by
        simp only [named, Prod.mk.injEq] at x
        obtain ⟨rfl, rfl⟩ := mixed_inj p k.1 q k.2.1 x.2.1 x.2.2
        obtain rfl := x.1; exact k' κ k
      rw [up_ne x]
      refine ⟨(h.unread v' i' p l' q k').1, fun κ' y => (h.unread v' i' p l' q k').2 κ' ?_⟩
      rwa [up_ne fun y => x (by injection y with _ a b c; simp [named, a, b, c])] at y
    · rw [up_ne (by rintro rfl; exact (mixed_mem (i := i) k.2.1).elim p q)]; exact h.masks x p q
  · rw [ro_some _ b, PMF.pure_map]; exact Le.pures ⟨rfl, M, o, rfl, h⟩
/-- A cell that lies apart. -/
theorem low_hid {x : Name Γ} (p : x.2.1 ∉ C) (q : x.2.2 ∉ C) (hid : Hidden C z x) (j) (t : Tabs Γ) : ∃ N, H C z (.hid x j) t =
    (ro (fun y : Name Γ × Use Γ => y.2.law) (x, j) t.apart).map fun r => (r.1, { t with apart := r.2, names := N }) := by
  simp only [low, p, q, or_self, if_false, hid, true_and, Nat.reduceLeDiff, true_or, if_true]
  split_ifs; exacts [⟨t.names, rfl⟩, ⟨_, rfl⟩]
theorem Tie.apartMask (h : Tie C z d t M t') {v i l o} (p : i ∉ C) (q : l ∉ C) (hid : Hidden C z (named v i l)) :
    Sim (H C z) (ask (.hid (named v i l) none)) ((swap d M o).ideal C (some i) (.mask v l)) t t' fun r r' => r.1 = r'.1.1 ∧ Rel C z d r.2 r'.1.2 r'.2 := by
  obtain ⟨a₁, a₂⟩ := honest_min p q
  obtain ⟨N, e⟩ := low_hid a₁ a₂ hid none t
  rw [Sim, law_mask, ask, lawWith_call, e]
  have b := h.masks (named v i l) a₁ a₂
  rcases m : M (named v i l) with _ | a <;> rw [m] at b
  · rw [ro_none _ b, PMF.map_comp]
    have ne {v' i' l'} (c : l' ∈ C) : named v' i' l' ≠ named v i l := fun x => by
      simp only [named, Prod.mk.injEq] at x; exact (mixed_mem (i := i') c).elim (x.2.1 ▸ a₁) (x.2.2 ▸ a₂)
    refine Le.maps _ fun a => ⟨rfl, _, o, rfl, h.five, h.six, fun κ' v' i' l' k' => ?_, fun v' i' p l' q k' => ?_, fun x p q => ?_, fun v U j l => ?_,
      fun v U l σ => ?_, h.seen⟩ <;> dsimp only [comp] at *
    · rw [up_ne (ne k'.2.1)]; exact h.bound _ _ _ _ k'
    · rw [up_ne (ne q)]; exact h.unread v' i' p l' q k'
    · by_cases c : x = named v i l
      · subst c; rw [up_self, up_self]
      · rw [up_ne c, up_ne fun y => c (congrArg Prod.fst y)]; exact h.masks x p q
    · rw [up_ne (by simp)]; exact h.pads v U j l
    · simp only [up_ne (show ((named _ _ _, some U) : Name Γ × Use Γ) ≠ (_, none) by simp)]; exact h.dealt v U l σ
  · rw [ro_some _ b, PMF.pure_map]; exact Le.pures ⟨rfl, M, o, rfl, h.tables rfl rfl rfl⟩

/-! ## Pads of honest pairs -/
section Loops
variable {n : ℕ} {c : Fin n → Prop} {dc : DecidablePred c} {x : Fin n → Name Γ} {U : Fin n → PieceSet Γ.ρ} {s w : Fin n → B32}
/-- Fresh pads seal to uniform values. -/
theorem seal_loop (ok : ∀ k, c k → (x k).2.1 ∉ C ∧ (x k).2.2 ∉ C ∧ Hidden C z (x k) ∧ t.apart (x k, some (U k)) = none)
    (inj : ∀ k k', c k → c k' → (x k, U k) = (x k', U k') → k = k') :
    Sim (H C z) (each n fun k => if c k then (s k + ·) <$> ask (.hid (x k) (some (U k))) else pure (w k))
      (each n fun k => if c k then sample (Common.unif B32) else pure (w k)) t t' fun r r' => r.1 = r'.1 ∧ r'.2 = t' ∧ r.2.five = t.five ∧ r.2.six = t.six ∧
        (∀ k, c k → r.2.apart (x k, some (U k)) = some (r.1 k - s k)) ∧ ∀ y, (∀ k, c k → y ≠ (x k, some (U k))) → r.2.apart y = t.apart y := by
  induction n generalizing t with
  | zero => exact Sim.pure ⟨rfl, rfl, rfl, rfl, fun k => k.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have first : Sim (H C z) (if c 0 then (s 0 + ·) <$> ask (.hid (x 0) (some (U 0))) else pure (w 0)) (if c 0 then sample (Common.unif B32) else pure (w 0)) t t'
        fun r r' => r.1 = r'.1 ∧ r'.2 = t' ∧ r.2.five = t.five ∧ r.2.six = t.six ∧ (c 0 → r.2.apart (x 0, some (U 0)) = some (r.1 - s 0)) ∧
          ∀ y, (c 0 → y ≠ (x 0, some (U 0))) → r.2.apart y = t.apart y := by
      split_ifs with a
      · obtain ⟨p, q, hid, b⟩ := ok 0 a
        obtain ⟨N, e⟩ := low_hid p q hid (some (U 0)) t
        intro φ ψ le
        rw [mean_lawWith_map, ask, lawWith_call, e, ro_none _ b, mean_map, mean_map, mean_lawWith_sample,
          ← unif_map_equiv (Equiv.addLeft (s 0)), mean_map]
        exact mean_mono _ fun r _ => le _ _ ⟨rfl, rfl, rfl, rfl, fun _ => by simp, fun y h => by dsimp only; rw [up_ne (h a)]⟩
      · exact Sim.pure ⟨rfl, rfl, rfl, rfl, fun h => absurd h a, fun _ _ => rfl⟩
    have ne {k : Fin n} (a : c k.succ) (b : c 0) : ((x k.succ, some (U k.succ)) : Name Γ × Use Γ) ≠ (x 0, some (U 0)) := fun e =>
      Fin.succ_ne_zero k (inj _ _ a b (by simpa using e))
    refine first.bind fun r r' ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ => ?_
    rw [a₂]
    refine (ih (c := fun k => c k.succ) (t := r.2) (fun k a => ?_) fun k k' a b e => Fin.succ_inj.1 (inj _ _ a b e)).bind
      fun u u' ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ => Sim.pure ⟨by rw [a₁, b₁], b₂, b₃.trans a₃, b₄.trans a₄, fun k => ?_, fun y h => ?_⟩
    · rw [a₆ _ (ne a)]; exact ok _ a
    · refine Fin.cases (fun a => ?_) (fun k a => b₅ k a) k
      exact (b₆ _ fun k b => (ne b a).symm).trans (a₅ a)
    · exact (b₆ y fun k => h k.succ).trans (a₆ y (h 0))
/-- Pads that were drawn are read again. -/
theorem open_loop (ok : ∀ k, c k → (x k).2.1 ∉ C ∧ (x k).2.2 ∉ C ∧ Hidden C z (x k) ∧ t.apart (x k, some (U k)) = some (s k)) :
    ∀ r ∈ (lawWith (H C z) (each n fun k => if c k then ask (.hid (x k) (some (U k))) else pure 0) t).support,
      (∀ k, c k → r.1 k = s k) ∧ r.2.five = t.five ∧ r.2.six = t.six ∧ r.2.apart = t.apart := by
  induction n generalizing t with
  | zero => intro r h; rw [each_zero, mem_lawWith_pure] at h; subst h; exact ⟨fun k => k.elim0, rfl, rfl, rfl⟩
  | succ n ih =>
    intro r h
    simp only [each_succ, mem_lawWith_seq, mem_lawWith_pure] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have : (c 0 → a.1 = s 0) ∧ a.2.five = t.five ∧ a.2.six = t.six ∧ a.2.apart = t.apart := by
      split_ifs at ha with e
      · obtain ⟨p, q, hid, f⟩ := ok 0 e
        obtain ⟨N, g⟩ := low_hid p q hid (some (U 0)) t
        rw [ask, lawWith_call, g, ro_some _ f, PMF.pure_map, PMF.mem_support_pure_iff] at ha
        subst ha; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
      · rw [mem_lawWith_pure] at ha; subst ha; exact ⟨fun h => absurd h e, rfl, rfl, rfl⟩
    have b' := ih (c := fun k => c k.succ) (t := a.2) (fun k e => by rw [this.2.2.2]; exact ok _ e) b hb
    exact ⟨fun k => Fin.cases this.1 b'.1 k, b'.2.1.trans this.2.1, b'.2.2.1.trans this.2.2.1, b'.2.2.2.trans this.2.2.2⟩
end Loops

end Glaze.Game.Generated.Seal.Join
