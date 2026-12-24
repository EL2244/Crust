import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat

/-! # The cells ahead of the message that a move calls -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Cells

theorem calls_mapM {Q α β : Type} {R : Q → Type} {o : Q → Bool} {l : List β} {f : β → Prog Q R α} (h : ∀ b ∈ l, (f b).Calls o 0) :
    (l.mapM f).Calls o 0 := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (by simp)).bind_le (fun _ => (ih fun c hc => h c (by simp [hc])).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
/-- Code for the first family calls no cell of the second. -/
theorem calls_lift {Q Z α : Type} {A : Q → Type} {V : Z → Type} {o : Q ⊕ Z → Bool} (h : ∀ z, o (.inl z) = false) (x : Prog Q A α) (n : ℕ) :
    (lift (V := V) x).Calls o n :=
  (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => Prog.Calls.call_zero (h z) _) (Prog.Calls.none x 0)).mono (Nat.zero_le _)

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {o : Cell X → Bool}
/-- A mark on leaves and roots of cheaters and on weights of (A2) alone. -/
structure Narrow (C : Finset p.Party) (o : Cell X → Bool) : Prop where
  rear : ∀ z, o (.inl z) = false
  keys : ∀ a, o (.inr (.inr a)) = false
  noise : ∀ a j η c, o (fore (.noise a j η c)) = false
  pad : ∀ a e k, o (fore (.pad a e k)) = false
  leaf : ∀ a j s m, j ∉ C → o (fore (.leaf a j s m)) = false
  root : ∀ b j l, j ∉ C → o (fore (.root b j l)) = false
theorem calls_early (z : X.Early) {n : ℕ} (h : (o (fore z)).toNat ≤ n) : (early z).Calls o n :=
  (Prog.Calls.call (R := Cell.Val) (o := o) (fore z)).mono h
theorem calls_keysOf (h : Narrow C o) (a : Name) (n : ℕ) : (keysOf (X := X) a).Calls o n :=
  Prog.Calls.call_zero (R := Cell.Val) (x := .inr (.inr a)) (h.keys a) n
theorem calls_truth (h : Narrow C o) (F : X.Front) (V : Vault p) (a j) (n : ℕ) : (truth C' F V a j).Calls o n := (calls_keysOf h a n).map
theorem calls_remake (h : Narrow C o) (A : Mat) (a j) (c : X.Claimed) : (remake early A a j c).Calls o 0 :=
  (calls_early _ (by simp [h.noise])).bind_le (a := 0) (b := 0) (fun _ => Prog.Calls.bind_le (a := p.N * 0) (b := 0)
    (Prog.Calls.each fun _ => Prog.Calls.ite (calls_early _ (by simp [h.pad])) (Prog.Calls.pure _ _)) (fun _ => Prog.Calls.pure _ _) (by simp)) le_rfl
theorem calls_trueSums (h : Narrow C o) {n : ℕ} (hb : ∀ a K s, (o (fore (.blend a K s))).toNat ≤ n) (F : X.Front) (V : Vault p) (a K s j) :
    (trueSums C' F V a K s j).Calls o n :=
  (calls_keysOf h a 0).bind_le (fun _ => (calls_early _ (hb a K s)).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl) (by simp)
/-- The count of marked cells that a move calls. -/
theorem calls_move (h : Narrow C o) {n : ℕ} (hb : ∀ a K s, (o (fore (.blend a K s))).toNat ≤ n) (x : X.Move)
    (hx : ∀ z, x = .ask z → (o (fore z)).toNat ≤ n) (s : X.State) : (move C C' Q key x s).Calls o n := by
  obtain ⟨F, W, V⟩ := s
  cases x with
  | ask z => exact (calls_early z (hx z rfl)).map
  | keys a => exact (calls_keysOf h a n).map
  | lock j b =>
    simp only [Firm.move]
    split
    · next hm =>
      have hj : j ∉ C := (mem_sdiff.1 hm.1).2
      refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_mapM fun a _ => ?_) (fun _ => ?_) (Nat.zero_le _)
      · refine (calls_truth h F V a j 0).bind_le (b := 0) (fun c => (calls_remake h _ a j c).bind_le (b := 0) (fun m => ?_) le_rfl) le_rfl
        exact Prog.Calls.sample_bind fun t => (calls_early _ (by simp [h.leaf _ _ _ _ hj])).bind_le (a := 0) (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
      · exact (calls_early _ (by simp [h.root _ _ _ hj])).bind_le (a := 0) (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
    · exact Prog.Calls.pure _ _
  | hold j y => exact Prog.Calls.ite (calls_lift h.rear _ n).map (Prog.Calls.pure _ _)
  | commit j a => exact Prog.Calls.ite ((calls_lift h.rear _ n).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl) (Prog.Calls.pure _ _)
  | audit j a => exact Prog.Calls.ite (calls_truth h F V a j n).map (Prog.Calls.pure _ _)
  | sums j a t => exact Prog.Calls.ite (calls_trueSums h hb F V a _ t j).map (Prog.Calls.pure _ _)
  | single j a => exact Prog.Calls.ite (calls_keysOf h a n).map (Prog.Calls.pure _ _)
  | judge j c =>
    cases c with
    | sums a K t y => exact (calls_trueSums h hb F V a K t j).map.map
    | keys a y => exact (calls_keysOf h a n).map.map
  | late x =>
    cases x with
    | call y named => cases y <;> first | exact (calls_lift h.rear _ n).map | exact Prog.Calls.pure _ _
    | _ => exact (calls_lift h.rear _ n).map
  | _ => exact Prog.Calls.pure _ _
theorem calls_hash (h : Narrow C o) (z : Bytes) (s : X.State) (n : ℕ) : (host C C' Q key (.inl z) s).Calls o n := (calls_lift h.rear _ n).map

theorem mine_fore {z : X.Early} : MineCell C (fore z) ↔ Mine C z :=
  ⟨fun ⟨e, he, h⟩ => (show z = e by simpa using he) ▸ h, fun h => ⟨z, rfl, h⟩⟩
theorem narrow_mine : Narrow C fun z : Cell X => decide (MineCell C z) where
  rear z := by simp [MineCell]
  keys a := by simp [MineCell]
  noise a j η c := by simp [mine_fore, Mine]
  pad a e k := by simp [mine_fore, Mine]
  leaf a j s m h := by simp [mine_fore, Mine, h]
  root b j l h := by simp [mine_fore, Mine, h]
theorem narrow_blend (D : Set Name) : Narrow C fun z : Cell X => decide (BlendCell D z) where
  rear z := by simp [BlendCell]
  keys a := by simp [BlendCell]
  noise a j η c := by simp [BlendCell]
  pad a e k := by simp [BlendCell]
  leaf a j s m h := by simp [BlendCell]
  root b j l h := by simp [BlendCell]
end Cells
open Cells
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- A move other than a call of a public oracle calls no leaf and no root of a cheater. -/
theorem move_mine_zero (x : X.Move) (hx : ∀ z, x ≠ .ask z) (s : X.State) : (move C C' Q key x s).Calls (fun z => decide (MineCell C z)) 0 :=
  calls_move narrow_mine (fun a K s => by simp [mine_fore, Mine]) x (fun z e => (hx z e).elim) s
/-- The same for each call of a player. -/
theorem host_mine_zero (x : Bytes ⊕ X.Move) (hx : ∀ z, x ≠ .inr (.ask z)) (s : X.State) :
    (host C C' Q key x s).Calls (fun z => decide (MineCell C z)) 0 := by
  cases x with
  | inl z => exact calls_hash narrow_mine z s 0
  | inr x => exact move_mine_zero C C' Q key x (fun z e => hx z (by rw [e])) s
theorem host_mine (x : Bytes ⊕ X.Move) (s : X.State) : (host C C' Q key x s).Calls (fun z => decide (MineCell C z)) (tries x).toNat := by
  by_cases h : ∃ z, x = .inr (.ask z)
  · obtain ⟨z, rfl⟩ := h
    exact calls_move (C' := C') (Q := Q) (key := key) (n := 1) narrow_mine (fun a K s => Bool.toNat_le _) (.ask z) (fun z _ => Bool.toNat_le _) s
  · exact (host_mine_zero C C' Q key x (fun z e => h ⟨z, e⟩) s).mono (Nat.zero_le _)
/-- Each move calls at most one cell of weights of (A2). -/
theorem move_blend (D : Set Name) (x : X.Move) (s : X.State) : (move C C' Q key x s).Calls (fun z => decide (BlendCell D z)) 1 :=
  calls_move (narrow_blend (C := C) D) (fun _ _ _ => Bool.toNat_le _) x (fun _ _ => Bool.toNat_le _) s
theorem tries_add_others (x : X.Move) : (tries (.inr x)).toNat + (others (.inr x)).toNat = 1 := by
  simp only [tries, others]; cases x.Tries <;> rfl
theorem host_blend (D : Set Name) (x : Bytes ⊕ X.Move) (s : X.State) :
    (host C C' Q key x s).Calls (fun z => decide (BlendCell D z)) ((tries x).toNat + (others x).toNat) := by
  cases x with
  | inl z => exact calls_hash (narrow_blend (C := C) D) z s _
  | inr x => rw [tries_add_others]; exact move_blend C C' Q key D x s

/-- The cells of a class at the end of a run, from the counts for each move. -/
theorem filled_played {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed} {K : Cell X → Prop} {k k' : ℕ}
    (hK : ∀ x s, Law.Calls (fun z => decide (K z)) (host C C' Q key x s) (k * (tries x).toNat + k' * (others x).toNat))
    {α : Type} {A : X.Player α} {h h' m : ℕ} (hA : A.Calls h h' m) {r}
    (hr : r ∈ (lawWith (mixed ν P g) (played C C' Q key A) fun _ => none).support) : filled K r.2 ≤ (k * h' + k' * m : ℕ) := by
  rw [played_eq] at hr
  have e : filled K (fun _ => none : Tabs X) = 0 := by simp [filled]
  have := grows_two (h := onMove C C' Q key (mixed ν P g)) (μ := fun u => filled K u.2) (k := k) (k' := k') (fun x u y hy => by
      obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact filled_mixed (hK x u.1) ht) (calls_tries hA) (calls_others hA) (({}, {}, {}), fun _ => none) (r.1.1, r.1.2, r.2)
    ((mem_onMove C C' Q key _).2 hr)
  simpa [e] using this
theorem filled_mine {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed} {α : Type} {A : X.Player α} {h h' m : ℕ} (hA : A.Calls h h' m) {r}
    (hr : r ∈ (lawWith (mixed ν P g) (played C C' Q key A) fun _ => none).support) : filled (MineCell C) r.2 ≤ h' := by
  simpa using filled_played C C' Q key (k := 1) (k' := 0) (fun x s => by simpa using (host_mine C C' Q key x s).law) hA hr

theorem within : Within := fun p X C C' Q key g H ν α A h h' m hA r hr => by
  have h2 := filled_played C C' Q key (K := BlendCell Set.univ) (k := 1) (k' := 1) (fun x s => by simpa using (host_blend C C' Q key _ x s).law) hA hr
  rintro (h | h)
  · exact absurd (filled_mine C C' Q key hA hr) (not_le.2 h)
  · exact absurd (by simpa using h2) (not_le.2 h)

end RobustTables.Luck
