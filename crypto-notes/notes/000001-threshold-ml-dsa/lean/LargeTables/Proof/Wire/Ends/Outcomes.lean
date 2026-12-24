import LargeTables.Proof.Wire.Ends.Kept
import LargeTables.Proof.Signer.Use.Steps

/-! # The outcomes of one step of the book, under a fixed function in place of the hash -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Plus Position lookUp firstAdmitted KeyTest)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed listed)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C : Finset p.Party} {Q : ℕ} {key : Key}

/-- The table of H₊ has grown. -/
def Grown (T T' : Shifts p) : Prop := ∀ z y, T z = some y → T' z = some y
theorem Grown.refl (T : Shifts p) : Grown T T := fun _ _ e => e
theorem Grown.trans {T T' T'' : Shifts p} (h : Grown T T') (h' : Grown T' T'') : Grown T T'' := fun z y e => h' z y (h z y e)
theorem lookUp_grown {T : Shifts p} {z r} (e : r ∈ (lookUp T z).support) : Grown T r.2 ∧ r.2 z = some r.1 := by
  unfold lookUp at e
  cases h : T z with
  | some y => rw [h] at e; rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨.refl _, h⟩
  | none =>
    rw [h] at e
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    refine ⟨fun w y' u => ?_, by simp⟩
    have : w ≠ z := fun a => by simp [a, h] at u
    exact (dif_neg this).trans u
theorem Picked.grown {T T' : Shifts p} {l t chals} (h : Picked g key T l t chals) (e : Grown T T') : Picked g key T' l t chals :=
  ⟨h.1, fun i hi => (h.2 i hi).imp fun _ a => ⟨e _ _ a.1, a.2⟩⟩
theorem Picked.unique {T : Shifts p} {l t c c'} (h : Picked g key T l t c) (h' : Picked g key T l t c') : c = c' :=
  List.ext_getElem (h.1.trans h'.1.symm) fun i a b => by
    obtain ⟨y, u, v⟩ := h.2 i a; obtain ⟨y', u', v'⟩ := h'.2 i b
    obtain rfl : y = y' := Option.some.inj (u.symm.trans u')
    exact Option.some.inj (v.symm.trans v')

/-! ## Pick -/
variable (g key) in
/-- Pick at the positions in a list of indices, on the table of H₊ alone. -/
def picking (l : Listing p) (t : p.Toss) : List ℕ → Shifts p → PMF (List (Option Chal) × Shifts p)
  | [], T => .pure ([], T)
  | i :: is, T => match l.positions[i]? with
    | none => (picking l t is T).map fun r => (none :: r.1, r.2)
    | some x => (lookUp T (t, l, i)).bind fun y => (picking l t is y.2).map fun r => (pickOn g key l x.commit y.1 :: r.1, r.2)
section Law
variable {τ : Type} {h : (z : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply z × τ)} (hg : ∀ z t, h (.inl z) t = .pure (g z, t))
theorem law_each {β : Type} {n : ℕ} {f : Fin n → Code p β} {v : Fin n → β} {t : τ} (e : ∀ i, lawWith h (f i) t = .pure (v i, t)) :
    lawWith h (each n f) t = .pure (v, t) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, t)) (Fin.cons_self_tail v)
theorem law_vault (x : Ask p) (t : τ) : lawWith h (vault x) t = h (.inr x) t := lawWith_call ..
include hg in
/-- The law of Pick: a shift, and then the challenge. -/
theorem law_pick {l : Listing p} {κ i x} (hx : l.positions[i]? = some x) (t : τ) :
    lawWith h (pick key.pub l κ i) t = (h (.inr (.plus κ l i)) t).map fun r => (pickOn g key l x.commit r.1, r.2) := by
  simp only [pick, hx]
  rw [vault, lawWith_call_seq, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  have hs (z : Bytes) (W : τ) : lawWith h (LargeTables.hash z) W = .pure (g z, W) := (lawWith_call ..).trans (hg z W)
  simp only [digest, lawWith_seq, hs, PMF.pure_bind, lawWith_pure]
  rw [lawWith_map, law_each (v := fun j => sampleInBall (g (take 48 (g (take 64 (g (take 64 (g key.pub.pk.encode) ++ l.msg)) ++
    w1Encode (p.base.candidate key.1.2 x.commit r.1 j)))))) fun j => by
      simp only [challengeOf, lawWith_map, lawWith_seq, hs, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl, PMF.pure_map]
  simp only [comp_apply, pickOn]
include hg in
/-- All picks, for a host whose table of H₊ is read by get and written by put. -/
theorem law_picks (get : τ → Shifts p) (put : τ → Shifts p → τ) (h₁ : ∀ t, put t (get t) = t) (h₂ : ∀ t T, get (put t T) = T)
    (h₃ : ∀ t T T', put (put t T) T' = put t T') (hp : ∀ κ l i t, h (.inr (.plus κ l i)) t = (lookUp (get t) (κ, l, i)).map fun r => (r.1, put t r.2))
    (l : Listing p) (κ) (is : List ℕ) (t : τ) :
    lawWith h (is.mapM (pick key.pub l κ)) t = (picking g key l κ is (get t)).map fun r => (r.1, put t r.2) := by
  induction is generalizing t with
  | nil => simp only [List.mapM_nil, lawWith_pure, picking, PMF.pure_map, h₁]
  | cons i is ih =>
    rw [List.mapM_cons, lawWith_seq, picking]
    cases hx : l.positions[i]? with
    | none =>
      simp only [pick, hx, lawWith_pure, PMF.pure_bind, bind_pure_comp, lawWith_map, ih, PMF.map_comp]; rfl
    | some x =>
      rw [law_pick hg hx, hp, PMF.map_comp, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      simp only [comp_apply, bind_pure_comp, lawWith_map, ih, PMF.map_comp, h₂, h₃]; rfl
end Law
theorem picking_run {l : Listing p} {t} (is : List ℕ) {T r} (e : r ∈ (picking g key l t is T).support) : Grown T r.2 ∧ r.1.length = is.length ∧
    ∀ (k i : ℕ) c, is[k]? = some i → r.1[k]? = some (some c) → ∃ x y, l.positions[i]? = some x ∧ r.2 (t, l, i) = some y ∧ pickOn g key l x.commit y = some c := by
  induction is generalizing T r with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨.refl _, rfl, by simp⟩
  | cons i is ih =>
    rw [picking] at e
    cases hx : l.positions[i]? with
    | none =>
      rw [hx] at e
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
      obtain ⟨a, b, c⟩ := ih hu
      exact ⟨a, by simp [b], fun | 0, _, _, _, v => by simp at v | k + 1, _, _, w, v => c k _ _ w v⟩
    | some x =>
      rw [hx] at e
      obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 e
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
      obtain ⟨a, b, c⟩ := ih hu
      refine ⟨(lookUp_grown hy).1.trans a, by simp [b], fun | 0, j, _, w, v => ?_ | k + 1, _, _, w, v => c k _ _ w v⟩
      obtain rfl : i = j := Option.some.inj w
      exact ⟨x, y.1, hx, a _ _ (lookUp_grown hy).2, Option.some.inj v⟩
theorem picked_of {l : Listing p} {t T r} (e : r ∈ (picking g key l t (List.range l.positions.length) T).support) (hn : none ∉ r.1) :
    Picked g key r.2 l t (r.1.filterMap id) := by
  obtain ⟨-, b, c⟩ := picking_run _ e
  have m : ∀ L : List (Option Chal), none ∉ L → (L.filterMap id).map some = L := fun L => by
    induction L with
    | nil => simp
    | cons a L ih => cases a <;> simp_all
  have m := m _ hn
  have len : (r.1.filterMap id).length = l.positions.length := by rw [← List.length_map some, m, b, List.length_range]
  refine ⟨len, fun i hi => ?_⟩
  obtain ⟨x, y, u, v, w⟩ := c i i (r.1.filterMap id)[i] (by rw [List.getElem?_range (len ▸ hi)]) (by have := congrArg (·[i]?) m; simp only [List.getElem?_map, List.getElem?_eq_getElem hi] at this; exact this.symm)
  exact ⟨y, v, by rw [position, List.getD_eq_getElem?_getD, u]; exact w⟩

end LargeTables.Wire.Ends
