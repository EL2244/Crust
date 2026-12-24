import MoulinTables.Witness.Two.Wire.Run.Keys
import MoulinTables.Proof.Two.Use.Run

/-! # Picks are the same when they are made again -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
open Honest (Guide Ext)
open MoulinTables.Honest (enter_apply law_digest law_each law_challenge)
variable {p : Profile} {H : Bytes → Out} {key : Key} {α : Type} {V V' V'' : Vault p}

/-- The secrets stay, and so do the drawn shifts. -/
def Grows (V V' : Vault p) : Prop := V' = { V with shifts := V'.shifts } ∧ ∀ x y, V.shifts x = some y → V'.shifts x = some y
theorem Grows.refl (V : Vault p) : Grows V V := ⟨rfl, fun _ _ h => h⟩
theorem Grows.trans (a : Grows V V') (b : Grows V' V'') : Grows V V'' := ⟨by rw [b.1, a.1], fun x y h => b.2 x y (a.2 x y h)⟩
theorem Grows.ext (a : Grows V V') {G : Guide p} (h : Ext G V') : Ext G V := fun x y e => h x y (a.2 x y e)
theorem exists_ext (V : Vault p) : ∃ G, Ext G V := ⟨fun x => (V.shifts x).getD 0, fun x y e => by simp [e]⟩
theorem plus_law {κ l i} {r} (hr : r ∈ (Vault.answer key (.plus κ l i) V).support) : Grows V r.2 ∧ r.2.shifts (κ, l, i) = some r.1 := by
  obtain ⟨a, b⟩ := (Honest.plus_mem (H := fun _ => 0) (key := key)).1 hr
  refine ⟨⟨by rw [b], fun x y e => ?_⟩, by rw [b]; simp [enter_apply]⟩
  rw [b]; simp only [enter_apply]; split_ifs with c
  exacts [by rw [a y (c ▸ e)], e]
theorem plus_again {κ l i y} (h : V.shifts (κ, l, i) = some y) : Vault.answer key (.plus κ l i) V = .pure (y, V) := by
  simp only [Vault.answer, lookUp, h, Option.elim_some]; exact PMF.pure_map ..

/-- A host that answers the hash and the shifts as the vault does. -/
def Plain (H : Bytes → Out) (key : Key) (h : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)) : Prop :=
  (∀ z V, h (.inl z) V = .pure (H z, V)) ∧ ∀ κ l i V, h (.inr (.plus κ l i)) V = Vault.answer key (.plus κ l i) V
theorem plain_beside : Plain (p := p) H key (Honest.beside H key) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem plain_faint : Plain (p := p) H key (faint H key) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem plain_heard (ans) : Plain (p := p) H key (heard H key ans) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
variable {h : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)} (hh : Plain H key h) (l : Listing p) (toss : Toss)
/-- The picks at the positions `is`. -/
def picked (H : Bytes → Out) (key : Key) (l : Listing p) (toss : Toss) : List ℕ → Vault p → PMF (List (Option Chal) × Vault p)
  | [], V => .pure ([], V)
  | i :: is, V => match l.positions[i]? with
    | none => (picked H key l toss is V).map fun r => (none :: r.1, r.2)
    | some x => (Vault.answer key (.plus toss l i) V).bind fun y => (picked H key l toss is y.2).map fun r =>
        (firstAdmitted (chalAt H key l x y.1) :: r.1, r.2)
include hh in
theorem law_picks (is : List ℕ) (V : Vault p) : lawWith h (is.mapM (pick key.pub l toss)) V = picked H key l toss is V := by
  have hz (x V) : lawWith h (hash x) V = PMF.pure (H x, V) := (lawWith_call ..).trans (hh.1 x V)
  induction is generalizing V with
  | nil => rw [List.mapM_nil]; rfl
  | cons i is ih =>
    have tail (a : Option Chal) (V) : lawWith h (is.mapM (pick key.pub l toss) >>= fun o => pure (a :: o)) V =
        (picked H key l toss is V).map fun r => (a :: r.1, r.2) := by rw [lawWith_seq, ih]; rfl
    rw [List.mapM_cons, lawWith_seq, picked, pick]
    cases l.positions[i]? with
    | none => exact (PMF.pure_bind ..).trans (tail ..)
    | some x =>
      simp only
      rw [lawWith_seq, vault, lawWith_call, hh.2, PMF.bind_bind]
      refine congrArg _ (funext fun y => ?_)
      rw [lawWith_seq, law_digest hz, PMF.pure_bind, lawWith_map, law_each (a := chalAt H key l x y.1) fun j => by
        rw [lawWith_map, law_challenge hz, PMF.pure_map]; simp only [chalAt, hashAt, commitment, Key.pub], PMF.pure_map, PMF.pure_bind]
      dsimp only
      rw [tail]
theorem picked_facts (is : List ℕ) (V : Vault p) : ∀ r ∈ (picked H key l toss is V).support, Grows V r.2 ∧
    (∀ G, Ext G r.2 → r.1 = is.map (pickOf H key G l toss)) ∧ ∀ U, Grows r.2 U → picked H key l toss is U = .pure (r.1, U) := by
  induction is generalizing V with
  | nil => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons i is ih =>
    intro r hr
    simp only [picked, List.map_cons, pickOf] at hr ⊢
    cases e : l.positions[i]? with
    | none =>
      rw [e] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, b, c⟩ := ih V y hy
      exact ⟨a, fun G x => congrArg _ (b G x), fun U x => by rw [c U x, PMF.pure_map]⟩
    | some x =>
      rw [e] at hr
      obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, b, c⟩ := ih _ y hy
      obtain ⟨d, f⟩ := plus_law hz
      refine ⟨d.trans a, fun G k => ?_, fun U k => ?_⟩
      · rw [k _ _ (a.2 _ _ f)]; exact congrArg _ (b G k)
      · simp only
        rw [plus_again (k.2 _ _ (a.2 _ _ f)), PMF.pure_bind, c U k, PMF.pure_map]
include hh in
/-- At positions whose shifts were drawn, the picks are those of the function that extends the table. -/
theorem law_again {G : Guide p} (hG : Ext G V) {v : View p} (is : List ℕ) (d : ∀ i ∈ is, V.shifts (v.toss, v.list, i) ≠ none) :
    lawWith h (is.mapM fun i => (·.getD 0) <$> pick key.pub v.list v.toss i) V = .pure (is.map (chalOf H key G v), V) := by
  induction is with
  | nil => rw [List.mapM_nil]; rfl
  | cons i is ih =>
    have one : lawWith h (pick key.pub v.list v.toss i) V = .pure (pickOf H key G v.list v.toss i, V) := by
      have e := law_picks hh v.list v.toss [i] V
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (d i (by simp))
      have f : picked H key v.list v.toss [i] V = .pure ([pickOf H key G v.list v.toss i], V) := by
        simp only [picked, pickOf]
        cases v.list.positions[i]? with
        | none => exact PMF.pure_map ..
        | some x => simp only [plus_again hy, PMF.pure_bind, PMF.pure_map, hG _ _ hy, Option.bind_some]
      rw [f, List.mapM_cons, List.mapM_nil] at e
      have := congrArg (PMF.map fun r : List (Option Chal) × Vault p => (r.1.headD none, r.2)) e
      rw [PMF.pure_map, lawWith_seq, PMF.map_bind] at this
      rw [← PMF.bind_pure (lawWith h _ V)]
      refine Eq.trans (congrArg _ (funext fun r => ?_)) this
      exact (PMF.pure_map (fun r : List (Option Chal) × Vault p => (r.1.headD none, r.2)) ([r.1], r.2)).symm
    rw [List.mapM_cons, lawWith_seq, lawWith_map, one, PMF.pure_map, PMF.pure_bind, lawWith_seq, ih fun j hj => d j (by simp [hj]), PMF.pure_bind]; rfl
theorem picked_drawn (is : List ℕ) (hi : ∀ i ∈ is, i < l.positions.length) (V : Vault p) :
    ∀ r ∈ (picked H key l toss is V).support, ∀ i ∈ is, r.2.shifts (toss, l, i) ≠ none := by
  induction is generalizing V with
  | nil => simp
  | cons i is ih =>
    intro r hr
    simp only [picked, List.getElem?_eq_getElem (hi i (by simp))] at hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine List.forall_mem_cons.2 ⟨?_, ih (fun j hj => hi j (by simp [hj])) _ y hy⟩
    rw [(picked_facts l toss is _ y hy).1.2 _ _ (plus_law hz).2]; nofun
theorem filterMap_pickOf {G : Guide p} {v : View p} {is : List ℕ} (h : none ∉ is.map (pickOf H key G v.list v.toss)) :
    (is.map (pickOf H key G v.list v.toss)).filterMap id = is.map (chalOf H key G v) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.1)
    simp only [List.map_cons, e, List.filterMap_cons_some (show id (some c) = some c from rfl), ih h.2, chalOf, Option.getD_some]
theorem fit_chalOf {G : Guide p} {v : View p} {i} (h : pickOf H key G v.list v.toss i ≠ none) : Fit (chalOf H key G v i) := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [chalOf, e]
  obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
  exact fit_first (fun _ => ⟨_, rfl⟩) e

end MoulinTables.Two.Wire.Witness
