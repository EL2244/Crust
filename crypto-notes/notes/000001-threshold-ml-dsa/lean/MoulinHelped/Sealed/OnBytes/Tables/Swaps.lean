import MoulinHelped.Sealed.OnBytes.Tables.Flip
import MoulinHelped.Sealed.OnBytes.Tables.Turns
import MoulinHelped.Sealed.OnBytes.Tables.Atoms
import MoulinHelped.Sealed.OnBytes.Tables.Spent
/-! # Both sides read one table -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

open MoulinHelped.Byte Common.Threshold.Witness
variable {N : Setting G V} {g g' : Slots G} {x : Point G} {f : Fun}

/-! ## Groups -/
def Atom.point : Atom G → Point G
  | .whole x => x | .stream rk a b _ _ => .streams rk a b | .dither seed rid salt i c _ => .dither seed rid salt i c
  | .pad k v p _ => .keyed k (.pad v p)
def Atom.rest : Atom G → Option (Use × Bool ⊕ Fin 8 ⊕ Bool)
  | .whole _ => none | .stream _ _ _ u h => some (.inl (u, h)) | .dither _ _ _ _ _ j => some (.inr (.inl j)) | .pad _ _ _ h => some (.inr (.inr h))
theorem Atom.ext' {a a' : Atom G} (h : a.point = a'.point) (h' : a.rest = a'.rest) : a = a' := by
  cases a <;> cases a' <;> simp_all [Atom.point, Atom.rest]
variable (N) in
def groupOf : Slot G → Point G ⊕ Fun
  | .inl x | .inr (.inr x) => .inl x
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input N = some f then .inl h.choose.point else .inr f
instance groupFinite (i : Point G ⊕ Fun) : Finite {z // groupOf N z = i} := by
  let code : Slot G → Bool ⊕ Option (Use × Bool ⊕ Fin 8 ⊕ Bool) := fun
    | .inl _ => .inl true | .inr (.inr _) => .inl false
    | .inr (.inl f) => .inr (if h : ∃ a : Atom G, a.input N = some f then h.choose.rest else none)
  refine Finite.of_injective (fun z => code z.1) fun ⟨z, e⟩ ⟨z', e'⟩ c => Subtype.ext ?_
  have e := e.trans e'.symm
  rcases z with x | f | x <;> rcases z' with x' | f' | x' <;> simp only [code, groupOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at c e ⊢
  · exact e
  · split_ifs at c e with u u'
    · have := Atom.ext' (Sum.inl.inj e) c
      exact Option.some.inj (u.choose_spec.symm.trans (this ▸ u'.choose_spec))
    · exact Sum.inr.inj e
  · exact e
variable (one : ∀ (a a' : Atom G) f, a.input N = some f → a'.input N = some f → a = a')
include one in
theorem group_atom {a : Atom G} (h : a.input N = some f) : groupOf N (.inr (.inl f)) = .inl a.point := by
  have e : ∃ a : Atom G, a.input N = some f := ⟨a, h⟩
  exact (dif_pos e).trans (by rw [one _ _ _ e.choose_spec h])
theorem str_congr (h : g (.inr (.inl f)) = g' (.inr (.inl f))) : str g f = str g' f := by unfold str; rw [h]
theorem flip_free (c : ¬ ∃ a : Atom G, a.input N = some f) : flipped N g (.inr (.inl f)) = g (.inr (.inl f)) := dif_neg c
include one in
theorem flip_near (z) (h : ∀ y, groupOf N y = groupOf N z → g y = g' y) : flipped N g z = flipped N g' z := by
  have key (x : Point G) (h : ∀ y, groupOf N y = .inl x → g y = g' y) : flipValue N g x = flipValue N g' x ∧ spareAt N g x = spareAt N g' x := by
    have t := h (.inl x) rfl; have s := h (.inr (.inr x)) rfl
    have F (a : Atom G) (f) (p : a.point = x) (e : a.input N = some f) : g (.inr (.inl f)) = g' (.inr (.inl f)) := h _ (p ▸ group_atom one e)
    by_cases c : x.Single
    · rw [flipValue_single c, flipValue_single c, spareAt_single c, spareAt_single c, t, s]
      refine ⟨?_, rfl⟩
      cases e : N.input x with
      | none => rfl
      | some f => exact congrArg (fun w => x.cut (bytesOf f w)) (F (.whole x) f rfl e)
    cases x with
    | streams rk a b =>
      refine ⟨(val_streams g).trans (Eq.trans ?_ (val_streams g').symm), (spare_streams g).trans (Eq.trans (by rw [t, s]) (spare_streams g').symm)⟩
      rw [t, s]
      by_cases n : N.Names [a, b]
      swap; · rw [if_neg n, if_neg n]
      rw [if_pos n, if_pos n]
      have d (u b') {m} (t s : ZMod m) (k) : drawnAt g (streamIn rk a b u b') b' t s k = drawnAt g' (streamIn rk a b u b') b' t s k := by
        cases e : streamIn rk a b u b' with
        | none => simp only [drawnAt, Option.elim]
        | some f => simp only [drawnAt, Option.elim, str_congr (F (.stream rk a b u b') f rfl ((if_pos n).trans e))]
      simp only [d]
    | dither seed rid salt i k =>
      by_cases n : N.Names [i]
      · exact ⟨funext fun j => (val_dither g n j).trans ((str_congr (F (.dither seed rid salt i k j) _ rfl (if_pos n))).trans (val_dither g' n j).symm),
          (spare_dither g n).trans (s.trans (spare_dither g' n).symm)⟩
      · exact ⟨(val_dither' g n).trans (s.trans (val_dither' g' n).symm), (spare_dither' g n).trans (t.trans (spare_dither' g' n).symm)⟩
    | keyed k u =>
      cases u with
      | pad v p =>
        by_cases n : N.Names [p.1, p.2]
        · refine ⟨(val_pad g n).trans (Eq.trans ?_ (val_pad g' n).symm), (spare_pad g n).trans (s.trans (spare_pad g' n).symm)⟩
          simp only [drawnAt, Option.elim, t, str_congr (F (.pad k v p false) _ rfl (if_pos n)), str_congr (F (.pad k v p true) _ rfl (if_pos n))]
        · exact ⟨(val_pad' g n).trans (s.trans (val_pad' g' n).symm), (spare_pad' g n).trans (t.trans (spare_pad' g' n).symm)⟩
      | _ => exact (c trivial).elim
    | _ => exact (c trivial).elim
  rcases z with x | f | x
  · exact (key x h).1
  · have s := h _ rfl
    by_cases c : ∃ a : Atom G, a.input N = some f
    swap; · rw [flip_free c, flip_free c, s]
    obtain ⟨a, e⟩ := c
    have t := h (.inl a.point) (group_atom one e).symm
    rw [flip_atom one e, flip_atom one e]
    cases a <;> simp only [Atom.point] at t <;> simp only [atomAt, str_congr s, s, t]
  · exact (key x h).2

/-! ## Tables with no spent stream -/
variable (N g) in
def Full : Prop := (∀ rk a b u h f, N.Names [a, b] → streamIn rk a b u h = some f → ¬ (str g f).Spent (modulus h)) ∧
  ∀ k v (p : Party G × Party G) h, N.Names [p.1, p.2] → ¬ (str g (padIn k v p h)).Spent (modulus h)
include one in
theorem Full.flip (h : Full N g) : Full N (flipped N g) :=
  ⟨fun rk a b u b' f n e c => h.1 rk a b u b' f n e ((spent_flip one n e).1 c), fun k v p b' n c => h.2 k v p b' n ((spent_pad one n).1 c)⟩
/-- The whole table, and how each side reads it. -/
abbrev Whole (G : Setup) := (z : Ora ⊕ Slot G) → Two Ora.Ans (Slot.Ans G) z
def leftOf (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Octet G) → Octet.Ans G z
  | .inl z => o z | .inr (.inl f) => g (.inr (.inl f)) | .inr (.inr x) => g (.inr (.inr x))
def rightOf (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Broad G) → Broad.Ans G z
  | .inl (.inl z) => o z | .inl (.inr x) => g (.inl x) | .inr (.inl f) => g (.inr (.inl f)) | .inr (.inr x) => g (.inr (.inr x))
variable {o : (z : Ora) → z.Ans}
theorem eval_mapM' {Z : Type} {W : Z → Type} (t : (z : Z) → W z) (f : α → Prog Z W β) (l : List α) : Hop.eval t (l.mapM f) = l.map fun a => Hop.eval t (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
theorem quiet_mapM {Z : Type} {W : Z → Type} {f : α → Prog Z W β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact Hop.noDraw_bind (h a) fun _ => Hop.noDraw_bind ih fun _ => trivial
theorem value_single (h : x.Single) : N.value x = (N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem spared_single (h : x.Single) : spared N x = if (N.input x).isSome then .ask (.inr (.inr x)) .ret else below x := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem value_at (h : Full N g) (x : Point G) : NoDraw (N.value x) ∧ Hop.eval (leftOf o g) (N.value x) = flipValue N g x := by
  by_cases c : x.Single
  · rw [value_single c, flipValue_single c]
    cases N.input x
    exacts [⟨fun _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
  cases x with
  | streams rk a b =>
    rw [show flipValue N g (.streams rk a b) = _ from val_streams (N := N) (rk := rk) (a := a) (b := b) g]
    unfold Setting.value; dsimp only; split_ifs with n
    swap; · exact ⟨fun _ => trivial, rfl⟩
    let one (u : Use) (h : Bool) : Octets G (Option Drawn) := (streamIn rk a b u h).elim (pure none) fun f =>
      (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f
    have s (u h) : NoDraw (one u h) := by unfold one; cases streamIn rk a b u h; exacts [trivial, fun _ => trivial]
    have v (u h) : Hop.eval (leftOf o g) (one u h) = (streamIn rk a b u h).map fun f (n : Fin (2 ^ 21)) => (str g f).draw (modulus h) n := by
      unfold one; cases streamIn rk a b u h <;> rfl
    have two (u) : (Prod.mk <$> one u false <*> one u true : Octets G _) = one u false >>= fun y => one u true >>= fun z => pure (y, z) := by
      simp only [seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
    refine ⟨Hop.noDraw_bind (fun _ => trivial) fun _ => Hop.noDraw_bind (quiet_mapM (fun u => ?_) _) fun _ => trivial, ?_⟩
    · exact two u ▸ Hop.noDraw_bind (s ..) fun _ => Hop.noDraw_bind (s ..) fun _ => trivial
    refine (eval_bind ..).trans ((eval_bind ..).trans ?_)
    rw [eval_mapM', eval_pure]
    funext u k
    have hu : u ∈ uses := by simp [uses]
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
    erw [two]
    simp only [eval_bind, eval_pure, v, drawnAt]
    refine Prod.ext ?_ ?_
    · cases e : streamIn rk a b u false with
      | none => rfl
      | some f => exact (if_neg (h.1 _ _ _ _ _ _ n e)).symm
    · cases e : streamIn rk a b u true with
      | none => rfl
      | some f => exact (if_neg (h.1 _ _ _ _ _ _ n e)).symm
  | dither seed rid salt i c =>
    unfold Setting.value; dsimp only; split_ifs with n
    · exact ⟨noDraw_each fun _ _ => trivial, (eval_each ..).trans (funext fun j => (str_g ..).symm.trans (val_dither g n j).symm)⟩
    · exact ⟨fun _ => trivial, (val_dither' g n).symm⟩
  | keyed k u =>
    cases u with
    | pad v p =>
      unfold Setting.value; dsimp only; split_ifs with n
      swap; · exact ⟨fun _ => trivial, (val_pad' g n).symm⟩
      refine ⟨fun _ _ => trivial, Eq.trans ?_ (val_pad g n).symm⟩
      funext j
      have d {m : ℕ} (b : Bool) (t : ZMod m) : drawnAt g (some (padIn k v p b)) b t 0 j = (Stream.draw (g (.inr (.inl (padIn k v p b)))) (modulus b) j : ℕ) :=
        (if_neg (h.2 k v p b n)).trans (congrArg (fun s : Stream => ((s.draw (modulus b) j : ℕ) : ZMod m)) (str_pad g k v p b))
      rw [d, d]; rfl
    | _ => exact (c trivial).elim
  | _ => exact (c trivial).elim
theorem back_at (h : Full N g) (z : Octet G) : NoDraw (back N z) ∧ Hop.eval (rightOf o g) (back N z) = leftOf o (flipped N g) z := by
  rcases z with z | f | x
  · exact ⟨fun _ => trivial, rfl⟩
  · show _ ∧ _ = flipped N g (.inr (.inl f))
    unfold back flipped; dsimp only; split_ifs with c
    swap; · exact ⟨fun _ => trivial, rfl⟩
    have e := c.choose_spec
    generalize c.choose = a at e
    cases a with
    | whole x => exact ⟨fun _ _ => trivial, rfl⟩
    | stream rk a b u b' =>
      have n : N.Names [a, b] := by by_contra n; cases (if_neg n).symm.trans e
      exact ⟨fun _ _ => trivial, (if_neg (h.1 _ _ _ _ _ _ n ((if_pos n).symm.trans e))).symm⟩
    | dither => exact ⟨fun _ => trivial, rfl⟩
    | pad k v p b' =>
      have n : N.Names [p.1, p.2] := by by_contra n; cases (if_neg n).symm.trans e
      obtain rfl : padIn k v p b' = f := Option.some.inj ((if_pos n).symm.trans e)
      exact ⟨fun _ _ => trivial, (if_neg (h.2 _ _ _ _ n)).symm⟩
  · show NoDraw (spared N x) ∧ Hop.eval _ (spared N x) = spareAt N g x
    by_cases c : x.Single
    · rw [spared_single c, spareAt_single c]; split_ifs <;> exact ⟨fun _ => trivial, rfl⟩
    cases x with
    | streams rk a b =>
      rw [show spareAt N g (.streams rk a b) = _ from spare_streams (N := N) (rk := rk) (a := a) (b := b) g]
      unfold spared; dsimp only; split_ifs
      exacts [⟨fun _ _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
    | dither seed rid salt i c =>
      unfold spared; dsimp only; split_ifs with n
      exacts [⟨fun _ => trivial, (spare_dither g n).symm⟩, ⟨fun _ => trivial, (spare_dither' g n).symm⟩]
    | keyed k u =>
      cases u with
      | pad v p =>
        unfold spared; dsimp only; split_ifs with n
        exacts [⟨fun _ => trivial, (spare_pad g n).symm⟩, ⟨fun _ => trivial, (spare_pad' g n).symm⟩]
      | _ => exact (c trivial).elim
    | _ => exact (c trivial).elim

/-! ## The claim -/
instance slotFinite (z : Slot G) : Finite (Slot.Ans G z) := by
  have p (x : Point G) : Finite x.Ans := by
    rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
  rcases z with x | f | x
  exacts [p x, by cases f <;> infer_instance, p x]
instance slotNonempty (z : Slot G) : Nonempty (Slot.Ans G z) := by
  have p (x : Point G) : Nonempty x.Ans := ⟨x.cut 0⟩
  rcases z with x | f | x
  exacts [p x, ⟨ofBytes f 0⟩, p x]
instance slotFintype (z : Slot G) : Fintype (Slot.Ans G z) := .ofFinite _
theorem unif_eq {A : Type} (i i' : Fintype A) (n : Nonempty A) : @unif A i n = @unif A i' n := by rw [Subsingleton.elim i i']
theorem point_law (x : Point G) (i : Fintype x.Ans) : x.law = @unif _ i ⟨x.cut 0⟩ := by
  rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact unif_eq _ i ⟨0⟩
theorem fun_law (f : Fun) (i : Fintype f.Ans) : f.law = @unif _ i ⟨ofBytes f 0⟩ := by cases f <;> exact unif_eq _ i ⟨0⟩
theorem few_members (hG : G.Ok) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn
  simpa using this
abbrev Spot' (G : Setup) := (Dig × Party G × Party G × Use × Bool) ⊕ ((Dig × Dig) × Party G × Party G × Bool)
def four (A C : Type) {B : Type} [Fintype A] [Fintype C] (S : Finset B) : Finset (A × B × B × C) := univ ×ˢ S ×ˢ S ×ˢ univ
theorem mem_four {A B C : Type} [Fintype A] [Fintype C] {S : Finset B} (a : A) {b b' : B} (c : C) (h : b ∈ S) (h' : b' ∈ S) : (a, b, b', c) ∈ four A C S := by
  simp [four, h, h']
theorem card_four {A B C : Type} [Fintype A] [Fintype C] (S : Finset B) : #(four A C S) = Fintype.card A * (#S * (#S * Fintype.card C)) := by simp [four]
def both' (A C A' C' : Type) {B : Type} [Fintype A] [Fintype C] [Fintype A'] [Fintype C'] (S : Finset B) : Finset ((A × B × B × C) ⊕ ((A' × A') × B × B × C')) :=
  (four A C S).disjSum (four (A' × A') C' S)
section
variable {A B C A' C' : Type} [Fintype A] [Fintype C] [Fintype A'] [Fintype C'] {S : Finset B}
theorem mem_left (a : A) {b b' : B} (c : C) (h : b ∈ S) (h' : b' ∈ S) : Sum.inl (a, b, b', c) ∈ both' A C A' C' S := inl_mem_disjSum.2 (mem_four a c h h')
theorem mem_right (a : A' × A') {b b' : B} (c : C') (h : b ∈ S) (h' : b' ∈ S) : Sum.inr (a, b, b', c) ∈ both' A C A' C' S := inr_mem_disjSum.2 (mem_four a c h h')
theorem card_both : #(both' A C A' C' S) = Fintype.card A * (#S * (#S * Fintype.card C)) + Fintype.card A' * Fintype.card A' * (#S * (#S * Fintype.card C')) := by
  rw [both', card_disjSum, card_four, card_four, Fintype.card_prod]
end
def spots (G : Setup) (ρ : ℕ) : Finset (Spot' G) := both' Dig (Use × Bool) Dig Bool (G.members ρ)
set_option maxRecDepth 20000 in
theorem mem_spots {ρ} (rk : Dig) {a b : Party G} (c : Use × Bool) (h : a ∈ G.members ρ) (h' : b ∈ G.members ρ) : Sum.inl (rk, a, b, c) ∈ spots G ρ :=
  Finset.mem_def.2 (Finset.mem_def.1 (@mem_left Dig (Party G) (Use × Bool) Dig Bool (_) (_) (_) (_) (G.members ρ) rk a b c h h'))
set_option maxRecDepth 20000 in
theorem mem_spots' {ρ} (k : Dig × Dig) {a b : Party G} (c : Bool) (h : a ∈ G.members ρ) (h' : b ∈ G.members ρ) : Sum.inr (k, a, b, c) ∈ spots G ρ :=
  Finset.mem_def.2 (Finset.mem_def.1 (@mem_right Dig (Party G) (Use × Bool) Dig Bool (_) (_) (_) (_) (G.members ρ) k a b c h h'))
/-- The input and the modulus of a spot. -/
def spotIn : Spot' G → Option Fun × Bool
  | .inl c => (streamIn c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2, c.2.2.2.2)
  | .inr c => (some (padIn c.1.1 c.1.2 (c.2.1, c.2.2.1) c.2.2.2), c.2.2.2)
/-- The stream at the spot c is spent. -/
def spentAt (c : Spot' G) : Prog (Ora ⊕ Slot G) (Two Ora.Ans (Slot.Ans G)) Prop := (spotIn c).1.elim (.ret False) fun f =>
  .ask (.inr (.inr (.inl f))) fun w => .ret (Stream.Spent (modulus (spotIn c).2) fun k => bytesOf f w k)
theorem spent_le (c : Spot' G) : lazy (laws Ora.law fun z => unif (Slot.Ans G z)) (spentAt c) (fun _ => none) True ≤ .ofReal (1 / 2 ^ 4000) := by
  unfold spentAt
  cases e : (spotIn c).1 with
  | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
  | some f =>
    have u (p : PMF Stream) (S : Stream → Prop) : (p.bind fun w => PMF.pure (S w)) True = p.toOuterMeasure {w | S w} := by
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      exact tsum_congr fun w => by by_cases c' : S w <;> simp [c', Set.indicator]
    refine le_trans (le_of_eq ?_) (spent_far (modulus (spotIn c).2) (by cases (spotIn c).2 <;> simp [modulus]))
    have form : (∃ l y, f = .g l y) ∨ ∃ k l y, f = .prf k l y := by
      cases c
      exacts [.inl (stream_form e), .inr ⟨_, _, _, (Option.some.inj e).symm⟩]
    obtain ⟨l, y, rfl⟩ | ⟨k, l, y, rfl⟩ := form
    · have b (w : Stream) : (fun k : Fin (2 ^ 25) => bytesOf (.g l y) w k) = w := funext fun k => dif_pos k.2
      rw [← u, unif_eq _ (slotFintype (G := G) (.inr (.inl (.g l y))))]
      exact congrArg (fun S : Stream → Prop => (PMF.bind _ fun w => PMF.pure (S w)) True) (funext fun w => congrArg _ (b w))
    · have b (w : Stream) : (fun j : Fin (2 ^ 25) => bytesOf (.prf k l y) w j) = w := funext fun k => dif_pos k.2
      rw [← u, unif_eq _ (slotFintype (G := G) (.inr (.inl (.prf k l y))))]
      exact congrArg (fun S : Stream → Prop => (PMF.bind _ fun w => PMF.pure (S w)) True) (funext fun w => congrArg _ (b w))
set_option exponentiation.threshold 1200 in
theorem few_spots (hG : G.Ok) (ρ : ℕ) : #(spots G ρ) • ENNReal.ofReal (1 / 2 ^ 4000) ≤ .ofReal (1 / 2 ^ 2000) := by
  have m := few_members hG ρ
  have cs : #(spots G ρ) ≤ 2 ^ 1100 := by
    have u : Fintype.card (Use × Bool) = 76 := by decide
    have d : Fintype.card Dig = 256 ^ 64 := by simp
    rw [spots, card_both, u, d, Fintype.card_bool]
    exact (Nat.add_le_add (Nat.mul_le_mul le_rfl (Nat.mul_le_mul m (Nat.mul_le_mul m le_rfl)))
      (Nat.mul_le_mul le_rfl (Nat.mul_le_mul m (Nat.mul_le_mul m le_rfl)))).trans (by norm_num)
  generalize #(spots G ρ) = n at cs
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (n : ℝ) ≤ 2 ^ 1100 := by exact_mod_cast cs
  have p (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity
  rw [mul_one_div, div_le_div_iff₀ (p _) (p _), one_mul, show 4000 = 1100 + (900 + 2000) from rfl, pow_add, pow_add]
  exact mul_le_mul this (le_mul_of_one_le_left (p _).le (one_le_pow₀ one_le_two)) (p _).le (p _).le
abbrev Over (G : Setup) := Prog (Ora ⊕ Slot G) (Two Ora.Ans (Slot.Ans G))
def slotLaw (G : Setup) : (z : Ora ⊕ Slot G) → PMF (Two Ora.Ans (Slot.Ans G) z) := laws Ora.law fun z => unif (Slot.Ans G z)
def placeL : Octet G → Ora ⊕ Slot G := Sum.map id .inr
def castL : (z : Octet G) → Two Ora.Ans (Slot.Ans G) (placeL z) → Octet.Ans G z | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id
def placeR : Broad G → Ora ⊕ Slot G | .inl (.inl z) => .inl z | .inl (.inr x) => .inr (.inl x) | .inr c => .inr (.inr c)
def castR : (z : Broad G) → Two Ora.Ans (Slot.Ans G) (placeR z) → Broad.Ans G z
  | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id
theorem lazy_left (p : Octets G Prop) : lazy (slotLaw G) (p.via fun z => castL z <$> call (placeL z)) (fun _ => none) = lazy (Octet.law G) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ (Octet.law G) (slotLaw G) placeL castL p (Sum.map_injective.2 ⟨injective_id, Sum.inr_injective⟩) fun z => by
    rcases z with z | f | x
    exacts [PMF.map_id _, (PMF.map_id _).trans (fun_law f _).symm, (PMF.map_id _).trans (point_law x _).symm]
theorem lazy_right (p : Broads G Prop) : lazy (slotLaw G) (p.via fun z => castR z <$> call (placeR z)) (fun _ => none) = lazy (Broad.law G) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ (Broad.law G) (slotLaw G) placeR castR p
    (fun a b c => by rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp_all [placeR]) fun z => by
    rcases z with (z | x) | f | x
    exacts [PMF.map_id _, (PMF.map_id _).trans (point_law x _).symm, (PMF.map_id _).trans (fun_law f _).symm, (PMF.map_id _).trans (point_law x _).symm]
include one in
theorem same_run {rd : (z : Ora ⊕ Slot G) → Over G (Two Ora.Ans (Slot.Ans G) z)} (still : ∀ z, NoDraw (rd z)) (t : Whole G)
    (rl : ∀ z, Hop.eval t (rd (.inl z)) = t (.inl z)) (rr : ∀ z, Hop.eval t (rd (.inr z)) = flipped N (fun y => t (.inr y)) z)
    (h : Full N fun z => t (.inr z)) (P : Prog (Mixed G) (Mixed.Ans G) Prop) :
    fixed t (((P.via (onLeft N)).via fun z => castL z <$> call (placeL z)).via rd) = fixed t ((P.via (onRight N)).via fun z => castR z <$> call (placeR z)) := by
  let g : Slots G := fun z => t (.inr z); let o : (z : Ora) → z.Ans := fun z => t (.inl z)
  have nl : ∀ z, NoDraw (onLeft N z) := fun z => by
    rcases z with z | z | x
    exacts [fun _ => trivial, fun _ => trivial, (value_at (o := o) h x).1]
  have nr : ∀ z, NoDraw (onRight N z) := fun z => by
    rcases z with z | z
    exacts [(back_at (o := o) h z).1, fun _ => trivial]
  have a₁ : (fun z => Hop.eval (fun z => Hop.eval t (rd z)) (castL z <$> call (placeL z))) = leftOf o (flipped N g) := funext fun z => by
    rcases z with z | f | x
    exacts [rl z, rr _, rr _]
  have a₂ : (fun z => Hop.eval t (castR z <$> call (placeR z))) = rightOf o g := funext fun z => by rcases z with (z | x) | f | x <;> rfl
  refine (Turn.fixed_via _ _ still _).trans <| (Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans <| (Turn.fixed_via _ _ nl _).trans <|
    Eq.trans ?_ ((Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans (Turn.fixed_via _ _ nr _)).symm
  rw [a₁, a₂]
  refine congrArg (fixed · P) (funext fun z => ?_)
  rcases z with z | z | x
  · exact (back_at h z).2.symm
  · rfl
  · exact (value_at (Full.flip one h) x).2.trans (congrFun (flip_flip one g) (.inl x))
set_option maxRecDepth 20000 in
theorem spent_seen (t : Whole G) (h : ¬ Full N fun z => t (.inr z)) :
    1 ≤ ∑ c ∈ (spots G N.home), fixed t (spentAt c) True := by
  have go (c : Spot' G) (f) (mem : c ∈ spots G N.home) (e : (spotIn c).1 = some f) (sp : (str (fun z => t (.inr z)) f).Spent (modulus (spotIn c).2)) :
      1 ≤ ∑ c ∈ (spots G N.home), fixed t (spentAt c) True := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun c => fixed t (spentAt c) True) (fun _ _ => zero_le) mem)
    unfold spentAt; rw [e]
    show 1 = PMF.pure ((str (fun z => t (.inr z)) f).Spent (modulus (spotIn c).2)) True
    rw [eq_true sp, PMF.pure_apply_self]
  simp only [Full, not_and_or, not_forall, not_not] at h
  obtain ⟨rk, a, b, u, b', f, n, e, sp⟩ | ⟨k, v, p, b', n, sp⟩ := h
  · exact go (.inl (rk, a, b, u, b')) f (mem_spots rk (u, b') (n.1 a List.mem_cons_self) (n.1 b (List.mem_cons_of_mem _ List.mem_cons_self))) e sp
  · exact go (.inr ((k, v), p.1, p.2, b')) _ (mem_spots' (k, v) b' (n.1 _ List.mem_cons_self) (n.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl sp
theorem swaps : Swaps := fun G V N hG hN P => by
  have one := oneToOne G V N hG hN
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  let _ (i) : Fintype {z // groupOf N z = i} := .ofFinite _
  obtain ⟨rd, still, rl, rr, turn⟩ := Turn.turns Ora.law (groupOf N) (flipped N) (flip_flip one) fun _ _ z => flip_near one z
  have : ∀ z, Countable (Two Ora.Ans (Slot.Ans G) z) := fun z => by cases z <;> infer_instance
  rw [← lazy_left, ← lazy_right]
  refine (turn _).symm.trans_le ((lazy_le_sum (slotLaw G) (insertNone (spots G N.home)) _
    (fun c => c.elim ((P.via (onRight N)).via fun z => castR z <$> call (placeR z)) spentAt) 0 _ fun t => ?_).trans ?_)
  · rw [add_zero, sum_insertNone]
    by_cases h : Full N fun z => t (.inr z)
    · exact (congrArg (· True) (same_run one still t (rl t) (rr t) h P)).trans_le le_self_add
    · exact (PMF.coe_le_one _ _).trans (le_add_left (spent_seen t h))
  · rw [add_zero, sum_insertNone]
    exact add_le_add le_rfl ((sum_le_card_nsmul _ _ (.ofReal (1 / 2 ^ 4000)) fun c _ => spent_le c).trans (few_spots hG N.home))
end MoulinHelped.Sealed.OnBytes
