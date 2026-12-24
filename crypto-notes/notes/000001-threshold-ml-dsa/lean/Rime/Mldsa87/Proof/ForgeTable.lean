import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.ReprogramWhole
import Common.Tools.Prog
import Rime.Proof.Tools.BoxSpec
open Common.Hop Common.Reprogram
noncomputable section
namespace Rime.Mldsa87.End
open Classical Function Shared.Games Common
variable {β : Type}
abbrev Pt := Dig × Dig
abbrev Rows := B 1024 → Out
def msgAt (c : Pt) : Bytes := c.1.bytes ++ format [] c.2.bytes
def rowAt (c : Dig × B 1024) : Bytes := c.1.bytes ++ c.2.bytes
theorem len {n : ℕ} (x : B n) : x.bytes.length = n := by simp [B.bytes]
theorem msg_len (c : Pt) : (msgAt c).length = 130 := by simp [msgAt, format, len]
theorem row_len (c : Dig × B 1024) : (rowAt c).length = 1088 := by simp [rowAt, len]
theorem msg_inj : Injective msgAt := fun c c' e => by
  obtain ⟨a, b⟩ := List.append_inj e ((len _).trans (len _).symm)
  exact Prod.ext (List.ofFn_injective a) (List.ofFn_injective (List.append_cancel_left (as := [0, 0]) b))
theorem row_inj : Injective rowAt := fun c c' e => by
  obtain ⟨a, b⟩ := List.append_inj e ((len _).trans (len _).symm)
  exact Prod.ext (List.ofFn_injective a) (List.ofFn_injective b)
theorem bytes_of {n : ℕ} {y : Bytes} (h : y.length = n) : ∃ x : B n, x.bytes = y := by
  subst h; exact ⟨y.get, List.ofFn_get y⟩
theorem row_of {y : Bytes} (h : y.length = 1088) : ∃ c, rowAt c = y := by
  obtain ⟨a, ha⟩ := bytes_of (n := 64) (y := y.take 64) (by simp [h])
  obtain ⟨b, hb⟩ := bytes_of (n := 1024) (y := y.drop 64) (by simp [h])
  exact ⟨(a, b), by rw [rowAt, ha, hb, List.take_append_drop]⟩
abbrev Sorted := (Bytes ⊕ Pt) ⊕ (_ : Dig) × B 1024
def sort (y : Bytes) : Sorted :=
  @dite _ (∃ c, rowAt c = y) (propDecidable _) (fun h => .inr ⟨h.choose.1, h.choose.2⟩) fun _ =>
    @dite _ (∃ c, msgAt c = y) (propDecidable _) (fun h => .inl (.inr h.choose)) fun _ => .inl (.inl y)
def unsort : Sorted → Bytes | .inr c => rowAt (c.1, c.2) | .inl (.inr c) => msgAt c | .inl (.inl y) => y
theorem unsort_sort (y : Bytes) : unsort (sort y) = y := by
  unfold sort; split_ifs with h h'
  exacts [h.choose_spec, h'.choose_spec, rfl]
theorem sort_inj : Injective sort := LeftInverse.injective unsort_sort
theorem sort_row (c : Dig × B 1024) : sort (rowAt c) = .inr ⟨c.1, c.2⟩ := by
  have h : ∃ c', rowAt c' = rowAt c := ⟨c, rfl⟩
  rw [sort, dif_pos h, row_inj h.choose_spec]
theorem sort_msg (c : Pt) : sort (msgAt c) = .inl (.inr c) := by
  have h : ∃ c', msgAt c' = msgAt c := ⟨c, rfl⟩
  rw [sort, dif_neg, dif_pos h, msg_inj h.choose_spec]
  rintro ⟨c', e⟩; have := congrArg List.length e; rw [row_len, msg_len] at this; omega
theorem sort_off {y : Bytes} (h : y.length ≠ 1088) : ∃ z, sort y = .inl z := by
  rw [sort, dif_neg fun ⟨c, e⟩ => h (e ▸ row_len c)]; split_ifs <;> exact ⟨_, rfl⟩
attribute [irreducible] sort

def head (o : Out) : Dig := fun i => o (i.castLE (by decide))
theorem take_head (o : Out) : take 64 o = (head o).bytes := by
  refine List.ext_getElem (by simp only [take, List.length_take, List.length_ofFn, B.bytes]; rfl) fun i h h' => ?_
  simp only [take, B.bytes, List.getElem_take, List.getElem_ofFn]; rfl
def parts : Dig × B 192 ≃ Out := (Fin.appendEquiv 64 192 : (Fin 64 → Fin 256) × (Fin 192 → Fin 256) ≃ (Fin (64 + 192) → Fin 256))
theorem head_parts (d : Dig) (r : B 192) : head (parts (d, r)) = d := funext fun i =>
  Fin.append_left (m := 64) (n := 192) d r i
def pairLaw (A C : Type) [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] : PMF (A × C) := (unif A).bind fun y => (unif C).map (y, ·)
theorem pairLaw_eq (A C : Type) [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] : pairLaw A C = unif (A × C) :=
  ((PMF.bind_pure _).symm.trans (unif_prod PMF.pure)).symm
theorem parts_law : (pairLaw Dig (B 192)).map parts = unif Out := by
  rw [pairLaw_eq]; exact (unif_equiv parts PMF.pure).trans (PMF.bind_pure _)

abbrev Fine := (Bytes ⊕ Dig) ⊕ Pt ⊕ Pt
abbrev Fine.Ans : Fine → Type := Two (Two (fun _ => Out) fun _ => Rows) (Two (fun _ => Dig) fun _ => B 192)
def rowLaw : (z : Bytes ⊕ Dig) → PMF (Two (fun _ => Out) (fun _ => Rows) z) := laws (fun _ => unif Out) fun _ => unif Rows
def Fine.law : (z : Fine) → PMF z.Ans := laws rowLaw (laws (fun _ => unif Dig) fun _ => unif (B 192))
def reading : Sorted → Prog Fine Fine.Ans Out
  | .inr c => .ask (.inl (.inr c.1)) fun f => .ret (f c.2)
  | .inl (.inr c) => .ask (.inr (.inl c)) fun d => .ask (.inr (.inr c)) fun r => .ret (parts (d, r))
  | .inl (.inl y) => .ask (.inl (.inl y)) .ret
theorem via_via {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q) → Prog Q' R' (R x))
    (r' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R β) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
abbrev V₀ : Bytes ⊕ Pt → Type := Two (fun _ => Out) fun _ => Dig × B 192
def ν₀ : (z : Bytes ⊕ Pt) → PMF (V₀ z) := laws (fun _ => unif _) fun _ => pairLaw Dig (B 192)
def glued : (z : Sorted) → Two V₀ (fun _ => Out) z → Out | .inr _, o => o | .inl (.inr _), o => parts o | .inl (.inl _), o => o
def turn : (Bytes ⊕ Pt) ⊕ Dig → (Bytes ⊕ Dig) ⊕ Pt | .inl (.inl y) => .inl (.inl y) | .inl (.inr c) => .inr c | .inr d => .inl (.inr d)
theorem turn_inj : Injective turn := by
  rintro ((a | a) | a) ((b | b) | b) e <;> simp only [turn] at e <;> cases e <;> rfl
theorem unif_any [n : Nonempty β] (i i' : Fintype β) : @unif β i n = @unif β i' n := by rw [Subsingleton.elim i i']
theorem fine (T : Tools) (p : P β) :
    lazy Fine.law (p.via fun y => reading (sort y)) (fun _ => none) = lazy (fun _ => unif Out) p fun _ => none := by
  have a := T.tables.1 Bytes Sorted β (fun _ => Out) (Two V₀ fun _ => Out) (fun _ => unif Out) (laws ν₀ fun _ => unif Out) sort
    (fun y => glued (sort y)) p sort_inj fun y => by
      generalize sort y = z
      rcases z with (y | c) | c
      exacts [PMF.map_id _, parts_law, PMF.map_id _]
  have b := T.tables.2.1 (Bytes ⊕ Pt) Dig β V₀ ν₀ (fun _ => B 1024) (fun _ _ => Out)
    (p.via fun y => glued (sort y) <$> call (sort y))
  have c (i : Fintype Rows) := T.tables.1 ((Bytes ⊕ Pt) ⊕ Dig) ((Bytes ⊕ Dig) ⊕ Pt) β (Two V₀ fun _ => Rows)
    (Two (Two (fun _ => Out) fun _ => Rows) fun _ => Dig × B 192) (laws ν₀ fun _ => @unif _ i _)
    (laws rowLaw fun _ => pairLaw Dig (B 192)) turn
    (fun | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr _, v => v)
    ((p.via fun y => glued (sort y) <$> call (sort y)).via curried) turn_inj
    fun | .inl (.inl _) => PMF.map_id _ | .inl (.inr _) => PMF.map_id _ | .inr _ => (PMF.map_id _).trans (unif_any _ i)
  refine Eq.trans ?_ (((T.tables.2.2.1 (Bytes ⊕ Dig) Pt β _ rowLaw (fun _ => Dig) (fun _ => B 192) (fun _ => unif Dig) (fun _ => unif (B 192))
    _).trans (c _)).trans (b.trans a))
  rw [via_via, via_via, via_via]
  unfold Fine.law
  refine congrFun (congrArg (lazy _) (congrArg (fun r => Prog.via r p) (funext fun y => ?_))) _
  generalize sort y = z
  rcases z with (y | c) | c <;> rfl

variable {Z Q : Type} {V : Z → Type} {R : Q → Type}
theorem fixed_route (g : (z : Z) → V z) {r : (x : Q) → Prog Z V (R x)} (h : ∀ x, NoDraw (r x)) (p : Prog Q R β) :
    fixed g (p.via r) = fixed (fun x => Hop.eval g (r x)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (r x) _).trans (by rw [fixed_eval g (h x), PMF.pure_bind]; exact ih _)
theorem lazy_mono [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  have := lazy_le ν p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
  simpa [lazy_pure] using this
theorem lazy_route [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {r r' : (x : Q) → Prog Z V (R x)} (h : ∀ x, NoDraw (r x))
    (h' : ∀ x, NoDraw (r' x)) (e : ∀ g x, Hop.eval g (r x) = Hop.eval g (r' x)) (p : Prog Q R Bool) :
    lazy ν (p.via r) (fun _ => none) true ≤ lazy ν (p.via r') (fun _ => none) true :=
  lazy_mono ν fun g => by rw [fixed_route g h, fixed_route g h', funext (e g)]
def plant (z : Bytes) (o : Out) (y : Bytes) : P Out := if y = z then pure o else call y
theorem lazy_plant (z : Bytes) (o : Out) (p : P β) (T : Bytes → Option Out) :
    lazy (fun _ => unif Out) p (update T z (some o)) = lazy (fun _ => unif Out) (p.via (plant z o)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    by_cases h : y = z
    · subst h
      have u : update T y (some o) y = some o := update_self ..
      rw [lazy_ask_some k u, ih]
      simp only [Prog.via, plant, if_true]; rfl
    · have e : (Prog.ask y k).via (plant z o) = .ask y fun r => (k r).via (plant z o) := by
        simp only [Prog.via, plant, h, if_false]; rfl
      have u : update T z (some o) y = T y := update_of_ne h ..
      rw [e]
      cases hT : T y with
      | some v => rw [lazy_ask_some _ hT, lazy_ask_some k (u.trans hT), ih]
      | none =>
        rw [lazy_ask_none _ hT, lazy_ask_none k (u.trans hT)]
        exact congrArg _ (funext fun v => by rw [← ih]; exact congrArg _ (by convert (update_comm h (some v) (some o) T).symm))
theorem lazy_plant' {i : DecidableEq Bytes} (z : Bytes) (o : Out) (p : P β) (T : Bytes → Option Out) :
    lazy (fun _ => unif Out) p (@update _ _ i T z (some o)) = lazy (fun _ => unif Out) (p.via (plant z o)) T := by
  convert lazy_plant z o p T
end Rime.Mldsa87.End
