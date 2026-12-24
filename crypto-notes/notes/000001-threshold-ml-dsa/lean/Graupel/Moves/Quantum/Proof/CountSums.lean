import Graupel.Adaptive.Quantum.Proof.After.CountBase
import Graupel.Moves.Quantum.Proof.LowerPlan
/-! # Across resharing with calls in superposition: the calls of the layer toSign -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_then costs_add costs_le costs_each costs_drawn costs_ite costs_elim)
open Graupel.Falls.Wide.Steady (weigh_elim weigh_ite weigh_cell)
variable {L : Line} {Z Y σ : Type} {R : Z → Type}
attribute [local irreducible] each

/-! ## The tables of resharing -/
namespace Deal
/-- A bound on the dealers of the run rid that are not corrupted. -/
def Record.dealersAt (r : Record L) (rid : Digest) : ℕ := (r.runs rid).elim 128 fun y => #(r.fallen y.q.old)ᶜ
/-- The same for all runs. Each such dealer may cost one read when it is corrupted. -/
def Record.dealers (r : Record L) : ℕ := (r.names.map r.dealersAt).sum
namespace Count
theorem at_le (r : Record L) (rid) : r.dealersAt rid ≤ 128 := by
  unfold Record.dealersAt; cases r.runs rid
  exacts [le_rfl, (card_le_univ _).trans_eq (Fintype.card_fin _)]
theorem at_update {r r' : Record L} {rid y} (u : r'.runs = update r.runs rid (some y)) (f : r'.fallen = r.fallen)
    (h : ∀ x ∈ r.runs rid, x.q = y.q) : (r.names.map r'.dealersAt).sum ≤ r.dealers := by
  refine List.sum_le_sum fun a _ => ?_
  by_cases c : a = rid
  · subst c
    cases v : r.runs a with
    | none => exact (at_le ..).trans (by simp [Record.dealersAt, v])
    | some x => simp [Record.dealersAt, u, f, v, h x v]
  · simp [Record.dealersAt, u, f, update_of_ne c]
theorem dealers_kept {r : Record L} {rid y held lists n} (h : ∀ x ∈ r.runs rid, x.q = y.q) :
    (⟨update r.runs rid (some y), r.names, held, r.fallen, lists⟩ : Record L).dealers ≤ r.dealers + n :=
  (at_update (r' := ⟨_, r.names, held, _, lists⟩) rfl rfl h).trans (Nat.le_add_right ..)
variable (T : Table) (cell : (z : Cell L) → Prog Z R z.Ans)
theorem dealers_serve (flood y r s) {n : ℕ} (l : ¬ y.reads → 128 ≤ n) :
    Leaves (fun a => a.2.1.fallen = r.fallen ∧ a.2.1.dealers ≤ r.dealers + n) (serve T cell flood y (r, s)) := by
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases y with
  | join rid q =>
    show (ite _ _ _ : Record L).fallen = _ ∧ (ite _ _ _ : Record L).dealers ≤ _
    split_ifs with c; swap; · exact ⟨rfl, Nat.le_add_right ..⟩
    refine ⟨rfl, le_trans ?_ (Nat.add_comm ..).le⟩
    exact Nat.add_le_add ((at_le ..).trans (l nofun)) (at_update (r := r) rfl rfl (by simp [c.1]))
  | keep rid i name =>
    simp only [serve]; split
    · split_ifs <;> exact ⟨rfl, Nat.le_add_right ..⟩
    · exact ⟨rfl, Nat.le_add_right ..⟩
  | _ =>
    simp only [serve]
    repeat' first
      | exact ⟨rfl, Nat.le_add_right ..⟩
      | (refine ⟨rfl, dealers_kept ?_⟩; simp [*])
      | refine leaves_map _ fun _ => ?_
      | refine any fun _ => ?_
      | split
variable {cell} {w : Z → ℕ} {e : ℕ} (h : ∀ z, Whole.Costs w (cell z) e)
include h
theorem costs_serve (f : Weights → PMF Values) (y ρ) :
    Whole.Costs w (serve T cell (some fun v => sample (f v)) y ρ) (if y.reads then e else 128 * e) := by
  obtain ⟨r, s⟩ := ρ
  have one (rid j i known) : Whole.Costs w (s.stream cell rid j i known) e := costs_elim (costs_map (h _)) fun _ => trivial
  cases y <;> simp only [serve, Call.reads, Bool.false_eq_true, if_false, if_true, Option.isSome_some]
  case join => trivial
  case keep => split <;> trivial
  case point => exact costs_ite (fun _ => costs_map (one ..)) trivial
  case blinds => exact costs_ite (fun _ => costs_map (costs_elim (h _) fun _ => trivial)) trivial
  all_goals split; swap; trivial; refine costs_ite (fun _ => ?_) trivial
  · exact costs_map (costs_each fun _ => costs_ite (fun _ => one ..) trivial)
  · exact costs_map (costs_each fun _ => costs_ite (fun _ => one ..) trivial)
  · cases s.lists _
    · exact costs_le (m := 0) (costs_each (n := 0) fun _ => Whole.costs_sample _) (fun _ _ _ => trivial) (by simp)
    · trivial
theorem spent_fall {r : Record L} {m : Seat L} (c : m.2 ∉ r.fallen m.1) : ∀ (l : List Digest) s k n, e * (l.map r.dealersAt).sum + k ≤ n →
    Spent w (l.foldlM (Stock.fit T cell r m) s) n fun _ j => e * (l.map (r.fall m).dealersAt).sum + k ≤ j
  | [], _, _, _, u => u
  | a :: l, s, k, n, u => by
    have one : ∃ b, Whole.Costs w (s.fit T cell r m a) (e * b) ∧ b + (r.fall m).dealersAt a ≤ r.dealersAt a := by
      unfold Stock.fit Record.dealersAt
      show ∃ b, _ ∧ b + (r.runs a).elim _ _ ≤ _
      cases r.runs a with
      | none => exact ⟨0, trivial, by simp⟩
      | some y =>
        by_cases v : m.1 = y.q.old
        · refine ⟨1, ?_, ?_⟩
          · dsimp only
            repeat' split
            all_goals first | trivial | exact costs_map ((h _).mono (by simp))
          · have := card_compl_add_card (insert m.2 (r.fallen m.1)); have := card_compl_add_card (r.fallen m.1)
            simp only [Option.elim, Record.fall, ← v, update_self]
            rw [card_insert_of_notMem c] at *; omega
        · refine ⟨0, ?_, by simp [Record.fall, update_of_ne (Ne.symm v)]⟩
          dsimp only; rw [if_neg fun u => v u.1]
          split <;> trivial
    obtain ⟨b, p, q⟩ := one
    have := Nat.mul_le_mul_left e q
    simp only [List.foldlM_cons, List.map_cons, List.sum_cons, Nat.mul_add] at u this ⊢
    exact (spent_of p (leaves_true _) (by omega) fun _ _ _ v => v).bind fun s j v =>
      (spent_fall c l s (e * (r.fall m).dealersAt a + k) j (by omega)).mono fun _ _ _ => by omega
end Count
end Deal

namespace Sums.Steady.Count
/-- Weights on the requests for sums: d for an oracle, s for a read after a corruption, and g for any other request. -/
def rate (d s g : ℕ) : Call L → ℕ | .ora _ => d | .look _ => s | .deal y => if y.reads then s else g | _ => g
/-- The unlock strings that entered a sum, of parties that are not corrupted. -/
def strings (t : Tries L Y) : ℕ := t.taken.countP fun z => z.u = .unlock ∧ z.j ∉ t.deal.fallen z.c
theorem take_le {t t' : Tries L Y} {H f} (h : t.take H f = some t') (l : ((f.flatMap fun g => H.toList.map g).countP (·.u = .unlock)) ≤ 128) :
    t'.deal = t.deal ∧ strings t' ≤ strings t + 128 := by
  unfold Tries.take at h; dsimp only at h; split_ifs at h; cases h
  refine ⟨rfl, ?_⟩
  simp only [strings, List.countP_append]
  rw [Nat.add_comm]
  exact Nat.add_le_add_left ((List.countP_mono_left fun _ _ u => by simpa using (of_decide_eq_true u).1).trans l) _
theorem few (H : Finset Party) (f : Party → Place L) : ((H.toList.map f).countP (·.u = .unlock)) ≤ 128 :=
  List.countP_le_length.trans (by simpa using card_le_univ H)
theorem take_one {t t' : Tries L Y} {H f} (h : t.take H [f] = some t') : t'.deal = t.deal ∧ strings t' ≤ strings t + 128 :=
  take_le h (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using few H f)
theorem take_two {t t' : Tries L Y} {H f f'} (h : t.take H [f, f'] = some t') (no : ∀ j, (f j).u ≠ .unlock) :
    t'.deal = t.deal ∧ strings t' ≤ strings t + 128 := by
  refine take_le h ?_
  have : (H.toList.map f).countP (·.u = .unlock) = 0 := List.countP_eq_zero.2 fun z m => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; simp [no j]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append, this, Nat.zero_add] using few H f'
theorem strings_fall (t : Tries L Y) {i : Seat L} (h : i.2 ∉ t.deal.fallen i.1) :
    (t.taken.countP fun z => z.u = .unlock ∧ (z.c, z.j) = i) + strings { t with deal := t.deal.fall i } = strings t := by
  unfold strings; dsimp only
  induction t.taken with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨c, j⟩ := i
    simp only [List.countP_cons, Deal.Record.fall] at ih ⊢
    by_cases a : z.u = .unlock <;> by_cases b : z.c = c <;> by_cases b' : z.j = j <;> simp [a, b, b', h] at ih ⊢ <;> omega
variable (E : Evaluator) (T : Table) (d s g e : ℕ)
/-- The requests for a coin and for the four sums. -/
def Plain : Call L → Prop | .more .. | .moment _ | .tell .. | .seal .. | .lock .. => True | _ => False
theorem strings_serve (c : Code R L Y σ) (x : Call L) (a : Plain x) (t h) :
    Leaves (fun r => r.2.1.deal = t.deal ∧ strings r.2.1 ≤ strings t + 128) (c.serve E T x (t, h)) := by
  have no : t.deal = t.deal ∧ strings t ≤ strings t + 128 := ⟨rfl, Nat.le_add_right ..⟩
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z | y <;> first | exact a.elim | simp only [Code.serve]
  · split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => no, no]
  all_goals
    split; swap; exact no
    split; swap; exact no
    rename_i u
  · split_ifs; swap; · exact no
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
    exact (take_two u fun _ h => nomatch h :)
  · split_ifs; · exact no
    exact leaves_map _ fun _ => (take_one u :)
  · exact leaves_map _ fun _ => (take_two u fun _ h => nomatch h :)
  · split_ifs; · exact no
    exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => (take_one u :)
theorem costs_serve (x : Call L) (a : Plain x) (y) :
    Whole.Costs (sided (Signer.Call.rate d s g) e) ((calling E T).serve E T x y) (35 * d + g) := by
  obtain ⟨t, h⟩ := y
  have up (z) : Whole.Costs (sided (Signer.Call.rate d s g) e) ((calling (L := L) E T).up z) d := costs_call _ le_rfl
  have one (x) (o : Signer.Call.rate d s g x ≤ g) : Whole.Costs (sided (Signer.Call.rate d s g) e) (below (L := L) x) g := costs_call _ o
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z | y <;> first | exact a.elim | simp only [Code.serve]
  · split_ifs
    swap; · trivial
    refine costs_le (costs_map (one _ le_rfl)) (fun _ => costs_add (up ..) fun _ => costs_map (costs_each fun _ =>
      costs_add (up ..) fun _ => up ..)) ?_
    have := nb.2; nlinarith
  all_goals
    repeat' split
    any_goals trivial
  · refine costs_le (n := g) (costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl))
      (fun _ => costs_add (costs_add (up ..) fun _ => costs_add (up ..) (m := 0) fun _ => trivial) fun _ => costs_add (m := 0)
        (costs_add (costs_each fun _ => up ..) fun _ => costs_map (costs_each fun _ => costs_map (up ..))) fun _ => trivial) (by omega)
  · exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
  · exact costs_then (costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl)) (by omega)
  · exact costs_le (costs_each fun _ => up ..) (fun _ => costs_map (costs_drawn fun _ => costs_add (m := 0) (one _ le_rfl) fun _ =>
      costs_drawn fun _ => costs_drawn fun _ => trivial)) (by omega)
theorem costs_fetch (i : Seat L) : ∀ (l : List (Place L)) (h : Held L), Whole.Costs (sided (Signer.Call.rate d s g) e) (l.foldlM (fetch i) h)
    (s * l.countP fun z => z.u = .unlock ∧ (z.c, z.j) = i)
  | [], _ => trivial
  | z :: l, h => by
    rw [List.foldlM_cons, List.countP_cons]
    refine costs_le (n := if z.u = .unlock ∧ (z.c, z.j) = i then s else 0) ?_ (fun h => costs_fetch i l h) (by
      by_cases c : z.u = .unlock ∧ (z.c, z.j) = i <;> simp [c, Nat.mul_add, Nat.add_comm])
    unfold fetch
    split; swap; · trivial
    split_ifs with c u
    exacts [costs_map (costs_call _ le_rfl), absurd ⟨rfl, c⟩ u, trivial, trivial]
/-- The price of the strings that may still be fetched, and of the bytes of dealers that may still be read. -/
def owed (s e : ℕ) (t : Tries L Y) : ℕ := s * strings t + e * t.deal.dealers
theorem spent_summing (x : Call L) (y : Summing L) (k j : ℕ) (r : owed s e y.1 + k + rate d e (35 * d + g + 128 * s + 256 * e) x ≤ j) :
    Spent (sided (Signer.Call.rate d s g) e) (summing E T x y) j fun r m => owed s e r.2.1 + k ≤ m := by
  obtain ⟨t, h⟩ := y
  have cell' (z) : Whole.Costs (sided (Signer.Call.rate d s g) e) (cell (L := L) z) e := costs_call _ le_rfl
  have old (x : Call L) (a : Plain x) (r : owed s e t + k + (35 * d + g + 128 * s + 256 * e) ≤ j) :
      Spent (sided (Signer.Call.rate d s g) e) ((calling E T).serve E T x (t, h)) j fun r m => owed s e r.2.1 + k ≤ m :=
    spent_of (costs_serve E T d s g e x a _) (strings_serve E T _ x a t h) (by omega) fun r m u v => by
      have := Nat.mul_le_mul_left s u.2; rw [Nat.mul_add] at this; unfold owed at *; rw [u.1]; omega
  cases x
  case ora z => exact ⟨(Nat.le_add_left ..).trans r, fun _ => show owed s e t + k ≤ j - d by have : owed s e t + k + d ≤ j := r; omega⟩
  case look z =>
    refine Spent.map (spent_of (c := e) ?_ (leaves_true _) ((Nat.le_add_left ..).trans r) fun _ m _ (v : j ≤ m + e) =>
      show owed s e t + k ≤ m by have : owed s e t + k + e ≤ j := r; omega)
    exact costs_ite (fun _ => costs_map (costs_elim (costs_call _ le_rfl) fun _ => trivial)) trivial
  case fall i =>
    have r : owed s e t + k ≤ j := (Nat.le_add_right ..).trans r
    show Spent _ ((calling E T).serve E T (.fall i) (t, h) >>= _) _ _
    simp only [Code.serve]
    split_ifs with c
    swap; · exact r
    have := congrArg (s * ·) (strings_fall t c.1)
    simp only [Nat.mul_add, owed] at this r
    refine Spent.bind (Spent.map fun v _ => ?_)
      (P := fun r n => r.1.isSome ∧ r.2.1 = { t with deal := t.deal.fall i } ∧ e * (t.deal.fall i).dealers + (s * strings t + k) ≤ n) ?_
    · exact (Deal.Count.spent_fall T cell' c.1 _ h.stock (s * strings t + k) j (show e * t.deal.dealers + _ ≤ j by omega)).bind
        fun _ _ u => ⟨rfl, rfl, u⟩
    · rintro ⟨a, _, b⟩ n ⟨u, rfl, l⟩
      rw [if_pos u]
      exact Spent.map (spent_of (costs_fetch d s g e i t.taken _) (leaves_true _) (by omega) fun _ m _ v =>
        show s * strings { t with deal := t.deal.fall i } + e * (t.deal.fall i).dealers + k ≤ m by omega)
  case deal y =>
    have r : owed s e t + k + (if y.reads then e else 35 * d + g + 128 * s + 256 * e) ≤ j := r
    refine Spent.map (Spent.map (spent_of (Deal.Count.costs_serve T cell' (fun _ => Deal.flooding) y _)
      (Deal.Count.dealers_serve T cell _ y t.deal h.stock (n := if y.reads then 0 else 128) fun c => (if_neg c).ge)
      (by split_ifs at r ⊢ <;> omega) fun a m u v => ?_))
    have := Nat.mul_le_mul_left e u.2
    show s * strings { t with deal := a.2.1 } + e * a.2.1.dealers + k ≤ m
    rw [show strings { t with deal := a.2.1 } = strings t by simp only [strings, u.1]]
    rw [Nat.mul_add] at this; unfold owed at r; split_ifs at r v this <;> omega
  all_goals simp only [summing]; exact old _ (by trivial) r
open Graupel.Adaptive.After.Steady.Count
variable (L) (E : Evaluator) (S : Source)
/-- What the steps of toSign cost, with the weight e on private calls. -/
theorem funded_toSign (d s g e : ℕ) : ∃ Inv ψ, Funded (toSign L E S)
    (After.rate (rate d e (35 * d + g + 128 * s + 256 * e)) (35 * d + g + 128 * s + 256 * e))
    (sided (After.rate (Signer.Call.rate d s g) g) e) Inv ψ (3 * d) 0 := by
  refine funded_through (φ := fun y : Table × Summing L => owed s e y.2.1) (φ₀ := fun y : Table × Summing L => owed s e y.2.1) (by omega)
    (fun i k => ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ _ _ =>
      show s * 0 + e * 0 + k ≤ 3 * d + k - d - d - d by omega⟩⟩⟩)
    (fun x y k j r => Spent.map (spent_summing E _ d s g e x y.2 k j r)) (fun x y k j r => ?_) (fun _ _ => le_rfl) fun _ _ => le_rfl
  split_ifs
  exacts [Spent.map (spent_summing E _ d s g e x y.2 k j r), (Nat.le_add_right ..).trans r]
theorem profile_toSign : (toSign L E S).Profile (Moves.Steady.middle S) (After.Steady.lowest S) (max · 1) := by
  have host : Keeps looks Signer.Call.isOra (max · 1) fun x (s : Table × Summing L) => (fun r => (r.1, s.1, r.2)) <$> summing E s.1 x s.2 := by
    rintro (z | _ | _ | _ | _ | _ | _ | z | y) ⟨T, t, h⟩ hx <;> try cases hx
    · exact ⟨below (.ora z), Functor.map_map .., fun k => weigh_below rfl (le_max_left ..)⟩
    · exact ⟨_, Functor.map_map .., fun k => weigh_ite (weigh_map _ (weigh_elim (weigh_cell (le_max_right ..)) fun _ => trivial)) trivial⟩
    · have one {α : Type} {b : Prop} [Decidable b] {p : Below L α} (u : ∀ k, Weigh Signer.Call.isOra k p (max k 1)) :
          ∃ f : Below L (Option α), (if b then (some ·, t.deal, h.stock) <$> p else pure (none, t.deal, h.stock)) = (·, t.deal, h.stock) <$> f ∧
            ∀ k, Weigh Signer.Call.isOra k f (max k 1) := by
        split_ifs
        exacts [⟨some <$> p, (Functor.map_map some (·, t.deal, h.stock) p).symm, fun k => weigh_map _ (u k)⟩, ⟨pure none, rfl, fun _ => trivial⟩]
      have : ∃ f, Deal.serve T cell (some fun _ => sample Deal.flooding) y (t.deal, h.stock) = (·, t.deal, h.stock) <$> f ∧
          ∀ k, Weigh Signer.Call.isOra k f (max k 1) := by
        cases y <;> try cases hx
        exacts [one fun k => weigh_map _ (weigh_cell (le_max_right ..)), one fun k => weigh_elim (weigh_cell (le_max_right ..)) fun _ => trivial]
      obtain ⟨f, u, v⟩ := this
      refine ⟨f, ?_, v⟩
      show _ <$> _ <$> _ <$> Deal.serve T cell (some fun _ => sample Deal.flooding) y (t.deal, h.stock) = _
      simp only [u, Functor.map_map]
  refine profile_through host fun x s hx => ?_
  beta_reduce; split_ifs
  exacts [host x s hx, ⟨pure _, rfl, fun _ => trivial⟩]
end Sums.Steady.Count
end Graupel.Reshare.Moves
