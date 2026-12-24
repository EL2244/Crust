import SpongeKem.RouteSplit
/-! While no noted answer starts an input of J, no point is asked on both sides. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
variable {u : List Big} {v w c e : Rat} {α : Type} {tr js zs : List Bytes} {s : Two} {nk n n' : Nat}

/-- tr: noted answers; js: starts of inputs that the wrapper gave to the table; zs: seeds of implicit rejection. -/
structure Sound (tr js zs : List Bytes) (s : Two) : Prop where
  h : ∀ x : J, look s.1 (.h x.1) ≠ none → x.1.take 64 ∈ tr
  j : ∀ x : J, look s.2 x ≠ none → x.1.length = 33 ∨ x.1.take 32 ∈ zs ∨ x.1.take 64 ∈ js
  apart : ∀ y ∈ tr, y.length = 64 ∧ y.take 32 ∉ zs ∧ y ∉ js
  noted : ∀ x b, x.length = 2592 → look s.1 (.h x) = some b → bytesOf b.y ∈ tr
theorem Sound.far (h : Sound tr js zs s) {x : Bytes} (m : x.take 64 ∈ tr) : ¬ (x.length = 33 ∨ x.take 32 ∈ zs ∨ x.take 64 ∈ js) := by
  obtain ⟨a, b, c⟩ := h.apart _ m
  rw [List.length_take] at a
  rw [List.take_take] at b
  exact fun k => k.elim (by omega) fun k => k.elim b c
theorem look_cons {X A : Type} [DecidableEq X] {t : Table X A} {p q : X} {a b : A} (h : look ((p, a) :: t) q = some b) :
    p = q ∧ a = b ∨ look t q = some b := by
  simp only [look] at h
  split at h
  · exact .inl ⟨‹_›, Option.some.inj h⟩
  · exact .inr h
theorem look_cons' {X A : Type} [DecidableEq X] {t : Table X A} {p q : X} {a : A} (h : look ((p, a) :: t) q ≠ none) : p = q ∨ look t q ≠ none := by
  obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 h
  exact (look_cons e).imp (·.1) fun k => by rw [k]; nofun
/-- A new point on the side of H. -/
theorem Sound.left (h : Sound tr js zs s) {p b} (k : ∀ x, p = .h x → (JPt (pt x) → x.take 64 ∈ tr) ∧ (x.length = 2592 → bytesOf b.y ∈ tr)) :
    Sound tr js zs ((p, b) :: s.1, s.2) :=
  ⟨fun x a => (look_cons' a).elim (fun e => (k _ e).1 x.2) (h.h x), h.j, h.apart,
    fun x y l a => (look_cons a).elim (fun e => e.2 ▸ (k _ e.1).2 l) (h.noted x y l)⟩
theorem Sound.right (h : Sound tr js zs s) {x : J} {b} (k : x.1.length = 33 ∨ x.1.take 32 ∈ zs ∨ x.1.take 64 ∈ js) :
    Sound tr js zs (s.1, (x, b) :: s.2) := ⟨h.h, fun y a => (look_cons' a).elim (fun e => e ▸ k) (h.j y), h.apart, h.noted⟩
theorem Sound.note (h : Sound tr js zs s) {y} (k : y.length = 64 ∧ y.take 32 ∉ zs ∧ y ∉ js) : Sound (y :: tr) js zs s :=
  ⟨fun x a => .tail _ (h.h x a), h.j, List.forall_mem_cons.2 ⟨k, h.apart⟩, fun x b l a => .tail _ (h.noted x b l a)⟩
theorem Sound.seed (h : Sound tr js zs s) {z} (k : z ∉ tr.map (·.take 32)) : Sound tr js (z :: zs) s :=
  ⟨h.h, fun x a => (h.j x a).imp_right (Or.imp_left (.tail _)), fun y m => ⟨(h.apart y m).1, fun a => (List.mem_cons.1 a).elim
    (fun e => k (List.mem_map.2 ⟨y, m, e⟩)) (h.apart y m).2.1, (h.apart y m).2.2⟩, h.noted⟩
theorem Sound.own (h : Sound tr js zs s) {y} (k : y ∉ tr) : Sound tr (y :: js) zs s :=
  ⟨h.h, fun x a => (h.j x a).imp_right (Or.imp_right (.tail _)), fun z m => ⟨(h.apart z m).1, (h.apart z m).2.1,
    fun a => (List.mem_cons.1 a).elim (fun e => k (e ▸ m)) (h.apart z m).2.2⟩, h.noted⟩

theorem lazy_le {X : Type} [DecidableEq X] {t : Table X Big} {p : X} {F : Big × Table X Big → Rat} (h : ∀ b, look t p = some b → F (b, t) ≤ c)
    (h' : look t p = none → ((unif u).E fun b => F (b, (p, b) :: t)) ≤ c) : (lazy u t p).E F ≤ c := by
  cases e : look t p with
  | some b => rw [E_lazy_some e]; exact h b e
  | none => rw [E_lazy_none e]; exact h' e
/-- A call on the side of J, for an input that starts with no noted answer. -/
theorem right_le {φ : α → Two → Rat} (h : Sound tr js zs s) {x : J} {k} (a : x.1.length = 33 ∨ x.1.take 32 ∈ zs ∨ x.1.take 64 ∈ js) (c0 : 0 ≤ c)
    (hk : ∀ y l, Sound tr js zs (s.1, l) → Val u φ (k y) (s.1, l) ≤ c) : Val u φ (.ask (.inr x) k) s ≤ c := by
  rw [Val, if_neg fun m => h.far (h.h x m) a]
  exact lazy_le (fun _ _ => hk _ _ h) fun _ => E_le_const _ c0 fun _ _ => hk _ _ (h.right a)
theorem idle_run {φ : α → Two → Rat} {p : α → Prop} (c0 : 0 ≤ c) {T : TP α} (hA : Asks (Idle zs) T) (hp : All p T) : ∀ s, Sound tr js zs s →
    (∀ a t, p a → Sound tr js zs t → (∀ q, look t.1 (.key q) = look s.1 (.key q)) → φ a t ≤ c) → Val u φ T s ≤ c := by
  induction T with
  | ret a => exact fun s h k => k a s hp h fun _ => rfl
  | coin d f ih => exact fun s h k => E_le_const _ c0 fun b _ => ih b (hA b) (hp b) s h k
  | ask q f ih =>
    intro s h k
    have i := hA.1
    cases q with
    | inr x => exact right_le h (i.imp_right .inl) c0 fun y l m => ih y (hA.2 y) (hp y) _ m k
    | inl q =>
      rw [Val, if_neg fun ⟨x, a, _⟩ => by subst a; exact i.1 x.2]
      refine lazy_le (fun _ _ => ih _ (hA.2 _) (hp _) s h k) fun _ => E_le_const _ c0 fun b _ =>
        ih _ (hA.2 _) (hp _) _ (h.left fun x a => by subst a; exact ⟨(absurd · i.1), (absurd · i.2)⟩) fun a t x y z => k a t x y fun r => ?_
      rw [z, look, if_neg fun a => by subst a; exact i]

theorem fresh_le {F : Big → Rat} (bad : Big → Prop) (h1 : ∀ b, F b ≤ 1) (h : ∀ b, ¬ bad b → F b ≤ c) (c0 : 0 ≤ c)
    (he : (unif u).E (fun b => ind (decide (bad b))) ≤ e) : (unif u).E F ≤ e + c := by
  refine Rat.le_trans (E_mono _ (g := fun b => ind (decide (bad b)) + c) fun b => ?_) ?_
  · have := h1 b
    by_cases k : bad b
    · rw [decide_eq_true k, ind_true]; grind
    · rw [decide_eq_false k, ind_false, Rat.zero_add]; exact h b k
  · rw [E_add]
    exact Rat.le_trans (Rat.add_le_add_right.2 he) (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl))
theorem either_le {p q : Big → Prop} {i : DecidablePred p} {j : DecidablePred q} {k : ∀ b, Decidable (p b ∨ q b)}
    (h : (unif u).E (fun b => ind (@decide (p b) (i b))) ≤ c)
    (h' : (unif u).E (fun b => ind (@decide (q b) (j b))) ≤ e) : (unif u).E (fun b => ind (@decide (p b ∨ q b) (k b))) ≤ c + e := by
  refine Rat.le_trans (E_mono _ fun b => ?_) (Rat.le_trans (le_of_eq' (E_add ..))
    (Rat.le_trans (Rat.add_le_add_right.2 h) (Rat.add_le_add_left.2 h')))
  by_cases a : p b <;> by_cases a' : q b <;> simp only [a, a', decide_true, decide_false, or_true, or_false, ind_true, ind_false] <;> decide +kernel
theorem list_le {f : Big → Bytes} (h : ∀ z, (unif u).E (fun b => ind (decide (f b = z))) ≤ w) (l : List Bytes) :
    (unif u).E (fun b => ind (@decide (f b ∈ l) (propDecidable _))) ≤ l.length * w := by
  induction l with
  | nil => simp [E_zero]
  | cons z l ih =>
    simp only [List.mem_cons]
    refine Rat.le_trans (either_le (h z) ih) (le_of_eq' ?_)
    rw [List.length_cons, Rat.natCast_add]; grind

/-- What is still at stake, with n answers to note and n' inputs to give to the table. -/
def cost (v w : Rat) (a b : Nat) : Rat := a * v + b * w
def stake (v w : Rat) (nk n n' : Nat) (tr js zs : List Bytes) : Rat := cost v w (n * (js.length + n')) (n * nk + (nk - zs.length) * tr.length)
theorem cost_add (a b a' b' : Nat) : cost v w a b + cost v w a' b' = cost v w (a + a') (b + b') := by
  simp only [cost, Rat.natCast_add]; grind
variable (h : 0 ≤ v ∧ 0 ≤ w)
include h
theorem cost_le {a b a' b' : Nat} (k : a ≤ a') (k' : b ≤ b') : cost v w a b ≤ cost v w a' b' :=
  Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 k) h.1))
    (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 k') h.2))
theorem stake_nn : 0 ≤ stake v w nk n n' tr js zs :=
  Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg h.1) (Rat.mul_nonneg Rat.natCast_nonneg h.2)
theorem stake_le {m m' js'} (k : n ≤ m) (k' : js.length + n' ≤ js'.length + m') : stake v w nk n n' tr js zs ≤ stake v w nk m m' tr js' zs :=
  cost_le h (Nat.mul_le_mul k k') (Nat.add_le_add_right (Nat.mul_le_mul_right _ k) _)
theorem stake_note (k : zs.length ≤ nk) (y) :
    js.length * v + zs.length * w + stake v w nk n n' (y :: tr) js zs ≤ stake v w nk (n + 1) n' tr js zs :=
  Rat.le_trans (le_of_eq' (cost_add ..)) (cost_le h (by rw [Nat.succ_mul]; omega) (by rw [List.length_cons, Nat.succ_mul, Nat.mul_succ]; omega))
theorem stake_seed (k : zs.length < nk) (z) : tr.length * w + stake v w nk n n' tr js (z :: zs) ≤ stake v w nk n n' tr js zs := by
  rw [show tr.length * w = cost v w 0 tr.length by simp [cost], stake, cost_add]
  refine cost_le h (by omega) ?_
  rw [show nk - zs.length = nk - (z :: zs).length + 1 by rw [List.length_cons]; omega, Nat.succ_mul]; omega
end Threshold.Moulin.Ora.Rt
