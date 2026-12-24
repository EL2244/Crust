import Selection.Proof.Ratio.Log
import Selection.Spec.Seeds.Ideal
/-! The mean number of distinct calls outside a given list. -/
namespace Selection.Sdith
open Faest Ratio
open Faest.Prog hiding pure bind
variable {κ n : Nat} {O : Sig} {α β : Type}

theorem nodup_eraseDups [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ k ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      simp at h; omega

theorem length_eraseDups_le [BEq α] [LawfulBEq α] {l l' : List α} (h : ∀ a ∈ l, a ∈ l') :
    l.eraseDups.length ≤ l'.length :=
  (nodup_eraseDups l).length_le_of_subset fun a ha => h a (List.mem_eraseDups.1 ha)

def outside (M Q : List (Call κ n)) : Nat := (Q.filter (· ∉ M)).eraseDups.length

theorem outside_nil (Q : List (Call κ n)) : outside [] Q = Q.eraseDups.length := by
  rw [outside, List.filter_eq_self.2 (by simp)]

theorem outside_append (M Q Q' : List (Call κ n)) : outside M (Q ++ Q') ≤ outside M Q + outside M Q' := by
  rw [outside, outside, outside, ← List.length_append]
  exact length_eraseDups_le fun a => by simp [List.mem_eraseDups]

theorem outside_mono {M M' : List (Call κ n)} (h : ∀ c ∈ M, c ∈ M') (Q) : outside M' Q ≤ outside M Q :=
  length_eraseDups_le fun a => by simp [List.mem_eraseDups]; grind

theorem outside_le_length (M Q : List (Call κ n)) : outside M Q ≤ Q.length :=
  length_eraseDups_le fun _ h => (List.mem_filter.1 h).1

theorem outside_self (M : List (Call κ n)) : outside M M = 0 :=
  Nat.eq_zero_of_le_zero (length_eraseDups_le (l' := []) (by simp))

theorem outside_split {M₀ M Q Q' : List (Call κ n)} (h : ∀ c ∈ M, c ∈ Q') :
    outside M₀ (Q ++ Q') ≤ outside (M ++ M₀) Q + outside M₀ Q' := by
  rw [outside, outside, outside, ← List.length_append]
  exact length_eraseDups_le fun a => by simp [List.mem_eraseDups]; grind

variable (C : CipherIn O κ n) (f : (q : O.Q) → O.R q) (M : List (Call κ n))

def fresh (p : Prog O α) : Rat := (withFns f (C.logged p)).expect fun r => outside M r.2

variable {C f M}

theorem fresh_pure (a : α) : fresh C f M (.pure a) = 0 := rfl

theorem fresh_bind (p : Prog O α) (k : α → Prog O β) :
    fresh C f M (p.bind k) ≤ fresh C f M p + (withFns f p).expect fun a => fresh C f M (k a) := by
  rw [← expect_logged C f p fun a => fresh C f M (k a)]
  simp only [fresh, logged_bind, withFns_bind, expect_bind, withFns_pure, expect_pure]
  rw [← expect_add]
  refine expect_mono _ fun r => ?_
  rw [← expect_const (withFns f (C.logged (k r.1))) (outside M r.2 : Rat), ← expect_add]
  refine expect_mono _ fun r' => ?_
  have := outside_append M r'.2 r.2
  exact_mod_cast (by omega)

theorem fresh_bind_le {P : α → Prop} {p : Prog O α} {k : α → Prog O β} {a b : Rat} (hp : fresh C f M p ≤ a)
    (hP : All P p) (hk : ∀ x, P x → fresh C f M (k x) ≤ b) : fresh C f M (p.bind k) ≤ a + b := by
  have h1 := fresh_bind (C := C) (f := f) (M := M) p k
  have h2 := expect_le_on (Ratio.all_withFns f hP) hk
  grind

theorem fresh_bind_le' {p : Prog O α} {k : α → Prog O β} {a b : Rat} (hp : fresh C f M p ≤ a)
    (hk : ∀ x, fresh C f M (k x) ≤ b) : fresh C f M (p.bind k) ≤ a + b :=
  fresh_bind_le hp (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun x _ => hk x

theorem fresh_map {p : Prog O α} {a : Rat} (hp : fresh C f M p ≤ a) (g : α → β) :
    fresh C f M (p.bind fun x => .pure (g x)) ≤ a := by
  have := fresh_bind_le' (k := fun x => .pure (g x)) (b := 0) hp fun _ => Rat.le_refl
  rwa [Rat.add_zero] at this

theorem fresh_atMost {P : O.Q → Bool} (hP : ∀ q c, C.asks q = some c → P q) {p : Prog O α} {m : Nat}
    (h : p.AtMost P m) : fresh C f M p ≤ m :=
  expect_le_on (Ratio.all_withFns f (all_logged_count C (P' := fun _ => true) (fun q c _ h _ => hP q c h) h))
    fun r hr => by
      have := outside_le_length M r.2
      rw [List.countP_true] at hr
      exact_mod_cast (by omega)

theorem fresh_mono {M' : List (Call κ n)} (h : ∀ c ∈ M, c ∈ M') (p : Prog O α) : fresh C f M' p ≤ fresh C f M p :=
  expect_mono _ fun r => by exact_mod_cast outside_mono h r.2

theorem fresh_le_all (p : Prog O α) : fresh C f M p ≤ fresh C f [] p := fresh_mono (by simp) p

theorem fresh_le_cost (p : Prog O α) : fresh C f M p ≤ cost C f (fun _ => 1) p :=
  expect_mono _ fun r => by rw [lsum_const, Rat.mul_one]; exact_mod_cast outside_le_length M r.2

theorem fresh_vec {p : Prog O α} {a : Rat} (h : fresh C f M p ≤ a) (m : Nat) : fresh C f M (vec p m) ≤ m * a := by
  induction m with
  | zero => simp [vec, fresh_pure]
  | succ m ih =>
    have := fresh_bind_le' ih fun v => fresh_map h v.push
    push_cast; rw [Rat.add_mul, Rat.one_mul]; exact this

theorem fresh_mapList {g : α → Prog O β} {l : List α} {a : Rat} (h : ∀ x ∈ l, fresh C f M (g x) ≤ a) :
    fresh C f M (mapList g l) ≤ l.length * a := by
  induction l with
  | nil => simp [mapList, fresh_pure]
  | cons x l ih =>
    have := fresh_bind_le' (h x (by simp)) fun b => fresh_map (ih fun y hy => h y (by simp [hy])) (b :: ·)
    rw [List.length_cons]; push_cast; rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]; exact this

/-- Calls that `p` has made are not counted again. -/
theorem fresh_after {p : Prog O α} {k : α → Prog O β} {M₀} {M : α → List (Call κ n)} {b : Rat}
    (hM : All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f (C.logged p))) (hk : ∀ x, fresh C f (M x ++ M₀) (k x) ≤ b) :
    fresh C f M₀ (p.bind k) ≤ fresh C f M₀ p + b := by
  simp only [fresh, logged_bind, withFns_bind, expect_bind, withFns_pure, expect_pure]
  rw [← expect_const (withFns f (C.logged p)) b, ← expect_add]
  refine expect_mono_on hM fun r hr => Rat.le_trans ?_ (Rat.add_le_add_left.2 (hk r.1))
  rw [fresh, ← expect_const (withFns f (C.logged (k r.1))) (outside M₀ r.2 : Rat), ← expect_add]
  refine expect_mono _ fun r' => ?_
  have := outside_split (M₀ := M₀) (Q := r'.2) hr
  exact_mod_cast (by omega)

theorem all_log_bind {p : Prog O α} {k : α → Prog O β} {M : β → List (Call κ n)}
    (h : ∀ x, All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f (C.logged (k x)))) :
    All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f (C.logged (p.bind k))) := by
  simp only [logged_bind, withFns_bind, withFns_pure]
  refine all_bind.2 (all_of_forall (fun r => ?_) _)
  refine (h r.1).bind fun r' hr => ?_
  exact fun c hc => List.mem_append_left _ (hr c hc)

theorem all_log_vec {p : Prog O α} {M : α → List (Call κ n)}
    (h : All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f (C.logged p))) (m : Nat) :
    All (fun r => ∀ c ∈ r.1.toList.flatMap M, c ∈ r.2) (withFns f (C.logged (vec p m))) := by
  induction m with
  | zero => exact nofun
  | succ m ih =>
    simp only [vec, logged_bind, withFns_bind, logged_pure, withFns_pure, pure_bind', bind_assoc']
    refine ih.bind fun r hr => h.bind fun r' hr' c => ?_
    have := hr c; have := hr' c
    simp only [Vector.toList_push, List.flatMap_append, List.flatMap_singleton, List.mem_append, List.nil_append]; grind

theorem all_log_first {p : Prog O α} {a L} (h : withFns f (C.logged p) = .pure (a, L)) {k : α → Prog O β}
    {M : β → List (Call κ n)} (hM : All (M · = L) (k a)) :
    All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f (C.logged (p.bind k))) := by
  rw [logged_bind, withFns_bind, h, pure_bind', withFns_bind]
  exact all_bind.2 ((all_logged C f (all_withFns f hM)).mono fun r hr c hc => List.mem_append_right _ (hr ▸ hc))

theorem all_log_map {p : Prog O α} {a L} (h : withFns f (C.logged p) = .pure (a, L)) (g : α → β)
    {M : β → List (Call κ n)} (hM : M (g a) = L) :
    All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f (C.logged (p.bind fun x => .pure (g x)))) := by
  simp only [logged_bind, withFns_bind, h, logged_pure, withFns_pure, pure_bind']
  exact fun c hc => hM ▸ hc

theorem meanCalls_eq {n : Nat} (C : CipherIn O n n) (p : Prog O α) :
    Seeds.meanCalls C p = icm fun E => fresh C (C.fns E) [] p := by
  simp only [Seeds.meanCalls, fresh, outside_nil]

theorem det_loggedFrom {p : Prog O α} (h : Deterministic p) (Q) : Deterministic (loggedFrom C p Q) := by
  induction p generalizing Q with
  | pure => trivial
  | unif => exact h.elim
  | query q k ih => exact fun r => ih r (h r) _

end Selection.Sdith
