-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCoreFol`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkShape
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Core
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {O Q α β : Type} {R : Q → Type}
attribute [local instance] noBad

variable (ok : List (Broadcast G) → ℕ → Outgoing G O → Prop) (call : Q → Prop) (ans : (x : Q) → R x → Prop)
inductive Fol (fin : List (Broadcast G) → ℕ → β → Prop) : PartySteps G O Q R β → List (Broadcast G) → ℕ → Prop
  | done {b past live} : fin past live b → Fol fin (.done b) past live
  | fail {past live} : Fol fin .fail past live
  | fly {m k past live} : ok past (liveAt m live) m → (∀ r l, Fol fin (k r l) (r :: past) (liveAt m live)) → Fol fin (.send m k) past live
  | ask {x k past live} : call x → (∀ y, ans x y → Fol fin (k y) past live) → Fol fin (.ask x k) past live
variable {ok call ans} {past : List (Broadcast G)} {live : ℕ} {fin : List (Broadcast G) → ℕ → β → Prop}
theorem Fol.follows {fin : List (Broadcast G) → β → Prop} {p : PartySteps G O Q R β} (h : Fol ok call ans (fun now _ b => fin now b) p past live) :
    Follows ok call ans fin p past live := by
  induction h with
  | done u => exact u
  | fail => trivial
  | fly u _ ih => exact ⟨u, ih⟩
  | ask u _ ih => exact ⟨u, ih⟩
theorem fol_bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β}
    (h : Fol ok call ans (fun now lv a => Fol ok call ans fin (f a) now lv) p past live) : Fol ok call ans fin (p >>= f) past live := by
  show Fol ok call ans fin (p.bind f) past live
  induction h with
  | done u => exact u
  | fail => exact .fail
  | fly u _ ih => exact .fly u ih
  | ask u _ ih => exact .ask u ih
theorem fol_require {c : Prop} {f : Unit → PartySteps G O Q R β} (h : c → Fol ok call ans fin (f ()) past live) :
    Fol ok call ans fin (require c >>= f) past live := by
  unfold require; split_ifs with u
  exacts [h u, .fail]
theorem fol_fitted {s d l} {f : (ℕ → Vals) → PartySteps G O Q R β} (h : ∀ v, Fol ok call ans fin (f v) past live) :
    Fol ok call ans fin (fitted s d l >>= f) past live := by
  unfold fitted; cases fit G.point s d l
  exacts [.fail, h _]
theorem fol_flight {m : Outgoing G O} {f : Broadcast G × (Party G → Vals) → PartySteps G O Q R β} (u : ok past (liveAt m live) m)
    (h : ∀ r l, Fol ok call ans fin (f (r, l)) (r :: past) (liveAt m live)) : Fol ok call ans fin (exchange m >>= f) past live := .fly u h
abbrev listed (i : Party G) (s echo : Finset (Party G)) (x : O → Vals) (step : Step) : Outgoing G O :=
  { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s, step := step }
theorem fol_listing {i s echo x step} {f : (Party G → Vals) → PartySteps G O Q R β} (u : ok past (liveAt (listed i s echo x step) live) (listed i s echo x step))
    (h : ∀ r l, Fol ok call ans fin (f l) (r :: past) (liveAt (listed i s echo x step) live)) :
    Fol ok call ans fin (listing i s echo x step >>= f) past live := .fly u h

def Van (n : ℕ × ℕ) (v : Vals) : Prop := ∀ i, (n.1 ≤ i → (v i).1 = 0) ∧ (n.2 ≤ i → (v i).2 = 0)
theorem Van.cut {n v} (h : Van n v) : v = MoulinMajority.cut n v := by
  funext i; refine Prod.ext ?_ ?_ <;> simp only [MoulinMajority.cut] <;> split_ifs with c <;> first | rfl | exact (h i).1 (by omega) | exact (h i).2 (by omega)
theorem van_cut (n v) : Van n (cut n v) := fun i => ⟨fun h => if_neg (by omega), fun h => if_neg (by omega)⟩
theorem van_of_cut {n v} (h : cut n v = v) : Van n v := h ▸ van_cut n v
theorem van_zero (n) : Van n 0 := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
theorem Van.mono {n m v} (h : Van n v) (l1 : n.1 ≤ m.1) (l2 : n.2 ≤ m.2) : Van m v :=
  fun i => ⟨fun u => (h i).1 (l1.trans u), fun u => (h i).2 (l2.trans u)⟩
theorem van_cat {n m x y} (h : Van m y) : Van (n.1 + m.1, n.2 + m.2) (cat n x y) := fun i =>
  ⟨fun u => by dsimp only at u; simp only [cat]; rw [if_neg (by omega)]; exact (h _).1 (by omega),
    fun u => by dsimp only at u; simp only [cat]; rw [if_neg (by omega)]; exact (h _).2 (by omega)⟩
theorem van_narrow (x) : Van (8, 16) (narrow x) := fun i => ⟨fun u => dif_neg (by dsimp only at u; omega), fun u => dif_neg (by dsimp only at u; omega)⟩
theorem van_tries (l : List ℕ) (x : ℕ → ℕ → Moulin.Fp) : Van (l.length, 0) (ofP (byAttempt l 1 x)) := fun i =>
  ⟨fun u => by simp only [ofP, byAttempt, Nat.div_one]; rw [List.getElem?_eq_none u]; rfl, fun _ => rfl⟩
theorem van_symbols (f : ℕ) (n : ℕ × ℕ) (x : Vals) (e : ℕ) : Van (ceilDiv n.1 (f + 1), ceilDiv n.2 (f + 1)) (codeword f (cut n x) e) := by
  have big {n g k : ℕ} (u : ceilDiv n (f + 1) ≤ g) : ¬ (f + 1) * g + k < n := by
    unfold ceilDiv at u
    have := Nat.lt_mul_div_succ (n + (f + 1) - 1) (Nat.succ_pos f)
    have := Nat.mul_le_mul_left (f + 1) u
    simp only [Nat.succ_eq_add_one, Nat.mul_add] at *; omega
  intro g
  constructor <;> intro u <;> simp only [codeword, curve, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.snd_sum] <;>
    refine sum_eq_zero fun k _ => ?_
  · simp [cut, big u]
  · simp [cut, big u]

variable {t : Task G} {i : Party G} {tidy : O → Prop} {F : List (Field G)} {m : Outgoing G O}
theorem shaped_none (h : F.find? Field.Tags = none) (e : m.echo = ∅) : Shaped t i tidy F m := by unfold Shaped; rw [h]; exact e
theorem shaped_echo' {name by' to' f more} (h : F.find? Field.Tags = some (.echo name by' to' f more))
    (e : m.echo = echoOf t i (.echo name by' to' f more)) (s : m.spread = false) (v : ∀ o j, tidy o → i ∈ by' →
      (m.body o).entry j = (m.body o).entry i ∧ Van (Form.span (Field.entry t i (.echo name by' to' f more))) ((m.body o).entry i)) :
    Shaped t i tidy F m := by
  unfold Shaped; rw [h]
  exact ⟨e, s, fun o j u w => by rw [s, if_neg (by simp)]; exact (v o j u w).1.trans (v o j u w).2.cut⟩
theorem shaped_echo {name by' to' f more} (h : F.find? Field.Tags = some (.echo name by' to' f more)) (e : m.echo = by'.toFinset)
    (s : m.spread = false) (v : ∀ o j, tidy o → i ∈ by' → (m.body o).entry j = (m.body o).entry i ∧
      Van (Form.span (f ++ if i ∈ t.dealers then more else [])) ((m.body o).entry i)) (hk : t.slots = 0 := by first | rfl | assumption) :
    Shaped t i tidy F m :=
  shaped_echo' h (e.trans (echoOf_plain hk i (.echo name by' to' f more)).symm) s fun o j u w => by simpa only [Field.entry, if_pos hk] using v o j u w
theorem shaped_spread {name x} (h : F.find? Field.Tags = some (.batched name x)) (e : m.echo = t.partyList.toFinset)
    (s : m.spread = true) (v : ∀ o j, Van (Form.span [(x.1, t.groups x.2)]) ((m.body o).entry j))
    (hk : t.slots = 0 := by first | rfl | assumption) : Shaped t i tidy F m := by
  unfold Shaped; rw [h]
  exact ⟨e.trans (echoOf_plain hk i (.batched name x)).symm, s, fun o j _ _ => by rw [s, if_pos rfl]; exact (v o j).cut⟩
theorem olds_set (t : Task G) : t.parties = t.partyList.toFinset := (Finset.sort_toFinset ..).symm
theorem all_set (t : Task G) : t.parties ∪ t.receivers = (t.partyList ++ t.receiverList).toFinset := by simp [Task.partyList, Task.receiverList]
theorem news_set (t : Task G) : t.receivers = t.receiverList.toFinset := (Finset.sort_toFinset ..).symm
theorem shaped_empty {name by' to'} (h : F.find? Field.Tags = some (.echo name by' to' [] [])) (e : m.echo = by'.toFinset)
    (s : m.spread = false) (v : ∀ o, (m.body o).entry = 0) (hk : t.slots = 0 := by first | rfl | assumption) : Shaped t i tidy F m :=
  shaped_echo h e s (fun o j _ _ => by rw [v]; exact ⟨rfl, van_zero _⟩) hk
theorem shaped_list {name by' to' f more} {s echo x step} (h : F.find? Field.Tags = some (.echo name by' to' f more))
    (e : echo = by'.toFinset) (v : ∀ o, tidy o → i ∈ by' → Van (Form.span (f ++ if i ∈ t.dealers then more else [])) (x o))
    (hk : t.slots = 0 := by first | rfl | assumption) : Shaped t i tidy F (listed i s echo x step) := shaped_echo h e rfl (fun o j u w => ⟨rfl, by
  show Van _ (if i ∈ s then x o else 0)
  by_cases c : i ∈ s
  · rw [if_pos c]; exact v o u w
  · rw [if_neg c]; exact van_zero _⟩) hk
end MoulinHelped.Adaptive.OnBytes.Linking.Core
