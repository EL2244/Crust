import Aggregate.Callers.Proof
import Fips204.Statement.Claims
import Aggregate.Witness.Threshold
/-! Controls: a written code meets the premise at ML-DSA-65's keys, a code must be one-to-one and the application's own, and the game
can be won and lost. -/
noncomputable section
namespace Aggregate.Callers.Witness
open Classical Common Finset Form Aggregate.Witness
open Fips204 (real)

/-- Eight bytes, low end first. -/
def word (n : ℕ) : Bytes := List.ofFn fun i : Fin 8 => .ofNat _ (n / 256 ^ i.val)
/-- A byte for the level and one for the code of sets, the threshold, and each key with its weight. All hashes are
SHAKE256, also the one pre-hash. Keys have 1,952 bytes, and threshold and weights are under 2^64. -/
def written : Texts Bytes where
  coded C := C.threshold < 2 ^ 64 ∧ ∀ x ∈ C.list, x.1.length = 1952 ∧ x.2 < 2 ^ 64
  named name := name = [6, 9, 96, 134, 72, 1, 101, 3, 4, 2, 12]
  code _ C := (if C.whole then 4 else 1) :: (if C.short then 1 else 0) :: (word C.threshold ++ C.list.flatMap fun x => x.1 ++ word x.2)
  hash z := real.h z 64
  setHash z := real.h z 64
  prehash _ z := real.h z 64
theorem word_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : word a = word b) : a = b := by
  have k : ∀ i : Fin 8, a / 256 ^ i.val % 256 = b / 256 ^ i.val % 256 := fun i =>
    congrArg Fin.val (congrFun (List.ofFn_injective h) i)
  have := k 0; have := k 1; have := k 2; have := k 3; have := k 4; have := k 5; have := k 6; have := k 7
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reducePow] at *
  omega
theorem lines_inj : ∀ {l l' : List (Bytes × ℕ)}, (∀ x ∈ l, x.1.length = 1952 ∧ x.2 < 2 ^ 64) →
    (∀ x ∈ l', x.1.length = 1952 ∧ x.2 < 2 ^ 64) →
    (l.flatMap fun x => x.1 ++ word x.2) = (l'.flatMap fun x => x.1 ++ word x.2) → l = l'
  | [], [], _, _, _ => rfl
  | [], x :: _, _, _, e => by simpa [word] using congrArg List.length e
  | x :: _, [], _, _, e => by simpa [word] using congrArg List.length e
  | (k, w) :: l, (k', w') :: l', h, h', e => by
    have a := h _ List.mem_cons_self
    have a' := h' _ List.mem_cons_self
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e0, e3⟩ := List.append_inj e (a.1.trans a'.1.symm)
    obtain ⟨e1, e2⟩ := List.append_inj e3 (by simp [word])
    rw [e0, show w = w' from word_inj a.2 a'.2 e1, lines_inj (fun x m => h x (List.mem_cons_of_mem _ m)) (fun x m => h' x (List.mem_cons_of_mem _ m)) e2]
/-- The written code is one-to-one on these committees, and some request of each level is well formed. -/
theorem lawful : written.Lawful ∧ ∀ whole, ∃ r : Request Bytes, r.Formed written ∧ r.com.whole = whole ∧ r.set.Nonempty := by
  refine ⟨⟨fun _ ⟨a, b, T, l⟩ h ⟨a', b', T', l'⟩ h' e => ?_, fun _ => List.length_ofFn, fun _ => List.length_ofFn,
    fun _ h => ⟨h ▸ rfl, fun _ => List.length_ofFn⟩⟩, fun w => ?_⟩
  swap
  · obtain ⟨k, hk⟩ : ∃ k : Bytes, k.length = 1952 := ⟨_, List.length_replicate (a := 0)⟩
    exact ⟨⟨[], ⟨w, false, 1, [(k, 1)]⟩, {0}, [], none⟩, ⟨⟨by simp, by simp [written, hk], by simp⟩, by simp⟩, rfl, by simp⟩
  simp only [written, List.cons.injEq] at e
  obtain ⟨e1, e2⟩ := List.append_inj e.2.2 (by simp [word])
  have bit : ∀ (x y : Fin 256) (a a' : Bool), x ≠ y → (if a then x else y) = (if a' then x else y) → a = a' := fun x y a a' n h => by
    cases a <;> cases a' <;> first | rfl | exact absurd h n | exact absurd h.symm n
  have := bit _ _ _ _ (by decide) e.1
  have := bit _ _ _ _ (by decide) e.2.1
  have := word_inj h.1 h'.1 e1
  have := lines_inj h.2 h'.2 e2
  simp_all

/-- One key of weight 1 under the threshold `T`, and texts whose code reads the threshold if `reads` holds. -/
def ask (T : ℕ) : Request Unit := ⟨[], ⟨false, false, T, [((), 1)]⟩, {0}, [], none⟩
@[inherit_doc ask] def small (reads : Bool) : Texts Unit :=
  ⟨fun C => C = (ask 0).com ∨ C = (ask 1).com, ⊥, fun _ C => if reads then [.ofNat _ C.threshold] else [], (·.takeD 64 0),
    (·.takeD 64 0), fun _ z => z⟩
/-- It makes the move `x`, and hands in an aggregate on the text under the threshold 1. -/
def after (x : Move lax 1) : Caller lax 1 := fun _ _ _ => .ask (.inl x) fun _ => .ret (ask 1, (ask 1).text (small true), ())
/-- In a toy form whose scheme accepts every signature, the premise holds. An approval for another committee excuses no forgery. One
for the same committee does, and so do a corruption and a key that does not keep the constant. A code that leaves out the
threshold gives two committees one text with no clash. -/
def Controls : Prop := let X := small true; let kept (_ : Fin 1 → Unit) (_ : Fin 1) : Finset Bytes := {[]}
  X.Lawful ∧ ends X kept (after (.approve 0 (ask 0))) (End.Wins X kept) = 1 ∧ ends X kept (after (.approve 0 (ask 0))) (End.Clashes X) = 0 ∧
  ends X kept (after (.approve 0 (ask 1))) (End.Wins X kept) = 0 ∧ ends X kept (after (.corrupt 0)) (End.Wins X kept) = 0 ∧
  ends X kept (after (.approve 0 (ask 0))) (End.Wins X fun _ _ => ∅) = 0 ∧
  (ask 0).Formed (small false) ∧ (ask 1).Formed (small false) ∧ (ask 0).text (small false) = (ask 1).text (small false) ∧
  ¬ (ask 0).Same (ask 1) ∧ ¬ (ask 0).Clash (small false) (ask 1)
theorem formed (b) {T} (h : T = 0 ∨ T = 1) : (ask T).Formed (small b) :=
  ⟨⟨by simp [ask], h.imp (congrArg fun T => (ask T).com) (congrArg fun T => (ask T).com), by simp [ask]⟩, by simp [ask]⟩
theorem ends_eq {T} (h : T = 0 ∨ T = 1) (event) : ends (small true) (fun _ _ => {[]}) (after (.approve 0 (ask T))) event =
    (ind (event ⟨fun _ => (), ask 1, (ask 1).text (small true), True ∧ True, [(0, ask T)], []⟩)).toReal := by
  have guard : ∀ pk : Fin 1 → Unit, (ask T).Formed (small true) ∧ (ask T).ctx ∈ ({[]} : Finset Bytes) ∧
      ∃ i, (ask T).Holds i (pk 0) ∧ ((ask T).com.whole → i ∈ (ask T).set) := fun _ =>
    ⟨formed _ h, mem_singleton_self _, 0, ⟨1, rfl⟩, nofun⟩
  simp only [ends, chance_eq, after, serve_ask, rules, if_pos (guard _), bind_eq, pure_eq, ask_bind, ret_bind, serve_ret, keeps,
    map_eq, call_bind, host, wp_bind, wp_ret, sample_bind, wp_draw, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine congrArg _ (Eq.trans (congrArg _ (funext fun a => ?_)) (wp_const _ _))
  rw [show pub (Γ := toy True) a = fun _ => () from rfl]
theorem small_lawful : (small true).Lawful := by
  refine ⟨fun _ a ha b hb e => ?_, fun _ => List.takeD_length .., fun _ => List.takeD_length .., fun _ h => h.elim⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact absurd (List.cons.inj e).1 (by decide)
theorem controls : Controls := by
  have apart : ¬ (ask 1).Same (ask 0) := fun h => by simpa [ask] using h.2.1
  refine ⟨small_lawful, ?_, ?_, ?_, ?_, ?_, formed _ (.inl rfl), formed _ (.inr rfl), rfl, fun h => by simpa [ask] using h.2.1,
    fun c => c.elim (·.1 rfl) (·.elim (nomatch ·.2.1) fun ⟨_, c, _⟩ => nomatch c)⟩
  · rw [ends_eq (.inl rfl), ind_true, ENNReal.toReal_one]
    exact ⟨⟨⟨trivial, trivial⟩, formed _ (.inr rfl), fun _ _ _ _ => List.mem_singleton.2 rfl, by simp [ask, Request.weight]⟩, 0,
      by simp [ask], 0, ⟨1, rfl⟩, List.not_mem_nil, mem_singleton_self _, fun r m => by cases List.mem_singleton.1 m; exact apart⟩
  · rw [ends_eq (.inl rfl), ind_false, ENNReal.toReal_zero]
    rintro ⟨-, y, m, c, -⟩
    cases List.mem_singleton.1 m
    exact absurd c (by decide)
  · rw [ends_eq (.inr rfl), ind_false, ENNReal.toReal_zero]
    rintro ⟨-, i, -, u, -, -, -, c⟩
    exact c (ask 1) (List.mem_singleton.2 (by rw [Subsingleton.elim u 0])) ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · simp only [ends, chance_eq, after, serve_ask, rules, bind_eq, pure_eq, ask_bind, ret_bind, serve_ret, keeps,
      map_eq, call_bind, host, wp_bind, wp_ret, sample_bind, wp_draw]
    simp [End.Wins, End.Framed, ind, wp_const, Fin.eq_zero]
  · rw [ends_eq (.inl rfl), ind_false, ENNReal.toReal_zero]
    rintro ⟨-, i, -, u, -, -, c, -⟩
    exact notMem_empty _ c
/-- Two applications with codes of their own. A verifier that takes the hash of its committee from a record made for the other
application forms the text of another committee, with no clash: both codes give the same bytes. -/
theorem foreign : ∃ (X : Texts Unit) (c : Bytes), X.Lawful ∧ (ask 0).Formed X ∧ (ask 1).Formed X ∧ ¬ (ask 1).Same (ask 0) ∧
    X.code c (ask 1).com = X.code (ask 0).ctx (ask 0).com ∧
    header 0 (ask 1).ctx ++ (X.hash (X.code c (ask 1).com) ++ (ask 1).msg) = (ask 0).text X := by
  refine ⟨{ small true with code := fun c C => [if (C.threshold = 0 ↔ c = []) then 0 else 1] }, [0],
    ⟨fun c a ha b hb e => ?_, fun _ => List.takeD_length .., fun _ => List.takeD_length .., fun _ h => h.elim⟩, formed true (.inl rfl), formed true (.inr rfl),
    fun h => by simpa [ask] using h.2.1, rfl, rfl⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | (by_cases h : c = [] <;> simp [ask, h] at e)
end Aggregate.Callers.Witness
