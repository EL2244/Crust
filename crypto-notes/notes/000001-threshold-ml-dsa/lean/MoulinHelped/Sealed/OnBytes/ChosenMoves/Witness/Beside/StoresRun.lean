import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.Lap
/-! # The move beside a corrupt member: StoresRun -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (zeros keyTask handTask)
open MoulinHelped.Moved.ByteMove.Hand (Tri Sit tK tH Kind commonOf privateOf listOf handOf sumOf Plain)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Moved.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
/-- The honest parties of a task. -/
def goers (t : Task Tri) : Finset Sit := (seats t).erase bad
abbrev Answers := (z : Octet Tri) → Octet.Ans Tri z
/-- The state after the bids l. -/
def after (o : Answers) (l : List (Sit × Bid)) (c : Board) : Board := (eval o ((sending kem l).serve rule.answer c)).2
theorem after_cons (o x l) (c : Board) : after o (x :: l) c = after o l (eval o (rule.answer (.step x.1 0 (.inr x.2)) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 (.inr x.2)) c) fun r => (sending kem l).serve rule.answer r.2)
theorem after_append (o l l') (c : Board) : after o (l ++ l') c = after o l' (after o l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => rw [List.cons_append, after_cons, ih, after_cons]
abbrev seen (c : Board) : Log (layered W) := (RealKem.plain (asRead c)).log
theorem seen_add (c : Board) (i b y st sh) : seen ⟨c.log.add (.step i 0 (.inr b) y []), st, sh⟩ = (seen c).add (.step i 0 (.inr (.copy 0 0)) y []) := rfl
/-- Some party stored the key under the name 0. -/
def Named (l : List (Event (layered W))) (key : KeyInfo) : Prop := ∃ i run x y n, .step i run x y n ∈ l ∧ y.stored = some key ∧ y.name = zeros 64
/-- A step of the game at the table o is the step of the desk at the answers a. -/
def Steps (o : Answers) (a : (i : Sit) → (x : Wish Tri) → x.Ans) : Prop := ∀ (c : Board) i b x, i ≠ bad → Clear c → Gives i (c.state i).1.1.2 b x →
  let y := eval (a i) ((c.state i).1.1.2.step i W (.inr x))
  ∃ u v, let c' : Board := ⟨c.log.add (.step i 0 (.inr b) y.1 []), update c.state i ((((0, 0), y.2), u), v), c.shared⟩
    eval o (rule.answer (.step i 0 (.inr b)) c) = (some (y.1, []), c') ∧ Clear c'
variable (S : Sc) (v : Sit → Vals) (p : ℕ) (c₀ : Board) (M : Task Tri → Dig → Prop)
def level (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ goers S.t then min (lvl n D j) (takesOf S.t j + 1) else 0
/-- Each party of the task stands at its level, from the state c₀ on. -/
structure Stands (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j ∈ goers S.t, Desked S v p (c₀.state j).1.1.2.named (level S n D j) j (c.state j).1.1.2)
  (rest : ∀ j ∉ goers S.t, (c.state j).1.1.2 = (c₀.state j).1.1.2) (kept : (seen c₀).events ⊆ (seen c).events) (trusted : Trusted (seen c))
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, M z.1 z.2.1
  line : ∀ j, (∀ r, (ages (seen c) j r).Nodup) ∧ (∀ k ∈ ages (seen c) j (ridAt S.t), k + 1 < level S n D j) ∧ ∀ r ≠ ridAt S.t, ages (seen c) j r = ages (seen c₀) j r
  stored : (∃ j, passAt S.t + S.sto < level S n D j) → Named (seen c).events S.key
  ran : (∃ j, 1 < level S n D j) → Ran (seen c) S.t (ridAt S.t)
  took : ∀ j k, k + 1 < level S n D j → ∃ run x y l, .step j run x y l ∈ (seen c).events ∧ y.mark = some (S.t, ridAt S.t, k)
variable {S v p c₀ M}
theorem ages_add (w : Log (layered W)) (i x) (y : Said Tri) (j r) {t rid} {k : Option ℕ} (h : y.mark = k.map (t, rid, ·)) :
    ages (w.add (.step i 0 x y [])) j r = (if i = j ∧ rid = r then k.toList else []) ++ ages w j r := by
  obtain ⟨_, _, _, _, _, _, _⟩ := y
  dsimp only at h; subst h
  cases k <;> by_cases u : i = j ∧ rid = r <;> simp [ages, Log.add, u]
theorem trusted_add {w : Log (layered W)} (h : Trusted w) (i x) {y : Said Tri} (u : ∀ z ∈ y.trusts, z.1 = zeros 64 ∧ Named w.events z.2) : Trusted (w.add (.step i 0 x y [])) := by
  intro l j run x' y' n l' e z m
  cases l with
  | nil =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases e₁
    obtain ⟨a, k, run, x, y, n, b, c, d⟩ := u z m
    exact ⟨k, run, x, y, n, e₂ ▸ b, c, d.trans a.symm⟩
  | cons _ l => exact h l j run x' y' n l' (List.cons.inj e).2 z m
theorem level_other {n D} {i j : Sit} (u : i ≠ j) : level S n (insert j D) i = level S n D i := by rw [level, level, lvl_other u]
theorem Stands.step {n D c j} (h : Stands S v p c₀ M n D c) (hD : j ∉ D) (hj : j ∈ goers S.t) (hn : n ≤ takesOf S.t j) (hM : M S.t (ridAt S.t)) {b} {y : Said Tri} {d u w}
    (cl : Clear ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j ((((0, 0), d), u), w), c.shared⟩)
    (d₁ : Desked S v p (c₀.state j).1.1.2.named (n + 1) j d) (d₂ : y.mark = if n = 0 then none else some (S.t, ridAt S.t, n - 1))
    (d₃ : n = passAt S.t + S.sto → y.stored = some S.key ∧ y.name = zeros 64) (d₄ : ∀ z ∈ y.trusts, z.1 = zeros 64 ∧ Named (seen c₀).events z.2) :
    Stands S v p c₀ M n (insert j D) ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j ((((0, 0), d), u), w), c.shared⟩ := by
  have ag (i r) := ages_add (seen c) j (.inr (.copy 0 0)) y i r (t := S.t) (rid := ridAt S.t) (k := if n = 0 then none else some (n - 1)) (by rw [d₂]; split_ifs <;> rfl)
  have old : level S n D j = n := by rw [level, if_pos hj, lvl_out hD]; omega
  have new : level S n (insert j D) j = n + 1 := by rw [level, if_pos hj, lvl_self]; omega
  have more {key} : Named (seen c).events key → Named ((seen c).add (.step j 0 (.inr (.copy 0 0)) y [])).events key :=
    fun ⟨k, run, x, y, l, t, t'⟩ => ⟨k, run, x, y, l, .tail _ t, t'⟩
  refine ⟨cl, fun i hi => ?_, fun i hi => ?_, fun _ m => .tail _ (h.kept m), trusted_add h.trusted _ _ fun z m => (d₄ z m).imp_right fun ⟨k, run, x, y, l, t, t'⟩ =>
    ⟨k, run, x, y, l, h.kept t, t'⟩, fun i run x y l v => ?_, fun i => ?_, fun ⟨i, v⟩ => ?_, fun ⟨i, v⟩ => ?_, fun i k v => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [new, update_self]; exact d₁
    · dsimp only; rw [level_other v, update_of_ne v]; exact h.desk i hi
  · dsimp only; rw [update_of_ne fun e : i = j => hi (e ▸ hj)]; exact h.rest i hi
  · rcases List.mem_cons.1 v with v | v
    · cases v; refine ⟨rfl, fun z w => ?_⟩
      rw [d₂] at w; split_ifs at w <;> cases w; exact hM
    · exact h.marks _ _ _ _ _ v
  · rw [seen_add]
    obtain ⟨l₁, l₂, l₃⟩ := h.line i
    refine ⟨fun r => ?_, ?_, fun r ne => by rw [ag, if_neg fun e => ne e.2.symm]; exact l₃ r ne⟩
    · rw [ag]; split_ifs with v w
      · exact l₁ r
      · obtain ⟨rfl, rfl⟩ := v
        exact List.nodup_cons.2 ⟨fun x => by have := l₂ _ x; omega, l₁ _⟩
      · exact l₁ r
    · rw [ag]
      by_cases v : j = i
      · subst v
        rw [if_pos ⟨rfl, rfl⟩, new]; rw [old] at l₂
        split_ifs with w
        · exact fun k x => by have := l₂ k x; omega
        · exact fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₂ k x; omega
      · rw [if_neg fun e => v e.1, level_other (Ne.symm v)]; exact l₂
  · by_cases w : i = j
    · subst w; rw [new] at v
      by_cases e : n = passAt S.t + S.sto
      · exact ⟨i, 0, _, _, [], .head _, d₃ e⟩
      · exact more (h.stored ⟨i, by omega⟩)
    · rw [level_other w] at v; exact more (h.stored ⟨i, v⟩)
  · by_cases w : i = j
    · subst w; rw [new] at v
      exact ⟨i, 0, _, _, n - 1, [], .head _, d₂.trans (if_neg (by omega))⟩
    · rw [level_other w] at v
      obtain ⟨k, run, x, y, m, l, t, t'⟩ := h.ran ⟨i, v⟩
      exact ⟨k, run, x, y, m, l, .tail _ t, t'⟩
  · by_cases w : i = j
    · subst w; rw [new] at v
      by_cases e : k + 1 = n
      · exact ⟨0, _, _, [], .head _, d₂.trans ((if_neg (by omega)).trans (by rw [show n - 1 = k by omega]))⟩
      · obtain ⟨run, x, y, l, t, t'⟩ := h.took i k (by omega)
        exact ⟨run, x, y, l, .tail _ t, t'⟩
    · rw [level_other w] at v
      obtain ⟨run, x, y, l, t, t'⟩ := h.took i k v
      exact ⟨run, x, y, l, .tail _ t, t'⟩
theorem Stands.same {n D n' D' c} (h : Stands S v p c₀ M n D c) (e : ∀ j, level S n' D' j = level S n D j) : Stands S v p c₀ M n' D' c :=
  ⟨h.clear, fun j u => e j ▸ h.desk j u, h.rest, h.kept, h.trusted, h.marks, fun j => e j ▸ h.line j, fun ⟨j, u⟩ => h.stored ⟨j, e j ▸ u⟩, fun ⟨j, u⟩ => h.ran ⟨j, e j ▸ u⟩, fun j k u => h.took j k (e j ▸ u)⟩
/-- The bids b₀ start the task at the state c. -/
def Opens (S : Sc) (v : Sit → Vals) (p : ℕ) (b₀ : Sit → Bid) (c : Board) : Prop := (∀ key ∈ keyIn S.t, Named (seen c).events key) ∧ ∀ j ∈ goers S.t, ∀ d : Desk Tri,
  d.named = (c.state j).1.1.2.named → ∃ s κ, Gives j d (b₀ j) (.start p S.t s (partsOf S.t) (aboutOf S.t)) ∧ d.holds j W S.t (partsOf S.t) = some (v j, κ) ∧ κ.new = S.t.receivers
theorem whole (ok : Plot S v) (form : Forms S.t) (p b₀) : ∃ l : List (Sit × Bid), (∀ x ∈ l, x.2 = b₀ x.1 ∨ ∃ y, x.2 = .feed p y) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ goers S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M 32 ∅ (after o l c₀) := by
  refine all_rounds (N := 32) (X := fun n D => ∃ l : List (Sit × Bid), (∀ x ∈ l, x.2 = b₀ x.1 ∨ ∃ y, x.2 = .feed p y) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ goers S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M n D (after o l c₀)) (fun n _ D j hD ⟨l, same, h⟩ => ?_)
    (fun n _ ⟨l, same, h⟩ => ⟨l, same, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun j => by rw [level, level, lvl_next]⟩) ⟨[], nofun, fun _ _ _ _ _ _ _ _ _ _ z => z⟩ 32 le_rfl
  by_cases u : j ∈ goers S.t ∧ n ≤ takesOf S.t j
  swap
  · refine ⟨l, same, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun i => ?_⟩
    by_cases e : i = j
    · subst e; unfold level; split_ifs with w
      · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
      · rfl
    · exact level_other e
  obtain ⟨hj, hn⟩ := u
  refine ⟨l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun x v => (List.mem_append.1 v).elim (same x) fun v => by
    rw [List.mem_singleton.1 v]; dsimp only; split_ifs; exacts [.inl rfl, .inr ⟨_, rfl⟩], fun o a T c₀ M s q f m op z => ?_⟩
  have h := h o a T c₀ M s q f m op z
  rw [after_append, after_cons]
  generalize after o l c₀ = c at h ⊢
  have dk := h.desk j hj
  rw [level, if_pos hj, lvl_out hD, min_eq_left (by omega)] at dk
  show Stands S v p c₀ M n _ (eval o (rule.answer (.step j 0 (.inr _)) c)).2
  rcases n with _ | n
  · obtain ⟨κ₀, nm⟩ := dk.named
    obtain ⟨src, κ, g₁, g₂, g₃⟩ := op.2 j hj _ (nm.trans (by rw [if_neg (by omega), List.append_nil]))
    obtain ⟨x, w, e, cl⟩ := s c j _ _ (ne_of_mem_erase hj) h.clear g₁
    obtain ⟨d₁, d₂, -, d₄⟩ := dk.opens ok form (q j) (mem_of_mem_erase hj) g₂ g₃ src
    rw [if_pos rfl, e]
    exact h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ (ne_of_mem_erase hj) h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) (mem_of_mem_erase hj) (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    exact h.step hD hj hn m cl d₁ d₂ d₄ fun z u => by rw [d₃] at u; cases u
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
