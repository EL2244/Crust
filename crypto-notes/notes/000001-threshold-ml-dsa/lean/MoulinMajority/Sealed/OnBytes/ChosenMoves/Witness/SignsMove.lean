import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresTop
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Vetted.Proof
/-! # Key runs whose bids and steps are known -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Vetted
open Classical Finset Function Common Common.Threshold Common.Hop
theorem grows {G : Setup} {K : MoulinMajority.Kem} (c : Config (onBytes K G)) (i run x) :
    Leaves (fun r => c.log.events ⊆ r.2.log.events) ((plainModel K G).answer (.step i run x) c) := by
  rw [Model.answer]
  split_ifs
  swap; · exact fun _ m => m
  exact Rule.leaves_bind (Rule.leaves_true _) fun u _ => Rule.leaves_bind (Rule.leaves_true _) fun ⟨⟨y, s⟩, sh⟩ _ => fun _ m => .tail _ m
theorem grows' {G : Setup} {K : MoulinMajority.Kem} (c : Config (onBytes K G)) (i run x o r) (m : r ∈ (fixed o ((plainModel K G).answer (.step i run x) c)).support) : c.log.events ⊆ r.2.log.events :=
  leaves_at (grows c i run x) r m
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Vetted
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinMajority.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)

section
def sits (t : Task Tri) : Finset Sit := seats t ∩ univ
variable (S : Sc) (v : Sit → Vals) (p : ℕ) (c₀ : Board) (M : Task Tri → Dig → Prop)
def levelN (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ sits S.t then min (lvl n D j) (takesOf S.t j + 1) else 0
/-- Each party of the task stands at its level, from the state c₀ on, and has taken each step below it. -/
structure StandsN (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j ∈ sits S.t, Desked S v p (c₀.state j).1.1.2.named (levelN S n D j) j (c.state j).1.1.2)
  (rest : ∀ j ∉ sits S.t, (c.state j).1.1.2 = (c₀.state j).1.1.2) (kept : (seen c₀).events ⊆ (seen c).events) (trusted : Trusted (seen c))
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, M z.1 z.2.1
  line : ∀ j, (∀ r, (ages (seen c) j r).Nodup) ∧ (∀ k ∈ ages (seen c) j (ridAt S.t), k + 1 < levelN S n D j) ∧ ∀ r ≠ ridAt S.t, ages (seen c) j r = ages (seen c₀) j r
  stored : (∃ j, passAt S.t + S.sto < levelN S n D j) → Named (seen c).events S.key
  ran : (∃ j, 1 < levelN S n D j) → Ran (seen c) S.t (ridAt S.t)
  took : ∀ j k, k + 1 < levelN S n D j → TookStep (seen c).events j S.t (ridAt S.t) k
variable {S v p c₀ M}
theorem levelN_other {n D} {i j : Sit} (u : i ≠ j) : levelN S n (insert j D) i = levelN S n D i := by rw [levelN, levelN, lvl_other u]
theorem StandsN.step {n D c j} (h : StandsN S v p c₀ M n D c) (hD : j ∉ D) (hj : j ∈ sits S.t) (hn : n ≤ takesOf S.t j) (hM : M S.t (ridAt S.t)) {b} {y : Said Tri} {d u w}
    (cl : Clear ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j ((((0, 0), d), u), w), c.shared⟩)
    (d₁ : Desked S v p (c₀.state j).1.1.2.named (n + 1) j d) (d₂ : y.mark = if n = 0 then none else some (S.t, ridAt S.t, n - 1))
    (d₃ : n = passAt S.t + S.sto → y.stored = some S.key ∧ y.name = zeros 64) (d₄ : ∀ z ∈ y.trusts, z.1 = zeros 64 ∧ Named (seen c₀).events z.2) :
    StandsN S v p c₀ M n (insert j D) ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j ((((0, 0), d), u), w), c.shared⟩ := by
  have ag (i r) := ages_add (seen c) j (.inr (.copy 0 0)) y i r (t := S.t) (rid := ridAt S.t) (k := if n = 0 then none else some (n - 1)) (by rw [d₂]; split_ifs <;> rfl)
  have old : levelN S n D j = n := by rw [levelN, if_pos hj, lvl_out hD]; omega
  have new : levelN S n (insert j D) j = n + 1 := by rw [levelN, if_pos hj, lvl_self]; omega
  have more {key} : Named (seen c).events key → Named ((seen c).add (.step j 0 (.inr (.copy 0 0)) y [])).events key :=
    fun ⟨k, run, x, y, l, t, t'⟩ => ⟨k, run, x, y, l, .tail _ t, t'⟩
  refine ⟨cl, fun i hi => ?_, fun i hi => ?_, fun _ m => .tail _ (h.kept m), trusted_add h.trusted _ _ fun z m => (d₄ z m).imp_right fun ⟨k, run, x, y, l, t, t'⟩ =>
    ⟨k, run, x, y, l, h.kept t, t'⟩, fun i run x y l v => ?_, fun i => ?_, fun ⟨i, v⟩ => ?_, fun ⟨i, v⟩ => ?_, fun i k v => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [new, update_self]; exact d₁
    · dsimp only; rw [levelN_other v, update_of_ne v]; exact h.desk i hi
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
      · rw [if_neg fun e => v e.1, levelN_other (Ne.symm v)]; exact l₂
  · by_cases w : i = j
    · subst w; rw [new] at v
      by_cases e : n = passAt S.t + S.sto
      · exact ⟨i, 0, _, _, [], .head _, d₃ e⟩
      · exact more (h.stored ⟨i, by omega⟩)
    · rw [levelN_other w] at v; exact more (h.stored ⟨i, v⟩)
  · by_cases w : i = j
    · subst w; rw [new] at v
      exact ⟨i, 0, _, _, n - 1, [], .head _, d₂.trans (if_neg (by omega))⟩
    · rw [levelN_other w] at v
      obtain ⟨k, run, x, y, m, l, t, t'⟩ := h.ran ⟨i, v⟩
      exact ⟨k, run, x, y, m, l, .tail _ t, t'⟩
  · by_cases w : i = j ∧ k + 1 = n
    · obtain ⟨rfl, rfl⟩ := w
      exact ⟨0, _, _, [], .head _, d₂.trans (if_neg (by omega))⟩
    · have v' : k + 1 < levelN S n D i := by
        by_cases e : i = j
        · subst e; rw [new] at v; rw [old]; have := not_and.1 w rfl; omega
        · rwa [levelN_other e] at v
      obtain ⟨run, x, y, l, t, t'⟩ := h.took i k v'
      exact ⟨run, x, y, l, .tail _ t, t'⟩
theorem StandsN.same {n D n' D' c} (h : StandsN S v p c₀ M n D c) (e : ∀ j, levelN S n' D' j = levelN S n D j) : StandsN S v p c₀ M n' D' c :=
  ⟨h.clear, fun j u => e j ▸ h.desk j u, h.rest, h.kept, h.trusted, h.marks, fun j => e j ▸ h.line j, fun ⟨j, u⟩ => h.stored ⟨j, e j ▸ u⟩, fun ⟨j, u⟩ => h.ran ⟨j, e j ▸ u⟩, fun j k u => h.took j k (e j ▸ u)⟩
/-- The bids b₀ start the task at the state c. -/
def OpensN (S : Sc) (v : Sit → Vals) (p : ℕ) (b₀ : Sit → Bid) (c : Board) : Prop := (∀ key ∈ keyIn S.t, Named (seen c).events key) ∧ ∀ j ∈ sits S.t, ∀ d : Desk Tri,
  d.named = (c.state j).1.1.2.named → ∃ s κ, Gives j d (b₀ j) (.start p S.t s (partsOf S.t) (aboutOf S.t)) ∧ d.holds j W S.t (partsOf S.t) = some (v j, κ) ∧ κ.new = S.t.receivers
theorem levelN_none (S : Sc) (n j) : levelN S n ∅ j = if j ∈ sits S.t then min n (takesOf S.t j + 1) else 0 := by rw [levelN, lvl_out (notMem_empty j)]
end
/-- The gate for the stores at committee ρ. -/
def GatedAt (ρ : ℕ) (w : Log (layered W)) : Prop := ∀ l i run x y notes l', w.events = l ++ .step i run x y notes :: l' → ∀ key ∈ y.stored, key.committee = ρ → ∃ t rid n, y.mark = some (t, rid, n) ∧
  ¬ t matches .batch .. ∧ i ∈ Tri.members (target t) ∧ Tri.members key.committee = Tri.members (target t) ∧ key.runNo = code rid ∧ key.keyNo = (keyIn t).elim (code rid) (·.keyNo) ∧
  t.Ok ∧ (∀ k ∈ keyIn t, (key.rho, key.t) = (k.rho, k.t)) ∧ ∀ j ∈ everyone t \ Tri.corrupt, ∀ k < 5, TookStep l' j t rid k
theorem gated_add {ρ} {w : Log (layered W)} (h : GatedAt ρ w) (i x) {y : Said Tri} (u : ∀ key ∈ y.stored, key.committee = ρ → ∃ t rid n, y.mark = some (t, rid, n) ∧
    ¬ t matches .batch .. ∧ i ∈ Tri.members (target t) ∧ Tri.members key.committee = Tri.members (target t) ∧ key.runNo = code rid ∧ key.keyNo = (keyIn t).elim (code rid) (·.keyNo) ∧
    t.Ok ∧ (∀ k ∈ keyIn t, (key.rho, key.t) = (k.rho, k.t)) ∧ ∀ j ∈ everyone t \ Tri.corrupt, ∀ k < 5, TookStep w.events j t rid k) : GatedAt ρ (w.add (.step i 0 x y [])) := by
  intro l j run x' y' n l' e z m
  cases l with
  | nil =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases e₁
    exact e₂ ▸ u z m
  | cons _ l => exact h l j run x' y' n l' (List.cons.inj e).2 z m
def Fine (S : Sc) : Prop := ∀ j ∈ sits S.t, passAt S.t + S.sto ≤ takesOf S.t j → S.key.committee = 1 →
  ¬ S.t matches .batch .. ∧ j ∈ Tri.members (target S.t) ∧ Tri.members S.key.committee = Tri.members (target S.t) ∧ S.key.runNo = code (ridAt S.t) ∧ S.key.keyNo = (keyIn S.t).elim (code (ridAt S.t)) (·.keyNo) ∧
  S.t.Ok ∧ (∀ k ∈ keyIn S.t, (S.key.rho, S.key.t) = (k.rho, k.t)) ∧ 6 ≤ passAt S.t + S.sto ∧ ∀ i ∈ everyone S.t, i ∈ sits S.t ∧ 5 ≤ takesOf S.t i
variable {S : Sc} {v : Sit → Vals}
theorem Desked.feeds' {j : Sit} {n p : ℕ} {a : (x : Wish Tri) → x.Ans} {N} (ok : Plot S v) (form : Forms S.t) {T} (q : Quiet S.g T j a) (hj : j ∈ seats S.t)
    (flows : ∀ i h out, a (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) (hn : n < takesOf S.t j) {d : Desk Tri} (h : Desked S v p N (n + 1) j d) :
    (eval a (d.step j W (.inr (.feed p (.reply (replyTo S.t (S.B n) n j)))))).1.stored = if n + 1 = passAt S.t + S.sto then some S.key else none := by
  obtain ⟨x, hx, sit⟩ := h.seat n rfl
  obtain ⟨w, b, y, e, dp, sit', st⟩ := takes ok form q hj flows hn sit
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, h.armed, e, eval_pure]
  split_ifs at st ⊢ with c
  · obtain ⟨r, rfl, w⟩ := Option.map_eq_some_iff.1 st
    exact congrArg some (congrArg Prod.fst w)
  · rw [Option.map_eq_none_iff.1 st]; rfl
theorem wholeG (ok : Plot S v) (form : Forms S.t) (p b₀) (H : Fine S) : ∃ l, (∀ x ∈ l, (∃ y, x.2 = Bid.feed p y) ∨ x.2 = b₀ x.1) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ sits S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → OpensN S v p b₀ c₀ →
    StandsN S v p c₀ M 0 ∅ c₀ → StandsN S v p c₀ M 28 ∅ (after o l c₀) ∧ (GatedAt 1 (seen c₀) → GatedAt 1 (seen (after o l c₀))) := by
  refine all_rounds (N := 28) (X := fun n D => ∃ l, (∀ x ∈ l, (∃ y, x.2 = Bid.feed p y) ∨ x.2 = b₀ x.1) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ sits S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → OpensN S v p b₀ c₀ →
    StandsN S v p c₀ M 0 ∅ c₀ → StandsN S v p c₀ M n D (after o l c₀) ∧ (GatedAt 1 (seen c₀) → GatedAt 1 (seen (after o l c₀)))) (fun n _ D j hD ⟨l, hl, h⟩ => ?_)
    (fun n _ ⟨l, hl, h⟩ => ⟨l, hl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).imp_left fun u => u.same fun j => by rw [levelN, levelN, lvl_next]⟩) ⟨[], nofun, fun _ _ _ _ _ _ _ _ _ _ z => ⟨z, id⟩⟩ 28 le_rfl
  by_cases u : j ∈ sits S.t ∧ n ≤ takesOf S.t j
  swap
  · refine ⟨l, hl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).imp_left fun hs => hs.same fun i => ?_⟩
    by_cases e : i = j
    · subst e; unfold levelN; split_ifs with w
      · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
      · rfl
    · exact levelN_other e
  obtain ⟨hj, hn⟩ := u
  refine ⟨l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by
    rw [List.mem_singleton.1 m]; dsimp only; split_ifs; exacts [.inr rfl, .inl ⟨_, rfl⟩], fun o a T c₀ M s q f m op z => ?_⟩
  obtain ⟨h, gt⟩ := h o a T c₀ M s q f m op z
  rw [after_append, after_cons]
  generalize after o l c₀ = c at h gt ⊢
  have dk := h.desk j hj
  rw [levelN, if_pos hj, lvl_out hD, min_eq_left (by omega)] at dk
  show StandsN S v p c₀ M n _ (eval o (rule.answer (.step j 0 (.inr _)) c)).2 ∧ (_ → GatedAt 1 (seen (eval o (rule.answer (.step j 0 (.inr _)) c)).2))
  rcases n with _ | n
  · obtain ⟨κ₀, nm⟩ := dk.named
    obtain ⟨src, κ, g₁, g₂, g₃⟩ := op.2 j hj _ (nm.trans (by rw [if_neg (by omega), List.append_nil]))
    obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear g₁
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.opens ok form (q j) (mem_inter.1 hj).1 g₂ g₃ src
    rw [if_pos rfl, e]
    exact ⟨h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩, fun g => gated_add (gt g) _ _ fun k u => by rw [d₃] at u; cases u⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) (mem_inter.1 hj).1 (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    refine ⟨h.step hD hj hn m cl d₁ d₂ d₄ fun z u => (by rw [d₃] at u; cases u), fun g => gated_add (gt g) _ _ fun k u hk => ?_⟩
    have st := dk.feeds' ok form (q j) (mem_inter.1 hj).1 (f j hj) hn
    rw [st] at u
    split_ifs at u with b
    swap; · cases u
    obtain rfl : S.key = k := Option.some.inj u
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, six, all⟩ := H j hj (b ▸ hn) hk
    refine ⟨S.t, ridAt S.t, n, d₂, p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun i hi k hk => h.took i k ?_⟩
    obtain ⟨a₁, a₂⟩ := all i (mem_sdiff.1 hi).1
    have : n + 1 ≤ lvl (n + 1) D i := by unfold lvl; split_ifs <;> omega
    rw [levelN, if_pos a₁]; omega
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
