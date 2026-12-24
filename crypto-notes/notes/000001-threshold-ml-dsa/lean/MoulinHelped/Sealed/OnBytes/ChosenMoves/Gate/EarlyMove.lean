import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Top
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.ControlStatement
/-! # A store in a move where old parties take no step -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After.Idle
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
open MoulinHelped.ByteMove.Six (S1 tb)
open MoulinHelped.Sealed.OnBytes.RunSix (two partsB Valued ProcPart Small)
open MoulinHelped.Sessions (holding share)
def goers (t : Task Tri) : Finset Sit := (seats t).filter fun j => t.receivers = ∅ ∨ j ∈ t.receivers
def Lone (x : Sit × Bid) : Prop := x.1 ∈ Tri.members 0 → x.2 = .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1) ∨ ∃ y, x.2 = .feed 0 y
section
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
theorem level_none (S : Sc) (n j) : level S n ∅ j = if j ∈ goers S.t then min n (takesOf S.t j + 1) else 0 := by rw [level, lvl_out (notMem_empty j)]
end
variable {S : Sc} {v : Sit → Vals}
theorem whole_by (ok : Plot S v) (form : Forms S.t) (p b₀) {P : Sit × Bid → Prop} (h₀ : ∀ j ∈ goers S.t, P (j, b₀ j))
    (h₁ : ∀ n, ∀ j ∈ goers S.t, n < takesOf S.t j → P (j, .feed p (.reply (replyTo S.t (S.B n) n j)))) : ∃ l, (∀ x ∈ l, P x) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ goers S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M 32 ∅ (after o l c₀) := by
  refine all_rounds (N := 32) (X := fun n D => ∃ l, (∀ x ∈ l, P x) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ goers S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M n D (after o l c₀)) (fun n _ D j hD ⟨l, pl, h⟩ => ?_)
    (fun n _ ⟨l, pl, h⟩ => ⟨l, pl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun j => by rw [level, level, lvl_next]⟩) ⟨[], nofun, fun _ _ _ _ _ _ _ _ _ _ z => z⟩ 32 le_rfl
  by_cases u : j ∈ goers S.t ∧ n ≤ takesOf S.t j
  swap
  · refine ⟨l, pl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun i => ?_⟩
    by_cases e : i = j
    · subst e; unfold level; split_ifs with w
      · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
      · rfl
    · exact level_other e
  obtain ⟨hj, hn⟩ := u
  refine ⟨l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun x u => (List.mem_append.1 u).elim (pl x) fun u => by
    rw [List.mem_singleton.1 u]; split_ifs; exacts [h₀ j hj, h₁ _ j hj (by omega)], fun o a T c₀ M s q f m op z => ?_⟩
  have h := h o a T c₀ M s q f m op z
  rw [after_append, after_cons]
  generalize after o l c₀ = c at h ⊢
  have dk := h.desk j hj
  rw [level, if_pos hj, lvl_out hD, min_eq_left (by omega)] at dk
  show Stands S v p c₀ M n _ (eval o (rule.answer (.step j 0 (.inr _)) c)).2
  rcases n with _ | n
  · obtain ⟨κ₀, nm⟩ := dk.named
    obtain ⟨src, κ, g₁, g₂, g₃⟩ := op.2 j hj _ (nm.trans (by rw [if_neg (by omega), List.append_nil]))
    obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear g₁
    obtain ⟨d₁, d₂, -, d₄⟩ := dk.opens ok form (q j) (mem_filter.1 hj).1 g₂ g₃ src
    rw [if_pos rfl, e]
    exact h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) (mem_filter.1 hj).1 (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    exact h.step hD hj hn m cl d₁ d₂ d₄ fun z u => by rw [d₃] at u; cases u
structure Halted (key : KeyInfo) (d : Vals) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j ∈ S1, let e := (c.state j).1.1.2; e.armed = [] ∧ e.procs 2 = none ∧ ∃ ring, e.named = [(zeros 64, moved key, d, ring)])
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tH key ∧ z.2.1 = one
  (line : ∀ j r, (ages (seen c) j r).Nodup) (trusted : Trusted (seen c)) (old : Stored (seen c) key) (new : Stored (seen c) (moved key)) (ran : Ran (seen c) (tH key) one)
theorem moved_idle : ∃ T l key d, key.committee = 0 ∧ Plain tK T ∧ (∀ x ∈ l, Lone x) ∧ ∀ T' m, Halted key d (after (tbl Chain.table T T' m) l start) ∧ ∀ j ∈ Tri.members 0, ages (seen (after (tbl Chain.table T T' m) l start)) j one = [] := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, tg, d, same⟩ := plots' formPart
  have a₁ : goers S.t = Tri.members 0 := by
    rw [goers, show seats S.t = Tri.members 0 from t₁ ▸ MoulinHelped.ByteMove.Hand.Script.Kind.act rfl, show S.t.receivers = ∅ from t₁ ▸ rfl]; decide
  have a₂ : goers S'.t = Tri.members 1 := by
    rw [goers, show seats S'.t = univ from t₂ ▸ all_seats _, show S'.t.receivers = Tri.members 1 from t₂ ▸ rfl]; decide
  have far (j : Sit) : j ∈ Tri.members 1 → j ∈ Tri.members 0 → False := by revert j; decide
  obtain ⟨l₁, p₁, w₁⟩ := whole_by ok (formPart _ ok.kind) 0 (fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) (P := Lone)
    (fun j _ _ => .inl rfl) fun n j _ _ _ => .inr ⟨_, rfl⟩
  obtain ⟨l₂, p₂, h₂⟩ := whole_by ok' (formPart _ ok'.kind) 1 (fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)) (P := Lone)
    (fun j u v => (far j (a₂ ▸ u) v).elim) fun n j u _ v => (far j (a₂ ▸ u) v).elim
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  have pl : Plain tK S.T := t₁ ▸ ok.ok.plain
  refine ⟨S.T, l₁ ++ l₂, S.key, d, home, pl, fun x u => (List.mem_append.1 u).elim (p₁ x) (p₂ x), fun T' m => ?_⟩
  rw [← tg]
  let a := asks S.g S.T T' m
  have q (i) : Quiet S.g S.T i (a i) := quiet pl
  have st : Steps (tbl S.g S.T T' m) a := fun c i b x h hb => follows c i _ _ h (.old hb)
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  have z₁ := w₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  generalize hc : after (tbl S.g S.T T' m) l₁ start = c at z₁
  have lv (j) (u : j ∈ Tri.members 0) : level S 32 ∅ j = 32 := by rw [level_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  have z₂ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₂]; rintro _ ⟨⟩; exact key₁, fun j _ d e => by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      by_cases u : j ∈ Tri.members 0
      · obtain ⟨κ, w⟩ := held j u
        have w : d.named.lookup (zeros 64) = some (S.key, S.v j, κ) := by rw [e, w]; exact List.lookup_cons_self
        beta_reduce
        rw [if_pos u, if_pos u]
        refine ⟨_, ⟨κ, Tri.members 1⟩, .hand _ _ u home w, (if_pos rfl).trans ((if_pos u).trans ?_), rfl⟩
        show (d.named.lookup (zeros 64)).bind _ = _
        rw [w]; exact if_pos rfl
      · beta_reduce
        rw [if_neg u, if_neg u]
        exact ⟨_, ⟨fun _ => none, Tri.members 1⟩, .join _ ((other j).1 u) home, (if_pos rfl).trans (if_neg u), rfl⟩⟩
    ⟨z₁.clear, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ goers S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  rw [show after (tbl S.g S.T T' m) (l₁ ++ l₂) start = after (tbl S.g S.T T' m) l₂ c from hc ▸ after_append ..]
  generalize after (tbl S.g S.T T' m) l₂ c = c' at z₂ ⊢
  have lv' (j) (u : j ∈ Tri.members 1) : level S' 32 ∅ j = 9 := by rw [level_none, a₂, if_pos u, t₂, show takesOf (tH S.key) j = 8 from if_neg ((other j).2 u)]; rfl
  have stored {w : Log (layered W)} {key} : Named w.events key → Stored w key := fun ⟨i, r, x, y, n, u, v, _⟩ => ⟨i, r, x, y, n, u, v⟩
  refine ⟨⟨z₂.clear, fun i u => ?_, z₂.marks, fun j => (z₂.line j).1, z₂.trusted, stored (let ⟨i, r, x, y, n, u, v⟩ := key₁; ⟨i, r, x, y, n, z₂.kept u, v⟩),
    stored ((show S'.key = moved S.key from k₂) ▸ z₂.stored ⟨j₁, by rw [lv' _ (by decide), t₂, s₂]; show 3 + 5 < 9; decide⟩), ?_⟩, fun j u => List.eq_nil_iff_forall_not_mem.2 fun k h => by
      have := (z₂.line j).2.1 k (by rw [t₂]; exact h)
      rw [level_none, a₂, if_neg fun v => far j v u] at this; omega⟩
  · have dk := z₂.desk i (a₂ ▸ u)
    obtain ⟨κ, w⟩ := dk.named
    rw [lv' i u, if_pos (by rw [t₂, s₂]; show 3 + 5 < 9; decide), z₁.rest i (a₁ ▸ (other i).2 u), k₂, same i u] at w
    exact ⟨dk.armed, dk.free 2 (.inl (by decide)), κ, w⟩
  · have := z₂.ran ⟨j₁, by rw [lv' _ (by decide)]; decide⟩
    rwa [t₂] at this
theorem earlyInMove : EarlyInMove := by
  obtain ⟨T, l, key, d, home, -, -, h⟩ := moved_idle
  obtain ⟨b, idle⟩ := h T 0
  have ran {t rid} (v : Ran (seen (after (tbl Chain.table T T 0) l start)) t rid) : t = tK ∧ rid = 0 ∨ t = tH key ∧ rid = one := by
    obtain ⟨_, _, _, _, _, _, m, e⟩ := v
    exact (b.marks _ _ _ _ _ m).2 _ e
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have cp : Caps (seen (after (tbl Chain.table T T 0) l start)) := ⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (nomatch ·.1), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.2)⟩
  have nk (r) : ¬ Ran (seen (after (tbl Chain.table T T 0) l start)) (.keygen 1) r := fun v => (ran v).elim (fun u => absurd (MoulinHelped.Task.keygen.inj u.1) (by decide)) (nomatch ·.1)
  have nw := b.new
  have ne : (Tri.members 0).Nonempty := by decide
  suffices ng : ¬ Gated (seen (after (tbl Chain.table T T 0) l start)) by
    have o := b.old; have rn := b.ran; have tr := b.trusted; have ln := b.line
    exact ⟨Tri, kem, tbl Chain.table T T 0, l, MoulinHelped.Witness.trio_ok 2, rfl, _, opened _, ng, tr, cp, ln, key, _, 1, one, o, by rw [code_one]; exact nw, rn, ne, idle, nk⟩
  intro g
  obtain ⟨i, run, x, y, n, e, st⟩ := b.new
  obtain ⟨l₁, l₂, sp⟩ := List.append_of_mem e
  obtain ⟨t, rid, k, mk, -, -, same, -, -, -, -, steps⟩ := g l₁ i run x y n l₂ sp (moved key) st
  rcases (b.marks _ _ _ _ _ e).2 _ mk with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · exact absurd (show Tri.members 1 = Tri.members 0 from same) (by decide)
  · obtain ⟨run', x', y', n', e', mk'⟩ := steps ⟨0, by decide⟩ (mem_sdiff.2 ⟨by rw [all_seats]; exact mem_univ _, notMem_empty _⟩) 0 (by decide)
    have : 0 ∈ ages (seen (after (tbl Chain.table T T 0) l start)) ⟨0, by decide⟩ one := by
      refine List.mem_filterMap.2 ⟨_, sp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ e'), ?_⟩
      obtain ⟨_, _, _, _, _, _, _⟩ := y'
      dsimp only at mk'; subst mk'; simp
    rw [idle _ (by decide)] at this; cases this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After.Idle
