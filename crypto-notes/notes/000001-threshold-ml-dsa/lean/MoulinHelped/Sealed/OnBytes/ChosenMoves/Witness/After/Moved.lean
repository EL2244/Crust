import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Table
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Script
/-! # The key is made and moved at the table of the run that signs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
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
variable {S : Sc} {v : Sit → Vals}
theorem whole_by (ok : Plot S v) (form : Forms S.t) (p b₀) {P : Sit × Bid → Prop} (h₀ : ∀ j, P (j, b₀ j))
    (h₁ : ∀ n j, n < takesOf S.t j → P (j, .feed p (.reply (replyTo S.t (S.B n) n j)))) : ∃ l, (∀ x ∈ l, P x) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ seats S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M 32 ∅ (after o l c₀) := by
  refine all_rounds (N := 32) (X := fun n D => ∃ l, (∀ x ∈ l, P x) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ seats S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M n D (after o l c₀)) (fun n _ D j hD ⟨l, pl, h⟩ => ?_)
    (fun n _ ⟨l, pl, h⟩ => ⟨l, pl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun j => by rw [level, level, lvl_next]⟩) ⟨[], nofun, fun _ _ _ _ _ _ _ _ _ _ z => z⟩ 32 le_rfl
  by_cases u : j ∈ seats S.t ∧ n ≤ takesOf S.t j
  swap
  · refine ⟨l, pl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun i => ?_⟩
    by_cases e : i = j
    · subst e; unfold level; split_ifs with w
      · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
      · rfl
    · exact level_other e
  obtain ⟨hj, hn⟩ := u
  refine ⟨l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun x u => (List.mem_append.1 u).elim (pl x) fun u => by
    rw [List.mem_singleton.1 u]; split_ifs; exacts [h₀ j, h₁ _ j (by omega)], fun o a T c₀ M s q f m op z => ?_⟩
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
    obtain ⟨d₁, d₂, -, d₄⟩ := dk.opens ok form (q j) hj g₂ g₃ src
    rw [if_pos rfl, e]
    exact h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) hj (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    exact h.step hD hj hn m cl d₁ d₂ d₄ fun z u => by rw [d₃] at u; cases u
/-- The key after the move. -/
def moved (key : KeyInfo) : KeyInfo := { key with runNo := 1, committee := 1 }
/-- The state after the move. -/
structure Begun (key : KeyInfo) (d : Vals) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j ∈ S1, let e := (c.state j).1.1.2; e.armed = [] ∧ e.procs 2 = none ∧ ∃ ring, e.named = [(zeros 64, moved key, d, ring)])
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tH key ∧ z.2.1 = one
  (line : ∀ j r, (ages (seen c) j r).Nodup) (trusted : Trusted (seen c)) (old : Stored (seen c) key) (new : Stored (seen c) (moved key)) (ran : Ran (seen c) (tH key) one)
  took : ∀ i, ∀ k < 5, ∃ run x y n, .step i run x y n ∈ (seen c).events ∧ y.mark = some (tH key, one, k)
theorem moved_at {P : Sit × Bid → Prop} (h₀ : ∀ j t p joins, Kind t → (Option.isSome joins → t ≠ tK) → P (j, .open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1)))
    (h₁ : ∀ t b n j p, Kind t → n < takesOf t j → P (j, .feed p (.reply (replyTo t b n j)))) :
    ∃ T l key d, key.committee = 0 ∧ Plain tK T ∧ (∀ x ∈ l, P x) ∧ ∀ T' m, Begun key d (after (tbl Chain.table T T' m) l start) := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, tg, d, same⟩ := plots' formPart
  obtain ⟨l₁, p₁, w₁⟩ := whole_by ok (formPart _ ok.kind) 0 (fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) (P := P)
    (fun j => h₀ j _ _ _ (.inl rfl) nofun) fun n j u => h₁ _ _ n j _ ok.kind u
  obtain ⟨l₂, p₂, h₂⟩ := whole_by ok' (formPart _ ok'.kind) 1 (fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)) (P := P)
    (fun j => h₀ j _ _ _ (t₂ ▸ ok'.kind) fun _ => nofun) fun n j u => h₁ _ _ n j _ ok'.kind u
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : seats S.t = Tri.members 0 := t₁ ▸ MoulinHelped.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : seats S'.t = univ := t₂ ▸ all_seats _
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
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ seats S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  rw [show after (tbl S.g S.T T' m) (l₁ ++ l₂) start = after (tbl S.g S.T T' m) l₂ c from hc ▸ after_append ..]
  generalize after (tbl S.g S.T T' m) l₂ c = c' at z₂ ⊢
  have lv' (j) (u : j ∈ Tri.members 1) : level S' 32 ∅ j = 9 := by rw [level_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) j = 8 from if_neg ((other j).2 u)]; rfl
  have stored {w : Log (layered W)} {key} : Named w.events key → Stored w key := fun ⟨i, r, x, y, n, u, v, _⟩ => ⟨i, r, x, y, n, u, v⟩
  refine ⟨z₂.clear, fun i u => ?_, z₂.marks, fun j => (z₂.line j).1, z₂.trusted, stored (let ⟨i, r, x, y, n, u, v⟩ := key₁; ⟨i, r, x, y, n, z₂.kept u, v⟩),
    stored ((show S'.key = moved S.key from k₂) ▸ z₂.stored ⟨j₁, by rw [lv' _ (by decide), t₂, s₂]; show 3 + 5 < 9; decide⟩), ?_, fun i k hk => ?_⟩
  · have dk := z₂.desk i (a₂ ▸ mem_univ i)
    obtain ⟨κ, w⟩ := dk.named
    rw [lv' i u, if_pos (by rw [t₂, s₂]; show 3 + 5 < 9; decide), z₁.rest i (a₁ ▸ (other i).2 u), k₂, same i u] at w
    exact ⟨dk.armed, dk.free 2 (.inl (by decide)), κ, w⟩
  · have := z₂.ran ⟨j₁, by rw [lv' _ (by decide)]; decide⟩
    rwa [t₂] at this
  · have := z₂.took i k (by rw [level_none, if_pos (a₂ ▸ mem_univ i), t₂]; unfold takesOf; dsimp only; split_ifs <;> omega)
    rw [t₂] at this; exact this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
