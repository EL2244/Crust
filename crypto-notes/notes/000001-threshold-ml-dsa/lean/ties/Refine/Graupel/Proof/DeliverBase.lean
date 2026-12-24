import Refine.Graupel.Proof.DeliverHost
import Refine.Graupel.Proof.GameStepW1
import Refine.Graupel.Proof.HashSeparates
import Refine.GraupelFhe.Proof.Engine
/-! # Replies and messages as bytes, and one round of the crate's coordinator -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Finset Function Common Common.Threshold Rust _root_.Graupel Deployment
open _root_.Graupel.Control (Plays Conf sure_all)
variable (D : Deployment) (O : Table') (t : Task) (msg : Bytes)

theorem got_ok {α ε : Type} {c : Result (core.result.Result α ε)} {y : α} (h : c = .ok (.Ok y)) : got c = some y := by
  have e : ∃ y, c = .ok (.Ok y) := ⟨y, h⟩
  rw [got, dif_pos e]
  exact congrArg some (core.result.Result.Ok.inj (Refine.GraupelFhe.ok_inj e.choose_spec h))
theorem choose_eq {α : Type} {P : α → Prop} {x d : α} (h : P x) (u : ∀ y, P y → y = x) : Deployment.choose P d = x := by
  have e : ∃ x, P x := ⟨x, h⟩
  rw [Deployment.choose, dif_pos e]; exact u _ e.choose_spec

/-! ## Lengths -/
theorem flat_le {α β : Type} (l : List α) (f : α → List β) (m : ℕ) (h : ∀ a, (f a).length ≤ m) :
    (l.flatMap f).length ≤ m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem pack_le {m : ℕ} (h : m ≤ 2 ^ 64) (v : List ℕ) : (pack m v).length ≤ 8 * v.length := by
  have : (m - 1).size ≤ 64 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul_left v.length this
  rw [pack_length]; omega
theorem entries_flat_le {β : Type} {n : ℕ} (x : Fin n → Option β) (f : β → Bytes) (m : ℕ) (h : ∀ a, (f a).length ≤ m) :
    ((entries x).flatMap f).length ≤ m * n := (flat_le _ f m h).trans (Nat.mul_le_mul_left _ (Hash.entries_le x))
theorem reply_short (n : ℕ) (o : Output) : ∀ b ∈ reply n o, b.length + 321 ≤ Usize.max := by
  have big := usize_big
  intro b hb
  cases o <;> simp only [reply, Option.mem_def, reduceCtorEq, Option.some.injEq] at hb <;> subst hb
  · simp; omega
  · simp; omega
  · simp; omega
  · rename_i rid x
    have h1 := entries_flat_le x (fun v => pack (2 ^ 14) (vals v.2)) (8 * 1536) fun v =>
      (pack_le (by norm_num) _).trans (by rw [Hash.vals_len])
    have h2 := Hash.entries_le x
    rw [List.length_append, List.length_append, List.length_ofFn, row_length, List.length_map]; omega
  · rename_i v m g
    have h1 := Hash.row_entries_le m; have h2 := Hash.row_entries_le g
    rw [List.length_append]; omega
  · rename_i x
    have := entries_flat_le x (fun v => pack (2 ^ 8 * P4) [v.val]) 8 fun v => pack_le (by decide) _
    omega
  · rename_i x
    have := entries_flat_le x (fun v => pack (2 ^ 11) ((vals v.1).take (lockPlaces n)) ++ pack (2 ^ 8 * q) (vals v.2))
      (8 * 16384 + 8 * 1280) fun v => by
        have h1 := pack_le (m := 2 ^ 11) (by norm_num) ((vals v.1).take (lockPlaces n))
        have h2 := pack_le (m := 2 ^ 8 * q) (by decide) (vals v.2)
        rw [List.length_take, Hash.vals_len] at h1; rw [Hash.vals_len] at h2
        rw [List.length_append]; omega
    omega

/-! ## Replies -/
theorem mapM_vector (l : List Party) (g : Party → Option Bytes) (h : ∀ j ∈ l, ∃ b, g j = some b ∧ b.length + 321 ≤ Usize.max) :
    ∃ v, (l.mapM fun j => (g j).bind vector) = some v ∧ v.map (fun y => some (bytes y.val)) = l.map g := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons j l ih =>
    obtain ⟨b, e, hb⟩ := h j (by simp)
    obtain ⟨v, hv, e'⟩ := ih fun i hi => h i (by simp [hi])
    obtain ⟨u, hu, eu⟩ := Refine.Graupel.GameStepW1.vector_bytes b hb
    exact ⟨u :: v, by simp [List.mapM_cons, e, hu, hv], by simp [e, e', eu]⟩
theorem replies_listed (n : ℕ) (f : Party → Output) (h : ∀ j ∈ t.signers, (reply n (f j)).isSome) :
    ∃ m, replies t (enc n (listed t f)) = some m ∧ Sent m t.signers fun j => reply n (f j) := by
  have e : ∀ j ∈ t.signers.sort, enc n (listed t f) j = reply n (f j) := fun j hj => by
    simp [enc, listed, (mem_sort _).1 hj]
  obtain ⟨v, hv, ev⟩ := mapM_vector t.signers.sort (enc n (listed t f)) fun j hj => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h j ((mem_sort _).1 hj))
    exact ⟨b, (e j hj).trans hb, reply_short n _ b hb⟩
  have hl : v.length ≤ Usize.max := by
    have := congrArg List.length ev; have := card_le t.signers; have := usize_big
    simp only [List.length_map, length_sort] at *; omega
  refine ⟨.from v hl, by rw [replies, hv, Option.bind_some, dif_pos hl], ?_⟩
  rw [Sent, Slice.from_val, ev]; exact List.map_congr_left e

/-! ## One round -/
/-- The crate's coordinator, through the relay. -/
def run (p : D.Player (List Bytes)) (w : Record) : Control.Player D.F D.T D.N (List Bytes) := Prod.fst <$> p.serve D.host w
def Below (pk : PK) (p p' : Control.Player D.F D.T D.N (List Bytes)) : Prop :=
  ∀ w, chance D.F D.T D.N O (listWin D.F D.T D.N O msg pk) p w ≤ chance D.F D.T D.N O (listWin D.F D.T D.N O msg pk) p' w
variable {D O t msg}
theorem below_exchange {pk} {α β : Type} [Nonempty β] {r n xc x w} {aft : ByParty Output → Record} {P : ByParty Output → β → Prop}
    {k : β → Control.Player D.F D.T D.N (List Bytes)} {f : Replies → Result (core.result.Result α graupel.Abort)}
    {k' : α → D.Player (List Bytes)} (hask : (D.ask r xc t.signers.toList).serve D.host w =
      (fun ρ => (enc n ρ, aft ρ)) <$> Control.round D.F D.T D.N r x t.signers.toList)
    (h : ∀ ρ y, P ρ y → ∃ m a, replies t (enc n ρ) = some m ∧ f m = .ok (.Ok a) ∧ Below D O msg pk (k y) (run D (k' a) (aft ρ))) :
    Below D O msg pk (heard D.F D.T D.N t r x P k) (run D (D.exchange t r xc f k') w) := by
  intro g
  have e : run D (D.exchange t r xc f k') w = Control.round D.F D.T D.N r x t.signers.toList >>= fun ρ =>
      run D (((replies t (enc n ρ)).bind fun m => got (f m)).elim (pure []) k') (aft ρ) := by
    rw [run, exchange, serve_seq, hask, _root_.bind_map_left, _root_.map_bind]; rfl
  rw [e, heard, hear]
  refine chance_both (P := fun _ => True) (sure_all _ fun _ => trivial) ?_
  rintro ⟨ρ, g⟩ -
  dsimp only
  split
  · obtain ⟨m, a, e1, e2, le⟩ := h ρ _ (pick_spec ‹_›)
    rw [e1, Option.bind_some, got_ok e2]; exact le g
  · rw [chance_nil]; exact zero_le

variable (t) in
/-- The signers are honest and stand at these phases, hold the batch b, and the commands are few. -/
structure At (w : Record) (n : ℕ) (p₀ p₁ : Phase) (b : Option Digest) : Prop where
  (clean : ∀ j ∈ t.signers, ¬ w.corrupt j) (first : ∀ j ∈ t.signers, w.run j 0 = p₀)
  (second : ∀ j ∈ t.signers, w.run j 1 = p₁) (few : w.commands.length ≤ n)
  (ready : ∀ j ∈ t.signers, ∀ d ∈ b, w.ready j d = some t)
theorem At.next {w n p₀ p₁ b p₀' p₁' b' cs r x} {f : Party → Output} (h : At t w n p₀ p₁ b) (hc : cs.length ≤ 1)
    (u : ∀ j ∈ t.signers, ∀ w' : Record, w'.run j 0 = p₀ → w'.run j 1 = p₁ → (∀ d ∈ b, w'.ready j d = some t) →
      (w'.next j r x (f j)).run j 0 = p₀' ∧ (w'.next j r x (f j)).run j 1 = p₁' ∧
        ∀ d ∈ b', (w'.next j r x (f j)).ready j d = some t) :
    At t (after cs r x t.signers.toList (listed t f) w) (n + 128) p₀' p₁' b' := by
  obtain ⟨a1, -, a3, -, -, a6⟩ := after_frame (cs := cs) (r := r) (x := x) _ (nodup_toList t.signers) (listed t f) w
  have key j (hj : j ∈ t.signers) := u j hj { w with commands := cs ++ w.commands } (h.first j hj) (h.second j hj) (h.ready j hj)
  have e j (hj : j ∈ t.signers) : upd cs r x j (listed t f j) w =
      Record.next { w with commands := cs ++ w.commands } j r x (f j) := by simp [listed, hj, upd]
  refine ⟨a1 ▸ h.clean, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [(a6 j (mem_toList.2 hj)).1, e j hj]; exact (key j hj).1
  · rw [(a6 j (mem_toList.2 hj)).1, e j hj]; exact (key j hj).2.1
  · have := h.few; have := card_le t.signers
    have := Nat.mul_le_mul hc (show t.signers.toList.length ≤ 128 by rwa [length_toList])
    omega
  · rw [(a6 j (mem_toList.2 hj)).2, e j hj]; exact (key j hj).2.2

/-! ## The relay reads each honest message back -/
theorem on_listed {β : Type} (c : Party → β) : On (· ∈ t.signers) (listed t c) := fun j => by
  by_cases h : j ∈ t.signers <;> simp [listed, h]
theorem decode_commitments {L : ByParty Digest} (h : On (· ∈ t.signers) L) :
    decode (.committed t) (row (entries L)) = .coinCommitments L :=
  congrArg _ (choose_eq ⟨h, rfl⟩ fun _ u => (entries_inj h u.1 (row_inj (by omega) u.2)).symm)
theorem decode_coins {L : ByParty Opener} (h : On (· ∈ t.signers) L) :
    decode (.opened t) (row (entries L)) = .coinOpeners L :=
  congrArg _ (choose_eq ⟨h, rfl⟩ fun _ u => (entries_inj h u.1 (row_inj (by omega) u.2)).symm)
theorem decode_bodies {x rid} (hn : t.signers.Nonempty) (h : Shaped t x) : decode (.bound t rid) (bodiesBytes t x) = .bodies x :=
  congrArg _ (choose_eq ⟨h, rfl⟩ fun _ u => (Hash.bodies_inj hn h u.1 rfl u.2).symm)
theorem decode_opened {rid I} {o : Attempt → ByParty Opener} (h : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a)) :
    decode (.requested t rid I) (byParty o) = .openers o :=
  congrArg _ (choose_eq ⟨h, rfl⟩ fun _ u => (Hash.byParty_inj h u.1 u.2).symm)
theorem decode_returned {rid I} {v : ByAttempt (Fin P4)} (h : On (· ∈ I) v) : decode (.told t rid I) (valuesBytes v) = .values v :=
  congrArg _ (choose_eq ⟨h, rfl⟩ fun _ u => (Hash.values_inj ((support_of_on h).trans (support_of_on u.1).symm) u.2).symm)
end Refine.Graupel.Deliver
