import OutsideTables.Statement.Engine.Translator
/-! # What the game on the engine shows and counts, and what wins it -/
noncomputable section
namespace OutsideTables.Pins
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Run Run.Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type}
  (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds) (s : F.Home)

/-- **The last test.** A clash of names wins, and with no clash a valid signature under a stored key wins if its own message is not signed. -/
theorem last_test : ∃ last : Key → Bytes × Sig → F.Home → F.Code Q A Prop,
    (∀ P, play Cs cap E P = (aside (fun _ => unif Out) <| aside Table.law do
      let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
      let r ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn Cs cap E key υ x s) {}
      last key r.1 r.2)) ∧
    ∀ key y s, (s.clash → last key y s = (fun _ => True) <$> accepts hashed 55 key.pub.pk y.1 y.2) ∧
      (¬ s.clash → s.desk.book.key ≠ none → y.1 ∉ s.desk.book.signed → last key y s = accepts hashed 55 key.pub.pk y.1 y.2) := by
  refine ⟨fun key y s => do pure (s.clash ∨ (← accepts hashed 55 key.pub.pk y.1 y.2) ∧ s.desk.book.key ≠ none ∧ y.1 ∉ s.desk.book.signed), fun _ => ?_,
    fun _ _ _ => ⟨fun h => by simp [h], fun a b c => by simp [a, b, c]⟩⟩
  unfold play
  congr! 12
/-- Once the key stands and the known streams are named, a read shows the pieces and each start gets the engine's reply. -/
theorem answered (a x rid) (f : s.fixed) (k : s.desk.book.key ≠ none) :
    turn Cs cap E key υ (.read rid) s = pure (some (υ rid), s) ∧ Prod.fst <$> turn Cs cap E key υ (.start a x) s = port (E.start a x) := by
  simp [turn, f, k]
theorem leaves_after {α γ : Type} {P' : γ → Prop} (x : Prog Q A α) {f : α → Prog Q A γ} (h : ∀ a, Leaves P' (f a)) : Leaves P' (x >>= f) := by
  induction x with
  | ret _ => exact h _
  | draw _ _ ih | ask _ _ ih => exact ih
/-- **The call for the key shows the stored key,** on each memory. The first call starts with the dealer's one draw, which is the public key if it passes its test, and stores what was drawn. -/
theorem key_shown (named ring) : Leaves (fun r => r.1 = r.2.desk.book.key) (turn Cs cap E key υ (.key named ring) s) ∧
    (s.desk.book.key = none → ¬ s.desk.book.keyed → ∃ f : Option Public × Vault p → _, (∀ k, Leaves (·.2.desk.book.key = k.1) (f k)) ∧
      turn Cs cap E key υ (.key named ring) s = sample (pure (if MoulinTables.KeyTest key.2 then some key.pub else none, { shifts := s.shifts })) >>= f) := by
  rcases h : s.desk.book.key with _ | k
  · by_cases d : s.desk.book.keyed
    · refine ⟨?_, fun _ n => (n d).elim⟩
      simp only [turn, wired, move, booked, Book.step, h, if_pos d]
      exact h.symm
    · simp only [turn, wired, move, booked, Book.step, h, if_neg d]
      refine ⟨fun k => ?_, fun _ _ => ⟨_, fun k => ?_, rfl⟩⟩
      all_goals
        rcases k with ⟨_ | k, V⟩
        · exact rfl
        · exact leaves_after (List.forM _ _) fun _ => rfl
  · refine ⟨?_, nofun⟩
    simp only [turn, wired, move, booked, Book.step, h, Book.act]
    exact h.symm
theorem counted_all (B : Book p) (g : ℕ → MoulinTables.Name) (n : ℕ) (room : B.tries + n ≤ cap ∨ ∀ i < n, g i ∈ B.committed) :
    ∀ i < n, g i ∈ ((List.range n).foldl (fun B i => counted cap B (g i)) B).committed := by
  have grow (B : Book p) (x) : B.committed ⊆ (counted cap B x).committed ∧ (counted cap B x).tries ≤ B.tries + 1 ∧ (B.tries < cap → x ∈ (counted cap B x).committed) := by
    unfold counted
    split_ifs with c
    · exact ⟨Set.subset_insert _ _, le_rfl, fun _ => Set.mem_insert _ _⟩
    · exact ⟨subset_rfl, Nat.le_succ _, fun l => by_contra fun e => c ⟨e, l⟩⟩
  have all (m) : let B' := (List.range m).foldl (fun B i => counted cap B (g i)) B
      B.committed ⊆ B'.committed ∧ B'.tries ≤ B.tries + m ∧ (B.tries + m ≤ cap → ∀ i < m, g i ∈ B'.committed) := by
    induction m with
    | zero => exact ⟨subset_rfl, le_rfl, fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
    | succ m ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨a, b, c⟩ := ih
      obtain ⟨a', b', c'⟩ := grow ((List.range m).foldl (fun B i => counted cap B (g i)) B) (g m)
      refine ⟨a.trans a', by omega, fun r i l => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      exacts [a' (c (by omega) i l), c' (by omega)]
  exact room.elim (all n).2.2 fun h i l => (all n).1 (h i l)
/-- **A hand-off shows.** If the cap has room for the attempts of the batch, or they are counted already, a helper asks the engine for its result, and hands off on each result that it gets. -/
theorem hand_shown (a n ν r) (run : s.runs a n = some r) (new : (a, n) ∉ s.done) :
    let b := F.number r.1; let x := r.2.toOrder; let ν' := s.desk.naming b (parts ν)
    (s.desk.book.tries + x.attempts ≤ cap ∨ ∀ i < x.attempts, nameOf b i ∈ s.desk.book.committed) →
    Prod.fst <$> turn Cs cap E key υ (.hand a n ν) s = port (E.result a n) >>= fun got => got.elim (pure none) fun out => Wire.look .locks >>= fun locks =>
      let k := (truth key {} locks 0).fill C'.1 0 (fun l => { toKeyPart := s.desk.key l }) a
      let m := { learn fun s o => ((out.held s o).map (·.point)).getD 0 with toKeyPart := k.toKeyPart }
      some <$> hand C Cs m ν' key.1.2 a (m.noise ν' · a) b x := by
  intro b x ν' room
  simp only [turn, run, Option.elim_some, if_neg new, map_bind]
  congr 1; funext got
  rcases got with _ | out
  · rfl
  simp only [Option.elim_some]
  rw [if_pos (counted_all cap _ (nameOf b) _ room)]
  simp only [map_bind, Functor.map_map]
  rfl
theorem leaves_fixed {α : Type} {P : α → Prop} {x : Prog Q A α} (h : Leaves P x) (g) : ∀ y ∈ (fixed g x).support, P y := by
  induction x with
  | ret _ => exact fun y e => (PMF.mem_support_pure_iff _ _).1 e ▸ h
  | draw _ _ ih => exact fun y e => let ⟨b, _, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e; ih b (h b) y e
  | ask _ _ ih => exact ih _ (h _)
theorem fixed_fst {α γ : Type} (x : Prog Q A (α × γ)) (g) : ∀ y ∈ (fixed g x).support, y.1 ∈ (fixed g (Prod.fst <$> x)).support := by
  induction x with
  | ret _ => exact fun y e => (PMF.mem_support_pure_iff _ _).2 (congrArg _ ((PMF.mem_support_pure_iff _ _).1 e))
  | draw _ _ ih => exact fun y e => let ⟨b, m, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e; (PMF.mem_support_bind_iff _ _ _).2 ⟨b, m, ih b y e⟩
  | ask _ _ ih => exact ih _
/-- **Both pins have content behind the calls of the real engine.** Under some answers to all calls, the first call for a key that passes its test shows this key, and a helper hands off
on each memory in which it has a run whose attempts fit under the cap. -/
theorem shown_on_mail (named ring a n ν) (r : F.Dg × F.Order) (t : MoulinTables.KeyTest key.2) (run : s.runs a n = some r) (new : (a, n) ∉ s.done)
    (room : s.desk.book.tries + r.2.toOrder.attempts ≤ cap) : ∃ g,
    (∀ y ∈ (fixed g (turn Cs cap (F.mailPorts C C') key υ (.key named ring) {})).support, y.1 = some key.pub) ∧
    ∀ y ∈ (fixed g (turn Cs cap (F.mailPorts C C') key υ (.hand a n ν) s)).support, y.1 ≠ none := by
  let out : (F.setting C C').Result := ⟨r.1, fun _ => 0, fun _ _ => none⟩
  let engine : (c : (F.setting C C').Call) → Setting.Call.Ans _ c := fun
    | .hash z => (Setting.Hash.law _ z).support_nonempty.some
    | .fix _ | .store .. | .aside .. | .verdict .. => ()
    | .draw _ | .start .. | .peek .. => none
    | .join .. | .reply .. => .stop
    | .result .. => some out
  refine ⟨fun | .inl (.inl c) => engine c | .inl (.inr _) => (unif Out).support_nonempty.some | .inr z => z.law.support_nonempty.some, fun y e => ?_, fun y e => ?_⟩
  · obtain ⟨l, h⟩ := key_shown Cs cap (F.mailPorts C C') key υ {} named ring
    obtain ⟨f, stored, h⟩ := h rfl not_false
    rw [leaves_fixed l _ y e]
    rw [h] at e
    obtain ⟨b, m, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
    rw [leaves_fixed (stored b) _ y e, (PMF.mem_support_pure_iff _ _).1 m, if_pos t]
  · have e := fixed_fst _ _ y e
    rw [hand_shown Cs cap (F.mailPorts C C') key υ s a n ν r run new (.inl room)] at e
    refine leaves_fixed (P := (· ≠ none)) ?_ _ _ (show _ ∈ (fixed _ (Wire.look .locks >>= _)).support from e)
    exact leaves_after _ fun _ => leaves_after (f := fun u => pure (some u)) _ fun _ => Option.some_ne_none _
/-- A call of `H` and a request for a salt count once each, apart. -/
theorem counted_apart (x a) : MailCalls (F := F) (C := C) (C' := C') (.ask (.inl x) fun _ => .ask (.inr (.draw a)) fun _ => .ret ()) 1 0 0 1 0 0 := by
  simp [MailCalls, Prog.Calls]
end OutsideTables.Pins
