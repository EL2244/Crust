import ShortLived.Proof.QuantumLayer
import ShortLived.Proof.ManyPlan
import ShortLived.Statement.ManyQuantum
import Common.Hops.Main
/-! # The reductions of many signers as layers, and their shape as quantum programs

Each reduction of `ShortLived.Statement.Many` plays the signers by `simHost` on a table of set points, which it reads to answer a
call of `H`. It keeps at most `U cap` points: only a simulated signer sets points, one for each session that it opens. -/
noncomputable section
namespace ShortLived.Many.Layers
open Common Common.Hop Quantum ShortLived.Layers Classical Function
variable (S : Signer) {I' β α' : Type} (U : ℕ) (arg : I' → Rho × Mat) (mk : I' → ℕ → Prg (Slot S × Vec 5 ℤ))
  (fin : I' → β → Desk S → Prg α')

/-- The first step keeps the input, the host is `simHost`, and the last step reads the desk. -/
def manyLayer : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) β I' (fun _ : Bytes => Out) α' where
  σ := I' × Desk S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := up (pure (arg i, i, Desk.empty))
  host x s := up ((fun r => (r.1, s.1, r.2)) <$> simHost S U (arg s.1) (mk s.1) x s.2)
  last out s := up (fin s.1 out s.2)
theorem manyLayer_run (𝒜 : Rho × Mat → Prog (Move S.X S.Off) Move.Reply β) (i : I') : (manyLayer S U arg mk fin).run 𝒜 i =
    (𝒜 (arg i)).serve (simHost S U (arg i) (mk i)) .empty >>= fun r => fin i r.1 r.2 := by
  have e := serve_under (Z := Empty) (V := Nothing)
    (fun x (s : I' × Desk S) => (fun r => (r.1, s.1, r.2)) <$> simHost S U (arg s.1) (mk s.1) x s.2) (𝒜 (arg i)) (i, .empty)
  rw [serve_const (fun (c : I') x s => simHost S U (arg c) (mk c) x s)] at e
  refine (aside_up_bind ..).trans ?_
  show aside (manyLayer S U arg mk fin).ν ((Prog.serve (manyLayer S U arg mk fin).host (𝒜 (arg i)) (i, Desk.empty)).bind
    fun r => (manyLayer S U arg mk fin).last r.1 r.2) = _
  have e' : Prog.serve (manyLayer S U arg mk fin).host (𝒜 (arg i)) (i, Desk.empty) =
      up ((fun r => (r.1, i, r.2)) <$> Prog.serve (fun x s => simHost S U (arg i) (mk i) x s) (𝒜 (arg i)) Desk.empty) := e
  rw [e']
  refine (aside_up_bind ..).trans ((Law.map_bind ..).trans ?_)
  exact congrArg _ (funext fun r => aside_up ..)

/-! ## Answers to calls of `H` -/
/-- A call of `H`, direct or at a signer, is read from the table. -/
def reading (t : Bytes → Option Out) : (x : Move S.X S.Off) → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) x.Reply
  | .hash y => up (look t y)
  | .signer _ (.hash y) => up (look t y)
  | .new => pure none
  | .signer _ (.key ..) => pure none
  | .signer _ (.open ..) => pure none
  | .signer _ (.answer _) => pure none
theorem simHost_hash (a : Rho × Mat) (make : ℕ → Prg (Slot S × Vec 5 ℤ)) (y : Bytes) (d : Desk S) :
    simHost S U a make (.hash y) d = (·, d) <$> look d.table y := rfl
theorem simHost_signer_hash (a : Rho × Mat) (make : ℕ → Prg (Slot S × Vec 5 ℤ)) (j : ℕ) (y : Bytes) (d : Desk S) :
    simHost S U a make (.signer j (.hash y)) d = (·, d) <$> look d.table y := by
  simp only [simHost]
  split
  · rename_i st e
    simp only [stepWith, Functor.map_map]
    refine congrArg (· <$> look d.table y) (funext fun v => ?_)
    simp only [← e, update_eq_self]
  · rename_i p t ss e
    simp only [simStep, Functor.map_map]
    refine congrArg (· <$> look d.table y) (funext fun v => ?_)
    simp only [← e, update_eq_self]
  · rfl
theorem reads {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) :
    (manyLayer S U arg mk fin).Reads Move.isHash (fun _ => true) (·.2.table) (reading S) c where
  host s x hx := by
    rcases x with y | _ | ⟨j, m⟩
    · exact (congrArg up (Functor.map_map ..)).trans (up_map ..)
    · cases hx
    · cases m with
      | hash y =>
        show up ((fun r => (r.1, s.1, r.2)) <$> simHost S U (arg s.1) (mk s.1) (.signer j (.hash y)) s.2) = _
        rw [simHost_signer_hash]
        exact (congrArg up (Functor.map_map ..)).trans (up_map ..)
      | _ => cases hx
  weigh t x k hx := by
    have w : ∀ y, Weigh (fun _ => true) k (up (look t y) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) Out) (c k) := by
      intro y
      unfold look
      cases t y with
      | none => exact ⟨rfl, hc k, fun _ => trivial⟩
      | some v => trivial
    rcases x with y | _ | ⟨j, m⟩
    · exact w y
    · cases hx
    · cases m with
      | hash y => exact w y
      | _ => cases hx
theorem coded (j : ℕ) : Coded Move.isHash (fun _ => true) (reading S) j := fun G _ code =>
  ⟨fun e => e.elim, fun _ e => e.elim, fun t x hx => by
    rcases x with y | _ | ⟨i, m⟩
    · show (∃ z m, _ ∧ up (look t y) = _ ∧ _) ∨ Ends _ _ (_ <$> up (look t y)) _
      unfold look
      cases t y with
      | none => exact .inl ⟨y, id, rfl, rfl, fun _ => rfl⟩
      | some v => exact .inr trivial
    · cases hx
    · cases m with
      | hash y =>
        show (∃ z m, _ ∧ up (look t y) = _ ∧ _) ∨ Ends _ _ (_ <$> up (look t y)) _
        unfold look
        cases t y with
        | none => exact .inl ⟨y, id, rfl, rfl, fun _ => rfl⟩
        | some v => exact .inr trivial
      | _ => cases hx⟩

/-! ## The table stays small -/
/-- The sessions that the simulated signers before `U` opened. -/
def opened (d : Desk S) : ℕ := ∑ j ∈ Finset.range U, match d.slots j with
  | some (.sim _ _ ss) => ((Finset.range S.cap).filter fun k => ss k ≠ none).card
  | _ => 0
/-- No signer at or past `U` or the next number, and no more set points than opened sessions. -/
def Small (d : Desk S) : Prop := (∀ j, U ≤ j → d.slots j = none) ∧ (∀ j, d.next ≤ j → d.slots j = none) ∧
  {x | d.table x ≠ none}.encard ≤ opened S U d
/-- A made signer has opened no session. -/
def Fresh (make : ℕ → Prg (Slot S × Vec 5 ℤ)) : Prop :=
  ∀ i, Leaves (fun m : Slot S × Vec 5 ℤ => ∀ p t ss, m.1 = .sim p t ss → ∀ k, ss k = none) (make i)
variable {S U}
theorem opened_le (d : Desk S) : opened S U d ≤ U * S.cap := by
  unfold opened
  refine (Finset.sum_le_sum fun j _ => ?_).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  split
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · exact Nat.zero_le _

/-- What one signer adds to `opened`. -/
def contrib (S : Signer) : Option (Slot S) → ℕ
  | some (.sim _ _ ss) => ((Finset.range S.cap).filter fun k => ss k ≠ none).card
  | _ => 0
theorem opened_eq (d : Desk S) : opened S U d = ∑ j ∈ Finset.range U, contrib S (d.slots j) :=
  Finset.sum_congr rfl fun j _ => by unfold contrib; split <;> rfl
theorem opened_update {d d' : Desk S} {j : ℕ} {v : Option (Slot S)} (hj : j < U) (hs : d'.slots = update d.slots j v) :
    opened S U d' + contrib S (d.slots j) = opened S U d + contrib S v := by
  rw [opened_eq, opened_eq, hs, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hj),
    ← Finset.add_sum_erase (Finset.range U) (fun i => contrib S (d.slots i)) (Finset.mem_range.2 hj)]
  simp only [update_self]
  have : ∑ x ∈ (Finset.range U).erase j, contrib S (update d.slots j v x) =
      ∑ x ∈ (Finset.range U).erase j, contrib S (d.slots x) :=
    Finset.sum_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]; ring
/-- The opened sessions of a simulated signer. -/
def cnt (S : Signer) (ss : ℕ → Option Session) : ℕ := ((Finset.range S.cap).filter fun k => ss k ≠ none).card
theorem step_grows (a p) (x : ShortLived.Move S.X S.Off) (st : Sim) :
    Leaves (fun r => {y | r.2.table y ≠ none}.encard + cnt S st.sessions ≤ {y | st.table y ≠ none}.encard + cnt S r.2.sessions)
      (simStep S a p x st) := by
  cases x with
  | hash y => exact leaves_map _ fun _ => le_rfl
  | key r o => show _ ≤ _; split <;> exact le_rfl
  | answer k => show _ ≤ _; split <;> [split; skip] <;> exact le_rfl
  | «open» k msg g o =>
    simp only [simStep]
    split
    · rename_i t _ hs
      split
      · rename_i hk
        refine leaves_bind (leaves_true _) fun mu _ => ?_
        show {y | update st.table _ (some (p.outs k)) y ≠ none}.encard + cnt S st.sessions ≤
          {y | st.table y ≠ none}.encard + cnt S (update st.sessions k (some _))
        have e1 := encard_update st.table (mu ++ w1Encode (S.point o (S.form (image a.2 (p.h k) - scale (p.cs' k) t.2))))
          (some (p.outs k))
        have e2 : cnt S (update st.sessions k (some ⟨mu, p.cs k, (p.h k).1, g⟩)) = cnt S st.sessions + 1 := by
          unfold cnt
          rw [← Finset.card_insert_of_notMem (a := k) (by simp [hs])]
          congr 1
          ext i
          by_cases e : i = k <;> simp [e, hk, update_apply]
        rw [e2]; push_cast
        calc _ ≤ {y | st.table y ≠ none}.encard + 1 + cnt S st.sessions := by gcongr
          _ = _ := by ring
      · exact le_rfl
    · exact le_rfl

theorem contrib_real (st : State S) : contrib S (some (.real st)) = 0 := rfl
theorem small_simHost (a : Rho × Mat) {make : ℕ → Prg (Slot S × Vec 5 ℤ)} (hf : Fresh S make) (x : Move S.X S.Off)
    {d : Desk S} (h : Small S U d) : Leaves (fun r => Small S U r.2) (simHost S U a make x d) := by
  obtain ⟨hU, hN, hT⟩ := h
  cases x with
  | hash y => exact leaves_map _ fun _ => ⟨hU, hN, hT⟩
  | new =>
    simp only [simHost]
    split
    · rename_i hn
      refine leaves_bind (hf _) fun m hm => ?_
      have z : d.slots d.next = none := hN _ le_rfl
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · show update d.slots d.next (some m.1) j = none
        rw [update_of_ne (by omega)]; exact hU j hj
      · change d.next + 1 ≤ j at hj
        show update d.slots d.next (some m.1) j = none
        rw [update_of_ne (by omega)]; exact hN j (by omega)
      · have e := opened_update (d := d) (d' := ⟨d.table, update d.slots d.next (some m.1), update d.shifts d.next m.2,
          d.next + 1⟩) hn rfl
        have c0 : contrib S (some m.1) = 0 := by
          rcases hm' : m.1 with st | ⟨p, t, ss⟩
          · rfl
          · have := hm p t ss hm'
            simp [contrib, this]
        rw [z, c0] at e
        simp only [contrib, add_zero] at e
        show _ ≤ (opened S U ⟨d.table, update d.slots d.next (some m.1), update d.shifts d.next m.2, d.next + 1⟩ : ℕ∞)
        rw [e]; exact hT
    · exact ⟨hU, hN, hT⟩
  | signer j m =>
    simp only [simHost]
    split
    · rename_i st e
      have hj : j < U := by by_contra c; rw [hU j (by omega)] at e; cases e
      refine leaves_map _ fun r => ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · show update d.slots j (some (.real r.2)) i = none
        rw [update_of_ne (by omega)]; exact hU i hi
      · have : j < d.next := by by_contra c; rw [hN j (by omega)] at e; cases e
        change d.next ≤ i at hi
        show update d.slots j (some (.real r.2)) i = none
        rw [update_of_ne (by omega)]; exact hN i hi
      · have o := opened_update (d := d) (d' := { d with slots := update d.slots j (some (.real r.2)) }) hj rfl
        rw [e, contrib_real, contrib_real] at o
        simp only [add_zero] at o
        show _ ≤ (opened S U { d with slots := update d.slots j (some (.real r.2)) } : ℕ∞)
        rw [o]; exact hT
    · rename_i p t ss e
      have hj : j < U := by by_contra c; rw [hU j (by omega)] at e; cases e
      have hjn : j < d.next := by by_contra c; rw [hN j (by omega)] at e; cases e
      refine leaves_fmap (leaves_weaken (step_grows (S := S) a p m ⟨d.table, t, ss⟩) fun r hr => ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩)
      · show update d.slots j (some (.sim p r.2.t r.2.sessions)) i = none
        rw [update_of_ne (by omega)]; exact hU i hi
      · change d.next ≤ i at hi
        show update d.slots j (some (.sim p r.2.t r.2.sessions)) i = none
        rw [update_of_ne (by omega)]; exact hN i hi
      · have g := hr
        have o := opened_update (d := d) (d' := ⟨r.2.table, update d.slots j (some (.sim p r.2.t r.2.sessions)), d.shifts, d.next⟩) hj rfl
        rw [e] at o
        simp only [contrib] at o
        change _ ≤ (opened S U ⟨r.2.table, update d.slots j (some (.sim p r.2.t r.2.sessions)), d.shifts, d.next⟩ : ℕ∞)
        have o' : ((opened S U ⟨r.2.table, update d.slots j (some (.sim p r.2.t r.2.sessions)), d.shifts, d.next⟩ : ℕ) : ℕ∞) +
            cnt S ss = opened S U d + cnt S r.2.sessions := by exact_mod_cast o
        simp only [cnt] at g o'
        -- table' + cnt ss ≤ table + cnt ss' ≤ opened + cnt ss' = opened' + cnt ss
        have h2 := g.trans (add_le_add hT le_rfl)
        rw [← o'] at h2
        exact (ENat.add_le_add_iff_right (by simp)).1 h2
    · exact leaves_map _ fun _ => ⟨hU, hN, hT⟩

/-! ## Counts -/
theorem calls_stepWith (t : Bytes → Option Out) (a : Rho × Mat) (m : ShortLived.Move S.X S.Off) (st : State S) :
    (stepWith S (look t) a m st).Calls (fun _ => true) 4 := by
  cases m with
  | hash y => exact Prog.Calls.map ((calls_look _ y).mono (by omega))
  | key r o => exact Prog.Calls.pure _ _
  | answer k => exact Prog.Calls.pure _ _
  | «open» k msg g o =>
    simp only [stepWith]
    split
    · split
      · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (Prog.Calls.digest (k := 1) (calls_look _) _ _)
          (fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.challengeOf (k := 1) (calls_look _) _ _) fun _ => Prog.Calls.pure _ _)
          (by omega)
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
theorem calls_refuse (t : Bytes → Option Out) (m : ShortLived.Move S.X S.Off) : (refuse S (look t) m).Calls (fun _ => true) 1 := by
  cases m with
  | hash y => exact calls_look _ y
  | _ => exact Prog.Calls.pure _ _
theorem calls_simHost (a : Rho × Mat) {make : ℕ → Prg (Slot S × Vec 5 ℤ)} {n : ℕ} (hmk : ∀ i, (make i).Calls (fun _ => true) n)
    (h4 : 4 ≤ n) (x : Move S.X S.Off) (d : Desk S) : (simHost S U a make x d).Calls (fun _ => true) n := by
  cases x with
  | hash y => exact Prog.Calls.map ((calls_look _ y).mono (by omega))
  | new =>
    simp only [simHost]
    split
    · exact Prog.Calls.bind_le (b := 0) (hmk _) (fun _ => Prog.Calls.pure _ _) (by omega)
    · exact Prog.Calls.pure _ _
  | signer j m =>
    simp only [simHost]
    split
    · exact Prog.Calls.map ((calls_stepWith _ _ m _).mono h4)
    · exact Prog.Calls.map ((step_calls S _ _ m _).mono (by omega))
    · exact Prog.Calls.map ((calls_refuse _ m).mono (by omega))
variable (S U) in
/-- The layer of a reduction is shaped as a quantum program asks. -/
theorem shaped (arg : I' → Rho × Mat) (mk : I' → ℕ → Prg (Slot S × Vec 5 ℤ)) (fin : I' → β → Desk S → Prg α')
    {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) {n j : ℕ} (hj : 1 ≤ j) (adds : Prop) (h4 : 4 ≤ n) (hf : ∀ i, Fresh S (mk i))
    (hmk : ∀ i k, (mk i k).Calls (fun _ => true) n) (hl : ∀ i out d, (fin i out d).Calls (fun _ => true) n) :
    Shaped (manyLayer S U arg mk fin) Move.isHash (fun _ => true) (·.2.table)
      (fun t => {x | t x ≠ none}.encard ≤ U * S.cap) c n j adds :=
  ⟨reading S, fun s => Small S U s.2, reads S U arg mk fin hc,
    ⟨fun i => spends_of (P := fun y : _ × I' × Desk S => Small S U y.2.2) (ShortLived.Layers.calls_up (Prog.Calls.pure _ _).law)
        (leaves_up ⟨fun _ _ => rfl, fun _ _ => rfl, by simp [Desk.empty, opened]⟩),
      fun x s _ hs => spends_of (P := fun y : _ × I' × Desk S => Small S U y.2.2)
        (ShortLived.Layers.calls_up (calls_simHost _ (hmk s.1) h4 x s.2).map.law) (leaves_up (leaves_fmap (small_simHost _ (hf s.1) x hs))),
      fun out s _ => ShortLived.Layers.calls_up (hl _ out s.2).law⟩,
    fun s hs => hs.2.2.trans (by exact_mod_cast opened_le s.2), fun _ => added_of hj (coded S j)⟩
theorem forwards (arg : I' → Rho × Mat) (mk : I' → ℕ → Prg (Slot S × Vec 5 ℤ)) (fin : I' → β → Desk S → Prg α') :
    Forwards (manyLayer S U arg mk fin) Move.isHash fun _ => true := fun x s hx => by
  rw [(reads S U arg mk fin (c := id) fun _ => le_rfl).host s _ hx]
  have h : ∀ y, (∃ r, (·, s) <$> (up (look s.2.table y) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) Out) = .ret (r, s)) ∨
      ∃ z e, Sum.elim (fun _ => true) (fun _ => true) z = true ∧ (·, s) <$> (up (look s.2.table y) : Prog (Bytes ⊕ Empty)
        (Two (fun _ => Out) Nothing) Out) = .ask z fun r => .ret (cast e r, s) := by
    intro y
    unfold look
    cases s.2.table y with
    | none => exact .inr ⟨.inl y, rfl, rfl, rfl⟩
    | some v => exact .inl ⟨v, rfl⟩
  rcases x with y | _ | ⟨i, m⟩
  · exact h y
  · cases hx
  · cases m with
    | hash y => exact h y
    | _ => cases hx

/-! ## The three reductions -/
theorem fresh_real : Leaves (fun m : Slot S × Vec 5 ℤ => ∀ p t ss, m.1 = .sim p t ss → ∀ k, ss k = none) (realSlot S) :=
  fun _ _ _ _ e => by cases e
theorem fresh_ideal (W : Widths) (key : Vec 6 Fq → Vec 6 Fq × Vec 6 Fq) (g : Vec 5 ℤ) :
    Leaves (fun m : Slot S × Vec 5 ℤ => ∀ p t ss, m.1 = .sim p t ss → ∀ k, ss k = none) (idealSlot S W key g) := by
  unfold idealSlot
  refine leaves_bind (leaves_true _) fun x _ => ?_
  obtain ⟨outs, cs⟩ := x
  exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => fun p t ss e k => by cases e; rfl
theorem fresh_split (W : Widths) (σ0 : ℝ × ℝ) (b : Vec 6 Fq) (a : Rho × Mat) :
    Leaves (fun m : Slot S × Vec 5 ℤ => ∀ p t ss, m.1 = .sim p t ss → ∀ k, ss k = none) (splitSlot S W σ0 b a) := by
  unfold splitSlot
  refine leaves_bind (leaves_true _) fun x _ => ?_
  obtain ⟨outs, cs⟩ := x
  exact leaves_bind (leaves_true _) fun _ _ => fun p t ss e k => by cases e; rfl
theorem calls_realSlot : (realSlot S).Calls (fun _ => true) S.cap := Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
theorem calls_idealSlot (W : Widths) (key : Vec 6 Fq → Vec 6 Fq × Vec 6 Fq) (g : Vec 5 ℤ) :
    (idealSlot S W key g).Calls (fun _ => true) S.cap := by
  unfold idealSlot
  refine Prog.Calls.bind_le (b := 0) calls_ahead (fun x => ?_) (by omega)
  obtain ⟨outs, cs⟩ := x
  exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
theorem calls_splitSlot (W : Widths) (σ0 : ℝ × ℝ) (b : Vec 6 Fq) (a : Rho × Mat) :
    (splitSlot S W σ0 b a).Calls (fun _ => true) S.cap := by
  unfold splitSlot
  refine Prog.Calls.bind_le (b := 0) calls_ahead (fun x => ?_) (by omega)
  obtain ⟨outs, cs⟩ := x
  exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
theorem serve_cut {σ γ : Type} (w : ℕ) (h : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ)) (𝒜 : Adversary S) (a s)
    (f : (ℕ × Bytes × List Sig) × σ → Prg γ) :
    (cut w 𝒜 a).serve h s >>= f = (𝒜 a).serve h s >>= fun r => f ((r.1.1, r.1.2.1, r.1.2.2.take w), r.2) :=
  (congrArg (Prog.bind · f) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
/-- The signers of `toKeyG` and `toKeyT` at step `j`, on the challenge `b`. -/
def keyMake (W : Widths) (σ0 : ℝ × ℝ) (j : ℕ) (i : (Rho × Mat) × Vec 6 Fq) (k : ℕ) : Prg (Slot S × Vec 5 ℤ) :=
  if k < j then realSlot S else if k = j then splitSlot S W σ0 i.2 i.1 else do
    let t ← sample (unif (Vec 6 Fq)); idealSlot S W (fun o => (t + o, t)) 0
theorem fresh_keyMake (W : Widths) (σ0 : ℝ × ℝ) (j : ℕ) (i : (Rho × Mat) × Vec 6 Fq) : Fresh S (keyMake (S := S) W σ0 j i) := fun k => by
  unfold keyMake
  split
  · exact fresh_real
  · split
    · exact fresh_split W σ0 i.2 i.1
    · exact leaves_bind (leaves_true _) fun _ _ => fresh_ideal W _ 0
theorem calls_keyMake (W : Widths) (σ0 : ℝ × ℝ) (j : ℕ) (i : (Rho × Mat) × Vec 6 Fq) (k : ℕ) :
    (keyMake (S := S) W σ0 j i k).Calls (fun _ => true) S.cap := by
  unfold keyMake
  split
  · exact calls_realSlot
  · split
    · exact calls_splitSlot W σ0 i.2 i.1
    · exact Prog.Calls.sample_bind fun _ => calls_idealSlot W _ 0
/-- The signers of `toSisMany`, planted from the target. -/
def sisMake (W : Widths) (i : (Rho × Mat) × Vec 6 Fq) (_ : ℕ) : Prg (Slot S × Vec 5 ℤ) := do
  let g ← sample Ladder.wideShift; let k ← sample (Ladder.plantedKey i.1.2 i.2 g)
  idealSlot S W (fun o => (k, k - o)) g
theorem fresh_sisMake (W : Widths) (i : (Rho × Mat) × Vec 6 Fq) : Fresh S (sisMake (S := S) W i) := fun _ =>
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => fresh_ideal W _ _
theorem calls_sisMake (W : Widths) (i : (Rho × Mat) × Vec 6 Fq) (k : ℕ) : (sisMake (S := S) W i k).Calls (fun _ => true) S.cap :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => calls_idealSlot W _ _
/-- The last step of `toSisMany`, on the first `w` signatures. -/
def sisFin (w : ℕ) (i : (Rho × Mat) × Vec 6 Fq) (out : ℕ × Bytes × List Sig) (d : Desk S) : Prg World.Target := do
  let key := ((d.slots out.1).bind Slot.key).getD 0
  let found ← (out.2.2.take w).mapM fun sg => do
    let x ← recompute (look d.table) (PK.of i.1 key) out.2.1 sg; pure (x.1, x.2.1, sg.z - scale x.2.2 (modq (d.shifts out.1)))
  pure ((found.find? fun x => d.table (x.1 ++ w1Encode x.2.1) = none).getD ([], 0, 0))
theorem calls_sisFin (w i out d) : (sisFin (S := S) w i out d).Calls (fun _ => true) (3 * w) :=
  Prog.Calls.bind_le (b := 0) (calls_list (c := 3 * 1) fun s =>
    Prog.Calls.bind (b := 0) (Prog.Calls.recompute (calls_look _) _ out.2.1 s) fun _ => Prog.Calls.pure _ _) (fun _ => Prog.Calls.pure _ _)
    (by have := List.length_take_le w out.2.2; omega)
theorem calls_winsOn (w : ℕ) (a : Rho × Mat) (out : ℕ × Bytes × List Sig) (d : Desk S) :
    (winsOn S a ((out.1, out.2.1, out.2.2.take w), d)).Calls (fun _ => true) (7 * w + 2) :=
  (calls_wins _ _ _ _ _).mono (by have := List.length_take_le w out.2.2; simp only; omega)

/-! ## Solvers -/
variable (w : ℕ) (W : Widths) (σ0 : ℝ × ℝ)
theorem toKeyG_eq (j : ℕ) (𝒜 : Adversary S) : (fun i : (Rho × Mat) × Vec 6 Fq => toKeyG W σ0 U j (cut w 𝒜) i.1 i.2) =
    (manyLayer S U Prod.fst (keyMake W σ0 j) fun i out d => winsOn S i.1 ((out.1, out.2.1, out.2.2.take w), d)).run 𝒜 :=
  funext fun i => by
    rw [manyLayer_run]
    exact serve_cut w _ 𝒜 i.1 _ (winsOn S i.1)
theorem toKeyT_eq (j : ℕ) (𝒜 : Judged S) : (fun i : (Rho × Mat) × Vec 6 Fq => toKeyT W σ0 U j 𝒜 i.1 i.2) =
    (manyLayer S U Prod.fst (keyMake W σ0 j) fun _ out _ => (pure out.1 : Prg Prop)).run 𝒜 :=
  funext fun i => by
    rw [manyLayer_run]
    exact map_eq_bind_pure_comp ..
theorem toSisMany_eq (𝒜 : Adversary S) : (fun i : (Rho × Mat) × Vec 6 Fq => toSisMany W U (cut w 𝒜) i.1 i.2) =
    (manyLayer S U Prod.fst (sisMake W) (sisFin w)).run 𝒜 :=
  funext fun i => by
    rw [manyLayer_run]
    exact serve_cut w _ 𝒜 i.1 _ _
theorem small_many {X Off : Type} : Hop.Small (Move.isHash (X := X) (Off := Off)) Move.Reply :=
  small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance) fun x hx => by
    rcases x with y | _ | ⟨i, m⟩
    · exact List.mem_singleton_self _
    · cases hx
    · cases m with
      | hash y => exact List.mem_singleton_self _
      | _ => cases hx
theorem solves {β α' : Type} [Nonempty α'] (arg : I' → Rho × Mat) (mk : I' → ℕ → Prg (Slot S × Vec 5 ℤ))
    (fin : I' → β → Desk S → Prg α') {F : (Rho × Mat → Prog (Move S.X S.Off) Move.Reply β) → I' → Prg α'} {n : ℕ}
    (h4 : 4 ≤ n) (hF : ∀ 𝒜, F 𝒜 = (manyLayer S U arg mk fin).run 𝒜) (hf : ∀ i, Fresh S (mk i))
    (hmk : ∀ i k, (mk i k).Calls (fun _ => true) n) (hl : ∀ i out d, (fin i out d).Calls (fun _ => true) n) :
    Solves F (U * S.cap) n :=
  let ⟨ans, r⟩ := (shaped S U arg mk fin (c := id) (fun _ => le_rfl) le_rfl False h4 hf hmk hl).reduction
    hF rfl ⟨fun e => e.elim, fun e => e.elim⟩ small_many (small_const _) (.inr (.inr ⟨forwards arg mk fin, le_rfl⟩))
  have h := (reads S U arg mk fin (c := id) fun _ => le_rfl).host
  ⟨manyLayer S U arg mk fin, (·.2.table), ans, fun y s => ⟨(h s (.hash y) rfl).trans (congrArg _ (up_look _ y)),
    fun j => (h s (.signer j (.hash y)) rfl).trans (congrArg _ (up_look _ y))⟩, r⟩
theorem pointwise (a : Rho × Mat) : Law.Pointwise Move.isHash (fun _ => true) 1 (step S U a) := fun x s hx => by
  rcases x with y | _ | ⟨j, m⟩
  · exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases m with
    | hash y =>
      refine ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
      simp only [step]
      split
      · rename_i st e
        simp only [ShortLived.step, Functor.map_map]
        refine congrArg (· <$> call y) (funext fun v => ?_)
        simp only [← e, update_eq_self]
      · rfl
    | _ => cases hx
theorem cut_eq (𝒜 : Adversary S) (h : ∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) : cut w 𝒜 = 𝒜 :=
  funext fun a => map_fixed (leaves_weaken (h a) fun r hr => by rw [List.take_of_length_le hr])
end ShortLived.Many.Layers

namespace ShortLived.Many
open Common Common.Hop ShortLived.Many.Layers
theorem solvers_all : Solvers := fun S W σ0 U w =>
  ⟨pointwise, cut_eq w, fun j =>
    ⟨solves Prod.fst _ _ (by omega) (fun 𝒜 => toKeyG_eq w W σ0 j 𝒜) (fun i => fresh_keyMake W σ0 j i)
      (fun i k => (calls_keyMake W σ0 j i k).mono (by omega)) (fun i out d => (calls_winsOn w i.1 out d).mono (by omega)),
    solves Prod.fst _ _ (by omega) (fun 𝒜 => toKeyT_eq W σ0 j 𝒜) (fun i => fresh_keyMake W σ0 j i)
      (fun i k => (calls_keyMake W σ0 j i k).mono (by omega)) (fun _ _ _ => Prog.Calls.pure _ _),
    solves Prod.fst _ _ (by omega) (fun 𝒜 => toSisMany_eq w W 𝒜) (fun i => fresh_sisMake W i)
      (fun i k => (calls_sisMake W i k).mono (by omega)) (fun i out d => (calls_sisFin w i out d).mono (by omega))⟩⟩
theorem boundQuantum_of (h : BoundRules) : BoundQuantum := fun S W σ0 eS μ U fit split 𝒜 q d k w caps out =>
  h S W σ0 eS μ U fit split 𝒜.shadow w _ out ((Common.Hop.rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
end ShortLived.Many
