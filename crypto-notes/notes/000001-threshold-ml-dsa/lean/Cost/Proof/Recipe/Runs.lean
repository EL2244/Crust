import Cost.Proof.Recipe.Record
/-! # The reduction around a simulator that is given as code -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Common.KeyOnly Val Cost.Mldsa Circuit Shape
open Data (code)
variable {O : Oracles} {F : Signer} [Coded F] {α' : Type} {tbl rest : Val} {n : ℕ} {T : Written}

theorem Standard.faithful {α : Type} {d : Data α} (h : Standard α d) : @Faithful α d := by
  induction h with
  | unit => exact ⟨fun _ _ _ => rfl⟩
  | zmod n h => have : NeZero n := ⟨h.ne'⟩; infer_instance
  | _ => infer_instance
instance (x) : Faithful (F.Reply x) := (Coded.reply_standard x).faithful
/-- The routine for queries, on (the code of .inl x, (the table, the rest of the state)). -/
def readCode : Code := .comp overlayCode (.pair (.comp .snd .fst) (.comp .fst .snd))
instance : Sized readCode 80 := ⟨by decide +kernel⟩
instance : Plain anyCall readCode 1 := Plain.mono (by unfold readCode overlayCode pickCode cellCode; infer_instance) (by decide)
theorem read_ex (h : Tbl n T tbl) (x : Bytes) : Ex O.library 0 O.port (pair (code (.inl x : Bytes ⊕ F.Call)) (pair tbl rest)) (O.overlay T x)
    (sized O.ρ) readCode (O.toll (code (.inl x : Bytes ⊕ F.Call)).size + 4 * (code (.inl x : Bytes ⊕ F.Call)).size + 2 ^ 15) := by
  rw [show (code (.inl x : Bytes ⊕ F.Call)).size = (code x).size + 2 from show 1 + (code x).size + 1 = _ by omega]
  exact ((overlay_toll h x).after (c' := .pair (.comp .snd .fst) (.comp .fst .snd)) (k := 7) rfl).mono
    (fun _ _ p => ⟨p.1, p.2.trans O.hash_fits⟩) (by omega)
theorem wired_read {M : Reduction} (e : M.ans = readCode) (h : Tbl n T tbl) (a g ℓ : ℕ) :
    Wired hashLent a g M form (hashQuery ℓ).right (fun d => lookUnits a g ℓ (d.cut 2050)) (pair tbl rest) := by
  refine ⟨⟨⟨rfl, h.2.2.1⟩, rfl⟩, ?_⟩
  rw [e]
  have first := (lays_num (L := hashLent) (a := a) (g := g) (k := 0)).pair (lays_fst (x := reg (ℓ + 1)) (y := Shape.table tbl slot))
  have both := (first.pair (cell_lays tbl)).comp (M := fun _ => .all)
    (N := fun d => (min ℓ 6656 + d.cut 2050 + 2 * a + 11) * a + (ℓ - 6656) + d.cut 2050 + 6) pick_lays fun d e h => ⟨by
      have := (h.parts.2.parts.2.cut (k := 2050)).trans (cut_trim d)
      have := Nat.mul_le_mul_right a (show min ℓ 6656 + e.snd.snd.cut 2050 + 2 * a + 10 ≤ min ℓ 6656 + d.cut 2050 + 2 * a + 11 by omega)
      omega, Need.sub_all _⟩
  have call := lays_free (L := hashLent) (a := a) (g := g)
    (lays_fst (x := node (known (num 0)) (reg (ℓ + 1))) (y := node (Shape.table tbl slot) (known rest))) lays_snd
  obtain ⟨z, h1, -, h2, h3⟩ := lays_free (call.pair (lays_free lays_snd lays_fst)) both
  refine ⟨z, h1, fun d => ?_⟩
  have := (h3 d).1
  have := Nat.mul_le_mul_right a (show min ℓ 6656 + d.cut 2050 + 2 * a + 11 ≤ min ℓ 6656 + d.cut 2050 + 2 * a + 12 by omega)
  unfold lookUnits; beta_reduce at *; omega

/-- The key, the simulator's state on the machine, the messages and the written points. -/
abbrev Mem := Instance × Val × List Bytes × Written
def memory (ok : Val → Prop) : Rep Mem := fun s w => ∃ tbl u, w = pair tbl (pair (code s.1) (pair u s.2.1)) ∧
  Tbl s.2.2.2.length s.2.2.2 tbl ∧ pkey (.of s.1.1 s.1.2) u ∧ ok s.2.1
def answerBy (O : Oracles) (F : Signer) [Coded F] (c : Code) (x : F.Call) (s : Mem) : Prog O.Q O.R (F.Reply x × Mem) :=
  O.result c (pair (code s.1) (pair (code x) s.2.1)) >>= fun r => (fun t => ((decode r.fst : F.Reply x × Writes).1, s.1, r.snd, t)) <$>
    (decode r.fst : F.Reply x × Writes).2.foldlM (recordStep O (.of s.1.1 s.1.2)) s.2.2
def hostBy (O : Oracles) (F : Signer) [Coded F] (c : Code) : (x : Bytes ⊕ F.Call) → Mem → Prog O.Q O.R (Replies F x × Mem)
  | .inl x, s => (·, s) <$> O.overlay s.2.2.2 x
  | .inr x, s => answerBy O F c x s
/-- On (the code of a call, the state). -/
def hostCode (c : Code) : Code :=
  .comp (.comp (.pair (.comp .fst (.comp .fst (.comp .snd .fst))) (.pair .snd (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))
      (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) (.comp .snd (.comp .snd .fst))))))
    (.pair .id (.comp recordCode (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst))))
      (.pair (.comp .snd (.comp .fst .snd)) (.comp .fst (.comp .snd .fst)))))))
    (.pair .id (.comp c (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .snd .fst) (.comp .snd (.comp .snd (.comp .snd .snd)))))))
theorem size_hostCode (c : Code) : (hostCode c).size ≤ c.size + 9900 := by
  have := Sized.out (c := recordCode); simp only [hostCode, Code.size]; omega
/-- The steps of the answer to a call of j bits. -/
def Oracles.perCall (O : Oracles) (B : Bounds) (j : ℕ) : ℕ :=
  B.steps + B.rate * j + j + 120 + B.attempts * (O.perAttempt (B.message + j) B.candidates + B.attempts.size + 23)
theorem Oracles.perCall_mono (O : Oracles) (B : Bounds) {j j' : ℕ} (h : j ≤ j') : O.perCall B j ≤ O.perCall B j' := by
  have := Nat.mul_le_mul_left B.rate h; have := Nat.mul_le_mul_left O.slope (Nat.add_le_add_left h B.message)
  have := Nat.mul_le_mul_left B.attempts (show O.perAttempt (B.message + j) B.candidates + B.attempts.size + 23 ≤
    O.perAttempt (B.message + j') B.candidates + B.attempts.size + 23 by unfold Oracles.perAttempt; omega)
  unfold Oracles.perCall; omega
variable {c : Code} {B : Bounds} {ok : Val → Prop}
/-- What the premise says on cost. -/
def Bounded (O : Oracles) (F : Signer) [Coded F] (c : Code) (B : Bounds) (ok : Val → Prop) : Prop := ∀ (k : Public) (x : F.Call) v, ok v →
  Law.Calls Sum.isRight ((run O.library c (pair (code k) (pair (code x) v))).via (down O.R)) 0 ∧
  Pays O.R O.library O.ρ c (pair (code k) (pair (code x) v)) 0 (B.steps + B.rate * (code x).size) fun r _ => ok r.snd ∧
    ∃ (y : F.Reply x) (l : Writes), r.fst = code (y, l) ∧ (code y).size ≤ B.reply ∧ l.length ≤ B.attempts ∧
      ∀ e ∈ l, (code e.1).size ≤ B.message + (code x).size ∧ e.2.length ≤ B.candidates
theorem answer_sim (hc : Bounded O F c B ok) (x : F.Call) {s : Mem} {u : Val} (h1 : Tbl s.2.2.2.length s.2.2.2 tbl)
    (h2 : pkey (.of s.1.1 s.1.2) u) (h3 : ok s.2.1) : Sim 0 O.port (fun y (z : Val × ℕ) g => (sized B.reply y.1 z.1.fst ∧ memory ok y.2 z.1.snd ∧
      Grown tbl s.2.2.2.length (B.attempts * B.candidates) y.2.2.2.2 z.1.snd.fst) ∧
      z.2 + (code (.inr x : Bytes ⊕ F.Call)).size + g ≤ O.perCall B (code (.inr x : Bytes ⊕ F.Call)).size) (answerBy O F c x s)
      (run O.library (hostCode c) (pair (code (.inr x : Bytes ⊕ F.Call)) (pair tbl (pair (code s.1) (pair u s.2.1))))) := by
  let v := pair (code (.inr x : Bytes ⊕ F.Call)) (pair tbl (pair (code s.1) (pair u s.2.1)))
  obtain ⟨p, p'⟩ := hc s.1 x s.2.1 h3
  have d : Ex O.library 0 O.port (pair (code s.1) (pair (code x) s.2.1)) (O.result c (pair (code s.1) (pair (code x) s.2.1)))
      (fun r w => w = r ∧ ok r.snd ∧ ∃ (y : F.Reply x) (l : Writes), r.fst = code (y, l) ∧ (code y).size ≤ B.reply ∧ l.length ≤ B.attempts ∧
        ∀ e ∈ l, (code e.1).size ≤ B.message + (code x).size ∧ e.2.length ≤ B.candidates) c (B.steps + B.rate * (code x).size) :=
    ⟨result_eq c _ ▸ (sim_self p' p).left Prod.fst fun a y g ⟨e, q, q'⟩ => ⟨⟨by rw [e], e ▸ q'⟩, by omega⟩⟩
  have big : (code x).size + 2 ≤ (code (.inr x : Bytes ⊕ F.Call)).size := by change _ ≤ _ + 1 + (code x).size + 1; omega
  have mono := O.perCall_mono B (show (code x).size ≤ (code (.inr x : Bytes ⊕ F.Call)).size by omega)
  refine Sim.next (d.after (v := v) (k := 17) (c' := .pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .snd .fst)
    (.comp .snd (.comp .snd (.comp .snd .snd))))) rfl) ?_
  rintro _ r j g ⟨rfl, q, y, l, e, q1, q2, q3⟩ hj
  have e' : (decode r.fst : F.Reply x × Writes) = (y, l) := by rw [e, decode_faithful]
  rw [e']
  have rec' := (record_ex (O := O) h2 (s := s.2.2) h1 l q2 q3).after (v := pair v r) (k := 21)
    (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.pair (.comp .snd (.comp .fst .snd)) (.comp .fst (.comp .snd .fst))))
    (by simp only [run]; change Prog.ret (pair u (pair r.fst.snd tbl), _) = _; rw [e]; rfl)
  refine Sim.bind (rec'.out.right' _) ?_
  rintro t _ g' ⟨z, ⟨u1, u2⟩, rfl⟩
  refine .ret ⟨⟨⟨by change r.fst.fst = _; rw [e]; rfl, by change r.fst.fst.size ≤ _; rw [e]; exact q1⟩, ⟨z.1, u, rfl, u1.1, h2, q⟩, u1⟩, ?_⟩
  have a : O.perCall B (code x).size + 2 ≤ O.perCall B (code (.inr x : Bytes ⊕ F.Call)).size := by
    have := O.perCall_mono B big
    have := Nat.mul_le_mul_left B.rate (Nat.le_add_right (code x).size 2)
    have := Nat.mul_le_mul_left B.attempts (show O.perAttempt (B.message + (code x).size) B.candidates + B.attempts.size + 23 ≤
      O.perAttempt (B.message + ((code x).size + 2)) B.candidates + B.attempts.size + 23 by
        have := Nat.mul_le_mul_left O.slope (show B.message + (code x).size ≤ B.message + ((code x).size + 2) by omega)
        unfold Oracles.perAttempt; omega)
    unfold Oracles.perCall at *; omega
  have sz : (code (.inr x : Bytes ⊕ F.Call)).size = (code x).size + 3 := by
    change Nat.size 1 + 1 + (code x).size + 1 = _; rw [Nat.size_one]; omega
  unfold Oracles.perCall at a ⊢
  simp only at *; omega
end Cost.Ladder
