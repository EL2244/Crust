import WiderHalves.Gate.Proof.Top
/-! # The gate: the named goals, and counts of calls -/
noncomputable section
namespace WiderHalves.Gate
open Classical Finset Function Common
variable {Z α β : Type} {V : Z → Type} {P : Signer V} {G : Approvers}

theorem reads : Reads := fun Z V P G => by
  refine ⟨fun pub ⟨x, s⟩ _ l => leaves_map fun ok S S' le ⟨a, b, c, d⟩ => ⟨a, b, c, fun sid m => d sid (le m)⟩,
    fun K pub ⟨x, s⟩ _ l => leaves_map fun ok S S' le ⟨a, a', b, c, d⟩ => ⟨a, a', b, c, lt_of_le_of_lt
      (Nat.mul_le_mul_left K (Set.ncard_le_ncard (fun _ m => le m) (Set.toFinite _))) d⟩, fun a h => ?_, ?_⟩
  · refine (card_le_card_of_injOn Prod.snd (t := univ) (fun _ _ => mem_univ _) fun e he e' he' c => Prod.ext ?_ c).trans (by simp)
    have f (e : Link P G) (he : e ∈ ((known P G)ᶜ : Finset _)) : e.1 = a := by
      simp only [known, h, mem_compl, mem_filter, mem_univ, true_and, mem_singleton, not_or, not_not] at he; exact he.1
    rw [f e he, f e' he']
  · exact (card_le_univ _).trans (by simp)

section
variable {c : Ask P G → Bool} {o h s : ℕ} {g t w : Link P G → ℕ} (pk : PK)
/-- What each kind of call of the gate's code weighs under the mark c. -/
structure Weighs (c : Ask P G → Bool) (o h s : ℕ) (g t w : Link P G → ℕ) : Prop where
  (o : ∀ z, (c (.signer (.oracle z))).toNat ≤ o) (h : ∀ p, (c (.hash p)).toNat ≤ h)
  (s : ∀ x, ¬ x.isOracle → (c (.signer x)).toNat ≤ s) (g : ∀ e u, (c (.tags (.give e u))).toNat ≤ g e)
  (t : ∀ e u v, (c (.tags (.test e u v))).toNat ≤ t e) (w : ∀ e, (c (.tags (.shown e))).toNat ≤ w e)
/-- What a move weighs then. -/
def weight (o h s : ℕ) (g t w : Link P G → ℕ) : Move P G → ℕ
  | .oracle (.inl _) => o | .oracle (.inr _) => h | .step _ => s | .tag i .. => 2 * o + ∑ a, (h + g (a, i))
  | .request a _ S _ => s + ((if #S = G.T then 2 * o + ∑ i ∈ S, (h + t (a, i)) else 0) + s)
  | .fallServer a => s + ∑ i, w (a, i) | .fallApprover i => ∑ a, w (a, i)
theorem calls_answer (W : Weighs c o h s g t w) (x : Move P G) (l) : (answer pk x l).Calls c (weight o h s g t w x) := by
  have mu (x) : (muOf pk x).Calls c (2 * o) := .digest (fun _ => (Prog.Calls.call _).mono (W.o _)) ..
  have inp (mu sid e) : (input mu sid e).Calls c h := .map ((Prog.Calls.call _).mono (W.h _))
  rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i
  · exact .map ((Prog.Calls.call _).mono (W.o _))
  · exact .map ((Prog.Calls.call _).mono (W.h _))
  · exact .map ((Prog.Calls.call _).mono (W.s _ nofun))
  · exact (mu _).bind fun _ => .map (calls_each fun a => (inp ..).bind fun u => (Prog.Calls.call (Ask.tags (.give (a, i) u))).mono (W.g ..))
  · refine ((Prog.Calls.call (Ask.signer (.ask a r))).mono (W.s _ nofun)).bind fun y => .bind ?_
      fun v => .map ((Prog.Calls.call (Ask.signer (.decide _))).mono (W.s _ nofun))
    cases y with
    | none => exact .pure _ _
    | some y =>
      change (verdicts pk a S v y).Calls c _
      unfold verdicts; split_ifs
      swap
      · exact .pure _ _
      refine (mu _).bind fun _ => (calls_each (a := fun i => if i ∈ S then h + t (a, i) else 0) fun i => ?_).mono (by simp)
      split_ifs
      exacts [(inp ..).bind fun u => (Prog.Calls.call (Ask.tags (.test (a, i) u (v i)))).mono (W.t ..), .pure _ _]
  · refine ((Prog.Calls.call (Ask.signer (.fall a))).mono (W.s _ nofun)).bind fun y => ?_
    cases y with
    | none => exact .pure _ _
    | some y => exact .map (calls_each fun i => (Prog.Calls.call (Ask.tags (.shown (a, i)))).mono (W.w _))
  · exact .ite (.map (calls_each fun a => (Prog.Calls.call (Ask.tags (.shown (a, i)))).mono (W.w _))) (.pure _ _)
theorem calls_opening (hw : ∀ e, c (.tags (.shown e)) = false) : (each _ fun a => each _ fun i =>
    if (a, i) ∈ known P G then some <$> call (Ask.tags (.shown (a, i))) else pure none : Acts P G _).Calls c 0 :=
  (Prog.Calls.each fun _ => (Prog.Calls.each fun _ => .ite (.map (.call_zero (hw _) 0)) (.pure _ 0)).mono (le_of_eq (mul_zero _))).mono
    (le_of_eq (mul_zero _))
/-- The count of the front, from two classes of moves. -/
theorem calls_front (W : Weighs c o h s g t fun _ => 0) (A : Adversary P G α) (pub) {m : Move P G → Bool} {k k' a b : ℕ}
    (hw : ∀ x, weight o h s g t (fun _ => 0) x ≤ if m x then k else k') (ha : ∀ i, (A i).Calls m a) (hb : ∀ i, (A i).Calls (!m ·) b) :
    (front A pub).Calls c (k * a + k' * b) :=
  .bind_le (calls_opening fun e => by simpa using W.w e) (fun _ => .serve_two (fun x l => (calls_answer _ W x l).mono (hw x)) (ha _) (hb _) _)
    (by simp)
end
theorem law_sample {Q : Type} {R : Q → Type} {l : PMF α} {f : α → Prog Q R β} {c : Q → Bool} {m : ℕ} (h : ∀ x, Law.Calls c (f x) m) :
    Law.Calls c (sample l >>= f) m := fun x _ => h x
theorem any_calls {Q : Type} {R : Q → Type} {p : Prog Q R α} {m m' : Q → Bool} {a b : ℕ} (ha : p.Calls m a) (hb : p.Calls (!m ·) b) :
    p.Calls m' (a + b) := .of_le (fun x _ => by cases m x <;> rfl) (ha.or hb)
/-- A count of calls on tags in the gated game is the count in the front. -/
theorem calls_play {c : Tagging (Link P G) → Bool} (goal : P.Goal α) {A : Adversary P G α} {n : ℕ}
    (h : ∀ pub, (front A pub).Calls (fun | .tags y => c y | _ => false) n) : (play goal A).Calls (Sum.elim (fun _ => false) c) n := by
  refine .bind_le (quiet_up (fun _ => rfl) _) (fun y => .bind_le (.serve (k := 1) (fun x g => ?_) (h _) _)
    (fun _ => .map (quiet_up (fun _ => rfl) _)) le_rfl) (by simp)
  rcases x with c | p | y
  exacts [quiet_up (fun _ => rfl) _, .map (.call_zero rfl _), .map ((Prog.Calls.call _).mono (by simp))]
/-- Marks the uses of F under the key of e. -/
def uses (e : Link P G) : Tagging (Link P G) → Bool | .give e' _ => e' = e | .test e' .. => e' = e | _ => false

theorem counts : Counts := fun Z α V P G goal A q n r hq hn hr => by
  refine ⟨?_, fun pub => ⟨?_, ?_⟩, fun e D hD => ?_⟩
  · have := calls_play (c := fun | .test .. => true | _ => false) goal fun pub => calls_front (o := 0) (h := 0) (s := 0) (g := fun _ => 0)
      (t := fun _ => 1) ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ A pub
      (k := G.T) (k' := 0) (fun x => ?_) hr fun i => any_calls (hq i) (hn i)
    · refine law_mono (Prog.Calls.of_le (fun x => ?_) this).law (by simp)
      rcases x with z | ⟨e, u⟩ | ⟨e, u, t⟩ | e <;> simp [isTest]
    · rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i <;> simp [weight, Move.isRequest]
      split_ifs with c <;> simp [*]
  · refine .map ((Prog.Calls.serve (k := 1) (o := Sum.elim Signer.Call.isOracle fun _ => false) (fun x T => ?_)
      (.sample_bind fun k => .map (.via (k := 1) (o := fun | .signer c => c.isOracle | _ => false) (fun x => ?_)
        (calls_front (o := 1) (h := 0) (s := 0) (g := fun _ => 0) (t := fun _ => 0) ⟨fun _ => le_rfl, fun _ => le_rfl,
          fun _ h => by simpa using h, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ A pub (k := 1) (k' := 2) (fun x => ?_) hq hn))) _).mono
      (by simp))
    · rcases x with c | p
      · exact .map ((Prog.Calls.call _).mono (by simp))
      · rw [keeps]; split
        exacts [.pure _ _, .map (.sample _ _)]
    · rcases x with c | p | y
      exacts [(Prog.Calls.call _).mono (by simp), .call_zero rfl _, .pure _ _]
    · rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i <;> simp [weight, Move.isOracle]
      split_ifs <;> simp
  · refine .map ((Prog.Calls.serve (k := 1) (o := Sum.elim (!·.isOracle) fun _ => false) (fun x T => ?_)
      (.sample_bind fun k => .map (.via (k := 1) (o := fun | .signer c => !c.isOracle | _ => false) (fun x => ?_)
        (calls_front (o := 0) (h := 0) (s := 1) (g := fun _ => 0) (t := fun _ => 0) ⟨fun _ => le_rfl, fun _ => le_rfl,
          fun _ _ => Bool.toNat_le _, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ A pub (k := 0) (k' := 2) (fun x => ?_) hq hn))) _).mono
      (by simp))
    · rcases x with c | p
      · exact .map ((Prog.Calls.call _).mono (by simp))
      · rw [keeps]; split
        exacts [.pure _ _, .map (.sample _ _)]
    · rcases x with c | p | y
      exacts [(Prog.Calls.call _).mono (by simp), .call_zero rfl _, .pure _ _]
    · rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i <;> simp [weight, Move.isOracle]
  have one : (play goal A).Calls (Sum.elim (fun _ => false) (uses e)) n := by
    refine (calls_play goal fun pub => calls_front (o := 0) (h := 0) (s := 0) (g := fun e' => if e' = e then 1 else 0)
      (t := fun e' => if e' = e then 1 else 0) ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun e' _ => ?_, fun e' _ _ => ?_,
        fun _ => le_rfl⟩ A pub (k := 0) (k' := 1) (fun x => ?_) hq hn).mono (by simp)
    · by_cases c : e' = e <;> simp [uses, c]
    · by_cases c : e' = e <;> simp [uses, c]
    · have f {ι : Type} [DecidableEq ι] (S : Finset ι) (j : ι → Link P G) (hj : Injective j) : ∑ i ∈ S, (if j i = e then 1 else 0) ≤ 1 := by
        rw [sum_boole, Nat.cast_id]
        exact card_le_one.2 fun a ha b hb => hj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i <;> simp only [weight, Move.isOracle, zero_add, add_zero, mul_zero]
      any_goals simp
      · simpa using f univ (·, i) fun _ _ c => (Prod.mk.inj c).1
      · split_ifs
        · simpa using f S (a, ·) fun _ _ c => (Prod.mk.inj c).2
        · simp
  have side {Q Y : Type} {R : Q → Type} {c : Q → Bool} (x : Q ⊕ Y) (T) :
      (keeps (V := R) (fun _ : Y => unif Key) x T).Calls c (1 * (Sum.elim c (fun _ => false) x).toNat) := by
    rcases x with c | p
    · exact .map ((Prog.Calls.call _).mono (by simp))
    · rw [keeps]; split
      exacts [.pure _ _, .map (.sample _ _)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · refine ⟨law_map.2 (law_mono (law_serve side (law_sample fun k => law_map.2 (law_serve (k := 1) (fun x b => ?_) one.law _)) _) (by simp)),
      fun qH h => law_map.2 (law_mono (law_serve side (law_sample fun k => law_map.2 (law_serve (k := 1) (fun x b => ?_) h _)) _) (by simp))⟩
    · rcases x with z | ⟨e', u⟩ | ⟨e', u, t⟩ | e'
      · exact .map (.call_zero rfl _)
      · refine .map ?_; dsimp only; split_ifs with c
        exacts [(Prog.Calls.call_one _).mono (by simp [uses, c]), .call_zero rfl _, .pure _ _]
      · refine .map ?_; dsimp only; split_ifs with c
        exacts [(Prog.Calls.call_one _).mono (by simp [uses, c]), .call_zero rfl _, .pure _ _]
      · exact .pure _ _
    · rcases x with z | ⟨e', u⟩ | ⟨e', u, t⟩ | e'
      · exact .map (.call_one _)
      · refine .map ?_; dsimp only; split_ifs
        exacts [.call_zero rfl _, .call_zero rfl _, .pure _ _]
      · refine .map ?_; dsimp only; split_ifs
        exacts [.call_zero rfl _, .call_zero rfl _, .pure _ _]
      · exact .pure _ _
  · refine ⟨fun k _ => law_map.2 (law_mono (law_serve (k := 1) (fun x b => ?_) one.law _) (by simp)),
      fun qH h k _ => law_map.2 (law_mono (law_serve (k := 1) (fun x b => ?_) h _) (by simp))⟩
    · rcases x with z | ⟨e', u⟩ | ⟨e', u, t⟩ | e'
      · exact .map (.call_zero rfl _)
      · refine .map ?_; dsimp only; split_ifs with c
        exacts [(Prog.Calls.call_one _).mono (by simp [uses, c]), .pure _ _]
      · refine .map ?_; dsimp only; split_ifs with c
        exacts [(Prog.Calls.call_one _).mono (by simp [uses, c]), .pure _ _]
      · exact .pure _ _
    · rcases x with z | ⟨e', u⟩ | ⟨e', u, t⟩ | e'
      · exact .map (.call_one _)
      · refine .map ?_; dsimp only; split_ifs
        exacts [.call_zero rfl _, .pure _ _]
      · refine .map ?_; dsimp only; split_ifs
        exacts [.call_zero rfl _, .pure _ _]
      · exact .pure _ _
end WiderHalves.Gate
