import MoulinCores.Witness.Forgetful
import MoulinCores.Witness.LooseRules
import MoulinCores.Witness.Keys
import MoulinCores.Proof.Honest.Segments
import Common.Tools.Encoding

/-! # Control: signers that forget the mark on a block, beside the true vault -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α : Type}

/-- The low part that a call shows. -/
def lowsOf : (x : Call p) → x.Reply → List (Vec 6 Fq) | .act _ (.open ..), some r => [r.1] | _, _ => []
/-- The adversary that makes these calls in order, and gives the low parts that they show. -/
def tally : List (Call p) → List (Vec 6 Fq) → Adversary p (List (Vec 6 Fq))
  | [], a => pure a
  | x :: l, a => call (R := Two (fun _ => Out) Call.Reply) (.inr x) >>= fun r => tally l (a ++ lowsOf x r)
/-- Batch `n` prepares one attempt on the nonce of batch 0. The signer takes the message `m`, is told `w₁ = 0`, and opens the block. -/
def attemptOn (n : ℕ) (c : Option Name) (m : Bytes) : List (Call (tiny 1)) :=
  [.propose (oneAttempt (0, 0) c), .act n (.join 0)] ++ (if c = none then [.act n (.block 0 0 ())] else []) ++
  [.act n (.start 0), .act n (.enter 0 0 0 0), .act n (.round 0 0 0 ()), .act n (.pass 0 points), .act n (.top 0 0 m), .act n (.hear 0 0 0),
    .act n (.open 0 0 0)]
/-- One attempt opens its block and is closed, and a second attempt carries this block and opens it. -/
def reopen (m m' : Bytes) : Adversary (tiny 1) (List (Vec 6 Fq)) :=
  tally ([.key] ++ makeNonce 0 ++ attemptOn 1 none m ++ [.act 1 (.close 0 0)] ++ attemptOn 2 (some (1, 0)) m') []

/-- Beside the hash `H` and the true vault, each end of the code meets `P`. -/
def Ends (H : Bytes → Out) (key : Key) (P : α → Prop) (c : Code p α) (V : Vault p) : Prop :=
  ∀ r ∈ (lawWith (Honest.beside H key) c V).support, P r.1
section Ends
variable {H : Bytes → Out} {key : Key} {P : α → Prop} {V : Vault p}
theorem ends_hash (x : Bytes) (f : Out → Code p α) : Ends H key P (hash x >>= f) V ↔ Ends H key P (f (H x)) V := by
  have : lawWith (Honest.beside H key) (hash x >>= f) V = lawWith (Honest.beside H key) (f (H x)) V :=
    PMF.pure_bind (H x, V) fun r => lawWith (Honest.beside H key) (f r.1) r.2
  rw [Ends, this, Ends]
theorem ends_vault {x : Ask p} {f : x.Reply → Code p α} (h : ∀ r ∈ (Vault.answer key x V).support, Ends H key P (f r.1) r.2) :
    Ends H key P (vault x >>= f) V := fun y hy => by
  obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff (Vault.answer key x V) (fun r => lawWith (Honest.beside H key) (f r.1) r.2) y).1 hy
  exact h r hr y hy
end Ends

/-- The rest of a list of calls, from the book `B` on. -/
def after (l : List (Call (tiny 1))) (a : List (Vec 6 Fq)) (B : Book (tiny 1)) : Code (tiny 1) (List (Vec 6 Fq) × Book (tiny 1)) :=
  (tally l a).serve (forgetful IsBlock ∅ ⟨2, 0⟩) B
theorem after_cons (x : Call (tiny 1)) (l a B) : after (x :: l) a B =
    Book.step ∅ ⟨2, 0⟩ x B >>= fun r => after l (a ++ lowsOf x r.1) (if spends x then unspend IsBlock r.2 else r.2) := by
  simp [after, tally, forgetful]

section Steps
variable {H : Bytes → Out} {key : Key} {P : List (Vec 6 Fq) × Book (tiny 1) → Prop} {V : Vault (tiny 1)} {l : List (Call (tiny 1))}
  {a : List (Vec 6 Fq)} {B : Book (tiny 1)} {n : ℕ}
/-- The book has the key, and `r` is the request of batch `n`. -/
def Has (key : Key) (B : Book (tiny 1)) (n : ℕ) (r : Request (tiny 1)) : Prop := B.key = some key.pub ∧ B.requests[n]? = some r
theorem has_act {r} (h : Has key B n r) (x : Act (tiny 1)) : Book.step ∅ ⟨2, 0⟩ (.act n x) B = B.act ∅ ⟨2, 0⟩ key.pub.pk n r x := by
  simp [Book.step, h.1, h.2]

theorem on_key (hk : KeyTest key.2.1) (h : ¬ B.keyed) (nx : Ends H key P (after l a { B with key := some key.pub, keyed := True }) V) :
    Ends H key P (after (.key :: l) a B) V := by
  rw [after_cons, Book.step, if_neg h, map_eq_pure_bind, LawfulMonad.bind_assoc]
  refine ends_vault fun r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  simpa [if_pos hk, lowsOf, spends] using nx
theorem on_propose {r} (nx : Ends H key P (after l a { B with requests := B.requests ++ [r] }) V) :
    Ends H key P (after (.propose r :: l) a B) V := by
  rw [after_cons]; simpa [Book.step, lowsOf, spends] using nx
theorem on_join (r) (h : Has key B n r ∧ r.size = 1 ∧ B.status 0 n = .idle ∧ ∀ y, r.Carries y → B.Free 0 () y)
    (nx : Ends H key P (after l a ((B.mark 0 r.Carries (.locked n)).setStatus 0 n .joined)) V) :
    Ends H key P (after (.act n (.join 0) :: l) a B) V := by
  rw [after_cons, has_act h.1]
  simp only [Book.act]
  rw [if_pos ⟨by simp, h.2.2.1, fun i i' y a b => by have := a.1; have := b.1; omega, h.2.2.2⟩]
  simpa [lowsOf, spends] using nx
theorem on_pass (r) (h : Has key B n r ∧ r.size = 1 ∧ B.status 0 n = .joined ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧
      (r.program = .attempts → (n, 0) ∈ B.rounded)) (nx : Ends H key P (after l a (passed B n r)) V) :
    Ends H key P (after (.act n (.pass 0 points) :: l) a B) V := by
  rw [after_cons, has_act h.1]
  simp only [Book.act]
  rw [if_pos ⟨h.2.2.1, fun j _ => by simp [Subsingleton.elim j 0, h.2.2.1], h.2.2.2.1, h.2.2.2.2.1,
    fun a i hi => by obtain rfl : i = 0 := by have := h.2.1; omega
                     exact h.2.2.2.2.2 a, fun i => by simp [points]⟩]
  have e : passed B n r = { B.pass n r 0 with splits := update B.splits n (some ((B.splits n).getD points)) } := by
    rw [pass_one _ _ _ _ h.2.1]
    simp only [passed, Book.setStatus]
    congr 2 <;> funext y <;> exact if_congr Iff.rfl rfl rfl
  rw [e] at nx
  simpa [lowsOf, spends] using nx
/-- An act with one call of the vault, whose reply shows no low part. -/
theorem on_one {x : Act (tiny 1)} {y : Ask (tiny 1)} {g : y.Reply → x.Shows} {B' : Book (tiny 1)}
    (e : Book.step ∅ ⟨2, 0⟩ (.act n x) B = (fun r => (some (g r), B')) <$> vault y) (no : ∀ r, lowsOf (.act n x) r = [])
    (no' : spends (.act n x) = false) (nx : ∀ r ∈ (Vault.answer key y V).support, Ends H key P (after l a B') r.2) :
    Ends H key P (after (.act n x :: l) a B) V := by
  rw [after_cons, e, map_eq_pure_bind, LawfulMonad.bind_assoc]
  exact ends_vault fun r hr => by simpa [no, no'] using nx r hr
theorem on_nonce (h : Has key B n oneNonce ∧ B.status 0 n ≠ .idle ∧ .nonce (n, 0) ∉ B.made)
    (nx : ∀ V', Ends H key P (after l a { B with made := insert (.nonce (n, 0)) B.made }) V') :
    Ends H key P (after (.act n (.nonce 0 0) :: l) a B) V := by
  refine on_one (y := .nonce (n, 0) 0) (g := id) ?_ (fun _ => rfl) rfl fun r _ => nx _
  rw [has_act h.1]; simp only [Book.act]
  rw [if_pos ⟨fun j _ => by simpa [Subsingleton.elim j 0] using h.2.1, by simp, h.2.2⟩, Functor.map_map]; rfl
theorem on_block (h : Has key B n (oneAttempt (0, 0) none) ∧ B.status 0 n ≠ .idle ∧ .block ((n, 0), 0) ∉ B.made)
    (nx : ∀ V', Ends H key P (after l a { B with made := insert (.block ((n, 0), 0)) B.made }) V') :
    Ends H key P (after (.act n (.block 0 0 ()) :: l) a B) V := by
  refine on_one (y := .block ((n, 0), 0) ()) (g := id) ?_ (fun _ => rfl) rfl fun r _ => nx _
  rw [has_act h.1]; simp only [Book.act]
  rw [if_pos ⟨fun j _ => by simpa [Subsingleton.elim j 0] using h.2.1, by simp, h.2.2⟩, Functor.map_map]
theorem on_start (c) (h : Has key B n (oneAttempt (0, 0) c) ∧ B.status 0 n ≠ .idle ∧ (n, 0) ∉ B.started ∧ B.tries < 2 ∧
      .block (c.getD (n, 0), 0) ∈ B.made)
    (nx : ∀ V' : Vault (tiny 1), V'.cores = V.cores → ((V'.tries (n, 0)).plan.born = fun _ => c.getD (n, 0)) →
      Ends H key P (after l a { B with started := insert (n, 0) B.started, tries := B.tries + 1 }) V') :
    Ends H key P (after (.act n (.start 0) :: l) a B) V := by
  refine on_one (y := .start (n, 0) ⟨univ \ ∅, (0, 0), (B.splits 0).elim ⟨0, 0⟩ (· 0), fun _ => c.getD (n, 0)⟩) (g := id) ?_ (fun _ => rfl) rfl
    fun r hr => nx _ ?_ (by rw [start_plans hr, if_pos rfl])
  · rw [has_act h.1]; simp only [Book.act]
    rw [if_pos ⟨fun j _ => by simpa [Subsingleton.elim j 0] using h.2.1, rfl, Nat.one_pos, h.2.2.1, h.2.2.2.1, forall_slot.2 h.2.2.2.2⟩,
      Functor.map_map]; rfl
  · simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr; rfl
theorem on_enter (r) (h : Has key B n r ∧ B.status 0 n ≠ .idle ∧ (n, 0) ∈ B.started ∧ B.entered (n, 0) = ∅)
    (nx : ∀ V' : Vault (tiny 1), V'.cores = V.cores → (V'.tries (n, 0)).plan = (V.tries (n, 0)).plan →
      Ends H key P (after l a { B with entered := update B.entered (n, 0) {0} }) V') :
    Ends H key P (after (.act n (.enter 0 0 0 0) :: l) a B) V := by
  refine on_one (y := .enter (n, 0) 0 0 0) (g := id) ?_ (fun _ => rfl) rfl fun r hr => nx _ ?_ (enter_plans hr _)
  · rw [has_act h.1]; simp only [Book.act]
    rw [if_pos ⟨h.2.1, h.2.2.1, by simp [h.2.2.2]⟩, h.2.2.2, Functor.map_map]; rfl
  · simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure] at hr
    obtain ⟨_, -, hr⟩ := hr
    split_ifs at hr <;> simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr <;> obtain ⟨_, -, rfl⟩ := hr <;> rfl
theorem on_round (r) (h : Has key B n r ∧ (n, 0) ∈ B.started ∧ B.entered (n, 0) = {0} ∧ (n, 0) ∉ B.rounded)
    (nx : ∀ V' : Vault (tiny 1), V'.cores = V.cores →
      ((V'.tries (n, 0)).point = fun i => (V.cores ((V.tries (n, 0)).plan.born 0, 0)).residue i) →
      Ends H key P (after l a { B with rounded := insert (n, 0) B.rounded }) V') :
    Ends H key P (after (.act n (.round 0 0 0 ()) :: l) a B) V := by
  refine on_one (y := .round (n, 0) 0 0 ()) (g := id) (B' := { B with rounded := insert (n, 0) B.rounded }) ?_ (fun _ => rfl) rfl fun r hr => ?_
  · rw [has_act h.1]; simp only [Book.act]
    rw [if_pos ⟨h.2.1, h.2.2.1, h.2.2.2, tiny_grid 1⟩, Functor.map_map]
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact nx _ rfl (by simp [Plan.block, Profile.moved])
theorem on_top (r m) (h : Has key B n r ∧ B.phase 0 (n, 0) = some (.ready, { msg := [] }))
    (nx : Ends H key P (after l a { B.setPhase 0 (n, 0) (some (.topped, { msg := m })) with
      tops := update B.tops (n, 0) (update (B.tops (n, 0)) 0 (some m)), signed := m :: B.signed }) V) :
    Ends H key P (after (.act n (.top 0 0 m) :: l) a B) V := by
  refine on_one (y := .settle (n, 0) m) (g := id) ?_ (fun _ => rfl) rfl fun r hr => (by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact nx)
  rw [has_act h.1]; simp only [Book.act]
  rw [if_pos (by simp [h.2]), if_pos fun j _ => by simp [Subsingleton.elim j 0], Functor.map_map]; rfl
theorem on_hear (r m) {c} (ec : sampleInBall (H (commitment H key.pub.pk m 0)) = c) (hc : Admitted c)
    (h : Has key B n r ∧ B.phase 0 (n, 0) = some (.topped, { msg := m }))
    (nx : Ends H key P (after l a (B.setPhase 0 (n, 0) (some (.before 0, { msg := m, chal := c })))) V) :
    Ends H key P (after (.act n (.hear 0 0 0) :: l) a B) V := by
  rw [after_cons, has_act h.1]
  simp only [Book.act, h.2]
  simp only [challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, ends_hash, spends, Bool.false_eq_true, if_false]
  rw [show sampleInBall (H (take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ m)) ++ w1Encode 0)))) = c from ec, if_pos hc]
  simpa [lowsOf] using nx
theorem on_close (r) (h : Has key B n r) (nx : Ends H key P (after l a (B.close 0 (n, 0))) V) :
    Ends H key P (after (.act n (.close 0 0) :: l) a B) V := by
  rw [after_cons, has_act h]; simpa [Book.act, lowsOf, spends] using nx
theorem on_open (c' : Option Name) (m c) (h : Has key B n (oneAttempt (0, 0) c') ∧ B.phase 0 (n, 0) = some (.before 0, { msg := m, chal := c }) ∧
      B.held 0 (.block (c'.getD (n, 0), 0)) = some (.bound (n, 0)))
    (nx : Ends H key P (after l (a ++ [V.low key (n, 0) c]) (unspend IsBlock
      { (B.mark 0 (· = .block (c'.getD (n, 0), 0)) .spent).setPhase 0 (n, 0) (some (.after 0, { msg := m, chal := c })) with
        opens := update B.opens (n, 0) (update (B.opens (n, 0)) 0 (update (B.opens (n, 0) 0) 0 (some { msg := m, chal := c }))) })) V) :
    Ends H key P (after (.act n (.open 0 0 0) :: l) a B) V := by
  rw [after_cons, has_act h.1]
  simp only [Book.act, h.2.1]
  rw [if_pos ⟨forall_slot.2 fun _ => h.2.2, by simp⟩]
  rw [if_neg (show ¬ (0 : ℕ) = 1 by decide),
    filter_true_of_mem fun b _ => ⟨rfl, mem_univ _, fun j _ => by simp [Subsingleton.elim j 0]⟩]
  simp only [zero_ne_one, if_false, false_and, or_false, true_and]
  have e (y : Item (tiny 1)) : (∃ b, y = .block ((oneAttempt (0, 0) c').blockAt n 0 b)) = (y = .block (c'.getD (n, 0), 0)) :=
    propext exists_slot
  simp only [e, map_bind, LawfulMonad.bind_assoc, map_pure, pure_bind]
  refine ends_vault fun r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  simpa only [lowsOf, spends, if_true, onSlots_univ] using nx
end Steps

attribute [local irreducible] after
attribute [local simp] Has Book.Free Book.mark Book.setStatus Book.setPhase Book.close unspend passed Whole forall_party Item.batch forall_slot
  exists_slot univ_slot Request.blockAt IsBlock

/-- Control: let the one signer of a profile in bounds forget the mark *spent* on blocks. Fix the hash and a key that passes its test, and let the
challenges `c` and `c'` of two messages at the reported `w₁ = 0` be admitted. Then an adversary that reads no key gets two low parts from the true
vault, and their difference is `16 (c' - c) s₂` at each end of the run. -/
theorem forgotten_block_shows (H : Bytes → Out) (key : Key) (m m' : Bytes) (hk : KeyTest key.2.1) :
    let c := sampleInBall (H (commitment H key.pub.pk m 0)); let c' := sampleInBall (H (commitment H key.pub.pk m' 0))
    Admitted c → Admitted c' → ∀ r ∈ (fixed H ((aroundForgetful IsBlock ∅ ⟨2, 0⟩ (reopen m m')).serve (keeper key) {})).support,
      ∃ ψ ψ', r.1.1 = [ψ, ψ'] ∧ ψ - ψ' = 16 * scale (c' - c) (modq key.2.2) := by
  intro c c' hc hc'
  rw [Honest.fixed_serve]
  change Ends H key (fun o : List (Vec 6 Fq) × Book (tiny 1) => ∃ ψ ψ', o.1 = [ψ, ψ'] ∧ ψ - ψ' = 16 * scale (c' - c) (modq key.2.2)) _ _
  have e : aroundForgetful IsBlock ∅ ⟨2, 0⟩ (reopen m m') =
      after ([.key] ++ makeNonce 0 ++ attemptOn 1 none m ++ [.act 1 (.close 0 0)] ++ attemptOn 2 (some (1, 0)) m') [] {} := by
    unfold after; rfl
  rw [e]
  simp only [makeNonce, attemptOn, List.cons_append, List.nil_append, if_true, reduceCtorEq, if_false]
  refine on_key hk id (on_propose (on_join oneNonce (by simp) (on_nonce (by simp) fun _ => ?_)))
  refine on_pass oneNonce (by simp) (on_propose (on_join (oneAttempt (0, 0) none) (by simp) ?_))
  refine on_block (by simp) fun V₀ => on_start none (by simp) fun V₁ a₁ b₁ => ?_
  refine on_enter (oneAttempt (0, 0) none) (by simp) fun V₂ a₂ b₂ => on_round (oneAttempt (0, 0) none) (by simp) fun V₃ a₃ b₃ => ?_
  refine on_pass (oneAttempt (0, 0) none) (by simp) (on_top (oneAttempt (0, 0) none) m (by simp) ?_)
  refine on_hear (oneAttempt (0, 0) none) m (c := c) rfl hc (by simp) (on_open none m c (by simp) ?_)
  refine on_close (oneAttempt (0, 0) none) (by simp) (on_propose (on_join (oneAttempt (0, 0) (some (1, 0))) (by simp) ?_))
  refine on_start (some (1, 0)) (by simp) fun V₄ a₄ b₄ => ?_
  refine on_enter (oneAttempt (0, 0) (some (1, 0))) (by simp) fun V₅ a₅ b₅ =>
    on_round (oneAttempt (0, 0) (some (1, 0))) (by simp) fun V₆ a₆ b₆ => ?_
  refine on_pass (oneAttempt (0, 0) (some (1, 0))) (by simp) (on_top (oneAttempt (0, 0) (some (1, 0))) m' (by simp) ?_)
  refine on_hear (oneAttempt (0, 0) (some (1, 0))) m' (c := c') rfl hc' (by simp) (on_open (some (1, 0)) m' c' (by simp) ?_)
  intro r hr
  unfold after at hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨_, _, rfl, ?_⟩
  simp only [Vault.low, b₃, b₆, b₂, b₅, b₁, b₄, a₅, a₄, a₃, Option.getD_some, Option.getD_none, sub_scale, mul_sub]
  abel

/-! ## The premises can be met -/
/-- The answer with its sign bits flipped. -/
def flipped (o : Out) : Out := fun i => if i.val < 8 then 255 - o i else o i
theorem ball_flipped (o : Out) : sampleInBall (flipped o) = -sampleInBall o := by
  have bit : ∀ (x : Fin 256) (b : Fin 8), (255 - x).val.testBit b = !x.val.testBit b := by decide +kernel
  have d : (List.ofFn (flipped o)).drop 8 = (List.ofFn o).drop 8 := by
    refine List.ext_getElem (by rw [List.length_drop, List.length_drop, List.length_ofFn, List.length_ofFn]) fun i _ _ => ?_
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn, flipped, if_neg (by simp)]
  funext k
  rw [sampleInBall, d, Pi.neg_apply, sampleInBall]
  generalize (List.ofFn o).drop 8 = l
  have z : ((fun _ => 0, 207) : (ℕ → ℤ) × ℕ) = (fun s : (ℕ → ℤ) × ℕ => (-s.1, s.2)) (fun _ => 0, 207) :=
    Prod.ext (funext fun _ => by simp) rfl
  conv_lhs => rw [z]
  rw [List.foldl_hom (fun s : (ℕ → ℤ) × ℕ => (-s.1, s.2))]
  · rfl
  rintro ⟨c, i⟩ j
  by_cases h : i < 256 ∧ j.val ≤ i
  · have lt : (Fin.ofNat 256 ((i - 207) / 8)).val < 8 := by simp [Fin.ofNat]; omega
    have : (255 - o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) = !(o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) :=
      bit _ ⟨(i - 207) % 8, Nat.mod_lt _ (by norm_num)⟩
    simp only [if_pos h, flipped, if_pos lt, this]
    refine Prod.ext (funext fun x => ?_) rfl
    generalize (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) = s
    clear this lt h
    by_cases e : x = j.val <;> by_cases e' : x = i <;> cases s <;>
      simp only [update_apply, Pi.neg_apply, e, e', if_true, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, neg_neg, apply_ite (Neg.neg : ℤ → ℤ)]
  · simp only [if_neg h]

attribute [local irreducible] Ball in
/-- Witness: a good key with two nonzero parts, a function in place of the hash and two messages meet the premises of `forgotten_block_shows`, with
the challenges `c` and `-c` for a `c` with 49 signs. The difference is then `-32 c s₂`. -/
theorem forgotten_met : ∃ (H : Bytes → Out) (key : Key) (m m' : Bytes), GoodKey key ∧ key.2.1 ≠ 0 ∧ key.2.2 ≠ 0 ∧
    let c := sampleInBall (H (commitment H key.pub.pk m 0)); let c' := sampleInBall (H (commitment H key.pub.pk m' 0))
    Admitted c ∧ Admitted c' ∧ c ∈ Ball ∧ c' = -c := by
  obtain ⟨o, ho, ha⟩ := admitted
  obtain ⟨key, hk, h1, h2⟩ := goodKey
  let H : Bytes → Out := fun x => if x.length = 48 then (if x.head? = some 0 then o else flipped o)
    else if x.length = 65 ∨ x.length = 832 ∧ x.head? = some 1 then fun _ => 1 else fun _ => 0
  have head (m : ℕ) (b : Fin 256) (l : Bytes) : (take (m + 1) (fun _ => b) ++ l).head? = some b := by
    rw [take, List.ofFn_const, List.replicate_succ (n := 255), List.take_succ_cons, List.cons_append, List.head?_cons]
  have H48 (x : Bytes) (hx : x.length = 48) : H x = if x.head? = some 0 then o else flipped o := if_pos hx
  have H' (x : Bytes) (hx : x.length ≠ 48) :
      H x = if x.length = 65 ∨ x.length = 832 ∧ x.head? = some 1 then fun _ => 1 else fun _ => 0 := if_neg hx
  clear_value H
  have e (m : Bytes) (b : Fin 256) (hb : H (take 64 (H key.pub.pk.encode) ++ m) = fun _ => b) (h01 : b = 0 ∨ b = 1) :
      commitment H key.pub.pk m 0 = take 48 fun _ => b := by
    rw [commitment, hb]
    have len : (take 64 (fun _ => b) ++ w1Encode 0).length = 832 := by rw [List.length_append, length_take64, length_w1Encode]
    rw [H' _ (by omega), len, head 63]
    rcases h01 with rfl | rfl
    · rw [if_neg (by decide)]
    · rw [if_pos (.inr ⟨rfl, rfl⟩)]
  have l0 : (take 64 (H key.pub.pk.encode) ++ []).length = 64 := by rw [List.append_nil, length_take64]
  have l1 : (take 64 (H key.pub.pk.encode) ++ [0]).length = 65 := by rw [List.length_append, length_take64]; rfl
  have e0 := e [] 0 (by rw [H' _ (by omega), if_neg (by omega)]) (.inl rfl)
  have e1 := e [0] 1 (by rw [H' _ (by omega), if_pos (.inl l1)]) (.inr rfl)
  have g (b : Fin 256) : H (take 48 fun _ => b) = if some b = some 0 then o else flipped o := by
    rw [H48 _ (length_take48 _), ← head 47 b [], List.append_nil]
  refine ⟨H, key, [], [0], hk, h1, h2, ?_⟩
  rw [e0, e1, g, g, if_pos rfl, if_neg (by decide), ball_flipped]
  generalize sampleInBall o = c at ha ho
  intro _ _
  refine ⟨ha, by rw [Admitted, mul_neg_conj]; exact ha, ?_, Eq.refl _⟩
  exact ho

end MoulinCores.Witness
