import Block.Joined.Proof.Path.Moves
/-! # Key generation of two honest parties, on shares that sum to the true values -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Block.Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (row)
open Block.Witness (caps Relay Shown table mem_pure One com gen set_set set_runs mem_of_eq dq_zero bits_zero)
set_option linter.unusedSectionVars false
variable [Params]

/-- The relay returns each sum as it reads it. -/
def keygen : Relay Key := do
  let (_, _, v) ← round 0 (.inl (.keygen com (.keygen 0))) ⟨0, gen, none, []⟩
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, _, s) ← round 0 (.inr x₁) ⟨0, gen, none, [x₁]⟩
  let sd : LateSeed := ungroup (s .seed)
  vow 0 (.seed sd) ⟨0, gen, none, [.seed sd, x₁]⟩
  let (l, l', o) ← round 0 (.inr .go) ⟨0, gen, none, [.go, .committed, .seed sd, x₁]⟩
  let t := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t
  vow 0 x₃ ⟨0, gen, none, [x₃, .go, .committed, .seed sd, x₁]⟩
  both 0 (.inr (.listed fun j => ((if j = 0 then l else l').map (·.2.2)).getD 0))
  pure (keyOf sd t)
/-- The shares of the two parties sum to the values of `x`, for the key 0. -/
structure Keyed (f : ℕ → Fetched) (x : Keying) : Prop where
  sum : (f 0).keying + (f 1).keying = (0, 0, (x.total 0).2.2)
  key : x.M.1 = 0
  tag : x.M.2.2 = 0
  wide : ∀ i ≤ 1, (f i).wide = 0 ∧ (f i).dealt = (x.M, 0)
def image (x : Keying) : Vec 6 Fp := maskedImage 0 0 x.κ
def keyOn (x : Keying) : Key := keyOf x.sd (image x)
theorem image_val (x : Keying) (c) : (image x c).val = q * (x.κ c).val := by
  have := (x.κ c).2
  have e : image x c = ((q * (x.κ c).val : ℕ) : Fp) := by simp [image, maskedImage, ringMul]
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by show _ < 16476570255361 * 1; simp only [q] at *; omega)]
theorem keyOn_snd (x : Keying) : (keyOn x).2 = Witness.key0.2 :=
  congrArg high (funext fun c => by
    rw [reduceQ, image_val, Nat.cast_mul, show ((q : ℕ) : Fq) = 0 from ZMod.natCast_self _, zero_mul]; simp [reduceQ])
variable {f : ℕ → Fetched} {x : Keying} {i : ℕ}
def km (f : ℕ → Fetched) (i : ℕ) (L : List In) : Machine := (fetched .init 0 false (f i)).set 0 (Run.keying 0 gen L)
def held (f : ℕ → Fetched) (x : Keying) (i : ℕ) : Machine := (fetched .init 0 false (f i)).store 0 0 ⟨⟨keyOn x, com⟩, false, 0, 0⟩
theorem km_got (L) : (km f i L).got 0 false = f i := by simp [km, Machine.set, fetched_got]
theorem km_step (L y) : (km f i L).step i 0 (.inr y) = (km f i L).keying i 0 0 gen (y :: L) := by simp only [Machine.step, km, set_runs]
theorem km_next (L L') : (km f i L).set 0 (Run.keying 0 gen L') = km f i L' := set_set ..
abbrev view₁ (x : Keying) : List In := [.sums 0 0 x.mb]
abbrev view₂ (x : Keying) : List In := .seed x.sd :: view₁ x
abbrev view₄ (x : Keying) : List In := .go :: .committed :: view₂ x
abbrev view₅ (x : Keying) : List In := .opened 0 (bitsOf (true, true)) (image x) :: view₄ x
theorem pair0 (L) : Pair01 ⟨0, gen, none, L⟩ := ⟨rfl, Subset.rfl⟩
theorem k₃ (L) : (km f i L).step i 0 (.inr .committed) = (km f i L).given (act (.release (Place.at ⟨0, gen, none, L⟩))) (km f i (.committed :: L)).quiet := by
  rw [km_step, ← km_next L (.committed :: L)]; rfl
theorem shift_eq (g) (db) : Block.shift g 0 db = -db := funext fun _ => by simp [Block.shift, KeyVec.s1_zero]
theorem first (i) (z : Prep) {N} (may : z.may clean i 0 gen false = some N) (old : z.drawn 0 = some f) (B) :
    Sends i (Machine.init.step i 0 (.inl (.keygen com (.keygen 0)))) z (z.give i 0 false f) B none [] (km f i [])
      (Place.at ⟨0, gen, none, []⟩) ((f i).keying.first true (f i).wide 0) := by
  have e : Run i ((fetched .init 0 false (f i)).keying i 0 0 gen []) (z.give i 0 false f, 0) B = Run i (km f i []).quiet (z.give i 0 false f, 0)
      (B.act clean i (.send (Place.at ⟨0, gen, none, []⟩) ((f i).keying.first true (f i).wide 0))).2 :=
    run_send _ (by rw [show (fetched .init 0 false (f i)).got 0 false = f i by simp [fetched_got]]; rfl) _
  exact ⟨B.heads, mem_fetch may old (mem_of_eq e)⟩
theorem seed (i) (z B) : Sends i ((km f i []).step i 0 (.inr (.sums 0 0 x.mb))) z z B none [] (km f i (view₁ x))
    (Place.at ⟨0, gen, none, view₁ x⟩) (f i).keying.seed := ⟨B.heads, mem_of_eq (by
  rw [km_step, ← km_next [] (view₁ x)]; exact run_send _ (by rw [km_got]) _)⟩
theorem chk (i) (z B) : Run i ((km f i (view₁ x)).step i 0 (.inr (.seed x.sd))) z B = Run i (km f i (view₂ x)).quiet z
    (B.act clean i (.commit (Place.at ⟨0, gen, none, view₂ x⟩) ((f i).keying.seedCheck true x.sd 0))).2 := by
  rw [km_step, ← km_next (view₁ x) (view₂ x)]; exact run_commit _ (by rw [km_got]) _
theorem chk' (i) (z B) : Run i ((km f i (view₄ x)).step i 0 (.inr (.opened 0 (bitsOf (true, true)) (image x)))) z B = Run i (km f i (view₅ x)).quiet z
    (B.act clean i (.commit (Place.at ⟨0, gen, none, view₅ x⟩)
      ((f i).keying.openedCheck true 0 0 (0 - Block.shift 0 0 x.mb) (bitsOf (true, true)) (image x)))).2 := by
  rw [km_step]
  refine (run_ora ..).trans ((run_ora ..).trans ((run_commit _ (by rw [km_got]) _).trans ?_))
  rw [km_next]; rfl
theorem fin (i) (hi : i = 0 ∨ i = 1) (z B l) (hl : l = 0) (p : Passed B (Place.at ⟨0, gen, none, view₅ x⟩)) :
    Ends i ((km f i (.committed :: view₅ x)).step i 0 (.inr (.listed l))) z B none [.key (keyOn x)] (held f x i) := ⟨_, mem_of_eq (by
  have ok : Accepted (bitsOf (true, true)) (image x) ∧ Conforms com (table (.weights (label 0) x.sd)) 0 (dqOf 0 0) l :=
    ⟨⟨rfl, rfl, fun c => by rw [image_val, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (x.κ c).2 (by decide)⟩,
      fun j => ⟨0, by simp, by simp [weigh, dq_zero], by simp [hl]⟩⟩
  rw [km_step]
  refine (run_passes hi p).trans ((run_ora ..).trans ((congrArg (Run i · (z, 0) _) (if_pos ok)).trans ?_))
  rw [dq_zero, show (km f i _).store 0 0 _ = held f x i by simp only [km, held, Machine.store, set_set]; rfl]; rfl)⟩
variable (K : Keyed f x)
include K
theorem opn (i) (hi : i = 0 ∨ i = 1) (z B) (p : Passed B (Place.at ⟨0, gen, none, view₂ x⟩)) :
    Sends i ((km f i (.committed :: view₂ x)).step i 0 (.inr .go)) z z B (some (0, x.sd, 0)) [] (km f i (view₄ x))
      (Place.at ⟨0, gen, none, view₄ x⟩) ((f i).keying.opened true 0 0 +
        if gen.first i then Field.opened.of (fun ι => group (Block.shift 0 0 x.mb) ι, 0) else 0) := ⟨_, mem_of_eq (by
  have l : listing 0 (f i).dealt.2 = 0 := funext fun _ => by simp [listing, (K.wide i (by omega)).2]
  rw [km_step]
  refine (run_passes hi p).trans ((run_ora ..).trans ((run_ora ..).trans ((run_send _ (by rw [km_got]) _).trans ?_)))
  simp only [km_got, km_next, table, if_true, l]; rfl)⟩
theorem X_eq (g) : x.X g = x.mb := funext fun _ => by simp [Keying.X, K.key, KeyVec.s1_zero]
variable {cmd : ℕ → Command τ} {c : Config (scheme caps)} {live : Lives} {b : Prep} {N : Named}
theorem can_keygen (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen 0)) (hn : b.named 0 = some (gen, N)) (hd : b.drawn 0 = some f)
    (hf : b.fetched = ∅) (A : At cmd c [] [] (fun _ => .init) b (.init _)) :
    Can live keygen c fun r c' => r = keyOn x ∧ ∃ B, Fresh B 16 ∧ At cmd c' [(1, 0), (0, 0)]
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] (two (held f x 0) (held f x 1)) ((b.give 0 0 false f).give 1 0 false f) B := by
  have e₁ : (f 0).keying.first true (f 0).wide 0 + (f 1).keying.first true (f 1).wide 0 = Field.conv.of (0, x.mb) := by
    rw [← KeyingShare.first_add, K.sum, (K.wide 0 (by omega)).1, (K.wide 1 le_rfl).1, add_zero, add_zero]
    refine (Keying.first_total x 0 true 0 0).trans ?_
    simp only [if_true, zero_add, K.key, KeyVec.s1_zero]
    exact congrArg _ (by ext <;> simp)
  have e₂ : (f 0).keying.seed + (f 1).keying.seed = Field.seed.of fun ι => group x.sd ι := by
    rw [← KeyingShare.seed_add, K.sum]; exact Keying.seed_total x 0
  have e₃ : (f 0).keying.opened true 0 0 + (if gen.first 0 then Field.opened.of (fun ι => group (Block.shift 0 0 x.mb) ι, 0) else 0) +
      ((f 1).keying.opened true 0 0 + if gen.first 1 then Field.opened.of (fun ι => group (Block.shift 0 0 x.mb) ι, 0) else 0) =
      Field.opened.of (0, bitsOf (true, true), slotsAt (image x)) := by
    rw [if_pos (show gen.first 0 = true from decide_eq_true fun _ _ => Nat.zero_le _), if_neg (show ¬ gen.first 1 = true from
      fun e => absurd (of_decide_eq_true e 0 (mem_insert_self ..)) (by omega)), add_zero, add_right_comm, ← KeyingShare.opened_add, K.sum]
    refine (congrArg (· + _) (Keying.opened_total x 0 true 0 0)).trans ((Field.of_add ..).symm.trans (congrArg _ ?_))
    simp only [if_true, X_eq K, shift_eq, bits_zero, Prod.mk_add_mk, add_zero]
    exact Prod.ext (funext fun ι => (group_add ..).symm.trans (by rw [add_neg_cancel, group_zero]; rfl)) rfl
  have c₁ : (f 0).keying.seedCheck true x.sd 0 + (f 1).keying.seedCheck true x.sd 0 = 0 := by
    rw [← KeyingShare.seedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.seedCheck_total x 0 true x.sd 0).trans (by simp))
    simp only [KeyingShare.seedCheck, if_true]
  have c₂ : (f 0).keying.openedCheck true 0 0 (0 - Block.shift 0 0 x.mb) (bitsOf (true, true)) (image x) +
      (f 1).keying.openedCheck true 0 0 (0 - Block.shift 0 0 x.mb) (bitsOf (true, true)) (image x) = 0 := by
    rw [← KeyingShare.openedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.openedCheck_total x 0 true 0 0 (0 - Block.shift 0 0 x.mb) (bitsOf (true, true)) (image x)).trans
      (by simp [X_eq K, shift_eq, bits_zero, image]))
    simp only [KeyingShare.openedCheck, if_true]
  replace A : At cmd c [] [] (two .init .init) b (.init _) := by convert A using 1; simp [two]
  refine (two_round (a := none) (j := 0) one A (fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) nofun
    (fun B _ => first (N := N) 0 b (by simp [Prep.may, hn, hf, clean, Task.S, com]) hd B)
    (fun B _ => first (N := N) (f := f) 1 _ (by simp [Prep.may, Prep.give, hn, hf, clean, Task.S, com]) (by simp [Prep.give]) B) (pair0 _) rfl
    (fun t e => by cases e; exact ⟨h₀.symm, nofun, nofun⟩) fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, F, A⟩
  rw [bump_two] at A
  simp only [e₁, Field.of_self, Field.of_ne (show Field.load ≠ .conv by decide)]
  refine (two_round (a := none) one A F nofun (fun B _ => seed 0 _ B) (fun B _ => seed 1 _ B) (pair0 _) rfl nofun fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, F, A⟩
  simp only [e₂, Field.of_self, ungroup_group (show 12 ≤ 3 * 4 by decide)]
  refine (two_vow one A F (chk 0 _) (chk 1 _) (k₃ _) (k₃ _) (pair0 _) rfl rfl c₁).then ?_
  rintro _ c ⟨B, p, F, A⟩
  refine (two_round (a := some (Place.at ⟨0, gen, none, view₂ x⟩)) (j := 4) one A (F.mono (by norm_num)) (fun _ e => Option.some.inj e ▸ p) (fun B h => opn K 0 (.inl rfl) _ B (h _ rfl))
    (fun B h => opn K 1 (.inr rfl) _ B (h _ rfl)) (pair0 _) rfl nofun fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, F, A⟩
  simp only [e₃, Field.of_self, ungroup_zero, leftInverse_invFun slotsAt_injective (image x)]
  refine (two_vow one A F (chk' 0 _) (chk' 1 _) (k₃ _) (k₃ _) (pair0 _) rfl rfl c₂).then ?_
  rintro _ c ⟨B, p, F, A⟩
  refine (two_both one A F p (fun B h => fin 0 (.inl rfl) _ B _ (funext fun j => by simp) h)
    fun B h => fin 1 (.inr rfl) _ B _ (funext fun j => by simp) h).then ?_
  rintro _ c ⟨B, F, A⟩
  exact .pure ⟨rfl, B, F.mono (by norm_num), A⟩
end Block.Joined.Path
