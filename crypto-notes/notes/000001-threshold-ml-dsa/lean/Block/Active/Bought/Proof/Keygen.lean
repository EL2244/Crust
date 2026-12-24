import Block.Active.Bought.Statement
import Block.Active.Proof.Played.Top
/-! # Key generation -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {c : Cfg T} {cmd : ℕ → Command τ} {u : Rest T} {b : Prep} {old : ℕ} {g : ℕ → Fetched} {me : Fetched} {z : Draw}
theorem can_keygen {msg p} (F : Fine σ.tab z.A z.s msg p) (K : Keyed g me z) (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen old)) {N} (hn : b.named old = some (gen, N))
    (hd : b.drawn old = some g) (hf : b.fetched = ∅) (ok : σ.ok' ((old, gen), 0, 1))
    (A : At cmd u c (upto 0) [] (fun _ => .init) (fun _ => .init _) b) :
    Gets σ (keygen old me) c fun r c' => r = (keyOn z, z.s.1) ∧ ∃ l H, Both old l H 16 ∧ H 2 = [] ∧ At cmd u c' (upto 1) [(1, 0, .key (keyOn z)), (0, 0, .key (keyOn z))]
      (two (held old g z 0) (held old g z 1)) l ((b.give 0 old false g).give 1 old false g) := by
  have fits (L) : Fits σ ⟨old, gen, none, L⟩ := ⟨.inr rfl, .inr (.inr rfl), ok⟩
  have in2 {M : Type} [AddCommGroup M] (L) (y : M) : part2 (Place.at ⟨old, gen, none, L⟩).2 y = y :=
    (congrArg List.sum (if_pos (show 2 ∈ ({0, 1, 2} : Finset ℕ) by decide))).trans (List.sum_singleton ..)
  obtain ⟨W, hW⟩ : ∃ W, σ.tab (.weights (label old) z.sd) = W := ⟨_, rfl⟩
  have hA := F.mat z.sd.rho
  have e₁ : (g 0).keying.first true (g 0).wide 0 + (g 1).keying.first true (g 1).wide 0 + me.keying.first true me.wide 0 =
      Field.conv.of ((modP z.s).1, z.mb) := by
    rw [← KeyingShare.first_add, ← KeyingShare.first_add, K.sum, (K.wide 0 (by omega)).1, (K.wide 1 le_rfl).1, K.own.1]
    simp only [add_zero]
    refine (Keying.first_total z.toKeying z.s true 0 0).trans ?_
    simp only [if_true, zero_add, K.s1]
    exact congrArg _ (by ext <;> simp)
  have e₂ : (g 0).keying.seed + (g 1).keying.seed + me.keying.seed = Field.seed.of fun ι => group z.sd ι := by
    rw [← KeyingShare.seed_add, ← KeyingShare.seed_add, K.sum]; exact Keying.seed_total z.toKeying z.s
  have e₃ : (g 0).keying.opened true W z.A + (if gen.first 0 then Field.opened.of (fun ι => group (Block.shift W 0 z.mb) ι, 0) else 0) +
      ((g 1).keying.opened true W z.A + if gen.first 1 then Field.opened.of (fun ι => group (Block.shift W 0 z.mb) ι, 0) else 0) +
      me.keying.opened true W z.A = Field.opened.of (fun ι => group (Xi W z) ι, bitsOf (true, true), slotsAt (maskedImage z.A z.s z.κ)) := by
    rw [if_pos (show gen.first 0 = true from decide_eq_true fun _ _ => Nat.zero_le _), if_neg (show ¬ gen.first 1 = true from
      fun e => absurd (of_decide_eq_true e 0 (mem_insert_self ..)) (by omega)), add_zero, add_right_comm _ _ ((g 1).keying.opened true W z.A), add_right_comm,
      ← KeyingShare.opened_add, ← KeyingShare.opened_add, K.sum]
    refine (congrArg (· + _) (Keying.opened_total z.toKeying z.s true W z.A)).trans ((Field.of_add ..).symm.trans (congrArg _ ?_))
    simp only [if_true, F.bits, Prod.mk_add_mk, add_zero]
    exact Prod.ext (funext fun ι => (group_add ..).symm) rfl
  have c₁ : (g 0).keying.seedCheck true z.sd 0 + (g 1).keying.seedCheck true z.sd 0 + me.keying.seedCheck true z.sd 0 = 0 := by
    rw [← KeyingShare.seedCheck_add, ← KeyingShare.seedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.seedCheck_total z.toKeying z.s true z.sd 0).trans (by simp))
    simp only [KeyingShare.seedCheck, if_true]
  have c₂ : (g 0).keying.openedCheck true W z.A (Xi W z - Block.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ) +
      (g 1).keying.openedCheck true W z.A (Xi W z - Block.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ) +
      me.keying.openedCheck true W z.A (Xi W z - Block.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ) = 0 := by
    rw [← KeyingShare.openedCheck_add, ← KeyingShare.openedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.openedCheck_total z.toKeying z.s true W z.A (Xi W z - Block.shift W 0 z.mb) (bitsOf (true, true))
      (maskedImage z.A z.s z.κ)).trans (by simp [Xi, F.bits]))
    simp only [KeyingShare.openedCheck, if_true]
  have l₂ : listing W me.dealt.2 = 0 := funext fun _ => by simp [listing, K.own.2]
  replace A : At cmd u c (upto 0) [] (two .init .init) (fun _ => .init _) b := by convert A using 1; simp [two]
  refine (can_round (old := old) (j := 0) (H := fun _ => []) A one (.inl ⟨by rw [h₀], rfl⟩) (by exact trivial) (fits _) (by simp [level])
    (fun _ _ => ⟨rfl, fun _ _ => ⟨id, rfl, rfl, id, fun _ => id⟩⟩) (in2 _ _).symm
    (k₀ (N := N) (by simp [Prep.may, hn, hf, Task.S, com]) hd)
    (k₀ (N := N) (g := g) (by simp [Prep.may, Prep.give, hn, hf, Task.S, com]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  simp only [in2, e₁, Field.of_self, Field.of_ne (show Field.load ≠ .conv by decide)]
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _) (by simp [level]) B (in2 _ _).symm seed seed).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  dsimp only
  rw [in2, e₂, Field.of_self, ungroup_group (show 12 ≤ 3 * 4 by decide)]
  refine (can_vow A one rfl (fits _) (by simp [level]) rfl B rfl (by rw [in2]; exact c₁) chk chk (k₃ _) (k₃ _)).then ?_
  rintro ⟨e, h⟩ c ⟨l, H, R, rfl, keep, A⟩
  refine (can_oracle _ c).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_oracle _ _).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  rw [hW, hA]
  refine (can_round₂ (j := 4) A one rfl (fits _) (by simp [level]) (show 0 + 1 + 1 + 1 ≤ 4 by decide) R (in2 _ _).symm (fun _ => opn hW hA K (.inl rfl))
    fun _ => opn hW hA K (.inr rfl)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  simp only [in2, e₃, Field.of_self, ungroup_group (show 21 ≤ 3 * 7 by decide), leftInverse_invFun slotsAt_injective (maskedImage z.A z.s z.κ)]
  refine (can_vow A one rfl (fits _) (by simp [level]) rfl B rfl (by rw [in2]; exact c₂) (chk' hW hA) (chk' hW hA) (k₃ _) (k₃ _)).then ?_
  rintro ⟨e, h⟩ c ⟨l, H', R, -, keep', A⟩
  refine .need rfl (.need rfl ((can_end A one rfl R (fun _ y he => fin hW F K y he (funext fun j => by simp [l₂, pick_self])) fun _ y he =>
    fin hW F K y he (funext fun j => by simp [l₂, pick_self])).then ?_))
  rintro _ c ⟨l, B, A⟩
  exact .pure ⟨by rw [dq_eq F.short]; rfl, l, _, B.mono (show 4 + 1 + 1 ≤ 16 by decide), (keep' 2 two_ne_zero).trans (keep 2 two_ne_zero), A⟩
end Block.Active.Bought
