import Nunatak.Engine.Proof.Slips.DealerClaims
/-! # The calls of an ask

The signer's digests and its coins of the dealer's proof take six calls each, so its first part takes twelve. Taking a body
forms the digests and the first part at most twice, once to test the body and once to answer it, which is 36 calls. The
dealer's answer takes twelve. -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem bind_zero {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {m : ℕ}
    (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o m) : (p >>= f).Calls o m := hp.bind_le hf (Nat.zero_add m).le

variable {F : Field₂} {M : EtaMac}
theorem ask_one {β : Type} {x : Call F M} {f : Call.Reply F M x → Ask F M β} {m : ℕ} (hf : ∀ v, (f v).Calls counted m) :
    (ask' x >>= f).Calls counted (m + 1) := (Prog.Calls.call_one x).bind_le hf (Nat.add_comm 1 m).le
theorem ask_mac (k : B32) (x : MacIn F M) : (ask' (.mac k x)).Calls counted 0 := Prog.Calls.call_zero rfl 0
theorem weightsOf_calls (sd : F.E) : (weightsOf (M := M) sd).Calls counted 0 :=
  bind_zero (Prog.Calls.call_zero rfl 0) fun _ => .pure _ _

section Exchange
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
theorem digests_calls : (I.digests P).Calls counted 6 := by
  rcases P with p | p
  · exact .pure _ _
  · exact ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => .pure _ 0
theorem dealerCoins_calls (gs : Fin 6 → B64) : (I.dealerCoins gs).Calls counted 6 := by
  have pt {β : Type} (x : Call F M) (g : Call.Reply F M x → F.E) (f : F.E → Ask F M β) (m : ℕ)
      (hf : ∀ v, (f v).Calls counted m) : ((ask' x >>= fun a => pure (g a)) >>= f).Calls counted (m + 1) :=
    (ask_one (m := 0) fun _ => .pure _ 0).bind_le hf (by omega)
  exact ask_one fun _ => pt _ _ _ _ fun _ => pt _ _ _ _ fun _ => pt _ _ _ _ fun _ => pt _ _ _ _ fun _ => pt _ _ _ _ fun _ =>
    .pure _ 0
theorem firstPart_calls : (I.firstPart P st).Calls counted 12 :=
  (digests_calls I P).bind (b := 6) fun gs => (dealerCoins_calls I gs).bind (b := 0) fun _ => .pure _ 0
theorem myLevel_calls (i : Fin 5) : (I.myLevel P st i).Calls counted 0 := bind_zero (weightsOf_calls _) fun _ => .pure _ 0
theorem otherPasses_calls (lv : List (LevelVals F)) : (I.otherPasses P st lv).Calls counted 0 :=
  bind_zero (weightsOf_calls _) fun _ => .pure _ 0
theorem accepts_calls (b : Body F) : (I.accepts P st b).Calls counted 18 := by
  unfold Inputs.accepts
  refine (digests_calls I P).bind (b := 12) fun gs => (firstPart_calls I P st).bind (b := 0) fun first => ?_
  obtain ⟨first, halves, coin, level, fin⟩ := b
  cases level <;> cases fin <;> dsimp only <;>
    repeat' first
      | exact .pure _ 0
      | exact ask_mac _ _
      | exact .ite (otherPasses_calls _ _ _ _) (.pure _ 0)
      | refine bind_zero ?_ fun _ => ?_
theorem nextBody_calls : (I.nextBody P st).Calls counted 18 := by
  unfold Inputs.nextBody
  refine (digests_calls I P).bind (b := 12) fun gs => Prog.Calls.bind (a := 12) (b := 0)
    (.ite (firstPart_calls I P st).map (.pure _ _)) fun first => bind_zero (.ite (myLevel_calls _ _ _ _).map (.pure _ _))
      fun level => .ite (bind_zero (ask_mac _ _) fun _ => .pure _ 0) (.pure _ 0)
theorem send_calls : (I.send P st).Calls counted 18 := (nextBody_calls I P st).bind (b := 0) fun _ => .pure _ 0
theorem take_calls (b : Body F) : (I.take P st b).Calls counted 36 := by
  unfold Inputs.take
  refine (accepts_calls I P st b).bind (b := 18) fun A => .ite (.ite (.pure _ _) ?_) (.pure _ _)
  exact (send_calls I P _).bind (b := 0) fun _ => .ite (.pure _ 0) (.pure _ 0)
end Exchange
theorem proveFS_calls (pr : List ℕ) (u v l₁ l₂ : ℕ → Adder.Bit) (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) :
    (proveFS (M := M) pr u v l₁ l₂ st₁ pv salt s g0).Calls counted 11 :=
  ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ =>
    ask_one fun _ => ask_one fun _ => ask_one fun _ => ask_one fun _ => .pure _ 0
theorem dealer_calls (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (kA kB : ModPair) :
    (dealer A rq s sA sB kA kB).Calls counted 12 := by
  unfold dealer
  exact ask_one fun _ => (proveFS_calls ..).bind (b := 0) fun _ => bind_zero (weightsOf_calls _) fun _ =>
    bind_zero (weightsOf_calls _) fun _ => bind_zero (ask_mac _ _) fun _ => bind_zero (ask_mac _ _) fun _ => .pure _ 0

/-! ## The engine -/
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} {h : Hook F M W Q R σ} {o : Q → Bool}
/-- The hook makes one marked call for a call that counts, and none else. -/
structure Cheap (h : Hook F M W Q R σ) (o : Q → Bool) : Prop where
  ora : ∀ y s, (h.ora y s).Calls o (countedW y).toNat
  src : ∀ p rq sd s, (h.src p rq sd s).Calls o 0
  sign : ∀ x s, (h.sign x s).Calls o 0
  settle : ∀ seed rq sd z s, (h.settle seed rq sd z s).Calls o 0
namespace Cheap
variable (hc : Cheap h o)
include hc
theorem run {α : Type} {p : Ask F M α} {m : ℕ} (hp : p.Calls counted m) (s : σ) : (h.run p s).Calls o m :=
  (Prog.Calls.serve (k := 1) (fun y s => (hc.ora (.inr y) s).mono (Nat.one_mul _).ge) hp s).mono (Nat.one_mul _).le
theorem fetch (p : Party) (rq : Request) (sd : Sid) (s : σ) : (h.fetch p rq sd s).Calls o 0 := by
  refine bind_zero (hc.src ..) fun x => bind_zero ?_ fun _ => .pure _ 0
  generalize (([], x.2) : List (Sid × Seed F M) × σ) = acc
  induction rq.plan.old generalizing acc with
  | nil => exact .pure _ 0
  | cons y l ih => rw [List.foldlM_cons]; exact bind_zero (bind_zero (hc.src ..) fun _ => .pure _ 0) ih
theorem seedsZ (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) : (h.seedsZ c rq sd z s).Calls o 0 :=
  bind_zero (bind_zero (hc.fetch ..) fun _ => bind_zero (hc.fetch ..) fun _ => bind_zero (hc.fetch ..) fun _ => .pure _ 0)
    fun _ => .pure _ 0
theorem takeBody (z : RState F M) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ) (r : Run F M) (b : Body F)
    (s : σ) : (z.takeBody h A c piece i r b s).Calls o 36 := by
  unfold RState.takeBody
  split
  swap
  · exact .pure _ _
  refine .ite (bind_zero (hc.seedsZ ..) fun ⟨seed, z₁, s₁⟩ => (hc.run (take_calls ..) _).bind (b := 0) ?_) (.pure _ _)
  rintro ⟨⟨_ | out, st⟩, s₂⟩
  · exact .pure _ _
  · exact .ite (.ite (bind_zero (hc.settle ..) fun _ => .pure _ 0) (.pure _ 0)) (.pure _ 0)
theorem step (A : Mat) (c : Corruption) (piece : Party → ModPair) (x : FAsk F M W) (z : RState F M) (s : σ) :
    (engine h A c piece x (z, s)).Calls o (x.isChain.toNat + 36 * x.isRead.toNat + x.isName.toNat) := by
  rcases x with y | x
  · simp only [engine]
    refine (hc.ora y s).bind_le (b := 0) (fun _ => .pure _ 0) ?_
    rcases y with y | y
    · exact Nat.zero_le _
    · cases y <;> simp [countedW, counted, FAsk.isChain, FAsk.isRead, FAsk.isName]
  cases x with
  | start plan => simp only [engine]; exact .ite (.sample_bind fun _ => .pure _ _) (.pure _ _)
  | join plan n₁ =>
    simp only [engine]
    exact .ite (.sample_bind fun _ => (hc.ora ..).bind_le (b := 0) (fun _ => bind_zero (hc.seedsZ ..) fun _ => .pure _ 0)
      (show 1 + 0 ≤ 0 + 36 * 1 + 1 by decide)) (.pure _ _)
  | adopt i n₂ =>
    simp only [engine]
    split
    · exact .ite ((hc.ora ..).bind_le (b := 0) (fun _ => bind_zero (hc.seedsZ ..) fun _ => .pure _ 0)
        (show 1 + 0 ≤ 0 + 36 * 1 + 1 by decide)) (.pure _ _)
    · exact .pure _ _
  | deal rq t₁ t₂ =>
    simp only [engine]
    exact .ite ((hc.ora ..).bind_le (b := 12) (fun _ => bind_zero (hc.seedsZ ..) fun _ =>
      .ite ((hc.run (dealer_calls ..) _).bind (b := 0) fun _ => .pure _ 0) (.pure _ _))
      (show 1 + 12 ≤ 0 + 36 * 1 + 1 by decide)) (.pure _ _)
  | part i x mac =>
    simp only [engine]
    split
    swap
    · exact .pure _ _
    split
    swap
    · exact .pure _ _
    refine .ite (bind_zero (hc.seedsZ ..) fun _ => bind_zero (hc.run (ask_mac ..) _) fun _ => .ite ?_ (.pure _ _)) (.pure _ _)
    exact (hc.run (digests_calls ..) _).bind_le (b := 18)
      (fun _ => .ite ((hc.run (send_calls ..) _).bind (b := 0) fun _ => .pure _ 0) (.pure _ _))
      (show 6 + 18 ≤ 0 + 36 * 1 + 0 by decide)
  | body i b =>
    simp only [engine]
    split
    swap
    · exact .pure _ _
    split
    · exact .ite (hc.takeBody ..) (.pure _ _)
    · exact .pure _ _
  | relay i =>
    simp only [engine]
    split
    swap
    · exact .pure _ _
    split
    swap
    · exact .pure _ _
    refine .ite (.pure _ _) ?_
    split
    swap
    · exact .pure _ _
    split
    · exact .ite (hc.takeBody ..) (.pure _ _)
    · exact .pure _ _
  | sign x => cases x <;> simp only [engine] <;> first | exact .pure _ _ | exact (hc.sign ..).map
  | spoil i =>
    simp only [engine]
    split
    · exact .ite (.pure _ _) (.pure _ _)
    · exact .pure _ _
  | view i => simp only [engine]; exact .pure _ _
  | onlineKey i =>
    simp only [engine]
    split
    swap
    · exact .pure _ _
    split
    · exact bind_zero (hc.seedsZ ..) fun _ => .pure _ _
    · exact .pure _ _
end Cheap

theorem askCalls : AskCalls := by
  intro _ W F M c Fpr a s piece keys x ⟨z, st⟩
  refine Cheap.step ⟨fun y st => (Prog.Calls.call y).map, fun p rq sd st => ?_, fun x st => ?_, fun _ _ _ _ _ => .pure _ 0⟩
    a.2 c piece x z st
  · refine .ite ?_ (.pure _ 0)
    dsimp only
    split <;> refine bind_zero (by first | exact .pure _ 0 | exact (Prog.Calls.sample _ 0).map) fun _ => ?_ <;>
      cases rq <;> exact .pure _ 0
  · exact (Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun y => .call_zero rfl _) (.none _ 0)).map
end Nunatak.Engine.Slips.Dealer
