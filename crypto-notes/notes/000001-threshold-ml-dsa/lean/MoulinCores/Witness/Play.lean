import MoulinCores.Witness.Oracle
import MoulinCores.Witness.Rates
import MoulinCores.Statement.Honest
import MoulinCores.Proof.Hash.Ruled
import Common.Tools.Verify

/-! # The game can be played and won

A forger with no bound on its work finds a short key for `t` and signs the empty message with the nonce zero. It may first run any other
adversary that has this message approved nowhere, such as the honest coordinator on another message. It wins exactly as often as the key
passes its test. So the theorem is no statement about a game that cannot be won. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Function Classical Hash
open scoped ENNReal
variable {p : Profile} {α β : Type}

/-- Under each hash, a short key signs each message with the nonce zero and no hint. -/
theorem zero_valid (H : Bytes → Out) (key : Key) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (msg : Bytes) :
    let ct := commitment H key.pub.pk msg 0
    Valid H key.pub.pk msg ⟨ct, modq (scale (sampleInBall (H ct)) key.2.1), fun _ => false⟩ := by
  intro ct
  set c := sampleInBall (H ct) with hc
  have gap := gap_of_response key.1.2 c 0 key.2
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add] at gap
  have z : image key.1.2 0 = 0 := by simp [image, modq_zero, app_zero]
  have near : size (centred (key.1.2.app (modq (scale c key.2.1)) - scale c (scaleUp (high (image key.1.2 key.2))))) ≤ 196 + 200704 := by
    rw [z, zero_sub, neg_eq_iff_eq_neg] at gap
    rw [gap, size_neg]
    exact (size_sub _ _).trans (add_le_add ((size_centred_modq _).trans (size_scale_challenge_int _ h2)) (size_challenge_low _ _))
  have low0 : size (lowBits 0) = 0 := by
    refine Nat.le_zero.1 (size_le_iff.2 fun i => ?_)
    show (decompose 0).2.natAbs ≤ 0
    decide +kernel
  have high0 : highBits 0 = 0 := funext fun i => by
    show useHint false 0 = 0
    decide +kernel
  have w : w1At key.pub.pk ⟨ct, modq (scale c key.2.1), fun _ => false⟩ (H ct) = 0 := by
    have := highBits_stable (w := 0) (s := key.1.2.app (modq (scale c key.2.1)) - scale c (scaleUp (high (image key.1.2 key.2)))) (by omega)
    rw [zero_add, high0] at this
    rw [w1At_eq]; rewrite [highBits_fun] at this; exact this
  have s : size (centred (modq (scale c key.2.1))) ≤ 196 := (size_centred_modq _).trans (size_scale_challenge_int _ h1)
  simp only [Valid, accepts, verify_fixed, pure_bind, w]
  exact congrArg pure (eq_true ⟨⟨by omega, rfl⟩, by simp [weight]⟩)

/-- A short key with the image `t`, found by search. -/
def found (k : Public) : Pair := epsilon fun s => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image k.1.2 s = k.2
/-- Signs the empty message with this key. -/
def steal {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : Public) : Prog Q R (Bytes × Sig) := do
  let (ct, c) ← challengeOf hash (← digest hash k.pk []) 0
  pure ([], ⟨ct, modq (scale c (found k).1), fun _ => false⟩)
/-- The forger. It runs `A`, asks for the key and signs. -/
def thief (A : Adversary p α) : Adversary p (Bytes × Sig) := do
  let _ ← A
  match ← call (R := Two (fun _ => Out) Call.Reply) (.inr .key) with
  | some k => steal (fun x => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)
/-- The call has no signer approve the empty message. -/
def Spares (x : Bytes ⊕ Call p) : Prop := ∀ n i j, x ≠ .inr (.act n (.top i j []))

theorem leaves_bind {Q : Type} {R : Q → Type} {P : β → Prop} (c : Prog Q R α) (f : α → Prog Q R β) :
    Leaves P (c >>= f) ↔ Leaves (fun a => Leaves P (f a)) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem leaves_vault {x : Ask p} {P : x.Reply → Prop} : Leaves P (vault x) ↔ ∀ r, P r := Iff.rfl
theorem leaves_hash {x : Bytes} {P : Out → Prop} : Leaves P (hash (p := p) x) ↔ ∀ r, P r := Iff.rfl
theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (c : Prog Q R α) :
    Leaves P (f <$> c) ↔ Leaves (fun a => P (f a)) c := leaves_bind c _
theorem leaves_pure {Q : Type} {R : Q → Type} {P : α → Prop} (a : α) : Leaves P (pure a : Prog Q R α) ↔ P a := Iff.rfl

theorem leaves_ret {Q : Type} {R : Q → Type} {P : α → Prop} (a : α) : Leaves P (.ret a : Prog Q R α) ↔ P a := Iff.rfl

/-- The later book has the same key, and the empty message is not signed. -/
structure Kept (B B' : Book p) : Prop where (key : B'.key = B.key) (keyed : B'.keyed = B.keyed) (signed : [] ∉ B'.signed)
/-- An act keeps the key, and signs no message but that of its own call of Top. -/
theorem act_keeps (C : Finset p.Party) (N : Counts) (B : Book p) (pk : PK) (n : ℕ) (r : Request p) (x : Act p)
    (hx : ∀ i j, x ≠ .top i j []) (h : [] ∉ B.signed) : Leaves (fun o => Kept B o.2) (B.act C N pk n r x) := by
  cases x <;> simp only [Book.act] <;> repeat' first
    | simp only [leaves_map, leaves_bind, leaves_pure, leaves_ret, leaves_vault, leaves_hash, challengeOf, digest]
    | split
    | exact Kept.mk rfl rfl h
    | intro _
  exact ⟨rfl, rfl, fun e => (List.mem_cons.1 e).elim (fun e => hx _ _ (by rw [← e])) h⟩

variable (C : Finset p.Party) (N : Counts) {key : Key} (H : Bytes → Out)
/-- The hash as a fixed function, and the vault under the key. -/
abbrev world (key : Key) : (x : Bytes ⊕ Ask p) → Vault p × Unit → PMF (Two (fun _ => Out) Ask.Reply x × Vault p × Unit) :=
  under (fun x (_ : Unit) => PMF.pure (H x, ())) (keeper key)
/-- The empty message is not signed, and a key that was asked for is stored. -/
def Open (key : Key) (B : Book p) : Prop := [] ∉ B.signed ∧ (B.keyed → B.key = some key.pub)

theorem key_reply (hk : KeyTest key.2.1) (t) : ∀ r ∈ (world (p := p) H key (.inr .key) t).support, r.1 = some key.pub := by
  intro r hr
  simp only [world, under, keeper, Vault.answer, if_pos hk, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  rw [(PMF.mem_support_pure_iff _ _).1 (mem_lawWith_sample.1 hy).1]
theorem key_step (hk : KeyTest key.2.1) {B : Book p} (h : Open key B) (t) :
    ∀ r ∈ (lawWith (world H key) (Book.step C N .key B) t).support, r.1.1 = some key.pub ∧ r.1.2.key = some key.pub ∧ Open key r.1.2 := by
  intro r hr
  simp only [Book.step] at hr
  split_ifs at hr with k
  · rw [mem_lawWith_pure.1 hr]; exact ⟨h.2 k, h.2 k, h⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [vault, lawWith_call] at hy
    have := key_reply H hk t y hy
    exact ⟨this, this, h.1, fun _ => this⟩
theorem step_open (hk : KeyTest key.2.1) (x : Call p) (hx : Spares (.inr x)) {B : Book p} (h : Open key B) (t) :
    ∀ r ∈ (lawWith (world H key) (Book.step C N x B) t).support, Open key r.1.2 := by
  intro r hr
  cases x with
  | key => exact (key_step C N H hk h t r hr).2.2
  | propose q => rw [mem_lawWith_pure.1 hr]; exact h
  | act n y =>
    simp only [Book.step] at hr
    split at hr
    · obtain ⟨a, b, c⟩ := lawWith_leaves (act_keeps C N B _ n _ y (fun i j e => hx n i j (by rw [e])) h.1) t r hr
      exact ⟨c, fun k => a ▸ h.2 (b ▸ k)⟩
    · rw [mem_lawWith_pure.1 hr]; exact h
  | drop j y => rw [mem_lawWith_pure.1 hr]; dsimp only; split <;> exact h
  | restart j => rw [mem_lawWith_pure.1 hr]; exact h

/-- The host of `around`. -/
abbrev signers : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C N x B
theorem around_eq (A : Adversary p α) : around C N A = A.serve (signers C N) {} := by
  unfold around; congr
theorem run_open (hk : KeyTest key.2.1) (A : Adversary p α) (hA : Only Spares A) {B : Book p} (h : Open key B) (t) :
    ∀ r ∈ (lawWith (world H key) (A.serve (signers C N) B) t).support, Open key r.1.2 := by
  induction A generalizing B t with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hA b hb) h t r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    refine ih _ (hA.2 _) ?_ _ r hr
    rcases x with x | x
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy; exact h
    · exact step_open C N H hk x hA.1 h t y hy

theorem hash_world (x : Bytes) (t) : lawWith (world (p := p) H key) (hash x) t = pure (H x, t) := by
  simp [hash, lawWith_call, world, under, keeper, lawWith_map, PMF.pure_map]; rfl
theorem steal_world (k : Public) (B : Book p) (t) :
    lawWith (world H key) ((steal (fun x => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)) k).serve (signers C N) B) t =
      pure ((([], ⟨commitment H k.pk [] 0, modq (scale (sampleInBall (H (commitment H k.pk [] 0))) (found k).1), fun _ => false⟩), B), t) := by
  simp only [steal, challengeOf, digest, bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, lawWith_seq, hash_world,
    lawWith_pure]
  simp only [pure, PMF.pure_bind]
  rfl

theorem thief_wins (hk : KeyTest key.2.1) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (A : Adversary p α) (hA : Only Spares A) :
    ∀ a ∈ (fixed H (beside N C (thief A) key.pub.pk (Vault.answer key) {})).support, a := by
  intro a ha
  rw [beside_host, Threshold.Witness.mem_support_fixed_bind] at ha
  obtain ⟨r, hr, ha⟩ := ha
  replace hr := (PMF.mem_support_map_iff (fun a => (a, ())) _ _).2 ⟨r, hr, rfl⟩
  rw [← Threshold.Witness.lawWith_fixed, lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨r', hr, e⟩ := hr
  obtain rfl := (Prod.mk.inj e).1
  rw [← keeper_eq, around_eq, thief, serve_seq] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have o := run_open C N H hk A hA ⟨List.not_mem_nil, False.elim⟩ _ y hy
  rw [serve_seq, serve_call] at hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨e1, e2, o'⟩ := key_step C N H hk o _ z hz
  rw [e1] at hr
  erw [steal_world] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, h1, h2, rfl⟩
  have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
  have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
  simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
  rw [Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  refine ⟨?_, by simp [e2], o'.1⟩
  have hb := (PMF.mem_support_pure_iff _ _).1 hb
  rw [hb]
  exact of_eq_true (Prog.ret.inj v)

/-- **The game can be won.** Under each profile, corrupt set and count, the forger with no bound on its work wins exactly as often as a stock key
passes the key test, which is at least 0.6. It may first run any adversary that has the empty message approved nowhere. -/
theorem winnable (C : Finset p.Party) (N : Counts) (A : Adversary p α) (hA : Only Spares A) :
    Pr (game C N (thief A)) = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal ∧ 0.6 ≤ Pr (game C N (thief A)) := by
  have e : Pr (game C N (thief A)) = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal := by
    rw [game_eq, pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2.1)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      by_cases hk : KeyTest key.2.1
      · rw [pr_one fun H => thief_wins C N H hk (Stock.key_short s).1 (Stock.key_short s).2 A hA, ind_pos hk, ENNReal.ofReal_one]
      · rw [fails_never_wins N C _ hk, ind_neg hk, ENNReal.ofReal_zero]
  refine ⟨e, e ▸ ?_⟩
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass
  rw [← mean_ind]; exact mean_ind_ne_top _ _

section Only
variable {Q : Type} {R : Q → Type} {P : Q → Prop}
theorem only_bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Only P c) (hf : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_pure (a : α) : Only P (pure a : Prog Q R α) := trivial
theorem only_map {c : Prog Q R α} (f : α → β) (h : Only P c) : Only P (f <$> c) := only_bind h fun _ => trivial
theorem only_call {x : Q} (h : P x) : Only P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem only_forM {f : α → Prog Q R Unit} (h : ∀ a, Only P (f a)) (l : List α) : Only P (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact only_bind (h a) fun _ => ih
theorem only_mapM {f : α → Prog Q R β} (h : ∀ a, Only P (f a)) (l : List α) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact only_bind (h a) fun _ => only_bind ih fun _ => trivial
end Only

/-- The honest coordinator has no message approved but its own. -/
theorem coordinate_spares (v : Choices p) {msg : Bytes} (h : msg ≠ []) : Only Spares (coordinate v msg) := by
  simp only [coordinate, challengeOf, digest, accepts, verify, recompute]
  repeat' first
    | exact only_pure _
    | exact only_call fun _ _ _ e => by cases e <;> exact h rfl
    | refine only_bind ?_ fun _ => ?_
    | refine only_map _ ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
    | split

/-- **The game can be won after an honest run.** The forger first has the honest coordinator run one attempt on another message. -/
theorem winnable_after (C : Finset p.Party) (N : Counts) (v : Choices p) {msg : Bytes} (h : msg ≠ []) :
    0.6 ≤ Pr (game C N (thief (coordinate v msg))) := (winnable C N _ (coordinate_spares v h)).2

end MoulinCores.Witness
