import Refine.Seed.Statement.SessionTop

/-! # SessionTop: Costs

The calls of the wrapper and of the reduction, for any marking of calls. -/

namespace Refine.Seed.SessionTop.Proof

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session.Real (KCall In askKem)

/-! ## Counting calls -/

section Count
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

theorem calls_mono {p : Prog Q R α} {m n : ℕ} (hp : p.Calls o m) (e : m ≤ n) : p.Calls o n := by
  induction p generalizing m n with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (hp b) e
  | ask _ _ ih => exact ⟨hp.1.trans e, fun r => ih r (hp.2 r) (by omega)⟩

theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (hp : p.Calls o m) (hf : ∀ a, (f a).Calls o n) :
    (p >>= f).Calls o (m + n) := by
  induction p generalizing m with
  | ret a => exact calls_mono (hf a) (by omega)
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact ⟨hp.1.trans (by omega), fun r => calls_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩

theorem calls_pure (a : α) (n : ℕ) : (pure a : Prog Q R α).Calls o n := trivial

theorem calls_call (x : Q) {n : ℕ} (h : (o x).toNat ≤ n) : (call (R := R) x).Calls o n := ⟨h, fun _ => trivial⟩

theorem calls_map {p : Prog Q R α} (f : α → β) {n : ℕ} (hp : p.Calls o n) : (f <$> p).Calls o n :=
  calls_bind (f := fun a => pure (f a)) (n := 0) hp fun _ => trivial

/-- A host that makes a calls for each call marked o₁ and b more for each marked o₂, on calls that o₃ leaves out. -/
theorem calls_serve {o₁ o₂ o₃ : Q → Bool} {o' : Q' → Bool} {a b : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, o₃ x = false → (h x s).Calls o' (a * (o₁ x).toNat + b * (o₂ x).toNat)) {p : Prog Q R α} {q c : ℕ}
    (h₁ : p.Calls o₁ q) (h₂ : p.Calls o₂ c) (h₃ : p.Calls o₃ 0) (s : σ) : (p.serve h s).Calls o' (a * q + b * c) := by
  induction p generalizing q c s with
  | ret => trivial
  | draw _ _ ih => exact fun x => ih x (h₁ x) (h₂ x) (h₃ x) s
  | ask x k ih =>
    have e : o₃ x = false := by have := h₃.1; cases hx : o₃ x <;> simp_all
    refine calls_mono (calls_bind (hh x s e) fun r =>
      ih r.1 (h₁.2 r.1) (h₂.2 r.1) (calls_mono (h₃.2 r.1) (Nat.sub_le ..)) r.2) ?_
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    simp only [Nat.add_sub_cancel_left, Nat.mul_add]
    omega

theorem calls_none (p : Prog Q R α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨le_rfl, ih⟩

theorem length_flatMap_le {l : List α} {f : α → List β} {n : ℕ} (h : ∀ a, (f a).length ≤ n) :
    (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; have := h a; omega
end Count

/-! ## The wrapper -/

variable {Pr α : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr}

theorem present_le {β : Type} (x : F → Option β) : (present (parties st) x).length ≤ st.n.val :=
  (List.length_filterMap_le ..).trans (by simp [parties])

/-- How much the marking o counts each kind of call that the wrapper makes on its own: digests, streams, weights, key
seeds, rounds, public keys and roots. -/
structure Marks (o : KCall (frame st G) Dig → Bool) (h s w k r p f : ℕ) : Prop where
  hash : ∀ i, (o (.game (.hash i))).toNat ≤ h
  stream : ∀ a i j κ, (o (.game (.hashStream a i j κ))).toNat ≤ s
  weigh : ∀ a i d, (o (.game (.hashWeigh a i d))).toNat ≤ w
  seed : ∀ a, (o (.keySeed a)).toNat ≤ k
  round : ∀ π x, (o (.game (.round π x))).toNat ≤ r
  key : ∀ a, (o (.publicKey a)).toNat ≤ p
  fix : ∀ t, (o (.game (.fix t))).toNat ≤ f

variable {o : KCall (frame st G) Dig → Bool} {h s w k r p f : ℕ} (M : Marks o h s w k r p f)
include M

theorem hashes_calls (l : List (In (frame st G) Dig)) (z : Z st G) {n : ℕ} (e : l.length ≤ n) :
    (hashes l z).Calls o (n * h) := by
  induction l generalizing z n with
  | nil => trivial
  | cons i l ih =>
    obtain _ | n := n
    · cases e
    exact calls_mono (calls_bind (calls_call _ (M.hash i)) fun _ => ih _ (Nat.le_of_succ_le_succ e))
      (by rw [Nat.succ_mul]; omega)

theorem streams_calls (l : List (Dig × F × F × Key)) (z : Z st G) {n : ℕ} (e : l.length ≤ n) :
    (streams l z).Calls o (n * s) := by
  induction l generalizing z n with
  | nil => trivial
  | cons i l ih =>
    obtain _ | n := n
    · cases e
    exact calls_mono (calls_bind (calls_call _ (M.stream ..)) fun _ => ih _ (Nat.le_of_succ_le_succ e))
      (by rw [Nat.succ_mul]; omega)

theorem weighs_calls (l : List (Dig × F × (F → Option Dig))) (z : Z st G) {n : ℕ} (e : l.length ≤ n) :
    (weighs l z).Calls o (n * w) := by
  induction l generalizing z n with
  | nil => trivial
  | cons i l ih =>
    obtain _ | n := n
    · cases e
    exact calls_mono (calls_bind (calls_call _ (M.weigh ..)) fun _ => ih _ (Nat.le_of_succ_le_succ e))
      (by rw [Nat.succ_mul]; omega)

theorem follow_calls (z : Z st G) m (π : Pr) ek c i : (follow z m π ek c i).Calls o
    ((st.n.val + st.n.val * st.n.val) * h + (st.n.val * st.n.val * s + st.n.val * w)) := by
  unfold follow
  extract_lets held again
  have h1 : held.length ≤ st.n.val := by
    unfold held; split
    · exact present_le _
    · exact Nat.zero_le _
  have h2 : again.length ≤ st.n.val * st.n.val := by
    refine (length_flatMap_le (n := st.n.val) fun d => ?_).trans (Nat.mul_le_mul_right _ h1)
    split
    · exact (List.length_filterMap_le ..).trans (present_le _)
    · exact Nat.zero_le _
  refine calls_bind (hashes_calls M _ _ (by simp only [List.length_append, List.length_map]; omega)) fun z => ?_
  refine calls_bind (streams_calls M _ _ (by simpa using h2)) fun z => ?_
  exact calls_bind (n := 0) (weighs_calls M _ _ (by simpa using h1)) fun z => trivial

omit M in
theorem partsOf_le (vk : Pr ⊕ Party → Vk) (z : Z st G) (T : Posts) m (π : Pr) y :
    (partsOf vk z T m π y).length ≤ st.n.val := by
  unfold partsOf partsBytes
  split <;> simp [parties]

/-- What a round costs under the marking, on a delivery of at most D entries. -/
def roundCost (N D h s w k r p : ℕ) : ℕ := k + (5 + 2 * D + 2 * N + N * N) * h + r + p + N * N * s + N * w

theorem round_calls (T : Posts) (sd : Pr ⊕ Party → Key) (π : Pr) (b : Slice U8) (σ : Shadow st G) {D : ℕ}
    (hD : ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length ≤ D) :
    (host T sd (.round π b) σ).Calls o (roundCost st.n.val D h s w k r p) := by
  unfold host
  extract_lets vk b' m c
  refine calls_mono (calls_bind (n := 4 * h + (D * 2 * h + (r + (p + ((st.n.val + st.n.val * st.n.val) * h +
    (st.n.val * st.n.val * s + st.n.val * w) + (st.n.val * h + (1 * h + 0))))))) (calls_call _ (M.seed _)) fun read => ?_)
    (by unfold roundCost; ring_nf; omega)
  split
  · trivial
  split
  · trivial
  refine calls_bind (hashes_calls M _ _ (by simp)) fun z => ?_
  refine calls_bind (hashes_calls M _ _ ((length_flatMap_le (n := 2) fun e => ?_).trans
    (Nat.mul_le_mul_right _ hD))) fun z => ?_
  · rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ (Option.length_toList_le ..)
  split
  · trivial
  extract_lets i
  refine calls_bind (calls_call _ (M.round ..)) fun y => ?_
  split
  · trivial
  refine calls_bind (calls_call _ (M.key _)) fun ek => ?_
  refine calls_bind (follow_calls M ..) fun x => ?_
  obtain ⟨z, m⟩ := x
  dsimp only
  refine calls_bind (hashes_calls M _ _ (by rw [List.length_map]; exact partsOf_le ..)) fun z => ?_
  exact calls_bind (hashes_calls M _ _ (Option.length_toList_le ..)) fun z => trivial

/-- The wrapper's calls under the marking o, from n calls of the adversary under o₁ at a each, and c rounds at b more. -/
theorem wrap_calls {𝒜 : Adversary st G α} {q c D n a b : ℕ} {o₁ : CCall st G → Bool} (hc : Counted 𝒜 q c D)
    (hn : 𝒜.Calls o₁ n) (kem : ∀ x, ¬ x.Bare → (o x).toNat ≤ a * (o₁ (.kem x)).toNat)
    (round : ∀ π x, roundCost st.n.val D h s w k r p ≤ a * (o₁ (.round π x)).toNat + b)
    (fix : ∀ t x, h + f ≤ a * (o₁ (.fix t x)).toNat) (seed : ∀ x, k ≤ a * (o₁ (.signSeed x)).toNat) :
    (wrap 𝒜).Calls o (a * n + b * c) := by
  unfold wrap
  refine calls_mono (calls_bind (m := 0) (fun _ => trivial) fun d => calls_bind (n := 0)
    (calls_serve (a := a) (b := b) (fun x σ e => ?_) hn hc.2.1 hc.2.2 _) fun _ => trivial) (by omega)
  cases x with
  | kem x =>
    by_cases hx : x.Bare
    · rw [host, if_pos hx]; trivial
    · rw [host, if_neg hx]; exact calls_map _ (calls_call _ ((kem x hx).trans (Nat.le_add_right ..)))
  | round π x =>
    exact calls_mono (round_calls M _ _ _ _ _ (by simpa using e)) (by simpa using round π x)
  | fix t x =>
    unfold host
    refine calls_mono (calls_bind (n := f) (calls_call _ (M.hash _)) fun δ => ?_) ((fix t x).trans (Nat.le_add_right ..))
    split
    · exact calls_map _ (calls_call _ (M.fix _))
    · trivial
  | signSeed x => exact calls_map _ (calls_call _ (((M.seed _).trans (seed x)).trans (Nat.le_add_right ..)))
  | post | verifyKey | sign | signPost => trivial

omit M

section Marked
variable {𝒜 : Adversary st G α} {q c D n : ℕ} (hc : Counted 𝒜 q c D)
include hc

theorem wrap_all : (wrap 𝒜).Calls (fun _ => true) (calls st.n.val q c D) :=
  wrap_calls (h := 1) (s := 1) (w := 1) (k := 1) (r := 1) (p := 1) (f := 1) (by constructor <;> intros <;> rfl) hc hc.1
    (fun _ _ => by simp) (fun _ _ => by unfold roundCost; simp only [Bool.toNat_true]; nlinarith) (fun _ _ => le_rfl)
    fun _ => by simp

/-- The wrapper asks for one round of the game for each round of the adversary. -/
theorem wrap_rounds : (wrap 𝒜).Calls (· matches .game (.round ..)) c := by
  have := wrap_calls (o := (· matches .game (.round ..))) (h := 0) (s := 0) (w := 0) (k := 0) (r := 1) (p := 0) (f := 0)
    (a := 0) (b := 1) (by constructor <;> intros <;> rfl) hc (calls_none 𝒜) (fun x hx => ?_)
    (fun _ _ => by simp [roundCost]) (fun _ _ => le_rfl) fun _ => le_rfl
  · simpa using this
  · rcases x with x | _ | _ | _ | _
    · cases x <;> first | rfl | exact absurd trivial hx
    all_goals rfl

/-- It asks for the adversary's weights, and for N more in each round. -/
theorem wrap_weighs (hn : 𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) n) :
    (wrap 𝒜).Calls (· matches .game (.hashWeigh ..)) (n + st.n.val * c) := by
  have := wrap_calls (o := (· matches .game (.hashWeigh ..))) (h := 0) (s := 0) (w := 1) (k := 0) (r := 0) (p := 0)
    (f := 0) (a := 1) (b := st.n.val) (by constructor <;> intros <;> rfl) hc hn (fun x _ => ?_)
    (fun _ _ => by simp [roundCost]) (fun _ _ => Nat.zero_le _) fun _ => Nat.zero_le _
  · simpa using this
  · rcases x with x | _ | _ | _ | _
    · cases x <;> rfl
    all_goals rfl

/-- It asks for no pads and no seeds of its own. -/
theorem wrap_pads (hn : 𝒜.Calls (· matches .kem (.game (.hashPad ..))) n) :
    (wrap 𝒜).Calls (· matches .game (.hashPad ..)) n := by
  have := wrap_calls (o := (· matches .game (.hashPad ..))) (h := 0) (s := 0) (w := 0) (k := 0) (r := 0) (p := 0)
    (f := 0) (a := 1) (b := 0) (by constructor <;> intros <;> rfl) hc hn (fun x _ => ?_)
    (fun _ _ => by simp [roundCost]) (fun _ _ => Nat.zero_le _) fun _ => Nat.zero_le _
  · simpa using this
  · rcases x with x | _ | _ | _ | _
    · cases x <;> rfl
    all_goals rfl

theorem wrap_seeds (hn : 𝒜.Calls (· matches .kem (.game (.hashSeed ..))) n) :
    (wrap 𝒜).Calls (· matches .game (.hashSeed ..)) n := by
  have := wrap_calls (o := (· matches .game (.hashSeed ..))) (h := 0) (s := 0) (w := 0) (k := 0) (r := 0) (p := 0)
    (f := 0) (a := 1) (b := 0) (by constructor <;> intros <;> rfl) hc hn (fun x _ => ?_)
    (fun _ _ => by simp [roundCost]) (fun _ _ => Nat.zero_le _) fun _ => Nat.zero_le _
  · simpa using this
  · rcases x with x | _ | _ | _ | _
    · cases x <;> rfl
    all_goals rfl
end Marked

/-! ## The reduction -/

theorem forger_calls (real : Bool) (a : Pr ⊕ Party) (y : CDraws st G) (key : Vk) (x : CCall st G) s :
    (forger real a y key x s).Calls (fun _ => true) 1 := by
  unfold forger
  extract_lets
  split
  · trivial
  split
  · trivial
  split
  · trivial
  exact calls_map _ (calls_call _ le_rfl)

theorem toEuf_calls {𝒜 : Adversary st G α} {q : ℕ} (hq : 𝒜.Calls (fun _ => true) q) (real : Bool) (a : Pr ⊕ Party) :
    (toEuf real a 𝒜).Calls (fun _ => true) (q + 1) := by
  unfold toEuf
  refine calls_mono (calls_bind (m := 1) (calls_call _ le_rfl) fun key => calls_bind (m := 0) (fun _ => trivial) fun y =>
    calls_bind (n := 0) (calls_serve (a := 1) (b := 0) (fun x s _ => forger_calls real a y key x s) hq (calls_none 𝒜)
      (calls_none 𝒜) _) fun _ => trivial) (by omega)

theorem costs : Costs := fun _ _ _ _ _ _ _ _ _ _ hc => ⟨wrap_all hc, toEuf_calls hc.1⟩

end Refine.Seed.SessionTop.Proof
