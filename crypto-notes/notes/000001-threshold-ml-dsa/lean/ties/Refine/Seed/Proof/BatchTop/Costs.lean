import Refine.Seed.Statement.BatchTop
import Refine.Seed.Proof.SessionTop.Costs

/-! # BatchTop: the calls of the wrapper and of the reduction -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop.Proof (calls_mono calls_bind calls_call calls_map calls_serve calls_none
  length_flatMap_le present_le)
open _root_.Refine.Seed.SessionTop (Posts Vk)
open _root_.Refine.Seed.Session (parties present)
open _root_.Seed.Phase.Real (DCall In)

namespace Costs

section Lists
variable {β γ : Type} {o : β → Bool}

theorem count_le {l : List β} {n k : ℕ} (h : ∀ a ∈ l, (o a).toNat ≤ k) (e : l.length ≤ n) : l.countP o ≤ n * k := by
  induction l generalizing n with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain _ | n := n
    · cases e
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (Nat.le_of_succ_le_succ e)
    have h2 := h a List.mem_cons_self
    rw [List.countP_cons, Nat.succ_mul]
    refine Nat.add_le_add h1 (le_trans ?_ h2)
    cases o a <;> simp

theorem count_cons {a : β} {l : List β} {m n : ℕ} (h : (o a).toNat ≤ m) (e : l.countP o ≤ n) :
    (a :: l).countP o ≤ m + n := by
  rw [List.countP_cons]
  cases x : o a <;> simp_all <;> omega

theorem count_append {l l' : List β} {m n : ℕ} (h : l.countP o ≤ m) (e : l'.countP o ≤ n) :
    (l ++ l').countP o ≤ m + n := by rw [List.countP_append]; omega

theorem count_flatMap {l : List γ} {f : γ → List β} {m n : ℕ} (h : ∀ a, (f a).countP o ≤ n) (e : l.length ≤ m) :
    (l.flatMap f).countP o ≤ m * n := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain _ | m := m
    · cases e
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm]
    exact count_append (h a) (ih (Nat.le_of_succ_le_succ e))

theorem count_getD {x : Option γ} {f : γ → List β} {n : ℕ} (h : ∀ a, (f a).countP o ≤ n) :
    ((x.map f).getD []).countP o ≤ n := by
  cases x
  · exact Nat.zero_le _
  · exact h _
end Lists

variable {α : Type} {st : setup.Setup} {G : Given st}

theorem parties_le : (parties st).length ≤ st.n.val := by simp [parties]

/-- How much the marking o counts each kind of call that the wrapper makes on its own: digests, seeds, streams, weights,
rounds and roots. -/
structure Marks (o : DCall (frame G).toCore Dig → Bool) (h p s w r f : ℕ) : Prop where
  hash : ∀ i, (o (.hash i)).toNat ≤ h
  peek : ∀ a, (o (.peek a)).toNat ≤ p
  stream : ∀ a κ i j c, (o (.hashStream a κ i j c)).toNat ≤ s
  weigh : ∀ a κ i d, (o (.hashWeigh a κ i d)).toNat ≤ w
  round : ∀ j x, (o (.act (.round j x))).toNat ≤ r
  fix : ∀ t, (o (.act (.fix t))).toNat ≤ f

variable {o : DCall (frame G).toCore Dig → Bool} {h p s w r f : ℕ}

theorem learn_calls (l : List (DCall (frame G).toCore Dig)) (y : Y G) {n : ℕ} (e : l.countP o ≤ n) :
    (learn l y).Calls o n := by
  induction l generalizing y n with
  | nil => trivial
  | cons c l ih =>
    refine calls_mono (calls_bind (m := (o c).toNat) (calls_call _ le_rfl) fun _ => ih _ le_rfl) (le_trans ?_ e)
    rw [List.countP_cons]
    cases o c <;> simp <;> omega

theorem settle_calls {wants : Y G → List (DCall (frame G).toCore Dig)} {n : ℕ} (e : ∀ y, (wants y).countP o ≤ n)
    (k : ℕ) (y : Y G) : (settle wants k y).Calls o (k * n) := by
  induction k generalizing y with
  | zero => trivial
  | succ k ih =>
    exact calls_mono (calls_bind (learn_calls _ _ (e y)) fun _ => ih _) (by rw [Nat.succ_mul]; omega)

variable (M : Marks o h p s w r f)
include M

theorem hashes_count {l : List (In (frame G).toCore Dig)} {n : ℕ} (e : l.length ≤ n) :
    (l.map DCall.hash).countP o ≤ n * h :=
  count_le (fun _ x => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 x; exact M.hash i) (by rwa [List.length_map])

/-- What one pass over the wanted calls costs under the marking, on a delivery of at most D entries. -/
def passCost (N D h p s w : ℕ) : ℕ :=
  (10 + D * 2 + N + N) * h + (h + N * (p + (p + 0) + (h + (w + (w + 0))) + N * (p + (h + (h + 0)) + 2 * (s + s))))

theorem wants_count (T : Posts) (Nm : Names st) (vk : Holder → Vk) known m t j b (y : Y G) {D : ℕ}
    (hD : ((Log.entriesFrom b 0).getD []).length ≤ D) :
    (wants T Nm vk known m t j b y).countP o ≤ passCost st.n.val D h p s w := by
  unfold wants passCost
  extract_lets hh q i x n k rr H sd fr named shown fixed
  refine count_append (hashes_count M ?_) ?_
  · simp only [List.length_append, List.length_map]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl ?_) (present_le _))
      ((List.length_filterMap_le ..).trans parties_le)
    refine (length_flatMap_le (n := 2) fun e => ?_).trans (Nat.mul_le_mul_right _ hD)
    rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ (Option.length_toList_le ..)
  split
  · exact Nat.zero_le _
  refine count_append (count_cons (n := 0) (M.hash _) le_rfl) (count_flatMap (fun u => ?_) (present_le _))
  refine count_append (count_append (count_cons (M.peek _) (count_cons (M.peek _) le_rfl))
    (count_getD fun d => count_cons (M.hash _) (count_cons (M.weigh ..) (count_cons (M.weigh ..) le_rfl))))
    (count_flatMap (fun l => ?_) parties_le)
  refine count_append (count_cons (M.peek _) (count_cons (M.hash _) (count_cons (M.hash _) le_rfl)))
    (count_getD fun c => count_flatMap (fun κ => count_cons (M.stream ..) ?_) le_rfl)
  cases sd l
  · exact Nat.zero_le _
  · exact count_cons (n := 0) (M.stream ..) le_rfl

omit M in
theorem partsOf_le (m' : _root_.Seed.Phase.Member F (τ G)) u : (partsOf m' u).length ≤ st.n.val := by
  unfold partsOf partsBytes
  split <;> simp [parties]

/-- What a round costs under the marking. -/
def roundCost (N D h p s w r : ℕ) : ℕ := 7 * passCost N D h p s w + (r + (N * h + (1 * h + 0)))

theorem round_calls (T : Posts) (Nm : Names st) (sd : Holder → Key) (j : F) (b : Slice U8) σ {D : ℕ}
    (hD : ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length ≤ D) :
    (hosted T Nm sd (.round j b : CCall G) σ).Calls o (roundCost st.n.val D h p s w r) := by
  rw [hosted, roundCost]
  extract_lets vk b' m t
  split
  · trivial
  split
  · trivial
  refine calls_bind (settle_calls (fun y => wants_count M _ _ _ _ _ _ _ _ y hD) 7 _) fun y => ?_
  extract_lets i
  refine calls_bind (calls_call _ (M.round ..)) fun u => ?_
  split
  · trivial
  extract_lets m' σ'
  split
  · trivial
  refine calls_bind (learn_calls _ _ ?_) fun y => calls_bind (learn_calls _ _
    (hashes_count M (Option.length_toList_le ..))) fun y => trivial
  exact count_le (fun _ x => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 x; exact M.hash _)
    (by rw [List.length_map]; exact partsOf_le ..)

/-- The wrapper's calls under the marking o, from n calls of the adversary under o₁ at a each, and c rounds at b more. -/
theorem wrap_calls {𝒜 : Adversary G α} {q c D n a b : ℕ} {o₁ : CCall G → Bool} (hc : Counted 𝒜 q c D)
    (hn : 𝒜.Calls o₁ n) (game : ∀ x, ¬ Bare x → (o x).toNat ≤ a * (o₁ (.game x)).toNat)
    (round : ∀ j x, roundCost st.n.val D h p s w r ≤ a * (o₁ (.round j x)).toNat + b)
    (fix : ∀ k x, f ≤ a * (o₁ (.fix k x)).toNat) : (wrap 𝒜).Calls o (a * n + b * c) := by
  unfold wrap
  refine calls_mono (calls_bind (m := 0) (fun _ => trivial) fun d => calls_bind (n := 0)
    (calls_serve (a := a) (b := b) (fun x σ e => ?_) hn hc.2.1 hc.2.2 _) fun _ => trivial) (by omega)
  cases x with
  | game x =>
    by_cases hx : Bare x
    · rw [hosted, if_pos hx]; trivial
    · rw [hosted, if_neg hx]; exact calls_map _ (calls_call _ ((game x hx).trans (Nat.le_add_right ..)))
  | round j x =>
    exact calls_mono (round_calls M _ _ _ _ _ _ (by simpa using e)) (by simpa using round j x)
  | fix k x =>
    rw [hosted]
    split
    · exact calls_map _ (calls_call _ (((M.fix _).trans (fix k x)).trans (Nat.le_add_right ..)))
    · trivial
  | post | «name» | verifyKey | signSeed | sign | signPost => trivial

omit M

theorem forger_calls (z : CDraws G) (a : Holder) (key : Vk) (x : CCall G) s :
    (forger z a key x s).Calls (fun _ => true) 1 := by
  unfold forger
  extract_lets
  split
  · trivial
  split
  · trivial
  split
  · trivial
  exact calls_map _ (calls_call _ le_rfl)

end Costs
open Costs

variable {α : Type} {st : setup.Setup} {G : Given st} {𝒜 : Adversary G α} {q c D l : ℕ}

theorem wrap_all (hc : Counted 𝒜 q c D) : (wrap 𝒜).Calls (fun _ => true) (calls st.n.val q c D) := by
  have := wrap_calls (o := fun _ => true) (h := 1) (p := 1) (s := 1) (w := 1) (r := 1) (f := 1) (a := 1)
    (b := 7 * (2 * D + 8 * (st.n.val + 2) ^ 2)) (by constructor <;> intros <;> rfl) hc hc.1 (fun _ _ => by simp)
    (fun _ _ => by unfold roundCost passCost; simp only [Bool.toNat_true]; nlinarith) fun _ _ => le_rfl
  simpa only [calls, Nat.one_mul] using this

/-- The wrapper asks for one round of the game for each round of the adversary. -/
theorem wrap_rounds (hc : Counted 𝒜 q c D) : (wrap 𝒜).Calls (· matches .act (.round ..)) c := by
  have := wrap_calls (o := (· matches .act (.round ..))) (h := 0) (p := 0) (s := 0) (w := 0) (r := 1) (f := 0)
    (a := 0) (b := 1) (by constructor <;> intros <;> rfl) hc (calls_none 𝒜) (fun x hx => ?_)
    (fun _ _ => by simp [roundCost, passCost]) fun _ _ => le_rfl
  · simpa using this
  · rcases x with x | _ | _ | _ | _
    · cases x <;> first | rfl | exact absurd trivial hx
    all_goals rfl

theorem toEuf_calls (hq : 𝒜.Calls (fun _ => true) q) (a : Holder) : (toEuf a 𝒜).Calls (fun _ => true) (q + 1) := by
  unfold toEuf
  refine calls_mono (calls_bind (m := 1) (calls_call _ le_rfl) fun key => calls_bind (m := 0) (fun _ => trivial) fun z =>
    calls_bind (n := 0) (calls_serve (a := 1) (b := 0) (fun x s _ => forger_calls z a key x s) hq (calls_none 𝒜)
      (calls_none 𝒜) _) fun _ => trivial) (by omega)

theorem costs : Costs := fun _ _ _ _ _ _ _ _ hc => ⟨wrap_all hc, wrap_rounds hc, toEuf_calls hc.1⟩

/-- It asks for the adversary's weights, and for 14 N more in each round. -/
theorem wrap_weighs {α : Type} {st : setup.Setup} {G : Given st} (_ : SetupOk st) {𝒜 : Adversary G α} {q c D l : ℕ}
    (hc : Counted 𝒜 q c D) (hl : 𝒜.Calls (· matches .game (.hashWeigh ..)) l) :
    (wrap 𝒜).Calls (· matches .hashWeigh ..) (l + 14 * st.n.val * c) := by
  have := wrap_calls (o := (· matches .hashWeigh ..)) (h := 0) (p := 0) (s := 0) (w := 1) (r := 0) (f := 0)
    (a := 1) (b := 14 * st.n.val) (by constructor <;> intros <;> rfl) hc hl (fun x _ => ?_)
    (fun _ _ => by simp [roundCost, passCost]; omega) fun _ _ => Nat.zero_le _
  · simpa only [Nat.one_mul] using this
  · cases x <;> rfl

end Refine.Seed.BatchTop.Proof
