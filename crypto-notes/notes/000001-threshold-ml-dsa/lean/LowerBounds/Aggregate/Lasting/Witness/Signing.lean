import LowerBounds.Aggregate.Lasting.Witness.Limits
import LowerBounds.Aggregate.Seeded.Control
/-! # Histories of votes

Signers are asked to sign one after another. Each request and the final list may depend on the keys, on the further coins and on
all earlier signatures. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000

namespace Alg3
variable {X C U B V Y O O' : Type}
/-- One program after another. -/
def bind (g : O → Alg3 X C U B V Y O') : Alg3 X C U B V Y O → Alg3 X C U B V Y O'
  | ret o => g o
  | hash x k => hash x fun c => (k c).bind g
  | seed u k => seed u fun b => (k b).bind g
  | mask v k => mask v fun y => (k y).bind g
theorem bind_spec (g : O → Alg3 X C U B V Y O') (H : X → C) (T : (U → B) × (V → Y)) (p : Alg3 X C U B V Y O) :
    (p.bind g).eval H T = (g (p.eval H T)).eval H T ∧ (p.bind g).reads H T = p.reads H T ++ (g (p.eval H T)).reads H T ∧
      asked H ((p.bind g).fix T id) = asked H (p.fix T id) ++ asked H ((g (p.eval H T)).fix T id) := by
  induction p with
  | ret o => exact ⟨rfl, rfl, rfl⟩
  | hash x k ih => exact ⟨(ih _).1, (ih _).2.1, congrArg (x :: ·) (ih _).2.2⟩
  | seed u k ih => exact ⟨(ih _).1, congrArg (_ :: ·) (ih _).2.1, (ih _).2.2⟩
  | mask v k ih => exact ⟨(ih _).1, congrArg (_ :: ·) (ih _).2.1, (ih _).2.2⟩

theorem bind_ret (g : O → O') (H : X → C) (T : (U → B) × (V → Y)) (p : Alg3 X C U B V Y O) :
    (p.bind fun o => ret (g o)).eval H T = g (p.eval H T) ∧ (p.bind fun o => ret (g o)).reads H T = p.reads H T ∧
      asked H ((p.bind fun o => ret (g o)).fix T id) = asked H (p.fix T id) :=
  ⟨(bind_spec ..).1, (bind_spec ..).2.1.trans (List.append_nil _), (bind_spec ..).2.2.trans (List.append_nil _)⟩

theorem resign_masks {K P W S D B' : Type} {L : ℕ} (G : Signer K P Y W C S) (k : K) (d : D) (b : B') (H : D × W → C)
    (T : (U → B) × (B' × Fin L → Y)) (u : U) : ∀ {n : ℕ} (ix : Fin n → Fin L),
    .inl u ∉ (resign (U := U) (B := B) G k d b ix).reads H T
  | 0, _ => List.not_mem_nil
  | n + 1, ix => by
    have h := resign_masks G k d b H T u fun i => ix i.succ
    simp only [resign, reads, List.mem_cons, reduceCtorEq, false_or]
    cases G.respond k (T.2 (b, ix 0)) (H (d, G.commit k (T.2 (b, ix 0)))) with
    | none => exact h
    | some s => exact List.not_mem_nil
end Alg3

namespace MLDSA
/-- A history of votes: a request to signer `j` for a signature on `m`, on which the rest may depend, or the list. -/
inductive Story (N : ℕ) (M : Type)
  | list (l : Fin N → M)
  | sign (j : Fin N) (m : M) (k : Option Signature → Story N M)

namespace Story
variable {N L : ℕ} {M : Type}
/-- At most `n` requests follow, and no signer has signed the message listed for it, in `S` or later. -/
def Keeps : Story N M → ℕ → Set (Fin N × M) → Prop
  | list l, _, S => ∀ j, (j, l j) ∉ S
  | sign _ _ _, 0, _ => False
  | sign j m k, n + 1, S => ∀ s, (k s).Keeps n (insert (j, m) S)

/-- The history as a program of set-up. Each signature is formed from the nonce seed that the signer gives. -/
def play (w : World N M) : Story N M → Past N L (Fin N → M)
  | list l => .ret l
  | sign j m k => .seed (.inr (j, w.digest j m)) fun o =>
      (Alg3.resign signer (w.key j) (w.digest j m) o.2 id).bind fun s => play w (k s)

/-- A call at each point of a list. -/
def askAll {X D : Type} : List X → Alg X D Unit
  | [] => .ret ()
  | x :: l => .ask () x fun _ => askAll l
theorem asked_askAll {X D : Type} (t : X → D) : ∀ l : List X, asked t (askAll l) = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (asked_askAll t l)

/-- The calls of the history at the table of message digests. -/
def trail (w : World N M) (H : Dig × W1 → Seed) (T : Served Nonce Dig KeyPart Rho Rho Dig N L) :
    Story N M → Alg (Dig × M) Dig Unit
  | list l => askAll (List.ofFn fun j => w.place j (l j))
  | sign j m k => .ask () (w.place j m) fun d =>
      trail w H T (k (signer.sign (w.key j) (fun x => H (d, x)) fun i => T.2 ((T.1 (.inr (j, d))).2, i)))

theorem trail_blind (w : World N M) (mu H) (T : Served Nonce Dig KeyPart Rho Rho Dig N L) (s : Story N M) :
    trail { w with mu := mu } H T s = trail w H T s := by
  induction s with
  | list l => rfl
  | sign j m k ih => exact congrArg (Tree.ask () _) (funext fun d => ih _)

theorem play_spec (w : World N M) (H) (T : Served Nonce Dig KeyPart Rho Rho Dig N L) (s : Story N M) :
    ∀ n S, s.Keeps n S → (asked H ((play w s).fix T id)).length ≤ n * L ∧ ((play w s).reads H T).length ≤ n * (L + 1) ∧
      (asked w.mu (trail w H T s)).length ≤ n + N ∧
      (∀ j, (j, (play w s).eval H T j) ∉ S ∧ w.place j ((play w s).eval H T j) ∈ asked w.mu (trail w H T s)) ∧
      ∀ j d, .inl (.inr (j, d)) ∈ (play w s).reads H T →
        ∃ m, m ≠ (play w s).eval H T j ∧ d = w.digest j m ∧ w.place j m ∈ asked w.mu (trail w H T s) := by
  induction s with
  | list l =>
    intro n S h
    rw [trail, asked_askAll]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by simp, fun j => ⟨h j, List.mem_ofFn.2 ⟨j, rfl⟩⟩,
      fun _ _ h => absurd h List.not_mem_nil⟩
  | sign j m k ih =>
    rintro (- | n) S h
    · exact h.elim
    obtain ⟨r1, r2, r3⟩ := Alg3.resign_spec signer (w.key j) (w.digest j m) (T.1 (.inr (j, w.digest j m))).2 H T id id
    have r4 := fun u => Alg3.resign_masks signer (w.key j) (w.digest j m) (T.1 (.inr (j, w.digest j m))).2 H T u id
    have e : asked w.mu (trail w H T (sign j m k)) = w.place j m :: asked w.mu (trail w H T (k
        ((Alg3.resign signer (w.key j) (w.digest j m) (T.1 (.inr (j, w.digest j m))).2 id).eval H T))) := by
      rw [r1]; rfl
    generalize hp : Alg3.resign signer (w.key j) (w.digest j m) (T.1 (.inr (j, w.digest j m))).2 id = p at r1 r2 r3 r4 e
    obtain ⟨b1, b2, b3⟩ := Alg3.bind_spec (fun s => play w (k s)) H T p
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (p.eval H T) n _ (h _)
    simp only [play, Alg3.eval, Alg3.fix, Alg3.reads, hp]
    rw [e, b1, b2, b3, List.length_cons, List.length_append, List.length_append, List.length_cons]
    refine ⟨by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, by omega,
      fun i => ⟨fun c => (h4 i).1 (Set.mem_insert_of_mem _ c), List.mem_cons_of_mem _ (h4 i).2⟩, fun i d hd => ?_⟩
    rcases List.mem_cons.1 hd with c | c
    · cases c
      exact ⟨m, fun c => (h4 j).1 (by rw [← c]; exact Set.mem_insert _ _), rfl, List.mem_cons_self⟩
    · obtain ⟨m', a1, a2, a3⟩ := h5 i d ((List.mem_append.1 c).resolve_left (r4 _))
      exact ⟨m', a1, a2, List.mem_cons_of_mem _ a3⟩
end Story

variable {N L : ℕ} {M Ω₀ : Type}
/-- **Histories within the limits.** A history of at most `n` requests may read the keys, all tables but that of message digests, the
further coins and its own signatures. If it lists no message for a signer that has signed it, it keeps the limits. -/
theorem story_within (story : World N M × Ω₀ → Story N M) (blind : ∀ w o mu, story ({ w with mu := mu }, o) = story (w, o))
    {n : ℕ} (keeps : ∀ ω, (story ω).Keeps n ∅) :
    Within (L := L) (fun ω => (story ω).play ω.1) (fun ω H T => (story ω).trail ω.1 H T) (n * L) (n * (L + 1)) (n + N) :=
  have h := fun (ω : World N M × Ω₀) H T => Story.play_spec (L := L) ω.1 H T (story ω) n ∅ (keeps ω)
  ⟨fun ω H T => (h ω H T).1, fun ω H T => (h ω H T).2.1,
    fun w o mu => funext₂ fun H T => by rw [blind]; exact Story.trail_blind w mu H T _,
    fun ω H T => (h ω H T).2.2.1, fun ω H T j => ((h ω H T).2.2.2.1 j).2, fun ω H T => (h ω H T).2.2.2.2⟩

/-- A vote as its domain, its kind and its payload. -/
abbrev Vote := Seed × Bool × Seed
/-- The signers of `l` vote under the domain `dom` on the payload `x`. Then all vote again, in the other kind, on a payload that any rule
takes from the signatures so far. -/
def twice (dom x : Seed) (rule : List (Option Signature) → Seed) : List (Fin N) → List (Option Signature) → Story N Vote
  | [], t => .list fun _ => (dom, true, rule t)
  | j :: l, t => .sign j (dom, false, x) fun s => twice dom x rule l (s :: t)

/-- **Two votes under one domain.** This history keeps the limits for any domain, payload and rule, which may read the keys. -/
theorem twice_keeps (dom x : Seed) (rule) : ∀ (l : List (Fin N)) t (S : Set (Fin N × Vote)), (∀ v ∈ S, v.2.2.1 = false) →
    (twice dom x rule l t).Keeps l.length S
  | [], _, _, h => fun _ c => Bool.noConfusion (h _ c)
  | _ :: l, _, _, h => fun _ => twice_keeps dom x rule l _ _ fun v c => c.elim (fun e => e ▸ rfl) (h v)
end MLDSA
end LowerBounds.Aggregate
