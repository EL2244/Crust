import MoulinMajority.Sealed.Identify.Proof.SeatPlace
/-! # True lists turn a miss into a miss on the true values -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open MoulinMajority.Correct (offset assemble)
theorem noDraw_valid (τ) (e : Outcome G) : NoDraw (e.valid τ) := by
  cases e with
  | load => trivial
  | phase =>
    refine Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => ?_
    dsimp only
    split
    exacts [Hop.noDraw_bind (noDraw_accepts _ _ _) fun _ => trivial, trivial]
theorem noDraw_elim {γ : Type} (y : Option γ) {f : γ → X Prop} (u : ∀ a, NoDraw (f a)) : NoDraw (y.elim (pure False) f) := by
  cases y with
  | none => trivial
  | some a => exact u a
theorem misses_eq (q : Party G → Desk G V) (msg p part ts m got) : Outcome.misses q msg (.phase t c p part ts m got) = (firstLive q t c).elim (pure False) fun τ =>
    (fun ok => m = msg ∧ Rounds t ∧ τ ∈ ts ∧ ¬ ok) <$> Outcome.valid τ (.phase t c p part ts m got) := rfl
theorem fails_eq (q : Party G → Desk G V) (msg p part ts m got) : Outcome.fails q msg (.phase t c p part ts m got) = (firstLive q t c).elim (pure False) fun τ =>
    missCode t p.key (whole q t c) (truePart q t c τ) τ msg := rfl
theorem noDraw_misses (q : Party G → Desk G V) (msg) (e : Outcome G) : NoDraw (e.misses q msg) := by
  cases e with
  | load => trivial
  | phase => rw [misses_eq]; exact noDraw_elim _ fun τ => Hop.noDraw_map _ (noDraw_valid τ _)
theorem noDraw_ret (a : α) : NoDraw (pure a : X α) := trivial
section
attribute [local irreducible] NoDraw
theorem noDraw_missCode (key x part τ msg) : NoDraw (missCode t key x part τ msg) := by
  rw [missCode]
  refine Hop.noDraw_bind (Hop.noDraw_call _) fun A => Hop.noDraw_bind (noDraw_code (.spend key A msg)) fun mu => ?_
  refine Hop.noDraw_bind (noDraw_steer' (fun _ => Hop.noDraw_call _) _ A mu (some _)) fun _ => ?_
  split
  exacts [Hop.noDraw_bind (noDraw_accepts _ _ _) fun _ => noDraw_ret _, noDraw_ret _]
theorem noDraw_fails (q : Party G → Desk G V) (msg) (e : Outcome G) : NoDraw (e.fails q msg) := by
  cases e with
  | load => exact noDraw_ret _
  | phase => rw [fails_eq]; exact noDraw_elim _ fun τ => noDraw_missCode _ _ _ τ msg
end
theorem taken_of {u : Task G} {ts : List ℕ} {x : OutputShares} {pk : ℕ → Option Moulin.Proof.Pick} {a b d : Vals} {τ y} (mem : τ ∈ ts) (hp : pk τ = some y)
    (acc : ∑ j ∈ range 120 with Admitted u.row (testShare u (masked x) y.c τ x) j, (x (.noise τ) (1 + j)).1 = 1) :
    τ ∈ (ts.filter (pk · ≠ none)).filter fun τ => (([a, b, d] ++ endOf u ts x pk).getD 4 0 ((ts.filter (pk · ≠ none)).idxOf τ)).1 = 1 := by
  have lv : ts.filter (pk · ≠ none) = ts.filter fun τ => (pk τ).map (·.c) ≠ none := List.filter_congr fun τ _ => decide_eq_decide.2 (by cases pk τ <;> simp)
  have live : τ ∈ ts.filter fun τ => (pk τ).map (·.c) ≠ none := List.mem_filter.2 ⟨mem, by simp [hp]⟩
  rw [lv]
  refine List.mem_filter.2 ⟨live, decide_eq_true ?_⟩
  have at' {W : Type} [Zero W] (f : ℕ → ℕ → W) := byTry_at (m := 1) (k := 0) f (idxOf?_get live).2 Nat.one_pos
  simp only [one_mul, add_zero] at at'
  unfold endOf
  dsimp only
  rw [if_neg (List.ne_nil_of_mem live)]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, ofP, gvPoints, at', hp, Option.map_some, Option.getD_some]
  exact acc
theorem miss_of {g : Oracles} {p : ReadyBatch} {part : ℕ → Moulin.Proof.Both Common.Fq} {ts msg τ} {x : OutputShares} (lt : τ < 32) (mem : τ ∈ ts)
    (im : ∀ τ ∈ ts, p.image τ = some ((g (.a p.key.rho)).app (part τ).1 + (part τ).2))
    (no : ¬ eval g (Outcome.valid τ (.phase t c p part ts msg (eval g (trueLists t.afterCommit p ts msg x))))) : eval g (missCode t p.key x (part τ) τ msg) := by
  have ea (y : Ask) : eval g (answered y) = y.at g := by cases y <;> rfl
  rw [show trueLists t.afterCommit p ts msg x = trueLists t { p with A := g (.a p.key.rho) } ts msg x by
      rcases t with _ | ⟨S, key, K, _ | k, s⟩ | _ <;> rfl,
    eval_trueLists _ _ _ _ rfl, tildes_eq, Outcome.valid, eval_bind, Hop.eval_call, eval_bind, ea] at no
  dsimp only at no
  rw [eval_bind, ea, show ∀ (a b d : Vals) l, ([a, b, d] ++ l).getD 1 0 = b from fun _ _ _ _ => rfl] at no
  set A := g (.a p.key.rho)
  set y := both (fun k => (x (.nonce τ) k).2) + part τ with hy
  have hw : ((ts.idxOf? τ).map fun n => enc' 14 fun k => (cut (0, 1536 * ts.length) (signW A ts x) (1536 * n + k)).2 + (p.image τ).getD 0 k) =
      some (enc' 14 (A.app y.1 + y.2)) := by
    rw [(idxOf?_get mem).1, Option.map_some, im τ mem]
    refine congrArg some (congrArg (enc' 14) (funext fun i => ?_))
    have lt : 1536 * ts.idxOf τ + i.val < 1536 * ts.length := by
      have := List.idxOf_lt_length_of_mem mem; have := i.2; nlinarith
    simp only [cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show i.val < 1536 from i.2), nth_fin, imageOf, hy, Prod.fst_add, Prod.snd_add,
      Correct.app_add, Pi.add_apply, Option.getD_some]
    ring
  generalize hp : Ask.at g (.offsets ..) = pk at no
  have at' : pk τ = eval g (pickOffset t.row hash A (eval g (digest hash (p.key.pk A) msg)) (enc' 14 (A.app y.1 + y.2))) := by
    rw [← hp, Ask.at, Ask.code, eval_map, eval_each, dif_pos lt]
    dsimp only
    rw [hw]; rfl
  rw [missCode, eval_bind, Hop.eval_call, eval_bind]
  dsimp only
  rw [eval_bind, ← at']
  rcases e : pk τ with _ | z
  · trivial
  rw [e, hw] at no
  dsimp only at no ⊢
  rw [eval_bind, eval_pure] at no ⊢
  rintro ⟨acc, ok⟩
  have mt := taken_of (a := 0) (b := cut (0, 1536 * ts.length) (signW A ts x)) (d := codeword t.f (cut (0, 1536 * ts.length) (signW A ts x)) 0) mem e acc
  refine no ⟨mt, ?_⟩
  rw [endOf_at mt]
  convert ok using 3
  funext i
  simp only [Pi.add_apply, ofQ, byTry_at _ (idxOf?_get mt).2 (show i.val < 1280 from i.2), nth_fin, signZ, e, Option.map_some, Option.getD_some, both, Prod.fst_add]
  ring
end MoulinMajority.Sealed.Identify.Sure
