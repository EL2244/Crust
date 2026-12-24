import Gyre.Engine.Statement.Scheme
import Gyre.Engine.Proof.After
import Gyre.Engine.Proof.Safe
import Gyre.Engine.Proof.Shape
import Gyre.Engine.Proof.Natural
/-! # A move reads the hash of FIPS 204 at few points -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {β : Type}

/-- On the functions of `K`, the value of `f` is fixed by at most `n` readings, each chosen after the ones before. -/
inductive Tree (f : (Bytes → Out) → β) : ℕ → Set (Bytes → Out) → Prop
  | done {n K} : (∀ H ∈ K, ∀ H' ∈ K, f H' = f H) → Tree f n K
  | read {n K} (x : Bytes) : (∀ o, Tree f n (K ∩ {H | H x = o})) → Tree f (n + 1) K
theorem Tree.congr {f g : (Bytes → Out) → β} {n K} (h : Tree g n K) (e : ∀ H ∈ K, f H = g H) : Tree f n K := by
  induction h with
  | done h => exact .done fun H a H' b => by rw [e H a, e H' b, h H a H' b]
  | read x _ ih => exact .read x fun o => ih o fun H a => e H a.1
theorem Tree.mono {f : (Bytes → Out) → β} {n m K} (h : Tree f n K) (l : n ≤ m) : Tree f m K := by
  induction h generalizing m with
  | done h => exact .done h
  | read x _ ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .read x fun o => ih o (by omega)
theorem Tree.const {n K} (b : β) : Tree (fun _ => b) n K := .done fun _ _ _ _ => rfl
theorem Tree.program {f : (Bytes → Out) → β} {n K} (h : Tree f n K) : ∃ c : Prog Bytes (fun _ => Out) (Bytes → Out),
    c.Calls (fun _ => true) n ∧ ∀ H ∈ K, ∃ H', fixed H c = .pure H' ∧ f H' = f H := by
  induction h with
  | @done n K h =>
    exact ⟨.ret (@epsilon _ ⟨fun _ => 0⟩ (· ∈ K)), trivial, fun H a => ⟨_, rfl, h H a _ (epsilon_spec (p := (· ∈ K)) ⟨H, a⟩)⟩⟩
  | read x _ ih =>
    choose c hc using ih
    exact ⟨.ask x c, ⟨by simp, fun o => by simpa using (hc o).1⟩, fun H a => (hc (H x)).2 H ⟨a, rfl⟩⟩
/-- Each point of a list is read, and then the point that its value names. -/
theorem Tree.twice {f : (Bytes → Out) → β} {n : ℕ} (xs : List Bytes) (K : Set (Bytes → Out))
    (h : ∀ K' ⊆ K, (∀ H ∈ K', ∀ H' ∈ K', ∀ x ∈ xs, H' x = H x ∧ H' (take 48 (H x)) = H (take 48 (H x))) → Tree f n K') :
    Tree f (n + 2 * xs.length) K := by
  induction xs generalizing K with
  | nil => exact h K subset_rfl (by simp)
  | cons x xs ih =>
    refine .read x fun o => .read (take 48 o) fun o' => ih _ fun K' hK hx => h K' (fun H a => (hK a).1.1) fun H a H' b y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · have e : H y = o := (hK a).1.2
      exact ⟨((hK b).1.2 : H' y = o).trans e.symm, by rw [e]; exact ((hK b).2 : H' _ = o').trans ((hK a).2 : H _ = o').symm⟩
    · exact hx H a H' b y hy

def look (c : Plan Fq × Bool) : (ℕ × List Fq × Note) × Bool := (c.1.front, c.2)
theorem tree_byShows {α : Type} {k : (Bytes → Out) → α → Plan Fq} (hk : ∀ H a, (k H a).settle = (k H a, false)) {n K}
    (h : ∀ a (V : View p), Tree (fun H => look ((k H a).run V)) n K) (c : Circ Fq α) (note : Note) (V : View p) :
    Tree (fun H => look ((byShows (k H) c note).run V)) n K := by
  induction c generalizing note V with
  | ret a => exact h a V
  | ask r c ih =>
    rcases V with _ | ⟨e, V⟩
    · exact .done fun _ _ _ _ => by simp only [Plan.run_nil, look, Plan.front, byShows]
    · have e' := fun H => show_run (v := r.plain) (note := note) (k := fun o => byShows (k H) (c o))
        (fun o => byShows_settle (hk H) (c o) []) e V
      cases e
      case shown o => exact (ih o [] V).congr fun H _ => congrArg look (e' H)
      all_goals exact (Tree.const (look (.stop, false))).congr fun H _ => congrArg look (e' H)
theorem tree_step {c : (Bytes → Out) → Plan Fq} {e : Event p} {V : View p} {k : (Bytes → Out) → Plan Fq} {n K}
    (hk : ∀ H, (c H).after e = (k H, false)) (h : Tree (fun H => look ((k H).run V)) n K) :
    Tree (fun H => look ((c H).run (e :: V))) n K :=
  h.congr fun H _ => by rw [Plan.run_cons, hk]; rfl
theorem tree_stop {n K} (V : View p) : Tree (fun _ => look ((Plan.stop : Plan Fq).run V)) n K := Tree.const _

/-- The point at which an attempt reads the hash, after its first opening. -/
def pointOf (mu : Bytes) (r : Ready Fq) (o : List Fq) : Bytes :=
  mu ++ w1Encode (fun k => (unpack 5 16 (o.getD · 0) k : ℕ) + 1 - (r.d k).val : Vec 6 (ZMod 16))
def firstRound (r : Ready Fq) : Round Fq := ⟨[], (List.range 308).map (pack 5 16 (r.e - 1))⟩
def later (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (o₁ : List Fq) (ct : Bytes) (a : Out) : Circ Fq (Option Sig) := do
  let w1 : Vec 6 (ZMod 16) := fun k => (unpack 5 16 (o₁.getD · 0) k : ℕ) + 1 - (r.d k).val
  let c := sampleInBall a
  let psi := r.xi + 8 • scaleAct c s1
  let psi' := r.x - 16 • scaleAct c ((fun k => t k • (1 : Fq)) - matAct A s1)
  let o ← opens 0 0 2816 fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)
  let v : Online.View := (w1, fun i => o i, fun k => o (1280 + k))
  if Online.Passes t c v then
    let o ← opens 0 0 640 (pack 2 1024 (r.m + const 288))
    pure (some (Online.signature A t ct c v fun i => (unpack 2 1024 o i : ℤ) - 288))
  else pure none
theorem finish_two (H : Bytes → Out) (A t s1 r mu) : finish H A t s1 r mu = .ask (firstRound r) fun o =>
    later A t s1 r o (take 48 (H (pointOf mu r o))) (H (take 48 (H (pointOf mu r o)))) := rfl
theorem flat_ask {α γ : Type} (R : γ → Round Fq) (k : γ → List Fq → Circ Fq α) (l : List γ) :
    (l.map fun r => Circ.ask (R r) (k r)).flatMap nextGates = l.flatMap fun r => gatesOf (R r) := by
  rw [List.flatMap_map]; rfl
theorem feed_ask {α γ : Type} (R : γ → Round Fq) (k : γ → List Fq → Circ Fq α) (l : List γ) (o : List Fq) :
    feed (l.map fun r => Circ.ask (R r) (k r)) o = l.mapIdx fun i r =>
      k r ((o.drop ((l.take i).flatMap fun r => gatesOf (R r)).length).take (gatesOf (R r)).length) := by
  refine List.ext_getElem (by simp [feed]) fun i h h' => ?_
  simp only [feed, List.getElem_mapIdx, List.getElem_map, ← List.map_take, flat_ask]
theorem tree_spend (Γ : Suite) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (firstRound : Γ.Ready Fq → Round Fq)
    (pointOf : Bytes → Γ.Ready Fq → List Fq → Bytes) (later : Γ.Ready Fq → List Fq → Bytes → Out → Circ Fq (Option Sig))
    (hj : Γ.joint = 2) (hf : ∀ (H : Bytes → Out) r mu, Γ.finish H pk.A t s1 r mu = .ask (firstRound r) fun o =>
      later r o (take 48 (H (pointOf mu r o))) (H (take 48 (H (pointOf mu r o)))))
    (w n : ℕ) (mo : Option Bytes) (rs : List (Γ.Ready Fq)) (V : View p) (K) :
    Tree (fun H => look ((spend Γ H pk t s1 w n mo rs).run V)) (4 * rs.length) K := by
  induction n generalizing mo rs V K with
  | zero => exact (tree_stop V).congr fun H _ => by rw [spend_zero]
  | succ n ih =>
    by_cases hrs : rs = []
    · subst hrs; exact (tree_stop V).congr fun H _ => by rw [spend_nil]
    rcases mo with _ | m
    · refine Tree.congr (g := fun H => look ((Plan.ask fun m => .echo (spend Γ H pk t s1 w n (some m) rs)).run V)) ?_
        fun H _ => by rw [spend_none _ _ _ _ _ _ n hrs]
      rcases V with _ | ⟨e, V⟩
      · exact .done fun _ _ _ _ => by simp only [Plan.run_nil, look, Plan.front]
      cases e
      case message m =>
        refine tree_step (k := fun H => .echo (spend Γ H pk t s1 w n (some m) rs)) (fun _ => rfl) ?_
        rcases V with _ | ⟨e, V⟩
        · exact .done fun _ _ _ _ => by simp only [Plan.run_nil, look, Plan.front]
        cases e
        case echoed => exact tree_step (fun H => (Plan.after_eq _ _).trans (spend_settle ..)) (ih _ _ _ _)
        all_goals exact tree_step (k := fun _ => .stop) (fun _ => rfl) (tree_stop V)
      all_goals exact tree_step (k := fun _ => .stop) (fun _ => rfl) (tree_stop V)
    set set := rs.take (w + 1) with hset
    have hlen : 1 ≤ set.length ∧ set.length + (rs.drop (w + 1)).length = rs.length := by
      have := List.length_pos_iff.2 hrs
      simp only [hset, List.length_take, List.length_drop]; omega
    let next (H : Bytes → Out) (left : List (Circ Fq (Option Sig))) :=
      afterSet (spend Γ H pk t s1 w n none (rs.drop (w + 1))) (spend Γ H pk t s1 w n (some m) (rs.drop (w + 1))) left
    have hnext : ∀ H left, (next H left).settle = (next H left, false) := fun H left => afterSet_settle ..
    have tnext : ∀ K left (V : View p), Tree (fun H => look ((next H left).run V)) (4 * (rs.drop (w + 1)).length) K := by
      intro K left V
      simp only [next, afterSet]
      split
      · rcases V with _ | ⟨e, V⟩
        · exact .done fun _ _ _ _ => by simp only [Plan.run_nil, look, Plan.front]
        cases e
        case told => exact tree_step (fun H => (Plan.after_eq _ _).trans (spend_settle ..)) (ih _ _ _ _)
        all_goals exact tree_step (k := fun _ => .stop) (fun _ => rfl) (tree_stop V)
      · exact ih _ _ _ _
    refine Tree.mono (n := 4 * (rs.drop (w + 1)).length + 2 * set.length + 1 + 1) ?_ (by omega)
    refine .read pk.encode fun o₁ => .read (take 64 o₁ ++ m) fun o₂ => ?_
    generalize hK : K ∩ {H | H pk.encode = o₁} ∩ {H | H (take 64 o₁ ++ m) = o₂} = K₂
    have hmu : ∀ H ∈ K₂, muOf H pk m = take 64 o₂ := fun H a => by
      subst hK; rw [muOf, (a.1.2 : H _ = o₁), (a.2 : H _ = o₂)]
    let k (H : Bytes → Out) (r : Γ.Ready Fq) (o : List Fq) := later r o (take 48 (H (pointOf (take 64 o₂) r o)))
      (H (take 48 (H (pointOf (take 64 o₂) r o))))
    have hne : ∀ H, ¬ ∀ c ∈ set.map fun r => Circ.ask (firstRound r) (k H r), Ended c := fun H h => by
      obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos hlen.1
      obtain ⟨a, ha⟩ := h _ (List.mem_map_of_mem hr)
      cases ha
    refine Tree.congr (g := fun H => look ((Plan.show ((set.flatMap fun r => gatesOf (firstRound r)).map fun g => -g.2.2)
      (set.map fun r => (Γ.pub r, m)) fun o => byShows (next H)
        (together false 1 (feed (set.map fun r => Circ.ask (firstRound r) (k H r)) o))).run V)) ?_ fun H a => by
      rw [spend_some _ _ _ _ _ _ n m hrs, hmu H a, hj]
      simp only [hf]
      show look ((byShows (next H) (together false 2 (set.map fun r => Circ.ask (firstRound r) (k H r))) _).run V) = _
      rw [together_succ _ _ (hne H), jointRound, flat_ask]
      rfl
    rcases V with _ | ⟨e, V⟩
    · exact .done fun _ _ _ _ => by simp only [Plan.run_nil, look, Plan.front]
    cases e
    case shown o =>
      refine tree_step (k := fun H => byShows (next H)
        (together false 1 (feed (set.map fun r => Circ.ask (firstRound r) (k H r)) o)))
        (fun H => by rw [Plan.after_eq]; exact byShows_settle (hnext H) _ _) ?_
      let piece (i : ℕ) (r : Γ.Ready Fq) := (o.drop ((set.take i).flatMap fun r => gatesOf (firstRound r)).length).take
        (gatesOf (firstRound r)).length
      have := Tree.twice (f := fun H => look ((byShows (next H)
        (together false 1 (feed (set.map fun r => Circ.ask (firstRound r) (k H r)) o))).run V))
        (n := 4 * (rs.drop (w + 1)).length) (set.mapIdx fun i r => pointOf (take 64 o₂) r (piece i r)) K₂ fun K' _ hx => by
          rcases K'.eq_empty_or_nonempty with rfl | ⟨H₀, h₀⟩
          · exact .done (by simp)
          refine (tree_byShows hnext (tnext K') (together false 1 (feed (set.map fun r => Circ.ask (firstRound r) (k H₀ r)) o))
            [] V).congr fun H a => ?_
          refine congrArg (fun l => look ((byShows (next H) (together false 1 l)).run V)) ?_
          rw [feed_ask, feed_ask]
          refine List.ext_getElem (by rw [List.length_mapIdx, List.length_mapIdx]) fun i h h' => ?_
          have hi : i < set.length := by rwa [List.length_mapIdx] at h
          obtain ⟨e₁, e₂⟩ := hx H₀ h₀ H a (pointOf (take 64 o₂) set[i] (piece i set[i]))
            (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)
          rw [List.getElem_mapIdx, List.getElem_mapIdx]
          exact congrArg₂ (later set[i] (piece i set[i])) (congrArg (take 48) e₁) ((congrArg (fun y => H (take 48 y)) e₁).trans e₂)
      rw [List.length_mapIdx] at this
      exact this
    all_goals exact tree_step (k := fun _ => .stop) (fun _ => rfl) (tree_stop V)
end Gyre.Engine.Scheme
