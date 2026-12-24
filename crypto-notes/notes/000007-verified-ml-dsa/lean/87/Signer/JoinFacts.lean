import Fips.Twin
import Signer.JoinBase
import Game.BytesFacts
import Signer.BackEncode
/-! The events of the specification: no fault, a reply, keys of the right form, and a bound on the queries. -/
namespace MlDsa.Signer.Join
open Skel Skel.Prog Classical Spec
open Cover (Rets rets_bind rets_map)
attribute [local irreducible] MlDsa.hash Fips.expandA Fips.sampleInBall

/-- No fault, and not empty. -/
def Calm (l : Events) : Prop := l.any (·.isFault) = false ∧ l ≠ []
def KeyOk (k : Bytes × Bytes) : Prop := k.1 ≠ [] → k.2.length = 4896 ∧ IsBytes k.2
theorem calm_of {l : Events} (h : ∀ v ∈ l, v.isFault = false) (hn : l ≠ []) : Calm l :=
  ⟨by rw [List.any_eq_false]; intro v hv; rw [h v hv]; exact Bool.false_ne_true, hn⟩
theorem shows_calm (q : Bool) (p : Pass) : ∀ v ∈ p.shows q, v.isFault = false := by
  have : (p.shows q).all (!·.isFault) = true := by
    cases q <;> simp only [Pass.shows] <;> (repeat' split) <;> rfl
  intro v hv
  simpa using List.all_eq_true.1 this v hv
theorem events_calm (q : Bool) (l : List Pass) : ∀ v ∈ events q l, v.isFault = false := by
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · obtain ⟨p, -, h⟩ := List.mem_flatMap.1 h; exact shows_calm q p v h
  · rw [List.mem_singleton.1 h]; rfl
theorem signMu_calm (q : Bool) (sk μ rnd : Bytes) : Rets Calm (signMu q sk μ rnd) := by
  refine rets_bind _ fun A => ?_
  split
  · exact calm_of (by simp [Ev.isFault]) (by simp)
  · refine rets_bind _ fun ρ => rets_bind _ fun l => calm_of (fun v hv => ?_) (by simp)
    rcases List.mem_cons.1 hv with h | h
    · rw [h]; rfl
    · exact events_calm q l v h
theorem sign_calm (q x : Bool) (sk M rnd : Bytes) : Rets Calm (sign q x sk M rnd) := by
  unfold sign
  split
  · split
    · exact signMu_calm ..
    · exact calm_of (by simp [Ev.isFault]) (by simp)
  · split
    · exact calm_of (by simp [Ev.isFault]) (by simp)
    · exact rets_bind _ fun μ => signMu_calm ..

theorem hash_rets (d : Dom) (x : Bytes) (n : Nat) : Rets (fun s => s.length = n ∧ IsBytes s) (hash d x n) := by
  rw [Orc.hash_eq]
  refine (Cover.rets_askAll _).map fun ys h => ⟨?_, fun b hb => IsBytes.chunks ys b (List.mem_of_mem_take hb)⟩
  have e : ∀ ys : List Problems.Y, (ys.flatMap Problems.bytesOf).length = 64 * ys.length := fun ys => by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.flatMap_cons, List.length_append, ih, Problems.PF.bytesOf_length, List.length_cons]; omega
  rw [Orc.length_pts] at h
  rw [Orc.join, List.length_take, e, h]; omega
theorem length_packed (c : Nat) (b : Int) (n : Nat) (v : Nat → Int) : (packed c b n v).length = n * (32 * c) := by
  have := Sig.Encode.length_flatMap_const (List.range n) (fun i => Sig.Encode.bitPack c b (rows v i)) (32 * c)
    fun i => Sig.Encode.length_simpleBitPack ..
  rwa [List.length_range, ← Fips.bitPack_eq] at this
theorem packed_bytes (c : Nat) (b : Int) (n : Nat) (v : Nat → Int) : IsBytes (packed c b n v) := fun x hx => by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 hx
  rw [Fips.bitPack_eq] at h
  exact Sig.Encode.simpleBitPack_lt _ _ x h
theorem reply_append {l : List (List Nat)} (m : Events) : reply (l.map .reveal ++ m) = reply m := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih
theorem keygen_fine (ξ : Bytes) : Rets (fun l => Calm l ∧ KeyOk (reply l)) (keygen ξ) := by
  refine (hash_rets ..).bind fun x hx => rets_bind _ fun A => rets_bind _ fun ss => ?_
  have e : (Ev.reveal (x.take 32) :: ss.map fun s => .reveal (pattern s) : Events) = (x.take 32 :: ss.map pattern).map .reveal := by
    simp
  have c : ∀ m : Events, (∀ v ∈ m, v.isFault = false) → m ≠ [] → Calm ((x.take 32 :: ss.map pattern).map .reveal ++ m) :=
    fun m h _ => calm_of (fun v hv => by
      rcases List.mem_append.1 hv with k | k
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 k; rfl
      · exact h v k) (by simp)
  dsimp only
  rw [e]
  split
  · exact ⟨c _ (by simp [Ev.isFault]) (by simp), by rw [reply_append]; exact fun h => absurd rfl h⟩
  · refine (hash_rets ..).bind fun tr ht => ⟨c _ (by simp [Ev.isFault]) (by simp), ?_⟩
    rw [reply_append]
    refine fun _ => ⟨?_, fun b hb => ?_⟩
    · show (skOf _ _ _ _ _).length = _
      simp only [skOf, List.length_append, length_packed, List.length_take, List.length_drop, hx.1, ht.1]
      decide
    · replace hb : b ∈ skOf _ _ _ _ _ := hb
      simp only [skOf, List.mem_append] at hb
      rcases hb with (((h | h) | h) | h) | h
      · exact hx.2 b (List.mem_of_mem_take h)
      · exact hx.2 b (List.mem_of_mem_drop h)
      · exact ht.2 b h
      · exact packed_bytes _ _ _ _ b h
      · exact packed_bytes _ _ _ _ b h

theorem keygen_noCoin (ξ : Bytes) : NoCoin (keygen ξ) := by
  refine (Lang.hash_noCoin ..).bind fun x => (Orc.expandA_noCoin _).bind fun A =>
    (Orc.noCoin_mapM (fun _ => Lang.hash_noCoin ..) _).bind fun ss => ?_
  dsimp only
  split
  · trivial
  · exact (Lang.hash_noCoin ..).bind fun _ => trivial
theorem budget_list {α β : Type} {f : α → Orc β} {k : Nat} (h : ∀ a, Budget (fun _ => 1) (f a) k) (n : Nat) (g : Nat → α) :
    Budget (fun _ => 1) ((List.range n).mapM fun r => f (g r)) (k * n) := by
  have := Orc.budget_mapM (c := fun _ => 1) (f := fun r => f (g r)) (fun r => h _) (List.range n)
  rwa [List.length_range] at this
theorem keygen_budget (ξ : Bytes) : Budget (fun _ => 1) (keygen ξ) 1019 := by
  refine (Orc.budget_hash _ _ 128).bind (m := 1017) fun x => (Orc.expandA_budget _).bind (m := 121) fun A =>
    (budget_list (f := fun z => hash .shake256 z 512) (fun z => Orc.budget_hash _ z 512) 15 _).bind (m := 1) fun ss => ?_
  dsimp only
  split
  · trivial
  · exact (Orc.budget_one _ (Nat.le_refl _)).bind (m := 0) fun _ => trivial
theorem upTo_budget {Q A α : Type} {c : Q → Nat} (stops : α → Bool) {f : Nat → Prog Q A α} {k : Nat} (h : ∀ κ, Budget c (f κ) k)
    (n κ : Nat) : Budget c (upTo stops f n κ) (k * n) := by
  induction n generalizing κ with
  | zero => trivial
  | succ n ih =>
    refine ((h κ).bind (m := k * n) fun p => ?_).mono (by rw [Nat.mul_succ]; omega)
    split
    · trivial
    · exact Orc.budget_map (ih _) _
theorem pass_budget (A s t μ ρ κ) : Budget (fun _ => 1) (pass A s t μ ρ κ) 77 := by
  have m : Budget (fun _ => 1) (mask ρ κ) 70 :=
    (budget_list (f := fun z => hash .shake256 z 640) (fun z => Orc.budget_hash _ z 640) 7 _).bind (m := 0) fun _ => trivial
  exact m.bind (m := 7) fun y => (Orc.budget_one _ (by decide)).bind (m := 6) fun ct =>
    (Orc.sampleInBall_budget _).bind (m := 0) fun _ => trivial
theorem signMu_budget (q : Bool) (sk μ rnd : Bytes) : Budget (fun _ => 1) (signMu q sk μ rnd) 79745 := by
  refine (Orc.expandA_budget _).bind (m := 78849) fun A => ?_
  split
  · trivial
  · exact (Orc.budget_one _ (Nat.le_refl _)).bind (m := 78848) fun ρ =>
      (upTo_budget _ (fun κ => pass_budget _ _ _ _ _ κ) 1024 0).bind (m := 0) fun _ => trivial
theorem sign_budget (q x : Bool) (sk M rnd : Bytes) : Budget (fun _ => 1) (sign q x sk M rnd) (2 ^ 17) := by
  unfold sign
  split
  · split
    · exact (signMu_budget ..).mono (by decide)
    · trivial
  · split
    · trivial
    · exact ((Orc.budget_one _ (Nat.le_refl _)).bind fun μ => signMu_budget q sk μ rnd).mono (by decide)
/-- The queries of one command. -/
def work (c : Cmd) : Nat := c.isXof + 2 ^ 17 * (c.isMake + c.isSign)
theorem step_budget (w : World) (c : Cmd) : Budget (fun _ => 1) (step exec w c) (work c) := by
  cases c with
  | xof p => exact ⟨Nat.le_refl 1, fun _ => trivial⟩
  | make => exact fun ξ _ => Orc.budget_map ((keygen_budget _).mono (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)) _
  | sign g q x msg rnd =>
    simp only [step]
    split
    · exact Orc.budget_map ((sign_budget ..).mono (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)) _
    · trivial
  | expose g => trivial
  | again g =>
    simp only [step]
    split
    · exact Orc.budget_map ((keygen_budget _).mono (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)) _
    · trivial
theorem step1_budget (w : World) (c : Cmd) : Budget (fun _ => 1) (step1 w c) (work c) := by
  unfold step1
  split
  · split
    · exact step_budget ..
    · trivial
  · exact budget_fail _ _
  · exact budget_fail _ _
  · exact step_budget ..
/-- No command sets the flag; make adds at most a key, sign at most an entry of the log. -/
theorem step_rets (w : World) (c : Cmd) : Rets (fun r => r.2.fault = w.fault ∧ r.2.keys.length = w.keys.length + c.isMake ∧
    r.2.log.length ≤ w.log.length + c.isSign ∧ ∀ g ∈ w.exposed, g ∈ r.2.exposed) (step exec w c) := by
  cases c with
  | xof p => exact fun _ => ⟨rfl, rfl, Nat.le_refl _, fun _ a => a⟩
  | expose g => exact ⟨rfl, rfl, Nat.le_refl _, fun _ a => List.mem_cons_of_mem _ a⟩
  | again g =>
    simp only [step]
    split
    · exact (keygen_fine _).map fun l h => ⟨by simp only [h.1.1, Bool.or_false], rfl, Nat.le_succ _, fun _ a => a⟩
    · exact ⟨rfl, rfl, Nat.le_succ _, fun _ a => a⟩
  | make =>
    exact fun ξ _ => (keygen_fine _).map fun l h =>
      ⟨by simp only [h.1.1, Bool.or_false], List.length_append, Nat.le_refl _, fun _ a => a⟩
  | sign g q x msg rnd =>
    simp only [step]
    split
    · exact (sign_calm ..).map fun l h => ⟨by simp only [h.1, Bool.or_false], rfl, Nat.le_refl _, fun _ a => a⟩
    · exact ⟨rfl, rfl, Nat.le_succ _, fun _ a => a⟩
theorem step1_rets (w : World) (c : Cmd) : Rets (fun r => r.2.fault = w.fault ∧ r.2.log.length ≤ w.log.length + c.isSign) (step1 w c) := by
  unfold step1
  split
  · split
    · exact (step_rets ..).mono fun _ h => ⟨h.1, h.2.2.1⟩
    · exact ⟨rfl, Nat.le_refl _⟩
  · exact Cover.rets_fail _
  · exact Cover.rets_fail _
  · exact (step_rets ..).mono fun _ h => ⟨h.1, h.2.2.1⟩
end MlDsa.Signer.Join
