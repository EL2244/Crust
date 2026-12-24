import Seed.Witness.SessionSteps
import Seed.Witness.Run
/-! # A log that carries posts between processes, in the game and in its variants -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}

variable (w Y) in
/-- A variant of the game has another round or counts more posts. It does all that the game does. -/
structure Variant where
  rd : Env p w.τ → Member p w.τ → Inbox p w.τ → Out p w.τ
  cnt : w.Draws Y → w.State → Pr → F → Body p w.τ → Prop
  rd_ext : ∀ e m x o, round w.plan e m x = some o → rd e m x = some o
  cnt_ext : ∀ z σ π j b, Counts z σ π j b → cnt z σ π j b
/-- The state after process π moved to m with the post y. -/
def put (σ : w.State) (π : Pr) (m : Member p w.τ) (y : Post p w.τ) : w.State := { σ with
  mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
  record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
    some (m.counted, m.files) else σ.record r }
namespace Variant
variable (g : Variant Y w) (rule : w.Rule) (real : Bool) (z : w.Draws Y)
def out (σ : w.State) (π : Pr) (x : Inbox p w.τ) : Out p w.τ :=
  if p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather) then
    g.rd (w.env z π) (σ.mem π) fun j => (x j).filter fun y => g.cnt z σ π j y.1 else none
def host : (x : w.Call) → w.State → x.Reply Y × w.State
  | .round π x, σ => ((g.out z σ π x).map (·.2), match g.out z σ π x with | some (m, y) => put σ π m y | none => σ)
  | x, σ => (reply z σ real (step z σ rule x) x, step z σ rule x)
def play (𝒜 : w.Adversary Y α) (E : α → w.Draws Y → w.State → Prop) : ℝ := chance (g.host rule real) {} 𝒜 E
end Variant
variable (w Y) in
/-- The game itself. -/
def same : Variant Y w := ⟨round w.plan, Counts, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
theorem play_same (rule : w.Rule) (real : Bool) (𝒜 : w.Adversary Y α) (E : α → w.Draws Y → w.State → Prop) :
    play rule real 𝒜 E = (same Y w).play rule real 𝒜 E := by
  unfold play Variant.play
  congr 1
  funext z x σ
  cases x with
  | round π x =>
    have e : (same Y w).out z σ π x = out z σ π x := rfl
    simp only [Variant.host, reply, step, e]
    rcases out z σ π x with _ | ⟨m, y⟩
    · rfl
    · refine Prod.ext rfl ?_
      simp only [put]
  | _ => rfl

variable (proc : F → Pr)
/-- The posts that the adversary holds, the newest of each party. -/
abbrev Held (w : Frame p Pr A K G Col k) := F → Option (Post p w.τ)
/-- The posts of the parties in T, as the member at j gets them. -/
def deliver (a : Held w) (T : Finset F) (j : F) : Inbox p w.τ :=
  fun i => if i ∈ T then (a i).map fun y => (y.2.1, y.2.2.1 j, y.2.2.2 j) else none
def sweep (x : F → Inbox p w.τ) : List F → Held w → (Held w → w.Adversary Y α) → w.Adversary Y α
  | [], a, k => k a
  | j :: L, a, k => .ask (.round (proc j) (x j)) fun y => sweep x L (Function.update a j y) k
/-- Each party j in L takes a round on the posts of the parties in T j. -/
def stage (L : Finset F) (T : F → Finset F) (k : Held w → w.Adversary Y α) (a : Held w) : w.Adversary Y α :=
  sweep proc (fun j => deliver a (T j) j) L.toList a k
theorem stage_calls {mark : w.Call → Bool} (hm : ∀ π x, mark (.round π x) = false) {n : ℕ}
    {k : Held w → w.Adversary Y α} (hk : ∀ a, (k a).Calls mark n) (L T a) : (stage proc L T k a).Calls mark n := by
  unfold stage
  generalize (fun j => deliver a (T j) j) = x
  induction L.toList generalizing a with
  | nil => exact hk a
  | cons j L ih => exact ⟨by simp [hm], fun y => by rw [hm]; exact ih _⟩

variable {proc} {g : Variant Y w} {rule : w.Rule} {real : Bool} {z : w.Draws Y} {σ σ' : w.State}
theorem counts_mono {π : Pr} {j b} (h1 : σ'.mem π = σ.mem π) (h2 : σ'.book = σ.book) (h3 : σ.log ⊆ σ'.log)
    (h : Counts z σ π j b) : Counts z σ' π j b := by
  unfold Counts Signed at *
  rw [h1, h2]
  split_ifs at h ⊢
  · exact ⟨h.1, h.2.imp id fun ⟨ρ, a1, a2, a3⟩ => ⟨ρ, a1, a2, h3 a3⟩⟩
  · obtain ⟨x, hx, h⟩ := h
    exact ⟨x, hx, fun ρ e => (h ρ e).imp id fun a => ⟨a.1, h3 a.2⟩⟩

variable (proc) in
/-- σ' follows σ by one round of each party in L, to the state m j with the post y j. -/
structure Next (σ σ' : w.State) (L : List F) (m : F → Member p w.τ) (y : F → Post p w.τ) : Prop where
  book : σ'.book = σ.book
  fixed : σ'.fixed = σ.fixed
  mem : ∀ j ∈ L, σ'.mem (proc j) = m j
  rest : ∀ π, (∀ j ∈ L, π ≠ proc j) → σ'.mem π = σ.mem π
  log : σ.log ⊆ σ'.log
  new : ∀ j ∈ L, (proc j, (y j).1, (y j).2.1) ∈ σ'.log
  keep : ∀ r D, σ.record r = some D → σ'.record r = some D
  set : ∀ j ∈ L, (m j).passed → σ'.record (w.attempt (proc j), (m j).joins) ≠ none
  from' : ∀ r D, σ'.record r = some D → σ.record r = some D ∨
    ∃ j ∈ L, (m j).passed ∧ D = ((m j).counted, (m j).files)

theorem Next.none {L m y} (h : Next proc σ σ' L m y) (h0 : ∀ r, σ.record r = none) (hp : ∀ j, (m j).passed = false)
    (r : w.τ.Run) : σ'.record r = none := by
  rcases e : σ'.record r with _ | D
  · rfl
  · rcases h.from' r D e with e | ⟨j, -, e, -⟩
    · simp [h0] at e
    · simp [hp] at e

theorem sweep_runs {x : F → Inbox p w.τ} {m : F → Member p w.τ} {y : F → Post p w.τ} :
    ∀ (L : List F) (σ : w.State), L.Nodup → σ.book = {} → (∀ j ∈ L, w.point (proc j) = j) →
      (∀ j ∈ L, round w.plan (w.env z (proc j)) (σ.mem (proc j)) (x j) = some (m j, y j)) →
      (∀ j ∈ L, ∀ i b, x j i = some b → Counts z σ (proc j) i b.1) →
      ∃ σ', Next proc σ σ' L m y ∧ ∀ a (k : Held w → w.Adversary Y α) r,
        Runs (g.host rule real z) (k fun i => if i ∈ L then some (y i) else a i) σ' r →
          Runs (g.host rule real z) (sweep proc x L a k) σ r
  | [], σ, _, _, _, _, _ => ⟨σ, ⟨rfl, rfl, by simp, fun _ _ => rfl, List.Subset.refl _, by simp, fun _ _ h => h,
      by simp, fun _ _ h => .inl h⟩, fun a k r h => by simpa [sweep] using h⟩
  | j :: L, σ, hn, hb, hp, hr, hc => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    have ne : ∀ i ∈ L, proc i ≠ proc j := fun i hi e =>
      hj ((hp j (by simp)).symm.trans ((congrArg w.point e).symm.trans (hp i (by simp [hi]))) ▸ hi)
    have ho : g.out z σ (proc j) (x j) = some (m j, y j) := by
      rw [Variant.out, if_pos (by simp [hb])]
      refine g.rd_ext _ _ _ _ ((congrArg _ (funext fun i => ?_)).trans (hr j (by simp)))
      rcases e : x j i with _ | b
      · rfl
      · simp [Option.filter, g.cnt_ext _ _ _ _ _ (hc j (by simp) i b e)]
    have hm : ∀ i ∈ L, (put σ (proc j) (m j) (y j)).mem (proc i) = σ.mem (proc i) := fun i hi =>
      Function.update_of_ne (ne i hi) _ _
    have hk : ∀ r D, σ.record r = some D → (put σ (proc j) (m j) (y j)).record r = some D := fun r D e => by
      simp [put, e]
    obtain ⟨σ', h, hrun⟩ := sweep_runs L (put σ (proc j) (m j) (y j)) hn hb (fun i hi => hp i (by simp [hi]))
      (fun i hi => by rw [hm i hi]; exact hr i (by simp [hi]))
      fun i hi i' b e => counts_mono (hm i hi) rfl (List.subset_cons_self _ _) (hc i (by simp [hi]) i' b e)
    refine ⟨σ', ⟨h.book, h.fixed, fun i hi => ?_, fun π hπ => ?_, List.Subset.trans (List.subset_cons_self _ _) h.log,
      fun i hi => ?_, fun r D e => h.keep r D (hk r D e), fun i hi hpass => ?_, fun r D e => ?_⟩, fun a k r hh => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [h.rest _ fun i' hi' => (ne i' hi').symm]; simp [put]
      · exact h.mem i hi
    · rw [h.rest π fun i hi => hπ i (by simp [hi])]
      exact Function.update_of_ne (hπ j (by simp)) _ _
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact h.log List.mem_cons_self
      · exact h.new i hi
    · rcases List.mem_cons.1 hi with rfl | hi
      · rcases e : σ.record (w.attempt (proc i), (m i).joins) with _ | D
        · rw [h.keep _ ((m i).counted, (m i).files) (by simp [put, hpass, e])]; simp
        · rw [h.keep _ D (hk _ D e)]; simp
      · exact h.set i hi hpass
    · rcases h.from' r D e with e | ⟨i, hi, e⟩
      · simp only [put] at e
        split_ifs at e with hc
        · exact .inr ⟨j, by simp, hc.1, (Option.some.inj e).symm⟩
        · exact .inl e
      · exact .inr ⟨i, by simp [hi], e⟩
    · refine Runs.ask ?_
      simp only [Variant.host, ho, Option.map_some]
      refine hrun _ k r ?_
      convert hh using 3 with i
      by_cases e : i = j
      · subst e; simp
      · simp [e]

variable (proc) in
/-- The processes of the parties in M hold the states m, no other has started, and the held posts are signed. -/
structure Net (M : Finset F) (σ : w.State) (a : Held w) (m : F → Member p w.τ) : Prop where
  book : σ.book = {}
  fixed : σ.fixed = []
  mem : ∀ j ∈ M, σ.mem (proc j) = m j
  rest : ∀ π, (∀ j ∈ M, π ≠ proc j) → σ.mem π = {}
  log : ∀ i y, a i = some y → (proc i, y.1, y.2.1) ∈ σ.log
variable (w proc) in
/-- The join list of the parties in M. -/
def joinsOf (M : Finset F) : Joins (F := F) w.τ := fun j => if j ∈ M then some (w.keys (proc j)) else none

variable {M : Finset F} {s : S} {a : Held w} {m : F → Member p w.τ}
theorem stage_runs (hp : ∀ j ∈ M, w.attempt (proc j) = s ∧ w.point (proc j) = j) (hM : M ⊆ p.committee s)
    (h : Net proc M σ a m) {L : Finset F} {T : F → Finset F} (hL : L ⊆ M) (hT : ∀ j ∈ L, T j ⊆ M)
    {m' : F → Member p w.τ} {y : F → Post p w.τ}
    (hr : ∀ j ∈ L, round w.plan (w.env z (proc j)) (m j) (deliver a (T j) j) = some (m' j, y j))
    (hc : ∀ j ∈ L, ∀ i ∈ T j, ∀ b, a i = some b → b.1 = context w.plan (w.env z (proc j)) (m j) ∧
      ((m j).last = some .join ∨ (m j).joins = joinsOf w proc M)) :
    ∃ σ', Net proc M σ' (fun i => if i ∈ L then some (y i) else a i) (fun j => if j ∈ L then m' j else m j) ∧
      Next proc σ σ' L.toList m' y ∧ ∀ (k : Held w → w.Adversary Y α) r,
        Runs (g.host rule real z) (k fun i => if i ∈ L then some (y i) else a i) σ' r →
          Runs (g.host rule real z) (stage proc L T k a) σ r := by
  obtain ⟨σ', hn, hrun⟩ := sweep_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) (proc := proc)
    (x := fun j => deliver a (T j) j) (m := m') (y := y) L.toList σ L.nodup_toList h.book
    (fun j hj => (hp j (hL (mem_toList.1 hj))).2)
    (fun j hj => by rw [h.mem j (hL (mem_toList.1 hj))]; exact hr j (mem_toList.1 hj)) fun j hj i b e => by
      have hj := mem_toList.1 hj
      simp only [deliver] at e
      split_ifs at e with hi
      obtain ⟨c, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨c1, c2⟩ := hc j hj i hi c e1
      have hi' := hT j hj hi
      have hl := h.log i c e1
      unfold Counts
      rw [h.mem j (hL hj)]
      split_ifs with hlast
      · rw [(hp j (hL hj)).1]
        refine ⟨hM hi', .inr ⟨proc i, (hp i hi').1, (hp i hi').2, ?_⟩⟩
        rw [c1, context, hlast] at hl
        exact (hp j (hL hj)).1 ▸ hl
      · rw [c2.resolve_left hlast]
        refine ⟨w.keys (proc i), if_pos hi', fun ρ e => .inr ?_⟩
        obtain rfl : proc i = ρ := Sum.inl.inj e
        exact ⟨(hp i hi').2, c1 ▸ hl⟩
  refine ⟨σ', ⟨hn.book.trans h.book, hn.fixed.trans h.fixed, fun j hj => ?_, fun π hπ => ?_, fun i c e => ?_⟩, hn,
    fun k r hh => hrun a k r (by simpa only [mem_toList] using hh)⟩
  · split_ifs with hj'
    · exact hn.mem j (mem_toList.2 hj')
    · rw [hn.rest _ fun i hi e => hj' ?_, h.mem j hj]
      have hi := mem_toList.1 hi
      exact (hp i (hL hi)).2.symm.trans ((congrArg w.point e).symm.trans (hp j hj).2) ▸ hi
  · rw [hn.rest π fun j hj => hπ j (hL (mem_toList.1 hj)), h.rest π hπ]
  · split_ifs at e with hi
    · exact Option.some.inj e ▸ hn.new i (mem_toList.2 hi)
    · exact hn.log (h.log i c e)
end Seed.Witness.Session
