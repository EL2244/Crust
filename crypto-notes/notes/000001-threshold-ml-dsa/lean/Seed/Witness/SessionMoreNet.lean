import Seed.Witness.SessionPlays
/-! # Rounds from any state, beside corrupt members, under any host that plays rounds as the game does -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {z : w.Draws Y} {σ₀ σ σ' : w.State} {L M : Finset F} {s : S}
  {H : (x : w.Call) → w.State → x.Reply Y × w.State}

/-- The host of the game. -/
def game (rule : w.Rule) (real : Bool) (z : w.Draws Y) : (x : w.Call) → w.State → x.Reply Y × w.State :=
  fun x σ => (reply z σ real (step z σ rule x) x, step z σ rule x)
/-- A rule for rounds. -/
abbrev Rd (w : Frame p Pr A K G Col k) := Env p w.τ → Member p w.τ → Inbox p w.τ → Out p w.τ
def outBy (rd : Rd w) (z : w.Draws Y) (σ : w.State) (π : Pr) (x : Inbox p w.τ) : Out p w.τ :=
  if p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather) then
    rd (w.env z π) (σ.mem π) fun j => (x j).filter fun y => Counts z σ π j y.1 else none
/-- The game with the rule rd for rounds. -/
def gameBy (rd : Rd w) (rule : w.Rule) (real : Bool) (z : w.Draws Y) : (x : w.Call) → w.State → x.Reply Y × w.State
  | .round π x, σ => ((outBy rd z σ π x).map (·.2),
      match outBy rd z σ π x with | some (m, y) => put σ π m y | none => σ)
  | x, σ => game rule real z x σ
variable (z H) in
def HostsBy (rd : Rd w) : Prop :=
  ∀ π x σ m y, outBy rd z σ π x = some (m, y) → H (.round π x) σ = (some y, put σ π m y)
variable (z H) in
/-- The host plays rounds as the game does, but that a member ends with φ t in the place of the table t. -/
def Hosts (φ : w.τ.Root → w.τ.Root := id) : Prop := (∀ t, (φ t).s = t.s ∧ (φ t).run = t.run) ∧ ∃ rd, HostsBy z H rd ∧
  (∀ e m x m' y, round w.plan e m x = some (m', y) → m'.last ≠ some .show → rd e m x = some (m', y)) ∧
  ∀ e m x t, m.last = some .gather → round w.plan e m x =
      some ({ m with last := some .show, table := some t }, .sid e.s, .show t, fun _ => none, fun _ => none) →
    rd e m x = some ({ m with last := some .show, table := some (φ t) }, .sid e.s, .show (φ t), fun _ => none,
      fun _ => none)
theorem hosts_game (rule real) : Hosts z (game rule real z) :=
  ⟨fun _ => ⟨rfl, rfl⟩, round w.plan, fun π x σ m y h => by
    simp only [game, reply, step, show out z σ π x = _ from h, put, Option.map_some],
    fun _ _ _ _ _ h _ => h, fun _ _ _ _ _ h => h⟩
theorem hosts_of {H' φ} (h : Hosts z H φ) (e : ∀ π x σ, H' (.round π x) σ = H (.round π x) σ) : Hosts z H' φ := by
  obtain ⟨h0, rd, h1, h2⟩ := h
  exact ⟨h0, rd, fun π x σ m y c => (e π x σ).trans (h1 π x σ m y c), h2⟩
theorem hostsBy_gameBy (rd : Rd w) (rule real) : HostsBy z (gameBy rd rule real z) rd := fun π x σ m y h => by
  simp only [gameBy, h, Option.map_some]

theorem still_none {L m y} {r : w.τ.Run} (h : Next proc σ σ' L m y) (h0 : σ.record r = none)
    (hp : ∀ j ∈ L, (m j).passed = false) : σ'.record r = none := by
  rcases e : σ'.record r with _ | D
  · rfl
  · rcases h.from' r D e with e | ⟨j, hj, e, -⟩
    · simp [h0] at e
    · simp [hp j hj] at e

theorem sweep_from {rd : Rd w} (hH : HostsBy z H rd) {x : F → Inbox p w.τ} {m : F → Member p w.τ} {y : F → Post p w.τ} :
    ∀ (L : List F) (σ : w.State), L.Nodup → (∀ j ∈ L, w.point (proc j) = j) →
      (∀ j ∈ L, p.party (w.attempt (proc j)) j ∉ σ.book.corrupt ∧ proc j ∉ σ.book.wiped) →
      (∀ j ∈ L, rd (w.env z (proc j)) (σ.mem (proc j)) (x j) = some (m j, y j)) →
      (∀ j ∈ L, ∀ i b, x j i = some b → Counts z σ (proc j) i b.1) →
      ∃ σ', Next proc σ σ' L m y ∧
        (∀ r, (∀ j ∈ L, (m j).passed → r ≠ (w.attempt (proc j), (m j).joins)) → σ'.record r = σ.record r) ∧
        ∀ a (k : Held w → w.Adversary Y α) r,
          Runs H (k fun i => if i ∈ L then some (y i) else a i) σ' r → Runs H (sweep proc x L a k) σ r
  | [], σ, _, _, _, _, _ => ⟨σ, ⟨rfl, rfl, by simp, fun _ _ => rfl, List.Subset.refl _, by simp, fun _ _ h => h,
      by simp, fun _ _ h => .inl h⟩, fun _ _ => rfl, fun a k r h => by simpa [sweep] using h⟩
  | j :: L, σ, hn, hp, hb, hr, hc => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    have ne : ∀ i ∈ L, proc i ≠ proc j := fun i hi e =>
      hj ((hp j (by simp)).symm.trans ((congrArg w.point e).symm.trans (hp i (by simp [hi]))) ▸ hi)
    have ho : outBy rd z σ (proc j) (x j) = some (m j, y j) := by
      rw [outBy, if_pos ⟨by rw [hp j (by simp)]; exact (hb j (by simp)).1, .inl (hb j (by simp)).2⟩]
      refine (congrArg _ (funext fun i => ?_)).trans (hr j (by simp))
      rcases e : x j i with _ | b
      · rfl
      · simp [Option.filter, hc j (by simp) i b e]
    have hm : ∀ i ∈ L, (put σ (proc j) (m j) (y j)).mem (proc i) = σ.mem (proc i) := fun i hi =>
      Function.update_of_ne (ne i hi) _ _
    have hk : ∀ r D, σ.record r = some D → (put σ (proc j) (m j) (y j)).record r = some D := fun r D e => by
      simp [put, e]
    obtain ⟨σ', h, hrec, hrun⟩ := sweep_from hH L (put σ (proc j) (m j) (y j)) hn (fun i hi => hp i (by simp [hi]))
      (fun i hi => hb i (by simp [hi])) (fun i hi => by rw [hm i hi]; exact hr i (by simp [hi]))
      fun i hi i' b e => counts_mono (hm i hi) rfl (List.subset_cons_self _ _) (hc i (by simp [hi]) i' b e)
    refine ⟨σ', ⟨h.book, h.fixed, fun i hi => ?_, fun π hπ => ?_, List.Subset.trans (List.subset_cons_self _ _) h.log,
      fun i hi => ?_, fun r D e => h.keep r D (hk r D e), fun i hi hpass => ?_, fun r D e => ?_⟩,
      fun r e => ?_, fun a k r hh => ?_⟩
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
    · rw [hrec r fun i hi => e i (by simp [hi])]
      exact if_neg fun c => e j (by simp) c.1 c.2.1
    · refine Runs.ask ?_
      rw [hH _ _ _ _ _ ho]
      refine hrun _ k r ?_
      convert hh using 3 with i
      by_cases e : i = j
      · subst e; simp
      · simp [e]

variable (w proc L M s) in
/-- The parties in M are on the join list. Those in L, T or more, are honest, and the others are corrupt and exposed. -/
structure Crew (b : w.Book) : Prop where
  proc' : ∀ j ∈ M, w.attempt (proc j) = s ∧ w.point (proc j) = j
  sub : M ⊆ p.committee s
  part : L ⊆ M
  many : p.T s ≤ #L
  free : ∀ j ∈ L, p.party s j ∉ b.corrupt ∧ proc j ∉ b.wiped
  bad : ∀ j ∈ M, j ∉ L → p.party s j ∈ b.corrupt ∧ proc j ∈ b.exposed
theorem Crew.team {b} (h : Crew w proc L M s b) : Team w proc M s :=
  ⟨h.proc', h.sub, h.many.trans (card_le_card h.part)⟩
variable (proc L M σ₀) in
/-- Since σ₀ the processes of L alone have moved, to the states m, and the held posts of L are signed. -/
structure Since (σ : w.State) (a : Held w) (m : F → Member p w.τ) : Prop where
  book : σ.book = σ₀.book
  fixed : σ.fixed = σ₀.fixed
  mem : ∀ j ∈ L, σ.mem (proc j) = m j
  rest : ∀ π, (∀ j ∈ L, π ≠ proc j) → σ.mem π = σ₀.mem π
  keep : ∀ r D, σ₀.record r = some D → σ.record r = some D
  only : ∀ r : w.τ.Run, r.2 ≠ joinsOf w proc M → σ.record r = σ₀.record r
  old : σ₀.log ⊆ σ.log
  log : ∀ i ∈ L, ∀ y, a i = some y → (proc i, y.1, y.2.1) ∈ σ.log

variable (proc L) in
/-- The adversary adds the posts of corrupt parties by f, and each party in L takes a round on the posts of T. -/
def go (T : Finset F) (f : Held w → Held w) (k : Held w → w.Adversary Y α) (a : Held w) : w.Adversary Y α :=
  stage proc L (fun _ => T) (fun a' => k fun i => if i ∈ L then a' i else none) (f a)
theorem go_calls {mark : w.Call → Bool} (hm : ∀ π x, mark (.round π x) = false) {n : ℕ}
    {k : Held w → w.Adversary Y α} (hk : ∀ a, (k a).Calls mark n) (T f a) : (go proc L T f k a).Calls mark n :=
  stage_calls _ hm (fun _ => hk _) _ _ _
theorem go_by {rd : Rd w} (hH : HostsBy z H rd) (h : Crew w proc L M s σ₀.book) {a m}
    (hn : Since proc σ₀ L M σ a m) {T : Finset F}
    (hT : T ⊆ M) {f : Held w → Held w} (hf : ∀ i ∈ L, f a i = a i) {m' : F → Member p w.τ} {y : F → Post p w.τ}
    (hr : ∀ j ∈ L, rd (w.env z (proc j)) (m j) (deliver (f a) T j) = some (m' j, y j))
    (hc : ∀ j ∈ L, ∀ i ∈ L, ∀ b, a i = some b → b.1 = context w.plan (w.env z (proc j)) (m j))
    (hj : ∀ j ∈ L, (m j).last = none ∧ (∀ i, f a i = none) ∧ (m' j).passed = false ∨
      (m j).last = some .join ∧ (m' j).passed = false ∨
      (m j).joins = joinsOf w proc M ∧ (m' j).joins = joinsOf w proc M) :
    ∃ σ', Since proc σ₀ L M σ' (each L y) m' ∧ Next proc σ σ' L.toList m' y ∧ ∀ (k : Held w → w.Adversary Y α) r,
      Runs H (k (each L y)) σ' r → Runs H (go proc L T f k a) σ r := by
  have hp := fun j hj => h.proc' j (h.part hj)
  obtain ⟨σ', hx, hrec, hrun⟩ := sweep_from (α := α) (proc := proc) hH (x := fun j => deliver (f a) T j)
    (m := m') (y := y) L.toList σ L.nodup_toList (fun j hj => (hp j (mem_toList.1 hj)).2)
    (fun j hj => by rw [(hp j (mem_toList.1 hj)).1, hn.book]; exact h.free j (mem_toList.1 hj))
    (fun j hj => by rw [hn.mem j (mem_toList.1 hj)]; exact hr j (mem_toList.1 hj)) fun j hj' i b e => by
      have hj' := mem_toList.1 hj'
      simp only [deliver] at e
      split_ifs at e with hi
      obtain ⟨c, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      have hi' := hT hi
      unfold Counts
      rw [hn.mem j hj']
      split_ifs with hlast
      · rw [(hp j hj').1]
        refine ⟨h.sub hi', ?_⟩
        by_cases hL : i ∈ L
        · rw [hf i hL] at e1
          have hl := hn.log i hL c e1
          rw [hc j hj' i hL c e1, context, hlast] at hl
          exact .inr ⟨proc i, (hp i hL).1, (hp i hL).2, (hp j hj').1 ▸ hl⟩
        · exact .inl (hn.book ▸ (h.bad i hi' hL).1)
      · rcases hj j hj' with c0 | c0 | c0
        · rw [c0.2.1] at e1; cases e1
        · exact absurd c0.1 hlast
        rw [c0.1]
        refine ⟨w.keys (proc i), if_pos hi', fun ρ e => ?_⟩
        obtain rfl : proc i = ρ := Sum.inl.inj e
        by_cases hL : i ∈ L
        · rw [hf i hL] at e1
          exact .inr ⟨(hp i hL).2, hc j hj' i hL c e1 ▸ hn.log i hL c e1⟩
        · exact .inl (hn.book ▸ (h.bad i hi' hL).2)
  refine ⟨σ', ⟨hx.book.trans hn.book, hx.fixed.trans hn.fixed, fun j hj => hx.mem j (mem_toList.2 hj),
    fun π hπ => ?_, fun r D e => hx.keep r D (hn.keep r D e), fun r e => ?_, List.Subset.trans hn.old hx.log,
    fun i hi c e => ?_⟩, hx,
    fun k r hh => hrun _ _ r ?_⟩
  · rw [hx.rest π fun j hj => hπ j (mem_toList.1 hj), hn.rest π hπ]
  · rw [hrec r fun j hj' c e' => e ?_, hn.only r e]
    have hj' := mem_toList.1 hj'
    rcases hj j hj' with c0 | c0 | c0
    · simp [c0.2.2] at c
    · simp [c0.2] at c
    · rw [e']
      exact c0.2
  · rw [each, if_pos hi] at e
    exact Option.some.inj e ▸ hx.new i (mem_toList.2 hi)
  · convert hh using 3 with i
    simp only [mem_toList, each]
    split_ifs <;> rfl
theorem go_runs {φ} (hH : Hosts z H φ) (h : Crew w proc L M s σ₀.book) {a m} (hn : Since proc σ₀ L M σ a m)
    {T : Finset F} (hT : T ⊆ M) {f : Held w → Held w} (hf : ∀ i ∈ L, f a i = a i) {m' : F → Member p w.τ}
    {y : F → Post p w.τ}
    (hr : ∀ j ∈ L, round w.plan (w.env z (proc j)) (m j) (deliver (f a) T j) = some (m' j, y j))
    (hc : ∀ j ∈ L, ∀ i ∈ L, ∀ b, a i = some b → b.1 = context w.plan (w.env z (proc j)) (m j))
    (hj : ∀ j ∈ L, (m j).last = none ∧ (∀ i, f a i = none) ∧ (m' j).passed = false ∨
      (m j).last = some .join ∧ (m' j).passed = false ∨
      (m j).joins = joinsOf w proc M ∧ (m' j).joins = joinsOf w proc M)
    (hq : ∀ j ∈ L, (m' j).last ≠ some .show := by intro _ _; exact nofun) :
    ∃ σ', Since proc σ₀ L M σ' (each L y) m' ∧ Next proc σ σ' L.toList m' y ∧ ∀ (k : Held w → w.Adversary Y α) r,
      Runs H (k (each L y)) σ' r → Runs H (go proc L T f k a) σ r := by
  obtain ⟨-, rd, h1, h2, -⟩ := hH
  exact go_by h1 h hn hT hf (fun j hj => h2 _ _ _ _ _ (hr j hj) (hq j hj)) hc hj
end Seed.Witness.Session
