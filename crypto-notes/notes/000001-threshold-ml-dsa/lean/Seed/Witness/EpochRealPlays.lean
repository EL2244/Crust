import Seed.Witness.EpochRealSession
/-! # Starts and refusals after an honest session, and a forged post -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.KeysSim
open Seed.Epoch.Frame (Only)
open Seed.Session.Frame (Safe Book)
variable {w : Seed.EpochReal.World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws}
  {e : w.KeysDraws} {proc : Zp → w.Pr} {s : w.S} {N B : ℕ} {ε η : ℝ} {σ : w.State} {u : w.R} {j : Zp}

theorem play_sure {𝒜 : w.Adversary} {E : Bool → w.KeysDraws → w.State → Prop} (h : ∀ ψ d e, ∃ r,
    Runs (whole seeds (phaseKeys ψ) ψ d e) 𝒜 ((none, false), [], {}) r ∧ E r.1 e r.2.2) : play seeds 𝒜 E = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  obtain ⟨r, a, b⟩ := h y.1.1 y.1.2 y.2
  exact ⟨((r.1, r.2.1.2), r.2.2), runs_bind (runs_serve (only_front (o := fun _ => True) (fun _ _ => trivial) ·
    fun _ _ => trivial) a) (Runs.ret ..), iff_true_intro b⟩
/-- A party that is listed with a key of the adversary's counts as exposed. -/
theorem foreign_exposed {r : w.Run} {ek v} (h1 : j ∈ parties r) (h2 : r.2 j = some (ek, .inr v)) (X) :
    j ∈ (fr d).exposedIn X r := Uq.mem_filter'.2 ⟨h1, _, h2, fun ⟨_, _, _, _, a⟩ => nomatch congrArg Prod.snd a⟩
theorem exposed_stays {g : Phase.Host Zp w.τ} (L : List (Phase.Act Zp w.τ))
    (hL : ∀ a ∈ L, a matches .corrupt _ | .erase _) {t : Phase.Scene Zp w.τ} (h : j ∈ t.exposed) :
    j ∈ (L.foldl g.step t).exposed := by
  induction L generalizing t with
  | nil => exact h
  | cons a L ih =>
    refine ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) ?_
    have := hL a List.mem_cons_self
    cases a <;> cases this
    · simp only [Phase.Host.step]
      split_ifs <;> simp [h]
    · exact h
/-- If one listed party is exposed for tails, as one with a phase key of its own is, the phase reads it at its start. -/
theorem read_at_start {g : Phase.Host Zp w.τ} (h1 : j ∈ g.plan.committee) (h2 : j ∉ g.first) (h3 : 0 < g.limit)
    (a Y Z : Finset Zp) : j ∈ ((acts {j} Y Z).foldl g.step (.start a)).exposed := by
  rw [acts, toList_singleton, List.append_assoc, List.map_singleton, List.singleton_append, List.foldl_cons]
  refine exposed_stays _ (by
    simp only [List.mem_append, List.mem_map]
    rintro _ (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) <;> rfl) ?_
  simp [Phase.Host.step, h1, h2, h3]

/-- In any state in which the start is taken with j alone exposed, as a party with a phase key of its own is, the phase
reads j. -/
theorem foreign_read {r : w.Run} {n ek v Y Z} (h0 : σ.2.named = none) (h1 : parties r = w.keys.keys.base.committee)
    (h2 : w.p.f r.1 = w.f) (hm : w.mine r.1) (h3 : w.f < #{j ∈ parties r | (keeps pk d σ r j).isSome})
    (h4 : (st pk d σ).record r ≠ none)
    (h5 : (r, w.row u) ∈ ((st pk d σ).book.step Safe (.testTail r (w.row u))).tailTests) (hj : j ∈ parties r)
    (hv : r.2 j = some (ek, .inr v)) (h : Lists d (st pk d σ).book r {j} Y Z) (hl : 0 < w.keys.keys.limit) :
    j ∈ (whole seeds pk ψ d e (.start r u) ((none, n), σ)).2.2.2.keys.exposed := by
  obtain ⟨t, θ, a1, -, a3, a4, -⟩ := start_taken (seeds := seeds) (ψ := ψ) (e := e) (n := n) h0 h1 h2 hm h3 h4 h5 h
  rw [a1, a3]
  refine read_at_start (h1 ▸ hj) (fun a => (mem_sdiff.1 (a4.le a)).2 ?_) hl ..
  exact Uq.mem_filter'.2 ⟨hj, by rw [hv]; rfl⟩
section Players
variable (proc s u j) (s₀ : w.Sg) (c₀ : w.Rn)
/-- After the session the row's tail is shown, and the adversary tries to start the phase. -/
def afterShow : w.Adversary := opening proc s s₀ c₀ fun r => .ask (.seed (onGame (.tail r (w.row u)))) fun _ =>
  .ask (.start r u) .ret
/-- After the session j is corrupted, the phase starts, and the adversary asks for the seed of j's phase key. It says
whether the start was taken and the seed shown. -/
def afterCorrupt : w.Adversary := opening proc s s₀ c₀ fun r =>
  .ask (.seed (onGame (.corrupt (w.p.party s j)))) fun _ =>
    .ask (.start r u) fun b => .ask (.phaseSeed (proc j)) fun o => .ret (b && o.isSome)
/-- The same after j's second erasure. It says whether the start was taken and the seed refused. -/
def afterErase : w.Adversary := opening proc s s₀ c₀ fun r => .ask (.seed (onGame (.erase (proc j) true))) fun _ =>
  .ask (.seed (onGame (.corrupt (w.p.party s j)))) fun _ =>
    .ask (.start r u) fun b => .ask (.phaseSeed (proc j)) fun o => .ret (b && o.isNone)
end Players
variable (h : Able proc s N B ε η)
include h
theorem exposed_at {X : Finset w.Pr} {J : Finset Zp} (hJ : J ⊆ w.p.committee s)
    (hX : ∀ i ∈ w.p.committee s, proc i ∈ X ↔ i ∈ J) : (fr d).exposedIn X (runAt d proc s) = J := by
  ext i
  refine Uq.mem_filter'.trans ⟨fun ⟨hi, x, hx, a⟩ => ?_, fun hi => ⟨hJ hi, _, if_pos (hJ hi), ?_⟩⟩
  · cases (if_pos hi).symm.trans (Option.mem_def.1 hx)
    by_contra c
    exact a ⟨proc i, mt (hX i hi).1 c, (h.team.proc i hi).1, (h.team.proc i hi).2, rfl⟩
  · rintro ⟨π, a, -, -, b⟩
    cases Sum.inl.inj (congrArg Prod.snd b)
    exact a ((hX i (hJ hi)).2 hi)
theorem all_listed : parties (runAt d proc s) \ Seed.Session.dom (p := w.p) s (runAt d proc s).2 = ∅ :=
  eq_empty_of_forall_notMem fun _ a => (mem_sdiff.1 a).2 ((h.team' (d := d)).members.ge (mem_sdiff.1 a).1)
/-- The phase starts in a state that differs from the session's last one in its book alone. -/
theorem starts {σ' : w.State} {tl : Tails w.R} {b X Y Z} (h0 : σ'.2 = {})
    (h1 : st pk d σ' = { st pk d σ with book := b }) (h2 : (st pk d σ).record (runAt d proc s) ≠ none)
    (h3 : ∀ j ∈ w.p.committee s, ∃ y ∈ keeps pk d σ (runAt d proc s) j, tails y = tl j)
    (h4 : b.seedTests = ∅ ∧ b.tailTests = ∅ ∧ b.tails = ∅) (h5 : Safe b (runAt d proc s) (w.row u) true)
    (h6 : Lists d b (runAt d proc s) X Y Z) : ∃ (t : w.State) (θ : Left w.R),
      whole seeds pk ψ d e (.start (runAt d proc s) u) ((none, false), σ') = (true, (some (runAt d proc s), false), t) ∧
      (st pk d t).book.exposedTail = b.exposedTail ∧
      t.2 = ⟨some (θ, u), (acts X Y Z).foldl (KeysOpen.hostAt w.kem e.1 θ).step (.start ∅), none⟩ ∧ θ.1 = ∅ ∧
      ∀ j ∈ w.p.committee s, j ∈ θ.2.2 ∧ θ.2.1 j = tl j := by
  have k : ∀ j, keeps pk d σ' (runAt d proc s) j = keeps pk d σ (runAt d proc s) j := fun j => by
    rw [keeps, h1]; rfl
  obtain ⟨t, θ, a1, a2, a3, a4, a5⟩ := start_taken (seeds := seeds) (pk := pk) (ψ := ψ) (e := e) (σ := σ') (n := false)
    (r := runAt d proc s) (u := u) (by rw [h0]) h.same.1 h.same.2 h.mine (by
      rw [filter_true_of_mem fun j hj => by obtain ⟨y, a, -⟩ := h3 j hj; rw [k, Option.mem_def.1 a]; rfl]
      have := (h.seed.quorum s).1
      have := h.team.many
      have := h.same.2
      change _ < #(w.p.committee s)
      omega) (by rw [h1]; exact h2) (by
      rw [h1, Book.step, if_pos]
      · simp [Book.move, h4]
      · simp [Book.move, h4]
        exact h5) (by rw [h1]; exact h6)
  rw [all_listed h] at a4
  refine ⟨t, θ, a1, by rw [a2.2.2.2, h1], by rw [a3, a4, h0], a4, fun j hj => ?_⟩
  obtain ⟨y, b1, b2⟩ := h3 j hj
  exact b2 ▸ a5 j hj y (k j ▸ b1)

variable (s₀ : w.Sg) (c₀ : w.Rn) (u)
/-- If the row's tail was shown, the phase does not start with that view named. -/
theorem shown_refused : play seeds (afterShow proc s u s₀ c₀) (fun b _ _ => b = false) = 1 := play_sure fun ψ d e => by
  obtain ⟨σ, -, -, hb, -, -, -, run⟩ := opening_runs (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e)
    s₀ c₀ h
  obtain ⟨a, σ', e1, -, e2⟩ := early (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (σ := σ)
    (n := false) (x := .tail (runAt d proc s) (w.row u)) id id
  refine ⟨_, run _ _ (Runs.ask (by rw [e1]; exact Runs.ask (Runs.ret ..))), start_refused ?_⟩
  rw [e2]
  simp [Seed.Session.Real.step, Seed.Session.Real.Call.to, hb, Book.step, Book.move]

variable (hj : j ∈ w.p.committee s) (inj : Set.InjOn (w.p.party s) (w.p.committee s)) (hT : 1 < w.p.T s)
include hj inj hT
/-- A party that is corrupted before its second erasure is read in the phase, and its phase key is shown. -/
theorem starts_beside (hf : 0 < w.f) (hl : 0 < w.keys.keys.limit) :
    play seeds (afterCorrupt proc s u j s₀ c₀)
      (fun b _ σ => b = true ∧ j ∈ σ.2.keys.exposed) = 1 := play_sure fun ψ d e => by
  obtain ⟨σ, tl, h0, hb, rc, -, kp, run⟩ := opening_runs (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e)
    s₀ c₀ h
  obtain ⟨a, σ', e1, e0, e2⟩ := early (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (σ := σ)
    (n := false) (x := .corrupt (w.p.party s j)) id id
  let b : (fr d).Book := Book.move {} (.corrupt (w.p.party s j))
  have pt : ∀ i ∈ w.p.committee s, w.p.party (w.seed.attempt (proc i)) (w.seed.point (proc i)) = w.p.party s j ↔
      i ∈ ({j} : Finset Zp) := fun i hi => by
    rw [(h.team.proc i hi).1, (h.team.proc i hi).2, mem_singleton]
    exact ⟨inj hi hj, congrArg _⟩
  have x1 : (fr d).exposedIn b.exposedTail (runAt d proc s) = {j} :=
    exposed_at h (singleton_subset_iff.2 hj) fun i hi => by rw [← pt i hi]; simp [b, Book.move]; rfl
  have x3 : {i ∈ w.p.committee s | w.p.party s i ∈ b.corrupt} = {j} := by
    ext i
    simp only [b, Book.move, mem_filter, mem_insert, notMem_empty, or_false, mem_singleton]
    exact ⟨fun a => inj a.1 hj a.2, fun a => by subst a; exact ⟨hj, rfl⟩⟩
  obtain ⟨t, θ, a1, a2, a3, a4, -⟩ := starts (seeds := seeds) (ψ := ψ) (e := e) (u := u) h (e0.trans h0) (b := b)
    (by rw [e2]; simp only [Seed.Session.Real.step, Seed.Session.Real.Call.to, hb]; rw [Session.step_free rfl rfl])
        rc kp
    ⟨rfl, rfl, rfl⟩ ⟨by rw [if_pos rfl, x1, card_singleton]; exact h.same.2 ▸ hf,
      lt_of_le_of_lt (card_le_card (t := {j}) fun i hi => by
        obtain ⟨c, a | a | a⟩ := Uq.mem_filter'.1 hi
        · exact x3 ▸ mem_filter.2 ⟨c, a⟩
        · exact x1 ▸ a
        · exact absurd a (notMem_empty _)) (by simpa using hT)⟩ ⟨x1, rfl, x3⟩
  have a5 := seed_shown (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (σ := t) (proc j)
    (some (runAt d proc s), false)
  refine ⟨_, run _ _ (Runs.ask (by rw [e1]; exact Runs.ask (by rw [a1]; exact Runs.ask (Runs.ret ..)))), ?_, ?_⟩
  · rw [a5.1, a2, if_pos (by simp only [b, Book.move]; simp; exact (pt j hj).2 (mem_singleton_self j))]
    rfl
  · rw [a5.2, a3]
    exact read_at_start (h.same.1 ▸ hj) (by change j ∉ θ.1; simp [a4]) hl ..
/-- A party that is corrupted after its second erasure is corrupt in the phase and not read, and its key stays
hidden. -/
theorem starts_erased : play seeds (afterErase proc s u j s₀ c₀)
    (fun b _ σ => b = true ∧ j ∈ σ.2.keys.corrupt ∧ σ.2.keys.exposed = ∅) = 1 := play_sure fun ψ d e => by
  obtain ⟨σ, tl, h0, hb, rc, -, kp, run⟩ := opening_runs (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e)
    s₀ c₀ h
  obtain ⟨a, σ₁, e1, e0, e2⟩ := early (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (σ := σ)
    (n := false) (x := .erase (proc j) true) id id
  obtain ⟨a', σ', e3, e4, e5⟩ := early (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (σ := σ₁)
    (n := false) (x := .corrupt (w.p.party s j)) id id
  let b : (fr d).Book := Book.move (Book.move {} (.erase (proc j) true)) (.corrupt (w.p.party s j))
  have pt : ∀ i ∈ w.p.committee s, proc i ∉ b.exposedTail := fun i hi a => by
    simp only [b, Book.move, if_true, empty_union, insert_empty_eq] at a
    obtain ⟨a1, a2⟩ := Uq.mem_filter'.1 a
    change w.p.party (w.seed.attempt _) (w.seed.point _) = _ at a2
    rw [(h.team.proc i hi).1, (h.team.proc i hi).2] at a2
    exact mem_compl.1 a1 (inj hi hj a2 ▸ mem_singleton_self _)
  have x1 : (fr d).exposedIn b.exposedTail (runAt d proc s) = ∅ :=
    exposed_at h (empty_subset _) fun i hi => iff_of_false (pt i hi) (notMem_empty _)
  have x3 : {i ∈ w.p.committee s | w.p.party s i ∈ b.corrupt} = {j} := by
    ext i
    simp only [b, Book.move, mem_filter, mem_insert, notMem_empty, or_false, mem_singleton]
    exact ⟨fun a => inj a.1 hj a.2, fun a => by subst a; exact ⟨hj, rfl⟩⟩
  obtain ⟨t, θ, a1, a2, a3, a4, -⟩ := starts (seeds := seeds) (ψ := ψ) (e := e) (u := u) h (e4.trans (e0.trans h0))
    (b := b) (Y := {j}) (by
      rw [e5, e2]
      simp only [Seed.Session.Real.step, Seed.Session.Real.Call.to, hb]
      rw [Session.step_free (x := .erase ..) rfl rfl, Session.step_free rfl rfl]) rc kp
    ⟨rfl, rfl, rfl⟩ ⟨by rw [if_pos rfl, x1]; exact Nat.zero_le _,
      lt_of_le_of_lt (card_le_card (t := {j}) fun i hi => by
        obtain ⟨c, a | a | a⟩ := Uq.mem_filter'.1 hi
        · exact x3 ▸ mem_filter.2 ⟨c, a⟩
        · exact absurd (x1 ▸ a) (notMem_empty _)
        · exact absurd a (notMem_empty _)) (by simpa using hT)⟩ ⟨x1, by
      ext i
      simp only [b, Book.move, if_true, mem_filter, mem_insert, notMem_empty, or_false, mem_singleton, exists_eq_left]
      exact ⟨fun a => a.2.2.1.symm.trans (h.team.proc j hj).2,
        fun a => by subst a; exact ⟨hj, (h.team.proc i hj).1, (h.team.proc i hj).2, if_pos hj⟩⟩, x3⟩
  have a5 := seed_shown (seeds := seeds) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (σ := t) (proc j)
    (some (runAt d proc s), false)
  refine ⟨_, run _ _ (Runs.ask (by rw [e1]; exact Runs.ask (by rw [e3]; exact Runs.ask (by
    rw [a1]; exact Runs.ask (Runs.ret ..))))), ?_, ?_⟩
  · rw [a5.1, a2, if_neg (pt j hj)]
    rfl
  · rw [a5.2, a3]
    simp [acts, Phase.Host.step]
end Seed.Witness.EpochReal
