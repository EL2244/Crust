import MoulinHelped.Adaptive.Proof.MoreGrow
/-! # A pass of the commit point keeps the invariant -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {n₀ n₂ : Notes G} {l₂ : List KeyState} {w₂ : World G} {no k : ℕ} {I : SessionId G} {b : PrepRun G} {κ : PrepResult G} {r : Response G}

theorem goes_pass : Goes (box G g) (passAt D z w n I b κ) l τ ((r, z₁), n₁) l₁ ↔ ∃ τ₁ τ₂ w₂ n₂ l₂ s₁, τ = τ₁ ++ τ₂ ∧
    Goes (box G g) (firstAt z.fallen D w n I b κ) l τ₁ (w₂, n₂) l₂ ∧
    Goes (box G g) (@State.enter (Bad.of z.fallen) G _ _ (Sim.hooksAt D) (withAdded D n₂ (@World.entryAt (Bad.of z.fallen) G w₂ I b κ)) z.s n₂) l₂ τ₂ ((r, s₁), n₁) l₁ ∧
    z₁ = { z with w := w₂, s := s₁ } := by
  simp only [passAt, goes_bind, goes_map]
  constructor
  · rintro ⟨τ₁, τ₂, ⟨w₂, n₂⟩, l₂, e, h, ⟨⟨r', s₁⟩, n'⟩, h', e'⟩
    cases e'; exact ⟨τ₁, τ₂, w₂, n₂, l₂, s₁, e, h, h', rfl⟩
  · rintro ⟨τ₁, τ₂, w₂, n₂, l₂, s₁, e, h, h', rfl⟩
    exact ⟨τ₁, τ₂, _, l₂, e, h, _, h', rfl⟩
theorem index_lt {d : Transcript G} (h : w.index d = some k) : k < w.tables.length := by
  obtain ⟨I, -, i⟩ := Option.bind_eq_some_iff.1 h
  simpa using (List.idxOf?_eq_some_iff.1 i).1
theorem goes_first (index : w.index b.transcript = some k) (co : n.coins = (List.range w.tables.length).map ω) :
    Goes (box G g) (firstAt F D w n I b κ) l τ (w₂, n₂) l₂ ↔ if (w.committed.lookup I).isSome then τ = [] ∧ w₂ = w ∧ n₂ = n ∧ l₂ = l else
      ∃ y, Goes (box G g) (@Sim.opening G (Bad.of D) (w.frozen F D) b κ k (ω k)) l τ y l₂ ∧ w₂ = w.add I 0 ∧ n₂ = { n with moved := n.moved ++ [y] } := by
  have : n.coins[k]? = some (ω k) := by simp [co, index_lt index]
  unfold firstAt
  split_ifs
  · simp only [goes_pure, Prod.mk.injEq, and_assoc]
  · simp only [index, Option.bind_some, this, Option.map_some, Option.elim, goes_map, Prod.mk.injEq]
theorem first_calls (go : Goes (box G g) (firstAt F D w n I b κ) l τ (w₂, n₂) l₂) : ∀ e ∈ τ, Fits Sx (8 * w.committed.length) e.1 := by
  refine go.asks ?_
  unfold firstAt
  split_ifs
  · trivial
  · cases (w.index b.transcript).bind fun k => n.coins[k]?.map (k, ·)
    exacts [trivial, (@asks_opening G Sx (Bad.of D) (w.frozen F D) ..).map _]
theorem lookup_mem {m : List (SessionId G × (Party G → OutputShares))} : (m.lookup I).isSome ↔ I ∈ m.map (·.1) := by
  rw [List.lookup_isSome_iff, List.mem_map]; exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, (beq_iff_eq.1 e).symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, beq_iff_eq.2 e.symm⟩⟩
theorem get_idxOf {m : List (SessionId G × (Party G → OutputShares))} (h : I ∈ m.map (·.1)) : ∃ v, m[(m.map (·.1)).idxOf I]? = some (I, v) := by
  have lt := List.idxOf_lt_length_of_mem h
  have e := List.getElem_idxOf lt
  rw [List.getElem_map] at e
  rw [List.length_map] at lt
  exact ⟨m[(m.map (·.1)).idxOf I].2, by rw [List.getElem?_eq_getElem lt]; exact congrArg some (Prod.ext e rfl)⟩
theorem told_iff [Bad] (ok : G.Ok) (hw : w.TidyF Task.plan) (hb : b ∈ w.runs) (kept : b.result = some κ) (sid : b.transcript.sid = some I) {v}
    (at' : w.committed[no]? = some (I, v)) (τ : ℕ) : Told w no τ ↔ (κ.revealed τ).isSome := by
  refine ⟨fun ⟨I', hI, a, ha, sid', κ', kept', t⟩ => ?_, fun t => ⟨_, at', b, hb, sid, κ, kept, t⟩⟩
  cases hI.symm.trans at'
  rwa [(hw.same_pass ok hb kept ha kept' (sid'.trans sid.symm)).1] at t

/-- What holds between the first commit and the entry. -/
structure Passed (g : Oracles) (P : Finset (Party G)) (j : Party G) (Sx : ℕ → ℕ → Prop) (ω : ℕ → Coins G) (z : Stand G) (n : Notes G) (l : List KeyState) (w₂ : World G) (n₂ : Notes G)
    (l₂ : List KeyState) (I : SessionId G) (b : PrepRun G) (κ : PrepResult G) (k : ℕ) : Prop where
  mid : Mid g P j Sx ω w₂ z.s n₂ l₂
  enters : Entering P j ω w₂ n₂ (withAdded (insert j P) n₂ (@World.entryAt (Bad.of z.fallen) G w₂ I b κ))
  later : Later g Sx z.w n l n₂ l₂
  pre : n.moved <+: n₂.moved
  record : ∃ v y, w₂.committed[(w₂.committed.map (·.1)).idxOf I]? = some (I, v) ∧ n₂.moved[(w₂.committed.map (·.1)).idxOf I]? = some y ∧ y.k = k
theorem passed (fit : G.Fit) (h : Inv g P j Sx ω z n l) (st : z.Steps z₁) (e : z₁.w = w₂) (hb : b ∈ w.runs) (kept : b.result = some κ) (sid : b.transcript.sid = some I)
    (index : w.index b.transcript = some k) (cm : w.committed = z.w.committed) (mv : n₀.moved = n.moved) (co : n₀.coins = (List.range w.tables.length).map ω)
    (re : redo w ω = w) (cw : crowds z.w <+: crowds w₂) (go : Goes (box G g) (firstAt z.fallen (insert j P) w n₀ I b κ) l τ (w₂, n₂) l₂) :
    Passed g P j Sx ω z n l w₂ n₂ l₂ I b κ k := by
  have t₁ := h.sane.toTidy.step st
  have fallen : z₁.fallen = z.fallen := congrArg List.toFinset st.1
  have gr : z.w.Grows w₂ := e ▸ h.sane.toTidy.grows st
  letI := Bad.of z₁.fallen
  have ok := t₁.ok fit
  have tidy : w₂.TidyF Task.plan := e ▸ t₁.tidy
  have task := sid_task sid
  have main : Mid g P j Sx ω w₂ z.s n₂ l₂ ∧ Later g Sx z.w n l n₂ l₂ ∧ n.moved <+: n₂.moved ∧ I ∈ w₂.committed.map (·.1) ∧ b ∈ w₂.runs ∧
      w₂.tables = w.tables := by
    rw [goes_first index co] at go
    split_ifs at go with old
    · obtain ⟨-, rfl, rfl, rfl⟩ := go
      exact ⟨h.mid.still gr cm mv co re cw, later_of (mv ▸ List.prefix_rfl) fun _ _ _ => le_rfl, mv ▸ List.prefix_rfl, lookup_mem.1 old, hb, rfl⟩
    obtain ⟨y, go, rfl, rfl⟩ := go
    obtain ⟨c, hc⟩ := List.getElem?_of_mem hb
    have tk := (tidy.runs c b hc).task.1
    obtain ⟨sg, ri, yk, cr, ⟨fst, short⟩, fl, wi⟩ := go.opening h.signer tk
    have ri' : Rises G z.w.committed.length l l₂ := cm ▸ ri
    have pre : n.moved <+: n₀.moved ++ [y] := mv ▸ List.prefix_append _ _
    refine ⟨⟨e ▸ Stand.Tidy.tasks t₁, ⟨co, congrArg (World.add · I 0) re, fun I' hI => ?_, by simp [World.add, mv, cm, h.fed.length], fun no I' hI y' hy => ?_,
      fun no I' hI y' hy => ?_⟩, sg,
      fun a ha => (h.live a ha).grows gr h.fed.length pre ri' cw⟩, later_of pre ri', pre, by simp [World.add], hb, rfl⟩
    · rcases List.mem_append.1 hI with m | m
      exacts [h.fed.zero I' (cm ▸ m), by rw [List.mem_singleton.1 m]]
    · by_cases lt : no < z.w.committed.length
      · exact h.fed.old gr pre lt I' hI y' hy
      have top := (List.getElem?_eq_some_iff.1 hI).1
      obtain rfl : no = w.committed.length := by simp [World.add, cm] at top ⊢; omega
      have hI' : (w.add I 0).committed[w.committed.length]? = some (I, 0) := by simp [World.add]
      have hy' : (n₀.moved ++ [y])[w.committed.length]? = some y := by rw [cm, ← h.fed.length, ← mv]; simp
      cases hI'.symm.trans hI
      cases hy'.symm.trans hy
      obtain ⟨ld, lead⟩ := leads_exists ok tk
      refine ⟨?_, task ▸ cr, task ▸ fl, task ▸ (wi fun old => out_within ok (tidy.scene ok hb kept fit.fitting lead) rfl old).widen
        fun τ => (told_iff ok tidy hb kept sid hI' τ).2⟩
      rw [yk, ← index, World.index, sid]; rfl
    · by_cases lt : no < z.w.committed.length
      · exact h.fed.old_first gr.passed pre lt I' hI y' hy
      have top := (List.getElem?_eq_some_iff.1 hI).1
      obtain rfl : no = w.committed.length := by simp [World.add, cm] at top ⊢; omega
      have hy' : (n₀.moved ++ [y])[w.committed.length]? = some y := by rw [cm, ← h.fed.length, ← mv]; simp
      cases hy'.symm.trans hy
      exact ⟨short, by rw [fst, sub_self]; exact .zero⟩
  obtain ⟨mid, la, pre, mem, hb₂, tb⟩ := main
  obtain ⟨v, at'⟩ := get_idxOf mem
  have lt := (List.getElem?_eq_some_iff.1 at').1
  obtain ⟨y, hy⟩ : ∃ y, n₂.moved[(w₂.committed.map (·.1)).idxOf I]? = some y := ⟨_, List.getElem?_eq_getElem (mid.fed.length ▸ lt)⟩
  obtain ⟨yk, -, -, wi⟩ := mid.fed.moved _ _ at' y hy
  have yk' : y.k = k := by
    rw [World.index, sid, Option.bind_some, ← tb] at index
    exact Option.some.inj (yk.symm.trans index)
  refine ⟨mid, ⟨⟨_, at', (after_task _).trans (task ▸ rfl), task ▸ tidy.keeper ok hb₂ kept, fun make y' hy' => ?_⟩,
    fun τ => (told_iff ok tidy hb₂ kept sid at' τ).2⟩, la, pre, v, y, at', hy, yk'⟩
  cases hy.symm.trans hy'
  have cy : n₂.coins[y.k]? = some (ω y.k) := by simp [mid.fed.coins, yk', tb, index_lt index]
  have := entry_wide (D := insert j P) (y := y) fit t₁ (e ▸ hb₂) kept sid (e ▸ mid.fed.zero) make (ω y.k) wi.wide.1
  rw [fallen, e] at this
  simpa only [withAdded, World.entryAt, hy, cy, Option.bind_some, Option.map_some, Option.getD_some] using this
end MoulinHelped.Adaptive.More
