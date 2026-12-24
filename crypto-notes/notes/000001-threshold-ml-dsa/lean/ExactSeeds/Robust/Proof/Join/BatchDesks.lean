import ExactSeeds.Robust.Proof.Join.BatchRules
/-! # A verdict in the ideal game keeps the two desks side by side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Batching
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat}

theorem hollow_first {J : Setup Γ G} {u u' : J.E.Func} (e : hollow u = hollow u') (rid : J.E.Dg) :
    (u.records rid).bind (·.first) = (u'.records rid).bind (·.first) := by
  have := congrArg (fun z => (z.records rid).bind (·.first)) e
  simp only [hollow, Option.bind_map] at this
  convert this using 2 <;> simp only [Function.comp] <;> split_ifs <;> rfl

theorem desks_verdict {w : (J A).Inner' (h A)} {k k' : Clerk J h A} {m m' : G.Mem (rule J h)}
    {st st' : Robust.State Γ (Held (rule J h))} {t t'} (d : Desks w k (m, st, t)) (k1 : k'.inner = k.inner) (k2 : k'.names = k.names)
    (k3 : k'.known = k.known) (m1 : m'.reqs = m.reqs) (m2 : m'.known = m.known) (m3 : m'.offers = m.offers)
    (m4 : m'.digest = m.digest) (m6 : m'.shown = m.shown) {b : ℕ} {pass : Bool} (m5 : ∀ b', m'.passed b' ↔ m.passed b' ∨ (b' = b ∧ pass = true))
    (s1 : st'.values = st.values) (s2 : st'.count = st.count) {T : Protocol.Batch Γ.N} (hT : st.batches[b]? = some T)
    (s3 : st'.batches = st.batches.set b { T with passed := T.passed || pass })
    (hp : pass = true → T.going = true ∧ ∀ rid B, w.desk.state.1.records rid = some B → k.names.idxOf B.x = b → B.first ≠ none) :
    Desks w k' (m', st', t') := by
  have ms : m'.streams = m.streams := by simp only [Engine.Mem.streams, m2]
  have ks : k'.streams = k.streams := by simp only [Clerk.streams, k3]
  have back {n : ℕ} {U : Protocol.Batch Γ.N} (e : st'.batches[n]? = some U) : ∃ U₀, st.batches[n]? = some U₀ ∧ U.req = U₀.req ∧
      U.going = U₀.going ∧ U.spoiled = U₀.spoiled ∧ (U.passed = true ↔ U₀.passed = true ∨ (n = b ∧ pass = true)) := by
    rw [s3] at e
    rcases get_set hT e with ⟨rfl, rfl⟩ | ⟨hn, e⟩
    · exact ⟨T, hT, rfl, rfl, rfl, by simp⟩
    · exact ⟨U, e, rfl, rfl, rfl, by simp [hn]⟩
  have fore {n : ℕ} {U₀ : Protocol.Batch Γ.N} (e : st.batches[n]? = some U₀) :
      ∃ U ∈ st'.batches[n]?, U.req = U₀.req ∧ U.going = U₀.going := by
    have hn : n < st'.batches.length := by rw [s3, List.length_set]; exact (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨U₁, e₁, q1, q2, -⟩ := back (List.getElem?_eq_getElem hn)
    rw [e] at e₁; cases e₁
    exact ⟨_, List.getElem?_eq_getElem hn, q1, q2⟩
  refine ⟨by rw [k1]; exact d.same, by rw [k1]; exact d.held, ?_, fun n y e => ?_, fun n U e => ?_, fun n hn => ?_, ?_,
    by dsimp only; rw [m2, k3, ms, ks, m6]; exact d.known, fun g => ?_, fun rid B U e eU => ?_, fun rid B U held gives e eU ev => ?_⟩
  · dsimp only
    rw [k2, m1, s3, List.length_set, map_set_same _ hT (y := { T with passed := T.passed || pass }) rfl]
    exact d.names
  · rw [k2] at e ⊢
    obtain ⟨U₀, e₀, q⟩ := d.request n y e
    obtain ⟨U, eU, q1, -⟩ := fore e₀
    exact ⟨U, eU, by rw [q1]; exact q⟩
  · obtain ⟨U₀, e₀, q1, q2, q3, q4⟩ := back e
    obtain ⟨c1, c2, c3, c4⟩ := d.stage n U₀ e₀
    dsimp only at c1 c4 ⊢
    rw [k2, q2, q3, q4, m5, m4, c1]
    refine ⟨Iff.rfl, ?_, c3, fun rid B eB hb => ?_⟩
    · rintro (z | z | ⟨rfl, z⟩)
      exacts [c2 (.inl z), c2 (.inr z), by rw [hT] at e₀; cases e₀; exact (hp z).1]
    · obtain ⟨a1, a2, a3, a4⟩ := c4 rid B eB hb
      refine ⟨a1, a2, ?_, a4⟩
      rintro (z | ⟨rfl, z⟩)
      exacts [a3 z, (hp z).2 rid B eB hb]
  · have := d.blank n fun U₀ e₀ => by
      obtain ⟨U, eU, -, q⟩ := fore e₀
      rw [← q]; exact hn U eU
    dsimp only at this ⊢
    rw [m5, m4]
    refine ⟨?_, this.2⟩
    rintro (z | ⟨rfl, z⟩)
    · exact this.1 z
    · obtain ⟨U, eU, -, q⟩ := fore hT
      have := hn U eU
      rw [q, (hp z).1] at this; cases this
  · have c := d.count
    dsimp only at c ⊢
    have key (l : List (Protocol.Batch Γ.N)) : (l.filter (·.going)).map (·.req.attempts.length) =
        ((l.map fun U => (U.going, U.req.attempts.length)).filter (·.1)).map (·.2) := by
      rw [List.filter_map, List.map_map]; rfl
    rw [s2, c, key, key, s3, map_set_same _ hT (y := { T with passed := T.passed || pass }) rfl]
  · have := d.offers g
    dsimp only at this ⊢
    rw [k2, k3, m3, ms, ks]
    exact this
  · rw [k2] at eU ⊢
    obtain ⟨U₀, e₀, q1, -⟩ := back eU
    obtain ⟨c1, c2⟩ := d.carried rid B U₀ e e₀
    dsimp only at c1 ⊢
    rw [s1, q1]
    refine ⟨c1, fun n p q e1 e2 y hy hz => ?_⟩
    obtain ⟨a1, U', eU', a2⟩ := c2 n p q e1 e2 y hy hz
    obtain ⟨U'', eU'', -, a3⟩ := fore eU'
    exact ⟨a1, U'', eU'', a3.trans a2⟩
  · rw [k2] at eU ⊢
    obtain ⟨U₀, e₀, q1, -⟩ := back eU
    have := d.values rid B U₀ held gives e e₀ ev
    dsimp only at this ⊢
    rw [s1, q1]
    exact this

theorem desks_fix {w : (J A).Inner' (h A)} {k : Clerk J h A} {m : G.Mem (rule J h)} {st} (d : Desks w k (m, st)) (hk : k.known = none)
    (z : (J A).Seeds) (key : G.H → G.Wires) :
    Desks w { k with known := some (z, key) } ({ m.name none key with known := some z.2.2 }, st) := by
  refine ⟨d.same, d.held, d.names, d.request, d.stage, d.blank, d.count, ⟨by simp, fun _ => by simp, fun _ => ⟨rfl, rfl⟩, d.known.2.2.2⟩,
    fun g => ?_, d.carried, d.values⟩
  have := d.offers g
  revert this
  cases w.desk.offers g with
  | none => exact id
  | some y => exact fun c => (c.1 hk).elim
end ExactSeeds.Robust.Join.Proof.Batching
