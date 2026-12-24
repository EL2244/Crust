import MoulinHelped.Adaptive.Proof.CheckStaticB
/-! # Steps in a world with one session -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem table_add_zero (T : Table G) : T + 0 = T := by funext i j u n; simp
theorem Spot.Ok.fitting (hS : S.Ok) : Fitting (G := G) Task.plan := @planned (Bad.of S.C) G hS.ok
/-- Tags are asked of parties of the run alone. -/
theorem echo_sub (hv : S.Sane V) (hc : V.runs[c]? = some a) (hn : a.transcript.task.receivers = ∅) :
    ∀ y ∈ a.log, y.1.echo ⊆ a.transcript.task.parties := letI := Bad.of S.C; echo_parties hv hc hn
/-- A move of the static game keeps the invariants and the safe coins. -/
theorem moves_keep (hS : S.Ok) (hv : S.Sane V) {x : Move G} {y : x.Reply × World G} (h : letI := Bad.of S.C; Moves Task.plan V x y) :
    S.Sane y.2 ∧ ∀ v, S.Safe v V → S.Safe v y.2 :=
  letI := Bad.of S.C
  ⟨(keeps G _ hS.ok hS.fitting).2.1 x V y hv h, fun v => (Stop.stays keeps Packed.Halt.badReads G _ x V y S.I v hS.ok hS.fitting hv h).1⟩
theorem near_keeps (hS : S.Ok) (h : S.Near V V') (hv : S.Sane V) :
    S.Sane V' ∧ ∀ v, (S.Safe v V → S.Safe v V') ∧ (S.Blind v V → S.Blind v V') := by
  letI := Bad.of S.C
  rcases h with rfl | ⟨j, hj, rfl⟩ | ⟨c, a, hc, rfl⟩
  · exact ⟨hv, fun _ => ⟨id, id⟩⟩
  · have m := moves_keep hS hv (x := .start j S.I.1) (y := (.sent {}, V.begun Task.plan j S.I.1))
      ⟨given 0 0, by rw [answer_start]; exact if_pos hj⟩
    refine ⟨m.1, fun v => ⟨m.2 v, fun hb b ⟨hn, hm, hr, e⟩ => ?_⟩⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact hb b ⟨hn, hm, hr, e⟩
    · cases List.mem_singleton.1 hm
      simp [Transcript.sid] at hr
  · have m := moves_keep hS hv (x := .abort c) (y := (_, { V with runs := V.runs.set c { a with wait := none } }))
      ⟨given 0 0, by rw [answer_stop, hc]; rfl⟩
    exact ⟨m.1, fun v => ⟨m.2 v, fun hb b l => let ⟨b', l'⟩ := Stop.lister_unwait hc l; hb b' l'⟩⟩
theorem feeds_keeps (hS : S.Ok) (h : S.Feeds V T c r p a k) (nd : ∀ κ, k ≠ .done κ) (hv : S.Sane V) (u : ℕ → Pair) (hu : u ∈ (dith a).support) :
    S.Sane (S.went (S.settab V T) c r p a k u).2 ∧ ∀ v, S.Safe v V → S.Safe v (S.went (S.settab V T) c r p a k u).2 := by
  letI := Bad.of S.C
  rcases h.lone with ht | ⟨T₀, ht⟩
  · exact moves_keep hS hv (moves_go (T := T) h.get h.sid h.hears nd (.inl ht) hu)
  · have m := moves_keep (V := S.settab V T) hS (retab_sane ht h.own hv) (moves_go (w := S.settab V T) (T := T) h.get h.sid h.hears nd (.inr rfl) hu)
    exact ⟨m.1, fun v hs => m.2 v (retab_safe ht h.own hs)⟩
/-- A reply that passes where the world is not sound shows a bad coin. -/
theorem feeds_hit {κ} (hS : S.Ok) (h : S.Feeds V T c r p a (.done κ)) (hv : S.Sane V) (hc : V.committed = [])
    (bad : letI := Bad.of S.C; ¬ V.Sound Task.plan ⟨a.transcript.task, r :: a.transcript.past⟩) : ∃ v < 4, S.Hit v V := by
  letI := Bad.of S.C
  obtain ⟨a', ha', ht, -⟩ := hears_inr.1 h.hears
  cases h.get.symm.trans ha'
  obtain ⟨k₀, l, hk, e⟩ := Stop.take_inr ht
  have h2 : 2 ≤ a.transcript.past.length := by
    by_contra n
    exact Stop.not_done_early Task.plan hv h.get hk (by omega) r l κ e.symm
  obtain ⟨n, -, J, hJ, v, hv4, hit⟩ := Stop.chain (Packed.Halt.chain Packed.Halt.stopFacts) G Task.plan V hS.ok hS.fitting hv
    ⟨c, a, k₀, r, l, κ, h.get, hk, e.symm, ⟨p, e ▸ ht⟩, h2, fun J _ => by rw [hc]; rfl, bad⟩
  obtain rfl : J = S.I := by
    rcases h.lone with ht | ⟨T₀, ht⟩
    · simp [World.ridAt, ht] at hJ
    · rcases n with _ | n <;> simp [World.ridAt, ht] at hJ
      exact hJ.symm
  exact ⟨v, hv4, hit⟩
theorem go_run [Bad] (w : World G) (b : PrepRun G) (nd : ∀ κ, k ≠ .done κ) : ∃ b' : PrepRun G, (go w c b k).2.runs = w.runs.set c b' ∧
    b'.transcript = b.transcript ∧ b'.party = b.party ∧ b'.own = b.own := by
  cases k with
  | send s k => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | done κ => exact absurd rfl (nd κ)
  | _ => exact ⟨_, rfl, rfl, rfl, rfl⟩
/-- One reply in a family of worlds. -/
theorem feeds_step {X : Type} [AddCommGroup X] {D : X → Table G} (hS : S.Ok) (F : S.Family v D N) (nd : ∀ κ, k ≠ .done κ)
    (h : ∀ δ, S.Feeds (V.bump S.I (D δ)) (T + D δ) c r p a k) (hv : ∀ δ, S.Sane (V.bump S.I (D δ))) (hb : S.Blind v V) :
    ((∀ δ, ∀ u ∈ (dith a).support, (S.went (S.settab V (T + D δ)) c r p a k u).1 = (S.went (S.settab V T) c r p a k u).1) ∧
      ∀ u ∈ (dith a).support, S.Blind v (S.went (S.settab V T) c r p a k u).2) ∨
    (∀ δ, ∀ u ∈ (dith a).support, S.Safe v (S.went (S.settab V (T + D δ)) c r p a k u).2) ∨
    ∃ (e : X) (B : Finset X), #B ≤ N ∧ ∀ δ, ∀ u ∈ (dith a).support, ¬ S.Safe v (S.went (S.settab V (T + D δ)) c r p a k u).2 → e + δ ∈ B := by
  letI := Bad.of S.C
  have h0 := h 0
  have v0 := hv 0
  rw [F.zero, World.bump_zero] at h0 v0
  rw [table_add_zero] at h0
  have hc := h0.get
  have hlt : c < V.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  have hI : S.I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) h0.sid
  rcases h0.lone with ht | ⟨T₀, ht⟩
  · have none_in {i : ℕ} {b : PrepRun G} (hi : V.runs[i]? = some b) : b.transcript.past = [] := by
      by_contra ne
      obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
      simpa [ht] using Stop.mem_tables v0.toTidy hi ne hJ
    have hp := none_in hc
    have hu {u} (hu : u ∈ (dith a).support) : u = a.own.2 := dith_off hu (by simp [Draws, hp])
    by_cases key : ∀ j ∈ S.crew, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none
    · refine .inl ⟨fun δ u m => ?_, fun u m b ⟨_, hm, _, _, _, y, hy, _⟩ => ?_⟩
      · rw [hu m]
        cases k with
        | send s k => exact congrArg Response.sent (F.first V c r p a s k v0 ht hc hp h0.sid h0.hears key T δ)
        | _ => rfl
      · have h3 := Stop.three_of_heard hy
        obtain ⟨b', e, e1, -⟩ := go_run (c := c) (S.settab V T) (heard a r p u) nd
        rcases List.mem_or_eq_of_mem_set (e ▸ hm) with hm | rfl
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
          simp [none_in hi] at h3
        · simp [e1, heard, hp] at h3
    · push Not at key
      obtain ⟨j, hj, ne, nm⟩ := key
      refine .inr (.inl fun δ u m => .inl ?_)
      obtain ⟨b', e, e1, e2, e3⟩ := go_run (c := c) (S.settab V (T + D δ)) (heard a r p u) nd
      refine ⟨b', ?_, e1 ▸ h0.sid, .inr ⟨?_, j, ?_, e2 ▸ ne, ?_⟩⟩
      · exact e ▸ List.mem_of_getElem? (List.getElem?_set_self hlt)
      · rw [e1]; exact hI ▸ hS.plain
      · rw [e1, corrupt_of]; exact hI ▸ hj
      · rw [e3, hu m]; exact nm
  have bumped (δ) : (S.settab V T).bump S.I (D δ) = S.settab V (T + D δ) := by simp [World.bump, Spot.settab]
  have sane (δ) : S.Sane (S.settab V (T + D δ)) :=
    retab_sane (w := V.bump S.I (D δ)) (T₀ := T₀ + D δ) (by simp [World.bump, ht]) (h δ).own (hv δ)
  obtain ⟨g⟩ : Nonempty Oracles := ⟨fun z => (Moulin.Proof.Box.Ora.law z).support_nonempty.some⟩
  have st := F.steps (later G g) World.ideal (S.settab V T) (GameState.init.2, false) (.reply c r p)
    ⟨retab_sane ht h0.own v0, fun δ => bumped δ ▸ sane δ, by simp [Spot.settab], hb⟩
  have law (T' : Table G) := host_go (ρ := Task.plan) (U := later G g) (aim := World.ideal) (w := S.settab V T') (GameState.init.2, false)
    hc h0.sid h0.hears nd (by simp [Spot.settab])
  simp only [Stop.StepOk, bumped, law] at st
  rcases st with ⟨hmap, hnl⟩ | hsafe | ⟨e, B, hB, hbad⟩
  · refine .inl ⟨fun δ u m => ?_, fun u m => hnl _ ((PMF.mem_support_map_iff _ _ _).2 ⟨u, m, rfl⟩)⟩
    have := (PMF.mem_support_map_iff _ _ _).2 ⟨u, m, rfl⟩ |> (hmap δ ▸ ·)
    rw [PMF.map_comp, PMF.mem_support_map_iff] at this
    obtain ⟨u', -, e⟩ := this
    obtain ⟨b, r1, -, -, o1⟩ := go_run (c := c) (S.settab V (T + D δ)) (heard a r p u) nd
    obtain ⟨b', r2, -, -, o2⟩ := go_run (c := c) (S.settab V T) (heard a r p u') nd
    have er : V.runs.set c b' = V.runs.set c b := r2.symm.trans ((congrArg (·.2.1.runs) e).trans r1)
    have eb : b' = b := by simpa [List.getElem?_set_self hlt] using congrArg (·[c]?) er
    obtain rfl : u' = u := (congrArg (·.2) o2).symm.trans (eb ▸ congrArg (·.2) o1)
    exact (congrArg (·.1) e).symm
  · exact .inr (.inl fun δ u m => hsafe δ _ ((PMF.mem_support_map_iff _ _ _).2 ⟨u, m, rfl⟩))
  · exact .inr (.inr ⟨e, B, hB, fun δ u m => hbad δ _ ((PMF.mem_support_map_iff _ _ _).2 ⟨u, m, rfl⟩)⟩)
end MoulinHelped.Adaptive.Chk
