import Common.Channels.Proof.SoundEmit
/-! # Openings that pass the tests meet the board's verdict, but for guessed tags and colliding commitments -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop} {i : τ.Id}
  {S : Finset Γ.Fp} {s : IdealSt Γ}

theorem law_hear (e : Γ.Proof) (b : Board ρ) : lawWith (lookH bad) (s.sim.hear bad i e) b =
    (lawWith (onTables bad (some i)) (hear i (s.sim.loc i) e) (s.sim.net, s.sim.tags)).map fun r =>
      let s' : Sim Γ := { s.sim with net := r.2.1, tags := r.2.2 }
      ((r.1.1, { s' with loc := update s.sim.loc i r.1.2 }), { b with
        offer := update b.offer i (if r.1.1 then s'.offer bad e else none), leave := update b.leave i (if r.1.1 then e.passes else none) }) := by
  rw [Sim.hear, lawWith_seq, law_run, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨ok, l⟩, z⟩ := r
  simp only [comp_apply]
  refine (PMF.pure_bind ..).trans (congrArg PMF.pure ?_)
  simp only [Board.look]
  congr <;> exact Subsingleton.elim _ _
theorem Kept.heard (h : Kept bad S s) (hi : ¬ bad i) {e : Γ.Proof} {r : (Prop × Γ.Local) × Γ.Net × Table Γ}
    (hr : Heard bad s.sim.loc (s.sim.net, s.sim.tags) S i e r) :
    let s' : Sim Γ := { s.sim with net := r.2.1, tags := r.2.2 }
    let b : Board ρ := { s.board with
      offer := update s.board.offer i (if r.1.1 then s'.offer bad e else none)
      leave := update s.board.leave i (if r.1.1 then e.passes else none) }
    (r.1.1 → ∀ a ∈ e.passes, b.Passes bad a) ∧ ∃ S', #S' ≤ #S + ρ.N ∧
      Kept bad S' ⟨{ s' with loc := update s.sim.loc i r.1.2 }, update s.cur i (if r.1.1 then some e else none), b⟩ := by
  intro s' b
  obtain ⟨⟨w, sh⟩, su, tl⟩ := h
  obtain ⟨S', k, gr, hk, hk'⟩ := hr.grown
  have lt := later_update (loc := s.sim.loc) (i := i) (l := r.1.2) fun a =>
    ⟨fun _ _ r e => ⟨r, hr.same.2.2.1 ▸ e, fun _ => rfl⟩, fun _ e => hr.same.2.2.2 ▸ e, hr.dead a⟩
  obtain ⟨S'', sub, card, lst⟩ : ∃ S'', S' ⊆ S'' ∧ #S'' ≤ #S + ρ.N ∧
      ∀ a L tags, e = .commitments a L tags → r.1.1 → ∀ j ∈ a.2, (L j).1 ∈ S'' := by
    by_cases c : ∃ a L tags, e = .commitments a L tags ∧ r.1.1
    · obtain ⟨a, L, tags, rfl, ok⟩ := c
      refine ⟨S' ∪ a.2.image fun j => (L j).1, subset_union_left, ?_, fun _ _ _ e _ j hj => ?_⟩
      · have := gr.card; have := hk' _ _ _ rfl; have := (hr.listed _ _ _ rfl ok).2.1
        have := card_union_le S' (a.2.image fun j => (L j).1); have := card_image_le (s := a.2) (f := fun j => (L j).1)
        omega
      · cases e; exact mem_union_right _ (mem_image_of_mem _ hj)
    · exact ⟨S', subset_rfl, by have := gr.card; omega, fun _ _ _ e ok => absurd ⟨_, _, _, e, ok⟩ c⟩
  have mine {e'} (m : update s.cur i (if r.1.1 then some e else none) i = some e') : r.1.1 ∧ e = e' := by
    rw [update_self] at m
    split_ifs at m with ok
    exact ⟨ok, Option.some.inj m⟩
  have off (j) (ne : j ≠ i) : b.offer j = s.board.offer j := by simp only [b]; exact update_of_ne ne ..
  have sh' := sh.same (l := r.1.2) (b' := b) (cur' := update s.cur i (if r.1.1 then some e else none)) hr.same ⟨rfl, rfl, rfl, rfl⟩
    fun j e' a m m' => by
      by_cases c : j = i
      · subst c
        obtain ⟨ok, rfl⟩ := mine m
        cases e <;> simp only [Proof.releases, reduceCtorEq, Option.some.injEq] at m'
        subst m'
        exact ⟨⟨_, by simp only [b, update_self, if_pos ok]; rfl⟩, (hr.listed _ _ _ rfl ok).1⟩
      · rw [update_of_ne c] at m
        rw [off j c]; exact sh.offer j e' a m m'
  have su' := su.same (l := r.1.2) (b' := b) (cur' := update s.cur i (if r.1.1 then some e else none)) (T' := r.2.2)
    ⟨hr.same.2.2.1, hr.same.2.2.2, hr.dead⟩ ⟨rfl, rfl⟩ gr sub
    (fun x hx => (hr.tags x hx).imp id (.imp (·.later (lt _)) fun m => by rw [m.1, update_self]; exact m.2))
    fun j a L tags m => by
      by_cases c : j = i
      · subst c
        obtain ⟨ok, rfl⟩ := mine m
        obtain ⟨-, -, h₀, h1⟩ := hr.listed _ _ _ rfl ok
        refine .inr ⟨_, by simp only [b, update_self, if_pos ok]; rfl, ⟨h₀, fun j hj => ?_⟩, lst _ _ _ rfl ok, rfl⟩
        obtain ⟨r₀, o⟩ := h1 j hj
        obtain ⟨r', o', -⟩ := (lt j a).1 _ _ _ o
        exact ⟨r', o'⟩
      · exact .inl ⟨(update_of_ne c ..).symm, off j c⟩
  have pass (ok : r.1.1) (a) (ha : a ∈ e.passes) : b.Passes bad a := by
    obtain ⟨d, past, k⟩ | ⟨hist, L, o, made, all, zero⟩ := hr.opened a ha ok
    · rcases (honest bad a.2).eq_empty_or_nonempty with z | ⟨j, hj⟩
      · exact ⟨0, by simp [Board.check, total, z], by simp [z]⟩
      · exact (tl.1 _ (k j hj) rfl).resolve_right d
    · exact su'.passes sh' (fun j hj => (made j hj).later (lt j)) all zero
  refine ⟨pass, S'', card, ⟨w, sh'⟩, su', fun x hx p => ?_, fun j e' a m m' => ?_⟩
  · exact (hr.fresh x hx).elim (fun m => (tl.1 x m p).imp id (lt _ _).2.2) fun m => .inr (by rw [m.1]; simp only [update_self]; exact m.2)
  · by_cases c : j = i
    · subst c
      obtain ⟨ok, rfl⟩ := mine m
      exact pass ok a m'
    · exact tl.2 j e' a ((update_of_ne c ..).symm.trans m) m'
theorem stepSound (bad : τ.Id → Prop) (Z : Prog (Core Γ) Core.Ans Prop) : StepSound bad Z := fun t n hZ hn => by
  refine (win_le_of_likely (Inv := fun m s => ∃ S, Kept bad S s ∧ #S + m ≤ t) (δ := t / Fintype.card Γ.Fp)
    (δ' := ρ.N * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹) (fun x s m hm ⟨S, h, hS⟩ => ?_) Z hZ hn
    ⟨∅, ⟨⟨_, Shape.init⟩, Sure.init, by simp [Told, IdealSt.init, Sim.init]⟩, by simp⟩).trans (add_le_add_right ?_ _)
  · rw [add_comm, ← mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc, ← sq]
    gcongr
    exact le_mul_of_one_le_left' one_le_two
  have stay {β : Type} (y : β) {ε} {c} : Likely (.pure (y, s)) (fun r => r = r ∧ ∃ S, Kept bad S r.2 ∧ #S + (m - c) ≤ t) ε :=
    (Likely.pure ⟨rfl, S, h, by omega⟩).mono (fun _ => id) zero_le
  cases x with
  | hear i e =>
    simp only [lawOf, trustingCore, idealCore]
    split_ifs with hi
    · exact ⟨_, .pure _, id, id, (law_pure _).trans (PMF.map_id _).symm, (law_pure _).trans (PMF.map_id _).symm, stay _⟩
    simp only [law_onBoard, law_hear, PMF.map_comp]
    refine ⟨_, _, _, _, rfl, rfl, (hear_likely hi h.2.1 h.1.choose_spec e (t := t) (by simp only [cost] at hm; omega)).mono
      (fun r hr => ?_) (by simp [cost, hears])⟩
    obtain ⟨pass, S', card, k⟩ := h.heard hi hr
    refine ⟨?_, S', k, by simp only [cost] at hm ⊢; omega⟩
    simp only [comp_apply]
    rw [show verdict bad _ e r.1.1 = r.1.1 from propext ⟨fun v => v.1, fun ok => ⟨ok, pass ok⟩⟩]
  | emit i k x =>
    simp only [lawOf, trustingCore, idealCore]
    split_ifs with c
    · exact ⟨_, .pure _, id, id, (law_pure _).trans (PMF.map_id _).symm, (law_pure _).trans (PMF.map_id _).symm, stay _⟩
    simp only [law_onBoard]
    exact ⟨_, _, _, _, rfl, rfl, (emit_likely (not_or.1 c).1 h k x (not_not.1 (not_or.1 c).2)).mono
      (fun r hr => ⟨rfl, S, hr, by omega⟩) zero_le⟩
  | prim c y =>
    simp only [lawOf, trustingCore, idealCore]
    split_ifs with hc
    swap
    · exact ⟨_, .pure _, id, id, (law_pure _).trans (PMF.map_id _).symm, (law_pure _).trans (PMF.map_id _).symm, stay _⟩
    simp only [law_onBoard, law_run, PMF.map_comp]
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    erw [lawWith_call]
    have keep {G S' k named} (gr : Grown bad S s.sim.net.G S' G k) :
        Kept bad S' ⟨{ s.sim with net := ⟨G, named⟩ }, s.cur, s.board⟩ :=
      ⟨h.1, ⟨h.2.1.good, h.2.1.tags, fun j a h' c r o g => (h.2.1.prog j a h' c r o g).imp fun _ m => ⟨m.1, gr.keep _ _ m.2⟩, h.2.1.sum,
        fun j a L g => (h.2.1.got j a L g).imp fun _ m => ⟨m.1, m.2.later (fun _ => .refl _) gr.sub (fun _ _ => rfl)
          fun j _ _ m => gr.extract a j m⟩,
        fun j a L tags g => (h.2.1.offered j a L tags g).imp fun _ m => ⟨m.1, m.2.later (fun _ => .refl _) gr.sub (fun _ _ => rfl)
          fun j _ _ m => gr.extract a j m⟩, gr.apart⟩, h.2.2⟩
    cases y with
    | stream j x =>
      have : onTables bad c (.stream j x) (s.sim.net, s.sim.tags) = .pure ((0, 0, default), s.sim.net, s.sim.tags) := by
        cases c with
        | none => erw [onTables, lawWith, PMF.pure_map]; rfl
        | some i => simp only [onTables, serve, if_pos (hc i rfl)]; erw [lawWith, PMF.pure_map]; rfl
      rw [this]
      exact (Likely.pure ⟨rfl, S, h, by omega⟩).mono (fun _ => id) zero_le
    | G a j r =>
      refine (hash_grows c a j r (z := (s.sim.net, s.sim.tags)) h.2.1.apart (t := t) (by omega)).mono (fun y hy => ?_)
        (by simp [cost, hears])
      obtain ⟨-, h2, -, S', gr⟩ := hy
      refine ⟨rfl, S', ?_, by have := gr.card; simp only [cost] at hm ⊢; omega⟩
      simp only [comp_apply, h2]
      exact keep gr
    | key =>
      erw [onTables, lawWith, PMF.pure_map]
      exact (Likely.pure ⟨rfl, S, keep (.refl h.2.1.apart), by omega⟩).mono (fun _ => id) zero_le
end Common.Channels
