import RimeCapped.Levers.Proof.Any.Front.Rules
import RimeCapped.Levers.Proof.Front.CommitLaw
/-! # Any T of N: Commit in the direct game and in the middle game -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Mid (made result mean_streams)
open RimeCapped.Mid (each_map_law mean_every)
variable {G : Sharing} {D : Draws G} {α β γ : Type} {i : Party G} {a : Rho × Mat} {key : Key G} {b N Q : ℕ} {t : St G} {ω : Hidden G.ρ}
  {T T' : Table D} {g : Dig} {v : Rec G} {σ : Secret G.ρ}

/-- The last three calls of Commit. -/
def streams (D : Draws G) (i : Party G) (g tk : Dig) (f : Seed × Seed → Dig × Option (LowPads G.ρ) → Dig × Option (HighPads G.ρ) → α) : Code D α :=
  call (cell (.seeds tk)) >>= fun s : Seed × Seed => call (cell (.low g i s.1)) >>= fun lo => call (cell (.high g i s.2)) >>= fun hi =>
    pure (f s lo hi)
theorem commit_run (A : Mat) : (Direct.commit D i A g).run = (sample (unif Seed) >>= fun fr => call (cell (.token g i fr)) >>= fun lb : Dig =>
    call (sealed (.own i lb)) >>= fun tk : Dig => each G.ρ.K (fun j => D.nonce A <$> Code.ask D (.draw tk 0 j)) >>= fun ys =>
      (every ys).elim (pure none) fun y => streams D i g tk (result A tk (some y)) : Code D _) := by
  simp only [Direct.commit, need, OptionT.run_bind, OptionT.run_monadLift, OptionT.run_mk, Option.elimM, bind_map_left, Option.elim_some,
    pure_bind, monadLift_self, streams]
  refine bind_congr fun fr => bind_congr fun lb => bind_congr fun tk => bind_congr fun ys => ?_
  rcases every ys with _ | y
  · rfl
  refine bind_congr fun s => bind_congr fun lo => bind_congr fun hi => ?_
  obtain ⟨cm, _ | p⟩ := lo
  · rfl
  obtain ⟨cm', _ | p'⟩ := hi <;> rfl

/-! ## The new record -/
theorem mem_entered_none : v ∈ (entered t i none).all ↔ v = .new t.count i 0 0 ∨ v ∈ t.all := by
  simp only [entered, St.all, Option.elim_none, List.mem_append, List.mem_cons]; exact or_left_comm
theorem mem_entered_some {r} : v ∈ (entered t i (some r)).all ↔ v = .new t.count i 1 r ∨ v ∈ t.all := by
  simp only [entered, St.all, Option.elim_some, List.mem_append, List.mem_singleton]; tauto
theorem agree_dead (hs : t.Shape) {σ' : Secret G.ρ} (e : σ.fresh = σ'.fresh ∧ σ.tk = σ'.tk ∧ σ.sd = σ'.sd ∧ σ.sd' = σ'.sd') :
    Agree (entered t i none) (update ω t.count σ) (update ω t.count σ') := fun v hv => by
  rcases mem_entered_none.1 hv with rfl | c
  · simp only [Rec.new, update_self]
    exact ⟨e.1, e.2.1, fun _ => e.2.2.1, fun _ => e.2.2.2, fun c => absurd c (by simp)⟩
  · rw [update_of_ne (hs.lt v c).ne, update_of_ne (hs.lt v c).ne]; exact .refl _ _
theorem real_entered (hs : t.Shape) (σ : Secret G.ρ) (r : Option (Dig × Dig × (Fin G.ρ.K → G.ρ.Index))) :
    (entered t i r).real (update ω t.count σ) = { t.real ω with sessions := (t.real ω).sessions ++
      (r.map fun r => (i, .committed ⟨σ.tk, σ.sd, σ.sd', r.1, r.2.1, σ.fine, σ.y⟩)).toList } := by
  have e : (t.sessions.map fun u => (u.i, u.fill (update ω t.count σ u.run))) = t.sessions.map fun u => (u.i, u.fill (ω u.run)) :=
    List.map_congr_left fun u hu => by rw [update_of_ne (hs.lt u (St.mem_all hu)).ne]
  rcases r with _ | r
  · simp only [entered, St.real, Option.elim_none, e, Option.map_none, Option.toList_none, List.append_nil]
  · simp only [entered, St.real, Option.elim_some, List.map_append, e, Option.map_some, Option.toList_some, List.map_singleton, Rec.new,
      update_self]
    rfl

/-! ## The law of the middle game -/
/-- The reply, the state and the secrets after Commit, from all its draws. -/
def landed (A : Mat) (t : St G) (i : Party G) (T' : Table D) (ω : Hidden G.ρ) (fr : Seed) (tk : Dig) (o : Option (Fin G.ρ.K → Pair))
    (s : Seed × Seed) (lo : Dig × Option (LowPads G.ρ)) (hi : Dig × Option (HighPads G.ρ)) :
    (Option (Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) × St G × Table D) × Hidden G.ρ :=
  let v := o.bind fun y => made A y lo hi
  ((v.map (·.1), entered t i (v.map (·.1)), T'), update ω t.count ⟨fr, tk, s.1, s.2, o.getD 0, (v.map (·.2)).getD 0⟩)
def eagerCommit (D : Draws G) (A : Mat) (t : St G) (i : Party G) (T' : Table D) (ω : Hidden G.ρ) :=
  (unif Seed).bind fun fr => (unif Dig).bind fun _ => (unif Dig).bind fun tk => (each G.ρ.K fun _ => D.coins).bind fun w =>
    (unif (Seed × Seed)).bind fun s => (padded D.short _).bind fun lo => (padded D.short' _).bind fun hi =>
      pure (landed A t i T' ω fr tk (every fun j => D.nonce A (w j)) s lo hi)
theorem commit_law (hs : t.Shape) (hg : t.gid.isSome ∧ i ∉ G.C.1)
    (Φ : Option (Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) × St G × Table D → Hidden G.ρ → ℝ≥0∞)
    (hΦ : ∀ r ω ω', Agree r.2.1 ω ω' → Φ r ω = Φ r ω') :
    mean (hidden D.toDraws a.2 t.count) (fun ω => mean (eagerCommit D a.2 t i T' ω) fun r => Φ r.1 r.2) =
      mean (answer D a key (.commit i) (t, T')) fun r => mean (hidden D.toDraws a.2 r.2.1.count) (Φ r) := by
  have R : mean (answer D a key (.commit i) (t, T')) (fun r => mean (hidden D.toDraws a.2 r.2.1.count) (Φ r)) =
      mean (every <$> each G.ρ.K fun _ => D.nonce a.2 <$> D.coins) fun o => mean D.short fun out => mean D.short' fun out' =>
        mean (unif (Dig × Dig × (Fin G.ρ.K → G.ρ.Index))) fun r => mean (hidden D.toDraws a.2 t.count) fun ω =>
          mean (secret D.toDraws a.2) fun σ =>
          let v := if o.isSome ∧ ¬ out ∧ ¬ out' then some r else none
          Φ (v, entered t i v, T') (update ω t.count σ) := by
    simp only [answer, if_pos hg, commit, mean_map', mean_bind', mean_pure']
    refine congrArg _ (funext fun o => congrArg _ (funext fun out => congrArg _ (funext fun out' => congrArg _ (funext fun r => ?_))))
    split_ifs <;> simp only [entered, Option.elim, Levers.Mid.hidden, mean_bind, mean_map]
  rw [R]
  simp only [mean_comm _ (hidden D.toDraws a.2 t.count)]
  refine congrArg _ (funext fun ω => ?_)
  have L : mean (eagerCommit D a.2 t i T' ω) (fun r => Φ r.1 r.2) = mean (unif Seed) fun fr => mean (unif Dig) fun tk =>
      mean (every <$> each G.ρ.K fun _ => D.nonce a.2 <$> D.coins) fun o => mean (each G.ρ.K fun _ => D.laws.nonce a.2) fun y =>
        mean (unif Seed) fun sd => mean (unif Seed) fun sd' => mean D.short fun out => mean D.short' fun out' =>
          mean (unif (Dig × Dig × (Fin G.ρ.K → G.ρ.Index))) fun r => mean (unif (Fin G.ρ.K → G.ρ.Fine)) fun f =>
            let v := if o.isSome ∧ ¬ out ∧ ¬ out' then some r else none
            Φ (v, entered t i v, T') (update ω t.count ⟨fr, tk, sd, sd', y, f⟩) := by
    simp only [eagerCommit, mean_bind, mean_pure', mean_const]
    refine congrArg _ (funext fun fr => congrArg _ (funext fun tk => ?_))
    let g : Option (Fin G.ρ.K → Pair) → ℝ≥0∞ := fun o => mean (unif (Seed × Seed)) fun s => mean (padded D.short _) fun lo =>
      mean (padded D.short' _) fun hi => Φ (landed a.2 t i T' ω fr tk o s lo hi).1 (landed a.2 t i T' ω fr tk o s lo hi).2
    have : mean (each G.ρ.K fun _ => D.coins) (fun w => g (every fun j => D.nonce a.2 (w j))) =
        mean (every <$> each G.ρ.K fun _ => D.nonce a.2 <$> D.coins) g := by
      rw [each_map_law D.coins fun _ => D.nonce a.2, mean_map', mean_map']
    refine this.trans ((mean_every _ g).trans ?_)
    refine congrArg _ (funext fun o => congrArg _ (funext fun y => ?_))
    simp only [g, mean_unif_prod (α := Seed)]
    refine congrArg _ (funext fun sd => congrArg _ (funext fun sd' => ?_))
    have idle : ∀ y y' f f', Φ (none, entered t i none, T') (update ω t.count ⟨fr, tk, sd, sd', y, f⟩) =
        Φ (none, entered t i none, T') (update ω t.count ⟨fr, tk, sd, sd', y', f'⟩) := fun y y' f f' =>
      hΦ _ _ _ (agree_dead hs ⟨rfl, rfl, rfl, rfl⟩)
    rcases o with _ | y₀
    · simp only [landed, Option.map_none, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_and, if_false, mean_const,
        idle _ y _ 0]
    · refine (mean_streams (D := D.toDraws) a.2 y fun v => Φ (v.map (·.1), entered t i (v.map (·.1)), T')
        (update ω t.count ⟨fr, tk, sd, sd', y, (v.map (·.2)).getD 0⟩)).trans ?_
      refine congrArg _ (funext fun out => congrArg _ (funext fun out' => congrArg _ (funext fun r => congrArg _ (funext fun f => ?_))))
      simp only [Option.isSome_some, true_and]
      split_ifs
      · rfl
      · exact idle _ _ _ _
  rw [L]
  generalize (every <$> each G.ρ.K fun _ => D.nonce a.2 <$> D.coins) = O
  simp only [secret, mean_bind', mean_pure']
  generalize (each G.ρ.K fun _ => D.laws.nonce a.2) = Y
  generalize unif (Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) = R'
  simp only [mean_comm Y (unif Seed), mean_comm _ O, mean_comm Y D.short, mean_comm Y D.short', mean_comm Y R',
    mean_comm (unif Seed) D.short, mean_comm (unif Seed) D.short', mean_comm (unif Seed) R',
    mean_comm (unif Dig) D.short, mean_comm (unif Dig) D.short', mean_comm (unif Dig) R']

/-! ## The relation with a new secret -/
theorem shape_entered (hs : t.Shape) (hg : t.gid.isSome) (r) : (entered t i r).Shape := by
  have nd (u : Rec G) (e : u.run = t.count) : ((u :: t.all).map (·.run)).Nodup := List.nodup_cons.2 ⟨fun c => by
    obtain ⟨w, hw, q⟩ := List.mem_map.1 c
    exact (hs.lt w hw).ne (q.trans e), hs.nodup⟩
  have len := hs.length
  rcases r with _ | r
  · refine ⟨(List.perm_middle.map _).nodup_iff.2 (nd _ rfl), fun u hu => ?_, ?_, fun _ => hg, fun u hu => ?_⟩
    · rcases mem_entered_none.1 hu with rfl | c
      exacts [Nat.lt_succ_self _, (hs.lt u c).trans (Nat.lt_succ_self _)]
    · simp only [entered, St.all, Option.elim_none, List.length_append, List.length_cons] at len ⊢; omega
    · rcases List.mem_cons.1 hu with rfl | c
      exacts [⟨rfl, rfl⟩, hs.dead u c]
  · refine ⟨?_, fun u hu => ?_, ?_, fun _ => hg, hs.dead⟩
    · rw [show (entered t i (some r)).all = t.sessions ++ .new t.count i 1 r :: t.dead from List.append_assoc ..]
      exact (List.perm_middle.map _).nodup_iff.2 (nd _ rfl)
    · rcases mem_entered_some.1 hu with rfl | c
      exacts [Nat.lt_succ_self _, (hs.lt u c).trans (Nat.lt_succ_self _)]
    · simp only [entered, St.all, Option.elim_some, List.length_append, List.length_singleton] at len ⊢; omega
/-- A new secret that names new cells alone. -/
theorem Tabs.enter (h : Tabs a b t ω T T') (hg : t.gid.isSome) (hσ : ∀ z, Hides t.gid σ (.new t.count i 0 0) z → T z = none ∧ ¬ Covered t ω z) :
    Tabs a b (entered t i none) (update ω t.count σ) T T' := by
  have old : ∀ u ∈ t.all, update ω t.count σ u.run = ω u.run := fun u hu => update_of_ne (h.shape.lt u hu).ne _ _
  have new : update ω t.count σ (Rec.new t.count i 0 0).run = σ := update_self ..
  have B (z) : Covered (entered t i none) (update ω t.count σ) z ↔ Covered t ω z ∨ Hides t.gid σ (.new t.count i 0 0) z := by
    constructor
    · rintro (c | ⟨u, hu, c⟩)
      · exact .inl (.inl c)
      · rcases mem_entered_none.1 hu with rfl | p
        exacts [.inr (new ▸ c), .inl (.inr ⟨u, p, old u p ▸ c⟩)]
    · rintro ((c | ⟨u, hu, c⟩) | c)
      exacts [.inl c, .inr ⟨u, mem_entered_none.2 (.inr hu), (old u hu).symm ▸ c⟩, .inr ⟨_, mem_entered_none.2 (.inl rfl), new.symm ▸ c⟩]
  refine ⟨⟨fun z c => h.same z fun q => c ((B z).2 (.inl q)), fun z c => ?_, fun u hu w hw z c c' => ?_, h.size, h.clean,
    fun g e u hu => (old u (St.mem_all hu)).symm ▸ h.own g e u hu, h.shown, h.joined, h.aims, fun u hu n j c => ?_, h.aimed, h.cm,
    shape_entered h.shape hg _, h.begun, h.keyed⟩, fun g e => ⟨(h.guards g e).opened, (h.guards g e).revealed⟩, h.seals.frame ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ((B z).1 c).elim (h.blank z) fun c => (h.same z (hσ z c).2).symm.trans (hσ z c).1
  · rcases mem_entered_none.1 hu with rfl | p <;> rcases mem_entered_none.1 hw with rfl | p'
    · rfl
    · exact ((hσ z (new ▸ c)).2 (.inr ⟨w, p', old w p' ▸ c'⟩)).elim
    · exact ((hσ z (new ▸ c')).2 (.inr ⟨u, p, old u p ▸ c⟩)).elim
    · exact h.apart u p w p' z (old u p ▸ c) (old w p' ▸ c')
  · rcases mem_entered_none.1 hu with rfl | p
    · simp [Rec.Pending, Rec.new] at c
    · exact (old u p).symm ▸ h.unread u p n j c
/-- The record of a run becomes a session. -/
theorem Tabs.handle {r} (hs : t.Shape) (hg : t.gid = some g) (h : Tabs a b (entered t i none) ω T T') (own : Own a g (ω t.count) T (.new t.count i 1 r))
    (unread : ∀ n j, n ≠ 0 → T (cell (.draw (ω t.count).tk n j)) = none) (cm : ∀ u ∈ t.sessions, u.i = i → u.cm ≠ r.1) :
    Tabs a b (entered t i (some r)) ω T T' := by
  have A : ∀ u ∈ (entered t i (some r)).all, ∃ w ∈ (entered t i none).all, w.run = u.run ∧ ∀ z, Hides t.gid (ω u.run) u z ↔ Hides t.gid (ω w.run) w z :=
    fun u hu => by
    rcases mem_entered_some.1 hu with rfl | c
    · exact ⟨_, mem_entered_none.2 (.inl rfl), rfl, fun z => ⟨fun c => c.of_less rfl (fun _ => by simp [Rec.new]) fun _ => by simp [Rec.new],
        fun c => c.of_less rfl (fun _ => by simp [Rec.new]) fun _ => by simp [Rec.new]⟩⟩
    · exact ⟨u, mem_entered_none.2 (.inr c), rfl, fun _ => .rfl⟩
  have B (z) : Covered (entered t i (some r)) ω z ↔ Covered (entered t i none) ω z := by
    refine or_congr_right ⟨fun ⟨u, hu, c⟩ => let ⟨w, hw, _, q⟩ := A u hu; ⟨w, hw, (q z).1 c⟩, fun ⟨u, hu, c⟩ => ?_⟩
    rcases mem_entered_none.1 hu with rfl | p
    · exact ⟨_, mem_entered_some.2 (.inl rfl), Hides.of_less (u' := .new t.count i 0 0) c rfl (fun _ => by simp [Rec.new]) fun _ => by simp [Rec.new]⟩
    · exact ⟨u, mem_entered_some.2 (.inr p), c⟩
  have M {u : Rec G} : u ∈ (entered t i (some r)).sessions ↔ u ∈ t.sessions ∨ u = .new t.count i 1 r := by simp [entered]
  have up {u : Rec G} (hu : u ∈ (entered t i (some r)).sessions) (c : 2 ≤ u.passed) : u ∈ t.sessions :=
    (M.1 hu).resolve_right fun e => by simp [e, Rec.new] at c
  refine ⟨⟨fun z c => h.same z (mt (B z).2 c), fun z c => h.blank z ((B z).1 c), fun u hu w hw z c c' => ?_, h.size, h.clean,
    fun g' e u hu => ?_, fun g' e u hu => ?_, h.joined, h.aims, fun u hu n j c => ?_, h.aimed, fun u hu w hw c c' => ?_,
    shape_entered hs (by simp [hg]) _, fun u hu => ?_, fun u hu c => h.keyed u (up hu c) c⟩, fun g' e => ⟨fun u hu c S hS p => ?_, fun u hu c S hS p => ?_⟩,
    h.seals.frame ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨u', p, q, s⟩ := A u hu; obtain ⟨w', p', q', s'⟩ := A w hw
    exact q.symm.trans ((h.apart u' p w' p' z ((s z).1 c) ((s' z).1 c')).trans q')
  · rcases M.1 hu with p | rfl
    · exact h.own g' e u p
    · cases hg.symm.trans e; exact own
  · rcases M.1 hu with p | rfl
    · exact h.shown g' e u p
    · exact ⟨fun c => by simp [Rec.new] at c, fun c => by simp [Rec.new] at c, fun c => by simp [Rec.new] at c⟩
  · rcases mem_entered_some.1 hu with rfl | p
    · exact unread n j (by simpa [Rec.Pending, Rec.new] using c)
    · exact h.unread u (mem_entered_none.2 (.inr p)) n j c
  · rcases M.1 hu with p | rfl <;> rcases M.1 hw with p' | rfl
    exacts [h.cm u p w p' c c', absurd c' (cm u p c), absurd c'.symm (cm w p' c.symm), rfl]
  · rcases M.1 hu with p | rfl
    exacts [h.begun u p, le_rfl]
  · exact ((h.guards g' e).opened u (up hu c) c S hS fun l hl => let ⟨w, hw, q⟩ := p l hl; ⟨w, up hw q.2.1, q⟩).imp_right
      (Or.imp_left fun ⟨w, hw, q⟩ => ⟨w, M.2 (.inl hw), q⟩)
  · exact (h.guards g' e).revealed u (up hu (by omega)) c S hS fun l hl => let ⟨w, hw, q⟩ := p l hl; ⟨w, up hw (by omega), q⟩
end RimeCapped.Levers.Any.Middle
