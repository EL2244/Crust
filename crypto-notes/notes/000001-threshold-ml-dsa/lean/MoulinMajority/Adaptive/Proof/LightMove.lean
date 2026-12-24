import MoulinMajority.Adaptive.Proof.LightCommitReply
/-! # The light simulator: the moves other than an abort -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type}

abbrev Opened (G : Setup) := List (Party G × Task G × ℕ)
def standOf (z : Stand G) (f : α → β) (o : α → Opened G) (r : Ends G α) : (β × Stand G) × Notes G :=
  ((f r.1.1.1, { z with w := r.1.1.2, s := r.1.2, opened := o r.1.1.1 }), r.2)
def keptOf (k : Kept G) (r : (β × Stand G) × Notes G) : β × Kept G := (r.1.1, { k with z := r.1.2, n := r.2 })
def flatOf (r : (β × Stand G) × Notes G) : β × Stand G × Notes G := (r.1.1, r.1.2, r.2)
theorem Tracks.finish {k : Kept G} {K} {p' : Ghost G → OverIdeal (Ends G α)} {p} (h : Tracks k.owed K p' p) (f : α → β) (o : α → Opened G) :
    (∀ U, flatOf <$> standOf (full k U).1 f o <$> p' U = (fun r => (r.1, full r.2 U)) <$> keptOf k <$> standOf k.z f o <$> p) ∧
      Leaves (fun r => Stays k K r.2) (keptOf k <$> standOf k.z f o <$> p) := by
  refine ⟨fun U => ?_, leaves_map (leaves_map (MoulinMajority.LightSimulator.leaves_mono (fun r e => ⟨e.1, e.2, rfl, rfl⟩) h.2))⟩
  rw [h.1 U]
  simp only [Functor.map_map]
  rfl
theorem heavy_move (x : Move G) (y : Stand G × Notes G) : Sim.answer ∅ (.move x) y =
    flatOf <$> (y.1.move (Sim.hooksAt y.1.fallen) (Sim.modeAt y.1.fallen y.1.fallen) x).run y.2 := by
  simp only [Sim.answer, union_empty]; rfl
def seatsOf (k : Kept G) : Move G → Finset (Party G) | .reply c .. => k.z.w.runs[c]?.elim ∅ fun a => seats a.transcript.task | _ => ∅
theorem light_move (x : Move G) (k : Kept G) : move x k =
    keptOf k <$> (k.z.move (Sim.hooksAt k.z.fallen) (modeFor k.z.fallen (seatsOf k x)) x).run k.n := by cases x <;> rfl
section
variable (η : Hooks G (Sims G)) (μ : Mode G (M G)) (z : Stand G) (n : Notes G)
theorem run_host (x : Move G) : ((fun r => (r.1, ({ z with w := r.2.1, s := r.2.2 } : Stand G))) <$> @host (Bad.of z.fallen) G _ _ μ x (z.w, z.s)).run n =
    standOf z id (fun _ => z.opened) <$> @Adaptive.answer (Bad.of z.fallen) G _ _ Task.plan μ x z.w z.s n := by
  simp only [host, StateT.run_map, Functor.map_map]; rfl
theorem run_start (j t) : (z.move η μ (.start j t)).run n = standOf z id (fun _ => z.opened) <$> @begin G _ _ (Bad.of z.fallen) μ j t z.w z.s n := by
  simp only [Stand.move, StateT.run_map]; rfl
theorem run_sign (c ts msg) : (z.move η μ (.online (.sign c ts msg))).run n = standOf z (·.1) (fun y => z.opened ++ y.2) <$>
    (fun r => (((id r.1.1, z.w), r.1.2), r.2)) <$> State.open η c ts msg z.s n := by
  simp only [Stand.move, StateT.run_map, Functor.map_map]; rfl
theorem run_online [Bad] (x : OnlineMove G) (w : World G) (s : State G) : Adaptive.answer Task.plan μ (.online x) w s n =
    (fun r => (((id r.1.1, w), r.1.2), r.2)) <$> μ.online x s n := run_pair ..
end
theorem names_full (k : Kept G) (U : Ghost G) (c : ℕ) (p : Private G) : (full k U).1.names c p = k.z.names c p := by
  refine if_congr ?_ rfl rfl
  rw [show (full k U).1.w.runs[c]? = k.z.w.runs[c]?.map (fillRun k.owed U.tables) from List.getElem?_map ..]
  cases k.z.w.runs[c]? with
  | none => simp
  | some a => simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']; rfl
theorem run_table (ν : PMF (Coins G)) (f : Table G → M G α) (s : State G) (n : Notes G) :
    (((fun z n => (fun ω => ((ω.T, z), { n with coins := n.coins ++ [ω] })) <$> sample ν : M G (Table G)) >>= f : M G α) s n) =
      sample ν >>= fun ω => f ω.T s { n with coins := n.coins ++ [ω] } := rfl

/-- A move draws no streams, and the two simulators take the same step, or it draws the streams of a new session first. -/
theorem move_cases (hG : G.Fit) {k : Kept G} (i : Inv k) (x : Move G) (hx : ∀ c, x ≠ .abort c) :
    ((∀ U, Sim.answer ∅ (.move x) (full k U) = (fun r => (r.1, full r.2 U)) <$> move x k) ∧
      Leaves (fun r => Stays k (keys k.z.w) r.2) (move x k)) ∨
    ∃ I ∉ keys k.z.w, ∃ (rest : Coins G → OverIdeal (x.Reply × Kept G)) (rest' : Ghost G → Coins G → OverIdeal (x.Reply × Stand G × Notes G)),
      move x k = sample (coinsFor (seats I.1)) >>= rest ∧ (∀ U, Sim.answer ∅ (.move x) (full k U) = sample (coinLaw G) >>= rest' U) ∧
      (∀ U ω u, rest' U (merge (seats I.1) ω u) = (fun r => (r.1, full r.2 (update U I u))) <$> rest ω) ∧
      ∀ ω, Leaves (fun r => Stays k (keys k.z.w ++ [I]) r.2) (rest ω) := by
  let _ := Bad.of k.z.fallen
  let F := k.z.fallen
  have online (x : OnlineMove G) : Tracks k.owed (keys k.z.w)
      (fun U => Adaptive.answer Task.plan (Sim.modeAt F F) (.online x) (fill k.owed U.tables k.z.w) k.z.s (fillNotes k.z.w U k.n))
      (Adaptive.answer Task.plan (modeFor F ∅) (.online x) k.z.w k.z.s k.n) :=
    ((framed_answer F x k.z.s).tracks i id).of_eq (fun U => run_online ..) (by rw [run_online, (mode_parts F ∅).2.2.2.2]; rfl)
  have quiet {α : Type} {p' : Ghost G → OverIdeal (Ends G α)} {p} (h : Tracks k.owed (keys k.z.w) p' p) (f : α → x.Reply) (o : α → Opened G)
      (e' : ∀ U, ((full k U).1.move (Sim.hooksAt F) (Sim.modeAt F F) x).run (full k U).2 = standOf (full k U).1 f o <$> p' U)
      (e : (k.z.move (Sim.hooksAt F) (modeFor F (seatsOf k x)) x).run k.n = standOf k.z f o <$> p) :
      (∀ U, Sim.answer ∅ (.move x) (full k U) = (fun r => (r.1, full r.2 U)) <$> move x k) ∧ Leaves (fun r => Stays k (keys k.z.w) r.2) (move x k) := by
    rw [light_move, e]
    exact ⟨fun U => (heavy_move x _).trans ((congrArg _ (e' U)).trans ((h.finish f o).1 U)), (h.finish f o).2⟩
  have hv (U : Ghost G) := run_host (Sim.modeAt F F) (full k U).1 (full k U).2
  have lt (S) := run_host (modeFor F S) k.z k.n
  rcases x with ⟨j, t⟩ | ⟨c, r, p⟩ | c | _ | (y | ⟨c, r, p⟩ | ⟨c, ts, msg⟩ | _)
  · exact .inl (quiet (begin_tracks hG i F ∅ j t k.z.s) id (fun _ => k.z.opened) (fun U => run_start _ _ (full k U).1 _ j t) (run_start _ _ k.z _ j t))
  · let p' := k.z.names c p
    let S := seatsOf k (.reply c r p)
    have hv' (U : Ghost G) : ((full k U).1.move (Sim.hooksAt F) (Sim.modeAt F F) (.reply c r p)).run (full k U).2 = standOf (full k U).1 id (fun _ => k.z.opened) <$>
        Adaptive.answer Task.plan (Sim.modeAt F F) (.reply c r p') (fill k.owed U.tables k.z.w) k.z.s (fillNotes k.z.w U k.n) :=
      (hv U (.reply c r ((full k U).1.names c p))).trans (by rw [names_full]; rfl)
    have go (h : Tracks k.owed (keys k.z.w)
        (fun U => Adaptive.answer Task.plan (Sim.modeAt F F) (.reply c r p') (fill k.owed U.tables k.z.w) k.z.s (fillNotes k.z.w U k.n))
        (Adaptive.answer Task.plan (modeFor F S) (.reply c r p') k.z.w k.z.s k.n)) := quiet h id (fun _ => k.z.opened) hv' (lt S (.reply c r p'))
    have at' (U : Ghost G) : (fill k.owed U.tables k.z.w).runs[c]? = k.z.w.runs[c]?.map (fillRun k.owed U.tables) := List.getElem?_map ..
    cases ha : k.z.w.runs[c]? with
    | none =>
      refine .inl (go ((Tracks.pure i Response.quiet k.z.s).of_eq (fun U => ?_) ?_))
      · rw [reply_none _ (by rw [at', ha]; rfl)]; rfl
      · rw [reply_none _ ha]; rfl
    | some a =>
      have ha' (U : Ghost G) : (fill k.owed U.tables k.z.w).runs[c]? = some (fillRun k.owed U.tables a) := by rw [at', ha]; rfl
      have g := Sane.runs i c a ha
      have halt := Sane.set i (b := { a with wait := none }) ⟨g.ok, g.seat, nofun, g.named⟩
        (fun x u J v => by obtain rfl : a = x := Option.some.inj (ha.symm.trans u); exact ⟨rfl, v, fun _ h => h⟩) k.z.w.tags
      cases e : took k.z.w r p' a with
      | none =>
        refine .inl (go ((Tracks.pure i Response.quiet k.z.s).of_eq (fun U => ?_) ?_))
        · rw [reply_idle _ (ha' U) ((took_fill _).trans e)]; rfl
        · rw [reply_idle _ ha e]; rfl
      | some y =>
        by_cases q : Wrong k.z.w c r a
        · refine .inl (go ((Tracks.pure halt Response.quiet k.z.s).of_eq (fun U => ?_) ?_))
          · rw [reply_wrong _ (ha' U) ((took_fill _).trans e) ((wrong_fill _).2 q), fill_set]; rfl
          · rw [reply_wrong _ ha e q]; rfl
        cases y with
        | inl y =>
          refine .inl (go ((Tracks.pure halt y k.z.s).of_eq (fun U => ?_) ?_))
          · rw [reply_ends _ (ha' U) ((took_fill _).trans e) (mt (wrong_fill _).1 q), fill_set]; rfl
          · rw [reply_ends _ ha e q]; rfl
        | inr κ =>
          obtain ⟨I, u⟩ : ∃ I, Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I :=
            Option.isSome_iff_exists.1 (by simp [Transcript.sid])
          obtain ⟨k₀, hk, l, rfl⟩ := take_gives_inr e
          have o := g.flow k₀ hk r l
          have first (n : a.transcript.past.length = 0) : r.nonces a.party = .inl c := (not_not.1 fun x => q ⟨n, x⟩).1
          have e₁ (U : Ghost G) := reply_goes (Sim.modeAt F F) (I := I) (ha' U) ((took_fill _).trans e) (mt (wrong_fill _).1 q) u
          have e₂ := reply_goes (modeFor F S) ha e q u
          by_cases m : I ∈ keys k.z.w
          · refine .inl (go ((rest_tracks (F := F) (p := p') hG i ha o first u m k.z.s).of_eq (fun U => ?_) ?_))
            · rw [e₁, if_pos (mem_keys.1 ((keys_fill ..).symm ▸ m))]
            · rw [e₂, if_pos (mem_keys.1 m), rest_mode]
          let k' (ω : Coins G) : Kept G := { k with
            z := { k.z with w := { k.z.w with tables := (I, ω.T) :: k.z.w.tables } }, n := { k.n with coins := k.n.coins ++ [ω] } }
          have tr (ω : Coins G) := (rest_tracks (F := F) (p := p') hG (Sane.table i I ω) ha o first u (by rw [keys_cons]; simp) k.z.s).finish (k := k' ω) id
            fun _ => k.z.opened
          refine .inr ⟨I, m, fun ω => keptOf (k' ω) <$> standOf (k' ω).z id (fun _ => k.z.opened) <$>
              rest (Sim.modeAt F F) c r p' a (k₀ r l) (k' ω).z.w k.z.s (k' ω).n,
            fun U ω => flatOf <$> standOf (full k U).1 id (fun _ => k.z.opened) <$>
              rest (Sim.modeAt F F) c r p' (fillRun k.owed U.tables a) (k₀ r l)
                { fill k.owed U.tables k.z.w with tables := (I, ω.T) :: (fill k.owed U.tables k.z.w).tables } k.z.s
                { fillNotes k.z.w U k.n with coins := (fillNotes k.z.w U k.n).coins ++ [ω] }, ?_, fun U => ?_, fun U ω v => ?_, fun ω => ?_⟩
          · have eS : S = seats I.1 := by simp only [S, seatsOf, ha, Option.elim, rid_task u]
            rw [light_move]
            refine (congrArg _ (lt S (.reply c r p'))).trans ?_
            rw [e₂, if_neg (mt mem_keys.2 m)]
            simp only [rest_mode]
            rw [← eS]
            exact congrArg (fun x => keptOf k <$> standOf k.z id (fun _ => k.z.opened) <$> x) (run_table (coinsFor S) _ k.z.s k.n)
          · refine (heavy_move _ _).trans ((congrArg _ (hv' U)).trans ?_)
            rw [e₁, if_neg (mt mem_keys.2 ((keys_fill ..).symm ▸ m))]
            exact congrArg (fun x => flatOf <$> standOf (full k U).1 id (fun _ => k.z.opened) <$> x) (run_table (coinLaw G) _ k.z.s _)
          · refine Eq.trans ?_ ((tr ω).1 (update U I v))
            dsimp only
            rw [← fill_new i m, ← notes_new i m, fillRun_update g m]
            rfl
          · have := (tr ω).2
            rw [keys_cons] at this
            exact this
  · exact (hx c rfl).elim
  · refine .inl (quiet ((Tracks.pure i (k.z.w.tags, k.z.w.runs.length) k.z.s).of_eq
      (p' := fun U => Adaptive.answer Task.plan (Sim.modeAt F F) .look (fill k.owed U.tables k.z.w) k.z.s (fillNotes k.z.w U k.n))
      (p := Adaptive.answer Task.plan (modeFor F ∅) .look k.z.w k.z.s k.n) (fun U => ?_) rfl) id (fun _ => k.z.opened) (hv · .look) (lt ∅ .look))
    rw [← show (fill k.owed U.tables k.z.w).runs.length = k.z.w.runs.length from List.length_map ..]; rfl
  · exact .inl (quiet (online _) id (fun _ => k.z.opened) (hv · (.online (.ora y))) (lt ∅ (.online (.ora y))))
  · exact .inl (quiet (online _) id (fun _ => k.z.opened) (hv · (.online (.next c r p))) (lt ∅ (.online (.next c r p))))
  · exact .inl (quiet ((framed_open F c ts msg k.z.s).tracks i id) (·.1) (fun y => k.z.opened ++ y.2) (fun U => run_sign _ _ (full k U).1 _ c ts msg)
      (run_sign _ _ k.z _ c ts msg))
  · exact .inl (quiet (online _) id (fun _ => k.z.opened) (hv · (.online .look)) (lt ∅ (.online .look)))
end MoulinMajority.Adaptive.Light
