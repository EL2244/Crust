import Refine.MoulinMajorityFull.Proof.JoinPlanBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G}

theorem RoundPlan.turn {q : Cont G β} (h : RoundPlan X view d t r q) (c p φ) (j : Host) (s : j.sound = true) :
    Turn X view d t (RoundPlan X view d t) r q c p φ j := by
  obtain ⟨I, a, b⟩ := h
  have := (b r q a).2 c p φ j s
  unfold Turn at this ⊢
  dsimp only at this ⊢
  rcases e : next X (q (some (c, p, φ))) (stepLine j) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | _ | _ | _ <;>
    rw [e] at this <;> first | exact this | exact ⟨⟨I, this.1, b⟩, this.2⟩
theorem plan_next {p : Paused G β} {c common private' φ h out tries M D} {g : Moved G}
    (hP : RoundPlan X view d t r p.prog) (hAt : r.At t p.H) (hs : h.sound = true) (hF : Fine X c p common private' φ h g)
    (hM : ∀ s' p', M s' p' → ∃ l, s'.1.1.links[c]? = some l ∧ Same l p'.H.l ∧ l.isOpen = true)
    (hA : Agree k out tries h M D g (next X (p.prog (some (common, private', φ))) (stepLine h)))
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := by assumption) :
    let r' := (r.heard X common private').kept t (g.1.getD [])
    Agree k out tries h (fun s' p' => M s' p' ∧ RoundPlan X view d t r' p'.prog ∧ r'.At t p'.H) D g
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  intro r'
  have T := RoundPlan.turn hP common private' φ h hs
  unfold Turn at T
  dsimp only at T
  rcases e : next X (p.prog (some (common, private', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, q, l'⟩ | _ | _ <;>
    rw [e] at T hA <;> try exact hA
  obtain ⟨a, p', rfl, b, c'⟩ := hA
  obtain ⟨l, u, same, o⟩ := hM _ _ b
  obtain ⟨e1, e2, e3, e4⟩ := hF.2 l u o
  have same' : r'.kind = r.kind ∧ r'.party = r.party ∧ r'.round = r.round + 1 := by
    simp only [r']; rw [heard_eq]; unfold RunOf.kept; dsimp only
    split_ifs with h1 h2 <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h2.2 hpass
  refine ⟨a, p', rfl, ⟨b, by simp only [r', a]; exact T.1, same.t ▸ e1.trans hAt.1, same.party ▸ same'.2.1 ▸ e2.trans hAt.2.1,
    fun z => ?_⟩, c'⟩
  have := hAt.2.2 (same'.1 ▸ z)
  exact ⟨same.attempts ▸ e3.trans this.1, by rw [← same.n, same'.2.2]; omega⟩
theorem fit_reads {s : St G} (hR : r.Reads s t) (hk : r.kind = 2 ∨ r.kind = 5) (n a b c p) :
    (∃ t' ∈ r.task s, Fits' t' r.party n a b c p) ↔ Fits' t r.party n a b c p := by
  obtain ⟨S, key, K, rfl, e⟩ := hR hk
  rw [e]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  rcases K with ⟨K, _ | k, w⟩
  · exact Iff.rfl
  · exact Iff.rfl
theorem live_reads {s : St G} (hR : r.Reads s t) (hk : r.kind = 5) (m) :
    ((r.task s).map fun t => liveOf t r.party m).getD 0 = liveOf t r.party m := by
  obtain ⟨S, key, K, rfl, e⟩ := hR (.inr hk)
  rw [e]; rfl
theorem keeps_reads {s : St G} (hR : r.Reads s t) (hnh : t.slots = 0 ∨ r.party ∈ t.signers) (hk : r.kind = 2) (hs : r.slots ≠ 0)
    (hp : ¬ r.passed = true) : ∃ t' ∈ r.task s, r.party ∈ t'.signers := by
  obtain ⟨S, key, K, rfl, e⟩ := hR (.inl hk)
  rcases hnh with h0 | hkeep
  · exfalso
    simp only [RunOf.task, Option.map_eq_some_iff, if_neg hs, if_neg hp] at e
    obtain ⟨x, -, e⟩ := e
    obtain ⟨-, -, rfl⟩ := Task.batch.inj e
    exact hs h0
  · refine ⟨_, e, ?_⟩
    obtain ⟨K0, k0, w0⟩ := K; cases k0 <;> exact hkeep
theorem settles_of {p : Paused G β} {c common private' φ h out M D} {g : Moved G}
    (ht : t.Ok) (hP : RoundPlan X view d t r p.prog) (hAt : r.At t p.H) {f : Fault} (hh : Entered X f { r with kind := 0 } h)
    (store : r.Stores → ¬ h.Refuses r.storedUnder)
    (draws : ∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .source) l' → r.Wide → h.Draws X)
    (hF : Fine X c p common private' φ h g) (hout : ∀ v, (out v).getD [] = (view v).shown)
    (hA : ∀ h' : Host, h'.seed = h.seed → h'.hedge = h.hedge → h'.calls = h.calls → h'.tape = h.tape →
      Agree k out t.attempts h' M D g (next X (p.prog (some (common, private', φ))) (stepLine h')))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt))
    (hnh : t.slots = 0 ∨ r.party ∈ t.signers := by first | assumption | exact Or.inl (by assumption) | exact Or.inr (by assumption)) :
    Settles X view d t s j q n (r.heard X common private') key h (Closed c g)
      (s.after j q f n (r.heard X common private') key common private' g.1)
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  have kind := (hP.choose_spec.2 r _ hP.choose_spec.1).1
  have tries : t.attempts = 0 ↔ ¬ (r.kind = 2 ∨ r.kind = 5) := by
    cases t with
    | keygen => exact ⟨fun _ => by dsimp only at kind; omega, fun _ => rfl⟩
    | batch S key n =>
      obtain ⟨K, k, w⟩ := n
      exact ⟨fun z => by have : 4 ≤ K := ht.2.2.2.1; have : K = 0 := z; omega, fun z => absurd kind z⟩
    | reshare => exact ⟨fun _ => by dsimp only at kind; split at kind <;> omega, fun _ => rfl⟩
  have other (h' : Host) (e1 : h'.seed = h.seed) (e2 : h'.hedge = h.hedge) (e3 : h'.calls = h.calls) (e4 : h'.tape = h.tape)
      (sound : h'.sound = true) (at' : r.Stores ∨ r.Wide)
      (w : ∃ m k' l', next X (p.prog (some (common, private', φ))) (stepLine h') = .wait (some m) k' l') :
      ∃ m, g.1 = some m ∧ m.length ≠ 1 ∧ m ≠ [] := by
    obtain ⟨m, k', l', e⟩ := w
    have T := RoundPlan.turn hP common private' φ h' sound
    have A := hA h' e1 e2 e3 e4
    unfold Turn at T
    dsimp only at T
    rw [e] at T A
    exact ⟨m, A.1, T.2.2.1, T.2.2.2.1 (.inr at')⟩
  have T := RoundPlan.turn hP common private' φ h hh.sound
  have A := hA h rfl rfl rfl rfl
  have F := hF.1
  unfold Turn at T
  dsimp only at T
  generalize hr : r.heard X common private' = r' at T ⊢
  have e0 : r' = { r with sid := r'.sid, transcript := r'.transcript, rho := r'.rho, t := r'.t } := hr ▸ heard_eq r common private'
  have ek : r'.kind = r.kind := by rw [e0]
  have ef : r'.round = r.round := by rw [e0]
  have eS : r'.Stores ↔ r.Stores := by unfold RunOf.Stores; rw [ek, ef]
  have noPass : ¬ (r.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed = true ∧ r.round = packedPassAt ∧
      ∃ t ∈ r'.task s, r'.party ∈ t.signers) := by rw [e0]; exact fun x => hpass ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
  have noHelp : ¬ (r.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed = true ∧ r.round + 1 = packedPassAt ∧
      ¬ ∃ t ∈ r'.task s, r'.party ∈ t.signers) := by
    rw [e0]; exact fun x => x.2.2.2.2 (keeps_reads hR hnh x.1 x.2.1 x.2.2.1)
  have fits (hk : r.kind = 2 ∨ r.kind = 5) (n a b) :
      (∃ t' ∈ r'.task s, Fits' t' r'.party n a b common private') ↔ Fits' t r.party n a b common private' := by
    rw [← fit_reads hR hk, e0]; rfl
  rcases e : next X (p.prog (some (common, private', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, q', l'⟩ | _ | _ <;>
    rw [e] at T A <;> try exact T.elim
  · refine ⟨T.1, T.2.1, ?_⟩
    rcases A with a | a | ⟨z, b, a⟩
    · rw [a]; exact .inl rfl
    · obtain ⟨cl, u⟩ := F l' e
      obtain ⟨vw, echo⟩ := u a
      obtain ⟨nf, rep⟩ := T.2.2 vw
      have noR : ¬ r.Reports := fun R => by
        obtain ⟨x, v, l'', e'⟩ := rep R
        have k5 : r.kind ≠ 5 := by have := R.1; omega
        obtain ⟨z, n⟩ := hAt.2.2 k5
        have fl := R.2
        refine echo (hAt.1 ▸ tries.2 (by have := R.1; omega)) ?_ ?_ ?_ x v l'' e'
        · unfold storesAt at fl; split at fl <;> omega
        · unfold storesAt at fl; split at fl <;> omega
        · rw [Link.fields, if_pos z, hAt.1]
          cases t with
          | keygen => rw [show p.H.l.n = 27 by dsimp only at kind; simp only [storesAt, kind] at fl; simp at fl; omega]; exact ⟨_, _, _, rfl⟩
          | batch => have := R.1; dsimp only at kind; omega
          | reshare =>
            have : r.kind ≠ 1 := by dsimp only at kind; split at kind <;> omega
            rw [show p.H.l.n = 6 by simp only [storesAt, this] at fl; simp at fl; omega]; exact ⟨_, _, _, rfl⟩
      rw [a]
      unfold RunOf.Tested RunOf.Fit RunOf.Reports at *
      simp only [St.after, ek, ef, List.length_nil, Nat.zero_ne_one, if_false, and_true, ne_eq, not_true, false_and, and_false,
        if_true, true_and]
      by_cases k5 : r.kind = 5
      · rw [if_pos k5, if_neg]
        · exact .inl rfl
        · rintro ⟨x, y⟩
          refine nf (.inr ⟨k5, x⟩) ?_
          rw [if_pos k5, if_pos k5]; rw [fits (.inr k5), e0] at y; exact y
      · rw [if_neg k5]
        by_cases a1 : (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind
        · rw [if_pos a1]; exact .inl rfl
        rw [if_neg a1, if_neg noR]
        by_cases a3 : r.kind = 2 ∧ r.round = readyAt
        · rw [if_pos a3, if_neg]
          · exact .inl rfl
          · rw [fits (.inl a3.1)]
            exact fun a4 => nf (.inl a3) (by rw [if_neg k5, if_neg k5, a3.2]; exact a4)
        rw [if_neg a3]
        by_cases a5 : r.kind = 3 ∧ r.round = resharedAt
        · rw [if_pos a5]; exact .inl rfl
        rw [if_neg a5, if_neg noPass, if_neg noHelp,
          if_neg fun x => k5 x.1]
        simp only [if_neg fun x : r.kind = 5 ∧ r.round = 3 => k5 x.1]
        exact .inr ⟨cl, k5, by rw [← ek]; rfl⟩
    · rw [a]
      simp only [St.after, ek, List.length_singleton, if_true, if_neg (tries.1 z)]
      exact .inl trivial
  · obtain ⟨u, kd, b, lf⟩ := T
    obtain ⟨m, a1, a2⟩ := A
    obtain rfl : m = [b] := by simpa [lf] using a1.symm
    refine ⟨u, b, lf, ?_⟩
    rw [a2]
    simp only [St.after, ek, List.length_singleton, if_true, if_pos kd]
  · obtain ⟨W, no, sends, host⟩ := T
    have dr := draws l' e W
    have fails : f.fails = true := by
      by_contra x
      exact no ⟨⟨hh.sound, hh.lasts.2 (by simpa using x), dr.1⟩, dr⟩
    obtain ⟨m, a, a1, a2⟩ := other { h with lasts := 1 } rfl rfl rfl rfl hh.sound (.inr W)
      (sends _ ⟨hh.sound, one_pos, dr.1⟩ dr)
    refine ⟨host, ?_⟩
    rw [a]
    have k1 := W.1
    simp only [St.after, ek, ef, if_neg a1]
    rw [if_neg (by omega), if_pos ⟨W.1, W.2, a2, fails⟩]
  · obtain ⟨S, rest⟩ := T
    obtain ⟨unc, sends, host⟩ := rest (store S)
    obtain ⟨m, a, a1, a2⟩ := other { h with fault := fun _ => true } rfl rfl rfl rfl hh.sound (.inl S) sends
    refine ⟨host, ?_⟩
    rw [a]
    have k1 := S.1
    have fl := S.2
    simp only [St.after, ek, ef, if_neg a1]
    rw [if_neg (by omega), if_neg (by unfold storesAt wideAt at *; rintro ⟨x, y, -⟩; simp [x] at fl; omega), if_pos (And.intro k1 fl), if_neg a2,
      if_neg (by rw [← hh.confirms, unc]; decide)]
    rfl
  · obtain ⟨u, len, fit, kd⟩ := T
    refine ⟨u, ?_⟩
    rw [A.1, hout]
    unfold RunOf.Tested RunOf.Fit at fit
    generalize view v = w at len kd ⊢
    cases w with
    | report b =>
      obtain ⟨⟨k1, fl⟩, rfl⟩ := kd
      refine ⟨ek ▸ k1, ?_⟩
      simp only [St.after, Ending.shown, ek, ef, List.length_nil, Nat.zero_ne_one, if_false, ne_eq, not_true, false_and, and_false]
      rw [if_neg (by omega), if_neg (by omega), if_pos ⟨k1, fl⟩, hh.confirms]
    | ready y _ =>
      obtain ⟨k2, fl, rid, few, rd⟩ := kd
      refine ⟨ek ▸ k2, rid, few, ?_, by rw [e0]; exact rd⟩
      have fit := fit (.inl ⟨k2, fl⟩)
      rw [if_neg (by omega), if_neg (by omega), fl, ← fits (.inl k2)] at fit
      simp only [St.after, Ending.shown, ek, ef, List.length_nil, Nat.zero_ne_one, if_false, ne_eq, not_true, false_and, and_false]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨k2, fl⟩, if_pos ⟨trivial, fit⟩]
    | reshared m =>
      refine ⟨.inl (ek ▸ kd.1), ?_⟩
      have k3 := kd.1
      simp only [St.after, Ending.shown, ek, ef] at len ⊢
      rw [if_neg len, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos kd]
    | online m =>
      obtain ⟨k5, fl⟩ := kd
      refine ⟨ek ▸ k5, ?_⟩
      have at' : r.round = 3 ∨ r.round = 5 := fl.imp_left (·.1)
      have fit := fit (.inr ⟨k5, at'⟩)
      rw [if_pos k5, if_pos k5, ← fits (.inr k5)] at fit
      simp only [St.after, Ending.shown, ek, ef] at len ⊢
      rw [if_neg len]
      by_cases z : m.getD [] = []
      · rw [if_pos ⟨k5, z⟩, if_pos ⟨at', by rw [e0] at fit ⊢; exact fit⟩]
        cases m with
        | none => rfl
        | some m => obtain rfl : m = [] := z; rfl
      · rw [if_neg fun x => z x.2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg noPass, if_neg noHelp, if_pos ⟨k5, fl.resolve_left fun x => z (x.2 ▸ rfl)⟩]
        cases m with
        | none => exact absurd rfl z
        | some m => rfl
  · obtain ⟨-, nf, len, full, h₁, u, host⟩ := T
    rw [A.1]
    dsimp only [Settles]
    generalize m.getD [] = m at len full ⊢
    unfold RunOf.Final RunOf.Reports at nf
    by_cases S : r.Stores
    · rw [if_pos S] at host
      have w := host.2
      obtain ⟨-, _, _, _, _, _, _, _, _, e1⟩ := host.2
      refine ⟨h₁, u, e1 ▸ hh.sound, e1 ▸ rfl, by rw [if_pos (eS.2 S)]; exact w, ?_⟩
      have k1 := S.1
      have fl := S.2
      simp only [St.after, ek, ef, if_neg len, RunOf.kept, if_pos (eS.2 S)]
      rw [if_neg (by omega), if_neg (by unfold storesAt wideAt at *; rintro ⟨x, y, -⟩; simp [x] at fl; omega), if_pos (And.intro k1 fl),
        if_neg (full (.inr (.inl S))), if_pos (hh.confirms ▸ host.1)]
      rfl
    · rw [if_neg S] at host
      have keep : h₁.sound = true ∧ h₁.seed = h.seed ∧ h₁.files = h.files ∧ ¬ (r.Wide ∧ f.fails = true) := by
        split at host
        · obtain ⟨gv, rfl⟩ := host
          simp only [Host.fresh, if_pos (show (h.aim 3).Gives from gv)]
          exact ⟨hh.sound, rfl, rfl, fun x => by simp [hh.lasts.1 gv.2.1] at x⟩
        · next W => subst host; exact ⟨hh.sound, rfl, rfl, fun x => W x.1⟩
      refine ⟨h₁, u, keep.1, keep.2.1, by rw [if_neg (eS.not.2 S)]; exact keep.2.2.1, ?_⟩
      simp only [St.after, ek, ef, if_neg len, RunOf.kept, if_neg (eS.not.2 S)]
      rw [if_neg (show ¬ (t.slots ≠ 0 ∧ r.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed = true ∧ r.round = packedPassAt) from
          fun x => hpass (by rw [e0] at x; exact x.2)),
        if_neg fun x => full (.inl x.1) x.2, if_neg fun x => keep.2.2.2 ⟨⟨x.1, x.2.1⟩, x.2.2.2⟩, if_neg (show ¬ (_ ∧ _) from S),
        if_neg fun x => nf (.inl x), if_neg fun x => nf (.inr (.inl x)), if_neg fun x => nf (.inr (.inr ⟨.inl x.1, x.2⟩)),
        if_neg noPass, if_neg noHelp,
        if_neg fun x => nf (.inr (.inr ⟨.inr x.1, x.2⟩))]
      by_cases x : r.kind = 5 ∧ r.round = 3
      · simp only [if_pos x]
        rw [show ((r'.task s).map fun t => liveOf t r'.party m).getD 0 = liveOf t r'.party m by
          rw [e0]; exact live_reads hR x.1 m]
      · simp only [if_neg x]
end Refine.MoulinMajorityFull.Send
