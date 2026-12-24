import ExactSeeds.Joined.Witness.SuiteMirror
/-! # Each path of an environment of the engine is a path of the forger -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Keygen
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash Real Run Live Sent put engine)
open SeedEngine.Proof.Honest (rh rh_eq orc)
open SeedEngine.Proof.Game (Tb)
open Proof.Guess (leaves_any leaves_pure leaves_map leaves_all leaves_seq leaves_mono)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {μ : Mirror S} {m : S.Memory} {w : S.Worlds}
  {s : S.E.Real} {T : Tb S.E}
theorem of_leaves {c : S.E.Call} {P} (h : Leaves P (engine S.X c s)) {r} (hr : r ∈ (rh S.X c (s, T)).support) : P (r.1, r.2.1) := by
  rw [rh_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact lawWith_leaves h _ z hz
/-- A call that finds no run to move. -/
theorem idle {c : S.E.Call} {a} (e : engine S.X c s = pure (a, s)) {r} (hr : r ∈ (rh S.X c (s, T)).support) : r = (a, s, T) := by
  rw [rh_eq, e, lawWith_pure, PMF.pure_map] at hr
  exact (PMF.mem_support_pure_iff _ _).1 hr

theorem step (h : Sync μ m s) (c : S.E.Call) (hc : apartFrom c = false) {r} (hr : r ∈ (rh S.X c (s, T)).support) :
    ∃ μ' m', ((r.1, μ'), (m', w), r.2) ∈ (lawWith (parties H C) (mirror c μ) ((m, w), s, T)).support ∧ Sync μ' m' r.2.1 := by
  have skip {a} (e : engine S.X c s = pure (a, s)) (e' : mirror c μ = pure (a, μ)) :
      ∃ μ' m', ((r.1, μ'), (m', w), r.2) ∈ (lawWith (parties H C) (mirror c μ) ((m, w), s, T)).support ∧ Sync μ' m' r.2.1 := by
    obtain rfl := idle e hr
    exact ⟨μ, m, e' ▸ mem_lawWith_pure.2 rfl, h⟩
  cases c with
  | store | aside | result | peek => cases hc
  | hash z =>
    refine ⟨μ, m, mem_lawWith_map.2 ⟨(r.1, (m, w), r.2), ?_, rfl⟩, ?_⟩
    · rw [lawWith_call, parties, under, PMF.mem_support_map_iff]
      exact ⟨((r.1, m, w), r.2), mem_lawWith_map.2 ⟨r, by rwa [lawWith_call], rfl⟩, rfl⟩
    · rwa [show r.2.1 = s from of_leaves (P := fun y => y.2 = s) (leaves_map (leaves_all (fun _ => rfl) _)) hr]
  | fix t =>
    refine ⟨μ, m, mem_lawWith_map.2 ⟨_, mem_say rfl hr, rfl⟩, ?_⟩
    have := of_leaves (P := fun y => y.2.count = s.count ∧ y.2.runs = s.runs) (leaves_pure ⟨rfl, rfl⟩) hr
    exact ⟨fun j => this.1 ▸ h.salts j, h.runs, fun j n => this.2 ▸ h.tracks j n⟩
  | draw j =>
    obtain rfl | ⟨g, e, count, runs⟩ : r = (none, s, T) ∨ ∃ g, r.1 = some g ∧ r.2.1.count = update s.count j (s.count j + 1) ∧
        r.2.1.runs = s.runs := by
      by_cases c : j ∉ S.E.corrupt ∧ s.known.isSome
      · exact .inr (of_leaves (P := fun y => ∃ g, y.1 = some g ∧ y.2.count = update s.count j (s.count j + 1) ∧ y.2.runs = s.runs)
          (by simp only [engine, if_pos c]; exact leaves_map (leaves_all (fun g => ⟨g, rfl, rfl, rfl⟩) _)) hr)
      · exact .inl (idle (by simp only [engine, if_neg c]) hr)
    · exact ⟨μ, m, mem_lawWith_map.2 ⟨_, mem_say (c := .draw j) (by simp only [host]; rw [S.holder.apply_symm_apply]) hr, rfl⟩, h⟩
    · obtain ⟨a, s', T'⟩ := r
      obtain rfl : a = some g := e
      refine ⟨{ μ with salts := update μ.salts j (μ.salts j + 1) },
        { m with salts := update m.salts (S.holder.symm j) (m.salts (S.holder.symm j) + 1) }, mem_lawWith_map.2 ⟨_, mem_say (c := .draw j) (by simp only [host]; rw [S.holder.apply_symm_apply]) hr, rfl⟩,
        fun l => ?_, h.runs, fun l n => runs ▸ ?_⟩
      · rw [show s'.count = _ from count]
        by_cases c : l = j
        · subst c; simp [(h.salts l).1, (h.salts l).2]
        · simpa [update_of_ne c, update_of_ne (S.holder.symm.injective.ne c)] using h.salts l
      · have := h.tracks l n
        cases c : s.runs l n <;> simpa only [c, Tracks] using this
  | start j x u =>
    have e : host call C (apart H C) (.inr (.start (S.holder.symm j) x)) (m, w) = (fun
        | some (rid, macs) => (.named rid macs, { m with
            runs := update m.runs (S.holder.symm j) (m.runs (S.holder.symm j) ++ [(m.salts (S.holder.symm j), rid, true)]) }, w)
        | none => (.refused, m, w)) <$> call (Call.start j x u) := by
      simp only [host]; rw [S.holder.apply_symm_apply]; exact congrArg (· <$> _) (funext fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl)
    obtain ⟨a, s', T'⟩ := r
    obtain ⟨rfl, rfl⟩ | ⟨rid, macs, L, rfl, count, runs⟩ := of_leaves (c := .start j x u)
        (P := fun y : Option (S.E.Dg × (S.E.H → S.E.Mac)) × S.E.Real => (y.1 = none ∧ y.2 = s) ∨ ∃ rid macs L,
        y.1 = some (rid, macs) ∧ y.2.count = s.count ∧ y.2.runs = put s.runs j (s.count j) (.joining L)) (by
      simp only [engine]
      split
      · exact leaves_pure (.inl ⟨rfl, rfl⟩)
      · split
        exacts [leaves_any fun _ => leaves_pure (.inr ⟨_, _, _, rfl, rfl, rfl⟩), leaves_pure (.inl ⟨rfl, rfl⟩)]) hr
    · exact ⟨μ, m, mem_lawWith_map.2 ⟨_, mem_say e hr, rfl⟩, h⟩
    · refine ⟨_, _, mem_lawWith_map.2 ⟨_, mem_say e hr, rfl⟩, h.step count runs ⟨rfl, rfl⟩ (fun l => ?_) ⟨μ.runs j, ?_, ?_⟩
        (fun _ _ c => ?_) (fun l b y k _ => ?_) fun _ _ => id⟩
      · by_cases c : l = j
        · subst c; simp [h.runs l]
        · simpa [update_of_ne c, update_of_ne (S.holder.symm.injective.ne c)] using h.runs l
      · rw [← (h.salts j).1]; exact put_same ..
      · simp only [update_self, h.runs j, (h.salts j).1, (h.salts j).2, put_same, List.getElem?_concat_length]
      · rw [← (h.salts j).1] at c; exact ⟨put_other _ _ c, put_other _ _ c⟩
      · by_cases c : l = j
        · subst c
          simp only [update_self]
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1, k]
        · simpa only [update_of_ne (S.holder.symm.injective.ne c)] using k
  | join j n y entry =>
    have t := h.tracks j n
    cases c : s.runs j n <;> simp only [c, Tracks] at t
    case joining L =>
      obtain ⟨b, place, e⟩ := t
      obtain ⟨e₁, e₂, e₃⟩ := h.sent (w := w) e (a := r.1) (s' := r.2.1) (of_leaves (P := fun y => y.2.count = s.count) (by
        simp only [engine, c]
        split
        exacts [leaves_any fun _ => leaves_pure rfl, leaves_pure rfl]) hr) (of_leaves (c := .join j n y entry) (P := fun y : S.E.Sent × S.E.Real =>
          (y.1 = .stop ∧ y.2.runs = put s.runs j n .stopped) ∨ (y.1 ≠ .stop ∧ ∃ L, y.2.runs = put s.runs j n (.live L))) (by
        simp only [engine, c]
        split
        exacts [leaves_seq (leaves_mono (sends_on ..) fun o k => leaves_pure (.inr ⟨k, _, rfl⟩)), leaves_pure (.inl ⟨rfl, rfl⟩)]) hr)
      refine ⟨_, _, ?_, e₃⟩
      simp only [mirror, place]
      refine mem_lawWith_map.2 ⟨_, mem_say (c := .join j n y entry) (f := after m w (S.holder.symm j) b) (by
        simp only [host, e]; rw [S.holder.apply_symm_apply]; exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) hr, ?_⟩
      exact Prod.ext (Prod.ext e₁ rfl) (Prod.ext (Prod.ext rfl e₂) rfl)
    case live L => obtain ⟨b, place, -⟩ := t; exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, place])
    case passed => exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t.1])
    all_goals exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t])
  | reply j n y entry =>
    have t := h.tracks j n
    cases c : s.runs j n <;> simp only [c, Tracks] at t
    case live L =>
      obtain ⟨b, place, e⟩ := t
      have k := of_leaves (c := .reply j n y entry) (P := fun y : S.E.Sent × S.E.Real => y.2.count = s.count ∧
          ((y.1 = .stop ∧ y.2.runs = put s.runs j n .stopped) ∨ (y.1 ≠ .stop ∧ ∃ L, y.2.runs = put s.runs j n (.live L)))) (by
        simp only [engine, c]
        split
        · refine leaves_any fun o => ?_
          split
          exacts [leaves_pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩, leaves_seq (leaves_mono (sends_on ..) fun o k => leaves_pure ⟨rfl, .inr ⟨k, _, rfl⟩⟩)]
        · exact leaves_pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩) hr
      obtain ⟨e₁, e₂, e₃⟩ := h.sent (w := w) e (a := r.1) (s' := r.2.1) k.1 k.2
      refine ⟨_, _, ?_, e₃⟩
      simp only [mirror, place]
      refine mem_lawWith_map.2 ⟨_, mem_say (c := .reply j n y entry) (f := after m w (S.holder.symm j) b) (by
        simp only [host, e]; rw [S.holder.apply_symm_apply]; exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) hr, ?_⟩
      exact Prod.ext (Prod.ext e₁ rfl) (Prod.ext (Prod.ext rfl e₂) rfl)
    case joining L => obtain ⟨b, place, -⟩ := t; exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, place])
    case passed => exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t.1])
    all_goals exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t])
  | verdict j n y =>
    have t := h.tracks j n
    cases c : s.runs j n <;> simp only [c, Tracks] at t
    case live L =>
      obtain ⟨b, place, e⟩ := t
      obtain ⟨count, run, runs, ends⟩ := of_leaves (P := fun y => y.2.count = s.count ∧ ∃ run, y.2.runs = put s.runs j n run ∧
          (run = .stopped ∨ ∃ rid o, run = .passed rid o)) (by
        simp only [engine, c]
        split
        exacts [leaves_pure ⟨rfl, _, rfl, .inr ⟨_, _, rfl⟩⟩, leaves_pure ⟨rfl, _, rfl, .inl rfl⟩]) hr
      let i := S.holder.symm j
      let shut : S.Memory := { m with runs := update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) }
      let kept (o : S.E.Result) : S.Memory := { shut with
        keys := update m.keys i (update (m.keys i) (μ.name j n, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
          (some (S.spread fun s x => (o.held s x).elim 0 (·.point)))) }
      let K : Option S.E.Result → Prog S.E.Call (Call.Ans S.E) (S.Answer × S.Memory × S.Worlds)
        | some o => pure (.done, kept o, w)
        | none => pure (.stopped, shut, w)
      have e₁ : host call C (apart H C) (.inr (.verdict (S.holder.symm j) b y)) (m, w) =
          call (Call.verdict j n y) >>= fun _ => call (Call.result j n) >>= K := by
        simp only [host, e]
        rw [S.holder.apply_symm_apply]
        exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun a => by cases a <;> rfl))
      have mem {a m'} (e₂ : K run.result = pure (a, m', w)) :
          ((r.1, { μ with place := put μ.place j n none }), (m', w), r.2) ∈
            (lawWith (parties H C) (mirror (.verdict j n y) μ) ((m, w), s, T)).support := by
        simp only [mirror, place]
        refine mem_lawWith_map.2 ⟨(a, (m', w), r.2), ?_, rfl⟩
        rw [lawWith_call, parties, under, e₁, PMF.mem_support_map_iff]
        refine ⟨((a, m', w), r.2), mem_lawWith_seq.2 ⟨r, by rwa [lawWith_call], mem_lawWith_seq.2 ⟨(run.result, r.2), ?_, ?_⟩⟩, rfl⟩
        · rw [lawWith_call, rh_eq]
          simp only [engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff]
          rw [show r.2.1.runs = _ from runs, put_same]
        · rw [e₂]; exact mem_lawWith_pure.2 rfl
      obtain rfl | ⟨rid, o, rfl⟩ := ends
      · exact ⟨_, shut, mem rfl, h.step count runs ⟨rfl, rfl⟩ (shut_length h _ _)
          (put_same ..) (fun _ _ c => ⟨put_other _ _ c, rfl⟩)
          (fun _ _ _ k c => shut_kept e k fun d => c ⟨S.holder.symm.injective d.1, d.2⟩) fun _ _ => id⟩
      · refine ⟨_, kept o, mem rfl, h.step count runs ⟨rfl, rfl⟩ (shut_length h _ _)
          ⟨put_same .., by simp [kept, i]⟩ (fun _ _ c => ⟨put_other _ _ c, rfl⟩)
          (fun _ _ _ k c => shut_kept e k fun d => c ⟨S.holder.symm.injective d.1, d.2⟩) fun l kid k => ?_⟩
        by_cases c : l = i
        · subst c
          simp only [kept, update_self, update_apply]
          split_ifs
          exacts [nofun, k]
        · simpa only [kept, update_of_ne c] using k
    case joining L => obtain ⟨b, place, -⟩ := t; exact skip (a := ()) (by simp only [engine, c]) (by simp only [mirror, place])
    case passed => exact skip (a := ()) (by simp only [engine, c]) (by simp only [mirror, t.1])
    all_goals exact skip (a := ()) (by simp only [engine, c]) (by simp only [mirror, t])

theorem path {α : Type} (p : Prog S.E.Call (Call.Ans S.E) α) (hp : p.Calls apartFrom 0) (h : Sync μ m s) {r}
    (hr : r ∈ (lawWith (rh S.X) p (s, T)).support) :
    ∃ μ' m', ((r.1, μ'), (m', w), r.2) ∈ (lawWith (parties H C) (p.serve mirror μ) ((m, w), s, T)).support ∧ Sync μ' m' r.2.1 := by
  induction p generalizing μ m s T with
  | ret a => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨μ, m, mem_lawWith_pure.2 rfl, h⟩
  | draw l k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨μ', m', k₁, k₂⟩ := ih b (hp b) h hr
    exact ⟨μ', m', (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, k₁⟩, k₂⟩
  | ask c k ih =>
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨μ₁, m₁, k₁, k₂⟩ := step (H := H) (C := C) (w := w) h c (by simpa using hp.1) hz
    obtain ⟨μ', m', k₃, k₄⟩ := ih z.1 ((hp.2 z.1).mono (Nat.sub_le ..)) k₂ hr
    exact ⟨μ', m', mem_lawWith_seq.2 ⟨_, k₁, k₃⟩, k₄⟩
end ExactSeeds.Joined.Witness.Keygen
