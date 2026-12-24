import Refine.MoulinMajorityFull.Proof.JoinPlanSettlePacked
open Refine.MoulinMajorityFull.Send.RoundPlanAll MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables}

theorem after_old_of_k {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) : t.afterCommit.parties = t.signers := by
  rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp_all [Task.afterCommit, Task.slots, Task.parties, Task.signers]

theorem noKeep_of_reads {s : St G} {t : MoulinMajority.Task G} {r : RunOf G} (hR : r.Reads s t) (hk : r.kind = 2)
    (hn : r.party ∉ t.signers) : ¬ ∃ t' ∈ r.task s, r.party ∈ t'.signers := by
  rintro ⟨t', ht', hm⟩
  obtain ⟨S, key, K, rfl, htk⟩ := hR (Or.inl hk)
  rw [htk] at ht'
  obtain rfl := Option.some_inj.mp ht'
  apply hn
  rcases K with ⟨K, _ | sl, w⟩ <;> exact hm

namespace Send
variable {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G}
theorem settles_ofH {p : Paused G β} {c common private' φ h out M D} {g : Moved G}
    (ht : t.Ok) (hP : RoundPlanAll X view d t r p.prog) (hAt : r.At t p.H) {f : Fault} (hh : Entered X f { r with kind := 0 } h)
    (store : r.Stores → ¬ h.Refuses r.storedUnder)
    (draws : ∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .source) l' → r.Wide → h.Draws X)
    (hF : FineAll X c p common private' φ h g) (hout : ∀ v, (out v).getD [] = (view v).shown)
    (hA : ∀ h' : Host, h'.seed = h.seed → h'.hedge = h.hedge → h'.calls = h.calls → h'.tape = h.tape →
      Agree k out t.attempts h' M D g (next X (p.prog (some (common, private', φ))) (stepLine h')))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt))
    (hhelp : r.kind = 2 ∧ r.slots ≠ 0 ∧ r.passed = false ∧ t.slots ≠ 0 ∧ r.party ∉ t.signers)
    (hend : r.round + 1 = packedPassAt → ∀ o : Option Bytes, s.after j q f n (r.heard X common private') key common private' o =
      (.sent (leaving (o.getD [])), s.put j (q.dropOwner r.owner)))
    (hlw : r.round + 1 = packedPassAt → ∀ m q' l', next X (p.prog (some (common, private', φ))) (stepLine h) ≠ .wait m q' l') :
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
    have T := turn hP common private' φ h' sound
    have A := hA h' e1 e2 e3 e4
    unfold TurnAll at T
    dsimp only at T
    simp only [hhelp.2.2.1, Bool.false_eq_true, ↓reduceIte] at T
    rw [e] at T A
    exact ⟨m, A.1, T.2.2.1, T.2.2.2.1 (.inr at')⟩
  have T := turn hP common private' φ h hh.sound
  have A := hA h rfl rfl rfl rfl
  have F := hF.1
  unfold TurnAll at T
  dsimp only at T
  simp only [hhelp.2.2.1, Bool.false_eq_true, ↓reduceIte] at T
  generalize hr : r.heard X common private' = r' at T ⊢
  have e0 : r' = { r with sid := r'.sid, transcript := r'.transcript, rho := r'.rho, t := r'.t } := hr ▸ heard_eq r common private'
  have ek : r'.kind = r.kind := by rw [e0]
  have ef : r'.round = r.round := by rw [e0]
  have eS : r'.Stores ↔ r.Stores := by unfold RunOf.Stores; rw [ek, ef]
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
        rw [if_neg a5, if_neg (show ¬ (r.kind = 2 ∧ ¬ r'.slots = 0 ∧ ¬ r'.passed = true ∧ r.round = packedPassAt ∧
          ∃ t ∈ r'.task s, r'.party ∈ t.signers) by rw [e0]; exact fun x => hpass ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩)]
        by_cases hl : r.round + 1 = packedPassAt
        · rw [if_pos (show r.kind = 2 ∧ ¬ r'.slots = 0 ∧ ¬ r'.passed = true ∧ r.round + 1 = packedPassAt ∧
            ¬ ∃ t ∈ r'.task s, r'.party ∈ t.signers by
              rw [e0]; exact ⟨hhelp.1, hhelp.2.1, by simp [hhelp.2.2.1], hl, noKeep_of_reads hR hhelp.1 hhelp.2.2.2.2⟩)]
          exact .inl rfl
        rw [if_neg (fun x => hl x.2.2.2.1), if_neg fun x => k5 x.1]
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
      obtain ⟨-, -, -, -, rd⟩ := kd
      exact absurd ((after_old_of_k hhelp.2.2.2.1) ▸ rd.2.2.1) hhelp.2.2.2.2
    | reshared m =>
      have fl : r.round + 1 = packedPassAt := (kd.resolve_left fun x => by have := x.1; have := hhelp.1; omega).2.2.2
      refine ⟨.inr ⟨by rw [ek]; exact hhelp.1, by rw [e0]; exact hhelp.2.1, by rw [e0]; exact hhelp.2.2.1, by rw [ef]; exact fl,
        by rw [e0]; exact hhelp.2.2.2.2⟩, ?_⟩
      rw [← hr, hend fl, heard_eq]
      rfl
    | online m =>
      obtain ⟨k5, -⟩ := kd
      exact absurd (k5.symm.trans hhelp.1) (by decide)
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
        if_neg (show ¬ (r.kind = 2 ∧ ¬ r'.slots = 0 ∧ ¬ r'.passed = true ∧ r.round = packedPassAt ∧
          ∃ t ∈ r'.task s, r'.party ∈ t.signers) by rw [e0]; exact fun x => hpass ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩),
        if_neg (show ¬ (r.kind = 2 ∧ ¬ r'.slots = 0 ∧ ¬ r'.passed = true ∧ r.round + 1 = packedPassAt ∧
          ¬ ∃ t ∈ r'.task s, r'.party ∈ t.signers) from fun x => hlw x.2.2.2.1 _ _ _ e),
        if_neg fun x => nf (.inr (.inr ⟨.inr x.1, x.2⟩))]
      by_cases x : r.kind = 5 ∧ r.round = 3
      · simp only [if_pos x]
        rw [show ((r'.task s).map fun t => liveOf t r'.party m).getD 0 = liveOf t r'.party m by
          rw [e0]; exact live_reads hR x.1 m]
      · simp only [if_neg x]
end Send

theorem JoinedH.settles {view : β → Ending} {d t} {r : RunOf G} {p : Paused G β} {c common private' φ h out M D} {g : Moved G}
    (ht : t.Ok) (hP : RoundPlanAll X view d t r p.prog) (hAt : r.At t p.H) {f : Fault} (hh : EnteredAt f r h)
    (hF : FineAll X c p common private' φ h g) (hout : ∀ v, (out v).getD [] = (view v).shown)
    (hA : ∀ h' : Host, h'.seed = h.seed → h'.hedge = h.hedge → h'.calls = h.calls → h'.tape = h.tape →
      Agree k out t.attempts h' M D g (next X (p.prog (some (common, private', φ))) (stepLine h')))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt))
    (hhelp : r.kind = 2 ∧ r.slots ≠ 0 ∧ r.passed = false ∧ t.slots ≠ 0 ∧ r.party ∉ t.signers)
    (hend : r.round + 1 = packedPassAt → ∀ o : Option Bytes, s.after j q f n (r.heard X common private') key common private' o =
      (.sent (leaving (o.getD [])), s.put j (q.dropOwner r.owner)))
    (hlw : r.round + 1 = packedPassAt → ∀ m q' l', next X (p.prog (some (common, private', φ))) (stepLine h) ≠ .wait m q' l') :
    Settles X view d t s j q n (r.heard X common private') key h (Closed c g)
      (s.after j q f n (r.heard X common private') key common private' g.1)
      (next X (p.prog (some (common, private', φ))) (stepLine h)) :=
  Send.settles_ofH ht hP hAt ⟨hh.sound, hh.lasts, hh.confirms, fun w => (nomatch w.1), fun w => by have := w.1; simp at this⟩
    hh.store (fun _ _ W => absurd W.1 (by have := hhelp.1; omega)) hF hout hA s hR j q n key hpass hhelp hend hlw
end Refine.MoulinMajorityFull
