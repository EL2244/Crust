import Refine.MoulinMajorityFull.Proof.JoinPlanSignsC
import Refine.MoulinMajorityFull.Proof.JoinWideSource
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G}

theorem RoundPlanAll.turn {q : Cont G β} (h : RoundPlanAll X view d t r q) (c p φ) (j : Host) (s : j.sound = true) :
    TurnAll X view d t (RoundPlanAll X view d t) r q c p φ j := by
  obtain ⟨I, a, b⟩ := h
  have := (b r q a).2 c p φ j s
  unfold TurnAll at this ⊢
  dsimp only at this ⊢
  rcases e : next X (q (some (c, p, φ))) (stepLine j) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | _ | _ | _ <;>
    rw [e] at this <;> first | exact this | exact ⟨⟨I, this.1, b⟩, this.2⟩

theorem plan_next_packed {p : Paused G β} {c common private' φ h out tries M D} {g : Moved G}
    (hP : RoundPlanAll X view d t r p.prog) (hAt : r.At t p.H) (hs : h.sound = true) (hF : FineAll X c p common private' φ h g)
    (hM : ∀ s' p', M s' p' → ∃ l, s'.1.1.links[c]? = some l ∧ Same l p'.H.l ∧ l.isOpen = true ∧ p'.H.l.task.slots = 0)
    (hA : Agree k out tries h M D g (next X (p.prog (some (common, private', φ))) (stepLine h)))
    (hk : t.slots ≠ 0)
    (hpass : r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) :
    let r' := (r.heard X common private').kept t (g.1.getD [])
    Agree k out tries h (fun s' p' => M s' p' ∧ RoundPlanAll X view d t r' p'.prog ∧ r'.At t.afterCommit p'.H) D g
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  intro r'
  have T := RoundPlanAll.turn hP common private' φ h hs
  unfold TurnAll at T
  dsimp only at T
  rcases e : next X (p.prog (some (common, private', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, q, l'⟩ | _ | _ <;>
    rw [e] at T hA <;> try exact hA
  obtain ⟨a, p', rfl, b, c'⟩ := hA
  obtain ⟨l, u, same, o, k0⟩ := hM _ _ b
  obtain ⟨e2, e3, e4⟩ := hF.2 l u o
  have hr' : r' = { (r.heard X common private') with round := packedPassAt, passed := true } := by
    apply kept_pass
    rw [heard_eq]; exact ⟨hk, hpass⟩
  refine ⟨a, p', rfl, ⟨b, by simp only [r', a]; exact T.1, ?_⟩, c'⟩
  rcases e4 with ⟨et, _⟩ | ⟨_, et, en, _⟩
  · exfalso
    have : p'.H.l.task = t := by rw [← same.t, et, hAt.1]
    exact hk (this ▸ k0)
  · refine ⟨by rw [← same.t, et, hAt.1], ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [hr', heard_eq, ← same.party, e2, hAt.2.1]
    · rw [← same.attempts, e3]; exact (hAt.2.2 (by rw [hpass.1]; decide)).1
    · rw [← same.n, en, hr']; rfl

theorem settles_packed {p : Paused G β} {c common private' φ h out M D} {g : Moved G}
    (ht : t.Ok) (hP : RoundPlanAll X view d t r p.prog) (hAt : r.At t p.H) {f : Fault} (hh : Entered X f r h)
    (hF : FineAll X c p common private' φ h g) (hout : ∀ v, (out v).getD [] = (view v).shown)
    (hA : ∀ h' : Host, h'.seed = h.seed → h'.hedge = h.hedge → h'.calls = h.calls → h'.tape = h.tape →
      Agree k out t.attempts h' M D g (next X (p.prog (some (common, private', φ))) (stepLine h')))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hk : t.slots ≠ 0) (hkeep : r.party ∈ t.signers)
    (hpass : r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt)
    (hview : ∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .fail) l' →
      ¬ Viewed X (p.prog (some (common, private', φ))) (stepLine h)) :
    Settles X view d t s j q n (r.heard X common private') key h (Closed c g)
      (s.after j q f n (r.heard X common private') key common private' g.1)
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  obtain ⟨hk2, hsl, hnp, hfl⟩ := hpass
  obtain ⟨S, key', K, et, u⟩ := hR (.inl hk2)
  have nS : ¬ r.Stores := fun x => by rcases x.1 with x | x <;> omega
  have nW : ¬ r.Wide := fun x => by have := x.1; omega
  have T := RoundPlanAll.turn hP common private' φ h hh.sound
  have A := hA h rfl rfl rfl rfl
  have F := hF.1
  unfold TurnAll at T
  dsimp only at T
  generalize hr : r.heard X common private' = r' at T ⊢
  have e0 : r' = { r with sid := r'.sid, transcript := r'.transcript, rho := r'.rho, t := r'.t } := hr ▸ heard_eq r common private'
  have ek : r'.kind = r.kind := by rw [e0]
  have ef : r'.round = r.round := by rw [e0]
  have es : r'.slots = r.slots := by rw [e0]
  have ep : r'.passed = r.passed := by rw [e0]
  have eseat : r'.party = r.party := by rw [e0]
  have etask : r'.task s = r.task s := by rw [e0]; rfl
  have nS' : ¬ r'.Stores := by unfold RunOf.Stores; rw [ek, ef]; exact nS
  have hkeeps : ∃ t' ∈ r'.task s, r'.party ∈ t'.signers := by
    refine ⟨_, by rw [etask, u]; rfl, ?_⟩
    rw [eseat]; subst et; obtain ⟨K0, k0, w0⟩ := K; cases k0 <;> exact hkeep
  have tries : t.attempts ≠ 0 := by
    subst et; obtain ⟨K0, k0, w0⟩ := K; have : 4 ≤ K0 := ht.2.2.2.1; show K0 ≠ 0; omega
  rcases e : next X (p.prog (some (common, private', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, q', l'⟩ | _ | _ <;>
    rw [e] at T A <;> try exact T.elim
  · refine ⟨T.1, T.2.1, ?_⟩
    rcases A with a | a | ⟨z, b, a⟩
    · rw [a]; exact .inl rfl
    · exact absurd ((F l' e).2 a).1 (hview l' e)
    · exact absurd z tries
  · obtain ⟨u', kd, b, lf⟩ := T
    obtain ⟨m, a1, a2⟩ := A
    obtain rfl : m = [b] := by simpa [lf] using a1.symm
    refine ⟨u', b, lf, ?_⟩
    rw [a2]
    simp only [St.after, ek, List.length_singleton, if_true, if_pos kd]
  · exact absurd T.1 nW
  · exact absurd T.1 nS
  · obtain ⟨-, -, -, kd⟩ := T
    generalize view v = w at kd
    cases w with
    | report b => exact absurd kd.1 (fun x => by rcases x.1 with x | x <;> omega)
    | ready y _ => have := kd.2.1; rw [hfl] at this; exact absurd this (by decide)
    | reshared _ =>
      rcases kd with kd | kd
      · have := kd.1; omega
      · exact absurd hkeep kd.2.2.1
    | online _ => have := kd.1; omega
  · obtain ⟨-, -, len, -, h₁, u', host⟩ := T
    rw [A.1]
    dsimp only [Settles]
    generalize m.getD [] = m at len ⊢
    rw [if_neg nS, if_neg nW] at host
    subst host
    refine ⟨_, u', hh.sound, rfl, by rw [if_neg nS'], ?_⟩
    have hkept : r'.kept t m = { r' with round := packedPassAt, passed := true } :=
      kept_pass r' t m ⟨hk, by rw [ek]; exact hk2, by rw [es]; exact hsl, by rw [ep]; exact hnp, by rw [ef]; exact hfl⟩
    rw [if_neg nS', hkept]
    have c5 : ¬ (r'.kind = 5 ∧ m = []) := fun x => by have := x.1; omega
    have c1 : ¬ (r'.kind = 1 ∧ r'.round = wideAt ∧ m ≠ [] ∧ f.fails = true) := fun x => by have := x.1; omega
    have c2 : ¬ ((r'.kind = 1 ∨ r'.kind = 4) ∧ r'.round = storesAt r'.kind) := nS'
    have c3 : ¬ ((r'.kind = 1 ∨ r'.kind = 4) ∧ r'.round = storesAt r'.kind + 1) := fun x => by rcases x.1 with x | x <;> omega
    have c4 : ¬ (r'.kind = 2 ∧ r'.round = readyAt) := fun x => by have := x.2; rw [ef, hfl] at this; exact absurd this (by decide)
    have c6 : ¬ (r'.kind = 3 ∧ r'.round = resharedAt) := fun x => by have := x.1; omega
    have c7 : r'.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed ∧ r'.round = packedPassAt :=
      ⟨by rw [ek]; exact hk2, by rw [es]; exact hsl, by rw [ep]; exact hnp, by rw [ef]; exact hfl⟩
    have c7' : r'.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed = true ∧ r'.round = packedPassAt ∧ ∃ t ∈ RunOf.task s r', r'.party ∈ t.signers :=
      ⟨c7.1, c7.2.1, c7.2.2.1, c7.2.2.2, hkeeps⟩
    simp only [St.after, if_neg len, if_neg c5, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c6, if_pos c7']
end Send

open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables}
theorem Joined.settles_packed (ch : Pick) {view : β → Ending} {d t} {r : RunOf G} {p : Paused G β} {c common private' φ h out M D}
    {g : Moved G} {os : OnState G} (hL : Joined k.K view d os c p) {feed : Feed} (hH : HostIs k h p.H.l.party (os.1.2.2, os.2) feed)
    (hfeed : feed.u.length = 3)
    (hgood : ∀ z ∈ (wireAtT k X ch (.reply c common private') os.1.1 (os.1.2.2, os.2) feed).2, ¬ Bad X z)
    (ht : t.Ok) (hP : RoundPlanAll X view d t r p.prog) (hAt : r.At t p.H) {f : Fault} (hh : EnteredAt f r h)
    (hF : FineAll X c p common private' φ h g) (hout : ∀ v, (out v).getD [] = (view v).shown)
    (hA : ∀ h' : Host, h'.seed = h.seed → h'.hedge = h.hedge → h'.calls = h.calls → h'.tape = h.tape →
      Agree k out t.attempts h' M D g (next X (p.prog (some (common, private', φ))) (stepLine h')))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hk : t.slots ≠ 0) (hkeep : r.party ∈ t.signers) (hpass : r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt)
    (hview : ∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .fail) l' →
      ¬ Viewed X (p.prog (some (common, private', φ))) (stepLine h)) :
    Settles X view d t s j q n (r.heard X common private') key h (Closed c g)
      (s.after j q f n (r.heard X common private') key common private' g.1)
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  exact Send.settles_packed ht hP hAt ⟨hh.sound, hh.lasts, hh.confirms, fun w => absurd w.1 (by rw [hpass.1]; decide),
    fun w => absurd w.1 (by rw [hpass.1]; decide)⟩ hF hout hA s hR j q n key hk hkeep hpass hview
end Refine.MoulinMajorityFull
