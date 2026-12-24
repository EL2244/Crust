import Refine.MoulinMajorityFull.Proof.ClaimKeeps
import Refine.MoulinMajorityFull.Proof.JoinFrame
open Common.Hop MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem first_form : ∃ (A : (Party G → Dig) → Wires G) (B : (Party G → Dig) → Safe G × KemState G),
    (∀ x, (A x).committees = [] ∧ (A x).links = [] ∧ (A x).stored = [] ∧ (A x).pk = (fun h => (k.K.gen (x h)).1) ∧
      (A x).barred = []) ∧ (∀ x, (B x).2.1 = x ∧ (B x).1.pk = (fun h => (k.K.gen (x h)).1) ∧ (B x).2.2 = [] ∧ (B x).1.pairs = []) ∧
    raise ((beside k (relayPlain k N fin) out last).first ()) =
    Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun x => Prog.ret (((fun h => (k.K.gen (x h)).1),
      (({ pk := fun h => (k.K.gen (x h)).1 } : St G), (({ pk := fun h => (k.K.gen (x h)).1 } : Hosts G),
        ((A x, ((), (GameState.init : GameState G))), B x)))) :
        (Party G → Bytes) × (beside k (relayPlain k N fin) out last).σ) := by
  refine ⟨?A, ?B, ?hA, ?hB, ?h⟩
  case h =>
    simp only [beside, Layer.comp, PlainRelay.layer, relayPlain]
    rfl
  case hA => intro x; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case hB => intro x; exact ⟨rfl, rfl, rfl, rfl⟩

theorem tied_first (d : Drawn) : ∀ s, ¬ Clash k s → ∀ t ∈ ((fedQ k N fin out last).first (Tables.of k r d) s).support,
    Tied k N fin out last (Tables.of k r d) pq 0 t.2 ({ pk := fun j => (k.K.gen (s j)).1, seeds := s } : World (partyQ pq) _) t.1 := by
  obtain ⟨A, B, hA, hB, hF⟩ := first_form k N fin out last
  intro s hc t ht
  have e : ((fedQ k N fin out last).first (Tables.of k r d) s).map (·.1) = PMF.pure ((({ pk := fun h => (k.K.gen (s h)).1 } : St G),
      (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s))) :
        (beside k (relayPlain k N fin) out last).σ) := by
    show (tracedAt (Tables.of k r d).pt ((besideProg k (relayPlain k N fin) out last).first s)).map (·.1) = _
    rw [tracedAt_fst]
    show fixed _ ((fun r => r.1.2) <$> (popFeed (Party G → Dig) (raise ((beside k (relayPlain k N fin) out last).first ())) [s]).via
      (toPoint k (relayPlain k N fin) out last)) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    rfl
  have e2 : ((fedQ k N fin out last).first (Tables.of k r d) s).map (·.2) = PMF.pure [] := by
    show (tracedAt (Tables.of k r d).pt ((besideProg k (relayPlain k N fin) out last).first s)).map (·.2) = _
    show (tracedAt (Tables.of k r d).pt ((fun r => r.1.2) <$> (popFeed (Party G → Dig)
      (raise ((beside k (relayPlain k N fin) out last).first ())) [s]).via (toPoint k (relayPlain k N fin) out last))).map (·.2) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    simp only [popFeed, Prog.via]
    show PMF.map (fun x => x.2) (tracedAt _ (Prog.ret _)) = _
    simp only [tracedAt, PMF.pure_map]
  have ht2 : t.2 = [] := by
    have : t.2 ∈ (((fedQ k N fin out last).first (Tables.of k r d) s).map (·.2)).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨t, ht, rfl⟩
    rw [e2] at this; exact (PMF.mem_support_pure_iff _ _).1 this
  have ht1 : t.1 ∈ (((fedQ k N fin out last).first (Tables.of k r d) s).map (·.1)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨t, ht, rfl⟩
  rw [e] at ht1
  have ht' := (PMF.mem_support_pure_iff _ _).1 ht1
  rw [ht']
  exact {
    pk := ⟨rfl, rfl, fun _ => rfl⟩
    committees := ⟨rfl, fun _ h => by simp [Beside.st] at h, rfl, fun _ h => by simp [Beside.st] at h,
      fun _ h => by simp [Beside.st] at h, fun _ h => by simp [Beside.st] at h, fun _ h => by simp [Beside.st] at h⟩
    procs := fun h => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun q p hq => by simp at hq⟩
    ready := fun h q p hq => by simp at hq
    disks := fun h => ⟨fun a b hb => by simp at hb, fun e he => by simp [Beside.st] at he, fun y hy => by simp [Beside.held] at hy,
      fun y nm _ _ => by simp [diskKeyShare, Beside.st], fun y nm r b _ hb => by simp [diskKeyShare] at hb⟩
    made := rfl
    broke := rfl
    count := ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩
    stored := ⟨fun _ h => by simp [Beside.st] at h, fun _ h => by simp [Beside.st] at h, fun _ h => by simp [Beside.st] at h⟩
    runsIn := fun c l hl => by simp [Beside.below, (hA s).2.1] at hl
    bounded := fun h q hq => by simp at hq
    wroteFresh := fun h q a P y hq => by simp at hq
    homes := fun h p hp => by simp [Beside.st] at hp
    ringSeeds := (hB s).1
    below := ⟨by simp [Beside.below, Beside.st, GameState.init], fun c => by simp [Beside.below, GameState.init],
      fun y hy => by simp [Beside.below, (hA s).2.2.1] at hy, ⟨by simp [Beside.below, (hB s).2.2], by simp [Beside.st]⟩,
      (hB s).2.1⟩
    wire := ⟨(hA s).1, by show (A s).links.length = 0; rw [(hA s).2.1]; rfl, rfl, fun _ h => by simp [Beside.st] at h,
      fun y h => by rw [show (Beside.wires (((({ pk := fun h => (k.K.gen (s h)).1 } : St G), (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s)))) : Beside k N fin out last)) = A s from rfl, (hA s).2.2.1] at h; simp at h⟩
    ledger := {
      opened := fun j m h => by simp [Beside.held] at h
      spent := fun j gr h => by simp [Beside.held] at h
      vouched := fun j rep h => by simp [Beside.held] at h
      recs := ⟨rfl, fun i e h => by simp [Beside.st] at h⟩
      shares := fun h a r hr => by simp [World.HoldsShare] at hr
      phases := fun y h => by simp [Beside.state, Beside.below, GameState.init] at h
      committeesOnce := fun x h => by simp at h
      filed := fun h a b hb => by simp at hb
      made := fun h a r hr => by simp [World.HoldsShare] at hr
      reshared := fun h a r p y dd hr => by simp [World.HoldsShare] at hr
      keyGrants := fun j gr h => by simp [Beside.held] at h
      disks := rfl
      dutyRec := fun j rep h => by simp [Beside.held] at h
      storedRep := fun e he => by simp [Beside.st] at he
      diskNames := fun y hy => by simp [Beside.held] at hy
      oneReport := fun h a r h' a' r' hw => by simp [World.HoldsShare] at hw
      approved := fun h p hp => by simp [Beside.st] at hp
      readyRuns := fun h p hp => by simp [Beside.st] at hp
      grants := fun h hp => absurd rfl hp }
    started := fun h q hq => by simp at hq
    approvals := fun h q p hq => by simp at hq
    titles := fun g hg => by simp [Beside.held] at hg
    committeeKeys := fun x hx => by simp [Beside.st] at hx
    noClash := hc
    grantFacts := ⟨fun g hg => by simp [Beside.held] at hg, fun g hg => by simp [Beside.held] at hg,
      fun y hy => by simp [Beside.held] at hy⟩
    caps := ⟨rfl, rfl, rfl⟩
    fit := fun h a b hb => by simp at hb
    reports := fun e he => by simp at he
    numbered := ⟨fun e he => by simp at he, fun h hh => by simp at hh⟩
    hosted := fun h p hp => by simp [Beside.st] at hp
    honestParties := fun h p hp => by simp [Beside.st] at hp
    wired := ⟨(hA s).2.2.2.1, (hA s).2.2.2.2⟩
    startsHeld := fun e he => by simp at he
    takes := fun h q hq => by simp at hq
    grantBytes := fun g hg => by simp [Beside.held] at hg
    approvalBytes := fun h q hq => by simp at hq
    good := fun z hz => by rw [ht2] at hz; simp at hz
    coreBare := coreBare_init rfl
    apart := (apart_of_nil (hA s).2.1).1
    linksOnce := ⟨fun h p hp => by simp [Beside.st] at hp, fun h p _ _ hp => by simp [Beside.st] at hp,
      fun h p _ _ hp => by simp [Beside.st] at hp⟩
    recPairs := fun y h => by rw [show (Beside.wires (((({ pk := fun h => (k.K.gen (s h)).1 } : St G), (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s)))) : Beside k N fin out last)) = A s from rfl, (hA s).2.2.1] at h; simp at h
    recShare := fun y h => by rw [show (Beside.wires (((({ pk := fun h => (k.K.gen (s h)).1 } : St G), (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s)))) : Beside k N fin out last)) = A s from rfl, (hA s).2.2.1] at h; simp at h
    keysSeen := fun e he => by simp [Beside.st] at he
    joinSeen := fun h q hq => by simp at hq
    readyOnce := fun h p _ _ _ _ _ _ hp => by simp [Beside.st] at hp
    readyPhases := fun h p b rd hp => by simp [Beside.st] at hp
    named := fun h q p hq => by simp at hq }
end Refine.MoulinMajorityFull
