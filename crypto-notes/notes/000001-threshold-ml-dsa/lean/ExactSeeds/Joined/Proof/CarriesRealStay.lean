import ExactSeeds.Joined.Proof.CarriesRealRounds
import ExactSeeds.Joined.Proof.CountsPlay
/-! # What the calls of runs and of one batch leave as it is -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (Call Hash Live Run Program advance)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown grows_update)
open Prep.Design (program)
open OnEngine (Top put put_engine put_pure mem_engine law_hash put_party no_target sent sent_holder mem_prep)
open scoped ENNReal
open ExactSeeds.Proof (leaves_all leaves_map)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {b : ℕ} {u : Top J} {α : Type}

theorem only_of_zero {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o 0) : Only (o · = false) p := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    have e : o c = false := by have := h.1; cases e : o c <;> simp_all
    exact ⟨e, fun r => ih r (by simpa [e] using h.2 r)⟩
/-- The calls that make no call of the engine. -/
def Calm : J.Calls → Prop
  | .inl (.inr _) | .inr (.approve ..) | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) | .inr (.closeAttempt ..) => True
  | _ => False
/-- Books and counts of salts stay. -/
def Stays (st st' : J.State) : Prop := ∀ j, (st'.party j).books = (st.party j).books ∧ (st'.party j).salts = (st.party j).salts
theorem host_calm {c : J.Calls} (hc : Calm c) (st : J.State) : Leaves (fun r => Stays st r.2) (host H C a s streams c st) ∧
    (host H C a s streams c st).Calls (onEngine fun _ => true) 0 := by
  have act (i y) : Leaves (fun r => Stays st r.2) (acts H C a s streams st i y) ∧
      (acts H C a s streams st i y).Calls (onEngine fun _ => true) 0 :=
    ⟨leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ j => by
      by_cases e : j = i
      · subst e; simp only [put_party, and_self]
      · simp only [State.put, update_of_ne e, and_self], quiet_acts ..⟩
  rcases c with (z | z) | c
  · exact hc.elim
  · exact ⟨leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => ⟨rfl, rfl⟩, (quiet_oracle z).map⟩
  cases c <;> first | exact hc.elim | exact act _ _ | skip
  all_goals simp only [host]
  · cases own _ _
    exacts [⟨fun _ => ⟨rfl, rfl⟩, trivial⟩, act _ _]
  · cases item _ _
    exacts [⟨fun _ => ⟨rfl, rfl⟩, trivial⟩, act _ _]
theorem calm_stays {p : J.Caller α} (hp : Only Calm p) (u : Top J) :
    ∀ r ∈ (lawWith (OnEngine.top H C a s streams) p u).support, Stays u.1 r.2.1 ∧ r.2.2.2 = u.2.2 :=
  hp.inv (Inv := fun w : Top J => Stays u.1 w.1 ∧ w.2.2 = u.2.2) (fun c w hc h r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨l, q⟩ := host_calm (H := H) (C := C) (a := a) (s := s) (streams := streams) hc w.1
    have := lawWith_leaves l _ y hy
    refine ⟨fun j => ⟨(this j).1.trans (h.1 j).1, (this j).2.trans (h.1 j).2⟩, ?_⟩
    refine (only_of_zero q).inv (Inv := fun t : Tape G × J.E.Real × Tb J.E => t.2 = u.2.2) (fun d t hd ht z hz => ?_) h.2 y hy
    rcases d with d | d
    · cases hd
    · obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      simp only [keeps] at hz'
      split at hz'
      · rw [mem_lawWith_pure.1 hz']; exact ht
      · obtain ⟨z'', h'', rfl⟩ := mem_lawWith_map.1 hz'
        exact (mem_lawWith_sample.1 h'').2 ▸ ht) ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem calm_challenges (pk r v) : Only Calm (Protocol.challenges Γ (fun z => (pure (H z) : J.Caller Out)) pk r v) := by
  unfold Protocol.challenges
  split
  · exact Only.bind trivial fun _ => .map _ (.each _ fun _ => trivial)
  · trivial
theorem calm_steps (pk : Online.Key) (m : ℕ) : ∀ (n : ℕ) (u : G.Sight) (y : G.Sent), Only Calm (stepsAt (J := J) H pk m n u y)
  | 0, _, _ => trivial
  | n + 1, u, y => by
    unfold stepsAt
    split
    · trivial
    · trivial
    · exact (Only.toAll fun _ _ => trivial).bind fun _ => (calm_challenges ..).bind fun _ => (Only.call trivial).bind fun _ =>
        calm_steps pk m n ..
theorem calm_run (pk : Online.Key) (n m r) : Only Calm (runAt (J := J) H pk n m r) :=
  (Only.toAll fun _ _ => trivial).bind fun _ => .ite (.pure _) ((Only.call trivial).bind fun _ => .ite
    ((Only.toAll fun _ _ => trivial).bind fun _ => calm_steps ..) ((Only.pure _).bind fun _ => calm_steps ..))

/-- The calls after the starts of batch `b`. -/
def At (b : ℕ) : J.Calls → Prop
  | .inl (.inl _) => True
  | .inr (.join _ b' _) | .inr (.round _ b' _) | .inr (.verdict _ b' _) => b' = b
  | _ => False
/-- The numbers of books stay, and so do all books but that of batch `b`. -/
def Others (b : ℕ) (st st' : J.State) : Prop := ∀ j, (st'.party j).books.length = (st.party j).books.length ∧
  ∀ i ≠ b, (st'.party j).books[i]? = (st.party j).books[i]?
theorem host_at {c : J.Calls} (hc : At b c) (st : J.State) : Leaves (fun r => Others b st r.2) (host H C a s streams c st) := by
  let A (p : J.Code (J.Answer × J.State)) := Leaves (fun r => Others b st r.2) p
  have same : Others b st st := fun _ => ⟨rfl, fun _ _ => rfl⟩
  have wait {i} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
      (st.party i).books[b]? = some B → A (k B)) :
      A (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split_ifs with w
    · cases e : (st.party i).books[b]? with
      | none => exact same
      | some B => exact hk B w e
    · exact same
  have fin {i B} (out) (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
      A (ends H C a s st i b B out) := by
    rw [ends_eq out w e]
    intro j
    by_cases c : j = i
    · subst c; simp only [put_party]; exact ⟨List.length_set .., fun i ne => List.getElem?_set_ne ne.symm⟩
    · simp only [State.put, update_of_ne c, implies_true, and_self]
  rcases c with (z | z) | ask
  · exact fun _ => same
  · exact hc.elim
  cases ask with
  | join i b' y => cases hc; exact wait fun B w e o => by cases o; exacts [fin none w e, same, same]
  | round i b' y => cases hc; exact wait fun B w e o => by cases o; exacts [fin none w e, same, same]
  | verdict i b' y => cases hc; exact wait fun B w e _ o => fin o w e
  | _ => exact hc.elim
theorem at_others {p : J.Caller α} (hp : Only (At b) p) (u : Top J) :
    ∀ r ∈ (lawWith (OnEngine.top H C a s streams) p u).support, Others b u.1 r.2.1 :=
  hp.inv (Inv := fun w : Top J => Others b u.1 w.1) (fun c w hc h r hr j => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := lawWith_leaves (host_at hc w.1) _ y hy j
    exact ⟨this.1.trans (h j).1, fun i ne => (this.2 i ne).trans ((h j).2 i ne)⟩) fun _ => ⟨rfl, fun _ _ => rfl⟩
theorem at_rounds : ∀ (left r : ℕ) (g : J.E.Dg) (o : G.H → J.Answer), Only (At b) (x.roundsAt b left r g o)
  | 0, _, _, _ => (Only.toAll (ok := At b) fun _ _ => by exact rfl).map _
  | left + 1, _, _, _ => (Only.call trivial).bind fun _ => (Only.toAll (ok := At b) fun _ _ => by exact rfl).bind fun _ => at_rounds left ..
end ExactSeeds.Joined.Proof.Carry.View
