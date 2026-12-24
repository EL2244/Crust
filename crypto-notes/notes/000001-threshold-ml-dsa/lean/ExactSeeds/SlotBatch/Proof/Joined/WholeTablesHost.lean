import ExactSeeds.SlotBatch.Proof.Joined.WholeTablesDrive
/-! # Only the ask that names known streams changes them -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.ToReal
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Keyed.Proof

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}

theorem host_known {J : Setup Γ G} {a s streams} {x : J.Calls} (hx : ∀ t k y, x ≠ .inr (.fix t k y)) (st : J.State) :
    Leaves (fun r => r.2.known = st.known) (Setup.host H C a s streams x st) := by
  have ends (i b B out) : Leaves (fun r => r.2.known = st.known) (Setup.ends H C a s st i b B out) := Ends.seq _ fun _ => rfl
  have acts (i y) : Leaves (fun r => r.2.known = st.known) (Setup.acts H C a s streams st i y) := Ends.map _ fun _ => rfl
  have elim {β : Type} (o : Option β) {k : β → J.Code (J.Answer × J.State)} (hk : ∀ b, Leaves (fun r => r.2.known = st.known) (k b)) :
      Leaves (fun r => r.2.known = st.known) (o.elim (pure (.refused, st)) k) := by cases o; exacts [rfl, hk _]
  have wait {c : Prop} [Decidable c] (o : Option J.Book) {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ b, Leaves (fun r => r.2.known = st.known) (k b)) :
      Leaves (fun r => r.2.known = st.known) (if c then o.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split; exacts [elim o hk, rfl]
  rcases x with (z | z) | x
  · exact Ends.map _ fun _ => rfl
  · exact Ends.map _ fun _ => rfl
  cases x <;> simp only [Setup.host]
  case fix => exact absurd rfl (hx _ _ _)
  case draw => exact Ends.seq _ fun o => by cases o <;> rfl
  case start =>
    refine elim _ fun r => Ends.seq _ fun o => ?_
    split
    · exact Ends.seq _ fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl
    · rfl
  case join => exact wait _ fun B => Ends.seq _ fun o => by cases o <;> first | exact ends .. | rfl
  case round => exact wait _ fun B => Ends.seq _ fun o => by cases o <;> first | exact ends .. | rfl
  case verdict => exact wait _ fun B => Ends.seq _ fun _ => Ends.seq _ fun _ => ends ..
  case fail => exact wait _ fun B => ends ..
  case run => exact elim _ fun _ => by split_ifs; exacts [acts .., rfl]
  all_goals first | exact acts .. | exact elim _ fun _ => acts ..
theorem asking_known {x : kid.J.Calls} (hx : ∀ t k y, x ≠ .inr (.fix t k y)) (key st) :
    Leaves (fun r => r.2.known = st.known) (asking H C kid key x st) := by
  have up := Ends.via (host_known (H := H) (C := C) (a := kid.pk.1) (s := standIn kid.pk.2)
    (streams := fun _ _ => Classical.arbitrary _) hx st) fun c => call (R := Needs.Ans kid) (.inl c)
  rcases x with x | x
  · exact up
  cases x
  case fix => exact absurd rfl (hx _ _ _)
  case run i r =>
    simp only [asking, Setup.hostOn]
    cases Setup.own _ r
    · exact rfl
    · simp only [Option.elim]
      split_ifs
      exacts [Ends.map _ fun _ => rfl, rfl]
  case approved => exact Ends.map _ fun _ => rfl
  case reply => exact Ends.map _ fun _ => rfl
  all_goals exact up
def isFix {E : SeedEngine.Setting} [E.Chosen] : E.Call → Bool
  | .fix _ => true
  | _ => false
theorem host_quiet {J : Setup Γ G} {a s streams} {x : J.Calls} (hx : ∀ t k y, x ≠ .inr (.fix t k y)) (st : J.State) :
    (Setup.host H C a s streams x st).Calls (onEngine isFix) 0 := by
  have seq {α β : Type} {p : J.Code α} {k : α → J.Code β} (hp : p.Calls (onEngine isFix) 0) (hk : ∀ b, (k b).Calls (onEngine isFix) 0) :
      (p >>= k).Calls (onEngine isFix) 0 := hp.bind hk
  have elim {β : Type} (o : Option β) {k : β → J.Code (J.Answer × J.State)} (hk : ∀ b, (k b).Calls (onEngine isFix) 0) :
      (o.elim (pure (.refused, st)) k).Calls (onEngine isFix) 0 := by cases o; exacts [trivial, hk _]
  have wait {c : Prop} [Decidable c] (o : Option J.Book) {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ b, (k b).Calls (onEngine isFix) 0) :
      (if c then o.elim (pure (.refused, st)) k else pure (.refused, st)).Calls (onEngine isFix) 0 := .ite (elim o hk) trivial
  rcases x with (z | z) | x
  · exact (quiet_engine rfl).map
  · exact (quiet_oracle _).map
  cases x <;> simp only [Setup.host]
  case fix => exact absurd rfl (hx _ _ _)
  case draw => exact seq (quiet_engine rfl) fun o => by cases o <;> trivial
  case start =>
    refine elim _ fun r => seq (quiet_rules ..) fun o => ?_
    split
    · exact seq (quiet_engine rfl) fun o => by rcases o with _ | ⟨_, _⟩ <;> trivial
    · trivial
  case join => exact wait _ fun B => seq (quiet_engine rfl) fun o => by cases o <;> first | exact quiet_ends .. | trivial
  case round => exact wait _ fun B => seq (quiet_engine rfl) fun o => by cases o <;> first | exact quiet_ends .. | trivial
  case verdict => exact wait _ fun B => seq (quiet_engine rfl) fun _ => seq (quiet_engine rfl) fun _ => quiet_ends ..
  case fail => exact wait _ fun B => quiet_ends ..
  case run => exact elim _ fun _ => .ite (quiet_acts ..) trivial
  all_goals first | exact quiet_acts .. | exact elim _ fun _ => quiet_acts ..
theorem asking_quiet {x : kid.J.Calls} (hx : ∀ t k y, x ≠ .inr (.fix t k y)) (key st) :
    (asking H C kid key x st).Calls (onNeeds isFix) 0 := by
  have up := calls_lift (kid := kid) (host_quiet (H := H) (C := C) (a := kid.pk.1) (s := standIn kid.pk.2)
    (streams := fun _ _ => Classical.arbitrary _) hx st)
  rcases x with x | x
  · exact up
  cases x
  case fix => exact absurd rfl (hx _ _ _)
  case run i r =>
    simp only [asking, Setup.hostOn]
    cases Setup.own _ r
    · exact trivial
    · simp only [Option.elim]
      split_ifs
      exacts [(quiet_front ..).map, trivial]
  case approved => exact (quiet_front ..).map
  case reply => exact (quiet_front ..).map
  all_goals exact up

end ExactSeeds.SlotBatch.Joined.Proof.Whole.ToReal
