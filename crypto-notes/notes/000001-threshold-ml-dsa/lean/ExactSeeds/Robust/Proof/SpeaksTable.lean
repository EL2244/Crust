import ExactSeeds.Robust.Proof.SpeaksDefs
/-! Calls on tallies keep the invariant. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
variable {T T' : X.Tb} {m : X.Mem}

section Table
variable (e : ∀ z, (∀ b, z ≠ .tally b) → T' z = T z)
include e
theorem act_chain (r g w) : T' (.chain r g w) = T (.chain r g w) := e _ nofun
theorem act_name (w) : T' (.name w) = T (.name w) := e _ nofun
theorem act_audit (w) : T' (.audit w) = T (.audit w) := e _ nofun
theorem act_steps : X.Steps T' = X.Steps T := by
  funext u v; simp only [Steps, act_chain e]
theorem act_inRun : X.InRun m T' = X.InRun m T := by
  funext u; simp only [InRun, act_name e, act_steps e]
theorem act_closes : X.Closes T' = X.Closes T := by
  funext u w; simp only [Closes, act_chain e]
theorem act_due : X.Due m T' = X.Due m T := by
  funext l; simp only [Due, act_inRun e, act_closes e]
theorem act_leads : X.Leads m T' = X.Leads m T := by
  funext u; simp only [Leads, act_inRun e, act_due e, act_audit e, act_steps e]
theorem act_before : X.Before m T' = X.Before m T := by
  funext u v; simp only [Before, act_due e, act_audit e, act_steps e, act_closes e]
theorem act_safe {V : X.Vals} (h : X.Safe m T V) : X.Safe m T' V := by
  simpa only [Safe, act_leads e, act_chain e, act_due e, act_audit e] using h
theorem act_tidy (h : X.Tidy m T) : X.Tidy m T' := by
  have k {z y d} (a : T' z = some y) (b : gives z y = some d) : T z = some y := by
    rw [← e z, a]
    rintro w rfl
    cases b
  exact ⟨fun z z' y y' d a a' b b' => h.calls z z' y y' d (k a b) (k a' b') b b', h.batches, h.offers⟩
end Table

section Public
variable (e : ∀ z, (∀ b, z ≠ .tally b) → T' z = p.T z)
include e
theorem act_pub_leads : Pub.Leads { p with T := T' } = p.Leads := act_leads e
theorem act_pub_whole : Pub.Whole { p with T := T' } = p.Whole := by
  funext u; simp only [Pub.Whole, act_pub_leads e]
theorem act_pub_done : Pub.Done { p with T := T' } = p.Done := by
  funext u a z; simp only [Pub.Done, act_pub_leads e]; rfl
theorem act_pub_came : Pub.Came { p with T := T' } = p.Came := by
  funext j u; simp only [Pub.Came, act_pub_leads e, act_pub_whole e, act_before e]
theorem act_pub_newest : Pub.Newest { p with T := T' } = p.Newest := by
  funext j u; simp only [Pub.Newest, act_pub_leads e, act_steps e]
theorem Order.tallied (o : Order p pend) : Order { p with T := T' } pend :=
  { o with
    tidy := act_tidy e o.tidy
    named := by simpa only [act_name e] using o.named
    tasks := by simpa only [act_pub_leads e, act_pub_newest e] using o.tasks
    pend := by simpa only [act_pub_leads e, act_pub_newest e, act_pub_came e] using o.pend
    said := by simpa only [act_pub_leads e, act_pub_came e] using o.said
    line := by simpa only [act_pub_leads e, act_steps e] using o.line
    ended := by simpa only [act_inRun e, act_closes e] using o.ended
    seats := by simpa only [act_pub_leads e, act_steps e] using o.seats
    seated := by simpa only [act_pub_leads e] using o.seated
    tight := by simpa only [act_pub_whole e] using o.tight }
theorem Tied.tallied (t : Tied μ p y L x W) : Tied μ { p with T := T' } y L x W :=
  { t with
    safe := act_safe e t.safe
    sent := by simpa only [act_pub_leads e] using t.sent
    stray := by simpa only [act_pub_leads e] using t.stray
    data := by simpa only [act_pub_leads e] using t.data
    sound := by simpa only [act_pub_leads e] using t.sound
    record := by simpa only [act_pub_done e] using t.record
    blank := by simpa only [act_pub_done e] using t.blank
    vault := by simpa only [act_pub_done e] using t.vault
    errors := by simpa only [act_pub_whole e] using t.errors
    shift := by simpa only [act_pub_whole e] using t.shift
    mark := by simpa only [act_pub_whole e] using t.mark }
end Public

theorem Inv.tallied {m : X.Mem × X.Party} {m' : X.Mem × X.G.Log} {w : X.St × VaultLog X.G} {T T' : X.Tb} (h : Inv μ pend (m, L, T) (m', w, T))
    (e : ∀ z, (∀ b, z ≠ .tally b) → T' z = T z) : Inv μ pend (m, L, T') (m', w, T') :=
  ⟨h.mem, rfl, h.order.tallied e, h.tied.tallied e⟩
end ExactSeeds.Robust.Proof.Setup
