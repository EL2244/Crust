import MoulinMajority.WithoutKeyFile.Proof.Approvals.WireReply
import MoulinMajority.WithoutKeyFile.Proof.Approvals.WireStart
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals
open Classical Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.Approvals.Wire

theorem wired (c : Cored) : Wired := by
  intro G k o h ok
  obtain ⟨I, i₀, facts, C⟩ := c G o ok.1
  refine ⟨fun z => Wire.Tied o h I z.1 z.2, inv_first i₀, fun z i => facts_of facts i, ?_⟩
  rintro x ⟨s, z⟩ y ⟨s', z'⟩ i d
  cases x with
  | ora x => obtain ⟨_, _, ⟨rfl, rfl⟩, e, rfl⟩ := d; cases e; exact ⟨i, rfl, rfl⟩
  | fn f =>
    have (p : Prog (Vault G) Vault.Reply f.Ans) (u : ∀ y z', Path (Acts o h) p z y z' → z' = z ∧ Answers (G := G) h (.ask f) y)
        (d : Path (Acts o h) ((·, s) <$> p) z (y, s') z') : Wire.Tied o h I s' z' ∧ Wrote o h (.fn f) (s, z) y (s', z') := by
      obtain ⟨a, z₁, e₁, e₂, rfl⟩ := path_bind d
      cases e₂
      obtain ⟨rfl, v⟩ := u _ _ e₁
      exact ⟨i, rfl, by cases f <;> exact v⟩
    refine this _ (fun y z' e => ?_) d
    cases f with
    | hash x => obtain ⟨_, _, ⟨v, rfl⟩, rfl, rfl⟩ := e; exact ⟨rfl, v⟩
    | prf => obtain ⟨_, _, ⟨-, rfl⟩, rfl, rfl⟩ := e; exact ⟨rfl, trivial⟩
    | g w x =>
      obtain ⟨_, _, ⟨-, rfl⟩, e⟩ := e
      split_ifs at e
      · obtain ⟨_, _, ⟨-, rfl⟩, -, rfl⟩ := e; exact ⟨rfl, trivial⟩
      · exact ⟨e.2, trivial⟩
  | committee ρ data => exact wp_roster ok i ρ data _ _ _ d
  | outside j ct w a b lo hi => exact wp_outside (k := k) i j ct w a b lo hi _ _ _ d
  | start j data => exact wp_start ok C i j data _ _ _ d
  | reply c a b => exact wp_reply ok C i c a b _ _ _ d
  | abort c => exact wp_stop (k := k) C i c _ _ _ d
  | sign c data => exact wp_wave (k := k) C i c data _ _ _ d
  | hedge w n => exact wp_hedge (k := k) i w n _ _ _ d
  | refused c j => exact wp_refused (k := k) i c j _ _ _ d
end MoulinMajority.WithoutKeyFile.Approvals
