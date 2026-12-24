import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountAll
/-! # The gains and the counts of the reduced adversary -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Byte
open MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Count
open Common (Layer Gains Sends onBelow)
open Common.Hop (Weigh)
open Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem own_weigh (s : HiddenStore G) (x : Place) (n : ℕ) :
    Weigh Act.isOra n ((s.own x).via fun y => (.ask (.inr y) .ret : Prog (Act G ⊕ Cell) (Two Act.Reply Cell.Ans) (Cell.Ans y))) (max n 1) := by
  unfold HiddenStore.own
  split <;> exact ⟨le_max_right _ _, fun _ => trivial⟩
theorem ask_weigh (s : HiddenStore G) (f : Fun) (n : ℕ) :
    Weigh Act.isOra n ((s.ask f).via fun y => (.ask (.inr y) .ret : Prog (Act G ⊕ Cell) (Two Act.Reply Cell.Ans) (Cell.Ans y))) (max n 1) := by
  cases f with
  | g w y =>
    unfold HiddenStore.ask; dsimp only
    split
    · exact own_weigh ..
    · split
      exacts [own_weigh .., ⟨le_max_right _ _, fun _ => trivial⟩]
  | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
  | prf key label y =>
    unfold HiddenStore.ask; dsimp only
    split
    exacts [own_weigh .., ⟨le_max_right _ _, fun _ => trivial⟩]

theorem relay_profile (k : Kit G) (α : Type) : (relay k α).Profile Low.isOra Act.isOra (max · 1) := by
  intro x s hx
  rcases x with (b | y)
  · rcases b with (m | _ | _ | _ | _ | _ | _)
    · cases m with
      | online a =>
        cases a with
        | ora z => exact ⟨.ask (.inl (.move (.online (.ora z)))) .ret, rfl, fun n => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
        | _ => exact absurd hx (by simp [Low.isOra])
      | _ => exact absurd hx (by simp [Low.isOra])
    all_goals exact absurd hx (by simp [Low.isOra])
  · cases y with
    | ask f =>
      refine ⟨(s.1.ask f).via fun y => .ask (.inr y) .ret, ?_, fun n => ask_weigh s.1 f n⟩
      show _ <$> ((fun a => (a, s.1)) <$> s.1.ask f).via _ = _
      rw [Common.via_map]; exact Law.bind_assoc ..
    | _ => exact absurd hx (by simp [Low.isOra])

theorem passOn_calls (c : Act G → Bool) (x : Move G) (j : Option (Party G)) (o : Owners G) : Law.Calls c (passOn x j o) 3 := by
  have b (y : Act G) : (c y).toNat ≤ 1 := Bool.toNat_le _
  cases j with
  | none => exact ⟨(b _).trans (by omega), fun _ => trivial⟩
  | some j =>
    refine ⟨(b _).trans (by omega), fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩
    · have := b (.move x); have := b (.move .look); omega
    · have := b (.move x); have := b (.move .look); have := b (.move (.online .look)); omega
theorem passOn_quiet (x : Move G) (h : x.isOra = false) (j : Option (Party G)) (o : Owners G) : Law.Calls Act.isOra (passOn x j o) 0 := by
  have e : (Act.isOra (.move x)).toNat ≤ 0 := by simp [Act.isOra, h]
  cases j with
  | none => exact ⟨e, fun _ => trivial⟩
  | some j => exact ⟨e, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩
/-- The moves over ideal channels for one call below the vault. -/
def upward : StepCall G ⊕ SecretCall G → ℕ | .inl (.fall _) => 1 | .inl _ => 3 | .inr _ => 0
theorem relay_calls (k : Kit G) (c : Act G → Bool) (y) (t : (relay k α).σ) : Law.Calls (onBelow c) ((relay k α).host y t) (upward y) := by
  rcases y with y | y
  · refine Law.calls_map.2 (calls_via_inl _ _ _ ?_)
    cases y with
    | fall j => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    | sends c y => trivial
    | _ => exact passOn_calls ..
  · exact Law.calls_map.2 (calls_side ..)
theorem relay_steps0 (k : Kit G) (α : Type) : (relay k α).Steps Low.isOra (onBelow Act.isOra) (fun _ => True) 0 := by
  refine ⟨fun i _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun a s _ => trivial⟩
  rcases x with y | y
  · refine Law.calls_map.2 (calls_via_inl _ _ _ ?_)
    cases y with
    | fall j => exact ⟨le_rfl, fun _ => trivial⟩
    | sends c y => trivial
    | move m =>
      refine passOn_quiet m ?_ ..
      cases m with
      | online a => cases a <;> first | rfl | exact absurd rfl hx
      | _ => rfl
    | _ => exact passOn_quiet _ rfl ..
  · exact Law.calls_map.2 (calls_side ..)
theorem reducer_profile (k : Kit G) (α : Type) :
    ((wire k α).comp ((vault true (Party G → Bytes) α).comp (relay k α))).Profile ByteMove.isOra Act.isOra (fun n => 2 * max n 1) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_profile k α)).2.2 _ _ _ _ _ _ _
    ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (vault_profile (G := G) true (Party G → Bytes) α)).2.2 _ _ _ _ _ _ _ (relay_profile k α))
theorem reduced_sends (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends ByteMove.isOra A M) :
    Sends Act.isOra (reduced (k := k) A) (moves k M) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (reducer_profile k α)).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _
    (low_steps true k hk (relay k α) _ upward 0 3 1 _ (fun _ => le_rfl) (fun y => by cases y <;> simp [upward]) (fun _ => le_rfl)
      (relay_calls k _) (fun _ _ _ => trivial) (fun _ _ => trivial) (by omega) fun h => by
        have : #(k.places h) ≤ univ.sup fun h => #(k.places h) := le_sup (f := fun h => #(k.places h)) (mem_univ h); omega))
theorem reduced_eq (k : Kit G) (A : ByteAdversary G α) :
    reduced (k := k) A = (relay k α).run ((vault (G := G) true _ α).run ((wire k α).run A)) := by
  unfold reduced
  rw [tools.composes, tools.composes]
theorem vault_calls (ideal : Bool) (k : Kit G) (hk : k.Ok) {A : ByteAdversary G α} {n M : ℕ} (h : Counted A n M) (pk) :
    Law.Calls Low.isOra ((vault (G := G) ideal _ α).run ((wire k α).run A) pk) (2 * n + 8 * (M + 2)) := by
  simpa using calls_run (vault_profile (G := G) ideal _ α) (own_zero (vault_steps (G := G) ideal _ α) _)
    (calls_run (wire_profile k α) (wire_own_ora k hk A M h.2) h.1) pk
end MoulinHelped.Adaptive.OnBytes.Byte
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Shared.Games Moulin.Proof MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Count Common
theorem reducedGains : ReducedGains := by
  intro G k α hk A v M hv hM
  have P1 := tools.passes _ _ _ _ _ _ _ _ (wire k α) ByteMove.isOra Vault.isOra (2 * ·) (wire_profile k α)
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v _ (wire_own_ora k hk A M hM) hv
  have P2 := tools.passes _ _ _ _ _ _ _ _ (vault (G := G) true (Party G → Bytes) α) (Vault.isOra (G := G))
    (Low.isOra (G := G)) id (vault_profile (G := G) true _ α)
  have B2 := P2.1 ⟨()⟩ ((wire k α).run A) _ 0 (own_zero (vault_steps (G := G) true _ α) _) B1
  have P3 := tools.passes _ _ _ _ _ _ _ _ (relay k α) Low.isOra Act.isOra (max · 1) (relay_profile k α)
  have B3 := P3.1 ⟨({ seeds := fun _ => 0 }, [], [])⟩ ((vault (G := G) true _ α).run ((wire k α).run A)) _ 0
    (own_zero (relay_steps0 k α) _) B2
  exact ⟨reduced_eq k A ▸ B3, reduced_sends k hk A M hM⟩
theorem callsAbove : CallsAbove := by
  intro G k α last hk A n M h pk
  unfold above
  rw [tools.composes, tools.composes]
  simpa using calls_run (core_profile last) (own_zero (core_steps last) _) (vault_calls false k hk h) pk
theorem reducedCounts : ReducedCounts := fun G k α A n M hk h => ⟨fun i => by
  rw [reduced_eq]
  simpa using calls_run (relay_profile k α) (own_zero (relay_steps0 k α) _) (vault_calls true k hk h) i, reduced_sends k hk A M h.2⟩
end MoulinHelped.Adaptive.OnBytes.Linking
