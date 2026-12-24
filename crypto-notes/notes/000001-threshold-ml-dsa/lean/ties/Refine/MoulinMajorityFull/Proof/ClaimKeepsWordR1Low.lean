import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
variable {G : Setup} {α β γ : Type}

def WireFits (k : Kit G) (s : Wires G) (ρ : ℕ) (data y : Bytes) : Prop :=
  let n := #(G.members ρ); let key (p : ℕ) := (data.drop (3 + 1568 * p)).take 1568
  data.take 3 = [G.threshold ρ, n, Moulin.Proof.Up.most (G.params ρ) + 65].map (.ofNat 256) ∧ data.length = 3 + 1568 * n + 96 ∧
    ((List.range n).map key).Nodup ∧ y ∉ s.barred ∧ (∀ x ∈ s.committees, x.1 ≠ ρ ∧ x.2.1 ≠ data) ∧ ∀ j ∈ G.members ρ,
      if j ∈ G.corrupt then ∀ i, key (G.point j - 1) ≠ s.pk (k.host i) else key (G.point j - 1) = s.pk (k.host j)

def wireCommittee (k : Kit G) (s : Wires G) (ρ : ℕ) (data y : Bytes) : Option Bytes × Wires G :=
  if WireFits k s ρ data y then (some [], { s with committees := (ρ, data, y) :: s.committees }) else (none, s)

theorem wire_committee (k : Kit G) (s : Wires G) (ρ : ℕ) (data : Bytes) :
    Wires.answer k (.committee ρ data) s =
      Prog.ask (Vault.sec (.hash (encode [label "cohort", data]))) fun y => Prog.ret (wireCommittee k s ρ data y) := by
  show Prog.ask _ _ = Prog.ask _ _
  refine congrArg _ (funext fun y => ?_)
  unfold wireCommittee
  by_cases h : WireFits k s ρ data y
  · rw [if_pos h]
    show ((need' (WireFits k s ρ data y) >>= fun _ => _ : W G Bytes) s) = _
    unfold need'; rw [if_pos h]; rfl
  · rw [if_neg h]
    show ((need' (WireFits k s ρ data y) >>= fun _ => _ : W G Bytes) s) = _
    unfold need'; rw [if_neg h]; rfl

theorem lowerProg_hashed (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (x : ByteMove G) (b : Lower k last)
    (e : Bytes) (g : Bytes → x.Reply × Wires G)
    (hw : Wires.answer k x b.1.1 = Prog.ask (Vault.sec (.hash e)) fun y => Prog.ret (g y)) :
    (Hop.raise ((onBytesFed k last).host x b)).via (toPointB k last) =
      Prog.ask (Sum.inr (Fun.hash e) : Point) fun v => Prog.ret ((g (List.ofFn v)).1, ((g (List.ofFn v)).2, b.1.2), b.2) := by
  obtain ⟨⟨ws, ⟨⟩, w⟩, ⟨sf, l⟩, rg⟩ := b
  have eE : (wire k (LayerOutput G β)).host x ws = Prog.ask (Sum.inl (Vault.sec (.hash e))) fun y => Prog.ret (g y) := by
    have e1 : (wire k (LayerOutput G β)).host x ws = (Wires.answer k x ws).via fun y => Prog.ask (Sum.inl y) Prog.ret := rfl
    rw [e1, show Wires.answer k x ws = _ from hw]; rfl
  have eD : (above k last).host x (ws, (), w) =
      Prog.ask (Sum.inl (SecretCall.hash e)) fun y => Prog.ret ((g y).1, (g y).2, (), w) := by
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((wire k (LayerOutput G β)).host x ws).serve
      (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).inner (wire k (LayerOutput G β)).V) ((), w) = _
    rw [eE]; rfl
  have eC : (onBytesFed k last).host x ((ws, (), w), (sf, l), rg) =
      Prog.ask (Sum.inr (Sum.inr (Sum.inl (Fun.hash e)))) fun v =>
        Prog.ret ((g (List.ofFn v)).1, ((g (List.ofFn v)).2, (), w), (sf, l), rg) := by
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((above k last).host x (ws, (), w)).serve
      (((safeFed k).comp (kemGame k)).inner (above k last).V) ((sf, l), rg) = _
    rw [eD]; rfl
  erw [eC]; rfl

def Lower.wired {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (b : Lower k last) (ws : Wires G) :
    Lower k last := ((ws, b.1.2), b.2)

section
variable {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}

theorem lowerAct_committee {ρ : ℕ} {data : Bytes} {b b' : Lower k last} {l l' : List Point} {r : Option Bytes}
    (h : LowerAct k last X (.committee ρ data) (b, l) r (b', l')) :
    r = (wireCommittee k b.1.1 ρ data (hashOf X data)).1 ∧ b' = b.wired (wireCommittee k b.1.1 ρ data (hashOf X data)).2 ∧
      l' = l ++ [committeePt data] := by
  obtain ⟨pts, hm, hl⟩ := h
  have hm2 := tracedAt_mem_of_eq X.pt (lowerProg_hashed k last (.committee ρ data) b _ _ (wire_committee k b.1.1 ρ data)) _ _ hm
  simp only [tracedAt, PMF.support_map, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hm2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm2
  exact ⟨rfl, rfl, hl⟩

def dutyCommittee (d : Hosts G) (ρ : ℕ) (data y : Bytes) : Hosts G :=
  { d with committees := (ρ, y) :: d.committees, seen := encode [label "cohort", data] :: d.seen }

theorem gateRun_committee {ρ : ℕ} {data : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    {r : Option Bytes} (h : GateRun k last X (.inl (.inr (.committee ρ data))) (d, b, l) r (d', b', l')) :
    committeePt data ∈ l' ∧
      (WireFits k b.1.1 ρ data (hashOf X data) → r = some [] ∧ d' = dutyCommittee d ρ data (hashOf X data) ∧
        b' = b.wired { b.1.1 with committees := (ρ, data, hashOf X data) :: b.1.1.committees }) ∧
      (¬ WireFits k b.1.1 ρ data (hashOf X data) → r = none ∧ d' = d ∧ b' = b) := by
  have key : WpL k last X (Approvals.act k (.committee ρ data)) d (b, l) fun r d' z' => committeePt data ∈ z'.2 ∧
      (WireFits k b.1.1 ρ data (hashOf X data) → r = some [] ∧ d' = dutyCommittee d ρ data (hashOf X data) ∧
        z'.1 = b.wired { b.1.1 with committees := (ρ, data, hashOf X data) :: b.1.1.committees }) ∧
      (¬ WireFits k b.1.1 ρ data (hashOf X data) → r = none ∧ d' = d ∧ z'.1 = b) := by
    unfold Approvals.act
    rw [wpL_bind, wpL_pass]
    rintro y ⟨b₁, l₁⟩ hy
    obtain ⟨e1, e2, e3⟩ := lowerAct_committee hy
    subst e1 e2 e3
    unfold wireCommittee
    by_cases hf : WireFits k b.1.1 ρ data (hashOf X data)
    · rw [if_pos hf]
      show WpL k last X _ _ _ _
      rw [wpL_bind]
      refine wpL_hashed _ _ fun q => ?_
      show WpL k last X _ _ _ _
      rw [wpL_bind, wpL_modify]
      show WpL k last X _ _ _ _
      rw [wpL_pure]
      exact ⟨by simp, fun _ => ⟨rfl, rfl, rfl⟩, fun u => absurd hf u⟩
    · rw [if_neg hf]
      exact ⟨by simp, fun u => absurd u hf, fun _ => ⟨rfl, rfl, rfl⟩⟩
  exact key r d' (b', l') h

theorem relay_committee (N : ℕ) (s : St G) (ρ : ℕ) (data : Bytes) (d : Hosts G) (b : Lower k last) (l : List Point) :
    WpRun k last X (St.host k N (.committee ρ data) s) (d, b, l) fun r z' => committeePt data ∈ z'.2.2 ∧
      (WireFits k b.1.1 ρ data (hashOf X data) →
        r = (true, { s with committees := (ρ, data, hashOf X data) :: s.committees }) ∧ z'.1 = dutyCommittee d ρ data (hashOf X data) ∧
          z'.2.1 = b.wired { b.1.1 with committees := (ρ, data, hashOf X data) :: b.1.1.committees }) ∧
      (¬ WireFits k b.1.1 ρ data (hashOf X data) → r = (false, s) ∧ z'.1 = d ∧ z'.2.1 = b) := by
  unfold St.host
  rw [wpRun_bind, wpRun_real]
  rintro y ⟨d₁, b₁, l₁⟩ hg
  obtain ⟨hp, h1, h2⟩ := gateRun_committee hg
  by_cases hf : WireFits k b.1.1 ρ data (hashOf X data)
  · obtain ⟨rfl, rfl, rfl⟩ := h1 hf
    show WpRun k last X (_ <$> hashing "cohort" [data]) _ _
    unfold hashing
    rw [wpRun_map, wpRun_map, wpRun_real]
    rintro v ⟨d₂, b₂, l₂⟩ hg2
    obtain ⟨rfl, rfl, rfl, q, rfl⟩ := gateRun_fn hg2
    exact ⟨List.mem_append_left _ hp, fun _ => ⟨rfl, rfl, rfl⟩, fun u => absurd hf u⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h2 hf
    show WpRun k last X (pure (false, s)) _ _
    rw [wpRun_pure]
    exact ⟨hp, fun u => absurd u hf, fun _ => ⟨rfl, rfl, rfl⟩⟩
end
end Refine.MoulinMajorityFull
