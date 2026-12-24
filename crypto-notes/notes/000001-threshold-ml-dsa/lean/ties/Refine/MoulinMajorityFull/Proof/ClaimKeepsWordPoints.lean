import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRelay
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordDigest
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β γ : Type}

theorem lower_grow {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {p : Prog (ByteMove G) ByteMove.Reply γ}
    {b : Lower k last × List Point} {r : γ} {b' : Lower k last × List Point}
    (u : Approvals.Path (LowerAct k last X) p b r b') : ∃ q, b'.2 = b.2 ++ q := by
  induction p generalizing b with
  | ret a => obtain ⟨rfl, rfl⟩ := u; exact ⟨[], by simp⟩
  | draw q f ih => obtain ⟨a, u⟩ := u; exact ih a u
  | ask x f ih =>
    obtain ⟨y, b₁, ⟨pts, -, e⟩, u⟩ := u
    obtain ⟨q, e'⟩ := ih y u
    exact ⟨pts ++ q, by rw [e', e, List.append_assoc]⟩

theorem gate_grow {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {p : Dn G γ}
    {z : Hosts G × Lower k last × List Point} {r : γ} {z' : Hosts G × Lower k last × List Point}
    (u : Approvals.Path (GateRun k last X) p z r z') : ∃ q, z'.2.2 = z.2.2 ++ q := by
  induction p generalizing z with
  | ret a => obtain ⟨rfl, rfl⟩ := u; exact ⟨[], by simp⟩
  | draw q f ih => obtain ⟨a, u⟩ := u; exact ih a u
  | ask x f ih =>
    rcases x with c | e
    · obtain ⟨y, z₁, m, u⟩ := u
      obtain ⟨q₁, e₁⟩ := lower_grow m
      obtain ⟨q₂, e₂⟩ := ih y u
      exact ⟨q₁ ++ q₂, by rw [e₂, show z₁.2.2 = z.2.2 ++ q₁ from e₁, List.append_assoc]⟩
    · exact e.elim

section
variable {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}

def approvalPt (n m : Bytes) : Point := Sum.inr (Fun.hash (encode [label "approval", n, m]))

theorem wpRun_grow (p : Dn G γ) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X p z fun _ z' => ∃ q, z'.2.2 = z.2.2 ++ q := fun _ _ u => gate_grow u

theorem wpRun_approvalRead (n m : Bytes) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (approvalRead (G := G) n m) z fun _ z' => approvalPt n m ∈ z'.2.2 ∧ ∃ q, z'.2.2 = z.2.2 ++ q := by
  unfold approvalRead hashing
  rw [wpRun_map, wpRun_map, wpRun_real]
  rintro r ⟨d', b', l'⟩ hg
  obtain ⟨d0, b0, l0⟩ := z
  obtain ⟨-, -, -, e⟩ := gateRun_hash hg
  refine ⟨?_, [approvalPt n m], e⟩
  rw [e]; exact List.mem_append_right _ (List.mem_singleton_self _)

theorem wpRun_reads (m : Bytes) : ∀ (l : List Bytes) (z : Hosts G × Lower k last × List Point),
    WpRun k last X (l.mapM fun n => approvalRead (G := G) n m) z
      fun _ z' => (∀ n ∈ l, approvalPt n m ∈ z'.2.2) ∧ ∃ q, z'.2.2 = z.2.2 ++ q := by
  intro l
  induction l with
  | nil =>
    intro z; rw [List.mapM_nil, wpRun_pure]
    refine ⟨fun _ h => ?_, [], by simp⟩
    cases h
  | cons a l ih =>
    intro z
    rw [List.mapM_cons, wpRun_bind]
    refine (wpRun_approvalRead a m z).mono fun _ z₁ ⟨h1, q₁, e₁⟩ => ?_
    rw [wpRun_bind]
    refine (ih z₁).mono fun _ z₂ ⟨h2, q₂, e₂⟩ => ?_
    rw [wpRun_pure]
    refine ⟨fun n hn => ?_, q₁ ++ q₂, by rw [e₂, e₁, List.append_assoc]⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · obtain ⟨q, e⟩ := (⟨q₂, e₂⟩ : ∃ q, z₂.2.2 = z₁.2.2 ++ q); rw [e]; exact List.mem_append_left _ h1
    · exact h2 n hn

theorem withdraw_reads (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (c m : Bytes)
    (c₀ : ℕ) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (St.ask k N s h (.withdraw c m) f c₀) z fun _ z' =>
      s.Passes k N h p (.withdraw c m) ∧ c₀ < 2 ^ 64 → Formed' c →
        ∀ n ∈ ({ p with calls := p.calls + 1 } : Proc G).names, approvalPt n (formatted c m) ∈ z'.2.2 := by
  by_cases hpass : s.Passes k N h p (.withdraw c m) ∧ c₀ < 2 ^ 64
  · have h3 : St.Passes k N s h p (.withdraw c m) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdraw c m ≠ .start d' ∧ Public.withdraw c m ≠ .join d') :=
      ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
    simp only [St.ask, hp, if_pos h3]
    rw [if_neg (fun e => e), wpRun_map]
    simp only [Proc.word]
    split_ifs with hc
    · rw [wpRun_bind]
      unfold Proc.withdrawReads; rw [wpRun_map]
      refine (wpRun_reads _ _ z).mono fun _ z₁ hz₁ => ?_
      obtain ⟨h1, -⟩ := hz₁
      refine (wpRun_grow _ z₁).mono fun _ z₂ ⟨q, e⟩ => fun _ _ n hn => ?_
      rw [e]; exact List.mem_append_left _ (h1 n hn)
    · rw [wpRun_pure]; intro _ hc'; exact absurd hc' hc
  · have h3 : ¬ (St.Passes k N s h p (.withdraw c m) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdraw c m ≠ .start d' ∧ Public.withdraw c m ≠ .join d')) :=
      fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpRun_pure]
    exact fun u => absurd u hpass
end

theorem sep_of_apart {X : Tables} {hist asked : List Point} (hc : ¬ Collides X hist asked) {p : Proc G} {m : Bytes}
    (hseen : ∀ x ∈ p.approved, approvalPt x.1 x.2 ∈ hist)
    (hread : ∀ nm ∈ p.approved.map Prod.fst, approvalPt nm m ∈ asked)
    (hlen : ∀ x ∈ p.approved, x.1.length < 2 ^ 100 ∧ x.2.length < 2 ^ 100) (hm : m.length < 2 ^ 100)
    (hl : (label "approval").length < 2 ^ 100) :
    ∀ x ∈ p.approved, ∀ nm ∈ p.approved.map Prod.fst,
      X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [nm, m] → x.2 = m := by
  intro x hx nm hnm e
  have e' := hash_apart hc (hread nm hnm) (List.mem_append_left _ (hseen x hx)) e.symm
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hnm
  have := encode3_inj hl (hlen x' hx').1 hm hl (hlen x hx).1 (hlen x hx).2 e'
  exact this.2.2.symm

theorem names_all (p : Proc G) (hc : (p.approved.map Prod.fst).dedup.length ≤ 2 ^ 39) :
    ∀ nm ∈ p.approved.map Prod.fst, nm ∈ p.names := by
  intro nm hnm
  unfold Proc.names
  rw [List.take_of_length_le hc]
  exact List.mem_dedup.2 hnm
end Refine.MoulinMajorityFull
