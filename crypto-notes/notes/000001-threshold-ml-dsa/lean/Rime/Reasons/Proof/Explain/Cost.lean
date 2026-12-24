import Rime.Proof.Adaptive.Cost
import Rime.Proof.Adaptive.CostFaces
import Rime.Proof.Adaptive.LiftTree
import Rime.Reasons.Proof.Base
import Rime.Reasons.Statement.Claims
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Quantum
open Rime.Keygen (work)
open Rime.Model.Hosted (pointwise_one plain_kept tree_shadow)
open Rime.Model.Adaptive.Cost (serve_calls up_calls aside_up perStep)
open Rime.Model.Adaptive.Lifting (under_bare under_skel under_live)
variable {ρ : Row} {W : World ρ.n}

theorem Readers.imp {P P' : (Φ : Face (signer ρ W)) → ((z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) → ℕ → Prop} (h : Readers P)
    (i : ∀ Φ read κ, P Φ read κ → P' Φ read κ) : Readers P' :=
  ⟨i _ _ _ h.1, fun w hw => let ⟨a, b, c⟩ := h.2 w hw; ⟨fun whole => i _ _ _ (a whole), i _ _ _ b, i _ _ _ c⟩⟩
theorem both_thirty (C : Whole.Coding (signer ρ W)) (z : Ora (signer ρ W)) : Law.Calls (fun _ => true) (readBoth C z) 30 := by
  cases z
  case a rho =>
    unfold readBoth Wide.expandA
    exact Hop.calls_each (k := 6) (n := 5) fun _ => Hop.calls_each (k := 5) (n := 1) fun _ => Law.calls_map.2 (calls_one _)
  all_goals exact ⟨by simp, fun _ => trivial⟩
theorem reads_few : Readers fun (_ : Face (signer ρ W)) read κ => ∀ z, Law.Calls (fun _ => true) (read z) κ :=
  ⟨Cost.typed_one, fun _ _ => ⟨fun _ => Cost.bytes_one _, both_thirty _, Cost.full_thirty _⟩⟩

variable {Φ : Face (signer ρ W)} {read : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans} {κ : ℕ}
section
variable (few : ∀ z, Law.Calls (fun _ => true) (read z) κ) {c : Φ.O ⊕ Move ρ W → Bool} {a b : Bool}
  (ha : ∀ o, c (.inl o) = a) (hb : ∀ y, c (.inr y) = b)
include few ha in
theorem here_calls {β D : Type} {p : X (signer ρ W) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c (here (D := D) read p) (a.toNat * κ * n) := by
  refine calls_via (k := a.toNat * κ) h fun z => ?_
  rw [Bool.toNat_true, mul_one]
  exact calls_via (k := a.toNat) (few z) fun o => calls_call _ (by rw [ha]; simp)
include few ha hb in
theorem explains_calls (y : Move ρ W) (s : Model.State ρ W) :
    Law.Calls c (explains read (.inr y) s) (a.toNat * (κ * perStep ρ W) + b.toNat) := by
  have le : 50 * ((setting ρ W).width + 1) ^ 2 + ((setting ρ W).width + 3) ≤ perStep ρ W := by
    unfold perStep work; nlinarith [Nat.zero_le (setting ρ W).width]
  refine calls_le (n := b.toNat) (calls_call _ (by rw [hb])) (fun r => calls_add
    (calls_ite (here_calls few ha (cost_whyFrom r.2 y s)) (calls_pure _)) fun _ => Law.calls_map.2 (here_calls few ha (cost_track y r.1 s))) ?_
  rw [← mul_add, add_comm, mul_assoc]
  gcongr
end
theorem explains_ora {c : Φ.O ⊕ Move ρ W → Bool} {a : Bool} (ha : ∀ o, c (.inl o) = a) (o : Φ.O) (s : Model.State ρ W) :
    Law.Calls c (explains read (.inl o) s) a.toNat := ⟨by rw [ha], fun _ => trivial⟩

variable (read) in
def layer (α : Type) : Layer (Model.Keys ρ W) (Replies Φ (Option Why)) α (Model.Keys ρ W) (Replies Φ ShownValues) α where
  σ := Model.State ρ W
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, opened vk)
  host y s := Cost.up (explains read y s)
  last f _ := pure f
theorem layer_run {α : Type} (A : Player Φ (Option Why) α) : (layer read α).run A = explain read A := funext fun vk => by
  rw [← aside_up (layer read α).ν (explain read A vk)]
  refine congrArg (aside _) ?_
  unfold explain Cost.up
  rw [Hop.via_map, Hop.via_serve]
  rfl
theorem layer_profile {α : Type} : (layer read α).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
variable (few : ∀ z, Law.Calls (fun _ => true) (read z) κ)
include few
theorem counts {m : Φ.O ⊕ Move ρ W → Bool} {a b : Bool} (ha : ∀ o, m (.inl o) = a) (hb : ∀ y, m (.inr y) = b) :
    (∀ y s, Sum.isLeft y → Law.Calls m (explains read y s) a.toNat) ∧
    ∀ y s, ¬ Sum.isLeft y → Law.Calls m (explains read y s) (a.toNat * (κ * perStep ρ W) + b.toNat) := by
  constructor <;> rintro (o | y) s u
  exacts [explains_ora ha o s, (nomatch u), (u rfl).elim, explains_calls few ha hb y s]
theorem costs_at {α : Type} (A : Player Φ (Option Why) α) (N) (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (explain read A) N ∧
    (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (explain read A i) (q + own W κ N)) ∧
    ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (own W κ N)).Bounds Sum.isLeft (explain read A) := by
  have left := counts few (m := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := counts few (m := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right
  refine ⟨fun vk => Law.calls_map.2 (Law.calls_mono (serve_calls right.1 right.2 _ _ 0 N (.inl rfl) (hN _)) (by omega)),
    fun q hq vk => Law.calls_map.2 (Law.calls_mono (serve_calls left.1 left.2 _ _ q N (.inr (hq _)) (hN _)) ?_), fun v hv => ?_⟩
  · unfold own Keygen.calls perStep; ring_nf; omega
  · have s : (layer read α).Steps Sum.isLeft (onBelow Sum.isLeft) (fun _ => True) (κ * perStep ρ W) :=
      ⟨fun _ => trivial, fun y k h _ => Law.spends_of_calls (up_calls (left.2 y k h)) le_rfl fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    have o := (Pass.owns _ _ _ _ _ _ _ _ (layer read α) Sum.isLeft (onBelow Sum.isLeft) A N hN).1 _ _ s
    rw [← layer_run, show own W κ N = κ * perStep ρ W * (N + 2) from (mul_assoc ..).symm]
    exact Pass.bounds_layer (L := layer read α) (opened fun _ => none) layer_profile o hv
theorem lifts_at : Law.Pointwise Sum.isLeft Sum.isLeft 1 (explains read) ∧ ∀ (F : QuantumAdversary Φ (Option Why)) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary Φ ShownValues := ⟨F.S, F.start, fun vk => Hosted.tree (explains read) (fun a _ => .ret a) (F.tree vk) (opened vk)⟩
    F'.shadow = explain read F.shadow ∧ F'.Meets (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 ∧
    (∀ N, Sends Sum.isLeft F.shadow N → ∀ i, (F'.tree i).Live Sum.isLeft F.start (h + own W κ N)) ∧
    ∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N →
      Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ F'.Caps Sum.isLeft 1 q d (h + own W κ N) ∧
      ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
        F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + own W κ N) := by
  have one : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Replies Φ ShownValues z → Replies Φ (Option Why) y,
      Sum.isLeft z ∧ explains read y s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s u
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases u]
  have left := counts few (m := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := counts few (m := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right
  refine ⟨pointwise_one _ one, fun F q d n c => ?_⟩
  have plain f s (u : Law.Plain Sum.isLeft f 1) := plain_kept (γ := F.S.V) (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 u
  have le (N) : 1 * n + κ * perStep ρ W * N ≤ n + own W κ N := by
    show _ ≤ n + κ * (perStep ρ W * (N + 2))
    ring_nf; omega
  let t (vk : Model.Keys ρ W) := Lifting.under (S := F.S) (explains read) id (F.tree vk) (opened vk)
  have calls (N) (hN : Sends Sum.isLeft (fun i => (F.tree i).skel) N) (i) : Law.Calls Sum.isLeft (t i).skel (n + own W κ N) :=
    Law.calls_mono (under_skel _ _ left.1 left.2 (fun f s u => (plain f s u).1) _ _ q d n N (c.2 _) (hN _)) (le N)
  have bare (i) : (t i).Caps (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 := under_bare _ _ plain _ _ _ _ _ (c.2 _)
  refine ⟨funext fun i => tree_shadow .., ⟨c.1, bare⟩, fun N hN i => ?_, fun N hN => ⟨fun i => ?_,
    ⟨c.1, fun i => caps_of_skel (bare i) (calls N hN i)⟩, fun enc enc' code u => ⟨u.1, fun i => caps_of_skel (m := 0)
      (o := fun _ => false) (under_bare _ id (fun f s k => ?_) _ _ _ _ _ (u.2 _)) (calls N hN i)⟩⟩⟩
  · exact (under_live _ id left.1 left.2 (fun f s u => (plain f s u).1) _ _ q d n N _ (c.2 _) (hN _)).mono (le N)
  · exact Law.calls_mono (under_skel _ id right.1 right.2 (fun f s u => (plain f s u).1) _ _ q d n N (c.2 _) (hN _)) (by omega)
  · obtain ⟨z | y, k, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
    · cases k
omit few
theorem costs : Costs := fun _ _ => reads_few.imp fun _ _ _ few => costs_at few
theorem lifts : Lifts := fun _ _ => reads_few.imp fun _ _ _ few => lifts_at few
end Rime.Reasons
