import MoulinMajority.Live.Proof.Commit
import MoulinMajority.Live.Proof.Keygen.Path
import MoulinMajority.Live.Proof.NoFinding.BeforeCommit
import MoulinMajority.Live.Proof.NoFinding.Commit
import MoulinMajority.Live.Proof.NoFinding.Join
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Live
set_option exponentiation.threshold 3000
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {D : Driver G} {z : St (later G g)} {s : FaithfulState G}

variable (D) in
def keyedI (i : Party G) : ℕ → FaithfulState G → Prog (Move G) Move.Reply (FaithfulState G × ℕ)
  | 0, s => pure ({ s with key := ⟨0, 0, D.committee + 1, 0, 0⟩ }, 0)
  | n + 1, s => (makingI D i {}).serve (served D) { s with phase := .early i, t := .keygen D.committee, views := none } >>= fun y =>
    match y.1.1.1 with
    | some key => pure ({ y.2 with key := key }, 0)
    | none => (fun r => (r.1, r.2 + y.1.1.2.toNat)) <$> keyedI i n y.2
theorem keyed_eq (i : Party G) (n : ℕ) : ∀ s, FaithfulState.keygenRuns D i n s = Prod.fst <$> keyedI D i n s := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro s
    have e : (fun | .inl x, s => (·, s) <$> call x | .inr x, s => s.answer D x.2 : (x : Move G ⊕ CoordRuns G × View G) → FaithfulState G →
        Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × FaithfulState G)) = served D := by funext x s; cases x <;> rfl
    rw [FaithfulState.keygenRuns, keyedI, _root_.map_bind, making_eq]
    erw [e, show (Prod.fst <$> makingI D i) {} = (fun p => (p.1.1, p.2)) <$> makingI D i {} from StateT.run_map _ _ _, serve_map', bind_map_left]
    congr 1; funext y
    dsimp only
    cases y.1.1.1
    · simp only [ih, Functor.map_map]
    · rfl
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {i : Party G} (hi : i ∈ G.members D.committee)
include hG hρ hi in
theorem making_path {s₀ : FaithfulState G} (hz : MoulinMajority.Reached g z) (ph : s₀.phase = .early i) (st : s₀.t = .keygen D.committee) (vs : s₀.views = none)
    (fit : Fits (.keygen D.committee) z) : GivesF g D (makingI D i) {} z s₀ fun y _ z' _ =>
      (z'.1.runs.length ≤ z.1.runs.length + #(G.members D.committee) ∧ cnt 0 z'.1 ≤ cnt 0 z.1 + 1) ∧ (z'.2.2 = true ∨ ((∀ key ∈ y.1, key.committee = D.committee) ∧
      (y.1 = none → y.2 = true ∨ ∃ no, z.1.committed.length ≤ no ∧ no < z'.1.committed.length ∧ Flawed g D.committee no z'.2.1))) := by
  have home := GivesF.of_map (making_eq (D := D) i ▸ making_rule (m := {}) earlyRule keyDoor keyAlike hG hρ hi hz ph st vs)
  have ik : i ∈ (Task.keygen D.committee : Task G).signers := hi
  refine (home.and (GivesF.bind (Q := fun y _ z' _ => (z'.1.runs.length ≤ z.1.runs.length + #(G.members D.committee) ∧ cnt 0 z'.1 ≤ cnt 0 z.1 + 1) ∧
    (z'.2.2 = true ∨ (y.1 = none → y.2 = true ∨ ∃ no, z.1.committed.length ≤ no ∧ no < z'.1.committed.length ∧ Flawed g D.committee no z'.2.1)))
    (((earlyRule G g D _ _ i {} z s₀ hG hρ ⟨fit.1, rfl⟩ ik hz ph st vs).and (early_counts hG hρ _ i)).both
      (I := fun z' => MoulinMajority.Reached g z' ∧ z.1.committed.length ≤ z'.1.committed.length) (fun x z' h r hr => ⟨reached_steady x z' h.1 r hr,
        h.2.trans (grows_step hG hρ (glob hG hρ h.1).sane hr).passed.length_le⟩) ⟨hz, le_rfl⟩ fun y m₁ z₁ s₁ h₁ ⟨h, c, op⟩ => ?_))).mono
    fun y _ z' _ ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁.elim .inl fun h₁ => h₃.imp_right fun h₃ => ⟨fun key e => (h₁ key e).1, h₃⟩⟩
  have cn : z₁.1.runs.length ≤ z.1.runs.length + #(G.members D.committee) ∧ cnt 0 z₁.1 ≤ cnt 0 z.1 + 1 := ⟨op.1, op.2.2.1 0⟩
  rcases y with y | ⟨κ, h', c'⟩
  · exact ⟨cn, .inr fun _ => .inl (decide_eq_true (op.2.2.2.2.2 fit (empty_subset _)))⟩
  refine GivesF.map (((tail_rule hG hρ hi h₁.1 ph st h.1 h.2.1 h.2.2).and (tail_soft hG hρ i h' c' m₁ z₁ s₁)).mono
    fun y _ z' _ ⟨h₂, _, same⟩ => ⟨by rw [same.len, same.cnt]; exact cn, h₂.imp_right fun h₂ e => .inr ?_⟩)
  obtain ⟨no, h₃, h₄⟩ := h₂.resolve_left fun n => n e
  exact ⟨no, h₁.2.trans h₃, h₄⟩
include hG hρ hi in
theorem keyed_path {B : ℕ} (room : Room G D.committee D.runs B) (n : ℕ) : ∀ {z : St (later G g)} {s} (k : ℕ) (N : Finset ℕ), k + n = D.runs → MoulinMajority.Reached g z →
    z.1.runs.length ≤ k * #(G.members D.committee) → cnt 0 z.1 ≤ k → (∀ no ∈ N, no < z.1.committed.length ∧ Flawed g D.committee no z.2.1) →
    ∀ r ∈ (lawWith (step Task.plan (strict G g)) (keyedI D i n s) z).support, r.2.2.2 = true ∨ r.1.1.key.committee = D.committee ∨
      ∃ N' : Finset ℕ, #N + n ≤ #N' + r.1.2 ∧ ∀ no ∈ N', Flawed g D.committee no r.2.2.1 := by
  induction n with
  | zero => intro z s k N _ _ _ _ h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .inr (.inr ⟨N, le_rfl, fun no e => (h no e).2⟩)
  | succ n ih =>
    intro z s k N hk hz h1 h2 hN r hr
    rw [keyedI] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have ok : (Task.keygen D.committee : Task G).Ok :=
      ⟨Subset.refl _, ⟨i, hi⟩, ((hG.2 D.committee).2.2.resolve_left (Nonempty.ne_empty ⟨i, hi⟩)).2.1, trivial⟩
    have fit : Fits (.keygen D.committee) z := ⟨ok, by
      have := room.runCap
      change _ + #(G.members D.committee) ≤ _
      nlinarith [Nat.zero_le (B * #(G.members D.committee)), Nat.zero_le (n * #(G.members D.committee))],
      by have := room.keyCap; change cnt 0 z.1 < G.maxKeys; omega, fun _ _ => rfl⟩
    obtain ⟨⟨c1, c2⟩, h⟩ := WpF.sound (fun _ _ => rfl) (fun _ _ _ => rfl)
      ((making_path (s₀ := { s with phase := .early i, t := .keygen D.committee, views := none }) hG hρ hi hz rfl rfl rfl fit).both
        (I := fun z' => MoulinMajority.Reached g z' ∧ z.1.committed.length ≤ z'.1.committed.length ∧ ∀ no ∈ N, Flawed g D.committee no z'.2.1)
        (fun x z' h r hr => ⟨reached_steady x z' h.1 r hr, h.2.1.trans (grows_step hG hρ (glob hG hρ h.1).sane hr).passed.length_le,
          fun no e => flawed_steady _ no x z' (h.2.2 no e) r hr⟩) ⟨hz, le_rfl, fun no e => (hN no e).2⟩
        (Q' := fun y m z' s' => (_ ∧ _) ∧ _) fun _ _ _ _ kept h => ⟨⟨h.1, kept⟩, h.2⟩) nofun y hy
    rcases h with lost | ⟨home, h⟩
    · exact .inl (lost_law _ lost r hr)
    rcases e : y.1.1.1.1 with _ | key <;> rw [e] at hr
    swap
    · cases (PMF.mem_support_pure_iff ..).1 hr
      exact .inr (.inl (home key e))
    rw [lawWith_map] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have l1 : y.2.1.runs.length ≤ (k + 1) * #(G.members D.committee) := by rw [Nat.succ_mul]; omega
    have old (no) (e : no ∈ N) : no < y.2.1.committed.length ∧ Flawed g D.committee no y.2.2.1 := ⟨(hN no e).1.trans_le c2.2.1, c2.2.2 no e⟩
    rcases h e with b | ⟨no, lo, hi', mk⟩
    · refine (ih (k + 1) N (by omega) c2.1 l1 (by omega) old r' hr').imp_right (Or.imp_right fun ⟨N', h1, h2⟩ => ⟨N', ?_, h2⟩)
      simp only [b, Bool.toNat_true]; omega
    · have new : no ∉ N := fun e => absurd (hN no e).1 (by omega)
      refine (ih (k + 1) (insert no N) (by omega) c2.1 l1 (by omega) (fun x hx => (mem_insert.1 hx).elim (· ▸ ⟨hi', mk⟩) (old x)) r' hr').imp_right
        (Or.imp_right fun ⟨N', h1, h2⟩ => ⟨N', ?_, h2⟩)
      rw [card_insert_of_notMem new] at h1
      dsimp only; omega

section
variable {Q σ β γ : Type} {R : Q → Type} (H : (x : Q) → σ → PMF (R x × σ))
theorem val_bind' (F : γ → σ → ℝ≥0∞) (p : Prog Q R β) (f : β → Prog Q R γ) (t : σ) :
    Hop.val H F (p >>= f) t = avg (lawWith H p t) fun r => Hop.val H F (f r.1) r.2 := by
  unfold Hop.val; erw [lawWith_bind]; exact avg_bind ..
theorem val_map' (F : γ → σ → ℝ≥0∞) (f : β → γ) (p : Prog Q R β) (t : σ) : Hop.val H F (f <$> p) t = Hop.val H (fun a => F (f a)) p t := by
  unfold Hop.val; rw [lawWith_map, Tool.Hyb.avg_map]
theorem avg_mul_left (p : PMF β) (c : ℝ≥0∞) (F : β → ℝ≥0∞) : avg p (fun a => c * F a) = c * avg p F := by
  unfold avg; simp only [mul_left_comm _ c, ENNReal.tsum_mul_left]
end
include hG hi in
theorem early_weight {ε : ℝ≥0∞} (h : EarlyEnds ε) {u : ℕ} (hu : 1 ≤ u) (n : ℕ) : ∀ {z : St (later G g)} {s}, MoulinMajority.Reached g z →
    Hop.val (step Task.plan (strict G g)) (fun r _ => (u : ℝ≥0∞) ^ r.2) (keyedI D i n s) z ≤ (1 + (u - 1 : ℕ) * ε) ^ n := by
  induction n with
  | zero => intro z s _; exact (avg_pure _ _).trans_le (by simp)
  | succ n ih =>
    intro z s hz
    set c : ℝ≥0∞ := 1 + (u - 1 : ℕ) * ε
    have one : 1 ≤ c ^ n := one_le_pow₀ le_self_add
    rw [keyedI, val_bind']
    refine le_trans (avg_le_avg (F' := fun r => (u : ℝ≥0∞) ^ r.1.1.1.2.toNat * c ^ n) fun r hr => ?_) ?_
    · have hz' := reached_law _ hz r hr
      rcases r.1.1.1.1 with _ | key
      · dsimp only
        rw [val_map']
        simp only [pow_add, mul_comm _ ((u : ℝ≥0∞) ^ r.1.1.1.2.toNat)]
        exact (le_of_eq (avg_mul_left ..)).trans (mul_le_mul_right (ih hz') _)
      · exact (le_of_eq (avg_pure _ _)).trans (by simpa using one_le_mul (one_le_pow₀ (by exact_mod_cast hu)) one)
    change Hop.val _ (fun (y : ((Option KeyInfo × Bool) × CoordRuns G) × FaithfulState G) _ => (u : ℝ≥0∞) ^ y.1.1.2.toNat * c ^ n)
      (Prog.serve _ (Prog.bind _ _) _) _ ≤ _
    erw [Find.serve_bind', val_bind']
    refine le_trans (avg_le_avg (F' := fun r => c ^ n * (1 + (u - 1 : ℕ) * if r.1.1.1.isLeft ∧ r.1.1.2.missed ⊆ G.corrupt then 1 else 0))
      fun r _ => ?_) ?_
    · rcases r with ⟨⟨⟨y | y, m⟩, s'⟩, z'⟩
      · refine (le_of_eq (avg_pure _ _)).trans (le_of_eq ?_)
        by_cases e : m.missed ⊆ G.corrupt <;> simp [e, mul_comm]
        rw [add_tsub_cancel_of_le (by exact_mod_cast hu)]
      · change Hop.val _ _ (Prog.serve _ ((fun p => ((p.1, false), p.2)) <$> makingTail D i y.2.1 y.2.2 m) _) _ ≤ _
        rw [serve_map', val_map']
        refine (avg_le_of _ _ (c ^ n) fun _ _ => by simp).trans (by simp)
    · rw [avg_mul_left, pow_succ c n]
      refine mul_le_mul_right ?_ _
      rw [Tool.Hyb.avg_add, Tool.Hyb.avg_const, avg_mul_left]
      exact add_le_add le_rfl (mul_le_mul_right (h G g D i z _ hG hi hz rfl rfl rfl) _)
end MoulinMajority.Live
