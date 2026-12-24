import LargeTables.Proof.Engine.Tests.KeptProof
import LargeTables.Proof.Engine.Marked

/-! Tests of a live run lie behind it, the first forged sum is a marked peek, and tests number at most the steps. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting Peeks
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {τ τ' : Log G} {η : ℝ}

structure Waits (z : Pub G) (τ : Log G) : Prop where
  test : ∀ j q S e b, ⟨.test j q S e, b⟩ ∈ τ → Due q.L j e ∧ ∀ n p, z.runs j n = some (p, .live) → q.L.rid = p.L.rid → q.L.taken < p.L.taken
  send : ∀ j q S m, ⟨.send j q S, m⟩ ∈ τ → q.L.taken ≠ q.L.levels + 4
theorem waits_put (F : Facts C X s τ) (W : Waits s τ) {i n p p' a e} {b : Prop} {t : Log G} (r : s.runs i n = some (p, .live)) (due : Due p.L i e)
    (e₂ : s'.runs = put s.runs i n (some (p', a))) (ha : a = .live → p'.L.rid = p.L.rid ∧ p.L.taken < p'.L.taken)
    (ht : ∀ x ∈ t, (∀ j q S e, x.1 ≠ .test j q S e) ∧ ∀ j q S, x.1 = .send j q S → q.L.taken ≠ q.L.levels + 4) (o : Log G)
    (ho : o = [] ∨ o = [⟨.test i p (s.snap p) e, b⟩]) : Waits s' (τ ++ o ++ t) := by
  have live {j q} (h : ∀ n p, s.runs j n = some (p, .live) → q.L.rid = p.L.rid → q.L.taken < p.L.taken) :
      ∀ m p₁, s'.runs j m = some (p₁, .live) → (q : Past G).L.rid = p₁.L.rid → q.L.taken < p₁.L.taken := fun m p₁ h₁ c => by
    rw [e₂] at h₁
    rcases put_cases s.runs i n (some (p', a)) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩ <;> rw [x] at h₁
    · cases h₁; exact (h _ _ r (c.trans (ha rfl).1)).trans (ha rfl).2
    · exact h _ _ h₁ c
  refine ⟨fun j q S e' b' he => ?_, fun j q S m he => ?_⟩ <;> simp only [List.mem_append] at he <;> rcases he with (he | he) | he
  · exact ⟨(W.test _ _ _ _ _ he).1, live (W.test _ _ _ _ _ he).2⟩
  · rcases ho with rfl | rfl
    · simp at he
    obtain ⟨⟩ := List.mem_singleton.1 he
    refine ⟨due, fun m p₁ h₁ c => ?_⟩
    rw [e₂] at h₁
    rcases put_cases s.runs i n (some (p', a)) i m with ⟨-, rfl, x⟩ | ⟨ne, x⟩ <;> rw [x] at h₁
    · cases h₁; exact (ha rfl).2
    · have h1 := (F.runs _ _ _ _ r).named.1; have h2 := (F.runs _ _ _ _ h₁).named.1
      rw [← c, h1] at h2
      exact absurd ⟨rfl, (Option.some.inj h2).symm⟩ ne
  · exact absurd rfl ((ht _ he).1 j q S e')
  · exact W.send _ _ _ _ he
  · rcases ho with rfl | rfl <;> simp at he
  · exact (ht _ he).2 j q S rfl
theorem waits_step {c o} (w : Reach C C' X s τ) (F : Facts C X s τ) (F' : Facts C X s' τ') (W : Waits s τ) (st : Step C C' X s τ c o s' τ') :
    Waits s' τ' := by
  cases st with
  | start i x priv y rid m p s₁ _ salt _ _ ep e =>
    have fresh := unused w i _ (.inr ⟨rfl, by simp [salt]⟩)
    refine ⟨fun j q S e' b he => ?_, fun j q S m' he => ?_⟩ <;> replace he := List.mem_append.1 he <;> rcases he with he | he
    · refine ⟨(W.test _ _ _ _ _ he).1, fun n p₁ h₁ c => ?_⟩
      rcases put_cases s.runs i (s.salts.count i) (some (p, .live)) j n with ⟨hj, hn, -⟩ | ⟨-, x⟩
      · subst hj hn
        obtain ⟨own, B, -⟩ := F.peeks ⟨.test j q S e', b⟩ he j q S rfl
        obtain ⟨p', hp', -⟩ := B _ q own
        obtain ⟨n, a, h1, h2, -, h3⟩ := past_ok F hp'
        have ne : n ≠ s.salts.count j := fun x => by simp [x, fresh] at h2
        have a₁ := (F'.runs _ n p' a (by subst e; exact (put_ne _ _ fun x => ne x.2).trans h2)).named.1
        have a₂ := (F'.runs _ _ _ _ h₁).named.1
        rw [h3, c, a₂] at a₁
        exact absurd (Option.some.inj a₁).symm ne
      · exact (W.test _ _ _ _ _ he).2 n p₁ (by subst e; exact x.symm.trans h₁) c
    · simp at he
    · exact W.send _ _ _ _ he
    · obtain ⟨⟩ := List.mem_singleton.1 he
      rw [ep]; simp [Pub.born]
  | undue i n e p r =>
    refine ⟨fun j q S e' b he => ⟨(W.test _ _ _ _ _ he).1, fun m p₁ h₁ => ?_⟩, W.send⟩
    rcases put_cases s.runs i n (some (p, .stopped)) j m with ⟨-, -, x⟩ | ⟨-, x⟩
    · cases x.symm.trans h₁
    · exact (W.test _ _ _ _ _ he).2 m p₁ (x.symm.trans h₁)
  | failed i n e p b r due => simpa using waits_put (s' := s.set i n p .stopped) (t := []) F W r due rfl nofun (by simp) _ (.inr rfl)
  | stopped i n e p b s₁ r due _ k =>
    simpa using waits_put (s' := s₁.set i n p .stopped) (t := []) F W r due (a := .stopped) (p' := p) (by rw [k.frame]; rfl) nofun (by simp) _ (.inr rfl)
  | sent i n e p b L s₁ m s₂ r due _ k ne e₂ =>
    refine waits_put (a := .live) (p' := p.next L) F W r due (by rw [e₂, k.frame]; rfl) (fun _ => ⟨k.next.2.1, k.next.2.2.2.2.ge⟩) (fun x hx => ?_) _ (.inr rfl)
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨nofun, fun _ _ _ h => by cases h; exact ne⟩
  | first i n e p b L s₁ s₂ m o' r due _ k _ e₂ =>
    rw [List.append_assoc]
    refine waits_put (a := .passed) (p' := p.next L) F W r due (by rw [e₂, k.frame]; rfl) nofun (fun x hx => ?_) _ (.inr rfl)
    rcases List.mem_append.1 hx with hx | hx <;> obtain rfl := List.mem_singleton.1 hx <;> exact ⟨nofun, nofun⟩
  | later i n e p b L s₁ s₂ o' r due _ k _ e₂ =>
    refine waits_put (a := .passed) (p' := p.next L) F W r due (by rw [e₂, k.frame]; rfl) nofun (fun x hx => ?_) _ (.inr rfl)
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨nofun, nofun⟩
  | _ => exact ⟨W.test, W.send⟩
theorem waits (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X s τ) (good : ¬ s.clash) : Waits s τ := by
  induction reach with
  | start => exact ⟨by simp, by simp⟩
  | step c w path ih =>
    have st := step_of_path path
    have g₀ := fun x => good (st.grows.clash x)
    exact waits_step w (hF G C C' X η g _ _ w g₀) (hF G C C' X η g _ _ (.step c w path) good) (ih g₀) st

variable (C C' X) in
/-- A test in a good state holds on a sum with a MAC that was not sent. -/
def Forging (τ : Log G) : (q : Peek G) → q.Ans → Prop
  | .test j p S e, r => r ∧ ∃ z n, Reach C C' X z τ ∧ z.Good ∧ z.runs j n = some (p, .live) ∧ S = z.snap p ∧ Due p.L j e ∧ z.Forges C j p e
  | _, _ => False
theorem Hit.prefix {B : Log G → (q : Peek G) → q.Ans → Prop} (h : Hit B τ) (p : τ <+: τ') : Hit B τ' :=
  let ⟨a, e, b, x, y⟩ := h; let ⟨t, z⟩ := p; ⟨a, e, b ++ t, by simp [← z, x], y⟩
theorem forging (reach : Reach C C' X s τ) : s.forged ∧ ¬ s.clash ∧ ¬ s.early → Hit (Forging C C' X) τ := by
  refine Reach.steps (I := fun s τ => s.forged ∧ ¬ s.clash ∧ ¬ s.early → Hit (Forging C C' X) τ) (fun h => h.1.elim)
    (fun s τ c r s' τ' w ih st h => ?_) reach
  have nc : ¬ s.clash := fun x => h.2.1 (st.grows.clash x)
  have ne : ¬ s.early := fun x => h.2.2 (st.grows.early x)
  by_cases old : s.forged
  · exact Hit.prefix (ih ⟨old, nc, ne⟩) st.prefix
  have hit {i n e p} {b : Prop} (t : Log G) (r : s.runs i n = some (p, .live)) (due : Due p.L i e) (hb : b) (f : s.forged ∨ s.Forges C i p e) :
      Hit (Forging C C' X) (τ ++ [⟨.test i p (s.snap p) e, b⟩] ++ t) :=
    ⟨τ, ⟨.test i p (s.snap p) e, b⟩, t, by simp, hb, s, n, w, ⟨nc, ne, old⟩, r, rfl, due, f.resolve_left old⟩
  have f := h.1
  cases st with
  | start i x priv y rid m p s₁ _ _ _ _ _ e => subst e; exact absurd f old
  | stopped i n e p b s₁ r due hb k => rw [k.frame] at f; simpa using hit [] r due hb f
  | sent i n e p b L s₁ m s₂ r due hb k _ e₂ => rw [e₂, k.frame] at f; exact hit _ r due hb f
  | first i n e p b L s₁ s₂ m o r due hb k _ e₂ => rw [e₂, k.frame] at f; rw [List.append_assoc]; exact hit _ r due hb f
  | later i n e p b L s₁ s₂ o r due hb k _ e₂ => rw [e₂, k.frame] at f; exact hit _ r due hb f
  | _ => exact absurd f old

def isTest : Peek G → ℝ≥0∞ | .test .. => 1 | _ => 0
theorem tests_le {α : Type} (A : Prog G.Call (Call.Ans G) α) {n : ℕ} (hn : A.Calls (fun | .start .. | .reply .. => true | _ => false) n) (s : Pub G) (τ : Log G) :
    Ends (fun _ τ' => total (fun _ => isTest) τ' ≤ total (fun _ => isTest) τ + n) (A.serve (whole C C' X) s) τ := by
  induction A generalizing n s τ with
  | ret a => exact le_self_add
  | draw p k ih => exact fun b _ => ih b (hn b) s τ
  | ask c k ih =>
    refine ends_bind.2 (ends_iff.2 fun r τ' path => (ih r.1 (hn.2 r.1) r.2 τ').mono fun _ τ'' h => h.trans ?_)
    have le := hn.1
    rw [← Nat.add_sub_cancel' le, Nat.add_sub_cancel_left, Nat.cast_add, ← add_assoc]
    gcongr
    have st := step_of_path path
    generalize r.1 = r₁, r.2 = s' at st
    cases st <;> simp [total_snoc, isTest, ← List.append_assoc]

end LargeTables.Engine.Tests
