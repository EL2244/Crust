import RobustTools.Proof.BatchAcrossMarkInner
/-! Which calls the programs of the middle world make. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open ToIdeal Count
variable {X : G.Profile} {M : G.Program → G.Matching} {y₀ : G.Entry} {o : Ext G → Bool} {rid : G.Dg}

section Tools
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_via_zero {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o 0) (p : Prog Q R α) :
    (p.via g).Calls o 0 := by
  induction p using Prog.induction_do with
  | hp a => trivial
  | hs l μ k ih => rw [via_bind]; exact Prog.Calls.sample_bind ih
  | hc x k ih => rw [via_bind, via_call]; exact calls_then (hg x) ih
theorem calls_leaves {o : Q → Bool} {E : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hl : Common.Leaves E p) (hp : p.Calls o 0)
    (hf : ∀ a, E a → (f a).Calls o 0) : (p >>= f).Calls o 0 := by
  induction p with
  | ret a => exact hf a hl
  | draw l k ih => exact fun b => ih b (hl b) (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => by rw [Nat.zero_sub]; exact ih r (hl r) (by simpa using hp.2 r)⟩
theorem inv_of_calls {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} {I : σ → Prop}
    (hh : ∀ x, o x = false → ∀ s, I s → ∀ r ∈ (h x s).support, I r.2) {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} (hs : I s) :
    ∀ r ∈ (lawWith h p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih w.1 (by simpa using hp.2 w.1) (hh x (by simpa using hp.1) s hs w hw) r hr
end Tools

/-- The test marks no call that a run on the name makes before Verdict. -/
structure Mild (o : Ext G → Bool) (rid : G.Dg) : Prop where
  adv : ∀ c, (∀ i n x, c ≠ .judge i n (some x)) → o (.inl (.inr c)) = false
  reveal : ∀ S v z ask, o (.inr (.reveal rid S v z ask)) = false
  world : ∀ test, o (.inr (.world rid test)) = false
  give : ∀ i n y, o (.inl (.inl (.give i n y))) = false

namespace Mild
variable (k : Mild o rid)
include k
theorem one {c : G.Adv} (h : ∀ i n x, c ≠ .judge i n (some x)) : (SeedEngine.Proof.Game.adv c).Calls o 0 :=
  Prog.Calls.call_zero (k.adv c h) _
theorem shows (S v z ask) : (help (.reveal rid S v z ask)).Calls o 0 := Prog.Calls.call_zero (k.reveal ..) _

theorem spoils (N : G.Matching) (P : G.Program) (t : G.Table) (T : G.Track) : (spoils₀ N P t rid T).Calls o 0 := by
  unfold spoils₀
  split
  · refine calls_then (k.one (fun _ _ _ h => by cases h)) fun a => ?_
    rcases a with _ | ⟨rest, car, priv⟩
    · trivial
    · dsimp only
      split
      · exact (Prog.Calls.call_zero (k.world _) _).map
      · trivial
  · trivial

theorem follows (P : G.Program) {v : G.View} (hv : v.rid = rid) (T : G.Track) : (follows₀ P v T).Calls o 0 := by
  subst hv
  unfold follows₀
  dsimp only
  split
  · refine calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => calls_then (k.shows ..) fun _ => calls_then (by trivial) fun _ => ?_
    split
    · exact calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => trivial
    · trivial
  · refine calls_then (by trivial) fun _ => ?_
    split
    · exact calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => trivial
    · trivial

theorem fails (s : G.Sim) (i : G.H) (n : ℕ) : (plain (Setting.fails s i n)).Calls o 0 := by
  unfold Setting.fails
  rw [plain_map, plain_call]
  exact (k.one (fun _ _ _ h => by cases h)).map

theorem sends (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) {L : G.Copy} (hv : L.view.rid = rid) (T : G.Track) :
    (sends₀ X N s j n L T).Calls o 0 := by
  subst hv
  unfold sends₀
  split
  · refine calls_then ?_ fun _ => trivial
    unfold sendsRound₀
    exact calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => calls_then (k.shows ..) fun _ =>
      Prog.Calls.sample_bind fun _ => calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => calls_then ((calls_grow (k := 0) (fun _ => k.one (fun _ _ _ h => by cases h)) _ _
        (fun _ _ => Prog.Calls.ite (Prog.Calls.pure _ _) (k.shows ..).map) _).mono (by simp)) fun _ => trivial
  · next h =>
    unfold Setting.sends
    dsimp only
    split
    · next h₁ =>
      split
      · next h₂ => exact absurd ⟨h₁, h₂⟩ h
      · trivial
    · simp only [plain_bind, plain_call, plain_sample, plain_pure]
      exact calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => Prog.Calls.sample_bind fun _ => trivial

theorem join {s : G.Sim} {i : G.H} {n : ℕ} {c : G.Copy} (hc : s.runs i n = .joining c) (hv : c.view.rid = rid) (y f) :
    (front₀ X M (.join i n y f) s).Calls o 0 := by
  refine calls_then (Prog.Calls.call_zero (k.give ..) _) fun _ => ?_
  simp only [simulator₀, hc]
  split
  · split
    · exact calls_then (k.one (fun _ _ _ h => by cases h)) fun _ => k.sends _ _ _ _ hv _
    · exact (k.fails ..).map
  · trivial
end Mild

theorem advance_rid {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (j : G.H) (v : G.View)
    (sent : G.Msg) (e : G.Str) : Common.Leaves (fun o => ∀ v', o = some v' → v'.rid = v.rid) (advance ask X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact Ends.pure nofun
  · split
    · exact Ends.pure nofun
    · refine Ends.seq _ fun a => ?_
      repeat' split
      all_goals
        refine Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure ?_
        split
        · nofun
        · rintro _ ⟨⟩; rfl

theorem Mild.takes (k : Mild o rid) (s : G.Sim) (i : G.H) (n : ℕ) {c : G.Copy} (hv : c.view.rid = rid) (e : G.Str) :
    (takes₀ X M s i n c e).Calls o 0 := by
  unfold takes₀
  dsimp only
  split
  · split
    · refine calls_leaves (advance_rid _ _ _ _ _ _) (by rw [advance_via]; exact calls_via_zero (fun _ => k.one (fun _ _ _ h => by cases h)) _) fun a ha => ?_
      rcases a with _ | v
      · trivial
      · have e : v.rid = rid := (ha v rfl).trans hv
        dsimp only
        split
        · exact calls_then (calls_then (k.follows _ e _) fun _ => Mild.spoils (rid := v.rid) (e ▸ k) ..) fun _ =>
             k.sends (L := { c with view := v }) _ _ _ _ e _
        · exact calls_then trivial fun _ => k.sends (L := { c with view := v }) _ _ _ _ e _
    · trivial
  · trivial

end RobustTools.Proof.Batch
