import MoulinMajority.Proof.Blame.EarlyEnd
import MoulinMajority.Proof.Packed.FindPlan
import MoulinMajority.Witness.PackedCoordinator.ShowNine
import MoulinMajority.Witness.PackedCoordinator.Starts
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

section Moved
variable (t : Task G) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (i : Party G) (n : ℕ) (Δ : Vals)
def saidM (e : ℕ) (j : Party G) : Message G :=
  if e = n ∧ j = i then { said t γ o e j with covered := (said t γ o e j).covered + Δ } else said t γ o e j
def pastM : RoundLog G := { rounds := [1, 2, 3].map fun e => (saidM t γ o i n Δ e, { broadcast := γ e }) }
def dueM (e : ℕ) (b : Bool) (j : Party G) : Vals := (pastM t γ o i n Δ).gives t e (saidM t γ o i n Δ e) b j
structure MovedUpTo (N : ℕ) : Prop where
  keys : ∀ a ∈ t.parties, ∀ b ∈ t.parties, a ≠ b → (o a).streams b = ((o b).streams a).swap
  handed : ∀ e, 2 ≤ e → e ≤ N → ∀ b, ∀ j ∈ holders t b, ∀ x < gives t b e,
    ((o j).received b j (place t b e + x)).1 = (dueM t γ o i n Δ e b j x).1
  handedQ : ∀ j ∈ holders t true, ∀ x < (count t true).2, ((o j).received true j x).2 = (dueM t γ o i n Δ 2 true j x).2
  sums : ∀ e, 2 ≤ e → e ≤ N → (γ e).sum = ∑ j ∈ t.parties, (saidM t γ o i n Δ e j).sum ∧
    ∀ j ∈ t.parties, (γ e).list j = (saidM t γ o i n Δ e j).entry j
  audited : 3 ≤ N → Test t γ 3
  clear : 11 ≤ N → ∀ x < t.slots * openedIn t 11, ((γ 11).word x).1 = ((pastM t γ o i n Δ).clear t (saidM t γ o i n Δ 11) x).1
end Moved

def EndNames : Prop := ∀ (G : Setup) (t : Task G) (g : Oracles) (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (h : RoundLog G)
  (c : Party G → ℕ) (m m₀ : CoordRuns G) (w : World G) (s : State G) (i₀ : Party G), G.Ok → t.Batch → t.slots ≠ 0 → w.Sane Task.plan →
  Tied t h c m₀ w → 3 ≤ h.rounds.length → h.rounds.length ≤ 17 → G.corrupt = {i₀} → i₀ ∈ t.parties →
  (A (e + 1)).mute = ∅ → (A (e + 1)).said i₀ = .disclosed (h.streams i₀) (h.dither i₀) →
  (∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ w.runs[c j]?, (w.own a).streams i₀ = (h.streams i₀ j).swap) →
  h.differs t (fun _ => h.shown t (fun _ => .disclosed (h.streams i₀) (h.dither i₀)) i₀) i₀ + 1 < h.rounds.length →
  ∃ m' w', More.Goes g (More.listed xs A) (h.discloseAndReplay t c) m ((e + 1 : ℕ), (w, s)) { blamed := [i₀] } m'
    ((e + 2 : ℕ), (w', s)) ∧ ∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ w.runs[c j]?, w'.runs[c j]? = some { a with wait := none }

def hubProg : Coordinator G (KeyInfo × Selector G × List (List (Party G) × Finding G)) := do
  let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {})
def ReachEnd : Prop := ∃ (xs : List (Move nine8)) (A : ℕ → CorruptReply nine8) (g : Oracles) (key : KeyInfo) (e : ℕ) (h : RoundLog nine8)
  (c : Party nine8 → ℕ) (m m₀ : CoordRuns nine8) (w : World nine8) (s : State nine8),
  (∀ x, g x ∈ (Ora.law x).support) ∧ (∀ n i j, (A n).said i ≠ .complaint j) ∧ (∀ x ∈ xs, StartsBatch x = false) ∧
  (∃ j, (j, key) ∈ s.reports) ∧
  (tn key).Ok ∧ w.Sane Task.plan ∧ Tied (tn key) h c m₀ w ∧ h.rounds.length = 17 ∧ (A (e + 1)).mute = ∅ ∧
  (A (e + 1)).said s8 = .disclosed (h.streams s8) (h.dither s8) ∧
  (∀ j ∈ (tn key).parties \ nine8.corrupt, ∀ a ∈ w.runs[c j]?, (w.own a).streams s8 = (h.streams s8 j).swap) ∧
  h.differs (tn key) (fun _ => h.shown (tn key) (fun _ => .disclosed (h.streams s8) (h.dither s8)) s8) s8 + 1 < h.rounds.length ∧
  ∀ F m' w', F.misfit = none →
    More.Goes g (More.listed xs A) (h.discloseAndReplay (tn key) c) m ((e + 1 : ℕ), (w, s)) F m' ((e + 2 : ℕ), (w', s)) →
    ∃ p, More.Goes g (More.listed xs A) (hubProg (G := nine8)) {} ((0 : ℕ), GameState.init) (key, p, [(S9, F)]) m'
      ((e + 2 : ℕ), (w', s))

theorem spends_moves {α : Type} {P : α → Prop} {f : Unit → Prog (Move G) Move.Reply α}
    (hf : Law.Spends (fun _ => false) (f ()) 0 fun y _ => P y) :
    ∀ xs : List (Move G), Law.Spends (fun _ => false) (moves xs >>= f) 0 fun y _ => P y
  | [] => hf
  | x :: xs => by
    show (false : Bool).toNat ≤ 0 ∧ ∀ r, Law.Spends (fun _ => false) (moves xs >>= f) (0 - (false : Bool).toNat) _
    exact ⟨le_rfl, fun _ => spends_moves hf xs⟩

theorem mild_listed {xs : List (Move G)} {A : ℕ → CorruptReply G} (h : ∀ n i j, (A n).said i ≠ .complaint j) :
    Mild (More.listed xs A) := by
  intro x s
  simp only [More.listed]
  split
  · exact spends_moves (f := fun _ => pure (A 0, 1)) (P := fun y : CorruptReply G × ℕ => ∀ i j, y.1.said i ≠ .complaint j)
      (fun i j => h 0 i j) xs
  · exact fun i j => h s i j

theorem replayed_of (hE : EndNames) (hR : ReachEnd) : Replayed := by
  obtain ⟨xs, A, g, key, e, h, c, m, m₀, w, s, hg, hmild, hxs, hrep, hok, hsane, tied, hlen, hmute, hsaid, hkeys, hdiff, hcomp⟩ := hR
  have hold : (tn key).parties = univ := S9_all
  have hC8 : s8 ∈ (tn key).parties := by rw [hold]; exact mem_univ _
  obtain ⟨m', w', hgo, hruns⟩ := hE nine8 (tn key) g xs A e h c m m₀ w s s8 nine8_ok ⟨hok, _, _, _, rfl⟩ (by show (2 : ℕ) ≠ 0; decide) hsane
    tied (by omega) (by omega) nine8_C hC8 hmute hsaid hkeys hdiff
  obtain ⟨p, hU⟩ := hcomp _ m' w' rfl hgo
  have hW : Walk g (((More.listed xs A).withCoordinator 1 ()).serve (host (μR (G := nine8))) GameState.init)
      ((key, p, [(S9, { blamed := [s8] })], m'.missed), (w', s)) := by
    have ha := walk_nest (More.listed xs A) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Moulin.Base.Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  refine ⟨nine8, More.listed xs A, 1, g, (key, p, [(S9, { blamed := [s8] })], m'.missed), (w', s), nine8_nine, mild_listed hmild, noStarts_listed hxs, ⟨hg, hW, hrep⟩, (S9, { blamed := [s8] }),
    rfl, by simp, rfl, rfl, rfl, fun i hi => ?_, 4, fun j hj hjC => ?_⟩
  · rw [List.mem_singleton] at hi; subst hi; exact s8_helps
  · have hjo : j ∈ (tn key).parties \ nine8.corrupt := mem_sdiff.2 ⟨by rw [hold]; exact mem_univ _, hjC⟩
    obtain ⟨-, a, ha, hs, hd, -, hl, -⟩ := tied.runs j hjo
    obtain ⟨a', ha', hw'⟩ := hruns j hjo
    cases ha.symm.trans ha'
    refine ⟨_, List.mem_of_getElem? hw', hs, ?_, ?_, rfl⟩
    · rw [hd]; show Task.batch S9.toFinset key ⟨4, 2, 7⟩ = Task.batch univ key ⟨4, 2, 7⟩; rw [S9_all]
    · have := congrArg List.length hl
      simpa [hlen] using this
end MoulinMajority.Packed.CoordinatorWitness.Show
