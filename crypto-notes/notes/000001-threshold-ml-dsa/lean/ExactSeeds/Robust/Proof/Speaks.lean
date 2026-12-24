import ExactSeeds.Robust.Proof.SpeaksLaw
import ExactSeeds.Robust.Proof.SpeaksLook
import ExactSeeds.Robust.Proof.SpeaksTied
import ExactSeeds.Robust.Proof.SpeaksCommit
import ExactSeeds.Robust.Proof.SpeaksTable
/-! The act of sending. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup

namespace Setup
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {y : X.Party} {L : X.BoxLog} {T : X.Tb} {x : X.G.Log} {st st₁ : X.St} {W : VaultLog X.G}
  {i : X.G.H} {n : ℕ} {v : X.G.Sight} {τ : X.G.Msg} {root : X.G.Dg}
section After
variable (R : Ready μ (pub ((m, y), L, T) ((m, x), (st, W), T)) y L x W i n v)
  (K : Looked μ (pub ((m, y), L, T) ((m, x), (st, W), T)) x i v st₁) (h : TrueAt μ (pub ((m, y), L, T) ((m, x), (st, W), T)) x i v τ)
  (d : X.G.Packet)
include R K h
/-- The invariant after the act, for tallies and entries that are tied. -/
theorem inv_after {s E} (tr) (S : Seats (pub ((m, y), L, T) ((m, x), (st, W), T)) i v s)
    (N : Entries μ (pub ((m, y), L, T) ((m, x), (st, W), T)) E s) :
    Inv μ none ((spoke m i n v tr, (y.1.1, s), y.2), (wordsAfter L.1 (sendCall μ m st i v) (flat d), E), T)
      ((spoke m i n v tr, { (x.forms X.A X.t m v i τ d).2 with tally := s }), (st₁, W.note (X.showing ⟨m, v, opens x v i⟩ st₁)), T) := by
  have e (L' W') : pub (X := X) ((spoke m i n v tr, (y.1.1, s), y.2), L', T)
      ((spoke m i n v tr, { (x.forms X.A X.t m v i τ d).2 with tally := s }), (st₁, W'), T) =
      (pub ((m, y), L, T) ((m, x), (st, W), T)).after i n v tr st₁ s := by
    simp only [pub, Pub.after, Log.forms, Pub.mk.injEq, true_and, and_true]
    funext g j
    by_cases a : g = v.g
    · subst a
      by_cases b : j = i <;> simp [b]
    · simp [a]
  exact ⟨rfl, rfl, (e _ _).symm ▸ R.order.after K.same K.reach S, (e _ _).symm ▸ R.after K h d N⟩
/-- The act after the message keeps the invariant. -/
theorem closing_keeps (b : X.G.Packet) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
    (lawWith X.leftHost (closing (X.boxed μ) m i n v root b y) ((wordsAfter L.1 (sendCall μ m st i v) (flat d), L.2), T))
    (lawWith (X.rightHost μ) (closing X.revealer m i n v root b (x.forms X.A X.t m v i τ d).2)
      ((st₁, W.note (X.showing ⟨m, v, opens x v i⟩ st₁)), T)) := by
  obtain ⟨⟨st₀, s⟩, said⟩ := y
  obtain rfl : s = x.tally := R.tied.tally
  by_cases rv : v.Reveals X.t
  · obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (R.order.reveals rv root)
    have e : (x.tally.reveal v.prev i root).1 = some z := e
    rw [closing_reveal (z := z) (x' := ((st₀, (x.tally.reveal v.prev i root).2), said)) rv (by rw [← e]; rfl),
      closing_reveal (z := z) (x' := { (x.forms X.A X.t m v i τ d).2 with tally := (x.tally.reveal v.prev i root).2 }) rv (by rw [← e]; rfl)]
    exact .pure ⟨rfl, inv_after R K h d _ (R.order.seats_reveal rv root) (R.entries.reveal _ _ _)⟩
  rcases k : v.check X.t with _ | q
  · rw [closing_plain rv k, closing_plain rv k]
    exact .pure ⟨rfl, inv_after R K h d _ (R.order.seats_still k) R.entries⟩
  have e₀ : X.ownEntry μ m st₀ v q i = X.ownEntry μ m st v q i := by
    have : st₀.values = st.values := congrArg (·.values) R.tied.same
    simp only [ownEntry, points, this]
  have en : X.entries ⟨v.g, i, v.frame q, X.ownEntry μ m st v q i⟩ L.2 = _ := R.entry h k d
  rw [closing_commit rv k (left_commits (R.open k)), closing_commit rv k (right_commits (x := (x.forms X.A X.t m v i τ d).2) (R.open k)), e₀, en]
  intro F F' _ H
  rw [one_mul, add_zero]
  simp only [mean_bind, mean_map]
  refine mean_mono _ fun e _ => mean_mono _ fun w hw => H _ _ ⟨rfl, Inv.tallied ?_ (sealing_table hw)⟩
  exact inv_after R K h d _ (R.order.seats_commit k _ _ fun t => (R.order.others (by simp [k])).1 t.1) (R.committed h k d _ _)
end After
end Setup

theorem speaksKeeps : Speaks := by
  intro X μ m y L T x st W i n v last last' root I hl
  have R : Ready μ (pub ((m, y), L, T) ((m, x), (st, W), T)) y L x W i n v := ⟨I.order, I.tied, fun _ _ => Iff.rfl, rfl⟩
  obtain ⟨shown, st₁, K, tr, law⟩ := R.looks hl
  have e₀ : X.own μ m y.1.1 v i = X.own μ m st v i := by
    have : y.1.1.values = st.values := congrArg (·.values) I.tied.same
    simp only [own, points, this]
  have e₁ : X.vals μ m st₁ = X.vals μ m st := by
    have : st₁.values = st.values := congrArg (·.values) K.same
    simp only [vals, this]
  have e₂ : sendCall μ m y.1.1 i v = sendCall μ m st i v := by simp only [sendCall, e₀]
  have e₃ : boxPacket μ m y.1.1 L.1 i v = boxPacket μ m st L.1 i v := by
    funext d
    unfold boxPacket
    rw [e₀, e₂]
  rw [speaks_eq, speaks_eq, lawWith_seq, lawWith_seq, left_sends, right_sends (st := st) last' (law W T), e₂, e₃]
  intro F F' F1 H
  rw [one_mul, add_zero, ← mean_const (unif X.G.Msg) (mean _ F)]
  simp only [mean_bind, mean_map]
  refine mean_mono _ fun e _ => mean_mono _ fun d _ => ?_
  have tτ : TrueAt μ (pub ((m, y), L, T) ((m, x), (st, W), T)) x i v (truth shown fun a z => if opens x v i a z then
      (if opens x v i a z then (X.showing ⟨m, v, opens x v i⟩ st₁).f a (μ.mask · X.G.plus) z else 0) else e a z) := by
    intro a z en
    by_cases k : X.Masked z
    · have o : opens x v i a z := ⟨en, k⟩
      simp only [truth_masked _ _ _ k, if_pos o, vault_showing, e₁]
      rfl
    · exact tr a z _ en k
  have ms : boxPacket μ m st L.1 i v (flat d) = _ := R.message tτ d
  rw [ms]
  exact (closing_keeps (root := root) R K tτ d _ F F' F1 H).trans_eq (by rw [one_mul, add_zero]; rfl)
end ExactSeeds.Robust.Proof
