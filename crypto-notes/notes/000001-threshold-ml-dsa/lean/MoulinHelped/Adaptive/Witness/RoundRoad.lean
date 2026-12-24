import MoulinHelped.Adaptive.Witness.WonPath
import MoulinHelped.Threshold.Proof.Unnamed.FastPath
/-! # Short paths of the static game by starts and true replies -/
open Moulin.Engine
noncomputable section
open MoulinMajority
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness MoulinHelped.Witness.More
open MoulinHelped.Threshold (Unnamed)
variable {G : Setup} {g : Oracles} {t : Task G} {n m : ℕ} {z z' z'' : Play G}

/-- What an honest run of t holds once it has passed its commit point. -/
def Entered (t : Task G) (o : OutputShares) : Prop := ∃ (i l κ j s v : _) (p : PartyState G), Witness.after t i l = .done κ ∧
  let u := κ.out j p + Pi.single .pad (padOver j s p.streams .online); o = u ∨ o = update u .key (cut (2944, 1280) v)
/-- The coordinator names nonces and audited candidates alone. -/
def Terse (r : Broadcast G) : Prop := r = { nonces := r.nonces, audited := r.audited } ∧ r.audited ⊆ range 64 ∧
  ∀ j, (r.nonces j).elim (· < G.maxRuns) (· = 0)
/-- A start, or a true reply in a key generation or a batch. -/
inductive Told : Move G → Prop
  | start {t : Task G} (j : Party G) : t.receivers = ∅ → Told (.start j t)
  | early {t : Task G} {r : ℕ → Broadcast G} (T : Table G) (δ : Row → ℕ → Pair) (c n : ℕ) (j : Party G) :
      t.Ok → (∀ n, Terse (r n)) → Told (.reply c (V t T δ r n).broadcast ((V t T δ r n).priv j))
  | late {t : Task G} {own : Party G → OutputShares} {q : Party G → PostCommit G (Option ReadyBatch)} (g : Oracles) (S : Finset (Party G)) (c n : ℕ)
      (j : Party G) : t.Ok → (G.corrupt = ∅ → ∀ j, Entered t (own j)) → (∃ D, q = keyQ t D ∨ ∃ key told, q = batchQ t key D told) →
      Told (.online (.next c (lateView t S own (lq g t S own q n)).broadcast ((lateView t S own (lq g t S own q n)).priv j)))
/-- At most n such moves, which name no message, lead from z to z'. -/
def Road (g : Oracles) (n : ℕ) (z z' : Play G) : Prop := ∃ xs, PathN g z xs z' ∧ (∀ x ∈ xs, Unnamed x ∧ Told x) ∧ xs.length ≤ n
theorem Road.walk (h : Road g n z z') : Walks.Walk g z z' := h.imp fun _ u => ⟨u.1, fun x e => (u.2.1 x e).1⟩
theorem Road.trans : Road g n z z' → Road g m z' z'' → Road g (n + m) z z'' := fun ⟨_, a, b, c⟩ ⟨_, d, e, f⟩ =>
  ⟨_, PathN.append g a d, fun x u => (List.mem_append.1 u).elim (b x) (e x), by rw [List.length_append]; omega⟩
theorem Road.le (h : Road g n z z') (e : n ≤ m) : Road g m z z' := h.imp fun _ u => ⟨u.1, u.2.1, u.2.2.trans e⟩
theorem Road.refl (z : Play G) : Road g n z z := ⟨[], PathN.nil g z, nofun, Nat.zero_le _⟩
theorem Road.single {x : Move G} {r : x.Reply} (h : (r, z') ∈ (step Task.plan (at' Task.plan g) x z).support) (a : NoWave x) (b : Unnamed x)
    (c : Told x) : Road g 1 z z' := ⟨_, PathN.single g h a, fun _ e => List.mem_singleton.1 e ▸ ⟨b, c⟩, le_rfl⟩
theorem Terse.unnamed {r : Broadcast G} (h : Terse r) : r.request.1 = [] := congrArg (·.request.1) h.1

section
variable (g t) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (ht : t.Ok) (hr : ∀ n, Terse (r n))
  (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (c : Party G → ℕ) (hci : Set.InjOn c (hon t))
include ht hr hδ hci
theorem rounds_road (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N) (s : State G × Bool) (k n : ℕ) (w : World G) (hk : n + k ≤ N)
    (hw : HalfC t T δ r c n ∅ w) (hf : ∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', Witness.after t j (L t T δ r (m + 1)) = .send m' k')
    (h0 : n = 0 → 0 < k → ∀ j ∈ hon t, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) :
    ∃ w', Road g (k * #(hon t)) (w, s) (w', s) ∧ HalfC t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed :=
  let ⟨xs, w', a, b, d, e, f, u⟩ := Short.rounds_calm g t T δ r (P := fun x => NoWave x ∧ Unnamed x ∧ Told x) hδ c
    (fun n j => ⟨fun _ _ _ => ⟨nofun, nofun⟩, (hr n).unnamed, .early T δ _ n j ht hr⟩) hci hne hcalm s k n w hk hw hf h0
  ⟨w', ⟨xs, ⟨a, fun x m => (u x m).1⟩, fun x m => (u x m).2, b.le⟩, d, e, f⟩
theorem pass_road {N n : ℕ} (hn : n < N) (h0 : n ≠ 0) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G) (b : Bool) :
    ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G), l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w →
    (∀ j ∈ l, Witness.after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ w', Road g l.length (w, (s, b)) (w', (s', b)) ∧ HalfC t T δ r c n (D' ∪ l.toFinset) w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = if l = [] then w.committed else passedAfter w.committed (rid₀ t T δ r)
  | [], D', w, s, s', _, _, hw, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨w, .refl _, by simpa using hw, rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, -⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD (fun h => absurd h h0) (hf j List.mem_cons_self) y hy
    obtain ⟨w', hp, hw', hlen', hpass'⟩ := pass_road hn h0 hcalm κ b l (insert j D') w₁ y.2 s' (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        exacts [(List.nodup_cons.1 hnd).1 hi, (hl i (List.mem_cons_of_mem _ hi)).2 h]⟩) hw₁ (fun i hi => hf i (List.mem_cons_of_mem _ hi))
      (by rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he')
    refine ⟨w', ((Road.single (pins G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst) (fun _ _ _ => ⟨nofun, nofun⟩) (hr n).unnamed
      (.early T δ _ n j ht hr)).trans hp).le (Nat.add_comm ..).le, by simpa using hw', hlen'.trans hlen, ?_⟩
    rw [hpass', hpass, passedAfter_idem, ite_self, if_neg (List.cons_ne_nil _ _)]
end
variable (g t) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch)) (old : List (Party G × KeyInfo × Vals)) (ht : t.Ok) (ho : G.corrupt = ∅ → ∀ j, Entered t (own j))
  (hq : ∃ D, q₀ = keyQ t D ∨ ∃ key told, q₀ = batchQ t key D told) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N)
  (w : World G) (b : Bool)
include ht ho hq hdi hcalm
theorem late_road (hn : n < N) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup → (∀ j ∈ l, j ∈ S ∧ j ∉ D') →
    LHalf g t S own no D₀ q₀ d n D' s → OldOrStored g t S own q₀ old s → ∃ s', Road g l.length (w, (s, b)) (w, (s', b)) ∧
      LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ OldOrStored g t S own q₀ old s'
  | [], D', s, _, _, hs, hf => ⟨s, .refl _, by simpa using hs, hf⟩
  | j :: l, D', s, hnd, hl, hs, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    obtain ⟨s', hp, hs', hf'⟩ := late_road hn l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        exacts [(List.nodup_cons.1 hnd).1 hi, (hl i (List.mem_cons_of_mem _ hi)).2 h]⟩) hs₁
      (half_stored g t S own no D₀ q₀ old d hn hcalm hs hj hjD hfix hf)
    exact ⟨s', ((Road.single (after_mem g w s b _ _ s₁ hfix) (noWave_next _ _ _) rfl (.late g S _ n j ht ho hq)).trans hp).le (Nat.add_comm ..).le,
      by simpa using hs', hf'⟩
theorem late_rounds_road : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s → OldOrStored g t S own q₀ old s →
    ∃ s', Road g (k * #S) (w, (s, b)) (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ OldOrStored g t S own q₀ old s'
  | 0, _, s, _, hs, hf => ⟨s, .refl _, hs, hf⟩
  | k + 1, n, s, hk, hs, hf => by
    obtain ⟨s₁, hp₁, hs₁, hf₁⟩ := late_road g t S own no D₀ q₀ old ht ho hq d hdi hcalm w b (n := n) (by omega)
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs hf
    obtain ⟨s', hp, hs', hf'⟩ := late_rounds_road k (n + 1) s₁ (by omega) (LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)) hf₁
    exact ⟨s', (hp₁.trans hp).le (by rw [length_sort]; exact le_of_eq (by ring)), by rwa [show n + (k + 1) = n + 1 + k by omega], hf'⟩
end MoulinHelped.Fast.Witness
