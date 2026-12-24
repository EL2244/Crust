import MoulinHelped.Sealed.Party
import MoulinHelped.Witness.Fast.KeyStart
import MoulinHelped.Witness.Fast.KeyReachN
import MoulinHelped.Witness.Fast.ReadySetup
import MoulinHelped.Witness.Runs.LiarsHost2
/-! # A set-up that plays a list of moves, and a key at 2 of 3 -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

def opensRun : Move G → Bool | .start .. => true | _ => false
def drive : List (Move G) → Moves G Unit
  | [] => .ret () | x :: l => .ask x fun _ => drive l
theorem drive_calls (c : Move G → Bool) (l : List (Move G)) : Law.Calls c (drive l) (l.countP c) := by
  induction l with
  | nil => trivial
  | cons x l ih => cases e : c x <;> simp [drive, Law.Calls, e, ih]
theorem fixed_through {Z Z' α : Type} {W : Z → Type} {W' : Z' → Type} (τ : (z : Z) → Prog Z' W' (W z)) (g : (z : Z) → W z) (o : (z : Z') → W' z)
    (e : ∀ z, fixed o (τ z) = .pure (g z)) {p : Prog Z W α} : fixed o (p.via τ) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (Hop.fixed_bind ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem serve_mapped {σ Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (f : α → β) (p : Prog Q R α)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s :=
  Law.serve_bind p (fun a => .ret (f a)) s
theorem share_own (l : Shares G) (t : Task G) (i : Party G) : share (mine l i) t i = share l t i := by
  cases t with
  | keygen => rfl
  | batch S key K | reshare S key K =>
    simp only [share, State.share]; split_ifs
    any_goals rfl
    induction l with
    | nil => rfl
    | cons y l ih =>
      by_cases u : y.1 = i
      · by_cases v : y.2.1 = key <;> simp_all [mine, List.find?_cons]
      · simp_all [mine, List.find?_cons]
end MoulinHelped.Sessions

namespace MoulinHelped.Witness.Short
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Sessions (opensRun startsBatch drive)
open Moulin.Engine (nth)
open Common.Hop
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

/-- A reply before or after the commit point. -/
def isReply : Move G → Bool | .reply .. | .online (.next ..) => true | _ => false
/-- At most n moves, all of them replies. -/
def Few (xs : List (Move G)) (n : ℕ) : Prop := xs.length ≤ n ∧ ∀ x ∈ xs, isReply x = true
theorem Few.nil : Few ([] : List (Move G)) 0 := ⟨le_rfl, nofun⟩
theorem Few.append {xs ys : List (Move G)} {m n k : ℕ} (h : Few xs m) (h' : Few ys n) (e : m + n ≤ k) : Few (xs ++ ys) k :=
  ⟨by rw [List.length_append]; have := h.1; have := h'.1; omega, fun x u => (List.mem_append.1 u).elim (h.2 x) (h'.2 x)⟩
theorem Few.one {x : Move G} (h : isReply x = true) : Few [x] 1 := ⟨le_rfl, fun _ u => List.mem_singleton.1 u ▸ h⟩

theorem rounds (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfC t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ hon t, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', Few xs (#(hon t) * k) ∧ Path Task.plan g (w, s) xs (w', s) ∧ HalfC t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil, .nil _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listC g t T δ r hP hδ c hci (N := N) (n := n) (by omega) hcalm s
      ((hon t).sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfC t T δ r c (n + 1) ∅ w₁ := HalfC.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', few, hp, hw', hl', hq'⟩ := rounds hP hδ c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    refine ⟨_ ++ xs, w', .append (m := #(hon t)) ⟨by simp, fun x u => ?_⟩ few (by rw [Nat.mul_succ]; omega), Path.append g hp₁ hp,
      by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; rfl

theorem round_pass (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w → n ≠ 0 →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', Few xs l.length ∧ Path Task.plan g (w, (s, b)) xs (w', (s', b))
  | [], D', w, s, s', _, _, _, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, .nil, .nil _⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, -, hpass, -⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD
      (fun h => absurd h h0) (hf j List.mem_cons_self) y hy
    have hp₁ : Path Task.plan g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      Path.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', few, hp⟩ := round_pass hP hδ c hci hn hcalm κ b l (insert j D') w₁ y.2 s' (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁ h0 (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    exact ⟨_ ++ xs, w', .append (.one rfl) few (by rw [List.length_cons]; omega), Path.append g hp₁ hp⟩

theorem early_path (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #(hon t) ≤ G.maxRuns)
    (hcap : ∀ j ∈ hon t, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #(hon t))
    (he : Enters g t T δ r w₀.committed (N - 1) κ ((hon t).sort (· ≤ ·)) s₀ s') :
    ∃ xs w', Few xs (#(hon t) * N) ∧ Path Task.plan g (w₀, (s₀, b)) (((hon t).sort (· ≤ ·)).map (.start · t) ++ xs) (w', (s', b)) := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, -, htb₁, hpa₁⟩ := startsC g t T δ r hP hδ ht (s₀, b) hs ((hon t).sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #(hon t) := by rw [hr₁]; simp
  have hw₁ : HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w₁ := first_halfC t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, f₂, hp₂, hw₂, -, hq₂⟩ := rounds g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _) hne
    hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, f₃, hp₃⟩ := round_pass g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b ((hon t).sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (by omega) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨xs₂ ++ xs₃, w₃, f₂.append f₃ (le_of_eq ?_), Path.append g hp₁ (Path.append g hp₂ hp₃)⟩
  rw [length_sort, ← Nat.mul_succ]; congr 1; omega

section
variable (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))
  (old : List (Party G × KeyInfo × Vals))
theorem late_list (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s → More.OldOrStored g t S own q₀ old s →
    ∃ xs s', Few xs l.length ∧ Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧
      More.OldOrStored g t S own q₀ old s'
  | [], D', s, _, _, hs, hf => ⟨[], s, .nil, .nil _, by simpa using hs, hf⟩
  | j :: l, D', s, hnd, hl, hs, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hf₁ := More.half_stored g t S own no D₀ q₀ old d hn hcalm hs hj hjD hfix hf
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', few, hp, hs', hf'⟩ := late_list d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁ hf₁
    refine ⟨_ ++ xs, s', .append (.one rfl) few (by rw [List.length_cons]; omega), Path.append g hp₁ hp, ?_, hf'⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'
theorem late_rounds (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N) (w : World G) (b : Bool) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s → More.OldOrStored g t S own q₀ old s →
    ∃ xs s', Few xs (#S * k) ∧ Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧
      More.OldOrStored g t S own q₀ old s'
  | 0, n, s, _, hs, hf => ⟨[], s, .nil, .nil _, hs, hf⟩
  | k + 1, n, s, hk, hs, hf => by
    obtain ⟨xs₁, s₁, f₁, hp₁, hs₁, hf₁⟩ := late_list g t S own no D₀ q₀ old d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs hf
    have hs₁' := LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', few, hp, hs', hf'⟩ := late_rounds d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁' hf₁
    exact ⟨_ ++ xs, s', f₁.append few (by rw [length_sort, Nat.mul_succ]; omega), Path.append g hp₁ hp,
      by rwa [show n + (k + 1) = n + 1 + k by omega], hf'⟩
end

/-- Starts and replies are answered as in the game of Model/Game. -/
theorem core_eq {x : Move G} (h : opensRun x = true ∨ isReply x = true) (z : GameState G) :
    Sessions.core x z = host (mode realHooks fun _ _ _ => pure 0) x z := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | (rcases h with h | h <;> cases h)
theorem drive_path {u v : Play G} {xs} (h : Path Task.plan g u xs v) (ok : ∀ x ∈ xs, opensRun x = true ∨ isReply x = true) :
    ((), v.1, v.2.1) ∈ (fixed g ((drive xs).serve Sessions.core (u.1, u.2.1))).support := by
  induction h with
  | nil => exact (PMF.mem_support_pure_iff ..).2 rfl
  | cons x u r y xs v m _ ih =>
    have d : (r, (y.1, y.2.1)) ∈ (fixed g (Sessions.core x (u.1, u.2.1))).support := by
      rw [core_eq (ok x (.head _))]
      obtain ⟨r₁, m₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      rw [← answer_φ] at m₁
      obtain ⟨r₀, m₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m₁
      cases e
      unfold host; rw [fixed_map]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, m₀, rfl⟩
    exact (fixed_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, d, ih fun x u => ok x (.tail _ u)⟩
end MoulinHelped.Witness.Short

namespace MoulinHelped.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Short
open Moulin.Engine
variable {G : Setup}
/-- Some short path ends where each honest party has stored its share of one key. -/
theorem keys (hD : Fast.Witness.Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys) (hne : (univ \ G.corrupt).Nonempty) :
    ∃ (key : KeyInfo) (xs : List (Move G)) (z : GameState G) (u : ℕ → Vals), key.committee = 0 ∧ key.t = 0 ∧ xs.length ≤ 2 ^ 10 ∧
      xs.countP startsBatch = 0 ∧ xs.countP opensRun ≤ 3 ∧ ((), z) ∈ (fixed Chain.table ((drive xs).serve core GameState.init)).support ∧
      (∀ j ∉ G.corrupt, ∃ v, (j, key, v) ∈ z.2.stored) ∧ ∀ x ∈ z.2.stored, x.2.1 = key → x.2.2 = curve 1 u (G.point x.1) := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  obtain ⟨t, htm⟩ : ∃ t : Task G, t = .keygen 0 := ⟨_, rfl⟩
  have hon_eq : hon t = univ \ G.corrupt := by rw [htm, ← hD.2.2.1]; rfl
  have hc3 : #(hon t) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have ht : t.Ok := by
    rw [htm]
    refine ⟨subset_rfl, hne.mono fun j _ => on0 j, ?_, trivial⟩
    show max (G.threshold 0) (2 * G.f 0 + 1) ≤ #(G.members 0)
    rw [hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, card_univ, Fintype.card_fin, hD.2.1]; decide
  rw [← hon_eq] at hne
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hF⟩ := More.key_table hG t ht hn δ
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [hF.signs n (by omega), if_pos hn]; exact sg0_ne n) fun c hc => by rw [hF.signs _ (by omega), if_neg (by omega)]
  have hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n := fun n hn => hF.seen hsig (by omega) n hn
  have hT := hF.apart; have hlate := hF.late
  set g := Chain.table
  have hA : ∀ rho c j k, g (Moulin.Proof.Box.Ora.a rho) c j k = 0 := fun _ _ _ _ => rfl
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, short, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb
    (program_sure_make t 0 htm _ fun n h1 h2 => (hsg n h2).trans (sg0_gate n h1))
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : ZeroKeep t own := zero_out G t 0 _ _ i κ _ own hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r fun _ => haud) (hd i (mem_sdiff.1 hi).1) hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  have hnf := (late_goes G g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk ⟨i, hi⟩ hA hz).nofail
  obtain ⟨key, hhome, -, ht0, hst, -⟩ := store_T g t (hon t) own (D t T δ r (n + 1)) hG ht hn ⟨i, hi⟩ hA hz
  obtain ⟨c, -, -, hc⟩ := share_zero g t (hon t) own (D t T δ r (n + 1)) hG ht hn hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 9
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g 0 T δ r n (fun _ => κ) (fun _ => 0) (fun _ => wide_zero g)
    ((hon (Task.keygen 0 : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨xs, w, f₁, hp⟩ := early_path g (.keygen 0) T δ r pins hδ ht ⟨i, hi⟩ hN hcalm (fun _ => κ)
    (fun j hj => hd j (mem_sdiff.1 hj).1) World.empty GameState.init.2 false _ (fun j _ => rfl) (by simp [World.empty]; omega)
    (fun j _ _ => by simpa [World.empty, Task.cap] using room.2) (by simp [World.empty]) (by simp [World.empty])
    (fun j hj => by simpa [World.empty] using firstReplies_nonce _ j hj) hen
  obtain ⟨ys, s, f₂, hp', hs, hf⟩ := late_rounds g (.keygen 0) (hon (.keygen 0)) own (fun _ => 0) (D (.keygen 0) T δ r (n + 1))
    (keyQ (.keygen 0) (D (.keygen 0) T δ r (n + 1))) [] (fun j => ((hon (Task.keygen 0 : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g 0 _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen 0 : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen 0) (D (.keygen 0) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  have f := f₁.append f₂ (k := 117) (by nlinarith)
  have none (p : Move G → Bool) (h : ∀ x, isReply x = true → p x = false) : (xs ++ ys).countP p = 0 :=
    List.countP_eq_zero.2 fun x u => by simp [h x (f.2 x u)]
  have f1 : (Task.keygen 0 : Task G).f = 1 := hD.2.2.2.2.1
  refine ⟨key, _ ++ (xs ++ ys), (w, s), c, hhome, ht0, ?_, ?_, ?_,
    drive_path g (List.append_assoc .. ▸ Path.append g hp hp') fun x u => ?_, fun j hj => ?_, fun x hx _ => ?_⟩
  · have := f.1; rw [List.length_append, List.length_map, length_sort]; omega
  · rw [List.countP_append, none _ (fun x u => by cases x <;> first | rfl | cases u), add_zero]
    refine List.countP_eq_zero.2 fun x u => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; exact Bool.false_ne_true
  · rw [List.countP_append, none _ fun x u => by cases x <;> first | rfl | cases u]
    exact List.countP_le_length.trans (by rw [List.length_map, length_sort]; exact hc3)
  · refine (List.mem_append.1 u).imp (fun u => ?_) (f.2 x)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; rfl
  · exact ⟨_, hs.recs j (mem_sdiff.2 ⟨on0 j, hj⟩) 8 (by simp) key _ (hst j)⟩
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1, f1]
end MoulinHelped.Sessions
