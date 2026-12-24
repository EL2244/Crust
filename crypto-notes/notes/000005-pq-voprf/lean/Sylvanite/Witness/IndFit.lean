import Sylvanite.Spec.Suite
import Sylvanite.Solution.Clients
import Sylvanite.Proof.Math.Ind.HolderMain
import Sylvanite.Witness.IndCore
import Sylvanite.Witness.IndServer
import Sylvanite.Proof.Impl.ProtoNew
/-!
The hypotheses of `ind` hold together, in every suite and model: the context exists, the bare client is tied, and an adversary
that exchanges two clients in one period (`Pair`) meets the counts. The bounds are then small numbers. One such adversary runs
the server of the suite, and its run ends with all outputs shown.
-/
open ENNReal
namespace Sylvanite.Ind.Witness
open Final Final.Model Final.Scheme Claim Impl.Code Holder Broken
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

theorem loads (s : SuiteId) : ∃ cx, s.row.Loads cx := (Aeneas.Std.WP.spec_imp_exists s.new).imp fun _ h => h.1

section
variable (s : SuiteId) {cx} (e : s.row.Loads cx)
include e

theorem holder [Leak.Dict] : let S := s.row
    IndT Holds S.traced S.verifiable S.D cx S.lo S.hi (2 ^ 20) := fun m => by
  have h := (Claim.ind s e).1 m; unfold IndRom at h ⊢
  exact holds h ((s.blinds e m).nil · ⊤)

theorem q_holder [Leak.Dict] (M) : let S := s.row
    QIndT Holds S.qtraced S.verifiable S.D cx S.lo S.hi (2 ^ 20) 12 M := fun m => by
  have h := (Claim.ind s e).2.1 M m; unfold IndQrom at h ⊢
  exact holds h ((s.q_blinds e M m).nil · ⊤)

theorem perm_holder (l) (hl : 2 ^ 17 ≤ l) : let S := s.row
    IndP Holds S.traced S.verifiable S.D cx S.lo S.hi (2 ^ 20) l := fun m => by
  have h := (Claim.ind s e).2.2 l hl m; unfold IndPerm at h ⊢
  exact holds h ((s.perm_blinds e l hl m).nil · ⊤)
end

/-! ### Counts -/

variable {Leak α : Type} {M : Model Bytes (Bridge.RB Bytes Block)} {u : M.E ⊕ Bytes → ℕ} {c n : ℕ}

/-- A step of the client is at most one call of the OPRF. -/
theorem cost_play (lim shows) {A : M.Adv (Obs (leakage Leak)) (Obs.Ans _) α}
    (h : A.Cost (Sum.elim u fun | .step .. => c | _ => 0) n) :
    (((machine lim shows).on M).play (leak lim shows) A).Cost (Sum.elim u fun _ => c) n := by
  rw [on_play]; unfold Machine.play; rw [wrap_eq]
  refine (Comp.Cost.sim ?_ h _).map _
  rintro (q | ⟨k, m, i⟩ | _ | _ | _) ⟨s, a, b⟩
  · exact .map (Comp.Cost.ask ..) _
  · simp only [wrapH, Machine.real, machine]
    split
    · refine .map ?_ _
      generalize s k = x
      obtain ⟨x, y⟩ := x
      cases i <;> simp only [Holder.step] <;> (repeat' split) <;> first | exact .pure .. | exact .map (Comp.Cost.ask ..) _
    · exact .pure ..
  all_goals exact .pure ..

/-- Calls outside the game on clients 0 and 1 in one period. -/
def aside : Swap (leakage Leak) → ℕ
  | .obs (.step k _ i) => if k < 2 ∧ renewals (Leak := Leak) (.step k .wire i) = 0 then 0 else 1
  | .hide _ _ π => if π 0 < 2 ∧ π 1 < 2 then 0 else 1
  | _ => 0

theorem cost_level {W : Obs (leakage Leak) → ℕ} (hW : ∀ k m, W (.leak k m) = 0) (w f g ns) :
    (level (M := M) w f g ns).Cost (Sum.elim u W) 0 := by
  induction ns with
  | nil => exact .pure ..
  | cons k ns ih =>
    have a : ∀ k, (call (RG := Obs.Ans _) (.leak k w) : M.Adv _ _ _).Cost (Sum.elim u W) 0 := fun k =>
      (Comp.Cost.ask (w := Sum.elim u W) (.inr (.leak k w))).mono (hW k w).le
    exact (a _).bind (m := 0) fun _ => (a _).bind (m := 0) fun _ => ih.map _

theorem route_lt {b} {s : Windows (leakage Leak)} (hs : ∀ k w ns π, s k = some (w, ns, π) → π 0 < 2 ∧ π 1 < 2) {k m j}
    (z : k < 2) (e : route b s k m = some j) : j < 2 := by
  unfold route at e
  split at e
  · cases e; exact z
  · rename_i π hk
    have h := hs _ _ _ _ hk
    have p : π k < 2 := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      exacts [h.1, h.2]
    split_ifs at e <;> cases e <;> assumption

theorem cost_swapped (b) {W : Obs (leakage Leak) → ℕ}
    (hW : ∀ q, (∀ k m i, q = .step k m i → k < 2 ∧ renewals (Leak := Leak) (.step k .wire i) = 0) → W q ≤ match q with | .step .. => c | _ => 0)
    {A : M.Adv (Swap (leakage Leak)) Swap.Ans α} (h : A.Cost (Sum.elim u fun _ => c) n) (z : Calls A aside 0) :
    (swapped b A).Cost (Sum.elim u W) n := by
  have l : ∀ k m, W (.leak k m) = 0 := fun k m => Nat.le_zero.1 (hW _ nofun)
  rw [swapped, wrap_eq]
  refine .map ?_ _
  suffices ∀ s : Windows (leakage Leak), (∀ k w ns π, s k = some (w, ns, π) → π 0 < 2 ∧ π 1 < 2) →
    (A.sim (wrapH (hidden b)) s).Cost (Sum.elim u W) n from this _ nofun
  induction h with
  | pure => exact fun _ _ => .pure ..
  | sample p k n _ ih => exact fun s hs => .sample _ _ _ fun x => ih x (cost_inv z x) s hs
  | query q K n _ ih =>
    intro s hs
    obtain ⟨z₁, z₂⟩ := cost_inv z
    replace ih := fun r => ih r ((z₂ r).mono (by simp))
    have via : ∀ {β} (d : M.Adv (Obs (leakage Leak)) (Obs.Ans _) β) (g : β → _), wrapH (hidden b) q s = g <$> d →
        d.Cost (Sum.elim u W) (Sum.elim u (fun _ => c) q) → (∀ a k w ns π, (g a).2 k = some (w, ns, π) → π 0 < 2 ∧ π 1 < 2) →
        ((Comp.query q K).sim (wrapH (hidden b)) s).Cost (Sum.elim u W) (Sum.elim u (fun _ => c) q + n) := fun d g e hd hg => by
      change (wrapH (hidden b) q s >>= _).Cost _ _
      rw [e, bind_map_left]
      exact hd.bind fun a => ih _ _ (hg a)
    have one : ∀ q : Obs (leakage Leak), W q ≤ c → (call (RG := Obs.Ans _) q : M.Adv _ _ _).Cost (Sum.elim u W) c :=
      fun q e => (Comp.Cost.ask (w := Sum.elim u W) (.inr q)).mono e
    have none' : ∀ a, wrapH (hidden b) q s = pure (a, s) → _ := fun a e => via (pure ()) (fun _ => (a, s)) e (.pure ..) fun _ => hs
    rcases q with q | (⟨k, m, i⟩ | ⟨k, x⟩ | x | ⟨k, m⟩) | ⟨w, ns, π⟩ | k
    · exact via (alone (Comp.ask q)) _ rfl (Comp.Cost.ask ..) fun _ => hs
    · have z : k < 2 ∧ renewals (Leak := Leak) (.step k .wire i) = 0 := by
        by_contra n; simp only [Sum.elim_inr, aside, if_neg n] at z₁; omega
      rcases e : route b s k m with _ | j
      · exact none' none (by simp only [wrapH, hidden, e]; rfl)
      · refine via _ _ (by simp only [wrapH, hidden, e, Option.elim]; rfl) (one _ (hW (.step j m i) ?_)) fun _ => hs
        rintro _ _ _ ⟨⟩
        exact ⟨route_lt hs z.1 e, by cases i <;> first | rfl | exact z.2⟩
    · by_cases e : (s k).isSome
      · exact none' none (by simp only [wrapH, hidden, e]; rfl)
      · exact via _ _ (by simp only [wrapH, hidden, e]; rfl) (one _ ((hW _ fun _ _ _ h => by cases h).trans (Nat.zero_le _))) fun _ => hs
    · exact via _ _ rfl (one _ ((hW _ fun _ _ _ h => by cases h).trans (Nat.zero_le _))) fun _ => hs
    · rcases e : route b s k m with _ | j
      · exact none' none (by simp only [wrapH, hidden, e]; rfl)
      · exact via _ _ (by simp only [wrapH, hidden, e, Option.elim]; rfl) (one _ ((l ..).le.trans (Nat.zero_le _))) fun _ => hs
    · have z : π 0 < 2 ∧ π 1 < 2 := by by_contra n; simp only [Sum.elim_inr, aside, if_neg n] at z₁; omega
      by_cases e : (leakage Leak).anon w ∧ (∀ n ∈ ns, s n = none) ∧ ∀ n ∉ ns, π n = n
      · refine via _ _ (by simp only [wrapH, hidden, if_pos e]; rfl) ((cost_level l ..).mono (Nat.zero_le _)) fun a j _ _ _ x => ?_
        dsimp only at x
        split_ifs at x
        · cases x; exact z
        · exact hs _ _ _ _ x
      · exact none' false (by simp only [wrapH, hidden, if_neg e])
    · rcases e : s k with _ | ⟨w, ns, π⟩
      · exact none' false (by simp only [wrapH, hidden, e])
      · refine via _ _ (by simp only [wrapH, hidden, e]; rfl) ((cost_level l ..).mono (Nat.zero_le _)) fun a j _ _ _ x => ?_
        dsimp only at x
        split_ifs at x
        exact hs _ _ _ _ x

/-- `A` plays the interactive game on two clients in one period, with `h` hashes and `m` calls. -/
def Pair (A : M.Adv (Swap (leakage Leak)) Swap.Ans α) (h m : ℕ) : Prop :=
  Model.Hashes A h ∧ Calls A (fun _ => 1) m ∧ Calls A aside 0

/-- The adversary with clients that stop after 16 errors each. -/
noncomputable abbrev play (shows b : Bool) (A : M.Adv (Swap (leakage Leak)) Swap.Ans α) :=
  ((machine 16 shows).on M).play (leak 16 shows) (swapped b A)

theorem cost_pair {shows b} {A : M.Adv (Swap (leakage Leak)) Swap.Ans α} (h : A.Cost (Sum.elim u fun _ => c) n)
    (z : Calls A aside 0) : (play shows b A).Cost (Sum.elim u fun _ => c) n :=
  cost_play _ _ (cost_swapped b (fun q _ => by cases q <;> rfl) h z)

theorem Pair.fits {A : M.Adv (Swap (leakage Leak)) Swap.Ans α} {h m} (p : Pair A h m) (shows b) :
    AtClients (play shows b A) (Broken.few h m) ∧ Calls (swapped b A) (beyond 2) 0 ∧ Calls (swapped b A) renewals 0 :=
  ⟨within (cost_pair p.1 p.2.2) (cost_pair p.2.1 p.2.2),
    cost_swapped (c := 0) b (fun q h => by cases q <;> first | rfl | simp [beyond, (h _ _ _ rfl).1]) (Calls.zero A) p.2.2,
    cost_swapped (c := 0) b (fun q h => by
      rcases q with ⟨_, _, i⟩ | _ | _ | _ <;> try rfl
      cases i <;> first | rfl | exact (h _ _ _ rfl).2.le) (Calls.zero A) p.2.2⟩

abbrev send (n : ℕ) (m : Holder.Mode) (i : In) : Swap (leakage Leak) := .obs (.step n m i)

/-- The traces and the strings of a step. -/
abbrev Said (Leak : Type) := List Leak × List Bytes

/-- One step; the run ends if it is refused. -/
def next (n : ℕ) (m : Holder.Mode) (i : In) (k : Said Leak → M.Adv (Swap (leakage Leak)) Swap.Ans (Option α)) : M.Adv (Swap (leakage Leak)) Swap.Ans (Option α) := do
  let a ← call (RG := Swap.Ans) (send n m i)
  (a.bind fun a => a.1.bind fun a => a.2.map (a.1, ·)).elim (pure none) k

def granted (ok : Bool) (k : M.Adv (Swap (leakage Leak)) Swap.Ans (Option α)) : M.Adv (Swap (leakage Leak)) Swap.Ans (Option α) :=
  if ok then k else pure none

/-- A run as in POPRIV2. The adversary makes a key with `mk`, and with `ans` its responses, after both requests. It gives the two
clients the inputs `x` and `y`, and returns its key, its responses, what the requests and the verdicts show, and the outputs of both
clients. -/
noncomputable def popriv {K} (mk : Comp Bytes (Bridge.RB Bytes Block) (Option (K × Bytes × Bytes))) (ans : K → Bytes → Comp Bytes (Bridge.RB Bytes Block) Bytes) (t : Bytes) (x y : List Bytes) :
    M.Adv (Swap (leakage Leak)) Swap.Ans (Option (((K × Bytes) × (Bytes × Bytes) × List (Said Leak)) × List Bytes × List Bytes)) := do
  let o ← alone (hon mk)
  o.elim (pure none) fun (k, pk, r) => do
  let _ ← call (RG := Swap.Ans) (.obs (.tell 0 (0, x)))
  let _ ← call (RG := Swap.Ans) (.obs (.tell 1 (0, y)))
  next 0 (.key r) (.validate pk r false) fun a => granted (a.2 = [r]) <|
  next 1 (.key r) (.validate pk r false) fun a => granted (a.2 = [r]) do
  let ok ← call (RG := Swap.Ans) (.hide (Holder.Mode.job 0 r) [0, 1] (Equiv.swap 0 1))
  granted ok <|
  next 0 (.job 0 r) (.blind 0 r t none) fun a =>
  next 1 (.job 0 r) (.blind 0 r t none) fun b => do
  let p ← alone (hon (ans k a.2.flatten))
  let q ← alone (hon (ans k b.2.flatten))
  next 0 (.job 0 r) (.finalize 0 p false) fun c =>
  next 1 (.job 0 r) (.finalize 0 q false) fun d => do
  let ok ← call (RG := Swap.Ans) (.release 0)
  granted ok <|
  next 0 (.own 0) (.collect 0) fun u =>
  next 1 (.own 0) (.collect 0) fun v => pure (some (((k, pk), (p, q), [a, b, c, d]), u.2, v.2))

/-- The run came to its end and showed `n` outputs of each client. -/
def shown {β} (n : ℕ) (o : Option (β × List Bytes × List Bytes)) : Bool := o.any fun o => o.2.1.length = n ∧ o.2.2.length = n

theorem cost_popriv {K} {mk : Comp _ _ (Option (K × _))} {ans t x y} {W a a'} (hm : (alone (hon mk) : M.Adv _ Swap.Ans _).Cost W a)
    (ha : ∀ k r, (alone (hon (ans k r)) : M.Adv _ Swap.Ans _).Cost W a') (hc : ∀ q, aside q = 0 → W (.inr q) ≤ c) :
    (popriv (M := M) (Leak := Leak) mk ans t x y).Cost W (a + 2 * a' + 12 * c) := by
  have go {β} q {k : _ → M.Adv (Swap (leakage Leak)) Swap.Ans β} {n} (z : aside q = 0) (h : ∀ a, (k a).Cost W n) :
      (call (RG := Swap.Ans) q >>= k).Cost W (c + n) := ((Comp.Cost.ask (w := W) (.inr q)).mono (hc q z)).bind h
  have nx {β} j m i {k : _ → M.Adv (Swap (leakage Leak)) Swap.Ans (Option β)} {n} (z : aside (send (Leak := Leak) j m i) = 0)
      (h : ∀ a, (k a).Cost W n) : (next j m i k).Cost W (c + n) := go _ z fun a => by
    rcases a.bind _ with _ | a
    exacts [.pure .., h a]
  have gr {β} ok {k : M.Adv (Swap (leakage Leak)) Swap.Ans (Option β)} {n} (h : k.Cost W n) : (granted ok k).Cost W n := by
    cases ok
    exacts [.pure .., h]
  refine (hm.bind (m := c + (c + (c + (c + (c + (c + (c + (a' + (a' + (c + (c + (c + (c + (c + 0)))))))))))))) ?_).mono (by omega)
  rintro (_ | ⟨k, pk, r⟩); · exact .pure ..
  iterate 2 refine go _ rfl fun _ => ?_
  iterate 2 refine nx _ _ _ rfl fun _ => gr _ ?_
  refine go _ (by simp [aside]) fun _ => gr _ ?_
  iterate 2 refine nx _ _ _ rfl fun _ => ?_
  iterate 2 refine (ha ..).bind fun _ => ?_
  iterate 2 refine nx _ _ _ rfl fun _ => ?_
  refine go _ rfl fun _ => gr _ ?_
  iterate 2 refine nx _ _ _ rfl fun _ => ?_
  exact .pure ..

theorem popriv_pair {K} {mk : Comp _ _ (Option (K × _))} {ans a a'} (hm : mk.QBound a) (ha : ∀ k r, (ans k r).QBound a') (t x y) :
    Pair (popriv (M := M) (Leak := Leak) mk ans t x y) (a + 2 * a') 12 :=
  ⟨cost_popriv (c := 0) (hashes_alone hm) (fun _ _ => hashes_alone (ha ..)) fun _ _ => le_rfl,
    cost_popriv (c := 1) (Calls.alone ..) (fun _ _ => Calls.alone ..) fun _ _ => le_rfl,
    cost_popriv (c := 0) (Calls.alone ..) (fun _ _ => Calls.alone ..) fun _ z => z.le⟩

/-- A step counts with the weight of its input. -/
theorem weight_step {F} {Λ : Leakage F} (w n m i) : Obs.weight (Λ := Λ) w (.step n m i) = w i := rfl

/-! ### Numbers -/

theorem le_unit {a : ℝ≥0∞} (n j k : ℕ) (e : a = n) (h : n * 2 ^ k ≤ 2 ^ j) : a / 2 ^ j ≤ 1 / 2 ^ k := by
  rw [e, ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem sixteen {a : ℝ≥0∞} (k : ℕ) (h : a ≤ 8 * (1 / 2 ^ (k + 4))) : 2 * a ≤ 1 / 2 ^ k := by
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc, mul_one_div]
  exact le_unit 16 _ _ (by norm_num) (by rw [pow_add]; omega)

theorem client_le (s : SuiteId) (q) (h : q ≤ 2 ^ 40) : s.row.traced.client q (2 ^ 101) ≤ 3 * (1 / 2 ^ 52) := by
  have b : 92 ≤ s.row.traced.b := by cases s <;> decide
  refine (add_le_add (add_le_add (le_unit q _ 52 rfl ?_) (le_unit (4 * 2 ^ 101) _ 52 (by norm_num) (by norm_num)))
    (le_unit (2 ^ 202) _ 52 (by norm_num) (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by decide)))).trans_eq (by ring)
  exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos b)

theorem tries_le (s : SuiteId) (hv : s.verifiable) : ((16 * (2 + 0) : ℕ) : ℝ≥0∞) / 2 ^ s.row.traced.e ≤ 1 / 2 ^ 34 := by
  refine le_unit 32 _ _ rfl ?_
  cases s <;> first | exact absurd hv (by decide) | decide

theorem unit_le : (1 : ℝ≥0∞) / 2 ^ 52 ≤ 1 / 2 ^ 34 := le_unit 1 _ _ (by simp) (by norm_num)

/-- From the conclusion of `holder`: with a random oracle, 2^100 hashes and 2^40 calls, the exchange of two clients is found with
advantage at most 2^-48, or 2^-30 if outputs are shown (verifiable suites). -/
theorem pair_rom (s : SuiteId) [Sylvanite.Leak.Dict] {cx}
    (h : IndT Holds s.row.traced s.verifiable s.D cx s.row.lo s.row.hi (2 ^ 20)) (m) (shows : Bool) (hv : shows → s.verifiable)
    {A} (p : Pair A (2 ^ 100) (2 ^ 40)) : let Γ := tracedPlay s.D cx m
    gap (Γ.clients ⊤ (play shows false A)) (Γ.clients ⊤ (play shows true A)) ≤ 1 / 2 ^ if shows then 30 else 48 := by
  refine ((h m shows hv 16 2 0 (Broken.few (2 ^ 100) (2 ^ 40)) 0 (2 ^ 101)).2.1 A fun b =>
    ⟨(p.fits shows b).1, by cases shows <;> decide, fun _ => (p.fits shows b).2⟩).trans (sixteen _ ?_)
  have a := client_le s _ le_rfl
  have b := client_le s 0 (by norm_num)
  cases shows
  · exact (add_le_add (add_le_add (add_le_add le_rfl a) b) le_rfl).trans (by simp only [Bool.false_eq_true, if_false]; rw [zero_add, add_zero, ← add_mul]; gcongr; norm_num)
  · have c := tries_le s (hv rfl)
    refine (add_le_add (add_le_add (add_le_add c (a.trans (mul_le_mul_right unit_le _))) (b.trans (mul_le_mul_right unit_le _))) le_rfl).trans ?_
    simp only [if_true]; rw [add_zero, add_assoc, ← add_mul, ← one_add_mul]; gcongr; norm_num

theorem qsessions_le (s : SuiteId) (q) (h : q ≤ 2 ^ 40) :
    s.row.qtraced.qsessions q (((Broken.few (2 ^ 64) (2 ^ 40)).told (2 ^ 20)).light 12) (2 ^ 81) ≤ 4 * (1 / 2 ^ 48) := by
  have b : 88 ≤ s.row.qtraced.b := by cases s <;> decide
  refine (add_le_add (add_le_add (add_le_add (le_unit q _ 48 rfl ?_) (le_unit (q * (q + 2 ^ 96)) _ 48 (by norm_num) ?_))
    (le_unit (35 * (((Broken.few (2 ^ 64) (2 ^ 40)).told (2 ^ 20)).light 12) ^ 2) _ 48 (by norm_num) (by norm_num [Count.light, Count.told])))
    (le_unit (2 ^ 243) _ 48 (by norm_num) (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by decide)))).trans_eq (by ring)
  · exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos b)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul h (Nat.add_le_add_right h _))).trans (by decide)

theorem qtries_le (s : SuiteId) (hv : s.verifiable) : s.row.qtraced.qtries (16 * (2 + 0)) ≤ 1 / 2 ^ 33 := by
  have a : ((16 * (2 + 0) : ℕ) : ℝ≥0∞) * (513 / 512) ≤ (64 : ℕ) := by
    rw [← mul_div_assoc, ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  refine (ENNReal.div_le_div_right a _).trans (le_unit 64 _ _ rfl ?_)
  cases s <;> first | exact absurd hv (by decide) | decide

/-- From the conclusion of `q_holder`: with 2^64 quantum queries and 2^40 calls the advantage is at most 2^-44, or 2^-29 if
outputs are shown (verifiable suites). -/
theorem pair_qrom (s : SuiteId) [Sylvanite.Leak.Dict] {cx Y}
    (h : QIndT Holds s.row.qtraced s.verifiable s.D cx s.row.lo s.row.hi (2 ^ 20) 12 Y) (m) (shows : Bool) (hv : shows → s.verifiable)
    {A} (p : Pair A (2 ^ 64) (2 ^ 40)) : let Γ := qtracedPlay s.D cx Y m
    gap (Γ.clients ⊤ (play shows false A)) (Γ.clients ⊤ (play shows true A)) ≤ 1 / 2 ^ if shows then 29 else 44 := by
  refine ((h m shows hv 16 2 0 (Broken.few (2 ^ 64) (2 ^ 40)) 0 (2 ^ 81)).2.1 A fun b =>
    ⟨(p.fits shows b).1, by cases shows <;> decide, fun _ => (p.fits shows b).2⟩).trans (sixteen _ ?_)
  have a := qsessions_le s _ le_rfl
  have b := qsessions_le s 0 (by norm_num)
  cases shows
  · refine (add_le_add (add_le_add (add_le_add le_rfl a) b) le_rfl).trans ?_
    simp only [Bool.false_eq_true, if_false]; rw [zero_add, add_zero, ← add_mul]; gcongr; norm_num
  · have u : 4 * ((1 : ℝ≥0∞) / 2 ^ 48) ≤ 1 / 2 ^ 33 := by rw [mul_one_div]; exact le_unit 4 _ _ rfl (by norm_num)
    refine (add_le_add (add_le_add (add_le_add (qtries_le s (hv rfl)) (a.trans u)) (b.trans u)) le_rfl).trans ?_
    simp only [if_true]; rw [add_zero, ← two_mul, ← add_one_mul]; gcongr; norm_num

theorem cost_priced {shows b} {A : M.Adv (Swap (leakage Leak)) Swap.Ans α} (h : A.Cost (Sum.elim u fun _ => c) n)
    (z : Calls A aside 0) (w : Cli (List Bytes) → ℕ) (e : ∀ q, w q = c) : (play shows b A).Cost (Sum.elim u w) n :=
  funext e ▸ cost_pair h z

theorem Pair.fitsP {A : Rpm.Adv (Swap (leakage Leak)) Swap.Ans α} {h m l N} (p : Pair A h m) (shows b)
    (n : A.Cost (Sum.elim Shake.sponge.calls fun _ => 2 ^ 57) N) (short : A.Cost (Sum.elim (Shake.sponge.long l) fun _ => 0) 0) :
    AtClientsP l (play shows b A) (Broken.few h m) N :=
  ⟨(p.fits shows b).1, cost_priced n p.2.2 _ fun _ => by simp, cost_priced short p.2.2 _ fun _ => rfl⟩

/-- From the conclusion of `perm_holder`: the bounds of `pair_rom` over a random permutation that is called at most 2^200 times,
with 2^57 counted for each call of a client, by an adversary whose hash inputs fit in `l` blocks. -/
theorem pair_perm (s : SuiteId) {cx l}
    (h : IndP Holds s.row.traced s.verifiable s.D cx s.row.lo s.row.hi (2 ^ 20) l) (m) (shows : Bool) (hv : shows → s.verifiable)
    {A} (p : Pair A (2 ^ 100) (2 ^ 40)) {N} (hN : N ≤ 2 ^ 200)
    (n : A.Cost (Sum.elim Shake.sponge.calls fun _ => 2 ^ 57) N)
    (short : A.Cost (Sum.elim (Shake.sponge.long l) fun _ => 0) 0) : let Γ := tracedPermPlay s.D cx.s.id m
    gap (Γ.clients ⊤ (play shows false A)) (Γ.clients ⊤ (play shows true A)) ≤ 1 / 2 ^ if shows then 30 else 48 := by
  refine ((h m shows hv 16 2 0 (Broken.few (2 ^ 100) (2 ^ 40)) N (2 ^ 101)).2.1 A fun b =>
    ⟨p.fitsP shows b n short, by cases shows <;> decide,
      fun _ => (p.fits shows b).2⟩).trans (sixteen _ ?_)
  have a := client_le s _ le_rfl
  have b := client_le s 0 (by norm_num)
  have d : slack N ≤ 1 / 2 ^ 52 := le_unit (N ^ 2) _ _ (by norm_num) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 2)).trans
    (by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by decide)))
  cases shows
  · refine (add_le_add (add_le_add (add_le_add le_rfl a) b) d).trans ?_
    simp only [Bool.false_eq_true, if_false]; rw [zero_add, ← add_mul, ← add_one_mul]; gcongr; norm_num
  · refine (add_le_add (add_le_add (add_le_add (tries_le s (hv rfl)) (a.trans (mul_le_mul_right unit_le _)))
      (b.trans (mul_le_mul_right unit_le _))) (d.trans unit_le)).trans ?_
    simp only [if_true]; rw [← one_add_mul, ← add_mul, ← add_one_mul]; gcongr; norm_num

/-! ### The run with the server of the suite -/

section
open Sylvanite.Comp (pure_def pure_bind')
variable {K : Type}

/-- The same run as one hashing program. -/
noncomputable def paired (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (mk : Comp Bytes (Bridge.RB Bytes Block) (Option (K × Bytes × Bytes))) (ans : K → Bytes → Comp Bytes (Bridge.RB Bytes Block) Bytes) (t : Bytes)
    (x y : List Bytes) (b : Bool) : Comp Bytes (Bridge.RB Bytes Block) Bool := do
  let o ← mk
  o.elim (pure false) fun k => Server.loads S k.2.1 k.2.2 fun c => Server.loads S k.2.1 k.2.2 fun c' => do
  let o ← S.blind (if b then c' else c) t (if b then y else x)
  o.2.elim (pure false) fun o => do
  let o' ← S.blind (if b then c else c') t (if b then x else y)
  o'.2.elim (pure false) fun o' => do
  let p ← ans k.1 o.1
  let p' ← ans k.1 o'.1
  let u ← S.finalize o.2 p
  u.1.2.elim (pure false) fun u => do
  let v ← S.finalize o'.2 p'
  v.1.2.elim (pure false) fun v => pure (u.length = x.length ∧ v.length = x.length)

section
abbrev St := (ℕ → List Bytes) × Held (List Bytes) ℕ
def two (a a' : St) (n : ℕ) : St := if n = 0 then a else if n = 1 then a' else (fun _ => [], {})
theorem two_zero (a a' z) : Function.update (two a a') 0 z = two z a' := by
  funext n; by_cases e : n = 0 <;> simp [two, e]
theorem two_one (a a' z) : Function.update (two a a') 1 z = two a z := by
  funext n; by_cases e : n = 1 <;> simp [two, e]
theorem two_at_zero (a a') : two a a' 0 = a := rfl
theorem two_at_one (a a') : two a a' 1 = a' := rfl
abbrev shut : Windows (leakage Leak) := fun _ => none
abbrev opened (m : Holder.Mode) : Windows (leakage Leak) := fun n => if n ∈ [0, 1] then some (m, [0, 1], Equiv.swap 0 1) else none

theorem route_zero (b m) : route (Λ := leakage Leak) b (opened m) 0 m = some b.toNat := (if_pos rfl).trans (by cases b <;> rfl)
theorem route_one (b m) : route (Λ := leakage Leak) b (opened m) 1 m = some (!b).toNat := (if_pos rfl).trans (by cases b <;> rfl)

variable {β γ : Type} (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (b : Bool)

/-- The clients over `S`, from given states of the challenger, the clients and the OPRF. -/
noncomputable def resume (f : α → γ) (A : M.Adv (Swap (leakage Leak)) Swap.Ans α) (w : Windows (leakage Leak)) (s : ℕ → St) (h : ℕ × ℕ)
    (c : S.Clients) : M.Prog γ :=
  (f ·.1.1.1) <$> serve (S.clients ⊤) (wrap ((machine (M := M) 16 true).real (Λ := leakage Leak) (leak 16 true)) (wrap (hidden b) A w) (s, h)) c

variable {S b} {f : α → γ} {w : Windows (leakage Leak)} {s : ℕ → St} {h : ℕ × ℕ} {c : S.Clients}

theorem resume_hon {p : Comp Bytes (Bridge.RB Bytes Block) β} {k : β → M.Adv (Swap (leakage Leak)) Swap.Ans α} :
    resume S b f (alone (hon p) >>= k) w s h c = hon p >>= fun a => resume S b f (k a) w s h c := by
  simp only [resume, wrap_bind, wrap_alone, wrap_map, serve_bind, serve_map, serve_alone, bind_map_left, map_bind]

theorem resume_call {q} {k : _ → M.Adv (Swap (leakage Leak)) Swap.Ans α} : resume S b f (call q >>= k) w s h c =
    serve (S.clients ⊤) (wrap ((machine (M := M) 16 true).real (Λ := leakage Leak) (leak 16 true)) (hidden b q w) (s, h)) c >>= fun o =>
      resume S b f (k o.1.1.1) o.1.1.2 o.1.2.1 o.1.2.2 o.2 := by
  simp only [resume, wrap_bind, wrap_call, serve_bind, map_bind]

theorem resume_tell {n u} {k : M.Adv (Swap (leakage Leak)) Swap.Ans α} :
    resume S b f (call (RG := Swap.Ans) (.obs (.tell n u)) >>= fun _ => k) shut s h c =
      resume S b f k shut (Function.update s n (Holder.tell u (s n))) h c := resume_call

theorem resume_next {f : Option α → γ} {n m i} (j) {k : _ → M.Adv (Swap (leakage Leak)) Swap.Ans (Option α)} (e : route b w n m = some j) (a : m.admits i) :
    resume S b f (next n m i k) w s h c = serve (S.clients ⊤) (Holder.step 16 true i (s j) h) c >>= fun o =>
      o.1.1.2.elim (pure (f none)) fun y => resume S b f (k (o.1.1.1, y)) w (Function.update s j o.1.2.1) o.1.2.2 o.2 := by
  refine resume_call.trans ?_
  simp only [hidden, e, Option.elim_some, wrap_map, wrap_call, serve_map, bind_map_left]
  simp only [Machine.real]
  erw [if_pos (show (leakage Leak).admits m i _ from a), serve_map, bind_map_left]
  congr 1; funext ⟨⟨⟨l, o⟩, _⟩, _⟩
  cases o <;> rfl

theorem resume_level {m} {u v : ℕ → ℕ} (e : leak 16 true m h (s (u 0)) = leak 16 true m h (s (v 0)))
    (e' : leak 16 true m h (s (u 1)) = leak 16 true m h (s (v 1))) :
    wrap ((machine (M := M) 16 true).real (Λ := leakage Leak) (leak 16 true)) (level m u v [0, 1]) (s, h) = pure (true, s, h) := by
  simp only [level, wrap_bind, wrap_call, wrap_map, Machine.real, pure_bind]
  erw [@decide_eq_true _ (_) e, @decide_eq_true _ (_) e']; rfl

theorem resume_hide {m} {k : _ → M.Adv (Swap (leakage Leak)) Swap.Ans α} (e : leak 16 true m h (s 0) = leak 16 true m h (s 1)) :
    resume S b f (call (RG := Swap.Ans) (.hide m [0, 1] (Equiv.swap 0 1)) >>= k) shut s h c = resume S b f (k true) (opened m) s h c := by
  refine resume_call.trans ?_
  simp only [hidden]
  rw [if_pos ⟨trivial, fun _ _ => rfl, fun n z => Equiv.swap_apply_of_ne_of_ne (by simp_all) (by simp_all)⟩, wrap_map,
    resume_level (by simp [e]) (by simp [e])]
  refine congrArg (resume S b f (k true) · s h c) (funext fun n => ?_)
  simp [opened, shut]

theorem resume_release {m} {k : _ → M.Adv (Swap (leakage Leak)) Swap.Ans α} (e : leak 16 true m h (s 0) = leak 16 true m h (s 1)) :
    resume S b f (call (RG := Swap.Ans) (.release 0) >>= k) (opened m) s h c = resume S b f (k true) shut s h c := by
  refine resume_call.trans ?_
  simp only [hidden, show opened (Leak := Leak) m 0 = some (m, [0, 1], Equiv.swap 0 1) from rfl, wrap_map]
  rw [resume_level (by cases b <;> simp [e]) (by cases b <;> simp [e])]
  refine congrArg (resume S b f (k true) · s h c) (funext fun n => ?_)
  dsimp only; split <;> simp_all
end

theorem popriv_eq (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (mk : Comp Bytes (Bridge.RB Bytes Block) (Option (K × Bytes × Bytes))) (ans t) {x y : List Bytes}
    (h : x.map List.length = y.map List.length) (b) :
    resume (M := M) S b (shown x.length) (popriv mk ans t x y) shut (two (fun _ => [], {}) (fun _ => [], {})) (0, 0) {} =
      hon (paired S mk ans t x y b) := by
  refine resume_hon.trans (Eq.trans ?_ (hon_bind ..).symm)
  congr 1; funext o
  rcases o with _ | ⟨k, pk, r⟩; · rfl
  refine resume_tell.trans (resume_tell.trans ?_)
  simp only [two_zero, two_one, two_at_zero, two_at_one, Option.elim_some, Holder.tell, Server.loads]
  iterate 2
    refine Eq.trans (by first | exact resume_next 0 rfl (Eq.refl r) | exact resume_next 1 rfl (Eq.refl r)) ?_
    simp only [two_zero, two_one, two_at_zero, two_at_one, Holder.step, serve_map, serve_call, Scheme.clients, hon_bind, bind_map_left,
      bind_assoc, hon_pure, pure_def, pure_bind']
    congr 1; funext ⟨l, o⟩
    rcases o with _ | ck; · rfl
    by_cases e : S.cref ck = r; swap
    · simp [granted, e, Option.filter_some]; rfl
    simp only [Option.map_some, Option.elim_some, e, if_true, Option.filter_some, decide_true]
    rw [granted, if_pos rfl]
  refine (resume_hide (by simp [leak, Holder.get, Held.forget, Held.room, Held.key, two_at_zero, two_at_one, h])).trans ?_
  rw [granted, if_pos rfl]
  cases b
  all_goals
    iterate 2
      refine Eq.trans (by first | exact resume_next _ (route_zero ..) ⟨rfl, rfl⟩ | exact resume_next _ (route_one ..) ⟨rfl, rfl⟩) ?_
      simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, two_zero, two_one, two_at_zero, two_at_one, Holder.step, Held.key, Held.room,
        Function.update_self, Finset.erase_empty, Finset.card_empty,
        serve_map, serve_call, Scheme.clients, hon_bind, bind_map_left, bind_assoc, hon_pure, pure_def, pure_bind', Nat.ofNat_pos, decide_true, Bool.not_true,
        Bool.false_eq_true, if_false, if_true, List.nil_append, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, zero_add]
      congr 1; funext ⟨l, o⟩
      rcases o with _ | ⟨req, st⟩; · rfl
      simp only [Option.map_some, Option.elim_some, Option.isSome_some, if_true]
    iterate 2
      refine resume_hon.trans (Eq.trans ?_ (hon_bind ..).symm)
      refine congrArg₂ _ (by simp) (funext fun p => ?_)
    iterate 2
      refine Eq.trans (by first | exact resume_next _ (route_zero ..) (Eq.refl 0) | exact resume_next _ (route_one ..) (Eq.refl 0)) ?_
      simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, two_zero, two_one, two_at_zero, two_at_one, Holder.step, Held.job,
        Function.update_self, serve_map, serve_call, Scheme.clients, hon_bind, bind_map_left, bind_assoc, hon_pure, pure_def, pure_bind',
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, top_le_iff, ENat.natCast_ne_top, if_false, if_true, Option.isSome_some, hon_map, zero_add]
      congr 1; funext ⟨⟨l, o⟩, st⟩
      rcases o with _ | u; · rfl
      simp only [Option.map_some, Option.elim_some]
    refine (resume_release (by simp [leak, Holder.get, Held.forget, Held.room, Phase.forget, two_at_zero, two_at_one, h])).trans ?_
    rw [granted, if_pos rfl]
    iterate 2
      refine Eq.trans (by first | exact resume_next 0 rfl (Eq.refl 0) | exact resume_next 1 rfl (Eq.refl 0)) ?_
      simp only [two_zero, two_one, two_at_zero, two_at_one, Holder.step, Function.update_self, pure_def, serve_pure, pure_bind', Option.elim_some, if_true]
    exact congrArg Comp.pure (by simp [shown, Bool.and_comm])

theorem paired_le (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (mk : Comp Bytes (Bridge.RB Bytes Block) (Option (K × Bytes × Bytes))) (ans t) {x y : List Bytes}
    (h : x.length = y.length) (b H) : (paired S mk ans t x y b).eval H false ≤
      (Server.session S mk ans t x).eval H false + (Server.session S mk ans t y).eval H false +
        (Server.session S mk ans t x).eval H false := by
  refine Server.bind_le ?_
  rintro (_ | ⟨k, pk, r⟩); · exact le_add_right (Server.lost ..)
  refine le_add_right (Server.step_le fun o => ?_)
  rcases o.2.filter _ with _ | c; · exact Server.lost ..
  refine Server.step_le' fun o => ?_
  rcases o.2.filter _ with _ | c'; · exact (Server.lost ..).trans_eq (add_comm ..)
  suffices ∀ c c' x y n, x.length = n → y.length = n → (do
      let o ← S.blind c t x
      o.2.elim (pure false) fun o => do
      let o' ← S.blind c' t y
      o'.2.elim (pure false) fun o' => do
      let p ← ans k o.1
      let p' ← ans k o'.1
      let u ← S.finalize o.2 p
      u.1.2.elim (pure false) fun u => do
      let v ← S.finalize o'.2 p'
      v.1.2.elim (pure false) fun v => pure (u.length = n ∧ v.length = n) : Comp Bytes (Bridge.RB Bytes Block) Bool).eval H false ≤
        (Server.blinds S (ans k) t x c).eval H false + (Server.blinds S (ans k) t y c').eval H false by
    cases b
    exacts [this _ _ _ _ _ rfl h.symm, (this _ _ _ _ _ h.symm rfl).trans_eq (add_comm ..)]
  rintro c c' x y _ rfl h
  refine Server.step_le fun o => ?_
  rcases o.2 with _ | o; · exact Server.lost ..
  refine Server.step_le' fun o' => ?_
  rcases o'.2 with _ | o'; · exact (Server.lost ..).trans_eq (add_comm ..)
  refine Server.step_le fun p => Server.step_le' fun p' => ?_
  simp only [Server.closes, map_eq_pure_bind]
  refine Server.step_le fun u => ?_
  rcases u.1.2 with _ | u; · exact Server.lost ..
  refine Server.step_le' fun v => ?_
  rcases v.1.2 with _ | v; · exact (Server.lost ..).trans_eq (add_comm ..)
  by_cases u.length = x.length <;> by_cases v.length = x.length <;> simp [*]

theorem popriv_run (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (mk : Comp _ _ (Option (K × Bytes × Bytes))) (ans t) {x y : List Bytes}
    (h : x.map List.length = y.map List.length) (b) :
    S.withClients (M := M) ⊤ (play true b (shown x.length <$> popriv mk ans t x y)) = M.run (hon (paired S mk ans t x y b)) := by
  rw [← popriv_eq S mk ans t h, play, on_play, show two (fun _ => [], {}) (fun _ => [], {}) = fun _ => (fun _ => [], {}) from
    funext fun n => by simp [two]]
  simp only [withClients, Machine.play, swapped, resume, wrap_map, serve_map, Functor.map_map]
  rfl
end

section
variable (s : SuiteId) (t : Bytes) (x y : List Bytes)

/-- The run with the honest server of the suite. -/
noncomputable abbrev served := popriv (M := M) (Leak := Leak) (Server.keys s) (Server.answers s t) t x y

/-- The run, then a guess that may hash. -/
noncomputable abbrev judged (guess : Option (((s.D.lazySpec.SK × Bytes) × (Bytes × Bytes) × List (Said Leak)) × List Bytes × List Bytes) →
    Comp Bytes (Bridge.RB Bytes Block) Bool) : M.Adv (Swap (leakage Leak)) Swap.Ans Bool :=
  served s t x y >>= fun o => alone (hon (guess o))

theorem judged_pair {guess : _ → Comp _ _ Bool} {a} (g : ∀ o, (guess o).QBound a) : Pair (judged (M := M) (Leak := Leak) s t x y guess) (2 ^ 42 + a) (2 ^ 40) :=
  have p := popriv_pair (M := M) (Leak := Leak) (Server.keys_cost s) (Server.answers_cost s t) t x y
  ⟨(p.1.mono (by norm_num)).bind fun _ => hashes_alone (g _), (p.2.1.bind fun _ => Calls.alone ..).mono (by norm_num),
    p.2.2.bind fun _ => Calls.alone ..⟩

variable {t x y} (hx : Allowed s.P.nMain s.tagged t x) (hy : Allowed s.P.nMain s.tagged t y) (h : x.map List.length = y.map List.length)
include hx hy h

theorem served_runs (r : Server.Random M) {L} (E : View → Comp _ _ (Sylvanite.Leak.Shown → L)) (b) :
    1 - 1 / 2 ^ 76 ≤ (s.D.specL.addLeak E).withClients (M := M) ⊤ (play true b (shown s.P.nMain <$> served s t x y)) true := by
  rw [← hx.2.2.1, popriv_run _ _ _ _ h]
  exact Server.small s r (fun _ _ => (Server.session_addLeak ..).trans (Server.session_specL ..)) hx hy
    (paired_le _ _ _ _ (hx.2.2.1.trans hy.2.2.1.symm) b)

/-- In a verifiable suite, with the traces of sponge.rs and outputs shown: the run with the server of the suite ends in both
worlds, except with probability 2^-76, with the key accepted, the clients hidden and released and all outputs shown, and no
guess from the key and from what the run shows, with 2^99 hash calls, finds the exchange with advantage above 2^-30. -/
theorem popriv_small (hv : s.verifiable) (m) {guess : _ → Comp _ _ Bool} (g : ∀ o, (guess o).QBound (2 ^ 99)) : ∃ cx, s.row.Loads cx ∧
    let Γ := @tracedPlay .sponge _ _ _ _ _ _ _ _ s.D cx m
    (∀ b, 1 - 1 / 2 ^ 76 ≤ Γ.clients ⊤ (play true b (shown s.P.nMain <$> served s t x y))) ∧
    gap (Γ.clients ⊤ (play true false (judged s t x y guess))) (Γ.clients ⊤ (play true true (judged s t x y guess))) ≤ 1 / 2 ^ 30 :=
  have p := judged_pair (M := Rom) s t x y g
  (loads s).imp fun _ e => ⟨e, fun b => by
      unfold tracedPlay; erw [playMean_eq ((@SuiteId.apiTraced .sponge s _ e).1 m)]; exact served_runs s hx hy h Server.random_rom _ b,
    @pair_rom s .sponge _ (@holder s _ e .sponge) m true (fun _ => hv) _ ⟨p.1.mono (by norm_num), p.2⟩⟩

/-- The same in the QROM, with 2^63 hash calls and 2^-29. -/
theorem popriv_qsmall (hv : s.verifiable) (Y m) {guess : _ → Comp _ _ Bool} (g : ∀ o, (guess o).QBound (2 ^ 63)) : ∃ cx, s.row.Loads cx ∧
    let Γ := @qtracedPlay .sponge _ _ _ _ _ _ _ _ s.D cx Y m
    (∀ b, 1 - 1 / 2 ^ 76 ≤ Γ.clients ⊤ (play true b (shown s.P.nMain <$> served s t x y))) ∧
    gap (Γ.clients ⊤ (play true false (judged s t x y guess))) (Γ.clients ⊤ (play true true (judged s t x y guess))) ≤ 1 / 2 ^ 29 :=
  have p := judged_pair (M := Qrom Y) s t x y g
  (loads s).imp fun _ e => ⟨e, fun b => by
      unfold qtracedPlay; erw [qplayMean_eq ((@SuiteId.apiTraced .sponge s _ e).1 m)]; exact served_runs s hx hy h (Server.random_qrom Y) _ b,
    @pair_qrom s .sponge _ _ (@q_holder s _ e .sponge Y) m true (fun _ => hv) _ ⟨p.1.mono (by norm_num), p.2⟩⟩
end

end Sylvanite.Ind.Witness
