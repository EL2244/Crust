import Potluck.Unmodified.Simulate
import Potluck.Unmodified.Closed
/-! The theorems of `Potluck/Spec/UnmodifiedDirect.lean`. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Thr (ex val ex_bind ex_pure ex_val samples_random noCoin_digest probWith_eq)
variable {G : Group} {α : Type} (H : Query → G.C.Ans) (corrupt : List G.Party)

theorem ex_keyGen (f) : ex H G.C.keyGen f = (G.C.keyGen (S := Sig.empty)).expect f := by
  rw [ex, Thr.under, Ctx.keyGen_lift]

theorem ex_deal (x f) : ex H (G.deal x) f = Thr.KeyCheck.dealt x f := by
  simp only [Thr.KeyCheck.dealt_eq, Thr.Shamir.deal_eq, ex_bind, ex_pure, (samples_random _).ex, (((samples_random _).vec _).vec _).ex]

def Wins (strong : Bool) (pk : PK G.C.P) (out : Bits × List Bits) (N : Nat) : Prop :=
  (((∀ σ ∈ out.2, val H (G.C.verifyBits pk out.1 σ) = true) ∧ out.2.Nodup) ∧ N < out.2.length) ∧ (strong = true ∨ N = 0)

def Collides (pk : PK G.C.P) (s : State) : Prop :=
  (clash s).1 ≠ (clash s).2 ∧ val H (G.C.digest pk (clash s).1) = val H (G.C.digest pk (clash s).2)

theorem issued_le {pk s l} (hr : Rel H pk s l) (hc : ¬ Collides H pk s) (m) : l.countP (·.1 = m) ≤ timesSigned s m := by
  refine Nat.le_trans (hr.count m) (Nat.add_le_add_right (List.countP_mono_left fun ms hms e => List.all_eq_true.2 fun x hx => ?_) _)
  unfold Collides clash at hc
  generalize hf : List.find? _ _ = o at hc
  cases o with
  | none =>
    have := List.find?_eq_none.1 hf (x, ms.headD []) (List.mem_flatMap.2 ⟨ms, hms, List.mem_map.2 ⟨x, hx, rfl⟩⟩)
    grind
  | some p =>
    obtain ⟨ms, hms, hp⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hf)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have := List.find?_some hf
    exact (hc ⟨of_decide_eq_true this, hr.digests ms hms x hx⟩).elim

theorem pick_wins {strong pk out N} {l : Log} (hw : Wins H strong pk out N) (hl : l.countP (·.1 = out.1) ≤ N) :
    ex H (forged G.C strong pk (pick out l) l) (fun b => ind (b = true)) = 1 := by
  obtain ⟨⟨⟨ok, nd⟩, len⟩, st⟩ := hw
  simp only [forged, bind_eq, pure_eq, ex_bind, ex_pure, ex_val H (nc_verifyBits _ _ _), pick]
  cases hf : out.2.find? fun σ => !l.contains (out.1, some σ) with
  | none =>
    have := lsum_le_of_subset (l₂ := (l.filter (·.1 = out.1)).map (·.2.getD [])) (f := fun _ => 1) nd
      (fun σ h => List.mem_map.2 ⟨(out.1, some σ), by simpa using List.find?_eq_none.1 hf σ h, rfl⟩) fun _ _ => by decide
    simp only [lsum_const, Rat.mul_one, Rat.natCast_le_natCast, List.length_map, ← List.countP_eq_length_filter] at this
    omega
  | some σ =>
    have fresh := List.find?_some hf
    refine ind_true ?_
    rw [Option.getD_some, ok σ (List.mem_of_find?_eq_some hf), Bool.true_and]
    cases strong
    · have := List.countP_eq_zero.1 (show l.countP (·.1 = out.1) = 0 by simp at st; omega)
      simpa using fun x h => this (out.1, x) h (decide_eq_true rfl)
    · exact fresh

theorem game_eq (strong A) : probWith H (game corrupt strong A) =
    ex H (play corrupt A) fun r => ind (Wins H strong r.1 r.2.1 (timesSigned r.2.2 r.2.1.1)) := by
  simp only [probWith_eq, game, bind_eq, pure_eq, ex_bind, ex_pure, ex_mapList H (nc_verifyBits _ _), Wins, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.forall_mem_map, id]

theorem sum_up {g f b c s e : Rat} (h : f ≤ b + e) (h' : g ≤ f + c + s) : g ≤ b + c + s + e := by grind

theorem direct (hC : G.C.OK) (hc : corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam) (strong) (A : Forger G) (qs)
    (hA : ∀ pk x, (A pk x).AtMost Call.isRun qs) :
    probWith H (game corrupt strong A) ≤ probWith H ((experiment corrupt strong A).lift (world G.C false))
      + probWith H (G.C.collisionGame (collisionFinder corrupt A)) + probWith H (getsStuck corrupt A) + 3 * (qs : Rat) / 2 ^ G.C.P.lam := by
  have := hC.field
  let F (pk) (r : (Bits × List Bits) × State) := ind (Wins H strong pk r.1 (timesSigned r.2 r.1.1) ∧ ¬ Collides H pk r.2 ∧ r.2.stuck ≠ true)
  have main : ex H (play corrupt A) (fun r => F r.1 r.2) ≤
      probWith H ((experiment corrupt strong A).lift (world G.C false)) + 3 * (qs : Rat) / 2 ^ G.C.P.lam := by
    rw [experiment_eq, ← expect_const (G.C.keyGen (S := Sig.empty)) (3 * (qs : Rat) / 2 ^ G.C.P.lam)]
    simp only [play, simulated, bind_eq, pure_eq, ex_bind, ex_pure, R_bind, R_in, ex_keyGen, ex_deal, ← expect_add]
    refine expect_mono_on Ctx.keyGen_valid fun kp hk => ?_
    have step (x) := simulate_le H corrupt kp.1 kp.2 hC hk hc hn (F := F kp.2)
      (F' := fun r => ex H (forged G.C strong kp.2 (pick r.1 r.2) r.2) fun b => ind (b = true))
      (fun _ => ind_nonneg _) (fun _ => ind_le_one _) (fun _ => ex_nonneg H _ fun _ => ind_nonneg _)
      (fun _ h => ind_le_of Rat.le_refl fun e => (e.2.2 h).elim)
      (fun out s l hr => ind_le_of (ex_nonneg H _ fun _ => ind_nonneg _) fun e => by
        dsimp only at e ⊢; rw [pick_wins H e.1 (issued_le H hr e.2.1 _)]; exact Rat.le_refl)
      (A kp.2 x) qs (hA _ _) {} [] ⟨nofun, fun _ => Nat.zero_le _⟩
    have := Thr.KeyCheck.below_split (g := leak corrupt) (l := corrupt)
      (fun a b h => funext fun i => by unfold leak; split; rw [h i ‹_›]; rfl) step (fun _ => 1) (fun _ => by decide) fun _ _ _ => rfl
    simpa only [Thr.KeyCheck.dealt, Rat.one_mul, expect_add, expect_const] using this
  have coll : probWith H (G.C.collisionGame (collisionFinder corrupt A)) = ex H (play corrupt A) fun r => ind (Collides H r.1 r.2.2) := by
    simp only [probWith_eq, Ctx.collisionGame, collisionFinder, bind_eq, pure_eq, ex_bind, ex_pure, ex_val H (nc_hash _ _ _),
      Collides, Ctx.digest, Ctx.z0, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, List.append_cancel_left_eq]
  have stuck : probWith H (getsStuck corrupt A) = ex H (play corrupt A) fun r => ind (r.2.2.stuck = true) := by
    simp only [probWith_eq, getsStuck, bind_eq, pure_eq, ex_bind, ex_pure]
  have split (w c s : Prop) : ind w ≤ ind (w ∧ ¬ c ∧ ¬ s) + ind c + ind s :=
    Rat.le_trans (ind_mono (q := ((w ∧ ¬ c ∧ ¬ s) ∨ c) ∨ s) (by by_cases c <;> by_cases s <;> simp [*]))
      (Rat.le_trans (ind_or_le ..) (Rat.add_le_add_right.2 (ind_or_le ..)))
  refine sum_up main ?_
  rw [game_eq, coll, stuck]
  simp only [ex, ← expect_add]
  exact expect_mono _ fun r => split _ _ _

theorem directUnforgeable : DirectUnforgeable := fun s T b _ _ hn hT corrupt hc H strong A qs hA => by
  have h := direct H corrupt (faest_OK s T b hT) hc hn strong A qs hA
  rwa [hybrid_sum H _ (experiment_count corrupt hA strong), ← cma_eq] at h

theorem isFaest : IsFaest := fun _ => ⟨sign_eq, fun _ => by
  simp only [cmaGame, forged, Ctx.advEUFWire, Ctx.advSUFWire, ite_true, Bool.false_eq_true, ite_false, and_self]⟩

theorem run_works (hC : G.C.OK) (hc : corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam) {Q : Vector G.Party G.t} (nd : Q.toList.Nodup)
    (hon : ∀ p : G.Slot, Q[p] ∉ corrupt) (msg shares s) {f : PK G.C.P → Outcome G.C × State → Rat}
    (hf : ∀ pk o s, (∀ σ, o.2 = some σ → ∀ g, ex H (G.C.verifyBits pk msg σ.toBits) g = g true) → f pk (.ok o, s) = 1) :
    (ex H G.C.keyGen fun kp => ex H (G.deal ⟨kp.1⟩) fun a =>
      ex H (oracles corrupt kp.1 kp.2 a (.run Q (.replicate _ msg) shares) s) (f kp.2)) = 1 := by
  have := hC.field
  have t0 := Nat.zero_lt_of_lt hc
  have e : said corrupt Q (.replicate _ msg) = List.replicate G.t msg := by
    rw [said, List.filter_eq_self.2 fun p _ => decide_eq_true (hon p)]; simp [List.map_const']
  have hd : (List.replicate G.t msg).headD [] = msg := by simp [List.head?_replicate, Nat.ne_of_gt t0]
  have ok (pk) : Q.toList.Nodup ∧ OneDigest H pk (List.replicate G.t msg) := ⟨nd, fun m h => by rw [hd, List.eq_of_mem_replicate h]⟩
  have key (k ξ : G.K) : (Thr.Shamir.triple G k ξ)[0] = k := rfl
  rw [ex_keyGen]
  refine (expect_congr_on Ctx.keyGen_valid fun kp hk => ?_).trans (expect_const _ 1)
  simp only [ex_deal, Thr.KeyCheck.dealt_eq, oracles, e, bind_eq, pure_eq, ex_bind, ex_pure, ex_agreed, ite_eq_left (ok _), hd, input, hon,
    ite_false, Thr.Shamir.interpolate_shareOf hn t0 _ _ nd, ex_box, Thr.KeyCheck.check_triple, GF.mul_zero, ne_eq, not_true, key, avg_const]
  refine (avg_congr fun t => hf _ _ _ fun σ h => ?_).trans (avg_const 1)
  have op := fun pa h => (opened H hC hk (msg := msg) (t := t) (pa := pa) (σ := σ) h).2
  generalize val H (signWith _ _ _ _ _) = o at h op
  exact op o.1 (Prod.ext rfl h)

theorem directWorks : DirectWorks := by
  intro s T b n t hn G hT
  replace hT : G.C.OK := faest_OK s T b hT
  replace hn : G.n < 2 ^ G.C.P.lam := hn
  rw [show t = G.t from rfl]
  clear_value G
  intro corrupt hc H Q msg shares st nd hon
  simp only [probWith_eq, bind_eq, pure_eq, ex_bind]
  refine run_works H corrupt hT hc hn nd hon msg shares st (f := fun pk r => ex H (match r.1 with
    | .ok o => o.2.elim (.pure true) fun σ => G.C.verifyBits pk msg σ.toBits | _ => .pure false) fun b => ind (b = true)) ?_
  rintro pk ⟨_, _ | σ⟩ _ h
  · exact ind_true rfl
  · exact (h σ rfl _).trans (ind_true rfl)

theorem ex_same (p : Prog G.C.O α) {f : α → Rat} {c : Rat} (h : ∀ a, f a = c) : ex H p f = c :=
  (ex_congr H p h).trans (expect_const _ c)

theorem otherRunsDoNotCount : OtherRunsDoNotCount := by
  intro s T b n t _ G _
  clear_value G
  intro corrupt _ H strong Q msgs shares msg B hm
  rw [game_eq]
  simp only [probWith_eq, play, bind_eq, pure_eq, ex_bind, ex_pure, simulate_query, simulate_pure, ex_val H (nc_verifyBits _ _ _),
    oracles.eq_3]
  refine ex_congr H _ fun kp => ex_same H _ fun a => ex_same H _ fun mu => ?_
  cases mu <;> simp only [ex_bind, ex_pure]
  · simp [Wins, timesSigned]
  · exact ex_same H _ fun o => by simp [Wins, timesSigned, hm]

theorem ownerElsewhereDoesNotCount : OwnerElsewhereDoesNotCount := by
  intro s T b n t _ G _
  clear_value G
  intro corrupt _ H strong m msg B hm
  rw [game_eq]
  simp only [probWith_eq, play, bind_eq, pure_eq, ex_bind, ex_pure, simulate_query, simulate_pure, ex_val H (nc_verifyBits _ _ _),
    oracles.eq_2]
  exact ex_congr H _ fun kp => ex_same H _ fun a => ex_same H _ fun o => by simp [Wins, timesSigned, hm]

theorem runCountsOnce : RunCountsOnce := by
  intro s T b n t _ G _
  clear_value G
  intro corrupt _ H Q msgs shares msg B B' hm
  rw [game_eq]
  simp only [probWith_eq, play, bind_eq, pure_eq, ex_bind, ex_pure, simulate_query, simulate_pure, ex_val H (nc_verifyBits _ _ _),
    oracles.eq_3]
  refine ex_congr H _ fun kp => ex_same H _ fun a => ex_same H _ fun mu => ?_
  cases mu <;> simp only [ex_bind, ex_pure]
  · simp [Wins, timesSigned, hm]
  · refine ex_same H _ fun o => ?_
    have : ∀ l : List Bits, List.countP (fun x : List Bits => x.all fun y => decide (y = msg)) [l] < 2 := fun l =>
      Nat.lt_succ_of_le List.countP_le_length
    simp only [Wins, timesSigned, List.countP_nil, Nat.add_zero, List.length_cons, List.length_nil, this]
    simp [hm]

theorem sharp (hC : G.C.OK) (hn : G.n < 2 ^ G.C.P.lam) (ht : 0 < G.t) (v : Vector G.Party G.t) (nd : v.toList.Nodup)
    (strong msg) (B : G.C.Key → PK G.C.P → Bits) :
    probWith H (game v.toList strong fun pk sh => pure (msg, [B (G.interpolate v fun p => (sh v[p]).getD default)[0].val pk])) =
      probWith H (do let (k, pk) ← G.C.keyGen; G.C.verifyBits pk msg (B k pk)) := by
  have := hC.field
  rw [game_eq]
  have m (p : G.Slot) : v[p] ∈ v.toList := by simp
  have key (k ξ : G.K) : (Thr.Shamir.triple G k ξ)[0] = k := rfl
  simp only [probWith_eq, play, bind_eq, pure_eq, ex_bind, ex_pure, simulate_pure, ex_val H (nc_verifyBits _ _ _), ex_deal,
    Thr.KeyCheck.dealt_eq, leak, m, ite_true, Option.getD_some, Thr.Shamir.interpolate_shareOf hn ht _ _ nd, key, avg_const]
  exact ex_congr H _ fun kp => by simp [Wins, timesSigned]

theorem directSharp : DirectSharp := fun s T b n t hn ht hT v nd H strong =>
  sharp (G := ⟨faest s T b, n, t, 0, false⟩) H (faest_OK s T b hT) hn ht v nd strong

end Faest.Unmodified
