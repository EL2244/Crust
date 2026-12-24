import Rep3.EndToEnd.BatchCoins
/-! What the static game answers to the calls of one batch. -/
namespace Faest.Rep3.E2E.Batching
open Prog hiding pure bind
open List (range)
open Group (Sid Coins)
open Thr (samples_random)
variable {α : Type} (D : Scenario) (κ : KeyFn D.C) (o : Owner D.C) (b : Batch) (nonce : Bits) (given : Nat → Coins (trio D.C))

theorem noCoin_preSign (C : Ctx) (k pk r iv) : NoCoin (C.preSign k pk r iv) := by
  have h (t x n) : NoCoin (C.hash t x n) := fun _ => trivial
  refine (h _ _ _).bind fun _ => (h _ _ _).bind fun _ => NoCoin.bind ?_ fun _ => ((noCoin_mapList (fun _ => h _ _ _) _).bind fun _ => h _ _ _).bind fun _ =>
    (noCoin_mapList (fun _ => (h _ _ _).bind fun _ => (h _ _ _).bind fun _ => noCoin_pure _) _).bind fun _ =>
      (h _ _ _).bind fun _ => (h _ _ _).bind fun _ => noCoin_pure _
  unfold Ctx.uhash; split
  · trivial
  · exact h _ _ _

theorem fresh_expect (k pk f) :
    ((Static.hashing (G := trio D.C) (D.C.freshPresig k pk)).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect f =
      avg fun r => avg fun iv => f (withHash D.H (D.C.preSign k pk r iv)) := by
  have e (p : Prog D.C.O D.C.Presig) :
      ((Static.hashing (G := trio D.C) p).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect f = Thr.ex D.H p f := by
    rw [Static.hashing, lift_lift]; rfl
  rw [e]
  simp only [Ctx.freshPresig, bind_eq, Thr.ex_bind, (Thr.samples_bits _).ex, Thr.ex_val D.H (noCoin_preSign D.C _ _ _ _), withHash_eq]

theorem expandAll_lift (ses : Session) (l : List Party) (c : Vector (Coins (trio D.C)) 3) :
    (Static.expandAll D.setup (withHash D.H (D.C.label o.pk)) (ses.sid D.C) l c).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ) =
      .pure (Vector.ofFn fun i : Party => if i ∈ l then D.coinsOf κ o ses i else c[i]) := by
  induction l generalizing c with
  | nil => exact congrArg Prog.pure (Vector.ext fun i h => by simp)
  | cons a l ih =>
    refine (ih (c.set a (D.coinsOf κ o ses a))).trans (congrArg (fun f => Prog.pure (Vector.ofFn f)) (funext fun i => ?_))
    by_cases h : i = a
    · simp [h]
    · simp [h, Fin.val_ne_of_ne (Ne.symm h)]

def coinsAt (j : Nat) : Vector (Coins (trio D.C)) 3 :=
  Vector.ofFn fun i : Party => if i ∈ b.signers ∧ D.corrupt ≠ some i then D.coinsOf κ o ⟨b, nonce, j⟩ i else given j

def preOf (k : D.C.Key) (z : Draw D.C) : D.C.Presig := withHash D.H (D.C.preSign k o.pk z.1 z.2.1)

def answer : Option D.C.Key → Nat × Draw D.C → Static.Opened (trio D.C)
  | none, x => .aborted x.2.2.1
  | some k, x => .ok (blobOf b (preOf D o k x.2) (coinsAt D κ o b nonce given x.1) x.2.2.2.1 x.2.2.2.2.1)
      ((trio D.C).plus (preOf D o k x.2).a x.2.2.2.2.2)

def store : Option D.C.Key → Static.State (trio D.C) → Nat × Draw D.C → Static.State (trio D.C)
  | none, t, _ => t
  | some k, t, x => { t with sessions := (Session.sid ⟨b, nonce, x.1⟩ D.C, preOf D o k x.2, coinsAt D κ o b nonce given x.1) :: t.sessions }

theorem presign_expect {n j} {t : Static.State (trio D.C)} (h : t.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = none)
    (f : Static.Opened (trio D.C) × Static.State (trio D.C) → Rat) :
    (D.fixedOracles κ o (.presign n (Session.sid ⟨b, nonce, j⟩ D.C) (.replicate _ (given j))) t).expect f =
      avg fun z : Draw D.C => f (answer D κ o b nonce given (t.checks.getD n none) (j, z), store D κ o b nonce given (t.checks.getD n none) t (j, z)) := by
  have ⟨_, _, f1, f2, f3, _⟩ := batch_facts b
  have wf : (Session.sid ⟨b, nonce, j⟩ D.C).wellFormed = true := decide_eq_true ⟨f1, f2, f3⟩
  rw [Scenario.fixedOracles, Static.oracles, ite_eq_right (by simp [h, wf])]
  cases t.checks.getD n none with
  | none =>
    simp only [bind_eq, pure_eq, lift_bind, lift_pure, lift_bits, expect_bind, expect_pure, expect_bits, avg_prod, answer, store, avg_const]
  | some k =>
    have c : (Vector.ofFn fun i : Party => if i ∈ (Session.sid ⟨b, nonce, j⟩ D.C).signers.filter (· ∉ D.setup.corrupt)
        then D.coinsOf κ o ⟨b, nonce, j⟩ i else (Vector.replicate 3 (given j))[i]) = coinsAt D κ o b nonce given j := by
      simp [coinsAt, Session.sid, Scenario.setup]
    have u1 (m) (g : Vector D.C.K m → Rat) : ((vec GF.random m).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect g = avg g := by
      rw [((samples_random _).vec m).lift, ((samples_random _).vec m).unif]
    have u2 (m l) (g : Vector (Vector D.C.K m) l → Rat) :
        ((vec (vec GF.random m) l).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect g = avg g := by
      rw [(((samples_random _).vec m).vec l).lift, (((samples_random _).vec m).vec l).unif]
    simp only [Static.maskedShares, bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, expect_pure, fresh_expect,
      (expandAll_lift D κ o ⟨b, nonce, j⟩ _ _).trans (congrArg _ c), u1, u2, avg_prod, answer, store, preOf, blobOf]
    rfl

theorem store_same (key t x) : (store D κ o b nonce given key t x).checks = t.checks ∧
    (store D κ o b nonce given key t x).votes = t.votes ∧ (store D κ o b nonce given key t x).signed = t.signed := by
  cases key <;> exact ⟨rfl, rfl, rfl⟩

theorem store_other (key t x) {sid} (h : sid ≠ Session.sid ⟨b, nonce, Prod.fst x⟩ D.C) :
    (store D κ o b nonce given key t x).sessions.lookup sid = t.sessions.lookup sid := by
  cases key with
  | none => rfl
  | some k => rw [store, List.lookup_cons, beq_false_of_ne h]

theorem sid_ne {C i j} (h : i ≠ j) : Session.sid ⟨b, nonce, i⟩ C ≠ Session.sid ⟨b, nonce, j⟩ C :=
  fun e => h (congrArg Session.index (Session.sid_inj e))

theorem sessions_expect {n key} {js : List Nat} (nd : js.Nodup) {t : Static.State (trio D.C)} (hk : t.checks.getD n none = key)
    (h : ∀ j ∈ js, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = none) (f) :
    ((mapList (β := Static.Opened (trio D.C)) (fun j => ask (S := D.Ideal) (.presign n (Session.sid ⟨b, nonce, j⟩ D.C) (.replicate _ (given j))))
      js).simulate (D.fixedOracles κ o) t).expect f = mean js.length fun zs =>
        f ((js.zip zs).map (answer D κ o b nonce given key), (js.zip zs).foldl (store D κ o b nonce given key) t) := by
  induction js generalizing t f with
  | nil => rfl
  | cons j js ih =>
    rw [List.nodup_cons] at nd
    rw [mapList, simulate_bind, expect_bind]
    erw [simulate_ask]
    refine (presign_expect D κ o b nonce given (h j (.head _)) _).trans (avg_congr fun z => ?_)
    simp only [hk, simulate_bind, expect_bind, simulate_pure, expect_pure]
    exact ih nd.2 (by rw [(store_same ..).1, hk])
      (fun i hi => (store_other _ _ _ _ _ _ _ _ _ (sid_ne b nonce fun e : i = j => nd.1 (e ▸ hi))).trans (h i (.tail _ hi))) _

theorem stored (key) {t : Static.State (trio D.C)} (h : ∀ j, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = none) (z : Nat → Draw D.C) (n) :
    ∀ t', t' = ((range n).map fun j => (j, z j)).foldl (store D κ o b nonce given key) t →
    t'.checks = t.checks ∧ t'.votes = t.votes ∧ t'.signed = t.signed ∧ ((t.sessions.map (·.1)).Nodup → (t'.sessions.map (·.1)).Nodup) ∧
    (∀ sid, (∀ j, j < n → sid ≠ Session.sid ⟨b, nonce, j⟩ D.C) → t'.sessions.lookup sid = t.sessions.lookup sid) ∧
    ∀ k j, key = some k → j < n → t'.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = some (preOf D o k (z j), coinsAt D κ o b nonce given j) := by
  induction n with
  | zero => rintro _ rfl; exact ⟨rfl, rfl, rfl, id, fun _ _ => rfl, nofun⟩
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ t _ = u at ih
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih u rfl
    rintro _ rfl
    have ⟨b1, b2, b3⟩ := store_same D κ o b nonce given key u (n, z n)
    refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun nd => ?_, fun sid ne => ?_, fun k j e lt => ?_⟩
    · cases key with
      | none => exact a4 nd
      | some k =>
        refine List.nodup_cons.2 ⟨fun m => ?_, a4 nd⟩
        obtain ⟨x, m, e⟩ := List.mem_map.1 m
        exact bne_iff_ne.1 (List.lookup_eq_none_iff.1 ((a5 _ fun j hj => sid_ne b nonce (Nat.ne_of_gt hj)).trans (h n)) x m) e.symm
    · rw [store_other _ _ _ _ _ _ _ _ _ (ne n (by omega)), a5 _ fun j _ => ne j (by omega)]
    · by_cases l : j = n
      · rw [l, e, store, List.lookup_cons_self]
      · rw [store_other _ _ _ _ _ _ _ _ _ (sid_ne b nonce l), a6 k j e (by omega)]

theorem check_expect {shares : Vector (trio D.C).Triple 2} {x : Vector D.C.K 3}
    (hx : (trio D.C).interpolate b.first (fun p => if b.first[p] ∈ D.setup.corrupt then shares[p] else o.share b.first[p]) = x) (t)
    (f : Option D.C.K × Static.State (trio D.C) → Rat) :
    (D.fixedOracles κ o (.check b.first shares) t).expect f = avg fun ω : D.C.K => f (some (ω * (x[2] + x[1] ^ 3 + x[1] * x[0])),
      { t with checks := t.checks ++ [if ω * (x[2] + x[1] ^ 3 + x[1] * x[0]) = 0 then some x[0].val else none] }) := by
  rw [Scenario.fixedOracles, Static.oracles, ite_eq_right (not_not_intro (batch_facts b).2.2.1)]
  simp only [bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, expect_pure, (samples_random _).lift, (samples_random _).unif]
  subst hx; rfl

end Faest.Rep3.E2E.Batching
