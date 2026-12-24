import Nunatak.Engine.Keygen.Proof.Coupling.Claims
import Nunatak.Engine.Keygen.Proof.Coupling.CountsCode
/-! # The chances of a hit key and of a forged keyed hash

Each honest party takes at most ten steps in a run, and each step makes a bounded number of calls at each kind of point. So
in both games over one table, `n` runs and `q` calls of the adversary leave at most `114 n` keys and salts of the honest
pairs drawn, at most `q + 2748 n` points of the oracles, and at most `100 n` keyed hashes under keys of the honest pairs.
Each key, salt and keyed hash is uniform on `2^256` values, which bounds the chances of the two events. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α : Type}

/-! ## The calls of a step -/

/-- A mark on four kinds of points: the oracles' points, the keys of a record, the salts and the keyed hashes. -/
def marks (u y m d : Bool) : Pt G κ → Bool
  | .pub _ => u | .keys .. => y | .salt .. => m | .macRho .. => d | .macT .. => d | _ => false

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat) (u y m d : Bool)

theorem calls_at (z : Pt G κ) {o : Pt G κ → Bool} {n : ℕ} (h : (o z).toNat ≤ n) : (at' (Yb := Yb) z).Calls o n :=
  (Prog.Calls.call z).mono h

theorem calls_resolve (k : ℕ) (s : Str64) (kf : Party → Keys) (x : ACall G) :
    (resolve (κ := κ) (Yb := Yb) c k s kf x).Calls (marks u y m d)
      (weight (2 * u.toNat) (u.toNat + m.toNat) (u.toNat + d.toNat) x) := by
  cases x with
  | chain s h => exact calls_at _ (by simp only [marks, weight]; omega)
  | mark p q δ =>
    exact .ite (calls_at _ (by simp only [marks, weight]; omega)) (.map (calls_at _ (by simp only [marks, weight]; omega)))
  | digest p n x =>
    refine .ite (calls_at _ (Nat.zero_le _)) ?_
    cases n with
    | lab l => exact calls_at _ (by simp only [marks, weight]; omega)
    | derived q δ =>
      exact .bind_le (calls_at _ le_rfl) (fun _ => calls_at (n := u.toNat) _ le_rfl) (by simp only [marks, weight]; omega)
  | macRho p j x =>
    exact .ite (calls_at _ (by simp only [marks, weight]; omega)) (calls_at _ (by simp only [marks, weight]; omega))
  | macT p j x =>
    exact .ite (calls_at _ (by simp only [marks, weight]; omega)) (calls_at _ (by simp only [marks, weight]; omega))

/-- The host of a party's code in run `k`, with its weights. -/
def pricedAt (k : ℕ) (st : PState G κ) : Priced G (Pt G κ) (Pt.Seen Yb) :=
  ⟨resolve c k st.sid fun p => keysOf (known F st p), marks u y m d, _, _, _, calls_resolve c u y m d k _ _⟩

/-- A bound on the marked calls of a step at the stage `s`. -/
def stepCost (s : ℕ) : ℕ :=
  64 * (2 * u.toNat) + 4 * (u.toNat + m.toNat) + 5 * (u.toNat + d.toNat) + (if s = 3 then 3 * (u.toNat + m.toNat) else 0) +
    if s = 2 then u.toNat + y.toNat else 0

theorem calls_pStep (early : Bool) (k : ℕ) (r : Run G κ Yb) (i : Party) (ext : Over) (inbox : Outbox G κ) :
    (pStep F c expandA early k r i ext inbox).Calls (marks u y m d) (stepCost u y m d (r.party i).stage) := by
  unfold pStep; dsimp only
  split_ifs with h0 h1 h2 h3
  · trivial
  · trivial
  · unfold step₂; dsimp only; split
    · trivial
    have hd : ∀ p ss s, (derive (κ := κ) F c k p ss s).Calls (marks u y m d) 0 := fun _ _ _ =>
      .ite (calls_at _ le_rfl) trivial
    have hr : ∀ s, (readRec (G := G) (κ := κ) (Yb := Yb) early k s).Calls (marks u y m d) (0 + (y.toNat + 0)) := fun _ =>
      .bind (calls_at _ le_rfl) fun _ => .bind (calls_at _ le_rfl) fun _ =>
        .ite (.bind (b := 0) (calls_at (n := 0) _ le_rfl) fun _ => trivial) trivial
    have hc : ∀ (st : PState G κ) val, (runCode F c k st (deal st val)).Calls (marks u y m d)
        (26 * (2 * u.toNat) + 3 * (u.toNat + m.toNat)) := fun st val => (pricedAt F c u y m d k st).deal st val
    exact .bind_le (calls_at (n := u.toNat) _ le_rfl) (fun sid => .bind (hd ..) fun k₁ => .bind (hd ..) fun k₂ =>
      .ite trivial (.bind (hr sid) fun v => hc _ _)) (by simp only [stepCost, h2, if_true]; omega)
  · trivial
  · exact .bind_le (calls_at (n := 0) _ le_rfl) (fun v => (pricedAt F c u y m d k _).step _ _ ext expandA inbox)
      (by simp only [stepCost, pricedAt]; omega)

/-! ## The calls that are left -/

variable (w : ℕ → ℕ)
/-- The weights of the steps that a party may still take. -/
def partyLeft (st : PState G κ) : ℕ := if st.stopped then 0 else ∑ j ∈ Ico st.stage 10, w j
/-- The weights of the steps that the honest parties of a run may still take. -/
def runLeft (r : Run G κ Yb) : ℕ := ∑ i ∈ univ.erase c, partyLeft w (r.party i)

theorem runLeft_after {r : Run G κ Yb} {i : Party} (h : ¬ (i = c ∨ (r.party i).done)) {inbox : Outbox G κ}
    {o : Option (Outbox G κ × PState G κ)} (ho : ∀ a, o = some a → Next (r.party i) inbox a.2) (s : ℕ) :
    w (r.party i).stage + runLeft c w (r.after i s o) ≤ runLeft c w r := by
  simp only [PState.done, not_or, not_le] at h
  have hi : i ∈ univ.erase c := by simp [h.1]
  have key : ∀ st', w (r.party i).stage + partyLeft w st' ≤ partyLeft w (r.party i) →
      w (r.party i).stage + ∑ j ∈ univ.erase c, partyLeft w (update r.party i st' j) ≤ runLeft c w r := fun st' e => by
    rw [runLeft, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, update_self,
      sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
    omega
  have e : partyLeft w (r.party i) = w (r.party i).stage + ∑ j ∈ Ico ((r.party i).stage + 1) 10, w j := by
    rw [partyLeft, if_neg h.2.1, sum_eq_sum_Ico_succ_bot h.2.2]
  rcases o with _ | ⟨out, st'⟩
  · exact key _ (by rw [e]; simp [partyLeft, PState.stop])
  · have n := ho _ rfl
    exact key _ (by rw [e, partyLeft, n.stopped, if_neg h.2.1, n.stage])

theorem sum_map_set (f : α → ℕ) {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) (b : α) :
    ((l.set k b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing k with
  | nil => simp at h
  | cons x l ih =>
    cases k with
    | zero => obtain rfl : x = a := by simpa using h
              simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ k => have := ih (k := k) (by simpa using h)
                simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
theorem le_sum_map (f : α → ℕ) {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) : f a ≤ (l.map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem leaves_draw {Q : Type} {R : Q → Type} (roles : Roles) :
    Leaves (fun r : Run G κ Yb => runLeft c w r = 2 * ∑ j ∈ Ico 0 10, w j) (Run.draw (Q := Q) (R := R) roles) :=
  fun _ _ _ => by
    show ∑ i ∈ univ.erase c, ∑ j ∈ Ico 0 10, w j = _
    rw [sum_const, card_erase_of_mem (mem_univ c)]; rfl

variable [Fintype Yb] [Nonempty Yb] {A : Adversary G κ Yb} {n q : ℕ}

/-- The marked calls of the honest parties of one run. -/
def runCost : ℕ := 2 * ∑ j ∈ Ico 0 10, stepCost u y m d j

theorem calls_sim (hn : A.Calls (fun x => x matches .inr (.start _)) n) (hq : A.Calls Sum.isLeft q) :
    (A.serve (simHost F c expandA) []).Calls (marks u y m d) (runCost u y m d * n + u.toNat * q) := by
  have := calls_serve (o := marks u y m d) (h := simHost F c expandA) (Inv := fun _ => True)
    (pot := fun s => (s.map (runLeft c (stepCost u y m d))).sum) ?_ (spent_two (runCost u y m d) u.toNat hn hq) (s := []) trivial
  · simpa using this
  rintro (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) s -
  · exact ⟨u.toNat, by simp, .map (calls_at _ le_rfl), fun _ => ⟨trivial, by simp [add_comm]⟩⟩
  · exact ⟨0, Nat.zero_le _, fun _ _ _ => trivial,
      leaves_bind (leaves_draw c (stepCost u y m d) roles) fun r e => ⟨trivial, by simp [e, runCost]⟩⟩
  · simp only [simHost]; split
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rename_i r hr
    split_ifs with h
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    have l := le_sum_map (runLeft c (stepCost u y m d)) hr
    refine ⟨stepCost u y m d (r.party i).stage, ?_, .bind_le (calls_pStep ..) (fun _ => .pure _ 0) le_rfl,
      leaves_bind (leaves_pStep ..) fun o ho => ⟨trivial, ?_⟩⟩
    · have := runLeft_after c (stepCost u y m d) h (inbox := fun _ => none) (o := none) (by simp) 0
      omega
    · have := runLeft_after c (stepCost u y m d) h ho (r.party i).stage
      have := sum_map_set (runLeft c (stepCost u y m d)) hr (r.after i (r.party i).stage o)
      dsimp only; omega
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · simp only [simHost]; split
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    split_ifs
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    · exact ⟨0, Nat.zero_le _, .map (calls_at _ le_rfl), fun _ => ⟨trivial, by simp⟩⟩
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩

theorem calls_ideal (early : Bool) (hn : A.Calls (fun x => x matches .inr (.start _)) n) (hq : A.Calls Sum.isLeft q) :
    (A.serve (idealHost' F c expandA early) ([], fun _ => .init)).Calls (marks u y m d)
      (runCost u y m d * n + u.toNat * q) := by
  have := calls_serve (o := marks u y m d) (h := idealHost' F c expandA early) (Inv := fun _ => True)
    (pot := fun s => (s.1.map fun sr => runLeft c (stepCost u y m d) sr.run).sum) ?_
    (spent_two (runCost u y m d) u.toNat hn hq) (s := ([], fun _ => .init)) trivial
  · simpa using this
  rintro (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) s -
  · exact ⟨u.toNat, by simp, .map (calls_at _ le_rfl), fun _ => ⟨trivial, by simp [add_comm]⟩⟩
  · exact ⟨0, Nat.zero_le _, fun _ _ _ => trivial,
      leaves_bind (leaves_draw c (stepCost u y m d) roles) fun r e => ⟨trivial, by simp [e, runCost]⟩⟩
  · simp only [idealHost']; split
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rename_i sr hr
    by_cases h : i = c ∨ (sr.run.party i).done
    · rw [if_pos h]; exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rw [if_neg h]
    have l := le_sum_map (fun sr => runLeft c (stepCost u y m d) sr.run) hr
    have hf : (pFix F c expandA k sr (s.2 k)).Calls (marks u y m d) 0 :=
      .bind (b := 0) (calls_at (n := 0) _ le_rfl) fun _ => .bind (b := 0) (calls_at (n := 0) _ le_rfl) fun _ => trivial
    refine ⟨0 + (stepCost u y m d (sr.run.party i).stage + 0), ?_, ?_, ?_⟩
    · have := runLeft_after c (stepCost u y m d) h (inbox := fun _ => none) (o := none) (by simp) 0
      omega
    · split_ifs
      · exact .bind hf fun _ => .bind (calls_pStep ..) fun _ => trivial
      · exact .bind (.pure _ 0) fun _ => .bind (calls_pStep ..) fun _ => trivial
    · split_ifs <;>
      · refine leaves_bind (leaves_true _) fun a _ => leaves_bind (leaves_pStep ..) fun o ho => ⟨trivial, ?_⟩
        have := runLeft_after c (stepCost u y m d) h ho (sr.run.party i).stage
        have := sum_map_set (fun sr => runLeft c (stepCost u y m d) sr.run) hr
          { a.1 with run := sr.run.after i (sr.run.party i).stage o }
        dsimp only at *; omega
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · simp only [idealHost']; split
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    split_ifs
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    · exact ⟨0, Nat.zero_le _, .map (calls_at _ le_rfl), fun _ => ⟨trivial, by simp⟩⟩
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩

theorem runCost_pub : runCost true false false false = 2748 := by decide
theorem runCost_keys : runCost false true false false = 2 := by decide
theorem runCost_salt : runCost false false true false = 86 := by decide
theorem runCost_mac : runCost false false false true = 100 := by decide

/-! ## Uniform keys -/

theorem unif_str32 (x : Str32) : unif Str32 x = (2 ^ 256)⁻¹ := by
  rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem unif_rho (x : Rho) : unif Rho x = (2 ^ 256)⁻¹ := by
  rw [unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
/-- One key of a uniform record meets a value that the other keys fix with chance `2^-256`. -/
theorem mean_key (l : Lab) (f : ({j // j ≠ l} → Str32) → Str32) :
    mean (unif Keys) (fun v => ind (v l = f fun j => v j)) ≤ (2 ^ 256)⁻¹ := by
  rw [← mean_unif_congr (Equiv.funSplitAt l Str32).symm, mean_unif_prod, mean_comm]
  refine mean_le _ fun t _ => le_trans (mean_mono _ fun a _ => ind_mono fun h => ?_)
    ((mean_ind_eq _ (f t)).trans (unif_str32 _)).le
  have e : (fun j : {j // j ≠ l} => (Equiv.funSplitAt l Str32).symm (a, t) j) = t := funext fun j => by
    simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  rw [e] at h
  simpa [Equiv.funSplitAt, Equiv.piSplitAt] using h

omit [Fintype Yb] [Nonempty Yb] in
theorem encard_names (T : Table G κ Yb) : {x : HName | T x.pt ≠ none}.encard ≤
    {z | T z ≠ none ∧ marks false true false false z}.encard * 14 +
      {z | T z ≠ none ∧ marks false false true false z}.encard := by
  let g₁ : Pt G κ × Lab → HName := fun x => match x.1 with
    | .keys k s => (k, s, .lab x.2)
    | _ => (0, 0, .lab x.2)
  let g₂ : Pt G κ → HName := fun z => match z with
    | .salt k s q δ => (k, s, .derived q δ)
    | _ => (0, 0, .lab .held)
  refine (Set.encard_le_encard (t := g₁ '' ({z | T z ≠ none ∧ marks false true false false z} ×ˢ Set.univ) ∪
    g₂ '' {z | T z ≠ none ∧ marks false false true false z}) ?_).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans ?_) (Set.encard_image_le _ _)))
  · rintro ⟨k, s, l | ⟨q, δ⟩⟩ h
    · exact Or.inl ⟨(.keys k s, l), ⟨⟨h, rfl⟩, trivial⟩, rfl⟩
    · exact Or.inr ⟨.salt k s q δ, ⟨h, rfl⟩, rfl⟩
  · rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, show Fintype.card Lab = 14 from rfl]; rfl

omit [Fintype Yb] [Nonempty Yb] in
theorem val_lab (T : Table G κ Yb) (k : ℕ) (s : Str64) (l : Lab) (v : Keys) :
    HName.val (k, s, .lab l) (update T (.keys k s) (some v)) = some (v l) := by simp [HName.val]
omit [Fintype Yb] [Nonempty Yb] in
theorem val_derived (T : Table G κ Yb) (k : ℕ) (s : Str64) (q : Fin 3) (δ : Str64) (v : Str32) :
    HName.val (k, s, .derived q δ) (update T (.salt k s q δ) (some v)) = some v := by simp [HName.val]

/-- **A key of the honest pair is rarely hit.** -/
theorem hitKey_le (p : TProg G κ Yb α) (h : ∀ u y m d, p.Calls (marks u y m d) (runCost u y m d * n + u.toNat * q)) :
    mean (lawWith table p fun _ => none) (fun r => ind (HitKey r.2)) ≤
      (114 * n : ℕ) * ((q + 2 ^ 12 * n : ℕ) * (2 ^ 256)⁻¹) := by
  refine hit_le HName.pt HName.val Pt.keyOf ?_ ?_ ?_ ?_ ?_ p fun r hr => ?_
  · rintro ⟨k, s, l | ⟨q, δ⟩⟩ v v' <;> rfl
  · rintro ⟨k, s, l | ⟨q, δ⟩⟩ T T' e
    · exact congrArg (Option.map fun v : Keys => v l) e
    · exact e
  · rintro ⟨k, s, l | ⟨q, δ⟩⟩ T e
    · exact congrArg (Option.map fun v : Keys => v l) e
    · exact e
  · rintro ⟨k, s, l | ⟨q, δ⟩⟩ T x
    · exact le_trans (mean_mono _ fun v _ => ind_mono fun e => Option.some.inj ((val_lab T k s l v).symm.trans e))
        (mean_key l fun _ => x)
    · exact le_trans (mean_mono _ fun v _ => ind_mono fun e => Option.some.inj ((val_derived T k s q δ v).symm.trans e))
        ((mean_ind_eq _ x).trans (unif_str32 _)).le
  · rintro ⟨k, s, l | ⟨q, δ⟩⟩ ⟨k', s', l' | ⟨q', δ'⟩⟩ T hne e <;> cases e
    · have hl : l' ≠ l := fun e => hne (by rw [e])
      exact le_trans (mean_mono _ fun v _ => ind_mono fun e =>
        Option.some.inj ((val_lab T k s l v).symm.trans (e.symm.trans (val_lab T k s l' v)))) (mean_key l fun t => t ⟨l', hl⟩)
    · exact absurd rfl hne
  have a := encard_marked_le (h true false false false) r hr
  have b := encard_marked_le (h false true false false) r hr
  have b' := encard_marked_le (h false false true false) r hr
  rw [runCost_pub] at a; rw [runCost_keys] at b; rw [runCost_salt] at b'
  have hH : {x : HName | r.2 x.pt ≠ none}.encard ≤ (114 * n : ℕ) :=
    (encard_names r.2).trans ((add_le_add (mul_le_mul_left b 14) b').trans (by norm_cast; simp; omega))
  refine ⟨hH, (add_le_add ((Set.encard_le_encard fun z hz => ?_).trans a) hH).trans (by norm_cast; simp; omega)⟩
  refine ⟨hz.1, ?_⟩
  have := hz.2
  cases z <;> first | rfl | exact absurd rfl this

/-- The keyed hash at a point. -/
def macOf : (z : Pt G κ) → z.Val Yb → Rho ⊕ Str32
  | .macRho .., v => .inl v
  | .macT .., v => .inr v
  | _, _ => .inr 0

/-- **A keyed hash under a key of the honest pair is rarely met by another input.** -/
theorem forged_le (p : TProg G κ Yb α) {N : ℕ} (h : p.Calls (marks false false false true) N) :
    mean (lawWith table p fun _ => none) (fun r => ind (Forged r.2)) ≤ N * (N * (2 ^ 256)⁻¹) := by
  refine le_trans (mean_ind_mono _ fun r _ e => ?_) (birthday_le _ macOf (fun z x hz => ?_) p h)
  · rcases e with ⟨k, s, j, x, x', v, ne, e, e'⟩ | ⟨k, s, j, x, x', v, ne, e, e'⟩
    · exact ⟨.macRho k s j x, .macRho k s j x', v, v, by simpa using ne, rfl, rfl, e, e', rfl⟩
    · exact ⟨.macT k s j x, .macT k s j x', v, v, by simpa using ne, rfl, rfl, e, e', rfl⟩
  cases z with
  | macRho k s j v =>
    rcases x with x | x
    · exact le_trans (mean_mono _ fun v _ => ind_mono Sum.inl.inj) ((mean_ind_eq _ x).trans (unif_rho _)).le
    · exact mean_le _ fun v _ => (ind_neg (by simp [macOf])).le.trans zero_le
  | macT k s j v =>
    rcases x with x | x
    · exact mean_le _ fun v _ => (ind_neg (by simp [macOf])).le.trans zero_le
    · exact le_trans (mean_mono _ fun v _ => ind_mono Sum.inr.inj) ((mean_ind_eq _ x).trans (unif_str32 _)).le
  | _ => cases hz

/-- **The chances of the events**, for at most `n` runs and `q` calls of the oracles. -/
theorem counts (hn : A.Calls (fun x => x matches .inr (.start _)) n) (hq : A.Calls Sum.isLeft q) :
    Counts F c expandA A n q := by
  have h1 := hitKey_le _ fun u y m d => calls_sim F c expandA u y m d hn hq
  have h2 := hitKey_le _ fun u y m d => calls_ideal F c expandA u y m d false hn hq
  have h3 := forged_le _ (calls_sim F c expandA false false false true hn hq)
  rw [runCost_mac] at h3
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  gcongr
  norm_cast
  simp only [Bool.toNat_false]
  nlinarith [Nat.zero_le (n * n), Nat.zero_le (n * q)]

end Nunatak.Engine.Keygen.Couple
