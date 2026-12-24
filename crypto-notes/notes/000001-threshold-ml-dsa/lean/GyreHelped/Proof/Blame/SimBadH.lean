import GyreHelped.Proof.Blame.SimShift
/-! # Public blame, simulation: a test passes a sum that was not opened with chance at most `q^-r`

Fix one honest signer of one batch. While it has not dropped the batch, its key is uniform given all that was shown, once the
pads of its rows with a known tag move with the key, and the pads of its other rows are uniform. So a test of a sum that is
not the opened one passes with chance at most `q^-r`, and either way the signer drops the batch. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

/-- The states of the run. -/
abbrev ZH (N r : ℕ) := State N r × (Hidden × Opened)

section Slot
variable (Γ : Setting N) (b k : ℕ)

/-- The `k`-th signer of a batch. -/
def slotOf (B : Batch N r) (k : ℕ) : Option (Fin N) := B.S.toList[k]?

/-- The `k`-th signer of batch `b`, if it is honest and has not dropped the batch. -/
def liveAt (st : State N r) : Option (Fin N) :=
  st[b]?.bind fun B => (slotOf B k).bind fun v => if v ∉ Γ.C ∧ B.cert (some v) = none then some v else none

/-- Signer `v`'s tag on the row is known: every honest signer has sent the row, or `v` has taken its sum. -/
def Pin (B : Batch N r) (t : Attempt N r) (v : Fin N) (row : Row) : Prop :=
  (∀ i ∈ B.S \ Γ.C, (t.sent i row).isSome) ∨ (t.took v row).isSome

/-- For each row of an attempt on which `v`'s tag is known, what `v`'s key reads there. -/
def pinA (B : Batch N r) (t : Attempt N r) (o : Row → Option (Vec 6 Fq)) (v : Fin N) (row : Row) : Option (Vec 6 Fq) :=
  if Pin Γ B t v row then some (keyed B row (t.chalOf Γ v) ((o row).getD 0)) else none

/-- The same for each attempt of batch `b`. -/
def pins (v : Fin N) (z : ZH N r) (a : ℕ) : Row → Option (Vec 6 Fq) :=
  (find z.1 b a).elim (fun _ => none) fun p => pinA Γ p.1 p.2 (z.2.2 (b, a)) v

/-- The move of the pads that goes with the move `K` of the key: it keeps each known tag, and is `P` elsewhere. -/
def padsFor (π : ℕ → Row → Option (Vec 6 Fq)) (K : Key r) (P : ℕ → Row → Tag r) (a : ℕ) (row : Row) : Tag r :=
  (π a row).elim (P a row) fun Y => -mac K Y

/-- The move of signer `v`'s key and pads in batch `b`. -/
def mv (v : Fin N) (K : Key r) (D : ℕ → Row → Tag r) : Move2 N r :=
  (fun b' i => if b' = b ∧ i = v then K else 0, fun b' a i => if b' = b ∧ i = v then D a else 0)

/-- Moves the key of the signer, if it has not dropped the batch, and its pads with it. -/
def act (K : Key r) (P : ℕ → Row → Tag r) (z : ZH N r) : ZH N r :=
  (liveAt Γ b k z.1).elim z fun v => shZ (mv b v K (padsFor (pins Γ b v z) K P)) z

/-- The number of attempts of batch `b`. -/
def natt (st : State N r) : ℕ := (st[b]?).elim 0 fun B => B.attempts.length

/-- Pads for the first `n` attempts, and zero after them. -/
def extP {n : ℕ} (P : Fin n → Row → Tag r) (a : ℕ) : Row → Tag r := if h : a < n then P ⟨a, h⟩ else 0

/-- **The kernel**: a uniform move of the signer's key and of its pads. -/
def slotK (z : ZH N r) : PMF (ZH N r) :=
  (unif (Key r × (Fin (natt b z.1) → Row → Tag r))).map fun g => act Γ b k g.1 (extP g.2) z

theorem liveAt_sh (F : Move2 N r) (st : State N r) : liveAt Γ b k (shS F st) = liveAt Γ b k st := by
  unfold liveAt; rw [shS_get]; cases st[b]? <;> rfl

theorem natt_sh (F : Move2 N r) (st : State N r) : natt b (shS F st) = natt b st := by
  unfold natt; rw [shS_get]
  cases st[b]? with
  | none => rfl
  | some B => exact shB_att_length _ _ _

theorem pins_sh (F : Move2 N r) (v : Fin N) (z : ZH N r) : pins Γ b v (shZ F z) = pins Γ b v z := by
  funext a
  unfold pins
  show (find (shS F z.1) b a).elim _ _ = _
  rw [shS_find]
  cases find z.1 b a <;> rfl

theorem natt_act (K : Key r) (P : ℕ → Row → Tag r) (z : ZH N r) : natt b (act Γ b k K P z).1 = natt b z.1 := by
  unfold act
  cases liveAt Γ b k z.1 with
  | none => rfl
  | some v => exact natt_sh b _ _

theorem act_dead {z : ZH N r} (h : liveAt Γ b k z.1 = none) (K : Key r) (P : ℕ → Row → Tag r) : act Γ b k K P z = z := by
  unfold act; rw [h]; rfl

theorem act_live {z : ZH N r} {v : Fin N} (h : liveAt Γ b k z.1 = some v) (K : Key r) (P : ℕ → Row → Tag r) :
    act Γ b k K P z = shZ (mv b v K (padsFor (pins Γ b v z) K P)) z := by
  unfold act; rw [h]; rfl

theorem mv_add (v : Fin N) (K K' : Key r) (D D' : ℕ → Row → Tag r) :
    mv b v K D + mv b v K' D' = mv b v (K + K') (D + D') := by
  refine Prod.ext (funext fun b' => funext fun i => ?_) (funext fun b' => funext fun a => funext fun i => ?_)
  · simp only [mv, Prod.fst_add, Pi.add_apply]; split <;> simp
  · simp only [mv, Prod.snd_add, Pi.add_apply]; split <;> simp

theorem shZ_mv_congr (v : Fin N) (K : Key r) {D D' : ℕ → Row → Tag r} {z : ZH N r}
    (h : ∀ a, a < natt b z.1 → D a = D' a) : shZ (mv b v K D) z = shZ (mv b v K D') z := by
  refine Prod.ext (shS_congr fun b' B hb => shB_congr fun a t ha => funext fun i => ?_) rfl
  simp only [mv]
  split
  · rename_i e
    refine h a ?_
    rw [natt, ← e.1, hb]; exact (List.getElem?_eq_some_iff.1 ha).1
  · rfl

/-- A further move that keeps the known tags is a translation of the kernel's draw. -/
theorem shZ_act {z : ZH N r} {v : Fin N} (h : liveAt Γ b k z.1 = some v) {π : ℕ → Row → Option (Vec 6 Fq)}
    (hπ : ∀ a row Y, pins Γ b v z a row = some Y → π a row = some Y) (K : Key r) (P : ℕ → Row → Tag r)
    (g : Key r × (Fin (natt b z.1) → Row → Tag r)) :
    shZ (mv b v K (padsFor π K P)) (act Γ b k g.1 (extP g.2) z) =
      act Γ b k (g + (K, fun a : Fin (natt b z.1) => padsFor π K P a)).1
        (extP (g + (K, fun a : Fin (natt b z.1) => padsFor π K P a)).2) z := by
  rw [act_live Γ b k h, act_live Γ b k h, shZ_add, mv_add]
  refine shZ_mv_congr b v _ fun a ha => funext fun row => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, extP, dif_pos ha]
  cases e : pins Γ b v z a row with
  | none => simp only [padsFor, e, Option.elim_none, extP, dif_pos ha, Pi.add_apply]
  | some Y => simp only [padsFor, e, hπ a row Y e, Option.elim_some, mac_add_key, neg_add]

theorem mean_tsum {α : Type} (p : PMF α) (f : ℕ → α → ℝ≥0∞) :
    mean p (fun a => ∑' m, f m a) = ∑' m, mean p (f m) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem mean_split {α : Type} (p : PMF α) (n : α → ℕ) (f : α → ℝ≥0∞) :
    mean p f = ∑' m, mean p fun a => ind (n a = m) * f a := by
  rw [← mean_tsum]
  refine mean_congr _ fun a _ => ?_
  rw [tsum_eq_single (n a) fun m hm => by rw [ind_neg (Ne.symm hm), zero_mul], ind_pos rfl, one_mul]

/-- A law that each move keeps is kept by the kernel. -/
theorem mix_of_inv {X : Type} (μ : PMF (X × ZH N r))
    (h : ∀ K P, μ.map (fun v => (v.1, act Γ b k K P v.2)) = μ) :
    (μ.bind fun v => (slotK Γ b k v.2).map (v.1, ·)) = μ := by
  refine ext_mean fun f => ?_
  simp only [mean_bind, mean_map, slotK]
  rw [mean_split μ (fun v => natt b v.2.1), mean_split μ (fun v => natt b v.2.1) f]
  refine tsum_congr fun m => ?_
  calc mean μ (fun v => ind (natt b v.2.1 = m) * mean (unif (Key r × (Fin (natt b v.2.1) → Row → Tag r)))
        fun g => f (v.1, act Γ b k g.1 (extP g.2) v.2))
      = mean μ (fun v => mean (unif (Key r × (Fin m → Row → Tag r)))
          fun g => ind (natt b (act Γ b k g.1 (extP g.2) v.2).1 = m) * f (v.1, act Γ b k g.1 (extP g.2) v.2)) := by
        refine mean_congr _ fun v _ => ?_
        simp only [natt_act]
        rw [mean_mul]
        by_cases e : natt b v.2.1 = m
        · subst e; rfl
        · rw [ind_neg e, zero_mul, zero_mul]
    _ = mean (unif (Key r × (Fin m → Row → Tag r))) (fun g => mean μ
          fun v => ind (natt b (act Γ b k g.1 (extP g.2) v.2).1 = m) * f (v.1, act Γ b k g.1 (extP g.2) v.2)) :=
        mean_comm _ _ _
    _ = mean (unif (Key r × (Fin m → Row → Tag r))) (fun _ => mean μ fun v => ind (natt b v.2.1 = m) * f v) := by
        refine mean_congr _ fun g _ => ?_
        conv_rhs => rw [← h g.1 (extP g.2), mean_map]
    _ = _ := mean_const _ _
end Slot


section Plan
variable (Γ : Setting N) (b k : ℕ)

/-- The `k`-th signer of batch `b` dropped it on a sum whose tag passes its test. -/
def BadK (st : State N r) : Prop := ∃ B v, st[b]? = some B ∧ slotOf B k = some v ∧ ∃ a row c M tag,
  B.cert (some v) = some (.sum b a row c v M tag) ∧ ∀ t, B.attempts[a]? = some t → tag = sumTag B t v row c M

/-- The potential: one once the signer dropped on a passing tag, `q^-r` while it may still do so. -/
def psiK (st : State N r) : ℝ≥0∞ :=
  if BadK b k st then 1 else if st[b]? = none ∨ (liveAt Γ b k st).isSome then dq r else 0

theorem dq_le_one : dq r ≤ 1 := by
  unfold dq; exact ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num [q]))

theorem psiK_le_one (st : State N r) : psiK Γ b k st ≤ 1 := by
  unfold psiK; split_ifs
  · exact le_rfl
  · exact dq_le_one
  · exact zero_le_one

theorem not_badK_live {st : State N r} {v : Fin N} (h : liveAt Γ b k st = some v) : ¬ BadK b k st := by
  rintro ⟨B, v', hb, hs, a, row, c, M, tag, hc, -⟩
  simp only [liveAt, hb, Option.bind_some, hs] at h
  split at h
  · rename_i e; rw [hc] at e; cases e.2
  · cases h

theorem psiK_live {st : State N r} {v : Fin N} (h : liveAt Γ b k st = some v) : psiK Γ b k st = dq r := by
  unfold psiK; rw [if_neg (not_badK_live Γ b k h), if_pos (Or.inr (by simp [h]))]

theorem psiK_le_of_not_bad {st : State N r} (h : ¬ BadK b k st) : psiK Γ b k st ≤ dq r := by
  unfold psiK; rw [if_neg h]; split_ifs <;> simp

theorem psiK_dead {st : State N r} (hb : st[b]? ≠ none) (h : liveAt Γ b k st = none) :
    psiK Γ b k st = ind (BadK b k st) := by
  unfold psiK ind
  split_ifs with h1 h2
  · rfl
  · rcases h2 with h2 | h2
    · exact absurd h2 hb
    · simp [h] at h2
  · rfl

theorem psiK_act (K : Key r) (P : ℕ → Row → Tag r) (z : ZH N r) : psiK Γ b k (act Γ b k K P z).1 = psiK Γ b k z.1 := by
  cases h : liveAt Γ b k z.1 with
  | none => rw [act_dead Γ b k h]
  | some v => rw [act_live Γ b k h, psiK_live Γ b k h]; exact psiK_live Γ b k ((liveAt_sh Γ b k _ _).trans h)

/-- How a step `h` treats the signer `v` from the state `z` with its key and pads moved in any way: it drops the batch
(`Dr`), or it reads only tags that it leaves known, which `π` lists. -/
structure Plan {X : Type} (h : ZH N r → PMF (X × ZH N r)) (z : ZH N r) (v : Fin N)
    (π : ℕ → Row → Option (Vec 6 Fq)) (Dr : ZH N r → Prop) : Prop where
  mono : ∀ a row Y, pins Γ b v z a row = some Y → π a row = some Y
  drInv : ∀ K D K' P, Dr (shZ (mv b v K' (padsFor π K' P)) (shZ (mv b v K D) z)) ↔ Dr (shZ (mv b v K D) z)
  drDead : ∀ K D, Dr (shZ (mv b v K D) z) → ∀ u ∈ (h (shZ (mv b v K D) z)).support,
    u.2.1[b]? ≠ none ∧ liveAt Γ b k u.2.1 = none
  comm : ∀ K D K' P, ¬ Dr (shZ (mv b v K D) z) → h (shZ (mv b v K' (padsFor π K' P)) (shZ (mv b v K D) z)) =
    (h (shZ (mv b v K D) z)).map (shR (mv b v K' (padsFor π K' P)))
  keep : ∀ K D, ¬ Dr (shZ (mv b v K D) z) → ∀ u ∈ (h (shZ (mv b v K D) z)).support,
    liveAt Γ b k u.2.1 = some v ∧ pins Γ b v u.2 = π
  bad : (∀ K D, Dr (shZ (mv b v K D) z) → ∀ u ∈ (h (shZ (mv b v K D) z)).support, ¬ BadK b k u.2.1) ∨
    ((∀ K D, Dr (shZ (mv b v K D) z)) ∧ ∃ a row Y y, a < natt b z.1 ∧ pins Γ b v z a row ≠ some Y ∧
      ∀ K D, ∀ u ∈ (h (shZ (mv b v K D) z)).support, BadK b k u.2.1 → mac K Y + D a row = y)

variable {X : Type} {h : ZH N r → PMF (X × ZH N r)} {z : ZH N r} {v : Fin N} {π : ℕ → Row → Option (Vec 6 Fq)}
  {Dr : ZH N r → Prop}

theorem Plan.inv (p : Plan Γ b k h z v π Dr) (hv : liveAt Γ b k z.1 = some v) (K : Key r) (P : ℕ → Row → Tag r) :
    ((slotK Γ b k z).bind h).map (fun u => (u.1, act Γ b k K P u.2)) = (slotK Γ b k z).bind h := by
  refine ext_mean fun f => ?_
  simp only [mean_bind, mean_map, slotK]
  set τ : Key r × (Fin (natt b z.1) → Row → Tag r) := (K, fun a => padsFor π K P a)
  set w : Key r × (Fin (natt b z.1) → Row → Tag r) → ZH N r := fun g => act Γ b k g.1 (extP g.2) z with hw
  have hwl : ∀ g, w g = shZ (mv b v g.1 (padsFor (pins Γ b v z) g.1 (extP g.2))) z := fun g => act_live Γ b k hv _ _
  have hwt : ∀ g, w (g + τ) = shZ (mv b v K (padsFor π K P)) (w g) := fun g => (shZ_act Γ b k hv p.mono K P g).symm
  have hd : ∀ g, Dr (w (g + τ)) ↔ Dr (w g) := fun g => by rw [hwt, hwl]; exact p.drInv _ _ _ _
  have e1 : ∀ g, mean (h (w g)) (fun u => f (u.1, act Γ b k K P u.2)) =
      ind (Dr (w g)) * mean (h (w g)) f + ind (¬ Dr (w (g + τ))) * mean (h (w (g + τ))) f := fun g => by
    by_cases hD : Dr (w g)
    · rw [ind_pos hD, ind_neg (not_not.2 ((hd g).2 hD)), one_mul, zero_mul, add_zero]
      refine mean_congr _ fun u hu => ?_
      rw [hwl] at hD hu
      rw [act_dead Γ b k (p.drDead _ _ hD u hu).2]
    · rw [ind_neg hD, ind_pos fun h' => hD ((hd g).1 h'), zero_mul, one_mul, zero_add, hwt]
      rw [hwl] at hD ⊢
      rw [p.comm _ _ K P hD, mean_map]
      refine mean_congr _ fun u hu => ?_
      obtain ⟨h1, h2⟩ := p.keep _ _ hD u hu
      rw [act_live Γ b k h1, h2]; rfl
  show mean _ (fun g => mean (h (w g)) fun u => f (u.1, act Γ b k K P u.2)) = mean _ fun g => mean (h (w g)) f
  simp only [e1]
  rw [mean_add]
  have e2 := mean_unif_equiv (Equiv.addRight τ) fun g => ind (¬ Dr (w g)) * mean (h (w g)) f
  simp only [Equiv.coe_addRight] at e2
  rw [e2, ← mean_add]
  refine mean_congr _ fun g _ => ?_
  rw [← add_mul, ind_add_ind_not, one_mul]

theorem mean_slot_le {n : ℕ} (π₀ : ℕ → Row → Option (Vec 6 Fq)) {a : ℕ} (ha : a < n) {row : Row} {Y : Vec 6 Fq}
    (hY : π₀ a row ≠ some Y) (y : Tag r) :
    mean (unif (Key r × (Fin n → Row → Tag r))) (fun g => ind (mac g.1 Y + padsFor π₀ g.1 (extP g.2) a row = y)) ≤ dq r := by
  unfold dq
  rw [← card_tag]
  refine mean_ind_onto' (fun g : Key r × (Fin n → Row → Tag r) => mac g.1 Y + padsFor π₀ g.1 (extP g.2) a row)
    (fun g g' => ?_) (fun y => ?_) y
  · cases e : π₀ a row with
    | none => simp only [padsFor, e, Option.elim_none, extP, dif_pos ha, Prod.fst_add, Prod.snd_add, mac_add_key,
        Pi.add_apply]; abel
    | some Y' => simp only [padsFor, e, Option.elim_some, Prod.fst_add, mac_add_key]; abel
  · cases e : π₀ a row with
    | none =>
      refine ⟨(0, fun _ _ => y), ?_⟩
      have : mac (0 : Key r) Y = 0 := by funext l; simp [mac]
      simp only [padsFor, e, Option.elim_none, extP, dif_pos ha, this, zero_add]
    | some Y' =>
      have hne : Y - Y' ≠ 0 := sub_ne_zero.2 fun h => hY (by rw [e, h])
      obtain ⟨K, hK⟩ := mac_onto hne y
      refine ⟨(K, 0), ?_⟩
      simp only [padsFor, e, Option.elim_some]
      rw [← hK, mac_sub, sub_eq_add_neg]

theorem Plan.psi (p : Plan Γ b k h z v π Dr) (hv : liveAt Γ b k z.1 = some v) :
    mean ((slotK Γ b k z).bind h) (fun u => psiK Γ b k u.2.1) ≤ dq r := by
  simp only [mean_bind, mean_map, slotK, act_live Γ b k hv]
  rcases p.bad with hb | ⟨hD, a, row, Y, y, ha, hY, hb⟩
  · refine mean_le _ fun g _ => mean_le _ fun u hu => ?_
    by_cases hD : Dr (shZ (mv b v g.1 (padsFor (pins Γ b v z) g.1 (extP g.2))) z)
    · exact psiK_le_of_not_bad Γ b k (hb _ _ hD u hu)
    · exact (psiK_live Γ b k (p.keep _ _ hD u hu).1).le
  · refine le_trans (mean_mono _ fun g _ => mean_le _ fun u hu => ?_) (mean_slot_le (pins Γ b v z) ha hY y)
    obtain ⟨h1, h2⟩ := p.drDead _ _ (hD _ _) u hu
    rw [psiK_dead Γ b k h1 h2]
    exact ind_mono (hb _ _ u hu)
end Plan

section Tools
variable {Γ : Setting N} {b k : ℕ} {st : State N r} {B B' : Batch N r} {v : Fin N}

theorem live_iff (hb : st[b]? = some B) :
    liveAt Γ b k st = some v ↔ slotOf B k = some v ∧ v ∉ Γ.C ∧ B.cert (some v) = none := by
  simp only [liveAt, hb, Option.bind_some]
  cases slotOf B k with
  | none => simp
  | some v' =>
    simp only [Option.bind_some, Option.some.injEq]
    constructor
    · intro h
      split at h
      · rename_i e; cases h; exact ⟨rfl, e⟩
      · cases h
    · rintro ⟨rfl, h⟩; rw [if_pos h]

theorem live_some (h : liveAt Γ b k st = some v) : ∃ B, st[b]? = some B := by
  cases hb : st[b]? with
  | none => simp [liveAt, hb] at h
  | some B => exact ⟨B, rfl⟩

theorem live_hon (hb : st[b]? = some B) (h : liveAt Γ b k st = some v) : v ∈ B.S \ Γ.C := by
  obtain ⟨h1, h2, -⟩ := (live_iff hb).1 h
  exact mem_sdiff.2 ⟨Finset.mem_toList.1 (List.mem_of_getElem? h1), h2⟩

theorem live_set (hb : st[b]? = some B) (h : liveAt Γ b k st = some v) (hS : B'.S = B.S)
    (hc : B'.cert (some v) = B.cert (some v)) : liveAt Γ b k (st.set b B') = some v := by
  obtain ⟨h1, h2, h3⟩ := (live_iff hb).1 h
  refine (live_iff (B := B') (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1)).2 ⟨?_, h2, hc ▸ h3⟩
  unfold slotOf at h1 ⊢; rw [hS]; exact h1

theorem find_mk {a : ℕ} {t : Attempt N r} (hb : st[b]? = some B) (ha : B.attempts[a]? = some t) :
    find st b a = some (B, t) := by
  simp only [find, hb, Option.bind_some, ha]; rfl

theorem pins_at {e : Hidden × Opened} (hb : st[b]? = some B) (a : ℕ) :
    pins Γ b v (st, e) a = (B.attempts[a]?).elim (fun _ => none) fun t => pinA Γ B t (e.2 (b, a)) v := by
  simp only [pins, find, hb, Option.bind_some]
  cases B.attempts[a]? <;> rfl

theorem pinA_congrB (hS : B'.S = B.S) (hp : B'.pub = B.pub) (t : Attempt N r) (o : Row → Option (Vec 6 Fq)) :
    pinA Γ B' t o v = pinA Γ B t o v := by
  funext row
  have h1 : Pin Γ B' t v row ↔ Pin Γ B t v row := by simp only [Pin, hS]
  have h2 : ∀ c M, keyed B' row c M = keyed B row c M := fun c M => by simp only [keyed, hS, hp]
  unfold pinA
  rw [h2]
  exact if_congr h1 rfl rfl

theorem pins_same {e e' : Hidden × Opened} (hb : st[b]? = some B) (hS : B'.S = B.S) (hp : B'.pub = B.pub)
    (ha : B'.attempts = B.attempts) (he : ∀ a, e'.2 (b, a) = e.2 (b, a)) :
    pins Γ b v (st.set b B', e') = pins Γ b v (st, e) := by
  funext a
  rw [pins_at (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1), pins_at hb, ha, he]
  simp only [pinA_congrB hS hp]

theorem pins_put {e e' : Hidden × Opened} {a : ℕ} {t t' : Attempt N r} (hf : find st b a = some (B, t))
    (hS : B'.S = B.S) (hp : B'.pub = B.pub) (ha : B'.attempts = B.attempts.set a t')
    (he : ∀ id, id ≠ (b, a) → e'.2 id = e.2 id) :
    pins Γ b v (st.set b B', e') = update (pins Γ b v (st, e)) a (pinA Γ B t' (e'.2 (b, a)) v) := by
  obtain ⟨hb, hat⟩ := find_some hf
  funext a'
  rw [pins_at (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1), ha]
  by_cases h : a' = a
  · subst h
    rw [update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hat).1]
    exact pinA_congrB hS hp _ _
  · rw [update_of_ne h, pins_at hb, List.getElem?_set_ne (Ne.symm h), he _ fun e => h (Prod.mk.inj e).2]
    simp only [pinA_congrB hS hp]

theorem pins_find {e : Hidden × Opened} {a : ℕ} {t : Attempt N r} (hf : find st b a = some (B, t)) :
    pins Γ b v (st, e) a = pinA Γ B t (e.2 (b, a)) v := by
  simp only [pins, hf]; rfl

theorem keyed_congr {row : Row} {c c' : Fin 256 → ℤ} (h : rowChal row c = rowChal row c') (M : Vec 6 Fq) :
    keyed B row c M = keyed B row c' M := by unfold keyed; rw [h]

theorem rowChal_late {row : Row} (h : row ≠ .nonce) (c c' : Fin 256 → ℤ) : rowChal row c = rowChal row c' := by
  simp only [rowChal, if_neg h]

theorem pinA_congr {t t' : Attempt N r} {o : Row → Option (Vec 6 Fq)}
    (hs : ∀ i row, (t'.sent i row).isSome = (t.sent i row).isSome) (ht : t'.took = t.took)
    (hc : t'.chalOf Γ v = t.chalOf Γ v) : pinA Γ B t' o v = pinA Γ B t o v := by
  funext row
  have h1 : Pin Γ B t' v row ↔ Pin Γ B t v row := by simp only [Pin, hs, ht]
  unfold pinA
  rw [hc]
  exact if_congr h1 rfl rfl

theorem pinA_pos {t : Attempt N r} {o : Row → Option (Vec 6 Fq)} {row : Row} (h : Pin Γ B t v row) :
    pinA Γ B t o v row = some (keyed B row (t.chalOf Γ v) ((o row).getD 0)) := if_pos h

theorem slot_put (F : Move2 N r) {e e' : Hidden × Opened} {a : ℕ} {t t' t₀ : Attempt N r} (hf : find st b a = some (B, t))
    (hv : liveAt Γ b k st = some v) (hS : B'.S = B.S) (hp : B'.pub = B.pub) (hc : B'.cert = B.cert)
    (ha : B'.attempts = (shB (F.1 b) (F.2 b) B).attempts.set a t') (he : ∀ id, id ≠ (b, a) → e'.2 id = e.2 id)
    (hs : ∀ i row, (t'.sent i row).isSome = (t₀.sent i row).isSome) (ht : t'.took = t₀.took)
    (hch : t'.chalOf Γ v = t₀.chalOf Γ v) :
    liveAt Γ b k ((shS F st).set b B') = some v ∧ pins Γ b v ((shS F st).set b B', e') =
      update (pins Γ b v (st, e)) a (pinA Γ B t₀ (e'.2 (b, a)) v) := by
  have hf' := shS_find_some F hf
  refine ⟨live_set (find_some hf').1 ((liveAt_sh Γ b k _ _).trans hv) hS (by rw [hc]; rfl), ?_⟩
  rw [pins_put (e := e) hf' hS hp ha he, show pins Γ b v (shS F st, e) = pins Γ b v (st, e) from pins_sh Γ b F v (st, e)]
  exact congrArg _ (pinA_congr (B := B) hs ht hch)

theorem mono_put {z : ZH N r} {a : ℕ} {t t' : Attempt N r} {o' : Row → Option (Vec 6 Fq)}
    (hf : find z.1 b a = some (B, t))
    (h : ∀ row, Pin Γ B t v row → Pin Γ B t' v row ∧ rowChal row (t'.chalOf Γ v) = rowChal row (t.chalOf Γ v) ∧
      o' row = z.2.2 (b, a) row) :
    ∀ a' row Y, pins Γ b v z a' row = some Y → update (pins Γ b v z) a (pinA Γ B t' o' v) a' row = some Y := by
  intro a' row Y hY
  by_cases e : a' = a
  · subst e
    rw [update_self]
    rw [show pins Γ b v z a' = pinA Γ B t (z.2.2 (b, a')) v from pins_find hf] at hY
    unfold pinA at hY ⊢
    split at hY
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := h row hp
      rw [if_pos h1, keyed_congr h2, h3]; exact hY
    · cases hY
  · rw [update_of_ne e]; exact hY

theorem mv_other {i : Fin N} (h : i ≠ v) (K : Key r) (D : ℕ → Row → Tag r) :
    (mv b v K D).1 b i = 0 ∧ ∀ a, (mv b v K D).2 b a i = 0 := by
  simp [mv, h]

theorem mac_key_zero (x : Vec 6 Fq) : mac (0 : Key r) x = 0 := by funext l; simp [mac]

theorem hx_of {π : ℕ → Row → Option (Vec 6 Fq)} {a : ℕ} {i : Fin N} {row : Row} {Y : Vec 6 Fq}
    (h : i = v → π a row = some Y) (K : Key r) (P : ℕ → Row → Tag r) :
    mac ((mv b v K (padsFor π K P)).1 b i) Y + (mv b v K (padsFor π K P)).2 b a i row = 0 := by
  by_cases e : i = v
  · simp only [mv, e, and_self, if_true, padsFor, h e, Option.elim_some, add_neg_cancel]
  · rw [(mv_other e _ _).1, (mv_other e _ _).2, mac_key_zero]; simp

theorem fix_of {π : ℕ → Row → Option (Vec 6 Fq)} {a : ℕ} {row : Row} {c : Fin 256 → ℤ} {M : Vec 6 Fq}
    (h : π a row = some (keyed B row c M)) (K : Key r) (P : ℕ → Row → Tag r) :
    Fix ((mv b v K (padsFor π K P)).1 b) ((mv b v K (padsFor π K P)).2 b a) B row c M :=
  fun _ => hx_of (fun _ => h) K P

theorem honMove_mv (hv : v ∉ Γ.C) (K : Key r) (D : ℕ → Row → Tag r) : HonMove Γ (mv b v K D) := by
  intro j hj b'
  have : j ≠ v := fun e => hv (e ▸ hj)
  simp [mv, this]

theorem drop_dead (hb : st[b]? = some B) (h : liveAt Γ b k st = some v) (x : Stmt N r) :
    (drop st b B v x).2[b]? ≠ none ∧ liveAt Γ b k (drop st b B v x).2 = none := by
  have hb' : (drop st b B v x).2[b]? = some { B with cert := update B.cert (some v) (some x) } :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1
  refine ⟨by simp [hb'], ?_⟩
  cases e : liveAt Γ b k (drop st b B v x).2 with
  | none => rfl
  | some v' =>
    obtain ⟨h1, -, h3⟩ := (live_iff hb').1 e
    have : v' = v := Option.some.inj (h1.symm.trans ((live_iff hb).1 h).1)
    subst this
    simp at h3

theorem drop_bad (hb : st[b]? = some B) (h : liveAt Γ b k st = some v) {a : ℕ} {t : Attempt N r}
    (ha : B.attempts[a]? = some t) {row : Row} {c : Fin 256 → ℤ} {M : Vec 6 Fq} {tag : Tag r}
    (hx : BadK b k (drop st b B v (.sum b a row c v M tag)).2) : tag = sumTag B t v row c M := by
  have hb' : (drop st b B v (.sum b a row c v M tag)).2[b]? =
      some { B with cert := update B.cert (some v) (some (.sum b a row c v M tag)) } :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1
  obtain ⟨B₀, v', h0, h1, a', row', c', M', tag', h2, h3⟩ := hx
  rw [hb'] at h0; cases h0
  have : v' = v := Option.some.inj (h1.symm.trans ((live_iff hb).1 h).1)
  subst this
  simp only [update_self, Option.some.injEq, Stmt.sum.injEq] at h2
  obtain ⟨-, rfl, rfl, rfl, -, rfl, rfl⟩ := h2
  exact h3 t ha

theorem drop_other (hb : st[b]? = some B) (h : liveAt Γ b k st = some v) {i : Fin N} (hi : i ≠ v) (x : Stmt N r)
    (e : Hidden × Opened) :
    liveAt Γ b k (drop st b B i x).2 = some v ∧ pins Γ b v ((drop st b B i x).2, e) = pins Γ b v (st, e) :=
  ⟨live_set hb h rfl (update_of_ne (fun e => hi (Option.some.inj e).symm) _ _), pins_same hb rfl rfl rfl fun _ => rfl⟩

variable {s₁ : Vec 5 Fq} {t : Attempt N r} {X : Row → Vec 6 Fq} {o : Row → Option (Vec 6 Fq)}

/-- A row on which the signer's tag is known is opened. -/
theorem pin_open (hA : AttH Γ s₁ B.S t X o) (hJ : ∀ i, (t.sent i .mask).isSome → (o .mask).isSome)
    (hv : v ∈ B.S \ Γ.C) {row : Row} (h : Pin Γ B t v row) : (o row).isSome := by
  rcases h with h | h
  · cases row with
    | digits => rw [hA.digits, if_pos h]; rfl
    | nonce => obtain ⟨c, -, e, -⟩ := hA.nonce h; rw [e]; rfl
    | rounding => obtain ⟨c, -, -, e, -⟩ := hA.nonce fun i hi => (hA.sentPair i).2 (h i hi); rw [e]; rfl
    | mask => exact hJ v (h v hv)
  · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 h
    rw [hA.took v row M hM]; rfl

theorem pinA_ne (hA : AttH Γ s₁ B.S t X o) (hJ : ∀ i, (t.sent i .mask).isSome → (o .mask).isSome)
    (hv : v ∈ B.S \ Γ.C) {row : Row} {c : Fin 256 → ℤ} (hc : rowChal row c = rowChal row (t.chalOf Γ v)) {M : Vec 6 Fq}
    (hM : o row ≠ some M) : pinA Γ B t o v row ≠ some (keyed B row c M) := by
  unfold pinA
  split
  · rename_i hp
    obtain ⟨M', hM'⟩ := Option.isSome_iff_exists.1 (pin_open hA hJ hv hp)
    rw [hM', keyed_congr hc]
    intro e
    have := Option.some.inj e
    simp only [keyed, Option.getD_some, sub_left_inj] at this
    exact hM (this ▸ hM')
  · exact fun e => nomatch e

/-- Before a signer has taken the digits, no later row has a known tag. -/
theorem not_pin_late (hA : AttH Γ s₁ B.S t X o) {i : Fin N} (hi : i ∈ B.S \ Γ.C) (hn : t.took i .digits = none)
    {row : Row} (hr : row ≠ .digits) : ¬ Pin Γ B t v row := by
  have hno : ¬ (t.sent i .nonce).isSome := fun h => by simpa [hn] using (hA.sentNonce i).1 h
  have hshut := hA.shut fun h => hno (h i hi)
  rintro (h | h)
  · cases row with
    | digits => exact hr rfl
    | nonce => exact hno (h i hi)
    | rounding => exact hno ((hA.sentPair i).2 (h i hi))
    | mask => simpa [hn] using hA.tookNonce i (hA.sentMask i (h i hi))
  · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 h
    have := hA.took v row M hM
    cases row with
    | digits => exact hr rfl
    | nonce => rw [hshut.1] at this; cases this
    | rounding => rw [hshut.2.1] at this; cases this
    | mask => rw [hshut.2.2] at this; cases this
end Tools

section Plans
variable {Γ : Setting N} (A : Mat) {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) {b k : ℕ} {v : Fin N}

theorem plan_neutral {X : Type} {h : ZH N r → PMF (X × ZH N r)} {z : ZH N r}
    (hc : ∀ K D K' D', h (shZ (mv b v K' D') (shZ (mv b v K D) z)) = (h (shZ (mv b v K D) z)).map (shR (mv b v K' D')))
    (hk : ∀ K D, ∀ u ∈ (h (shZ (mv b v K D) z)).support,
      liveAt Γ b k u.2.1 = some v ∧ pins Γ b v u.2 = pins Γ b v (shZ (mv b v K D) z)) :
    Plan Γ b k h z v (pins Γ b v z) fun _ => False where
  mono := fun _ _ _ h => h
  drInv := fun _ _ _ _ => Iff.rfl
  drDead := fun _ _ h => h.elim
  comm := fun K D K' P _ => hc K D K' _
  keep := fun K D _ u hu => ⟨(hk K D u hu).1, (hk K D u hu).2.trans (pins_sh Γ b _ v z)⟩
  bad := Or.inl fun _ _ h => h.elim

theorem law_comm {β γ : Type} {p : Plain β} {p' : Plain γ} {f : β → γ} (h : p' = f <$> p) : law p' = (law p).map f := by
  rw [h, LowerBounds.Exact.law_map]

variable {st : State N r} {e : Hidden × Opened} {a : ℕ} {B : Batch N r} {t : Attempt N r}

theorem sentE_other (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ)
    (e : Hidden × Opened) (id' : ℕ × ℕ) (h : id' ≠ id) : (sentE Γ s₁ id B t j row c e).2 id' = e.2 id' := by
  unfold sentE; split
  · exact openRow_ne id id' h _ _ _ _
  · rfl

theorem sentE_late {row : Row} (hr : row = .rounding ∨ row = .mask) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r)
    (j : Fin N) (c : Fin 256 → ℤ) (e : Hidden × Opened) : sentE Γ s₁ id B t j row c e = e := by
  unfold sentE
  rcases hr with rfl | rfl <;> simp only [openRow, ite_self]

theorem sentE_last {id : ℕ × ℕ} {j : Fin N} {row : Row} {c : Fin 256 → ℤ} (h : IsLast Γ B t j row) :
    ((sentE Γ s₁ id B t j row c e).2 id row).getD 0 = lastX Γ s₁ id t.d row c e := by
  unfold sentE; rw [if_pos h]; rfl

theorem plan_first (hz : InvH Γ sh s₁ (st, e)) (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t))
    {j : Fin N} {β : Binding} (h : Due1 Γ B t a j β) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.first b a j)) z)) (st, e) v
      (update (pins Γ b v (st, e)) a (pinA Γ B (post1 t j β 0) ((sentE Γ s₁ (b, a) B t j .digits 0 e).2 (b, a)) v))
      fun _ => False := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hz.1 b B hb).att a t ha
  have hvS := live_hon hb hv
  have hs : ∀ m i row, (post1 t j β m).sent i row = if i = j ∧ row = .digits then some m else t.sent i row :=
    fun m i row => send_sent t j .digits m i row
  have hjn : ¬ (t.sent j .digits).isSome := fun h' => by simpa [h.2.2.2.1] using (hA.sentDigits j).1 h'
  refine ⟨mono_put (z := (st, e)) hf fun row hp => ⟨?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl, fun _ _ h => h.elim,
    fun K D K' P _ => law_comm (comm_first Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β) (by exact h) fun hl => ?_),
    fun K D _ => leaves_law' ?_, Or.inl fun _ _ h => h.elim⟩
  · rcases hp with hp | hp
    · refine Or.inl fun i hi => ?_
      rw [hs]; split
      · rfl
      · exact hp i hi
    · exact Or.inr hp
  · by_cases hr : row = .nonce
    · subst hr
      have hu : (t.under v).isSome := by
        rcases hp with hp | hp
        · exact hA.sent_under (hp v hvS)
        · exact hA.took_under hp
      have hne : v ≠ j := fun e' => by rw [e', h.2.2.2.1] at hu; cases hu
      simp only [Attempt.chalOf, post1, update_of_ne hne]; rfl
    · exact rowChal_late hr _ _
  · show (sentE Γ s₁ (b, a) B t j .digits 0 e).2 (b, a) row = e.2 (b, a) row
    unfold sentE
    split
    · by_cases hr : row = .digits
      · subst hr
        exfalso
        rcases hp with hp | hp
        · exact hjn (hp j h.2.1)
        · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hp
          have h1 := hA.took v _ M hM
          rw [hA.digits] at h1
          split at h1
          · rename_i hall; exact hjn (hall j h.2.1)
          · cases h1
      · simp only [openRow, update_self, update_of_ne hr]
    · rfl
  · refine fix_of (B := B) ?_ K' P
    have hl' : IsLast Γ B t j .digits := hl
    rw [update_self]
    have hp : Pin Γ B (post1 t j β 0) v .digits :=
      Or.inl ((all_sent_iff (t' := post1 t j β 0) (by rw [hs]; simp) fun i hi => by rw [hs]; simp [hi]).2 hl')
    rw [pinA_pos hp, sentE_last hl',
      keyed_congr (rowChal_late (by decide) _ 0)]
    rfl
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.first b a j)) (shS (mv b v K D) st, e))
    rw [first_eq Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (by exact h)]
    refine leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp => ?_
    have hp' : p.2 = sentE Γ s₁ (b, a) B t j .digits 0 e := hp
    show liveAt Γ b k _ = some v ∧ pins Γ b v (_, p.2) = _
    rw [hp']
    exact slot_put _ hf hv rfl rfl rfl rfl (fun id hid => sentE_other _ _ _ _ _ _ _ id hid)
      (fun i row => (congrArg Option.isSome (hs p.1 i row)).trans (by rw [hs]; split <;> rfl)) rfl rfl
end Plans

section Plans2
variable {Γ : Setting N} (A : Mat) {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) {b k : ℕ} {v : Fin N} {st : State N r} {e : Hidden × Opened} {a : ℕ} {B : Batch N r}
  {t : Attempt N r}

theorem sumTag_mv (K : Key r) (D : ℕ → Row → Tag r) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) v row c M =
      sumTag B t v row c M + (mac K (keyed B row c M) + D a row) := by
  rw [sumTag_sh]; simp only [mv, and_self, if_true]

theorem sumTag_mv_other {i : Fin N} (hi : i ≠ v) (K : Key r) (D : ℕ → Row → Tag r) (row : Row) (c : Fin 256 → ℤ)
    (M : Vec 6 Fq) : sumTag (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i row c M =
      sumTag B t i row c M := sumTag_sh_zero _ (mv_other hi K D).1 (mv_other hi K D).2 row c M

/-- The tag `y` fails signer `i`'s test of the sum `M` in attempt `a`. -/
def TagFails (b a : ℕ) (i : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) (y : Tag r) (z : ZH N r) : Prop :=
  ∃ B t, find z.1 b a = some (B, t) ∧ y ≠ sumTag B t i row c M

theorem fails_iff {z : ZH N r} (hf : find z.1 b a = some (B, t)) {i : Fin N} {row : Row} {c : Fin 256 → ℤ}
    {M : Vec 6 Fq} {y : Tag r} : TagFails b a i row c M y z ↔ y ≠ sumTag B t i row c M :=
  ⟨fun ⟨B', t', h, h'⟩ => by rw [hf] at h; cases h; exact h', fun h => ⟨B, t, hf, h⟩⟩

theorem fails_sh {π : ℕ → Row → Option (Vec 6 Fq)} {z : ZH N r} (hf : find z.1 b a = some (B, t)) {i : Fin N} {row : Row}
    {c : Fin 256 → ℤ} {M : Vec 6 Fq} {y : Tag r} (h : i = v → π a row = some (keyed B row c M)) (K : Key r)
    (P : ℕ → Row → Tag r) : TagFails b a i row c M y (shZ (mv b v K (padsFor π K P)) z) ↔ TagFails b a i row c M y z := by
  rw [fails_iff hf, fails_iff (z := shZ _ z) (shS_find_some _ hf), sumTag_sh, hx_of h, add_zero]

theorem natt_lt (hf : find st b a = some (B, t)) : a < natt b st := by
  obtain ⟨hb, ha⟩ := find_some hf
  rw [natt, hb]; exact (List.getElem?_eq_some_iff.1 ha).1

/-- The attempt after round 2. -/
def post2 (t : Attempt N r) (i : Fin N) (E : Vec 6 Fq) (m₂ m₃ : Msg N r) : Attempt N r :=
  ((t.take i .digits E).send i .nonce m₂).send i .rounding m₃

theorem plan_second (hz : InvH Γ sh s₁ (st, e)) (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t))
    {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding} (h : Due2 B t i s₀ β s) (hacc : e.2 (b, a) .digits = some s.1)
    (hi : i ≠ v → s.2 = sumTag B t i .digits 0 s.1) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.second b a i s₀)) z)) (st, e) v
      (update (pins Γ b v (st, e)) a (pinA Γ B (post2 t i s.1 0 0)
        ((sentE Γ s₁ (b, a) B (t.take i .digits s.1) i .nonce ((t.take i .digits s.1).chalOf Γ i) e).2 (b, a)) v))
      (TagFails b a i .digits 0 s.1 s.2) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hB := hz.1 b B hb
  have hA := hB.att a t ha
  have hvS := live_hon hb hv
  have hiS : i ∈ B.S \ Γ.C := hA.under i (by simp [h.1])
  have hs : ∀ m₂ m₃ j row, (post2 t i s.1 m₂ m₃).sent j row = if j = i ∧ row = .rounding then some m₃ else
      if j = i ∧ row = .nonce then some m₂ else t.sent j row := fun m₂ m₃ j row => by
    unfold post2; rw [send_sent, send_sent]; rfl
  have ho : (sentE Γ s₁ (b, a) B (t.take i .digits s.1) i .nonce ((t.take i .digits s.1).chalOf Γ i) e).2 (b, a) .digits =
      e.2 (b, a) .digits := by
    unfold sentE; split
    · simp only [openRow, update_self]
    · rfl
  have hπ : i = v → update (pins Γ b v (st, e)) a (pinA Γ B (post2 t i s.1 0 0)
      ((sentE Γ s₁ (b, a) B (t.take i .digits s.1) i .nonce ((t.take i .digits s.1).chalOf Γ i) e).2 (b, a)) v) a .digits =
      some (keyed B .digits 0 s.1) := fun e' => by
    subst e'
    have hp : Pin Γ B (post2 t i s.1 0 0) i .digits := Or.inr (by
      show ((t.take i .digits s.1).took i .digits).isSome; rw [take_took]; simp)
    rw [update_self, pinA_pos hp, ho, hacc, keyed_congr (rowChal_late (by decide) _ 0)]; rfl
  have hiv : ∀ K D, TagFails b a i .digits 0 s.1 s.2 (shZ (mv b v K D) (st, e)) → i = v := fun K D hD => by
    by_contra hne
    rw [fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf), sumTag_mv_other hne] at hD
    exact hD (hi hne)
  have hdrop : ∀ K D, TagFails b a i .digits 0 s.1 s.2 (shZ (mv b v K D) (st, e)) →
      hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS (mv b v K D) st, e) = _ := fun K D hD =>
    second_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (s := s) (by exact h)
      fun h' => (fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)).1 hD h'.1
  have hpass : ∀ K D, ¬ TagFails b a i .digits 0 s.1 s.2 (shZ (mv b v K D) (st, e)) → s.2 = sumTag
      (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i .digits 0 s.1 := fun K D hD => by
    by_contra hne
    exact hD ((fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)).2 hne)
  refine ⟨mono_put (z := (st, e)) hf fun row hp => ?_,
    fun K D K' P => fails_sh (z := shZ _ (st, e)) (shS_find_some _ hf) hπ K' P, fun K D hD => leaves_law' ?_,
    fun K D K' P hD => law_comm (comm_second Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β) (s := s) (by exact h)
      ⟨hpass K D hD, hacc⟩ (hx_of hπ K' P) (fun hl => ?_) fun m hl => ?_),
    fun K D hD => leaves_law' ?_, Or.inl fun K D hD => leaves_law' ?_⟩
  · by_cases hr : row = .digits
    · subst hr
      refine ⟨?_, rowChal_late (by decide) _ _, ho⟩
      rcases hp with hp | hp
      · exact Or.inl fun j hj => by rw [hs]; simpa using hp j hj
      · refine Or.inr ?_
        show ((t.take i .digits s.1).took v .digits).isSome
        rw [take_took]; split
        · rfl
        · exact hp
    · exact absurd hp (not_pin_late hA hiS h.2.2.2 hr)
  · have e' := hiv K D hD
    subst e'
    show Leaves _ (hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS (mv b i K D) st, e))
    rw [hdrop K D hD]
    exact drop_dead (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) _
  · refine fix_of (B := B) ?_ K' P
    have hl' : IsLast Γ B (t.take i .digits s.1) i .nonce := hl
    have hp : Pin Γ B (post2 t i s.1 0 0) v .nonce :=
      Or.inl ((all_sent_iff (t := t) (t' := post2 t i s.1 0 0) (by rw [hs]; simp) fun j hj => by rw [hs]; simp [hj]).2 hl')
    have hc : (post2 t i s.1 0 0).chalOf Γ v = (t.take i .digits s.1).chalOf Γ i := by
      by_cases e' : v = i
      · subst e'; rfl
      · have hsv : (t.sent v .nonce).isSome := hl' v (mem_sdiff.2 ⟨mem_erase.2 ⟨e', (mem_sdiff.1 hvS).1⟩, (mem_sdiff.1 hvS).2⟩)
        obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 ((hA.sentNonce v).1 hsv)
        refine chal_eq (t := t.take i .digits s.1) hB.order (hB.bound a t ha) hA.under (hA.sent_under hsv)
          (by show (t.under i).isSome; simp [h.1]) ?_
        rw [take_took, take_took, if_neg (by simp [e']), if_pos ⟨rfl, rfl⟩, hE, hA.took_digits hE,
          hA.open_digits hacc]
    rw [update_self, pinA_pos hp, sentE_last hl', hc]; rfl
  · refine fix_of (B := B) ?_ K' P
    have hl' : IsLast Γ B ((t.take i .digits s.1).send i .nonce m) i .rounding := hl
    have hp : Pin Γ B (post2 t i s.1 0 0) v .rounding :=
      Or.inl ((all_sent_iff (t := (t.take i .digits s.1).send i .nonce m) (t' := post2 t i s.1 0 0) (by rw [hs]; simp)
        fun j hj => by rw [hs, send_sent]; simp [hj, take_sent]).2 hl')
    rw [update_self, pinA_pos hp, keyed_congr (rowChal_late (by decide) _ ((t.take i .digits s.1).chalOf Γ i))]; rfl
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS (mv b v K D) st, e))
    rw [second_pass Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (s := s) (by exact h) ⟨hpass K D hD, hacc⟩]
    refine leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp =>
      leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p' hp' => ?_
    rw [sentE_late (Or.inl rfl)] at hp'
    have hp'' : p'.2 = sentE Γ s₁ (b, a) B (t.take i .digits s.1) i .nonce ((t.take i .digits s.1).chalOf Γ i) e :=
      hp'.trans hp
    show liveAt Γ b k _ = some v ∧ pins Γ b v (_, p'.2) = _
    rw [hp'']
    exact slot_put _ hf hv rfl rfl rfl rfl (fun id hid => sentE_other _ _ _ _ _ _ _ id hid)
      (fun j row => (congrArg Option.isSome (hs p.1 p'.1 j row)).trans (by rw [hs]; split_ifs <;> rfl)) rfl rfl
  · have e' := hiv K D hD
    subst e'
    show Leaves _ (hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS (mv b i K D) st, e))
    rw [hdrop K D hD]
    obtain ⟨hb', ha'⟩ := find_some (shS_find_some (mv b i K D) hf)
    exact fun hx => (fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)).1 hD
      (drop_bad hb' ((liveAt_sh Γ b k _ _).trans hv) ha' hx)

theorem plan_second_shut (hz : InvH Γ sh s₁ (st, e)) (hJ : ∀ i, (t.sent i .mask).isSome → (e.2 (b, a) .mask).isSome)
    (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t)) {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    (h : Due2 B t v s₀ β s) (hacc : e.2 (b, a) .digits ≠ some s.1) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.second b a v s₀)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => True := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hz.1 b B hb).att a t ha
  have hdrop : ∀ K D, hP Γ A sh s₁ up (.inr (.second b a v s₀)) (shS (mv b v K D) st, e) = _ := fun K D =>
    second_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (s := s) (by exact h) fun h' => hacc h'.2
  refine ⟨fun _ _ _ h => h, fun _ _ _ _ => Iff.rfl, fun K D _ => leaves_law' ?_, fun _ _ _ _ h => absurd trivial h,
    fun _ _ h => absurd trivial h, Or.inr ⟨fun _ _ => trivial, a, .digits, keyed B .digits 0 s.1,
      s.2 - sumTag B t v .digits 0 s.1, natt_lt hf, ?_, fun K D => leaves_law' ?_⟩⟩
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.second b a v s₀)) (shS (mv b v K D) st, e))
    rw [hdrop K D]
    exact drop_dead (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) _
  · rw [pins_find hf]
    exact pinA_ne hA hJ (live_hon hb hv) (rowChal_late (by decide) _ _) hacc
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.second b a v s₀)) (shS (mv b v K D) st, e))
    rw [hdrop K D]
    obtain ⟨hb', ha'⟩ := find_some (shS_find_some (mv b v K D) hf)
    intro hx
    have := drop_bad hb' ((liveAt_sh Γ b k _ _).trans hv) ha' hx
    rw [sumTag_mv] at this
    rw [this]; abel

theorem plan_second_other (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t)) {i : Fin N} (hi : i ≠ v)
    {s₀ s : Vec 6 Fq × Tag r} {β : Binding} (h : Due2 B t i s₀ β s)
    (hp : ¬ (s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1)) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.second b a i s₀)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => False := by
  have hp' : ∀ K D, ¬ (s.2 = sumTag (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i
      .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1) := fun K D => by rw [sumTag_mv_other hi]; exact hp
  refine plan_neutral (fun K D K' D' => law_comm (comm_second_drop Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β)
    (s := s) (by exact h) (hp' K D) (mv_other hi _ _).1 (mv_other hi _ _).2)) fun K D => leaves_law' ?_
  show Leaves _ (hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS (mv b v K D) st, e))
  rw [second_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (s := s) (by exact h) (hp' K D)]
  exact drop_other (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) hi _ e
end Plans2

section Plans3
variable {Γ : Setting N} (A : Mat) {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) {b k : ℕ} {v : Fin N} {st : State N r} {e : Hidden × Opened} {a : ℕ} {B : Batch N r}
  {t : Attempt N r}

/-- The attempt after round 3 passes its tests. -/
def post3 (Γ : Setting N) (t : Attempt N r) (i : Fin N) (E M₂ M₃ : Vec 6 Fq) : Attempt N r :=
  if Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E M₂ M₃) then
    ((t.take i .nonce M₂).take i .rounding M₃).send i .mask 0
  else (t.take i .nonce M₂).take i .rounding M₃

theorem stmt3_bad (hb : st[b]? = some B) (hv : liveAt Γ b k st = some v) (ha : B.attempts[a]? = some t)
    {s₂ s₃ : Vec 6 Fq × Tag r} (hx : BadK b k (drop st b B v (stmt3 Γ b a B t v s₂ s₃)).2) :
    s₂.2 = sumTag B t v .nonce (t.chalOf Γ v) s₂.1 ∧ s₃.2 = sumTag B t v .rounding (t.chalOf Γ v) s₃.1 := by
  unfold stmt3 at hx
  split at hx
  · rename_i h₂
    refine ⟨h₂, (drop_bad hb hv ha hx).trans ?_⟩
    simp only [sumTag, rowChal_late (show Row.rounding ≠ .nonce by decide) 0 (t.chalOf Γ v)]
  · rename_i h₂; exact absurd (drop_bad hb hv ha hx) h₂

theorem plan_third (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t))
    {i : Fin N} {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding} {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃)
    (hacc : e.2 (b, a) .nonce = some s₂.1 ∧ e.2 (b, a) .rounding = some s₃.1)
    (hi : i ≠ v → s₂.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂.1 ∧ s₃.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃.1) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) z)) (st, e) v
      (update (pins Γ b v (st, e)) a (pinA Γ B (post3 Γ t i E s₂.1 s₃.1) (e.2 (b, a)) v))
      fun z => TagFails b a i .nonce (t.chalOf Γ i) s₂.1 s₂.2 z ∨ TagFails b a i .rounding (t.chalOf Γ i) s₃.1 s₃.2 z := by
  obtain ⟨hb, ha⟩ := find_some hf
  have htk : (post3 Γ t i E s₂.1 s₃.1).took = ((t.take i .nonce s₂.1).take i .rounding s₃.1).took := by
    unfold post3; split <;> rfl
  have hch : ∀ j, (post3 Γ t i E s₂.1 s₃.1).chalOf Γ j = t.chalOf Γ j := fun j => by
    have : ((t.take i .nonce s₂.1).take i .rounding s₃.1).chalOf Γ j = t.chalOf Γ j := by
      rw [take_chalOf _ _ (by decide), take_chalOf _ _ (by decide)]
    unfold post3; split <;> exact this
  have hπ₂ : i = v → update (pins Γ b v (st, e)) a (pinA Γ B (post3 Γ t i E s₂.1 s₃.1) (e.2 (b, a)) v) a .nonce =
      some (keyed B .nonce (t.chalOf Γ i) s₂.1) := fun e' => by
    subst e'
    have hp : Pin Γ B (post3 Γ t i E s₂.1 s₃.1) i .nonce := Or.inr (by rw [htk, take_took, take_took]; simp)
    rw [update_self, pinA_pos hp, hacc.1, hch]; rfl
  have hπ₃ : i = v → update (pins Γ b v (st, e)) a (pinA Γ B (post3 Γ t i E s₂.1 s₃.1) (e.2 (b, a)) v) a .rounding =
      some (keyed B .rounding (t.chalOf Γ i) s₃.1) := fun e' => by
    subst e'
    have hp : Pin Γ B (post3 Γ t i E s₂.1 s₃.1) i .rounding := Or.inr (by rw [htk, take_took]; simp)
    rw [update_self, pinA_pos hp, hacc.2, hch]; rfl
  have hDr : ∀ K D, (TagFails b a i .nonce (t.chalOf Γ i) s₂.1 s₂.2 (shZ (mv b v K D) (st, e)) ∨
      TagFails b a i .rounding (t.chalOf Γ i) s₃.1 s₃.2 (shZ (mv b v K D) (st, e))) ↔
      ¬ Ok3 Γ (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i s₂ s₃ (e.2 (b, a)) :=
    fun K D => by
      rw [fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf), fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)]
      unfold Ok3
      rw [show (shA ((mv b v K D).2 b a) t).chalOf Γ i = t.chalOf Γ i from rfl]
      constructor
      · rintro (h | h) h'
        · exact h h'.1
        · exact h h'.2.1
      · intro h
        by_contra h'
        rw [not_or] at h'
        exact h ⟨not_not.1 h'.1, not_not.1 h'.2, hacc⟩
  have hiv : ∀ K D, ¬ Ok3 Γ (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i s₂ s₃
      (e.2 (b, a)) → i = v := fun K D hD => by
    by_contra hne
    apply hD
    unfold Ok3
    rw [show (shA ((mv b v K D).2 b a) t).chalOf Γ i = t.chalOf Γ i from rfl, sumTag_mv_other hne, sumTag_mv_other hne]
    exact ⟨(hi hne).1, (hi hne).2, hacc⟩
  refine ⟨mono_put (z := (st, e)) hf fun row hp => ⟨?_, by rw [hch], rfl⟩,
    fun K D K' P => or_congr (fails_sh (z := shZ _ (st, e)) (shS_find_some _ hf) hπ₂ K' P)
      (fails_sh (z := shZ _ (st, e)) (shS_find_some _ hf) hπ₃ K' P), fun K D hD => leaves_law' ?_,
    fun K D K' P hD => law_comm (comm_third Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃)
      (by exact h) (not_not.1 fun h' => hD ((hDr K D).2 h')) (hx_of hπ₂ K' P) (hx_of hπ₃ K' P) fun hps hl => ?_),
    fun K D hD => leaves_law' ?_, Or.inl fun K D hD => leaves_law' ?_⟩
  · rcases hp with hp | hp
    · refine Or.inl fun j hj => ?_
      unfold post3; split
      · rw [send_sent]; split
        · rfl
        · exact hp j hj
      · exact hp j hj
    · refine Or.inr ?_
      rw [htk, take_took, take_took]; split_ifs
      · rfl
      · rfl
      · exact hp
  · have hD' := (hDr K D).1 hD
    have e' := hiv K D hD'
    subst e'
    show Leaves _ (hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (shS (mv b i K D) st, e))
    rw [third_drop Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h) hD']
    exact drop_dead (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) _
  · refine fix_of (B := B) ?_ K' P
    have hps' : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1) := hps
    have hl' : IsLast Γ B ((t.take i .nonce s₂.1).take i .rounding s₃.1) i .mask := hl
    have hp : Pin Γ B (post3 Γ t i E s₂.1 s₃.1) v .mask := by
      unfold post3; rw [if_pos hps']
      exact Or.inl ((all_sent_iff (t := (t.take i .nonce s₂.1).take i .rounding s₃.1) (by rw [send_sent]; simp)
        fun j hj => by rw [send_sent]; simp [hj]).2 hl')
    rw [update_self, pinA_pos hp, keyed_congr (rowChal_late (by decide) _ (t.chalOf Γ i))]; rfl
  · have hok := not_not.1 fun h' => hD ((hDr K D).2 h')
    show Leaves _ (hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (shS (mv b v K D) st, e))
    by_cases hps : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1)
    · rw [third_mask Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h) hok
        (by exact hps)]
      refine leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp => ?_
      rw [sentE_late (Or.inr rfl)] at hp
      show liveAt Γ b k _ = some v ∧ pins Γ b v (_, p.2) = _
      rw [hp]
      unfold post3; rw [if_pos hps]
      exact slot_put _ hf hv rfl rfl rfl rfl (fun _ _ => rfl)
        (fun j row => by rw [send_sent, send_sent]; split <;> rfl) rfl rfl
    · rw [third_rejects Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h) hok
        (by exact hps)]
      show liveAt Γ b k _ = some v ∧ pins Γ b v (_, e) = _
      unfold post3; rw [if_neg hps]
      exact slot_put _ hf hv rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
  · have hD' := (hDr K D).1 hD
    have e' := hiv K D hD'
    subst e'
    show Leaves _ (hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (shS (mv b i K D) st, e))
    rw [third_drop Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h) hD']
    obtain ⟨hb', ha'⟩ := find_some (shS_find_some (mv b i K D) hf)
    intro hx
    obtain ⟨h₂, h₃⟩ := stmt3_bad hb' ((liveAt_sh Γ b k _ _).trans hv) ha' hx
    exact hD' ⟨h₂, h₃, hacc⟩

theorem plan_third_shut (hz : InvH Γ sh s₁ (st, e)) (hJ : ∀ i, (t.sent i .mask).isSome → (e.2 (b, a) .mask).isSome)
    (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t)) {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E : Vec 6 Fq} (h : Due3 B t v n₂ n₃ β E s₂ s₃)
    (hacc : ¬ (e.2 (b, a) .nonce = some s₂.1 ∧ e.2 (b, a) .rounding = some s₃.1)) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.third b a v n₂ n₃)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => True := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hz.1 b B hb).att a t ha
  have hdrop : ∀ K D, hP Γ A sh s₁ up (.inr (.third b a v n₂ n₃)) (shS (mv b v K D) st, e) = _ := fun K D =>
    third_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h)
      fun h' => hacc h'.2.2
  have hbad : ∀ K D, ∀ u ∈ (law (hP Γ A sh s₁ up (.inr (.third b a v n₂ n₃)) (shZ (mv b v K D) (st, e)))).support,
      BadK b k u.2.1 → mac K (keyed B .nonce (t.chalOf Γ v) s₂.1) + D a .nonce =
        s₂.2 - sumTag B t v .nonce (t.chalOf Γ v) s₂.1 ∧ mac K (keyed B .rounding (t.chalOf Γ v) s₃.1) + D a .rounding =
        s₃.2 - sumTag B t v .rounding (t.chalOf Γ v) s₃.1 := fun K D => leaves_law' (by
    show Leaves _ (hP Γ A sh s₁ up (.inr (.third b a v n₂ n₃)) (shS (mv b v K D) st, e))
    rw [hdrop K D]
    obtain ⟨hb', ha'⟩ := find_some (shS_find_some (mv b v K D) hf)
    intro hx
    obtain ⟨h₂, h₃⟩ := stmt3_bad hb' ((liveAt_sh Γ b k _ _).trans hv) ha' hx
    rw [show (shA ((mv b v K D).2 b a) t).chalOf Γ v = t.chalOf Γ v from rfl, sumTag_mv] at h₂ h₃
    rw [h₂, h₃]; constructor <;> abel)
  refine ⟨fun _ _ _ h => h, fun _ _ _ _ => Iff.rfl, fun K D _ => leaves_law' ?_, fun _ _ _ _ h => absurd trivial h,
    fun _ _ h => absurd trivial h, Or.inr ⟨fun _ _ => trivial, ?_⟩⟩
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.third b a v n₂ n₃)) (shS (mv b v K D) st, e))
    rw [hdrop K D]
    exact drop_dead (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) _
  · by_cases h₂ : e.2 (b, a) .nonce = some s₂.1
    · refine ⟨a, .rounding, _, _, natt_lt hf, ?_, fun K D u hu hx => (hbad K D u hu hx).2⟩
      rw [pins_find hf]
      exact pinA_ne hA hJ (live_hon hb hv) rfl fun h₃ => hacc ⟨h₂, h₃⟩
    · refine ⟨a, .nonce, _, _, natt_lt hf, ?_, fun K D u hu hx => (hbad K D u hu hx).1⟩
      rw [pins_find hf]
      exact pinA_ne hA hJ (live_hon hb hv) rfl h₂

theorem plan_third_other (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t)) {i : Fin N} (hi : i ≠ v)
    {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding} {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃)
    (hp : ¬ Ok3 Γ B t i s₂ s₃ (e.2 (b, a))) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => False := by
  have hp' : ∀ K D, ¬ Ok3 Γ (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i s₂ s₃
      (e.2 (b, a)) := fun K D => by
    unfold Ok3
    rw [show (shA ((mv b v K D).2 b a) t).chalOf Γ i = t.chalOf Γ i from rfl, sumTag_mv_other hi, sumTag_mv_other hi]
    exact hp
  refine plan_neutral (fun K D K' D' => law_comm (comm_third_drop Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β)
    (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h) (hp' K D) (mv_other hi _ _).1 (mv_other hi _ _).2))
    fun K D => leaves_law' ?_
  show Leaves _ (hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (shS (mv b v K D) st, e))
  rw [third_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (E := E) (s₂ := s₂) (s₃ := s₃) (by exact h)
    (hp' K D)]
  exact drop_other (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) hi _ e

theorem plan_fourth (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t))
    {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding} {m : Msg N r} {w : Gyre.Online.View} (h : Due4 Γ B t i s₀ β m w s)
    (hacc : e.2 (b, a) .mask = some s.1) (hi : i ≠ v → s.2 = sumTag B t i .mask 0 s.1) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) z)) (st, e) v
      (update (pins Γ b v (st, e)) a (pinA Γ B (t.take i .mask s.1) (e.2 (b, a)) v))
      (TagFails b a i .mask 0 s.1 s.2) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hπ : i = v → update (pins Γ b v (st, e)) a (pinA Γ B (t.take i .mask s.1) (e.2 (b, a)) v) a .mask =
      some (keyed B .mask 0 s.1) := fun e' => by
    subst e'
    have hp : Pin Γ B (t.take i .mask s.1) i .mask := Or.inr (by rw [take_took]; simp)
    rw [update_self, pinA_pos hp, hacc, keyed_congr (rowChal_late (by decide) _ 0)]; rfl
  have hiv : ∀ K D, TagFails b a i .mask 0 s.1 s.2 (shZ (mv b v K D) (st, e)) → i = v := fun K D hD => by
    by_contra hne
    rw [fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf), sumTag_mv_other hne] at hD
    exact hD (hi hne)
  have hdrop : ∀ K D, TagFails b a i .mask 0 s.1 s.2 (shZ (mv b v K D) (st, e)) →
      hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS (mv b v K D) st, e) = _ := fun K D hD =>
    fourth_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (m := m) (v := w) (s := s) (by exact h)
      fun h' => (fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)).1 hD h'.1
  have hpass : ∀ K D, ¬ TagFails b a i .mask 0 s.1 s.2 (shZ (mv b v K D) (st, e)) → s.2 = sumTag
      (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i .mask 0 s.1 := fun K D hD => by
    by_contra hne
    exact hD ((fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)).2 hne)
  refine ⟨mono_put (z := (st, e)) hf fun row hp => ⟨?_, by rw [take_chalOf _ _ (by decide)], rfl⟩,
    fun K D K' P => fails_sh (z := shZ _ (st, e)) (shS_find_some _ hf) hπ K' P, fun K D hD => leaves_law' ?_,
    fun K D K' P hD => law_comm (comm_fourth Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β) (m := m) (v := w) (s := s)
      (by exact h) ⟨hpass K D hD, hacc⟩ (hx_of hπ K' P)),
    fun K D hD => leaves_law' ?_, Or.inl fun K D hD => leaves_law' ?_⟩
  · rcases hp with hp | hp
    · exact Or.inl hp
    · refine Or.inr ?_
      rw [take_took]; split
      · rfl
      · exact hp
  · have e' := hiv K D hD
    subst e'
    show Leaves _ (hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS (mv b i K D) st, e))
    rw [hdrop K D hD]
    exact drop_dead (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) _
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS (mv b v K D) st, e))
    rw [fourth_pass Γ A sh s₁ up e (shS_find_some _ hf) (β := β) (m := m) (v := w) (s := s) (by exact h)
      ⟨hpass K D hD, hacc⟩]
    exact slot_put _ hf hv rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
  · have e' := hiv K D hD
    subst e'
    show Leaves _ (hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS (mv b i K D) st, e))
    rw [hdrop K D hD]
    obtain ⟨hb', ha'⟩ := find_some (shS_find_some (mv b i K D) hf)
    exact fun hx => (fails_iff (z := shZ _ (st, e)) (shS_find_some _ hf)).1 hD
      (drop_bad hb' ((liveAt_sh Γ b k _ _).trans hv) ha' hx)

theorem plan_fourth_shut (hz : InvH Γ sh s₁ (st, e)) (hJ : ∀ i, (t.sent i .mask).isSome → (e.2 (b, a) .mask).isSome)
    (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t)) {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    {m : Msg N r} {w : Gyre.Online.View} (h : Due4 Γ B t v s₀ β m w s) (hacc : e.2 (b, a) .mask ≠ some s.1) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.fourth b a v s₀)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => True := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hz.1 b B hb).att a t ha
  have hdrop : ∀ K D, hP Γ A sh s₁ up (.inr (.fourth b a v s₀)) (shS (mv b v K D) st, e) = _ := fun K D =>
    fourth_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (m := m) (v := w) (s := s) (by exact h)
      fun h' => hacc h'.2
  refine ⟨fun _ _ _ h => h, fun _ _ _ _ => Iff.rfl, fun K D _ => leaves_law' ?_, fun _ _ _ _ h => absurd trivial h,
    fun _ _ h => absurd trivial h, Or.inr ⟨fun _ _ => trivial, a, .mask, keyed B .mask 0 s.1,
      s.2 - sumTag B t v .mask 0 s.1, natt_lt hf, ?_, fun K D => leaves_law' ?_⟩⟩
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.fourth b a v s₀)) (shS (mv b v K D) st, e))
    rw [hdrop K D]
    exact drop_dead (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) _
  · rw [pins_find hf]
    exact pinA_ne hA hJ (live_hon hb hv) (rowChal_late (by decide) _ _) hacc
  · show Leaves _ (hP Γ A sh s₁ up (.inr (.fourth b a v s₀)) (shS (mv b v K D) st, e))
    rw [hdrop K D]
    obtain ⟨hb', ha'⟩ := find_some (shS_find_some (mv b v K D) hf)
    intro hx
    have := drop_bad hb' ((liveAt_sh Γ b k _ _).trans hv) ha' hx
    rw [sumTag_mv] at this
    rw [this]; abel

theorem plan_fourth_other (hv : liveAt Γ b k st = some v) (hf : find st b a = some (B, t)) {i : Fin N} (hi : i ≠ v)
    {s₀ s : Vec 6 Fq × Tag r} {β : Binding} {m : Msg N r} {w : Gyre.Online.View} (h : Due4 Γ B t i s₀ β m w s)
    (hp : ¬ (s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1)) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => False := by
  have hp' : ∀ K D, ¬ (s.2 = sumTag (shB ((mv b v K D).1 b) ((mv b v K D).2 b) B) (shA ((mv b v K D).2 b a) t) i
      .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1) := fun K D => by rw [sumTag_mv_other hi]; exact hp
  refine plan_neutral (fun K D K' D' => law_comm (comm_fourth_drop Γ A sh s₁ up _ e (shS_find_some _ hf) (β := β)
    (m := m) (v := w) (s := s) (by exact h) (hp' K D) (mv_other hi _ _).1 (mv_other hi _ _).2)) fun K D => leaves_law' ?_
  show Leaves _ (hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS (mv b v K D) st, e))
  rw [fourth_drop Γ A sh s₁ up e (shS_find_some (mv b v K D) hf) (β := β) (m := m) (v := w) (s := s) (by exact h)
    (hp' K D)]
  exact drop_other (find_some (shS_find_some _ hf)).1 ((liveAt_sh Γ b k _ _).trans hv) hi _ e
end Plans3

section Plans4
variable {Γ : Setting N} (A : Mat) {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) {b k : ℕ} {v : Fin N} {st : State N r} {e : Hidden × Opened}

theorem plan_idle {x : Q₀ ⊕ Ask N r} (hv : liveAt Γ b k st = some v) (y : Two R₀ Ask.Reply x)
    (h : ∀ F : Move2 N r, hP Γ A sh s₁ up x (shS F st, e) = pure (y, (shS F st, e))) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up x z)) (st, e) v (pins Γ b v (st, e)) fun _ => False := by
  refine plan_neutral (fun K D K' D' => law_comm ?_) fun K D => leaves_law' ?_
  · rw [shZ_add]
    show hP Γ A sh s₁ up x (shS _ st, e) = _ <$> hP Γ A sh s₁ up x (shS _ st, e)
    rw [h, h]
    show pure _ = pure _
    simp only [shR, shZ, shS_add]
  · show Leaves _ (hP Γ A sh s₁ up x (shS _ st, e))
    rw [h]
    exact ⟨(liveAt_sh Γ b k _ _).trans hv, rfl⟩

theorem plan_keep {x : Q₀ ⊕ Ask N r} (hv : liveAt Γ b k st = some v)
    (hc : ∀ K D (st : State N r), liveAt Γ b k st = some v →
      law (hP Γ A sh s₁ up x (shS (mv b v K D) st, e)) = (law (hP Γ A sh s₁ up x (st, e))).map (shR (mv b v K D)))
    (hk : ∀ st : State N r, liveAt Γ b k st = some v →
      Leaves (fun u => liveAt Γ b k u.2.1 = some v ∧ pins Γ b v u.2 = pins Γ b v (st, e)) (hP Γ A sh s₁ up x (st, e))) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up x z)) (st, e) v (pins Γ b v (st, e)) fun _ => False :=
  plan_neutral (fun _ _ K' D' => hc K' D' _ ((liveAt_sh Γ b k _ _).trans hv))
    fun _ _ => leaves_law' (hk _ ((liveAt_sh Γ b k _ _).trans hv))

theorem keep_congr {st' : State N r} {e' : Hidden × Opened} (hv : liveAt Γ b k st = some v) (hb : st'[b]? = st[b]?)
    (he : ∀ a, e'.2 (b, a) = e.2 (b, a)) : liveAt Γ b k st' = some v ∧ pins Γ b v (st', e') = pins Γ b v (st, e) := by
  refine ⟨by unfold liveAt at hv ⊢; rw [hb]; exact hv, funext fun a => ?_⟩
  simp only [pins, find, hb, he]

theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun v => ih v (h v) (h' v)

/-- A step at another batch keeps this one and its opened rows. -/
theorem other_keeps {x : Ask N r} {b' : ℕ} (hx : askAt x = some b') (hne : b' ≠ b) (st : State N r) :
    Leaves (fun u => u.2.1.length = st.length ∧ (∀ b₀, b₀ ≠ b' → u.2.1[b₀]? = st[b₀]?) ∧ ∀ a, u.2.2.2 (b, a) = e.2 (b, a))
      (hP Γ A sh s₁ up (.inr x) (st, e)) := by
  cases hb : st[b']? with
  | none =>
    unfold hP; rw [parties_none up Γ _ hx hb]
    exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  | some B =>
    have h1 := parties_others up Γ (hEngine Γ A sh s₁) hx hb e
    have h2 := parties_engine up Γ (hEngine Γ A sh s₁) hx (fun e e' : Hidden × Opened => ∀ a, e'.2 (b, a) = e.2 (b, a))
      (fun _ _ => rfl) (fun _ _ _ h h' a => (h' a).trans (h a))
      (fun a B d sg co e => leaves_mono'' ((hEngine_opens Γ sh s₁ A).prepare (b', a) B d sg co e)
        fun p ⟨_, hp⟩ a => by rw [hp])
      (fun a B t j row msg c e => leaves_mono'' (hSend_leaves Γ A sh s₁ (b', a) B t j row msg c e) fun p hp a₀ => by
        rw [hp]; exact sentE_other _ _ _ _ _ _ _ _ fun h => hne (Prod.mk.inj h).1.symm) st e
    exact leaves_mono'' (leaves_and h1 h2) fun u h => ⟨h.1.1, h.1.2, h.2⟩

theorem shB_mv_other {b' : ℕ} (hne : b' ≠ b) (K : Key r) (D : ℕ → Row → Tag r) (B : Batch N r) :
    shB ((mv b v K D).1 b') ((mv b v K D).2 b') B = B := by
  have h1 : (mv b v K D).1 b' = 0 := by funext i; simp [mv, hne]
  have h2 : (mv b v K D).2 b' = 0 := by funext a i; simp [mv, hne]
  rw [h1, h2, shB_zero]

theorem plan_other {x : Ask N r} {b' : ℕ} (hx : askAt x = some b') (hne : b' ≠ b) (hv : liveAt Γ b k st = some v) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr x) z)) (st, e) v (pins Γ b v (st, e)) fun _ => False := by
  refine plan_keep A up hv (fun K D st _ => ?_) fun st hv =>
    leaves_mono'' (other_keeps A up hx hne st) fun u h => keep_congr hv (h.2.1 b (Ne.symm hne)) h.2.2
  cases hb : st[b']? with
  | none =>
    have hb' : (shS (mv b v K D) st)[b']? = none := by rw [shS_get, hb]; rfl
    unfold hP; rw [parties_none up Γ _ hx hb, parties_none up Γ _ hx hb']
    simp only [LowerBounds.Exact.law_pure, PMF.pure_map]; rfl
  | some B =>
    have hb' : (shS (mv b v K D) st)[b']? = some B := by rw [shS_get, hb, Option.map_some, shB_mv_other hne]
    unfold hP
    rw [parties_local up Γ _ hx hb hb', LowerBounds.Exact.law_map]
    refine ext_mean fun g => ?_
    rw [mean_map, mean_map]
    refine mean_congr _ fun u hu => congrArg g ?_
    obtain ⟨h1, h2, -⟩ := leaves_law' (other_keeps A up (e := e) hx hne st) u hu
    refine Prod.ext rfl (Prod.ext (List.ext_getElem? fun b₀ => ?_) rfl)
    show (List.set (shS _ st) b' _)[b₀]? = (shS _ u.2.1)[b₀]?
    have hl : b' < u.2.1.length := h1 ▸ (List.getElem?_eq_some_iff.1 hb).1
    by_cases e' : b₀ = b'
    · subst e'
      rw [List.getElem?_set_self (by rw [shS_length]; exact h1 ▸ hl), shS_get, List.getElem?_eq_getElem hl]
      simp only [Option.getD_some, Option.map_some, shB_mv_other hne]
    · rw [List.getElem?_set_ne (Ne.symm e'), shS_get, shS_get, h2 b₀ e']

theorem put_same {a : ℕ} {B : Batch N r} {t t' : Attempt N r} (hv : liveAt Γ b k st = some v)
    (hf : find st b a = some (B, t)) (hs : t'.sent = t.sent) (ht : t'.took = t.took) (hc : t'.chalOf Γ v = t.chalOf Γ v) :
    liveAt Γ b k (st.set b (B.put a t')) = some v ∧ pins Γ b v (st.set b (B.put a t'), e) = pins Γ b v (st, e) := by
  refine ⟨live_set (find_some hf).1 hv rfl rfl, ?_⟩
  rw [pins_put (e := e) (e' := e) (B' := B.put a t') (t' := t') hf rfl rfl rfl fun _ _ => rfl, pinA_congr (fun i row => by rw [hs]) ht hc,
    ← pins_find hf, update_eq_self]

theorem plan_request (hv : liveAt Γ b k st = some v) (β : Binding) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.request b β)) z)) (st, e) v (pins Γ b v (st, e)) fun _ => False := by
  refine plan_keep A up hv (fun K D st _ => law_comm (comm_request Γ A sh s₁ up _ st e b β)) fun st hv => ?_
  simp only [hP, parties]
  split
  · rename_i B hb
    split
    · exact ⟨live_set hb hv rfl rfl, pins_same hb rfl rfl rfl fun _ => rfl⟩
    · exact ⟨hv, rfl⟩
  · exact ⟨hv, rfl⟩

theorem plan_bind (hv : liveAt Γ b k st = some v) (j : Fin N) (β : Binding) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.bind b j β)) z)) (st, e) v (pins Γ b v (st, e)) fun _ => False := by
  refine plan_keep A up hv (fun K D st _ => law_comm (comm_bind Γ A sh s₁ up _ st e b j β)) fun st hv => ?_
  simp only [hP, parties]
  split
  · rename_i B hb
    split
    · exact ⟨live_set hb hv rfl rfl, pins_same hb rfl rfl rfl fun _ => rfl⟩
    · exact ⟨hv, rfl⟩
  · exact ⟨hv, rfl⟩

theorem plan_start (hv : liveAt Γ b k st = some v) (a : ℕ) (β : Binding) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.start b a β)) z)) (st, e) v (pins Γ b v (st, e)) fun _ => False := by
  refine plan_keep A up hv (fun K D st _ => law_comm (comm_start Γ A sh s₁ up _ st e b a β)) fun st hv => ?_
  simp only [hP, parties]
  split
  · rename_i B t hf
    split
    · exact put_same hv hf rfl rfl rfl
    · exact ⟨hv, rfl⟩
  · exact ⟨hv, rfl⟩

theorem plan_deliver (hv : liveAt Γ b k st = some v) (a : ℕ) (row : Row) (j : Fin N) (m : Msg N r) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.deliver b a row j m)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => False := by
  refine plan_keep A up hv (fun K D st _ => law_comm (comm_deliver Γ A sh s₁ up _ st e b a row j m)) fun st hv => ?_
  simp only [hP, parties]
  split
  · rename_i B t hf
    split
    · split
      · split
        · exact put_same hv hf rfl rfl rfl
        · refine ⟨live_set (find_some hf).1 hv rfl ?_, pins_same (find_some hf).1 rfl rfl rfl fun _ => rfl⟩
          simp
      · exact ⟨hv, rfl⟩
    · exact ⟨hv, rfl⟩
  · exact ⟨hv, rfl⟩

theorem plan_prepare (hv : liveAt Γ b k st = some v) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.prepare b d sg co)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => False := by
  obtain ⟨B₀, hb₀⟩ := live_some hv
  refine plan_keep A up hv (fun K D st _ => comm_prepare Γ A sh s₁ up _ e
    (honMove_mv (mem_sdiff.1 (live_hon hb₀ hv)).2 K D) st b d sg co) fun st hv => ?_
  simp only [hP, parties]
  split
  · rename_i B hb
    split
    · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
        fun co₀ _ => leaves_bind' ((hEngine_opens Γ sh s₁ A).prepare _ _ _ _ _ _) fun p ⟨rows, hp⟩ => ?_
      refine ⟨live_set hb hv rfl rfl, funext fun a => ?_⟩
      show pins Γ b v (_, p.2) a = _
      rw [hp, pins_at (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1), pins_at hb]
      simp only [List.getElem?_append]
      split
      · cases B.attempts[a]? <;> rfl
      · rename_i hl
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hl), List.getElem?_singleton]
        split
        · funext row
          refine if_neg ?_
          rintro (h | h)
          · simpa using h v (live_hon (B := B) hb hv)
          · simp at h
        · rfl
    · exact ⟨hv, rfl⟩
  · exact ⟨hv, rfl⟩

theorem plan_batch (hv : liveAt Γ b k st = some v) (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r)
    (co : CoordBatch N r) :
    Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr (.batch S honest sg co)) z)) (st, e) v (pins Γ b v (st, e))
      fun _ => False := by
  obtain ⟨B₀, hb₀⟩ := live_some hv
  refine plan_keep A up hv (fun K D st _ => comm_batch Γ A sh s₁ up _ e
    (honMove_mv (mem_sdiff.1 (live_hon hb₀ hv)).2 K D) st S honest sg co) fun st hv => ?_
  obtain ⟨B, hb⟩ := live_some hv
  simp only [hP, parties]
  split
  · exact ⟨hv, rfl⟩
  · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
      fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
    exact keep_congr hv (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1) fun _ => rfl

/-- A signer that sent the mask row finds it opened. -/
def MaskOpen (z : ZH N r) : Prop :=
  ∀ b a B t, find z.1 b a = some (B, t) → ∀ i, (t.sent i .mask).isSome → (z.2.2 (b, a) .mask).isSome

/-- **Every ask has a plan** for a signer that has not dropped its batch. -/
theorem plan_ask (hz : InvH Γ sh s₁ (st, e)) (hJ : MaskOpen (st, e)) (hv : liveAt Γ b k st = some v) (x : Ask N r) :
    ∃ π Dr, Plan Γ b k (fun z => law (hP Γ A sh s₁ up (.inr x) z)) (st, e) v π Dr := by
  cases x with
  | batch S honest sg co => exact ⟨_, _, plan_batch A up hv S honest sg co⟩
  | prepare b' d sg co =>
    by_cases hb : b' = b
    · subst hb; exact ⟨_, _, plan_prepare A up hv d sg co⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | request b' β =>
    by_cases hb : b' = b
    · subst hb; exact ⟨_, _, plan_request A up hv β⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | bind b' j β =>
    by_cases hb : b' = b
    · subst hb; exact ⟨_, _, plan_bind A up hv j β⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | start b' a β =>
    by_cases hb : b' = b
    · subst hb; exact ⟨_, _, plan_start A up hv a β⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | deliver b' a row j m =>
    by_cases hb : b' = b
    · subst hb; exact ⟨_, _, plan_deliver A up hv a row j m⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | first b' a j =>
    by_cases hb : b' = b
    · subst hb
      by_cases h : ∃ B t β, find st b' a = some (B, t) ∧ Due1 Γ B t a j β
      · obtain ⟨B, t, β, hf, h⟩ := h
        exact ⟨_, _, plan_first A up hz hv hf h⟩
      · refine ⟨_, _, plan_idle A up hv _ fun F => first_idle Γ A sh s₁ up e fun ⟨B', t', β, hf, h'⟩ => ?_⟩
        obtain ⟨B, t, hf₀, rfl, rfl⟩ := find_of_sh F hf
        exact h ⟨B, t, β, hf₀, h'⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | second b' a i s₀ =>
    by_cases hb : b' = b
    · subst hb
      by_cases h : ∃ B t β s, find st b' a = some (B, t) ∧ Due2 B t i s₀ β s
      · obtain ⟨B, t, β, s, hf, h⟩ := h
        by_cases hi : i = v
        · subst hi
          by_cases hacc : e.2 (b', a) .digits = some s.1
          · exact ⟨_, _, plan_second A up hz hv hf h hacc fun h' => absurd rfl h'⟩
          · exact ⟨_, _, plan_second_shut A up hz (hJ b' a B t hf) hv hf h hacc⟩
        · by_cases hp : s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b', a) .digits = some s.1
          · exact ⟨_, _, plan_second A up hz hv hf h hp.2 fun _ => hp.1⟩
          · exact ⟨_, _, plan_second_other A up hv hf hi h hp⟩
      · refine ⟨_, _, plan_idle A up hv _ fun F => second_idle Γ A sh s₁ up e fun ⟨B', t', β, s, hf, h'⟩ => ?_⟩
        obtain ⟨B, t, hf₀, rfl, rfl⟩ := find_of_sh F hf
        exact h ⟨B, t, β, s, hf₀, h'⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | third b' a i n₂ n₃ =>
    by_cases hb : b' = b
    · subst hb
      by_cases h : ∃ B t β E s₂ s₃, find st b' a = some (B, t) ∧ Due3 B t i n₂ n₃ β E s₂ s₃
      · obtain ⟨B, t, β, E, s₂, s₃, hf, h⟩ := h
        by_cases hi : i = v
        · subst hi
          by_cases hacc : e.2 (b', a) .nonce = some s₂.1 ∧ e.2 (b', a) .rounding = some s₃.1
          · exact ⟨_, _, plan_third A up hv hf h hacc fun h' => absurd rfl h'⟩
          · exact ⟨_, _, plan_third_shut A up hz (hJ b' a B t hf) hv hf h hacc⟩
        · by_cases hp : Ok3 Γ B t i s₂ s₃ (e.2 (b', a))
          · exact ⟨_, _, plan_third A up hv hf h hp.2.2 fun _ => ⟨hp.1, hp.2.1⟩⟩
          · exact ⟨_, _, plan_third_other A up hv hf hi h hp⟩
      · refine ⟨_, _, plan_idle A up hv _ fun F => third_idle Γ A sh s₁ up e fun ⟨B', t', β, E, s₂, s₃, hf, h'⟩ => ?_⟩
        obtain ⟨B, t, hf₀, rfl, rfl⟩ := find_of_sh F hf
        exact h ⟨B, t, β, E, s₂, s₃, hf₀, h'⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
  | fourth b' a i s₀ =>
    by_cases hb : b' = b
    · subst hb
      by_cases h : ∃ B t β m w s, find st b' a = some (B, t) ∧ Due4 Γ B t i s₀ β m w s
      · obtain ⟨B, t, β, m, w, s, hf, h⟩ := h
        by_cases hi : i = v
        · subst hi
          by_cases hacc : e.2 (b', a) .mask = some s.1
          · exact ⟨_, _, plan_fourth A up hv hf h hacc fun h' => absurd rfl h'⟩
          · exact ⟨_, _, plan_fourth_shut A up hz (hJ b' a B t hf) hv hf h hacc⟩
        · by_cases hp : s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b', a) .mask = some s.1
          · exact ⟨_, _, plan_fourth A up hv hf h hp.2 fun _ => hp.1⟩
          · exact ⟨_, _, plan_fourth_other A up hv hf hi h hp⟩
      · refine ⟨_, _, plan_idle A up hv _ fun F => fourth_idle Γ A sh s₁ up e fun ⟨B', t', β, m, w, s, hf, h'⟩ => ?_⟩
        obtain ⟨B, t, hf₀, rfl, rfl⟩ := find_of_sh F hf
        exact h ⟨B, t, β, m, w, s, hf₀, h'⟩
    · exact ⟨_, _, plan_other A up rfl hb hv⟩
end Plans4

section Mask
variable {Γ : Setting N} (A : Mat) {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) {st : State N r} {e e' : Hidden × Opened} {b a : ℕ} {B B' : Batch N r}
  {t t' : Attempt N r}

theorem MaskOpen.set (h : MaskOpen (st, e)) (hb : st[b]? = some B)
    (hB : ∀ a t, B'.attempts[a]? = some t → ∀ i, (t.sent i .mask).isSome → (e'.2 (b, a) .mask).isSome)
    (he : ∀ b', b' ≠ b → ∀ a, e'.2 (b', a) = e.2 (b', a)) : MaskOpen (st.set b B', e') := by
  intro b' a B₀ t₀ hf i hi
  obtain ⟨h1, h2⟩ := find_some hf
  by_cases eb : b' = b
  · subst eb
    rw [show (st.set b' B', e').1 = st.set b' B' from rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1] at h1
    cases h1; exact hB a t₀ h2 i hi
  · rw [show (st.set b B', e').1 = st.set b B' from rfl, List.getElem?_set_ne (Ne.symm eb)] at h1
    show (e'.2 (b', a) .mask).isSome
    rw [he b' eb]
    exact h b' a B₀ t₀ (find_mk h1 h2) i hi

theorem MaskOpen.same (h : MaskOpen (st, e)) (hb : st[b]? = some B) (ha : B'.attempts = B.attempts) :
    MaskOpen (st.set b B', e) :=
  h.set hb (fun a t ht => h b a B t (find_mk hb (ha ▸ ht))) fun _ _ _ => rfl

theorem MaskOpen.put (h : MaskOpen (st, e)) (hf : find st b a = some (B, t)) (ha : B'.attempts = B.attempts.set a t')
    (he : ∀ id, id ≠ (b, a) → e'.2 id = e.2 id) (ht : ∀ i, (t'.sent i .mask).isSome → (e'.2 (b, a) .mask).isSome) :
    MaskOpen (st.set b B', e') := by
  obtain ⟨hb, hat⟩ := find_some hf
  refine h.set hb (fun a' u hu i hi => ?_) fun b' hb' a' => he _ fun e => hb' (Prod.mk.inj e).1
  rw [ha] at hu
  by_cases ea : a' = a
  · subst ea
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hat).1] at hu
    cases hu; exact ht i hi
  · rw [List.getElem?_set_ne (Ne.symm ea)] at hu
    rw [he _ fun e => ea (Prod.mk.inj e).2]
    exact h b a' B u (find_mk hb hu) i hi

theorem maskOpen_step (hz : InvH Γ sh s₁ (st, e)) (h : MaskOpen (st, e)) (x : Ask N r) :
    Leaves (fun u => MaskOpen u.2) (hP Γ A sh s₁ up (.inr x) (st, e)) := by
  cases x with
  | batch S honest sg co =>
    simp only [hP, parties]
    split
    · exact h
    · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
        fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ b a B t hf i hi => ?_
      obtain ⟨h1, h2⟩ := find_some hf
      simp only [List.getElem?_append] at h1
      split at h1
      · exact h b a B t (find_mk h1 h2) i hi
      · rw [List.getElem?_singleton] at h1
        split at h1
        · cases h1; simp at h2
        · cases h1
  | prepare b d sg co =>
    simp only [hP, parties]
    split
    · rename_i B hb
      split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
          fun co₀ _ => leaves_bind' ((hEngine_opens Γ sh s₁ A).prepare _ _ _ _ _ _) fun p ⟨rows, hp⟩ => ?_
        show MaskOpen (_, p.2)
        rw [hp]
        refine h.set hb (fun a t ht i hi => ?_) fun _ _ _ => rfl
        simp only [List.getElem?_append] at ht
        split at ht
        · exact h b a B t (find_mk hb ht) i hi
        · rw [List.getElem?_singleton] at ht
          split at ht
          · cases ht; simp at hi
          · cases ht
      · exact h
    · exact h
  | request b β =>
    simp only [hP, parties]
    split
    · rename_i B hb
      split
      · exact h.same hb rfl
      · exact h
    · exact h
  | bind b j β =>
    simp only [hP, parties]
    split
    · rename_i B hb
      split
      · exact h.same hb rfl
      · exact h
    · exact h
  | start b a β =>
    simp only [hP, parties]
    split
    · rename_i B t hf
      split
      · exact h.put hf rfl (fun _ _ => rfl) (h b a B t hf)
      · exact h
    · exact h
  | deliver b a row j m =>
    simp only [hP, parties]
    split
    · rename_i B t hf
      split
      · split
        · split
          · exact h.put hf rfl (fun _ _ => rfl) (h b a B t hf)
          · exact h.same (find_some hf).1 rfl
        · exact h
      · exact h
    · exact h
  | first b a j =>
    by_cases hd : ∃ B t β, find st b a = some (B, t) ∧ Due1 Γ B t a j β
    · obtain ⟨B, t, β, hf, hd⟩ := hd
      rw [first_eq Γ A sh s₁ up e hf hd]
      refine leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp => ?_
      show MaskOpen (_, p.2)
      rw [hp]
      refine h.put hf (t' := post1 t j β p.1) rfl (fun id hid => sentE_other _ _ _ _ _ _ _ id hid) fun i hi => ?_
      have hi' : (t.sent i .mask).isSome := by
        have := send_sent t j .digits p.1 i .mask
        simp only [reduceCtorEq, and_false, if_false] at this
        rw [← this]; exact hi
      have := h b a B t hf i hi'
      unfold sentE; split
      · simpa [openRow] using this
      · exact this
    · rw [first_idle Γ A sh s₁ up e hd]; exact h
  | second b a i s₀ =>
    by_cases hd : ∃ B t β s, find st b a = some (B, t) ∧ Due2 B t i s₀ β s
    · obtain ⟨B, t, β, s, hf, hd⟩ := hd
      by_cases hp : s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1
      · rw [second_pass Γ A sh s₁ up e hf hd hp]
        refine leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp =>
          leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p' hp' => ?_
        rw [sentE_late (Or.inl rfl)] at hp'
        show MaskOpen (_, p'.2)
        rw [hp', hp]
        refine h.put hf (t' := post2 t i s.1 p.1 p'.1) rfl (fun id hid => sentE_other _ _ _ _ _ _ _ id hid) fun j hj => ?_
        exfalso
        have hA := (hz.1 b B (find_some hf).1).att a t (find_some hf).2
        have hj' : (t.sent j .mask).isSome := by
          unfold post2 at hj
          rw [send_sent, send_sent] at hj
          simpa [take_sent] using hj
        exact not_pin_late (v := j) hA (hA.under i (by simp [hd.1])) hd.2.2.2 (row := .nonce) (by decide)
          (Or.inr (hA.sentMask j hj'))
      · rw [second_drop Γ A sh s₁ up e hf hd hp]; exact h.same (find_some hf).1 rfl
    · rw [second_idle Γ A sh s₁ up e hd]; exact h
  | third b a i n₂ n₃ =>
    by_cases hd : ∃ B t β E s₂ s₃, find st b a = some (B, t) ∧ Due3 B t i n₂ n₃ β E s₂ s₃
    · obtain ⟨B, t, β, E, s₂, s₃, hf, hd⟩ := hd
      by_cases hp : Ok3 Γ B t i s₂ s₃ (e.2 (b, a))
      · by_cases hv : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1)
        · rw [third_mask Γ A sh s₁ up e hf hd hp hv]
          refine leaves_bind' (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp' => ?_
          rw [sentE_late (Or.inr rfl)] at hp'
          show MaskOpen (_, p.2)
          rw [hp']
          have hA := (hz.1 b B (find_some hf).1).att a t (find_some hf).2
          refine h.put hf rfl (fun _ _ => rfl) fun j _ => ?_
          have := hA.mask_open hd.2.1 hp.2.2.1 hp.2.2.2 hv
          exact Option.isSome_iff_exists.2 ⟨_, this⟩
        · rw [third_rejects Γ A sh s₁ up e hf hd hp hv]
          exact h.put hf rfl (fun _ _ => rfl) (h b a B t hf)
      · rw [third_drop Γ A sh s₁ up e hf hd hp]; exact h.same (find_some hf).1 rfl
    · rw [third_idle Γ A sh s₁ up e hd]; exact h
  | fourth b a i s₀ =>
    by_cases hd : ∃ B t β m w s, find st b a = some (B, t) ∧ Due4 Γ B t i s₀ β m w s
    · obtain ⟨B, t, β, m, w, s, hf, hd⟩ := hd
      by_cases hp : s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1
      · rw [fourth_pass Γ A sh s₁ up e hf hd hp]
        exact h.put hf rfl (fun _ _ => rfl) (h b a B t hf)
      · rw [fourth_drop Γ A sh s₁ up e hf hd hp]; exact h.same (find_some hf).1 rfl
    · rw [fourth_idle Γ A sh s₁ up e hd]; exact h

theorem maskOpen_sh (F : Move2 N r) {z : ZH N r} (h : MaskOpen z) : MaskOpen (shZ F z) := by
  intro b a B' t' hf i hi
  obtain ⟨B, t, hf₀, rfl, rfl⟩ := find_of_sh F hf
  exact h b a B t hf₀ i hi

theorem invH_sh (F : Move2 N r) {z : ZH N r} (h : InvH Γ sh s₁ z) : InvH Γ sh s₁ (shZ F z) := by
  refine ⟨fun b B' hb => ?_, fun b hb => h.2 b (by rw [← shS_length F]; exact hb)⟩
  rw [show (shZ F z).1 = shS F z.1 from rfl, shS_get] at hb
  obtain ⟨B, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
  have hB := h.1 b B hb₀
  refine ⟨hB.card, hB.delta, hB.order, fun a t' ha => ?_, hB.cert, fun a t' ha => ?_,
    fun a ha => hB.fresh a (by rw [← shB_att_length (F.1 b) (F.2 b)]; exact ha)⟩
  · rw [shB_att] at ha
    obtain ⟨t, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact hB.bound a t ha₀
  · rw [shB_att] at ha
    obtain ⟨t, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact (hB.att a t ha₀).congr rfl rfl rfl rfl
end Mask

section Steps
variable {Γ : Setting N} (A : Mat) {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) (b k : ℕ)

theorem slotK_dead {z : ZH N r} (h : liveAt Γ b k z.1 = none) : slotK Γ b k z = PMF.pure z := by
  unfold slotK
  simp only [act_dead Γ b k h]
  exact PMF.map_const _ _

theorem live_none {st : State N r} (h : st[b]? = none) : liveAt Γ b k st = none := by simp [liveAt, h]

theorem not_badK_none {st : State N r} (h : st[b]? = none) : ¬ BadK b k st := by
  rintro ⟨B, v, hb, -⟩; rw [h] at hb; cases hb

theorem dead_keeps {st st' : State N r} {B : Batch N r} (hb : st[b]? = some B) (h : liveAt Γ b k st = none)
    (hk : Keeps st st') : st'[b]? ≠ none ∧ liveAt Γ b k st' = none := by
  obtain ⟨B', hb', hS, -, -, hc, -⟩ := hk b B hb
  refine ⟨by simp [hb'], ?_⟩
  cases e : liveAt Γ b k st' with
  | none => rfl
  | some v =>
    obtain ⟨h1, h2, h3⟩ := (live_iff hb').1 e
    have : liveAt Γ b k st = some v := (live_iff hb).2 ⟨by unfold slotOf at h1 ⊢; rw [← hS]; exact h1, h2, by
      cases e' : B.cert (some v) with
      | none => rfl
      | some x => rw [hc _ x e'] at h3; cases h3⟩
    rw [h] at this; cases this

theorem bad_back {st st' : State N r} {B : Batch N r} (hb : st[b]? = some B) (h : liveAt Γ b k st = none)
    (hk : Keeps st st') (hC : ∀ B', st'[b]? = some B' → ∀ i, (B'.cert (some i)).isSome → i ∉ Γ.C)
    (hx : BadK b k st') : BadK b k st := by
  obtain ⟨B', hb', hS, hsg, hpub, hc, hat⟩ := hk b B hb
  obtain ⟨B₀, v, h0, h1, a, row, c, M, tag, h2, h3⟩ := hx
  rw [hb'] at h0; cases h0
  have h1' : slotOf B k = some v := by unfold slotOf at h1 ⊢; rw [← hS]; exact h1
  have hv : v ∉ Γ.C := hC B' hb' v (by simp [h2])
  cases e : B.cert (some v) with
  | none => rw [(live_iff hb).2 ⟨h1', hv, e⟩] at h; cases h
  | some x =>
    rw [hc _ x e] at h2
    refine ⟨B, v, hb, h1', a, row, c, M, tag, e.trans h2, fun t ht => ?_⟩
    obtain ⟨t', ht', h4, h5⟩ := hat a t ht
    rw [h3 t' ht']
    simp only [sumTag, hS, hsg, hpub, h4, h5]

theorem batch_shape (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (st : State N r) (e : Hidden × Opened) :
    Leaves (fun u => u.2.1 = st ∨ ∃ B : Batch N r, B.S = S ∧ B.attempts = [] ∧ B.cert = (fun _ => none) ∧ u.2.1 = st ++ [B])
      (hP Γ A sh s₁ up (.inr (.batch S honest sg co)) (st, e)) := by
  simp only [hP, parties]
  split
  · exact Or.inl rfl
  · exact leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
      fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => Or.inr ⟨_, rfl, rfl, rfl, rfl⟩

theorem shS_mv_none {st : State N r} (h : st[b]? = none) (v : Fin N) (K : Key r) (D : ℕ → Row → Tag r) :
    shS (mv b v K D) st = st :=
  shS_eq_self fun b' B hb => shB_mv_other (fun e => by rw [e, h] at hb; cases hb) K D B

theorem new_get {st : State N r} (h : st[b]? = none) {B B' : Batch N r} (h' : (st ++ [B])[b]? = some B') : B' = B := by
  rw [List.getElem?_append_right (List.getElem?_eq_none_iff.1 h), List.getElem?_singleton] at h'
  split at h'
  · exact (Option.some.inj h').symm
  · cases h'

theorem map_act_dead {X : Type} {μ : PMF (X × ZH N r)} (h : ∀ u ∈ μ.support, liveAt Γ b k u.2.1 = none) (K : Key r)
    (P : ℕ → Row → Tag r) : μ.map (fun u => (u.1, act Γ b k K P u.2)) = μ := by
  refine ext_mean fun g => ?_
  rw [mean_map]
  exact mean_congr _ fun u hu => by rw [act_dead Γ b k (h u hu)]

/-- **Each step from the kernel's draw is kept by each move, and keeps the potential in the mean.** -/
theorem slot_step (hT : Γ.C.card < Γ.T) (x : Ask N r) (z : ZH N r) (hz : InvH Γ sh s₁ z) (hJ : MaskOpen z) :
    (∀ K P, ((slotK Γ b k z).bind fun w => law (hP Γ A sh s₁ up (.inr x) w)).map (fun u => (u.1, act Γ b k K P u.2)) =
      (slotK Γ b k z).bind fun w => law (hP Γ A sh s₁ up (.inr x) w)) ∧
    mean ((slotK Γ b k z).bind fun w => law (hP Γ A sh s₁ up (.inr x) w)) (fun u => psiK Γ b k u.2.1) ≤ psiK Γ b k z.1 := by
  obtain ⟨st, e⟩ := z
  cases hv : liveAt Γ b k st with
  | some v =>
    obtain ⟨π, Dr, p⟩ := plan_ask A up hz hJ hv x
    exact ⟨p.inv Γ b k hv, (p.psi Γ b k hv).trans (psiK_live Γ b k hv).ge⟩
  | none =>
    rw [slotK_dead b k (z := (st, e)) hv, PMF.pure_bind]
    cases hb : st[b]? with
    | some B =>
      have hk := leaves_law' (parties_keeps up Γ (hEngine Γ A sh s₁) (.inr x) (st, e))
      have hi := leaves_law' (parties_invH up A hT (.inr x) (st, e) hz)
      refine ⟨map_act_dead b k fun u hu => (dead_keeps b k hb hv (hk u hu)).2, mean_le _ fun u hu => ?_⟩
      obtain ⟨h1, h2⟩ := dead_keeps b k hb hv (hk u hu)
      rw [psiK_dead Γ b k h1 h2, psiK_dead Γ b k (st := st) (by simp [hb]) hv]
      exact ind_mono (bad_back b k hb hv (hk u hu) fun B' hb' i hc => (mem_sdiff.1 (((hi u hu).1 b B' hb').cert i hc)).2)
    | none =>
      have hψ : psiK Γ b k st = dq r := by
        unfold psiK; rw [if_neg (not_badK_none b k hb), if_pos (Or.inl hb)]
      by_cases hx : x.isBatch = true
      · cases x with
        | batch S honest sg co =>
          have hs := leaves_law' (batch_shape (Γ := Γ) (sh := sh) (s₁ := s₁) A up S honest sg co st e)
          refine ⟨fun K P => ?_, mean_le _ fun u hu => hψ ▸ psiK_le_of_not_bad Γ b k ?_⟩
          · by_cases hS : ∃ v, S.toList[k]? = some v ∧ v ∉ Γ.C
            · obtain ⟨v, hv1, hv2⟩ := hS
              have hc := comm_batch Γ A sh s₁ up (mv b v K 0) e (honMove_mv hv2 K 0) st S honest sg co
              rw [shS_mv_none b hb] at hc
              conv_rhs => rw [hc]
              refine ext_mean fun g => ?_
              rw [mean_map, mean_map]
              refine mean_congr _ fun u hu => congrArg g (Prod.ext rfl ?_)
              show act Γ b k K P u.2 = shZ (mv b v K 0) u.2
              cases hu' : u.2.1[b]? with
              | none => rw [act_dead Γ b k (live_none b k hu')]; exact Prod.ext (shS_mv_none b hu' v K 0).symm rfl
              | some B' =>
                rcases hs u hu with h | ⟨B, h1, h2, h3, h4⟩
                · rw [h, hb] at hu'; cases hu'
                · have e' : B' = B := new_get b hb (h4 ▸ hu')
                  subst e'
                  rw [act_live Γ b k ((live_iff hu').2 ⟨by rw [slotOf, h1]; exact hv1, hv2, by rw [h3]⟩)]
                  refine shZ_mv_congr b v K fun a ha => ?_
                  simp [natt, hu', h2] at ha
            · refine map_act_dead b k (fun u hu => ?_) K P
              cases hl : liveAt Γ b k u.2.1 with
              | none => rfl
              | some v =>
                obtain ⟨B', hu'⟩ := live_some hl
                rcases hs u hu with h | ⟨B, h1, h2, h3, h4⟩
                · rw [h, hb] at hu'; cases hu'
                · have e' : B' = B := new_get b hb (h4 ▸ hu')
                  subst e'
                  obtain ⟨h5, h6, -⟩ := (live_iff hu').1 hl
                  exact absurd ⟨v, by rw [← h1]; exact h5, h6⟩ hS
          · rintro ⟨B', v, hu', -, a, row, c, M, tag, h5, -⟩
            rcases hs u hu with h | ⟨B, h1, h2, h3, h4⟩
            · rw [h, hb] at hu'; cases hu'
            · have e' : B' = B := new_get b hb (h4 ▸ hu')
              subst e'
              rw [h3] at h5; cases h5
        | _ => cases hx
      · have hl := leaves_law' (parties_length Γ up (hEngine Γ A sh s₁) x (by simpa using hx) (st, e))
        have hn : ∀ u ∈ (law (hP Γ A sh s₁ up (.inr x) (st, e))).support, u.2.1[b]? = none := fun u hu =>
          List.getElem?_eq_none_iff.2 ((hl u hu).le.trans (List.getElem?_eq_none_iff.1 hb))
        exact ⟨map_act_dead b k fun u hu => live_none b k (hn u hu),
          mean_le _ fun u hu => hψ ▸ psiK_le_of_not_bad Γ b k (not_badK_none b k (hn u hu))⟩
end Steps

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {α : Type}

theorem law_runH' (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    law (runH H expandA Γ sh s₁ p) = lawWith (hostH H expandA Γ sh s₁) p ([], (0, fun _ _ => none)) :=
  Layer.law_serve (parties (fun y => call y) Γ (hEngine Γ Γ.a.2 sh s₁)) p ([], (0, fun _ _ => none))

theorem hostH_keep (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (z : ZH N r)
    (hz : InvH Γ sh s₁ z ∧ MaskOpen z) : ∀ u ∈ (hostH H expandA Γ sh s₁ x z).support, InvH Γ sh s₁ u.2 ∧ MaskOpen u.2 := by
  intro u hu
  refine ⟨hostH_invH H expandA hT x z hz.1 u hu, ?_⟩
  rcases x with y | x
  · exact Empty.elim y
  · exact leaves_law' (maskOpen_step Γ.a.2 (fun y : (W H expandA).Q => call y) (st := z.1) (e := z.2) hz.1 hz.2 x) u hu

/-- **One signer of one batch drops it on a passing tag with chance at most `q^-r`.** -/
theorem badK_le (hT : Γ.C.card < Γ.T) (b k : ℕ) (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    mean (lawWith (hostH H expandA Γ sh s₁) p ([], (0, fun _ _ => none))) (fun u => ind (BadK b k u.2.1)) ≤ dq r := by
  have hstep : ∀ (x : (W H expandA).Q ⊕ Ask N r) (z : ZH N r), InvH Γ sh s₁ z ∧ MaskOpen z →
      (∀ K P, ((slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)).map (fun u => (u.1, act Γ b k K P u.2)) =
        (slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)) ∧
      mean ((slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)) (fun u => psiK Γ b k u.2.1) ≤ psiK Γ b k z.1 := by
    intro x z hz
    rcases x with y | x
    · exact Empty.elim y
    · exact slot_step Γ.a.2 (fun y : (W H expandA).Q => call y) b k hT x z hz.1 hz.2
  have hkeep : ∀ (x : (W H expandA).Q ⊕ Ask N r) (z : ZH N r), InvH Γ sh s₁ z ∧ MaskOpen z →
      ∀ u ∈ ((slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)).support, InvH Γ sh s₁ u.2 ∧ MaskOpen u.2 := by
    intro x z hz u hu
    obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    refine hostH_keep H expandA Γ sh s₁ hT x w ?_ u hu
    obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    cases hv : liveAt Γ b k z.1 with
    | none => rw [act_dead Γ b k hv]; exact hz
    | some v => rw [act_live Γ b k hv]; exact ⟨invH_sh _ hz.1, maskOpen_sh _ hz.2⟩
  have h0 : InvH Γ sh s₁ (([] : State N r), (0, fun _ _ => none)) ∧
      MaskOpen (([] : State N r), ((0 : Hidden), (fun _ _ => none : Opened))) :=
    ⟨invH_nil Γ sh s₁, fun b a B t hf => by simp [find] at hf⟩
  have hk := Layer.mean_lawWith_kernel (h := hostH H expandA Γ sh s₁)
    (h' := fun x z => (slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)) (slotK Γ b k)
    (fun z => InvH Γ sh s₁ z ∧ MaskOpen z) hkeep (fun x z hz => (mix_of_inv Γ b k _ (hstep x z hz).1).symm) p h0
    fun u => ind (BadK b k u.2.1)
  rw [slotK_dead b k (live_none b k (by simp)), mean_pure] at hk
  rw [hk]
  calc _ ≤ mean (lawWith (fun x z => (slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)) p ([], (0, fun _ _ => none)))
        (fun u => psiK Γ b k u.2.1) := by
        refine mean_mono _ fun u _ => mean_le _ fun w hw => ?_
        obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
        rw [← psiK_act Γ b k g.1 (extP g.2) u.2]
        unfold psiK ind
        split_ifs <;> simp
    _ ≤ psiK Γ b k ([] : State N r) + (0 : ℕ) * 0 :=
        mean_lawWith_le_calls (h := fun x z => (slotK Γ b k z).bind (hostH H expandA Γ sh s₁ x)) (o := fun _ => false)
          (Ψ := fun z => psiK Γ b k z.1) (Inv := fun _ z => InvH Γ sh s₁ z ∧ MaskOpen z) (c := fun _ => false)
          (fun x z _ _ hz u hu => hkeep x z hz u hu) (fun x z _ _ hz => (hstep x z hz).2.trans le_self_add)
          (law_calls_false p) (law_calls_false p) h0
    _ ≤ dq r := by
        rw [mul_zero, add_zero]; exact psiK_le_of_not_bad Γ b k (not_badK_none b k (by simp))

/-- **In `hEngine`'s run, an honest signer drops a batch on a passing tag with chance at most `nb T q^-r`.** -/
theorem badO_runH_le (hT : Γ.C.card < Γ.T) {nb : ℕ}
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isBatch) nb) :
    mean (law (runH H expandA Γ sh s₁ p)) (fun v => ind (BadO Γ v.2.1)) ≤ nb * (Γ.T * ((q : ℝ≥0∞) ^ r)⁻¹) := by
  rw [law_runH']
  have hlen := lawWith_grows (h := hostH H expandA Γ sh s₁) (o := Sum.elim (fun _ => false) Ask.isBatch)
    (μ := fun z : ZH N r => (z.1.length : ℕ∞)) (k := 1) (fun x z u hu => by
      rcases x with y | x
      · exact Empty.elim y
      · by_cases hx : x.isBatch = true
        · cases x with
          | batch S honest sg co =>
            rcases leaves_law' (batch_shape (Γ := Γ) (sh := sh) (s₁ := s₁) Γ.a.2 (fun y : (W H expandA).Q => call y)
              S honest sg co z.1 z.2) u hu with h | ⟨B, -, -, -, h⟩
            · rw [h]; exact le_self_add
            · rw [h]; simp [Ask.isBatch]
          | _ => cases hx
        · rw [leaves_law' (parties_length Γ (fun y : (W H expandA).Q => call y) (hEngine Γ Γ.a.2 sh s₁) x
            (by simpa using hx) z) u hu]
          exact le_self_add) (law_calls_of_calls hp) ([], (0, fun _ _ => none))
  have hinv := lawWith_inv (h := hostH H expandA Γ sh s₁) (Inv := InvH Γ sh s₁)
    (fun x z hz u hu => hostH_invH H expandA hT x z hz u hu) p (invH_nil Γ sh s₁)
  calc _ ≤ mean (lawWith (hostH H expandA Γ sh s₁) p ([], (0, fun _ _ => none)))
        (fun u => ∑ b ∈ range nb, ∑ k ∈ range Γ.T, ind (BadK b k u.2.1)) := by
        refine mean_mono _ fun u hu => ?_
        refine le_trans (ind_mono fun ⟨b, a, B, t, i, row, c, M, tag, hf, hi, hc, ht⟩ => ?_)
          ((ind_exists_mem_le (range nb) fun b => ∃ k ∈ range Γ.T, BadK b k u.2.1).trans
            (sum_le_sum fun b _ => ind_exists_mem_le _ _))
        obtain ⟨hb, ha⟩ := find_some hf
        have h1 : u.2.1.length ≤ nb := by simpa using hlen u hu
        obtain ⟨k, hk, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (mem_sdiff.1 hi).1)
        refine ⟨b, mem_range.2 ((List.getElem?_eq_some_iff.1 hb).1.trans_le h1), k, mem_range.2 ?_, B, i, hb,
          List.getElem?_eq_some_iff.2 ⟨hk, e⟩, a, row, c, M, tag, hc, fun t' ht' => ?_⟩
        · rwa [Finset.length_toList, ((hinv u hu).1 b B hb).card] at hk
        · rw [ha] at ht'; cases ht'; exact ht
    _ ≤ ∑ b ∈ range nb, ∑ k ∈ range Γ.T, dq r := by
        rw [mean_sum]
        refine sum_le_sum fun b _ => ?_
        rw [mean_sum]
        exact sum_le_sum fun k _ => badK_le H expandA Γ sh s₁ hT b k p
    _ = _ := by simp [dq]
end Top

end GyreHelped.Blame
