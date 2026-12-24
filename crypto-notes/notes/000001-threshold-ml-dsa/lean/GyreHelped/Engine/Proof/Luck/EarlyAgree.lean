import GyreHelped.Engine.Proof.Check.Follow
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Luck.Path
import GyreHelped.Engine.Statement.Game
/-! # What a batch sends before a coin opens

The check reads its tape in order of places: the sharings of the joining coin, then for each fold its chunks, masks and the
sharings of its coin, then the mask of the degree test. So two tapes that agree below the places of a coin's sharings give the
same nodes up to the opening of that coin (`batch_coin`); and two tapes that agree below the degree test's mask give the same
nodes up to the last opening, and there too if the degree test's sum is the same (`batch_last`). The places are a function of
the inputs and of the count of pairs that the circuit's shows hold. -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Common Polynomial

variable {κ : ℕ} {S α β : Type}

/-- Two nodes of the same kind that send the same values. -/
def Same : Plan κ S α → Plan κ S β → Prop
  | .deal r n _, .deal r' n' _ => r = r' ∧ n = n'
  | .show v _, .show v' _ => v = v'
  | .echo _, .echo _ => True
  | .take _, .take _ => True
  | .list v _, .list v' _ => v = v'
  | .coin t _, .coin t' _ => t = t'
  | .sealed v _, .sealed v' _ => v = v'
  | .pass _, .pass _ => True
  | .stop, .stop => True
  | _, _ => False
theorem Same.refl (c : Plan κ S α) : Same c c := by cases c <;> simp [Same]
/-- The two plans stand at the same nodes before each input. -/
def Agree : Plan κ S α → Plan κ S β → List (Input κ) → Prop
  | _, _, [] => True
  | c, c', e :: V => Same c c' ∧ Agree (c.after e) (c'.after e) V
theorem agree_refl (c : Plan κ S α) (V : List (Input κ)) : Agree c c V := by
  induction V generalizing c with
  | nil => trivial
  | cons e V ih => exact ⟨Same.refl c, ih _⟩
theorem agree_stop (V : List (Input κ)) : Agree (.stop : Plan κ S α) (.stop : Plan κ S β) V := by
  induction V with
  | nil => trivial
  | cons e V ih => exact ⟨trivial, ih⟩
theorem agree_append {c : Plan κ S α} {c' : Plan κ S β} {V U : List (Input κ)} :
    Agree c c' (V ++ U) ↔ Agree c c' V ∧ Agree (c.run V) (c'.run V) U := by
  induction V generalizing c c' with
  | nil => simp [Agree]
  | cons e V ih => simp [Agree, ih, and_assoc]
theorem Agree.same {c : Plan κ S α} {c' : Plan κ S β} {W V : List (Input κ)} {e : Input κ} (h : Agree c c' (W ++ [e]))
    (hV : V <+: W) : Same (c.run V) (c'.run V) := by
  obtain ⟨U, rfl⟩ := hV
  rw [List.append_assoc, agree_append] at h
  cases U <;> exact h.2.1

theorem fits_of_ne_stop {c : Plan κ S α} {e : Input κ} {V : List (Input κ)} (h : c.run (e :: V) ≠ .stop) : c.Fits e := by
  by_contra hn
  refine h ?_
  rw [Plan.run_cons, show c.after e = .stop by cases c <;> cases e <;> simp_all [Plan.Fits, Plan.after], Plan.run_stop]
theorem inv_show {v k} {e : Input κ} {V} (h : (Plan.show v k : Plan κ S α).run (e :: V) ≠ .stop) :
    ∃ o, e = .shown o ∧ o.length = v.length := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | exact ⟨_, rfl, this⟩
theorem inv_list {v k} {e : Input κ} {V} (h : (Plan.list v k : Plan κ S α).run (e :: V) ≠ .stop) :
    ∃ ps, e = .listed ps ∧ ps.length = v.length := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | exact ⟨_, rfl, this⟩
theorem inv_sealed {v k} {e : Input κ} {V} (h : (Plan.sealed v k : Plan κ S α).run (e :: V) ≠ .stop) :
    ∃ ps, e = .sealed ps ∧ ps.length = v.length := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | exact ⟨_, rfl, this⟩
theorem inv_coin {t k} {e : Input κ} {V} (h : (Plan.coin t k : Plan κ S α).run (e :: V) ≠ .stop) : ∃ r, e = .coin r := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | exact ⟨_, rfl⟩
theorem inv_echo {k} {e : Input κ} {V} (h : (Plan.echo k : Plan κ S α).run (e :: V) ≠ .stop) : e = .echoed := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | rfl
theorem inv_take {k} {e : Input κ} {V} (h : (Plan.take k : Plan κ S α).run (e :: V) ≠ .stop) : e = .taken := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | rfl
theorem inv_deal {r n k} {e : Input κ} {V} (h : (Plan.deal r n k : Plan κ S α).run (e :: V) ≠ .stop) : e = .dealt := by
  have := fits_of_ne_stop h
  cases e <;> first | exact this.elim | rfl
theorem run_show {v k} {o : List (Fin κ → Fq)} (h : o.length = v.length) (V : List (Input κ)) :
    (Plan.show v k : Plan κ S α).run (.shown o :: V) = (k o).run V := by simp [Plan.after, h]
theorem run_list {v k} {ps : List Fq[X]} (h : ps.length = v.length) (V : List (Input κ)) :
    (Plan.list v k : Plan κ S α).run (.listed ps :: V) = (k ps).run V := by simp [Plan.after, h]
theorem run_sealed {v k} {ps : List Fq[X]} (h : ps.length = v.length) (V : List (Input κ)) :
    (Plan.sealed v k : Plan κ S α).run (.sealed ps :: V) = (k ps).run V := by simp [Plan.after, h]

/-- The nodes of a fold: a round of shows, an echo, the opening of a coin and the coin. -/
def foldShape (sh : List (Show S)) (l : List (S × ℕ)) (t : Tag) (N : Ext Fq → Prop)
    (K : List (Fin κ → Fq) → Ext Fq → Plan κ S α) : Plan κ S α :=
  .show sh fun o => .echo (.list l fun _ => .coin t fun r => if N r then .stop else K o r)
section Shape
variable {sh : List (Show S)} {l l₂ : List (S × ℕ)} {t : Tag} {N : Ext Fq → Prop} {K : List (Fin κ → Fq) → Ext Fq → Plan κ S α}
  {K₂ : List (Fin κ → Fq) → Ext Fq → Plan κ S β} {o : List (Fin κ → Fq)} {ps : List Fq[X]} {r : Ext Fq}
theorem foldShape_run (ho : o.length = sh.length) (hp : ps.length = l.length) (hr : ¬ N r) (V : List (Input κ)) :
    (foldShape sh l t N K).run (.shown o :: .echoed :: .listed ps :: .coin r :: V) = (K o r).run V := by
  simp [foldShape, Plan.after, ho, hp, hr]
theorem foldShape_agree (ho : o.length = sh.length) (hp : ps.length = l.length) (hr : ¬ N r) {V : List (Input κ)}
    (h : Agree (K₂ o r) (K o r) V) :
    Agree (foldShape sh l t N K₂) (foldShape sh l t N K) (.shown o :: .echoed :: .listed ps :: .coin r :: V) := by
  simpa [foldShape, Agree, Same, Plan.after, ho, hp, hr] using h
theorem foldShape_open (ho : o.length = sh.length) :
    Agree (foldShape sh l₂ t N K₂) (foldShape sh l t N K) [.shown o, .echoed] ∧
      ∃ k, (foldShape sh l₂ t N K₂).run [.shown o, .echoed] = .list l₂ k := by
  simp [foldShape, Agree, Same, Plan.after, ho]
theorem foldShape_long {e₁ e₂ e₃ e₄ : Input κ} {V : List (Input κ)} (h : (foldShape sh l t N K).run (e₁ :: e₂ :: e₃ :: e₄ :: V) ≠ .stop) :
    ∃ o ps r, o.length = sh.length ∧ ps.length = l.length ∧ ¬ N r ∧ e₁ = .shown o ∧ e₂ = .echoed ∧ e₃ = .listed ps ∧ e₄ = .coin r := by
  obtain ⟨o, rfl, ho⟩ := inv_show h
  rw [foldShape, run_show ho] at h
  obtain rfl := inv_echo h
  obtain ⟨ps, rfl, hp⟩ := inv_list (v := l) h
  rw [Plan.run_cons, Plan.after, run_list hp] at h
  obtain ⟨r, rfl⟩ := inv_coin h
  refine ⟨o, ps, r, ho, hp, fun hr => h ?_, rfl, rfl, rfl, rfl⟩
  simp [Plan.after, hr]
theorem foldShape_coin {W : List (Input κ)} (h : (foldShape sh l t N K).run (W ++ [.echoed, .listed ps]) ≠ .stop) :
    (∃ o, o.length = sh.length ∧ W = [.shown o]) ∨ ∃ o ps r W', o.length = sh.length ∧ ps.length = l.length ∧ ¬ N r ∧
      W = .shown o :: .echoed :: .listed ps :: .coin r :: W' := by
  match W, h with
  | [], h => obtain ⟨_, h, -⟩ := inv_show h; cases h
  | [e], h => obtain ⟨o, rfl, ho⟩ := inv_show h; exact .inl ⟨o, ho, rfl⟩
  | [_, _], h => obtain ⟨_, _, _, -, -, -, -, -, h, -⟩ := foldShape_long h; cases h
  | [_, _, _], h => obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := foldShape_long h; cases h
  | _ :: _ :: _ :: _ :: W', h =>
    obtain ⟨o, ps, r, h1, h2, h3, rfl, rfl, rfl, rfl⟩ := foldShape_long h
    exact .inr ⟨o, ps, r, W', h1, h2, h3, rfl⟩
theorem foldShape_pass {V : List (Input κ)} {a : α} (h : (foldShape sh l t N K).run V = .pass a) :
    ∃ o ps r V', o.length = sh.length ∧ ps.length = l.length ∧ ¬ N r ∧ V = .shown o :: .echoed :: .listed ps :: .coin r :: V' := by
  have hs : (foldShape sh l t N K).run V ≠ .stop := by rw [h]; simp
  match V, h, hs with
  | [], h, _ => cases h
  | [e], h, hs => obtain ⟨o, rfl, ho⟩ := inv_show hs; simp [foldShape, Plan.after, ho] at h
  | [e, e'], h, hs =>
    obtain ⟨o, rfl, ho⟩ := inv_show hs
    rw [foldShape, run_show ho] at hs h
    obtain rfl := inv_echo hs
    cases h
  | [e, e', e''], h, hs =>
    obtain ⟨o, rfl, ho⟩ := inv_show hs
    rw [foldShape, run_show ho] at hs h
    obtain rfl := inv_echo hs
    obtain ⟨ps, rfl, hp⟩ := inv_list (v := l) hs
    simp [Plan.after, hp] at h
  | _ :: _ :: _ :: _ :: V', _, hs =>
    obtain ⟨o, ps, r, h1, h2, h3, rfl, rfl, rfl, rfl⟩ := foldShape_long hs
    exact ⟨o, ps, r, V', h1, h2, h3, rfl⟩
end Shape

/-! ## The places of the check's tape -/

/-- The count of a fold's kept values. -/
def keptLen (K lo : ℕ) : ℕ := ((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).length
theorem keptLen_eq {K lo : ℕ} (h : lo ≤ K) : keptLen K lo = 2 * K - 2 * lo := by
  have hm : K ∈ List.range' lo (2 * K + 1 - 2 * lo) := List.mem_range'_1.2 ⟨h, by omega⟩
  have := List.length_erase_of_mem hm
  rw [(List.nodup_range' (s := lo) (n := 2 * K + 1 - 2 * lo)).erase_eq_filter, List.length_range'] at this
  unfold keptLen
  rw [show (fun x => decide (x ≠ K)) = (· != K) from funext fun x => by by_cases hx : x = K <;> simp [hx], this]
  omega
/-- The place of the sharings of a fold's coin, for a fold from place `i` on `len` entries. -/
def foldCoin (i len : ℕ) : ℕ := if 16 < len then i + 16 * keptLen 16 1 else i + 32 + 16 * keptLen (max len 1) 0
/-- The place of the sharings of the coin of the fold after `n` more. -/
def coinAt (κ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, len => foldCoin i len
  | n + 1, i, len => coinAt κ n (foldCoin i len + coinShares κ) ((len + 15) / 16)
/-- The place of the degree test's mask. -/
def lastAt (κ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, _ => i
  | fuel + 1, i, len => if 16 < len then lastAt κ fuel (foldCoin i len + coinShares κ) ((len + 15) / 16)
      else foldCoin i len + coinShares κ
theorem le_foldCoin (i len : ℕ) : i ≤ foldCoin i len := by unfold foldCoin; split_ifs <;> omega
theorem foldCoin_le_coinAt (κ : ℕ) : ∀ n i len, foldCoin i len ≤ coinAt κ n i len
  | 0, _, _ => le_rfl
  | n + 1, _, _ => ((Nat.le_add_right _ _).trans (le_foldCoin _ _)).trans (foldCoin_le_coinAt κ n _ _)
theorem le_lastAt (κ : ℕ) : ∀ fuel i len, i ≤ lastAt κ fuel i len
  | 0, _, _ => le_rfl
  | fuel + 1, i, len => by
    have := le_foldCoin i len
    have := le_lastAt κ fuel (foldCoin i len + coinShares κ) ((len + 15) / 16)
    unfold lastAt; split_ifs <;> omega
/-- The kept values of a schedule, as `checkCounts` counts them. -/
def keptOf (s : List ℕ) : ℕ := (s.dropLast.map fun K => 2 * K - 2).sum + (s.getLast?.map (2 * ·)).getD 0
theorem lastAt_le (κ : ℕ) : ∀ fuel i len, lastAt κ fuel i len ≤
    i + (scheduleTo fuel len).length * coinShares κ + 16 * keptOf (scheduleTo fuel len) + 32
  | 0, _, _ => by simp [lastAt]; omega
  | fuel + 1, i, len => by
    have ih := lastAt_le κ fuel (foldCoin i len + coinShares κ) ((len + 15) / 16)
    unfold lastAt scheduleTo
    split_ifs with h
    · have e : foldCoin i len = i + 480 := by rw [foldCoin, if_pos h, keptLen_eq (by omega)]
      have k : 30 + keptOf (scheduleTo fuel ((len + 15) / 16)) ≤ keptOf (16 :: scheduleTo fuel ((len + 15) / 16)) := by
        cases scheduleTo fuel ((len + 15) / 16) <;> simp [keptOf, List.getLast?_cons_cons]
        omega
      rw [List.length_cons, add_mul]
      omega
    · rw [foldCoin, if_neg h, keptLen_eq (by omega)]
      simp [keptOf]
      omega
theorem lastAt_le_counts (κ pairs : ℕ) : lastAt κ 8 (coinShares κ) pairs + 16 ≤ (checkCounts κ pairs).1 := by
  have := lastAt_le κ 8 (coinShares κ) pairs
  simp only [checkCounts, schedule_min, keptOf] at this ⊢
  rw [add_mul]
  omega
theorem lastAt_le_small (κ : ℕ) : ∀ fuel i len, lastAt κ fuel i len ≤ i + fuel * (coinShares κ + 544)
  | 0, _, _ => by simp [lastAt]
  | fuel + 1, i, len => by
    have ih := lastAt_le_small κ fuel (foldCoin i len + coinShares κ) ((len + 15) / 16)
    have e : foldCoin i len ≤ i + 544 := by
      unfold foldCoin; split_ifs <;> rw [keptLen_eq (by omega)] <;> omega
    unfold lastAt
    rw [add_mul]
    split_ifs <;> omega
/-- The count of coins among the inputs. -/
def coinsIn (V : List (Input κ)) : ℕ := (V.filter fun i => i matches .coin _).length

section Check
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- The opening of a coin's sharings from place `i`. -/
def coinList (τ' : ℕ → S) (i : ℕ) : List (S × ℕ) := (List.range (coinShares g.κ)).map fun j => (τ' (i + j), g.D₀)
theorem coinList_congr {τ₂ τ' : ℕ → S} {i : ℕ} (h : ∀ x < i + coinShares g.κ, τ₂ x = τ' x) : coinList g τ₂ i = coinList g τ' i :=
  List.map_congr_left fun j hj => by rw [h _ (by have := List.mem_range.1 hj; omega)]

/-- A vector of the fold at a point. -/
def foldAt (K lo len : ℕ) (w : ℕ → Ext S) (mask : Ext S) (x : Ext Fq) (p : ℕ) : Ext S :=
  interp lo (K + 1 - lo) (fun c => chunk K len w mask c p) x
/-- The place of a kept value among those of its fold. -/
def keptPos (K lo c : ℕ) : ℕ := if c < K then c - lo else c - lo - 1
/-- The shows of a fold. -/
def foldShows (τ' : ℕ → S) (K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) : List (Show S) :=
  ((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).flatMap fun (c : ℕ) => List.ofFn fun kk : Fin 16 =>
    prodShow ((List.range (if lo = 0 then 1 else (len + K - 1) / K)).map fun p =>
      (foldAt K lo len u a (.of ((c : ℕ) : Fq)) p, foldAt K lo len v b (.of ((c : ℕ) : Fq)) p)) (τ' (i + 16 * keptPos K lo c + kk)) kk
/-- A kept value of a fold. -/
def foldKept (τ' : ℕ → S) (K lo i : ℕ) (o : List (Fin g.κ → Fq)) (c : ℕ) : Ext S :=
  fun kk => kept pub (τ' (i + 16 * keptPos K lo c + kk)) (o.getD (16 * keptPos K lo c + kk) 0)
/-- The right side after a fold. -/
def foldZ (τ' : ℕ → S) (K lo i : ℕ) (z : Ext S) (o : List (Fin g.κ → Fq)) (r : Ext Fq) : Ext S :=
  interp lo (2 * K + 1 - 2 * lo)
    (fun c => if c = K then z - ∑ c' ∈ Ico 1 K, foldKept g pub τ' K lo i o c' else foldKept g pub τ' K lo i o c) r
theorem fold_shape (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S β) :
    fold g pub τ' f K lo a b i len u v z k = foldShape (foldShows τ' K lo a b i len u v) (coinList g τ' (i + 16 * keptLen K lo))
      (.coin (f + 1)) (IsNode lo (2 * K + 1 - 2 * lo)) fun o r =>
        k (i + 16 * keptLen K lo + coinShares g.κ) r (foldAt K lo len u a r) (foldAt K lo len v b r) (foldZ g pub τ' K lo i z o r) :=
  rfl
/-- A fold reads its tape below the place of its coin's sharings, but for their opening. -/
theorem fold_eq {τ₂ τ' : ℕ → S} (f : ℕ) {K lo : ℕ} (hlo : lo ≤ 1) (hK : 1 ≤ K) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S)
    (z : Ext S) (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S β)
    (h : ∀ x < i + 16 * keptLen K lo, τ₂ x = τ' x) :
    fold g pub τ₂ f K lo a b i len u v z k = foldShape (foldShows τ' K lo a b i len u v) (coinList g τ₂ (i + 16 * keptLen K lo))
      (.coin (f + 1)) (IsNode lo (2 * K + 1 - 2 * lo)) fun o r =>
        k (i + 16 * keptLen K lo + coinShares g.κ) r (foldAt K lo len u a r) (foldAt K lo len v b r) (foldZ g pub τ' K lo i z o r) := by
  have hk := keptLen_eq (hlo.trans hK)
  have hτ (c : ℕ) (h1 : lo ≤ c) (h2 : c < lo + (2 * K + 1 - 2 * lo)) (h3 : c ≠ K) (kk : Fin 16) :
      τ₂ (i + 16 * keptPos K lo c + kk) = τ' (i + 16 * keptPos K lo c + kk) :=
    h _ (by have := kk.2; unfold keptPos; split_ifs <;> omega)
  have e1 : foldShows τ₂ K lo a b i len u v = foldShows τ' K lo a b i len u v := List.flatMap_congr fun c hc => by
    obtain ⟨hc, hne⟩ := List.mem_filter.1 hc
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hc
    simp only [hτ c h1 h2 (by simpa using hne)]
  have e2 (o) (c : ℕ) (h1 : lo ≤ c) (h2 : c < lo + (2 * K + 1 - 2 * lo)) (h3 : c ≠ K) :
      foldKept g pub τ₂ K lo i o c = foldKept g pub τ' K lo i o c := funext fun kk => by rw [foldKept, hτ c h1 h2 h3]; rfl
  have e3 : foldZ g pub τ₂ K lo i z = foldZ g pub τ' K lo i z := by
    funext o r
    unfold foldZ interp
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hc
    dsimp only
    split_ifs with hc
    · rw [Finset.sum_congr rfl fun c' hc' => e2 o c' (by have := (Finset.mem_Ico.1 hc').1; omega)
        (by have := (Finset.mem_Ico.1 hc').2; omega) (Finset.mem_Ico.1 hc').2.ne]
    · rw [e2 o c h1 h2 hc]
  rw [fold_shape, e1, e3]

/-- One fold and the rest, on a tape that agrees below the place of the fold's coin. -/
theorem folds_eq (τ' : ℕ → S) (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) : ∃ (sh : List (Show S)) (N : Ext Fq → Prop)
    (U V : Ext Fq → ℕ → Ext S) (Z : List (Fin g.κ → Fq) → Ext Fq → Ext S), ∀ {β : Type} (τ₂ : ℕ → S)
    (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S β), (∀ x < foldCoin i len, τ₂ x = τ' x) →
    foldsTo g pub τ₂ last (fuel + 1) f i len u v z = foldShape sh (coinList g τ₂ (foldCoin i len)) (.coin (f + 1)) N fun o r =>
      if 16 < len then foldsTo g pub τ₂ last fuel (f + 1) (foldCoin i len + coinShares g.κ) ((len + 15) / 16) (U r) (V r) (Z o r)
      else last (foldCoin i len + coinShares g.κ) (U r 0) (V r 0) (Z o r) := by
  by_cases hl : 16 < len
  · refine ⟨foldShows τ' 16 1 0 0 i len u v, IsNode 1 (2 * 16 + 1 - 2 * 1), foldAt 16 1 len u 0, foldAt 16 1 len v 0,
      foldZ g pub τ' 16 1 i z, fun τ₂ last h => ?_⟩
    simp only [foldsTo, foldCoin, if_pos hl] at h ⊢
    exact fold_eq g pub f le_rfl (by omega) _ _ _ _ _ _ _ _ h
  · refine ⟨foldShows τ' (max len 1) 0 (Ext.read τ' i) (Ext.read τ' (i + 16)) (i + 32) len u v,
      IsNode 0 (2 * max len 1 + 1 - 2 * 0), foldAt (max len 1) 0 len u (Ext.read τ' i),
      foldAt (max len 1) 0 len v (Ext.read τ' (i + 16)), foldZ g pub τ' (max len 1) 0 (i + 32) z, fun τ₂ last h => ?_⟩
    simp only [foldsTo, foldCoin, if_neg hl] at h ⊢
    rw [show Ext.read τ₂ i = Ext.read τ' i from funext fun k => h _ (by have := k.2; omega),
      show Ext.read τ₂ (i + 16) = Ext.read τ' (i + 16) from funext fun k => h _ (by have := k.2; omega)]
    exact fold_eq g pub f (by omega) (le_max_right _ _) _ _ _ _ _ _ _ _ h

theorem coinsIn_fold (o : List (Fin κ → Fq)) (ps : List Fq[X]) (r : Ext Fq) (W : List (Input κ)) :
    coinsIn (.shown o :: .echoed :: .listed ps :: .coin r :: W) = coinsIn W + 1 := by simp [coinsIn]

/-- Up to the opening of a fold's coin, the folds read their tape below the places of that coin's sharings. -/
theorem folds_coin (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) {ps : List Fq[X]} {t : Tag} {k}
    (hl : ∀ i F G H W, (last i F G H).run (W ++ [.echoed, .listed ps]) ≠ .coin t k) : ∀ fuel f i len u v z W,
    (foldsTo g pub τ' last fuel f i len u v z).run (W ++ [.echoed, .listed ps]) = .coin t k →
    coinAt g.κ (coinsIn W) i len + coinShares g.κ ≤ lastAt g.κ fuel i len ∧ takesIn W = 0 ∧ ∀ {β : Type} (τ₂ : ℕ → S)
      (last₂ : ℕ → Ext S → Ext S → Ext S → Plan g.κ S β), (∀ x < coinAt g.κ (coinsIn W) i len, τ₂ x = τ' x) →
      Agree (foldsTo g pub τ₂ last₂ fuel f i len u v z) (foldsTo g pub τ' last fuel f i len u v z) (W ++ [.echoed]) ∧
      ∃ k', (foldsTo g pub τ₂ last₂ fuel f i len u v z).run (W ++ [.echoed]) =
        .list (coinList g τ₂ (coinAt g.κ (coinsIn W) i len)) k'
  | 0, _, _, _, _, _, _, W, h => by simp [foldsTo, Plan.run_stop] at h
  | fuel + 1, f, i, len, u, v, z, W, h => by
    obtain ⟨sh, N, U, V, Z, e⟩ := folds_eq g pub τ' fuel f i len u v z
    rw [e τ' last fun _ _ => rfl] at h ⊢
    rcases foldShape_coin (ne_of_eq_of_ne h (by simp)) with ⟨o, ho, rfl⟩ | ⟨o, ps', r, W', ho, hp, hr, rfl⟩
    · refine ⟨?_, rfl, fun τ₂ last₂ hτ => ?_⟩
      · have := le_lastAt g.κ fuel (foldCoin i len + coinShares g.κ) ((len + 15) / 16)
        show foldCoin i len + _ ≤ _
        unfold lastAt; split_ifs <;> omega
      · rw [e τ₂ last₂ hτ]
        exact foldShape_open ho
    · simp only [List.cons_append] at h ⊢
      rw [foldShape_run ho hp hr] at h
      by_cases hlen : 16 < len
      · rw [if_pos hlen] at h
        obtain ⟨h1, h2, h3⟩ := folds_coin τ' last hl fuel _ _ _ _ _ _ W' h
        rw [coinsIn_fold]
        refine ⟨by rw [lastAt, if_pos hlen]; exact h1, h2, fun τ₂ last₂ hτ => ?_⟩
        have hm := foldCoin_le_coinAt g.κ (coinsIn W') (foldCoin i len + coinShares g.κ) ((len + 15) / 16)
        have hm' := le_foldCoin (foldCoin i len + coinShares g.κ) ((len + 15) / 16)
        rw [coinAt] at hτ
        rw [e τ₂ last₂ fun x hx => hτ x (by omega), coinList_congr g fun x hx => hτ x (by omega)]
        obtain ⟨a1, k', a2⟩ := h3 τ₂ last₂ hτ
        exact ⟨foldShape_agree ho hp hr (by simpa only [if_pos hlen] using a1), k', by
          rw [foldShape_run ho hp hr, if_pos hlen]; exact a2⟩
      · rw [if_neg hlen] at h
        exact absurd h (hl _ _ _ _ W')

/-- Up to the last opening, the folds read their tape below the degree test's mask. -/
theorem folds_last (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) {a : α} : ∀ fuel f i len u v z V,
    (foldsTo g pub τ' last fuel f i len u v z).run V = .pass a → ∃ V₁ V₂ F G H, V = V₁ ++ V₂ ∧ takesIn V₁ = 0 ∧
      ∀ {β : Type} (τ₂ : ℕ → S) (last₂ : ℕ → Ext S → Ext S → Ext S → Plan g.κ S β), (∀ x < lastAt g.κ fuel i len, τ₂ x = τ' x) →
      Agree (foldsTo g pub τ₂ last₂ fuel f i len u v z) (foldsTo g pub τ' last fuel f i len u v z) V₁ ∧
      (foldsTo g pub τ₂ last₂ fuel f i len u v z).run V₁ = last₂ (lastAt g.κ fuel i len) F G H
  | 0, _, _, _, _, _, _, V, h => by simp [foldsTo, Plan.run_stop] at h
  | fuel + 1, f, i, len, u, v, z, W, h => by
    obtain ⟨sh, N, U, V, Z, e⟩ := folds_eq g pub τ' fuel f i len u v z
    rw [e τ' last fun _ _ => rfl] at h ⊢
    obtain ⟨o, ps, r, W', ho, hp, hr, rfl⟩ := foldShape_pass h
    rw [foldShape_run ho hp hr] at h
    by_cases hlen : 16 < len
    · rw [if_pos hlen] at h
      obtain ⟨V₁, V₂, F, G, H, rfl, h2, h3⟩ := folds_last τ' last fuel _ _ _ _ _ _ W' h
      refine ⟨.shown o :: .echoed :: .listed ps :: .coin r :: V₁, V₂, F, G, H, rfl, h2, fun τ₂ last₂ hτ => ?_⟩
      rw [lastAt, if_pos hlen] at hτ ⊢
      have hm := le_lastAt g.κ fuel (foldCoin i len + coinShares g.κ) ((len + 15) / 16)
      rw [e τ₂ last₂ fun x hx => hτ x (by omega), coinList_congr g fun x hx => hτ x (by omega)]
      obtain ⟨a1, a2⟩ := h3 τ₂ last₂ hτ
      exact ⟨foldShape_agree ho hp hr (by simpa only [if_pos hlen] using a1), by
        rw [foldShape_run ho hp hr, if_pos hlen]; exact a2⟩
    · refine ⟨[.shown o, .echoed, .listed ps, .coin r], W', U r 0, V r 0, Z o r, rfl, rfl, fun τ₂ last₂ hτ => ?_⟩
      rw [lastAt, if_neg hlen] at hτ ⊢
      rw [e τ₂ last₂ fun x hx => hτ x (by omega), coinList_congr g fun x hx => hτ x (by omega)]
      exact ⟨foldShape_agree ho hp hr trivial, by rw [foldShape_run ho hp hr, if_neg hlen]; rfl⟩
end Check
end GyreHelped.Engine.Luck.Hide
