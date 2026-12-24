import Glaze.Game.Quantum.Proof.Pool.TiedCalls
/-! # Coins and board on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Stays coin sec toss oracle mid pooling completing)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
variable {u u' : Up Γ} {co co' co₂ co₂' : CoinSt Γ} {b : Bureau Γ} {c : Clerk Γ} {T : Tab (Ora₂.Ans (Γ := Γ))} {σ : Ext}
theorem surplus_out {S size a n} (e : ¬ (n < size ∧ a ∈ S \ C)) : surplus g C K id S size a n = 0 := if_neg e
theorem deal_moved {p : Coins Γ} (hl : p.last ∈ p.set) (hc : p.last ∉ C) : (moved g C K id p).deal =
    p.deal.map fun v n l => v n l + surplus g C K id p.set (p.blocks * Γ.ρ.K) l n := by
  refine .trans ?_ (PMF.map_bind ..).symm
  refine congrArg (PMF.bind _) (funext fun x => .trans ?_ (PMF.pure_map ..).symm)
  refine congrArg PMF.pure (funext fun n => funext fun l => ?_)
  simp only [moved]
  by_cases h : n < p.blocks * Γ.ρ.K
  · simp only [dif_pos h, if_pos h]
    erw [dif_pos h]
    by_cases e : l = p.last
    · subst e
      have a : ∑ l ∈ p.set, surplus g C K id p.set (p.blocks * Γ.ρ.K) l n = ∑ l ∈ p.set \ C, surplus g C K id p.set (p.blocks * Γ.ρ.K) l n :=
        (sum_subset sdiff_subset fun l _ y => surplus_out fun z => y z.2).symm
      have a' : ∑ l ∈ p.set, (if l = p.last then -∑ a ∈ p.set \ C, surplus g C K id p.set (p.blocks * Γ.ρ.K) a n
          else surplus g C K id p.set (p.blocks * Γ.ρ.K) l n) = -surplus g C K id p.set (p.blocks * Γ.ρ.K) p.last n := by
        rw [← a, ← add_sum_erase _ _ hl, ← add_sum_erase _ _ hl, if_pos rfl, sum_congr rfl fun l y => if_neg (ne_of_mem_erase y)]; abel
      simp only [update_self, sum_add_distrib, a']; abel
    · simp only [update_of_ne e, if_neg e]
  · rw [surplus_out fun z => h z.1, dif_neg h]; erw [dif_neg h]; simp
/-- The coins after a member took its shares. -/
def took (p : Coins Γ) (i : Party Γ.ρ) (v : ℕ → Party Γ.ρ → Coin) : Coins Γ := { p with taken := insert i p.taken, shares := some v }
theorem take_both (rel : ∀ id, co'.coins id = (co.coins id).map (moved g C K id))
    (fit : ∀ id q, co.coins id = some q → q.last ∈ q.set ∧ q.last ∉ C ∧ q.blocks * Γ.ρ.K < 2 ^ 16) (S B) :
    ideal₂ (· ∈ C) (some i) (.take id S B) { coins := co.coins } = .pure (none, { coins := co.coins }) ∧
      ideal₂ (· ∈ C) (some i) (.take id S B) { coins := co'.coins } = .pure (none, { coins := co'.coins }) ∨
    ∃ p, ∃ μ : PMF (ℕ → Party Γ.ρ → Coin), co.coins id = some p ∧ p.set = S ∧ p.blocks = B ∧ i ∈ S ∧ i ∉ p.taken ∧
      ideal₂ (· ∈ C) (some i) (.take id S B) { coins := co.coins } = μ.map (fun v => (some (v · i), { coins := update co.coins id (some (took p i v)) })) ∧
      ideal₂ (· ∈ C) (some i) (.take id S B) { coins := co'.coins } = μ.map fun v => (some fun n => v n i + surplus g C K id S (B * Γ.ρ.K) i n,
        { coins := update co'.coins id (some (moved g C K id (took p i v))) }) := by
  have r := rel id
  rcases e : co.coins id with _ | p <;> rw [e] at r
  · exact .inl ⟨by simp only [ideal₂, e]; rfl, by simp only [ideal₂, r, Option.map_none]; rfl⟩
  by_cases x : p.set = S ∧ p.blocks = B ∧ i ∈ S ∧ i ∉ p.taken
  · refine .inr ⟨p, p.shares.elim p.deal pure, rfl, x.1, x.2.1, x.2.2.1, x.2.2.2, ?_, ?_⟩
    · simp only [ideal₂, e, if_pos x]; rfl
    · have y : (moved g C K id p).shares.elim (moved g C K id p).deal pure =
          (p.shares.elim p.deal pure).map fun v n l => v n l + surplus g C K id p.set (p.blocks * Γ.ρ.K) l n := by
        rcases z : p.shares with _ | v
        · rw [show (moved g C K id p).shares = none by simp [moved, z]]; exact deal_moved (fit id p e).1 (fit id p e).2.1
        · rw [show (moved g C K id p).shares = some _ by simp only [moved, z, Option.map_some]; rfl]
          exact (PMF.pure_map (fun v n l => v n l + surplus g C K id p.set (p.blocks * Γ.ρ.K) l n) v).symm
      simp only [ideal₂, r, Option.map_some]
      rw [if_pos (by exact x), y]
      obtain ⟨rfl, rfl, -⟩ := x
      exact PMF.bind_map ..
  · exact .inl ⟨by simp only [ideal₂, e, if_neg x]; rfl, by simp only [ideal₂, r, Option.map_some]; rw [if_neg (by exact x)]; rfl⟩
theorem law_takeL (S B) : lawWith (lowL g C D σ) (coin (.take i id S B)) (co, b, d, ()) =
    (ideal₂ (· ∈ C) (some i) (.take id S B) { coins := co.coins }).map fun r =>
      (r.1.map fun v => if i ∈ C then v else 0, { co with coins := r.2.coins }, b, d, ()) := by
  rw [law_coinL, coinLayer, lawWith_map, lawWith_sample]; simp only [PMF.map_comp]; rfl
theorem law_takeR (S B) : lawWith (lowR g C K) (coin (.take i id S B)) (co, T, ()) =
    (ideal₂ (· ∈ C) (some i) (.take id S B) { coins := co.coins }).map fun r =>
      (r.1.map fun v => if i ∈ C then v else 0, { co with coins := r.2.coins }, T, ()) := by
  rw [law_coinR, coinLayer, lawWith_map, lawWith_sample]; simp only [PMF.map_comp]; rfl
theorem later_coins {value} (grow : ∀ id q, co.coins id = some q → ∃ q', co₂.coins id = some q' ∧ q'.set = q.set ∧ q'.blocks = q.blocks ∧
    q.taken ⊆ q'.taken ∧ (q.shares ≠ none → q'.shares ≠ none)) : Later c value co c value co₂ := { (Later.refl : Later c value co c value co) with coins := grow }
/-- The coins change on both sides. -/
theorem Core.recoin (a : Core g C K k (u, co, b) c (u', co', T)) (x : Later c b.value co c b.value co₂) (lam : co₂.lam = co.lam) (lam' : co₂'.lam = co'.lam)
    (rel : ∀ id, co₂'.coins id = (co₂.coins id).map (moved g C K id))
    (fit : ∀ id q, co₂.coins id = some q → q.last ∈ q.set ∧ q.last ∉ C ∧ q.blocks * Γ.ρ.K < 2 ^ 16) : Core g C K k (u, co₂, b) c (u', co₂', T) :=
  ⟨a.still x rfl rfl rfl lam a.board a.joins a.tr a.tr' rel (lam'.trans (a.lam.trans lam.symm)) fit a.lists a.keys a.key a.pair a.marks
    (a.pages.later x a.marks a.marks rfl), a.tossed, a.checked⟩
theorem Core.put (a : Core g C K k (u, co, b) c (u', co', T)) {p : Coins Γ} (old : ∀ q, co.coins id = some q → p.set = q.set ∧ p.blocks = q.blocks ∧
    q.taken ⊆ p.taken ∧ (q.shares ≠ none → p.shares ≠ none)) (fit : p.last ∈ p.set ∧ p.last ∉ C ∧ p.blocks * Γ.ρ.K < 2 ^ 16) :
    Core g C K k (u, { co with coins := update co.coins id (some p) }, b) c (u', { co' with coins := update co'.coins id (some (moved g C K id p)) }, T) := by
  refine a.recoin (later_coins fun id' q e => ?_) rfl rfl (fun id' => ?_) fun id' q e => ?_ <;> by_cases x : id' = id
  · subst x; exact ⟨p, update_self .., old q e⟩
  · exact ⟨q, (update_of_ne x ..).trans e, rfl, rfl, Subset.rfl, fun y => y⟩
  · subst x; simp
  · simpa only [update_of_ne x] using a.coins id'
  · subst x; obtain rfl : p = q := by simpa using e
    exact fit
  · exact a.fit id' q ((update_of_ne x ..).symm.trans e)
theorem Core.take (a : Core g C K k (u, co, b) c (u', co', T)) {p} (e : co.coins id = some p) (v) :
    Core g C K k (u, { co with coins := update co.coins id (some (took p i v)) }, b) c
      (u', { co' with coins := update co'.coins id (some (moved g C K id (took p i v))) }, T) :=
  a.put (fun q x => by obtain rfl := Option.some.inj (e.symm.trans x); exact ⟨rfl, rfl, subset_insert .., fun _ => nofun⟩) (a.fit id p e)
theorem Core.reboard (a : Core g C K k (u, co, b) c (u', co', T)) (z) : Core g C K k ({ u with board := z }, co, b) c ({ u' with board := z }, co', T) :=
  ⟨{ a.toBase with board := rfl }, a.tossed, a.checked⟩
/-- A call of coins or board that the clerk passes on. -/
theorem ideal_low (a : Core g C K k (u, co, b) c (u', co', T)) (cl y) (n : ∀ id S B last named, cl = none → y ≠ .make id S B last named) :
    Until (·.2.2.1.bad) (fun r r' => r.1.1 = r'.1.1 ∧ r.2.2.2 = (d, ()) ∧ r.1.2.seats = u.seats ∧ Core g C K k (r.1.2, r.2.1, r.2.2.1) c (r'.1.2, r'.2.1, r'.2.2.1))
      (lawWith (lowL g C D 0) (upper C Qa Qr (.ideal cl y) u) (co, b, d, ())) (lawWith (lowR g C K) (upper C Qa Qr (.ideal cl y) u') (co', T, ())) := by
  have board (cl) (y : Ask₂ Γ) : Until (·.2.2.1.bad) (fun r r' => r.1.1 = r'.1.1 ∧ r.2.2.2 = (d, ()) ∧ r.1.2.seats = u.seats ∧
      Core g C K k (r.1.2, r.2.1, r.2.2.1) c (r'.1.2, r'.2.1, r'.2.2.1))
      (lawWith (lowL g C D 0) ((fun r => (some r.1, { u with board := r.2 })) <$> sample (ideal₂ (· ∈ C) cl y u.board)) (co, b, d, ()))
      (lawWith (lowR g C K) ((fun r => (some r.1, { u' with board := r.2 })) <$> sample (ideal₂ (· ∈ C) cl y u'.board)) (co', T, ())) := by
    rw [lawWith_map, lawWith_map, lawWith_sample, lawWith_sample, PMF.map_comp, PMF.map_comp, show u'.board = u.board from a.board]
    exact .maps _ fun r _ _ => ⟨rfl, rfl, rfl, a.reboard r.2⟩
  simp only [upper]
  split_ifs with h
  · rcases cl with _ | j
    · cases y
      case make => exact (n _ _ _ _ _ rfl rfl).elim
      all_goals exact board _ _
    · cases y
      case take id S B =>
        dsimp only
        rw [lawWith_map, lawWith_map, law_takeL, law_takeR, PMF.map_comp, PMF.map_comp]
        rcases take_both (i := j) (id := id) a.coins a.fit S B with ⟨e, e'⟩ | ⟨p, μ, e, -, -, -, -, x, x'⟩
        · rw [e, e', PMF.pure_map, PMF.pure_map]; exact .pure fun _ => ⟨rfl, rfl, rfl, a⟩
        · rw [x, x', PMF.map_comp, PMF.map_comp]
          refine .maps _ fun v _ _ => ⟨?_, rfl, rfl, a.take e v⟩
          simp only [comp_apply, Option.map_some, surplus_out fun z => (mem_sdiff.1 z.2).2 (h j rfl), add_zero]
      all_goals exact board _ _
  · exact .pure fun _ => ⟨rfl, rfl, rfl, a⟩
theorem gives_renamed {s : Hall Γ} (pair : ∀ l ∈ C, ∀ i, c.pair l i = pairKey K l i) (S B last named) :
    Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (c.renamed C id S B last named)
      (moved g C K id { set := S, blocks := B, last, named }).named := by
  refine (Gives.each fun n => .members fun a _ => (Gives.members fun l hl =>
    gives_excess (z := .pads (c.pair l a) id (min a l) (max a l) n.val) rfl).map _).seq ((Gives.pure _).as ?_)
  funext n l
  have e (h : n < B * Γ.ρ.K) (a) : (if a ∈ S \ C then signed S a fun l => if l ∈ S ∩ C then g.mine (.pads (c.pair l a) id (min a l) (max a l) n) -
      g.extra (.pub (.pads (c.pair l a) id (min a l) (max a l) n)) else 0 else 0) = surplus g C K id S (B * Γ.ρ.K) a n := by
    simp only [surplus, h, true_and]
    split_ifs
    · exact congrArg _ (funext fun l => by split_ifs with y; exacts [by rw [pair l (mem_inter.1 y).2], rfl])
    · rfl
  simp only [moved]
  by_cases h : n < B * Γ.ρ.K
  · simp only [dif_pos h, if_pos h, e h]
  · rw [dif_neg h, if_neg h]
theorem law_idealL (cl y) (w : Room Γ) : lawWith (topL g C D Qa Qr) (calling C Qa Qs Qr k (.ideal cl y) w.1) (w.2, d, ()) =
    (lawWith (lowL g C D 0) (upper C Qa Qr (.ideal cl y) w.2.1) (w.2.2.1, w.2.2.2, d, ())).map fun r => ((r.1.1, w.1), (r.1.2, r.2.1, r.2.2.1), r.2.2.2) := by
  rw [calling, lawWith_map, law_plainL fun _ => rfl, PMF.map_comp]; rfl
theorem law_idealR (cl y) (s : Hall Γ) : lawWith (deskR g C K k D Qa Qs Qr) (outside (.ideal cl y)) (d, s, ()) =
    (lawWith (lowR g C K) (upper C Qa Qr (.ideal cl y) s.2.1) (s.2.2.1, s.2.2.2, ())).map fun r => (r.1.1, d, (s.1, r.1.2, r.2.1, r.2.2.1), ()) := by
  rw [law_outside, calling, lawWith_map, law_midR, PMF.map_comp, PMF.map_comp]; rfl
theorem law_make {ω : Type} (h : Host (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Coin) Rest.Ans) ω) (S B last named) (x : ω) :
    lawWith (under h (coinLayer (R := Rest.Ans) C false)) (upper C Qa Qr (.ideal none (.make id S B last named)) u) (co, x) = .pure ((some (), u),
      if co.coins id = none ∧ #S = Γ.ρ.T ∧ B * Γ.ρ.K < 2 ^ 16 ∧ last ∈ S ∧ last ∉ C then
        { co with coins := update co.coins id (some { set := S, blocks := B, last, named }) } else co, x) := by
  simp only [upper, Option.not_mem_none, false_imp_iff, implies_true, if_true, lawWith_map, coin, lawWith_call, under, coinLayer, lawWith_sample, ideal₂,
    true_and]
  erw [PMF.pure_map]
  simp only [PMF.pure_map]
  split_ifs <;> rfl
theorem stepped_ideal (cl y) : Stepped g C K k D Qa Qs Qr (.ideal cl y) := fun w c s d a => by
  by_cases n : ∀ id S B last named, cl = none → y ≠ .make id S B last named
  · have e : clerking (V := V) C (.inl (.ideal cl y)) c = (·, c) <$> outside (.ideal cl y) := by
      rcases cl with _ | j
      · cases y
        case make => exact (n _ _ _ _ _ rfl rfl).elim
        all_goals rfl
      · cases y <;> rfl
    rw [law_idealL, e, lawWith_map, law_idealR, PMF.map_comp]
    exact .map ((ideal_low a.core cl y n).mono fun r r' _ x => ⟨x.1, congrArg Prod.fst x.2.1, a.log, a.own, x.2.2.1 ▸ a.owed, x.2.2.2⟩)
  push Not at n
  obtain ⟨id, S, B, last, named, rfl, rfl⟩ := n
  rw [law_idealL, clerking]
  erw [law_make]
  rw [PMF.pure_map]
  by_cases small : B * Γ.ρ.K < 2 ^ 16
  · rw [if_pos small, (gives_renamed a.core.pair S B last named).then_eq, lawWith_map, law_idealR]
    erw [law_make]
    rw [PMF.pure_map, PMF.pure_map]
    refine .pure fun _ => ⟨rfl, rfl, a.log, a.own, a.owed, ?_⟩
    have e : s.2.2.1.coins id = none ↔ w.2.2.1.coins id = none := by rw [a.core.coins id, Option.map_eq_none_iff]
    simp only [e]
    split_ifs with x
    · exact Core.put (p := { set := S, blocks := B, last, named }) a.core (fun q y => by simp [x.1] at y) ⟨x.2.2.2.1, x.2.2.2.2, small⟩
    · exact a.core
  · rw [if_neg small, if_neg fun x => small x.2.2.1]
    exact .pure fun _ => ⟨rfl, rfl, a⟩
end Glaze.Game.Quantum.Pool
