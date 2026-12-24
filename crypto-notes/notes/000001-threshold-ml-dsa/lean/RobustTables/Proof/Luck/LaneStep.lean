import RobustTables.Proof.Luck.LaneMass
import RobustTables.Proof.Luck.LaneCalls
import RobustTables.Proof.Luck.LaneStart

/-! # (Z1): the potential -/
noncomputable section
namespace RobustTables.Luck.Lane
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed) (Z : X.Cheats)

abbrev Entry (X : Firm p) := (Bytes ⊕ X.Order) ⊕ Check p × Salt × Set Item
/-- A false point of a cheater passes the weights. -/
def Lucky (x : Check p) (M : Set Item) (s : X.State) (χ : Vec 5 X.F) : Prop :=
  (∀ y ∈ .coin x.v.list.coin :: x.v.list.items, y ∈ M) ∧ x.i.val < x.v.list.positions.length ∧ ∃ j ∈ x.S ∩ C,
    x.Z j ≠ x.truth C' key s.1 s.2.2 j ∧ Same x.second χ (x.Z j) (x.truth C' key s.1 s.2.2 j)
def Hit (L : X.Log) (s : X.State) (T : Tabs X) : Prop :=
  ∃ x t M χ, .inr (x, t, M) ∈ L ∧ T (aft (.lanes x.v x.i t)) = some χ ∧ Lucky C C' key x M s χ
/-- The cells of one view and position. -/
def Spot (v : View p) (i : Fin 16) (z : Cell X) : Prop := ∃ s, z = aft (.lanes v i s)
def share (T : Tabs X) : Entry X → ℕ∞ | .inr y => filled (Spot y.1.v y.1.i) T | _ => 0
def spent (L : X.Log) (T : Tabs X) : ℕ∞ := (L.map (share T)).sum
def checks (L : X.Log) : ℕ := L.countP Sum.isRight
def Above (n h' : ℕ) (L : X.Log) (T : Tabs X) : Prop := (n : ℕ∞) < spent L T ∨ h' < checks L
abbrev Site := (X.Net Z.σ × X.Log) × X.State × Tabs X
variable {Z}
def cost (n h' : ℕ) (σ : Site Z) : ℝ≥0∞ := if Above n h' σ.1.2 σ.2.2 then 0 else
  ind (Hit C C' key σ.1.2 σ.2.1 σ.2.2) + (n - (spent σ.1.2 σ.2.2 : ℝ≥0∞)) / 2 ^ 256 + p.f / Fintype.card X.F * (h' - checks σ.1.2 : ℕ)
structure Inv (σ : Site Z) : Prop where
  sane : Sane C key σ.2.1
  keyed : σ.2.1.2.1.desk.book.key ≠ none
  named : σ.2.1.1.names none ≠ none
  net : Netted g Z (σ.1.1, σ.2.1)
  log : ∀ x t M, .inr (x, t, M) ∈ σ.1.2 → M ⊆ σ.1.1.fixed ∧ σ.2.2 (aft (.lanes x.v x.i t)) ≠ none
abbrev lanes (H : Bytes → Out) (ν : Shares → PMF Pair) : Host X := mixed (cellLaw H ν) (fun z => ¬ LaneCell z) g
variable (Z) in
abbrev onDeed (H : Bytes → Out) (ν : Shares → PMF Pair) : (x : X.Deed) → Site Z → PMF (x.Reply × Site Z) :=
  under (onMove C C' Q key (lanes g H ν)) (noting C Z)

variable {C C' Q key g}
theorem some_ne {β : Type} {o : Option β} {a : β} (h : o = some a) : o ≠ none := by simp [h]
theorem cost_above {n h' : ℕ} {N : X.Net Z.σ} {L s T} (h : Above n h' L T) : cost C C' key n h' ((N, L), s, T) = 0 := if_pos h
theorem cost_below {n h' : ℕ} {N : X.Net Z.σ} {L s T} (h : ¬ Above n h' L T) : cost C C' key n h' ((N, L), s, T) =
    ind (Hit C C' key L s T) + (n - (spent L T : ℝ≥0∞)) / 2 ^ 256 + p.f / Fintype.card X.F * (h' - checks L : ℕ) := if_neg h
theorem spent_mono (L : X.Log) {T T' : Tabs X} (h : Grown T T') : spent L T ≤ spent L T' :=
  List.sum_le_sum fun y _ => by cases y; exacts [le_rfl, h.filled_le _]
theorem truth_stays {s t : X.State} (h : Sane C key s) (l : Later s t) (n : s.1.names none ≠ none) {x : Check p} (hi : x.i.val < x.v.list.positions.length)
    (m : ∀ y ∈ x.v.list.items, s.1.names (some y) ≠ none) : x.truth C' key t.1 t.2.2 = x.truth C' key s.1 s.2.2 := by
  have a : s.1.names (some (.attempt (position x.v x.i).attempt)) ≠ none := m _ (List.mem_flatMap.2 ⟨position x.v x.i, by
    simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi], by simp⟩)
  obtain ⟨m₀, e₀⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨m₁, e₁⟩ := Option.ne_none_iff_exists'.1 a
  funext j
  simp only [Check.truth, placesAt, Front.desk, Desk.at', Front.at', e₀, e₁, l.names _ _ e₀, l.names _ _ e₁, l.nonces _ (h.named _ a)]
theorem netted_laid {T : Tabs X} {u} : Netted (laid (fun z => ¬ LaneCell z) g T) Z u ↔ Netted g Z u := by
  have e (z : X.Early) : Fixed.early (laid (fun z => ¬ LaneCell z) g T) z = g.early z := if_pos (by simp [LaneCell])
  exact ⟨fun h => ⟨h.1, fun z y a => (h.2 z y a).trans (e z)⟩, fun h => ⟨h.1, fun z y a => (h.2 z y a).trans (e z).symm⟩⟩
theorem plays_of_mem {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {A : X.Player α} {s T r}
    (hr : r ∈ (lawWith (onMove C C' Q key (mixed ν P g)) A (s, T)).support) : Plays C C' Q key (laid P g r.2.2) A s r.1 r.2.1 ∧ Grown T r.2.2 := by
  have h := (mem_onMove C C' Q key _).1 hr
  exact ⟨mem_fixed_serve.1 (mem_fixed_laid h (Grown.refl _)), (grown_mixed h :)⟩
variable {ε : ℝ} {H : Bytes → Out} {ν : Shares → PMF Pair}
/-- An order keeps the facts and does not raise the potential. -/
theorem order_step (hk : Sound.Keeps) (hn : Sound.KeepsNet) (fine : X.Fine C C' ε) (n h' : ℕ) (z : Bytes ⊕ X.Order) {σ : Site Z} (i : Inv C key g σ) :
    ∀ r ∈ (onDeed C C' Q key g Z H ν (.inl z) σ).support, Inv C key g r.2 ∧ cost C C' key n h' r.2 ≤ cost C C' key n h' σ := by
  obtain ⟨⟨N, L⟩, s, T⟩ := σ
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨⟨⟨a, N'⟩, t, T'⟩, hw, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨pl, gr⟩ := plays_of_mem hw
  have k := plays_keep hk fine pl i.sane
  have nt := hn p X C C' Q ε key _ Z fine (.inl z) (N, s) a (N', t) pl i.sane i.keyed i.named (netted_laid.2 i.net)
  obtain ⟨k₀, e₀⟩ := Option.ne_none_iff_exists'.1 i.keyed
  obtain ⟨m₀, n₀⟩ := Option.ne_none_iff_exists'.1 i.named
  refine ⟨⟨k.1, some_ne (k.2.key _ e₀), some_ne (k.2.names _ _ n₀), netted_laid.1 nt.1, fun x u M hm => ?_⟩, ?_⟩
  · have := i.log x u M (by simpa using hm)
    obtain ⟨χ, e⟩ := Option.ne_none_iff_exists'.1 this.2
    exact ⟨this.1.trans nt.2.1, some_ne (gr _ _ e)⟩
  · have e1 : spent L T ≤ spent (.inl z :: L) T' := by simpa [spent, share] using spent_mono L gr
    have e2 : checks (.inl z :: L) = checks L := by simp [checks]
    show cost C C' key n h' ((N', .inl z :: L), t, T') ≤ cost C C' key n h' ((N, L), s, T)
    simp only [cost]
    by_cases o : Above n h' (.inl z :: L) T'
    · rw [if_pos o]; exact zero_le
    · rw [if_neg o, if_neg fun o' : Above n h' L T => o (o'.imp (fun h => h.trans_le e1) (e2 ▸ id)), e2]
      refine add_le_add (add_le_add (ind_mono ?_) (by gcongr)) le_rfl
      rintro ⟨x, u, M, χ, hm, e, l⟩
      have hm : .inr (x, u, M) ∈ L := by simpa using hm
      have := i.log x u M hm
      obtain ⟨χ', e'⟩ := Option.ne_none_iff_exists'.1 this.2
      have tr := truth_stays (C' := C') i.sane k.2 i.named l.2.1 fun y hy => (i.net.1 y (this.1 (l.1 y (List.mem_cons_of_mem _ hy)))).2
      obtain rfl : χ' = χ := Option.some.inj ((gr _ _ e').symm.trans e)
      exact ⟨x, u, M, χ', hm, e', l.1, l.2.1, by simpa only [tr] using l.2.2⟩
/-- A call of an oracle after the message leaves the state. -/
theorem onMove_ask (h : Host X) (z : X.Late) (s : X.State) (T : Tabs X) :
    onMove C C' Q key h (.inr (.late (.ask z))) (s, T) = (h (aft z) T).map fun r => (r.1, s, r.2) := by
  have : host C C' Q key (.inr (.late (.ask z))) s = (·, s) <$> call (R := Cell.Val) (aft z) := rfl
  simp only [onMove, under, this, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem onDeed_check (x : Check p) (N : X.Net Z.σ) (L : X.Log) (s : X.State) (T : Tabs X) :
    onDeed C C' Q key g Z H ν (.inr x) ((N, L), s, T) = (unif Salt).bind fun t => (lanes g H ν (aft (.lanes x.v x.i t)) T).map fun r =>
      ((t, r.1), (N, .inr (x, t, N.fixed) :: L), s, r.2) := by
  show (lawWith (onMove C C' Q key (lanes g H ν)) (noting C Z (.inr x) (N, L)) (s, T)).map _ = _
  simp only [noting, lawWith_sample_seq, lawWith_map, play, lawWith_call, PMF.map_bind]
  refine congrArg _ (funext fun t => ?_)
  erw [onMove_ask]
  simp only [PMF.map_comp]; rfl
theorem card_salt : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Salt = 256 ^ 32 := by simp [Salt]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem stale_le (v : View p) (i : Fin 16) (T : Tabs X) {k : ℕ} (hk : filled (Spot v i) T = k) :
    mean (unif Salt) (fun t => ind (T (aft (.lanes v i t)) ≠ none)) ≤ k / 2 ^ 256 := by
  rw [← card_salt]
  refine mean_unif_set {t | T (aft (.lanes v i t)) ≠ none} k ?_
  rw [← hk, ← (show Set.InjOn (fun t => (aft (.lanes v i t) : Cell X)) _ from fun _ _ _ _ e => by simpa using e).encard_image]
  exact Set.encard_le_encard (by rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, ht⟩)
theorem check_keeps (x : Check p) {σ : Site Z} (i : Inv C key g σ) : ∀ r ∈ (onDeed C C' Q key g Z H ν (.inr x) σ).support, Inv C key g r.2 := by
  obtain ⟨⟨N, L⟩, s, T⟩ := σ
  intro r hr
  rw [onDeed_check, PMF.mem_support_bind_iff] at hr
  obtain ⟨t, -, hr⟩ := hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have gr : Grown T y.2 := grown_mixed (c := call _) (by rwa [lawWith_call])
  refine ⟨i.sane, i.keyed, i.named, i.net, fun x' u M hm => ?_⟩
  rcases List.mem_cons.1 hm with e | hm
  · obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ u = t ∧ M = N.fixed := by simpa using e
    refine ⟨subset_rfl, ?_⟩
    rcases mem_mixed hy with h | h
    · exact (h.1 ⟨_, _, _, rfl⟩).elim
    · exact some_ne h.2.1
  · obtain ⟨χ, e⟩ := Option.ne_none_iff_exists'.1 (i.log x' u M hm).2
    exact ⟨(i.log x' u M hm).1, some_ne (gr _ _ e)⟩
/-- A run of (Z1) does not raise the mean of the potential. -/
theorem check_step (fine : X.Fine C C' ε) (n h' : ℕ) (x : Check p) {σ : Site Z} (i : Inv C key g σ) :
    mean (onDeed C C' Q key g Z H ν (.inr x) σ) (fun r => cost C C' key n h' r.2) ≤ cost C C' key n h' σ := by
  obtain ⟨⟨N, L⟩, s, T⟩ := σ
  rw [onDeed_check, mean_bind]
  simp only [mean_map]
  have cell (t : Salt) : ¬ ¬ LaneCell (aft (.lanes x.v x.i t) : Cell X) := not_not.2 ⟨_, _, _, rfl⟩
  have gr {t : Salt} {y} (hy : y ∈ (lanes g H ν (aft (.lanes x.v x.i t)) T).support) : Grown T y.2 := grown_mixed (c := call _) (by rwa [lawWith_call])
  have sp (t : Salt) {T' : Tabs X} (h : Grown T T') : filled (Spot x.v x.i) T + spent L T ≤ spent (.inr (x, t, N.fixed) :: L) T' :=
    add_le_add (h.filled_le _) (spent_mono L h)
  have ch (t : Salt) : checks (.inr (x, t, N.fixed) :: L) = checks L + 1 := List.countP_cons_of_pos rfl
  by_cases o : (n : ℕ∞) < filled (Spot x.v x.i) T + spent L T ∨ h' < checks L + 1
  · exact mean_le _ fun t _ => mean_le _ fun y hy => by
      rw [cost_above (o.imp (fun h => h.trans_le (sp t (gr hy))) (by rw [ch]; exact id))]; exact zero_le
  obtain ⟨o₁, o₂⟩ := not_or.1 o
  rw [not_lt] at o₁ o₂
  obtain ⟨k, ek⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) (le_self_add.trans o₁))
  obtain ⟨u, eu⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) (le_add_self.trans o₁))
  have kn : k + u ≤ n := by rw [← ek, ← eu] at o₁; exact_mod_cast o₁
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0∞, δ = p.f / Fintype.card X.F := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ind (Hit C C' key L s T) + ((n - (k + u) : ℕ) : ℝ≥0∞) / 2 ^ 256 + δ * (h' - (checks L + 1) : ℕ) := ⟨_, rfl⟩
  have one (t : Salt) : mean (lanes g H ν (aft (.lanes x.v x.i t)) T) (fun y => cost C C' key n h' ((N, .inr (x, t, N.fixed) :: L), s, y.2)) ≤
      ind (T (aft (.lanes x.v x.i t)) ≠ none) + (δ + c) := by
    have pt {y} (hy : y ∈ (lanes g H ν (aft (.lanes x.v x.i t)) T).support) :
        cost C C' key n h' ((N, .inr (x, t, N.fixed) :: L), s, y.2) ≤ ind (Lucky C C' key x N.fixed s y.1) + c := by
      by_cases a : Above n h' (.inr (x, t, N.fixed) :: L) y.2
      · rw [cost_above a]; exact zero_le
      rw [cost_below a, ch, hc, ← hδ, ← add_assoc, ← add_assoc]
      refine add_le_add (add_le_add ((ind_mono ?_).trans (ind_or_le _ _)) ?_) le_rfl
      · rintro ⟨x', u', M, χ, hm, e, l⟩
        rcases List.mem_cons.1 hm with e' | hm
        · obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ u' = t ∧ M = N.fixed := by simpa using e'
          rcases mem_mixed hy with h | h
          · exact (cell _ h.1).elim
          · exact .inl (Option.some.inj (e.symm.trans h.2.1) ▸ l)
        · obtain ⟨χ', e'⟩ := Option.ne_none_iff_exists'.1 (i.log x' u' M hm).2
          obtain rfl : χ' = χ := Option.some.inj ((gr hy _ _ e').symm.trans e)
          exact .inr ⟨x', u', M, χ', hm, e', l⟩
      · have := sp t (gr hy)
        rw [← ek, ← eu] at this
        rw [ENNReal.natCast_sub]
        gcongr
        exact_mod_cast ENat.toENNReal_le.2 this
    refine (mean_mono _ fun y hy => pt hy).trans ?_
    rw [mean_add_const, ← add_assoc]
    refine add_le_add ?_ le_rfl
    rcases e : T (aft (.lanes x.v x.i t)) with _ | χ
    · rw [lanes, mixed_none _ (fun z => ¬ LaneCell z) _ (cell t) e, mean_map, hδ]
      refine le_add_left ((mean_ind_mono _ fun χ _ l => l.2.2).trans (some_rare ?_ _ _ _ _ ?_))
      · have := fine.ok.holders.2.1; omega
      · exact (card_le_card (inter_subset_right.trans fine.sub)).trans fine.card.le
    · exact (mean_ind_le_one _ _).trans (by simp [ind_pos])
  refine (mean_mono _ fun t _ => one t).trans ?_
  rw [mean_add_const, cost_below (not_or.2 ⟨not_lt.2 (le_add_self.trans o₁), by omega⟩), ← hδ]
  refine (add_le_add (stale_le x.v x.i T ek.symm) le_rfl).trans (le_of_eq ?_)
  have e1 : ((n : ℝ≥0∞) - (spent L T : ℝ≥0∞)) = k + ((n - (k + u) : ℕ) : ℝ≥0∞) := by
    rw [← eu, ENat.toENNReal_coe, ← ENNReal.natCast_sub, ← Nat.cast_add]; congr 1; omega
  have e2 : ((h' - checks L : ℕ) : ℝ≥0∞) = 1 + ((h' - (checks L + 1) : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
  simp only [hc, e1, e2, ENNReal.add_div]; ring

end RobustTables.Luck.Lane
