import Refine.GlazeEngine.Statement.Calls
import Refine.Glaze.Proof.Draw.Hashes
import Refine.MoulinUnaided.Proof.DealKeys
/-! # src/pads.rs: one coin -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust glaze_engine
open Refine.Glaze (Flow Canon Canons CoinWords coinOf fp drawF draws below Runs)
open Refine.Glaze.Play (coin field)
open Refine.Mldsa (Gives)
open _root_.Glaze.Game.OnEngine (coinAt)

/-- The five MACs of a coin of the game. -/
def macAt (x : Glaze.Game.Coin) : Fin 5 → Glaze.Game.Ext := Fin.cons x.2.2.2.1 x.2.2.2.2
/-- The words of a coin, one by one. -/
structure Words (c : glaze.session.Coin) (x : Glaze.Game.Coin) : Prop where
  e : Canon c.e ∧ fp c.e = field x.1
  mu : ∀ j : Fin 4, Canon c.mu.val[j.val]! ∧ fp c.mu.val[j.val]! = field (x.2.1 j)
  key : ∀ l : Fin 3, Canon c.key.val[l.val]! ∧ fp c.key.val[l.val]! = field (x.2.2.1 l)
  macs : ∀ (v : Fin 5) (l : Fin 3), Canon (c.macs.val[v.val]!).val[l.val]! ∧ fp (c.macs.val[v.val]!).val[l.val]! = field (macAt x v l)
theorem map_at {N : Usize} (a : Std.Array glaze_proof.field.Fp N) {j : ℕ} (h : j < N.val) : (a.val.map fp)[j]! = fp a.val[j]! := by
  rw [getElem!_pos (a.val.map fp) _ (by simpa), getElem!_pos a.val _ (by simpa), List.getElem_map]
theorem canons_iff {N : Usize} (a : Std.Array glaze_proof.field.Fp N) : (∀ w ∈ a.val, Canon w) ↔ ∀ j : Fin N.val, Canon a.val[j.val]! := by
  refine ⟨fun h j => ?_, fun h w hw => ?_⟩
  · rw [getElem!_pos a.val _ (by simp)]; exact h _ (List.getElem_mem _)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have := h ⟨j, by simpa using hj⟩
    rwa [getElem!_pos a.val _ hj] at this
theorem three_iff (a : Std.Array glaze_proof.field.Fp 3#usize) (y : Glaze.Game.Ext) :
    Glaze.threeOf a = Glaze.Play.ext y ↔ ∀ l : Fin 3, fp a.val[l.val]! = field (y l) := by
  unfold Glaze.threeOf Glaze.three Glaze.Play.ext
  rw [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact forall_congr' fun l => by rw [map_at a l.isLt]
theorem words_iff {c x} : Words c x ↔ CoinWords c ∧ coinOf c = coin x := by
  have m (v : Fin 5) : (Fin.cons (Glaze.Play.ext x.2.2.2.1) fun j => Glaze.Play.ext (x.2.2.2.2 j) : Fin 5 → _) v = Glaze.Play.ext (macAt x v) := by
    refine Fin.cases rfl (fun _ => rfl) v
  have rows : (∀ a ∈ c.macs.val, ∀ w ∈ a.val, Canon w) ↔ ∀ (v : Fin 5) (l : Fin 3), Canon (c.macs.val[v.val]!).val[l.val]! := by
    refine ⟨fun h v => (canons_iff _).1 (h _ ?_), fun h a ha => ?_⟩
    · rw [getElem!_pos c.macs.val _ (by simp)]; exact List.getElem_mem _
    · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem ha
      have := h ⟨v, by simpa using hv⟩
      rw [getElem!_pos c.macs.val _ hv] at this
      exact (canons_iff _).2 this
  simp only [CoinWords, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap]
  rw [rows]
  simp only [canons_iff, coinOf, coin,
    Glaze.Coin.mk.injEq, funext_iff, m, three_iff, Glaze.fourOf, Glaze.four, Glaze.Play.four]
  have mu (j : Fin 4) := map_at c.mu j.isLt
  simp only [mu]
  exact ⟨fun h => ⟨⟨h.e.1, ⟨fun j => (h.mu j).1, fun l => (h.key l).1⟩, fun v l => (h.macs v l).1⟩, h.e.2, fun j => (h.mu j).2, fun l => (h.key l).2,
    fun v l => (h.macs v l).2⟩, fun ⟨⟨a, ⟨b, c⟩, d⟩, e, f, g, h⟩ => ⟨⟨a, e⟩, fun j => ⟨b j, f j⟩, fun l => ⟨c l, g l⟩, fun v l => ⟨d v l, h v l⟩⟩⟩
theorem coins_iff {v n u} : CoinsAre v n u ↔ v.length = n ∧ ∀ k (h : k < v.length), Words v[k] (u k) := by
  simp only [CoinsAre, words_iff]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨List.ext_getElem (by simp [a]) fun k h _ => ?_, fun c hc => ?_⟩⟩
  · have len : v.length = n := by simpa using congrArg List.length a
    exact ⟨len, fun k h => ⟨b _ (List.getElem_mem h), by
      have := List.getElem_of_eq a (i := k) (by simpa)
      rw [List.getElem_map] at this; simpa using this⟩⟩
  · simpa using (b k (by simpa using h)).2
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact (b k hk).1
theorem field_val (y : Glaze.F) : field (y.val : Glaze.Game.Score) = y := by rw [map_natCast, ZMod.natCast_zmod_val]
/-- The pad with its sign. -/
def signed (add : Bool) (y : Glaze.Game.Coin) : Glaze.Game.Coin := if add then y else -y

variable [X : glaze_engine.Ext]
abbrev Row := Std.Array glaze_proof.field.Fp 23#usize
/-- One draw below P, as an element. -/
def oneF (f : Flow) (j : ℕ) : Option (Glaze.F × ℕ) := (below Moulin.P f j).map fun (x, k) => ((x : Glaze.F), k)
theorem drawn_runs {f i} (d) (hd : Gives d f i) (add : Bool) (x : Row) (hx : Canons x.val) :
    Runs (pads.pad_coin_loop0 ⟨0#usize, 23#usize⟩ d add x) (draws (oneF f) 23 i) fun r y => Gives r.1 f y.2 ∧
      ∀ v < 23, Canon r.2.val[v]! ∧ fp r.2.val[v]! = if add then y.1[v]! else -y.1[v]! := by
  unfold pads.pad_coin_loop0
  refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ ∀ v < xs.length, Canon s.2.val[v]! ∧
    fp s.2.val[v]! = if add then xs[v]! else -xs[v]!) _ 23#usize _ i ⟨hd, nofun⟩ ?_ ?_
  · rintro k it it' ⟨s, a⟩ xs j hk e len ⟨h1, h2⟩
    have hk : k.val < 23 := hk
    simp only [pads.pad_coin_loop0.body, e, bind_tc_ok]
    refine Runs.step (spec_mono Glaze.P_spec fun p hp => ?_)
    have r := Glaze.below_runs s p h1 (by rw [hp]; decide) (by rw [hp]; decide)
    rw [hp] at r
    refine Runs.map r ?_
    rintro ⟨z, d1⟩ ⟨y, j'⟩ - ⟨hz, g⟩
    refine spec_bind (Glaze.new_spec z) fun t ⟨ct, ht⟩ => spec_bind (Pₘ := fun u => Canon u ∧ fp u = if add then (y : Glaze.F) else -(y : Glaze.F)) ?_
      fun u hu => ?_
    · dsimp only at hz
      cases add
      · exact spec_mono (Glaze.neg_spec t ct) fun u h => ⟨h.1, by rw [h.2, ht, hz]; rfl⟩
      · exact (spec_ok _).2 ⟨ct, by rw [ht, hz]; rfl⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, g, fun v hv => ?_⟩
    rw [List.length_append, List.length_singleton] at hv
    dsimp only
    rw [hb, Array.set_val_eq, getElem!_pos _ v (by simp; omega), List.getElem_set]
    split
    · rename_i c; subst c
      rwa [getElem!_pos (xs ++ _) _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_singleton]
    · rw [← getElem!_pos a.val v (by simp; omega), getElem!_pos (xs ++ _) _ (by simp; omega), List.getElem_append_left (by omega),
        ← getElem!_pos xs v (by omega)]
      exact h2 v (by omega)
  · rintro it it' ⟨s, a⟩ xs j e len ⟨h1, h2⟩
    simp only [pads.pad_coin_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, fun v hv => h2 v (len ▸ hv)⟩
variable {x : Row} {y : ℕ → Glaze.F} (hx : ∀ v < 23, Canon x.val[v]! ∧ fp x.val[v]! = y v)
omit X in
/-- One entry takes a new value. -/
theorem set_at {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : Usize) (hi : i.val < N.val) (t : α) (j : ℕ) :
    (a.set i t).val[j]! = if j = i.val then t else a.val[j]! := by
  rw [Array.set_val_eq]
  split
  · rename_i c; subst c; rw [getElem!_pos _ _ (by simpa)]; simp
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
include hx
theorem mu_spec (a : Std.Array glaze_proof.field.Fp 4#usize) (ha : ∀ j < 4, Canon a.val[j]!) :
    pads.pad_coin_loop1 ⟨0#usize, 4#usize⟩ a x ⦃ r => ∀ j < 4, Canon r.val[j]! ∧ fp r.val[j]! = fp a.val[j]! + y (1 + j) ⦄ := by
  unfold pads.pad_coin_loop1
  refine index_loop _ (fun k (r : Std.Array _ 4#usize) => ∀ j < 4, Canon r.val[j]! ∧ fp r.val[j]! = fp a.val[j]! + if j < k then y (1 + j) else 0)
    _ _ _ _ (by simp) (fun j hj => ⟨ha j hj, by simp⟩) ?_ ?_
  · intro k it it' r hk e h
    have hk : k.val < 4 := hk
    simp only [pads.pad_coin_loop1.body, e, bind_tc_ok]
    step as ⟨f, back, hf, hb⟩
    step as ⟨i, hi⟩
    step as ⟨g, hg⟩
    have f0 := h k hk; have g0 := hx i (by omega)
    rw [getElem!_pos _ _ (by simp; omega)] at f0 g0
    refine spec_bind (Glaze.add_assign_spec f g (hf ▸ f0.1) (hg ▸ g0.1)) fun t ht => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [hb, set_at r k hk]
    split
    · rename_i c; subst c
      exact ⟨ht.1, by rw [ht.2, hf, hg, f0.2, g0.2, hi, if_neg (by omega), if_pos (by omega), add_zero]⟩
    · exact ⟨(h j hj).1, (h j hj).2.trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
  · intro it it' r e h
    simp only [pads.pad_coin_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by simpa [show j < 4 from hj] using h j hj⟩
abbrev Macs := Std.Array (Std.Array glaze_proof.field.Fp 3#usize) 5#usize
theorem column_spec (a : Macs) (ha : ∀ v < 5, ∀ l < 3, Canon (a.val[v]!).val[l]!) (c : Usize) (hc : c.val < 3) :
    pads.pad_coin_loop2_loop0 ⟨0#usize, 5#usize⟩ a x c ⦃ r => ∀ v < 5, ∀ l < 3, Canon (r.val[v]!).val[l]! ∧
      fp (r.val[v]!).val[l]! = fp (a.val[v]!).val[l]! + if l = c.val then y (8 + 3 * v + l) else 0 ⦄ := by
  unfold pads.pad_coin_loop2_loop0
  refine index_loop _ (fun k (r : Macs) => ∀ v < 5, ∀ l < 3, Canon (r.val[v]!).val[l]! ∧
    fp (r.val[v]!).val[l]! = fp (a.val[v]!).val[l]! + if l = c.val ∧ v < k then y (8 + 3 * v + l) else 0)
    _ _ _ _ (by simp) (fun v hv l hl => ⟨ha v hv l hl, by simp⟩) ?_ ?_
  · intro k it it' r hk e h
    have hk : k.val < 5 := hk
    simp only [pads.pad_coin_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨row, back, hrow, hb⟩
    step as ⟨f, back', hf, hb'⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨g, hg⟩
    have er : r.val[k.val]! = row := by rw [hrow, getElem!_pos _ _ (by simpa)]
    have f0 := h k hk c hc; have g0 := hx i2 (by omega)
    rw [er] at f0
    rw [getElem!_pos _ _ (by simp; omega)] at f0 g0
    refine spec_bind (Glaze.add_assign_spec f g (hf ▸ f0.1) (hg ▸ g0.1)) fun t ht => (spec_ok _).2 ⟨_, rfl, fun v hv l hl => ?_⟩
    rw [hb, hb', set_at r k hk]
    split
    · rename_i s; subst s
      rw [set_at row c hc]
      split
      · rename_i s; subst s
        exact ⟨ht.1, by rw [ht.2, hf, hg, f0.2, g0.2, hi2, hi1, hi, if_neg (by omega), if_pos (by omega), add_zero]⟩
      · have := h k hk l hl
        rw [er] at this
        exact ⟨this.1, this.2.trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
    · exact ⟨(h v hv l hl).1, (h v hv l hl).2.trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
  · intro it it' r e h
    simp only [pads.pad_coin_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun v hv l hl => by simpa [show v < 5 from hv] using h v hv l hl⟩
theorem keyed_spec (a : Std.Array glaze_proof.field.Fp 3#usize) (ha : ∀ l < 3, Canon a.val[l]!) (m : Macs)
    (hm : ∀ v < 5, ∀ l < 3, Canon (m.val[v]!).val[l]!) : pads.pad_coin_loop2 ⟨0#usize, 3#usize⟩ a m x ⦃ r =>
      (∀ l < 3, Canon r.1.val[l]! ∧ fp r.1.val[l]! = fp a.val[l]! + y (5 + l)) ∧ ∀ v < 5, ∀ l < 3, Canon (r.2.val[v]!).val[l]! ∧
        fp (r.2.val[v]!).val[l]! = fp (m.val[v]!).val[l]! + y (8 + 3 * v + l) ⦄ := by
  unfold pads.pad_coin_loop2
  refine index_loop _ (fun k (r : Std.Array _ 3#usize × Macs) =>
    (∀ l < 3, Canon r.1.val[l]! ∧ fp r.1.val[l]! = fp a.val[l]! + if l < k then y (5 + l) else 0) ∧ ∀ v < 5, ∀ l < 3,
      Canon (r.2.val[v]!).val[l]! ∧ fp (r.2.val[v]!).val[l]! = fp (m.val[v]!).val[l]! + if l < k then y (8 + 3 * v + l) else 0)
    _ _ _ _ (by simp) ⟨fun l hl => ⟨ha l hl, by simp⟩, fun v hv l hl => ⟨hm v hv l hl, by simp⟩⟩ ?_ ?_
  · rintro k it it' ⟨r, s⟩ hk e ⟨h, h'⟩
    have hk : k.val < 3 := hk
    simp only [pads.pad_coin_loop2.body, e, bind_tc_ok]
    step as ⟨f, back, hf, hb⟩
    step as ⟨i, hi⟩
    step as ⟨g, hg⟩
    have f0 := h k hk; have g0 := hx i (by omega)
    rw [getElem!_pos _ _ (by simp; omega)] at f0 g0
    refine spec_bind (Glaze.add_assign_spec f g (hf ▸ f0.1) (hg ▸ g0.1)) fun t ht =>
      spec_bind (column_spec hx s (fun v hv l hl => (h' v hv l hl).1) k hk) fun s' hs => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, fun v hv l hl => ?_⟩
    · dsimp only
      rw [hb, set_at r k hk]
      split
      · rename_i c; subst c
        exact ⟨ht.1, by rw [ht.2, hf, hg, f0.2, g0.2, hi, if_neg (by omega), if_pos (by omega), add_zero]⟩
      · exact ⟨(h j hj).1, (h j hj).2.trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
    · refine ⟨(hs v hv l hl).1, ?_⟩
      rw [(hs v hv l hl).2, (h' v hv l hl).2, add_assoc]
      congr 1
      split_ifs <;> first | omega | simp
  · rintro it it' ⟨r, s⟩ e ⟨h, h'⟩
    simp only [pads.pad_coin_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by simpa [show l < 3 from hl] using h l hl,
      fun v hv l hl => by simpa [show l < 3 from hl] using h' v hv l hl⟩
omit hx
/-- A coin takes the next 23 draws. -/
theorem pad_coin_runs {c u f i} (hc : Words c u) (d) (hd : Gives d f i) (add : Bool) :
    Runs (pads.pad_coin c d add) (draws (oneF f) 23 i) fun r z => Gives r.2 f z.2 ∧ Words r.1 (u + signed add (coinAt z.1 0)) := by
  unfold pads.pad_coin
  refine Runs.step (spec_mono (Glaze.new_spec _) fun z hz => ?_)
  rw [← Option.map_id' (x := draws (oneF f) 23 i)]
  refine Runs.map (drawn_runs d hd add _ fun w hw => by rw [Array.repeat_val, List.mem_replicate] at hw; exact hw.2 ▸ hz.1) ?_
  rintro ⟨d1, x⟩ ⟨ys, j⟩ - ⟨g, hx⟩
  dsimp only at g hx
  have at' (v : ℕ) : (if add then ys[v]! else -ys[v]!) =
      field (if add then ((ys.getD (23 * 0 + v) 0).val : Glaze.Game.Score) else -(ys.getD (23 * 0 + v) 0).val) := by
    cases add <;> simp [field_val, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD] <;> rfl
  simp only [Std.uncurry_apply_pair]
  step as ⟨e, he⟩
  have e0 := hx 0 (by omega)
  rw [getElem!_pos _ _ (by simp)] at e0
  refine spec_bind (Glaze.add_assign_spec _ e hc.e.1 (he ▸ e0.1)) fun e' he' =>
    spec_bind (mu_spec hx c.mu fun j hj => (hc.mu ⟨j, hj⟩).1) fun mu hmu => spec_bind (keyed_spec hx c.key (fun l hl => (hc.key ⟨l, hl⟩).1) c.macs
      fun v hv l hl => (hc.macs ⟨v, hv⟩ ⟨l, hl⟩).1) fun ⟨key, macs⟩ ⟨hk, hm⟩ => (spec_ok _).2 ⟨g, ⟨he'.1, ?_⟩, fun j => ⟨(hmu j j.2).1, ?_⟩,
        fun l => ⟨(hk l l.2).1, ?_⟩, fun v l => ⟨(hm v v.2 l l.2).1, ?_⟩⟩
  · rw [he'.2, hc.e.2, he, e0.2, at', ← map_add]; cases add <;> rfl
  · rw [(hmu j j.2).2, (hc.mu j).2, at', ← map_add]; cases add <;> rfl
  · rw [(hk l l.2).2, (hc.key l).2, at', ← map_add]; cases add <;> rfl
  · rw [(hm v v.2 l l.2).2, (hc.macs v l).2, at', ← map_add]
    cases add <;> fin_cases v <;> rfl
end Refine.GlazeEngine
