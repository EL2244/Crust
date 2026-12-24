import Moulin.Proof.Engine.TossBare
import Moulin.Proof.Engine.TossLateLayer
import Moulin.Proof.Engine.TossLateMatch
open Common Common.Coin Moulin.Base MoulinUnaided.Whole
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G} {β : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G} {c : ℕ} {κ : Reader G}
  {l : Opened G} {b : Book G} {w : World G} {o : Lot ρ → Option (Val G)} {t : U.σ} {e : Echo} {d : Digest G} {j : Party G}
  {r : Common G} {held : Fin 192 → Cell → Fq} {off : Dealt}

abbrev Pay (U : Upper F) := Opened G → Book G × World G → U.σ → ℝ≥0∞
def Book.zero (b : Book G) : Book G := { b with count := 0 }
variable (ρ) in
def left (b : Book G) : ℝ≥0∞ := ((4 * ρ.nb - b.count) * (4 * ρ.nb) : ℕ) / 2 ^ 512
variable (ρ U κ) in
def Below (g : Pay U) (g' : Lots ρ → Pay U) : Prop := ∀ l b w o t, Match ρ κ l b w o →
  g l (b, w) t ≤ mean (Common.unif (Lots ρ)) (fun T => g' (parts (onto o T)) l (b.zero, w.bare) t) + left ρ b

theorem move_le {x : Move F} {g : x.Reply → Pay U} {g' : Lots ρ → x.Reply → Pay U} (hg : ∀ y, Below U ρ κ (g y) fun T => g' T y)
    (M : Match ρ κ l b w o) (hx : ∀ T, ideal ρ s (parts (onto o T)) x w.bare = clean ρ s x w) :
    val (β := x.Reply) H U (anew ρ s) (Coin.call (Down.move x)) (b, w) t (fun y => g y l) ≤ mean (Common.unif (Lots ρ)) (fun T =>
      val (β := x.Reply) H U (reading ρ s (parts (onto o T))) (Coin.call (Down.move x)) (b.zero, w.bare) t
        fun y => g' (parts (onto o T)) y l) + left ρ b := by
  have e (h : Server F) (z) (g : x.Reply → Book G × World G → U.σ → ℝ≥0∞) := val_call H U h z t (.move x) g
  simp only [e, reading, anew, hx, clean, lawU_map, mean_map]
  rw [mean_comm, ← mean_const (lawU H U (answer ρ s (real ρ s) x w) t) (left ρ b), ← mean_add]
  exact mean_mono _ fun r hr => hg _ _ _ _ _ _ (M.moves (moves_of_law hr))
theorem ideal_of_none (hG : G.Ok) (M : Match ρ κ l b w o) {x : Move F} (hx : w.aim x = none) (T : Lots ρ) :
    ideal ρ s (parts T) x w.bare = clean ρ s x w :=
  ideal_eq_clean hG M.tidy T (by simp [hx]) fun e d h => by subst h; cases hx
theorem ask_le (p : Point G) {g : Val G → Pay U} {g' : Lots ρ → Val G → Pay U}
    (hg : ∀ v T', (∀ v' ∈ b.set p, v = v') → g v l ({ b with table := T' }, w) t ≤ mean (Common.unif (Lots ρ)) (fun T =>
      g' (parts (onto o T)) v l (Book.zero { b with table := T' }, w.bare) t) + left ρ b) :
    val (β := Val G) H U (anew ρ s) (Coin.call (Down.ask p)) (b, w) t (fun v => g v l) ≤ mean (Common.unif (Lots ρ)) (fun T =>
      val (β := Val G) H U (reading ρ s (parts (onto o T))) (Coin.call (Down.ask p)) (b.zero, w.bare) t
        fun v => g' (parts (onto o T)) v l) + left ρ b := by
  have e (h : Server F) (z) (g : Val G → Book G × World G → U.σ → ℝ≥0∞) := val_call H U h z t (.ask p) g
  simp only [e, reading, anew, lawU_map, mean_map, Book.ask, Book.zero] at hg ⊢
  rcases h1 : b.set p with _ | v
  · rcases h2 : b.table p with _ | v
    · simp only [Option.elim_none, lawU_map, lawU_unif, mean_map]
      rw [mean_comm, ← mean_const (Common.unif (Val G)) (left ρ b), ← mean_add]
      exact mean_mono _ fun v _ => hg v _ (by simp [h1])
    · simp only [Option.elim_none, Option.elim_some, lawU_pure, mean_pure]
      exact hg v _ (by simp [h1])
  · simp only [Option.elim_some, lawU_pure, mean_pure]
    exact hg v _ (by simp [h1])
theorem looks_reading (T : Lots ρ) (b : Book G) (w : World G) :
    reading (F := F) ρ s T (.move .look) (b, w.bare) = pure (w.bare.seen, b, w.bare) :=
  congrArg (_ <$> ·) (ideal_look T)
theorem closed_iff (hj : j ∈ e.pieces d.1 \ G.C) : (∃ i ∈ e.pieces d.1 \ G.C, l.lookup (i, e, d) = none) ↔ ¬ BaseView l e d := by
  simp only [BaseView, not_and, not_forall, Option.not_isSome_iff_eq_none, exists_prop]
  exact ⟨fun h _ => h, fun h => h ⟨_, hj⟩⟩
theorem opens_le (hG : G.Ok) (c : ℕ) {g : Option Piece → Pay U} {g' : Lots ρ → Option Piece → Pay U}
    (h1 : ∀ y u w t, g y u w t ≤ 1) (hg : ∀ y, Below U ρ κ (g y) fun T => g' T y) :
    Below U ρ κ (fun u w t => val H U (anew ρ s) (opens κ c u) w t fun z => g z.1 z.2)
      fun T u w t => val H U (reading ρ s T) (opens κ c u) w t fun z => g' T z.1 z.2 := fun l b w o t M => by
  have look (T : Lots ρ) := looks_reading (F := F) (s := s) T b.zero w
  rcases seen_cases (F := F) w c with ⟨a, e, k, ha, hw, hs⟩ | ⟨hs, -⟩
  swap
  · simp only [opens_none l (h := anew ρ s) (w := (b, w)) rfl H U t hs, fun T => opens_none (κ := κ) l (look T) H U t hs]
    exact hg none l b w o t M
  simp only [opens_some l (h := anew ρ s) (w := (b, w)) rfl H U t hs, fun T => opens_some (κ := κ) l (look T) H U t hs]
  have hu := a.dg.under_under e
  have hd := a.dg.under_fst e
  have hT' (h : a.party ∈ e.pieces a.dg.1) : w.tag e (a.dg.under e) a.party = w.tag e a.dg a.party :=
    World.tag_under (M.tidy.sane.seat a (List.mem_of_getElem? ha)).1 h
  generalize a.dg.under e = d at hu hd hT' ⊢
  by_cases hj : a.party ∉ e.pieces d.1 ∨ (l.lookup (a.party, e, d)).isSome
  · simp only [opensAt, if_pos hj, val_pure]
    exact hg none l b w o t M
  obtain ⟨hj1, hj2⟩ := not_or.1 hj
  have ha' := List.mem_of_getElem? ha
  have hC : a.party ∈ e.pieces d.1 \ G.C := mem_sdiff.2 ⟨not_not.1 hj1, (mem_sdiff.1 (M.tidy.sane.seat a ha').2).2⟩
  obtain ⟨_, -, hW, -, -, hT⟩ := M.tidy.waits a ha' _ k hw
  have he := (hW.late e rfl).1
  have hp : a.party ∈ e.pieces a.dg.1 := hd ▸ not_not.1 hj1
  have ht := hT e rfl (Echo.pieces_subset he _ hp)
  rw [← hT' hp] at ht
  have h0 := not_full hC (Option.not_isSome_iff_eq_none.1 hj2)
  by_cases hf : BaseView (((a.party, e, d), 0) :: l) e d
  · have ho := M.none_last hG he ht hu h0 hf
    have hc (T) : ideal (F := F) ρ s (parts (onto o T)) (.coin e d) w.bare = pure (some (e.part (T (lot ρ e d))), w.bare) := by
      have := ideal_coin (F := F) (s := s) M.tidy (held_of_sent (sent_cons M he ht) hf) (onto o T)
      rwa [show onto o T (lot ρ e d) = T (lot ρ e d) by rw [onto, ho]; rfl] at this
    have hn : b.count < 4 * ρ.nb := M.room hG he ht hu h0 hf
    have ec (h : Server F) (z f) (g : Piece → Book G × World G → U.σ → ℝ≥0∞) := val_call H U h z t (.pick e d f) g
    simp only [opensAt, if_neg hj, if_neg fun h => (closed_iff hC).1 h hf, val_map, ec, anew, reading,
      if_pos (And.intro hn (thin_of_injective (spot_injective hC))), hc, pure_bind, lawU_bind, lawU_map, lawU_unif, mean_bind,
      mean_map, Option.elim_some, Echo.mix_part he, if_true]
    have hl : left ρ ⟨b.count + 1, b.set, b.table⟩ + b.count / 2 ^ 512 ≤ left ρ b := by
      unfold left
      rw [ENNReal.div_add_div_same]
      gcongr
      have : (4 * ρ.nb - (b.count + 1)) * (4 * ρ.nb) + b.count ≤ (4 * ρ.nb - b.count) * (4 * ρ.nb) := by
        rw [show 4 * ρ.nb - b.count = 4 * ρ.nb - (b.count + 1) + 1 by omega, add_mul]; omega
      exact_mod_cast this
    refine le_trans ?_ (add_le_add le_rfl ((add_le_add le_rfl (M.met (spot_injective (κ := κ) (l := l) hC))).trans hl))
    rw [← add_assoc, mean_comm (Common.unif (Lots ρ)), ← mean_const (Common.unif Piece) (left ρ _), ← mean_add, ← mean_add]
    refine mean_mono _ fun x _ => ?_
    split
    · exact (mean_le _ fun _ _ => h1 ..).trans le_add_self
    next hp =>
    rw [add_zero, mean_lots_mix (lot ρ e d)]
    simp only [parts_mix ho]
    simp only [update_self, lot_snd, Echo.mix_mix, mean_const]
    rw [mean_lots_update (lot ρ e d), ← mean_const (Common.unif (Val G)) (left ρ _), ← mean_add]
    refine mean_mono _ fun y _ => (hg _ _ _ _ _ t (M.last hG he ht hu h0 (full_any x hf)
      (Option.not_isSome_iff_eq_none.1 hp) y)).trans_eq ?_
    simp only [onto_update ho, update_self, Book.zero, left]
  · simp only [opensAt, if_neg hj, if_pos ((closed_iff hC).2 hf), val_map, val_unif]
    rw [mean_comm (Common.unif (Lots ρ)), ← mean_const (Common.unif Piece) (left ρ b), ← mean_add]
    exact mean_mono _ fun x _ => hg (some x) _ b w o t (M.opening he ht hu h0 fun h => hf (full_any 0 (x := x) h))

section
variable {g : Seen G × Option Piece → Pay U} {g' : Lots ρ → Seen G × Option Piece → Pay U} (hG : G.Ok)
  (h1 : ∀ y u w t, g y u w t ≤ 1) (hg : ∀ y, Below U ρ κ (g y) fun T => g' T y)
include hG h1 hg
theorem passOn_le (M : Match ρ κ l b w o) (hx : ∀ T, ideal (F := F) ρ s (parts (onto o T)) (.reply c r held off) w.bare =
      clean ρ s (.reply c r held off) w) :
    val H U (anew ρ s) (passOn κ c r held off l) (b, w) t (fun z => g z.1 z.2) ≤ mean (Common.unif (Lots ρ)) (fun T =>
      val H U (reading ρ s (parts (onto o T))) (passOn κ c r held off l) (b.zero, w.bare) t
        fun z => g' (parts (onto o T)) z.1 z.2) + left ρ b := by
  simp only [passOn, val_bind, val_map]
  exact move_le (x := .reply c r held off)
    (g := fun y u w t => val H U (anew ρ s) (opens κ c u) w t fun z => g (y, z.1) z.2)
    (g' := fun T y u w t => val H U (reading ρ s T) (opens κ c u) w t fun z => g' T (y, z.1) z.2)
    (fun y => opens_le hG c (g := fun p => g (y, p)) (g' := fun T p => g' T (y, p)) (fun _ => h1 _) fun _ => hg _) M hx
theorem reply_le : Below U ρ κ
    (fun u w t => val H U (anew ρ s) (layer κ (.move (.reply c r held off)) u) w t fun z => g z.1 z.2)
    fun T u w t => val H U (reading ρ s T) (layer κ (.move (.reply c r held off)) u) w t fun z => g' T z.1 z.2 := by
  intro l b w o t M
  have look (T : Lots ρ) := looks_reading (F := F) (s := s) T b.zero w
  rcases seen_cases (F := F) w c with ⟨a, e, k, ha, hw, hs⟩ | ⟨hs, hn⟩
  swap
  · simp only [reply_none r held off l (h := anew ρ s) (w := (b, w)) rfl H U t hs,
      fun T => reply_none (κ := κ) r held off l (look T) H U t hs]
    exact passOn_le hG h1 hg M fun T => ideal_of_none hG M (hn ..) _
  simp only [reply_some r held off l (h := anew ρ s) (w := (b, w)) rfl H U t hs,
    fun T => reply_some (κ := κ) r held off l (look T) H U t hs, replyAt]
  split
  swap
  · simp only [val_map]
    exact move_le (x := .audit c) (g := fun _ => g (none, none)) (g' := fun T _ => g' T (none, none)) (fun _ => hg _) M
      fun T => ideal_of_none hG M rfl _
  next hp =>
  split
  swap
  · next hu => exact passOn_le hG h1 hg M fun T => ideal_of_none hG M ((aim_reply r held off ha hw).trans (if_neg hu)) _
  next hu =>
  have hp1 (i) (hi : i ∈ e.pieces a.dg.1 \ G.C) : l.lookup (i, e, a.dg.under e) = some (r.listed κ i) :=
    (exists_held_under (p := fun d => l.lookup (i, e, d) = some (r.listed κ i)) hu).1 (hp.1 i hi)
  have hf : BaseView l e (a.dg.under e) := by
    unfold BaseView; rw [Digest.under_fst]
    exact ⟨(M.tidy.nonempty hG (List.mem_of_getElem? ha) hw hu).2, fun i hi => by rw [hp1 i hi]; rfl⟩
  obtain ⟨v, ho, hv⟩ := M.drawn _ _ hf
  rw [point_listed r hp1 (hp.2 hu)]
  simp only [val_bind]
  refine ask_le _ (g := fun y u w t => val H U (anew ρ s) (Coin.call (Down.fix e a.dg y)) w t fun _ w t =>
      val H U (anew ρ s) (passOn κ c r held off u) w t fun z => g z.1 z.2)
    (g' := fun T y u w t => val H U (reading ρ s T) (Coin.call (Down.fix e a.dg y)) w t fun _ w t =>
      val H U (reading ρ s T) (passOn κ c r held off u) w t fun z => g' T z.1 z.2) fun v' T' hv' => ?_
  obtain rfl := hv' v hv
  have ef (h : Server F) (z) (g : Unit → Book G × World G → U.σ → ℝ≥0∞) := val_call H U h z t (.fix e a.dg v') g
  simp only [ef, anew, reading, lawU_pure, mean_pure]
  have M' := (M.table T').fix e a.dg v'
  have := passOn_le (H := H) (s := s) (t := t) (c := c) (r := r) (held := held) (off := off) hG h1 hg M'
    fun T => ideal_eq_clean hG M'.tidy _ (fun y hy _ => ?_) nofun
  · rwa [World.bare_fix] at this
  · rw [World.aim_fix, aim_reply r held off ha hw, if_pos hu] at hy
    cases hy
    rw [show onto o T (lot ρ e a.dg) = v' by rw [onto, ← lot_under, ho]; rfl]
    refine ⟨fun h => by cases h; exact World.lookup_fix, fun he => World.Held.coin_fix ?_ he⟩
    exact Digest.under_of_ne he.ne_four a.dg ▸ M.held hf
end
theorem act_le (hG : G.Ok) (x : Act F) {g : x.Reply → Pay U} {g' : Lots ρ → x.Reply → Pay U}
    (h1 : ∀ y u w t, g y u w t ≤ 1) (hg : ∀ y, Below U ρ κ (g y) fun T => g' T y) :
    Below U ρ κ (fun u w t => val H U (anew ρ s) (layer κ x u) w t fun z => g z.1 z.2)
      fun T u w t => val H U (reading ρ s T) (layer κ x u) w t fun z => g' T z.1 z.2 := by
  have other (x : Move F) {g : x.Reply × Option Piece → Pay U} {g' : Lots ρ → x.Reply × Option Piece → Pay U}
      (hg : ∀ y, Below U ρ κ (g y) fun T => g' T y) (hx : ∀ w : World G, w.aim x = none) : Below U ρ κ
      (fun u w t => val H U (anew ρ s) ((fun y : x.Reply => ((y, none), u)) <$> Coin.call (Down.move x)) w t fun z => g z.1 z.2)
      fun T u w t => val H U (reading ρ s T) ((fun y : x.Reply => ((y, none), u)) <$> Coin.call (Down.move x)) w t
        fun z => g' T z.1 z.2 := fun l b w o t M => by
    simp only [val_map]
    exact move_le (x := x) (g := fun y => g (y, none)) (g' := fun T y => g' T (y, none)) (fun _ => hg _) M
      fun T => ideal_of_none hG M (hx w) _
  rcases x with x | p
  · cases x with
    | reply c r held off => exact reply_le hG h1 hg
    | coin e d => exact fun l b w o t M => by simp only [layer, val_pure]; exact hg (none, none) l b w o t M
    | base x => exact other (.base x) hg fun _ => rfl
    | start j t => exact other (.start j t) hg fun _ => rfl
    | audit c => exact other (.audit c) hg fun _ => rfl
    | pass c v => exact other (.pass c v) hg fun _ => rfl
    | look => exact other .look hg fun _ => rfl
  · intro l b w o t M
    simp only [layer, val_map]
    exact ask_le p fun v T' _ => hg v l _ w o t (M.table T')
theorem gain_below (hG : G.Ok) {α : Type} {pay : α → U.σ → ℝ≥0∞} (hp : ∀ f u, pay f u ≤ 1) (A : Common.Prog (Act F) Act.Reply α) :
    Below U ρ κ (fun u w t => gain H U (stacked κ (anew ρ s)) pay A (u, w) t)
      fun T u w t => gain H U (stacked κ (reading ρ s T)) pay A (u, w) t := by
  induction A with
  | ret a => exact fun l b w o t _ => by simp only [gain_ret, mean_const, le_self_add]
  | draw p k ih =>
    intro l b w o t M
    simp only [gain_draw]
    rw [mean_comm, ← mean_const p (left ρ b), ← mean_add]
    exact mean_mono _ fun i _ => ih i l b w o t M
  | ask x k ih =>
    intro l b w o t M
    simp only [gain_ask]
    rw [mean_stacked H U _ (b, w) t κ x l fun y z t => gain H U (stacked κ (anew ρ s)) pay (k y) z t]
    simp only [fun T => mean_stacked H U (reading ρ s (parts (onto o T))) (b.zero, w.bare) t κ x l
      fun y z t => gain H U (stacked κ (reading ρ s (parts (onto o T)))) pay (k y) z t]
    exact act_le hG x (g := fun y u w t => gain H U (stacked κ (anew ρ s)) pay (k y) (u, w) t)
      (g' := fun T y u w t => gain H U (stacked κ (reading ρ s T)) pay (k y) (u, w) t)
      (fun _ _ _ _ => Shared.Gauss.Tool.Hyb.val_le_one _ _ (fun _ _ => hp _ _) _ _) ih l b w o t M
theorem late : Late := fun G _ _ κ H ρ s _ _ A u hG hρ hp => by
  have := gain_below (H := H) (ρ := ρ) (s := s) (κ := κ) hG hp A _ _ _ _ u (match_empty hρ)
  rwa [show left ρ (Book.empty : Book G) = 16 * ρ.nb ^ 2 / 2 ^ 512 by
    simp only [left, Book.empty, Nat.sub_zero]; congr 1; push_cast; ring] at this
end Moulin.Engine
