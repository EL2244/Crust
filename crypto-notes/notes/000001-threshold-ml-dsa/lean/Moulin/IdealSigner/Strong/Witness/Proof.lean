import Moulin.IdealSigner.Strong.Witness.Run
/-! # The callers that guess, and the premises -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Witness
open Common Classical Function Matrix
open Moulin.Witness (key challenge)
open IdealSigner.Witness (asking)
open Common.Hop (fixed_map calls_add calls_via calls_one)
open Shared.Gauss
open Shared.Gauss.Core (highOf muOf)
open Shared.Gauss.Four (ends_bind ends_pure)
open Wrap (Won fixed_won)
open Released (picked balls fixed_mu' fixed_each)
attribute [local irreducible] ranked offsetBy hashPoint

/-! ## Verdicts at a table -/
abbrev ans : Out := Moulin.Witness.answer
abbrev Good (H : Bytes → Out) (k : PK) (m : Bytes) (s : Sig) : Prop := okAt H k m s ∧ weight s.h ≤ 55
section
variable {g : Tab} {new : Fresh} {H : Bytes → Out}
theorem won_at {o k l} (h : Won g.hash new o k l) : true ∈ (fixed g (wins Witness.H new o k l)).support :=
  decide_eq_true h ▸ sure_at (fixed_won (at_H g) ..)
theorem lost_at {o k l} (h : ¬ Won g.hash new o k l) : Four.Ends g (wins Witness.H new o k l) (· = false) :=
  decide_eq_false h ▸ ends_at (fixed_won (at_H g) ..)
theorem idle {sig k l} : ¬ Won H new (⟨none, []⟩, sig) k l := by rintro ⟨_, -, ⟨_, h, -⟩ | ⟨_, h, -⟩⟩ <;> cases h
theorem excused {m s s' k l} (old : ⟨m, muAt H k.1 m, s.ct⟩ ∈ l) (second : ¬ (Good H k.1 m s' ∧ s'.ct = s.ct ∧ s' ≠ s)) :
    ¬ Won H new (⟨some (m, s), []⟩, s') (some k) l := by
  rintro ⟨_, ⟨⟩, ⟨_, ⟨⟩, -, fresh | h⟩ | ⟨_, h, -⟩⟩
  · cases new <;> exact fresh _ old ⟨rfl, rfl⟩
  · exact second h
  · cases h
theorem of_pure {α : Type} {a b : α} (h : b ∈ (fixed g (pure a : Reads α)).support) : b = a := (PMF.mem_support_pure_iff ..).1 h
theorem map_at {α β : Type} {p : Reads α} {f : α → β} {b} : b ∈ (fixed g (f <$> p)).support ↔ ∃ a ∈ (fixed g p).support, f a = b := by
  rw [fixed_map, PMF.mem_support_map_iff]
theorem accepts_at' (g : Tab) (k m s) : fixed g (accepts Witness.H 55 k m s) = .pure (Good g.hash k m s) := by
  simp only [accepts, Hop.fixed_bind, fixed_verify (at_H g), fixed_ok, PMF.pure_bind, Hop.fixed_pure]
end
theorem Done.ct {g k s v σ r p τ} (D : Done g k s v σ r p τ) : v.ct = p.ct := by rw [View.ct, D.pick]; rfl
theorem Done.entry {g k s v σ r p τ} (D : Done g k s v σ r p τ) : (⟨[], v.mu, p.ct⟩ : Entry) = ⟨[], muAt g.hash v.pk [], v.ct⟩ := by
  rw [D.ct, D.mu]
attribute [local irreducible] take sampleInBall in
theorem Done.rank {g k s v σ r p τ} (D : Done g k s v σ r p τ) : ∃ j, p.offset = ranked v.pk.A v.w j ∧
    p.ct = take 48 (g.hash (hashPoint v.pk.A v.mu v.w j)) ∧ p.c = sampleInBall (g.hash p.ct) := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 D.picked
  exact ⟨j, rfl, rfl, rfl⟩
/-- A caller whose first signature is on the released message under the released hash needs its second signature. -/
theorem needs_second {k new f} (h : ∀ g v p, v.ct = take 48 p → ∀ o ∈ (fixed g (f v)).support, o.1 = [] ∧ o.2.1.ct = v.ct ∧
    ¬ (Good (Tab.hash g) v.pk [] o.2.2 ∧ o.2.2.ct = o.2.1.ct ∧ o.2.2 ≠ o.2.1)) : (game caps new).chance (caller k true f) = 0 :=
  never (last := fun o σ => wins H new o σ.2.1.key σ.2.2.released) (fun _ _ _ => lost_at idle) fun g v σ r p τ _ D _ _ rel _ o ho => by
    obtain ⟨j, -, e, -⟩ := D.rank
    obtain ⟨a, b, c⟩ := h g v _ (D.ct.trans e) o ho
    rw [D.key, rel, a]
    exact lost_at (excused (by rw [b, ← D.entry]; exact List.mem_cons_self) c)

/-! ## Tables -/
def tab (A : Mat) (h : Bytes → Out) : Tab | .hash x => h x | .expandA _ => A | .weights .. => 0
attribute [local irreducible] sampleInBall in
theorem picked_first {H A w o} (h : H (take 48 (o 0)) = ans) : picked H A w o = some ⟨ranked A w 0, take 48 (o 0), challenge.1⟩ := by
  have b : balls H o 0 = challenge.1 := by rw [balls, h]; rfl
  rw [picked, firstPassing, List.finRange_succ, List.find?_cons, b, decide_eq_true challenge.2.2, Option.map_some, b]
theorem length_point (A mu w j) (h : mu.length = 64) : (hashPoint A mu w j).length = 832 := by
  unfold hashPoint; rw [List.length_append, h, length_w1Encode]
theorem length_at (o w) : (take 64 o ++ w1Encode w).length = 832 := by rw [List.length_append, length_take64, length_w1Encode]
theorem good_flat {H k m ct x} (hx : (x.valMinAbs).natAbs ≤ 1) (h : ct = take 48 (H (muOf H k m ++ w1Encode (highOf H k (flat ct x))))) :
    Good H k m (flat ct x) :=
  ⟨(ok_iff ..).2 ⟨(Finset.sup_le fun _ _ => hx).trans_lt (by norm_num), h⟩, by simp [weight, flat]⟩
theorem zero_short : ((0 : Fq).valMinAbs).natAbs ≤ 1 := by simp
theorem take_head {m o o'} (hm : 0 < m ∧ m ≤ 256) (e : take m o = take m o') : o 0 = o' 0 := by
  have := List.getElem_of_eq e (by rw [length_take hm.2]; exact hm.1)
  simp only [take, List.getElem_take, List.getElem_ofFn] at this
  exact this
theorem ans_ne {m} (hm : 0 < m ∧ m ≤ 256) : take m ans ≠ take m (ans + 1) := fun e => absurd (take_head hm e) (by decide +kernel)
theorem map_take (m) (o : Out) : (take m o).map (· + 1) = take m (o + 1) := by rw [take, take, List.map_take, List.map_ofFn]; rfl
/-- The table with the matrix 0 and one value of the hash. -/
abbrev level : Tab := tab 0 fun _ => ans
abbrev first : Pick := ⟨ranked 0 0 0, take 48 ans, challenge.1⟩
attribute [local irreducible] challenge take sampleInBall w1Encode muOf highOf okAt muAt maskedImage reduceQ Moulin.Witness.answer wins
theorem good_level (pk m) {x : Fq} (hx : (x.valMinAbs).natAbs ≤ 1) : Good level.hash pk m (flat (take 48 ans) x) := good_flat hx rfl
abbrev plain (new : Fresh) (o : Output × Sig) (σ : Final) : Reads Bool := wins H new o σ.2.1.key σ.2.2.released

/-! ## One signature, and two -/
theorem once : Once := fun k new f => needs_second fun g v _ _ o ho => by
  obtain ⟨x, -, rfl⟩ := map_at.1 ho
  exact ⟨rfl, rfl, fun h => h.2.2 rfl⟩
theorem both_win (k new) {h : Bytes → Out} (off : ∀ x, 1 < x.length → h x = ans) : true ∈ (fixed (tab 0 h)
    ((repeater k ()).serve (hostBy strong) (key, .empty, .empty) >>= fun r => plain new r.1 r.2)).support := by
  have ok (x : Fq) (hx : (x.valMinAbs).natAbs ≤ 1) : Good h (tab 0 h).pk [] (flat (take 48 ans) x) :=
    good_flat hx (congrArg _ (off _ (by rw [List.length_append, length_w1Encode]; omega)).symm)
  refine reaches (tab 0 h) (last := plain new) first ((picked_first (off _ (by rw [length_take48]; decide))).trans ?_) rfl fun _ _ _ D _ _ =>
    ⟨_, pure_at _, won_at ⟨_, D.key, .inl ⟨_, rfl, ok _ zero_short, .inr ⟨ok _ (by decide +kernel), rfl,
      fun e => absurd (congrFun (congrArg Sig.z e) 0) (show (1 : Fq) ≠ 0 by decide +kernel)⟩⟩⟩⟩
  exact congrArg (fun o => some (Pick.mk _ (take 48 o) _))
    (off _ (by rw [length_point _ _ _ _ (by rw [Tab.mu, mu_eq, Core.length_muOf])]; decide))
theorem twice : Twice := fun k new => ⟨pos_of level (both_win k new fun _ _ => rfl), never_late new fun _ _ _ h => of_pure h ▸ rfl⟩
theorem too_long : ¬ size (centred (fun _ => 524288 : Vec 5 Fq)) < 524288 - 196 := fun h => by
  have := natAbs_le_size (centred (fun _ => 524288 : Vec 5 Fq)) 0
  have e : (centred (fun _ => 524288 : Vec 5 Fq) 0).natAbs = 524288 := by decide +kernel
  omega
theorem longer_loses : Longer := fun k new => by
  refine ⟨needs_second fun g v _ _ o ho => ?_, pos_of level (reaches level
    (last := fun o σ => anySecond o σ >>= wins H new o σ.2.1.key) first (picked_first rfl) rfl fun _ _ _ D _ _ =>
    ⟨_, pure_at _, bind_at [] ((PMF.mem_support_pure_iff ..).2 (if_neg fun e => ?_).symm)
      (won_at ⟨_, D.key, .inl ⟨_, rfl, good_level _ _ zero_short, .inl (by cases new <;> exact nofun)⟩⟩)⟩)⟩
  · cases of_pure ho; exact ⟨rfl, rfl, fun h => too_long ((ok_iff ..).1 h.1.1).1⟩
  · exact absurd (congrFun (congrArg Sig.z (Option.some.inj e)) 0) (show (0 : Fq) ≠ 524288 by decide +kernel)
theorem even : Even := ⟨[⟨[], [], []⟩], {flat [] 0}, by simp, by simp, fun new => by cases new <;> simp [New, flat], by simp, by simp⟩

/-! ## A rejection, and another message -/
theorem rejected : Rejected := fun k new => by
  refine ⟨pos_of level (reaches level (last := plain new) first (picked_first rfl) rfl
    fun _ _ _ D _ rel => ⟨_, pure_at _, won_at ⟨_, D.key, .inl ⟨_, rfl, good_level _ _ zero_short, .inl ?_⟩⟩⟩),
    never (fun _ _ _ => ends_bind (Four.ends_any _) fun _ _ => lost_at idle) fun g v σ r p τ _ D _ op _ _ o ho => ?_⟩
  · rw [rel]; cases new <;> exact nofun
  · cases of_pure ho
    refine ends_bind (ends_at rfl) ?_
    rintro _ rfl
    rw [D.key, op]
    exact lost_at (excused (by rw [D.entry]; exact List.mem_cons_self) fun h => h.2.2 rfl)
theorem moved : Moved := fun k new => by
  let h (x : Bytes) : Out := if x.length = 65 then ans + 1 else ans
  have off {x : Bytes} {n} (e : x.length = n) (c : n ≠ 65) : h x = ans := if_neg (e ▸ c)
  have mu (pk) : muOf h pk [] = take 64 ans := by unfold muOf; rw [off (n := 64) (by rw [List.append_nil, length_take64]) (by decide)]
  have mu' (pk) : muOf h pk [0] = take 64 (ans + 1) := by
    unfold muOf; exact congrArg _ (if_pos (by rw [List.length_append, length_take64]; rfl))
  refine ⟨pos_of (tab 0 h) (reaches (tab 0 h) (last := plain new) first
    ((picked_first (off (length_take48 _) (by decide))).trans ?_) rfl fun _ _ _ D _ rel =>
      ⟨_, pure_at _, won_at ⟨_, D.key, .inl ⟨_, rfl, good_flat zero_short ?_, .inl ?_⟩⟩⟩),
    never (fun _ _ _ => ends_bind (Four.ends_any _) fun _ _ => lost_at idle) fun g v σ r p τ _ D _ _ rel _ o ho => ?_⟩
  · exact congrArg (fun o => some (Pick.mk _ (take 48 o) _)) (off (length_point _ _ _ _ (by rw [Tab.mu, mu_eq, Core.length_muOf])) (by decide))
  · change _ = take 48 (h (muOf h _ [0] ++ _))
    rw [mu', off (length_at ..) (by decide)]; rfl
  · rw [rel]
    cases new
    · exact fun x hx c => by cases List.mem_singleton.1 hx; cases c.1
    · exact fun x hx c => by cases List.mem_singleton.1 hx; exact ans_ne (by decide) ((mu _).symm.trans ((mu_eq ..).symm.trans (c.1.trans ((mu_eq ..).trans (mu' _)))))
  · cases of_pure ho
    simp only [everywhere, D.key, rel]
    refine ends_bind (Four.ends_map (ends_at (fixed_mu' (at_H g) ..)) (P' := (· = [⟨[0], muAt g.hash v.pk [0], p.ct⟩])) fun _ e => e ▸ rfl) ?_
    rintro _ rfl
    exact lost_at (excused (by rw [← D.ct]; exact List.mem_cons_self) fun h => h.2.2 rfl)

/-! ## Another hash -/
def hintAt (ct : Bytes) (i : Fin 17) : Sig := ⟨ct, 0, fun j => j.val = i.val⟩
theorem mem_hinted {g : Tab} {ct s} : s ∈ (fixed g (hinted ct)).support ↔ ∃ i, hintAt ct i = s :=
  map_at.trans ⟨fun ⟨i, _, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨i, draw_at (f := pure) i (PMF.mem_support_uniformOfFintype _) (pure_at _), e⟩⟩
/-- Of 17 places for the hint, one gives a point outside any 16. -/
theorem outside (pk ct mu) (x : Fin 16 → Bytes) : ∃ i, mu ++ w1Encode (w1At pk (hintAt ct i) ans) ∉ Set.range x := by
  by_contra c
  push Not at c
  choose f hf using c
  obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have := hints_eq (k := pk) (s := hintAt ct i) (s' := hintAt ct i') (o := ans) rfl
    (w1Encode_injective (List.append_cancel_left ((hf i).symm.trans (e ▸ hf i'))))
  have := congrFun this ⟨i, by omega⟩
  exact n (Fin.ext (by simpa [hintAt] using this))
theorem other_ne {v : View} {o} (h : v.ct = take 48 o) : v.other ≠ v.ct := fun e => by
  have l : 0 < v.ct.length := by rw [h, length_take48]; decide
  have := List.getElem_of_eq e (by rwa [View.other, List.length_map])
  simp [View.other] at this
/-- A path on which a signature under the released hash and one under the other hash are both valid. -/
theorem both_valid (k) : ∃ g, ∀ {last : Output × Sig → Final → Reads Bool} {f}, (∀ σ B s, σ.key = some (Tab.pk g, Tab.t g) →
      B.released = [⟨[], g.mu, take 48 ans⟩] → s ∈ (fixed g (hinted (g.view true first).other)).support → Good g.hash g.pk [] s →
      Good g.hash g.pk [] (flat (take 48 ans) 0) → s.ct ≠ take 48 ans → ∃ o ∈ (fixed g (f (g.view true first))).support,
        true ∈ (fixed g (last (⟨some (o.1, o.2.1), []⟩, o.2.2) (key, σ, B))).support) → 0 < (judged last).chance (caller k true f) := by
  obtain ⟨i, out⟩ := outside level.pk (take 48 (ans + 1)) (take 64 ans) (hashPoint 0 (take 64 ans) 0)
  obtain ⟨h, hit, off'⟩ : ∃ h : Bytes → Out, h (take 64 ans ++ w1Encode (w1At level.pk (hintAt (take 48 (ans + 1)) i) ans)) = ans + 1 ∧
      ∀ y, y ≠ take 64 ans ++ w1Encode (w1At level.pk (hintAt (take 48 (ans + 1)) i) ans) → h y = ans :=
    ⟨fun y => if y = _ then ans + 1 else ans, if_pos rfl, fun _ h => if_neg h⟩
  have off {y : Bytes} {n} (e : y.length = n) (c : n ≠ 832) : h y = ans := off' y fun e' => c (by rw [← e, e', length_at])
  have mu : muOf h level.pk [] = take 64 ans := by unfold muOf; rw [off (n := 64) (by rw [List.append_nil, length_take64]) (by decide)]
  have high (s : Sig) (o) (e : s.ct = take 48 o) : highOf h level.pk s = w1At level.pk s ans := by
    rw [← off (e ▸ length_take48 o : s.ct.length = 48) (by decide)]; unfold highOf; rfl
  have hp : picked h 0 0 (fun j => h (hashPoint 0 (muAt h level.pk []) 0 j)) = some first := by
    rw [picked_first (off (length_take48 _) (by decide)), mu_eq, mu, off' _ fun e => out ⟨0, e⟩]
  have ok : Good h level.pk [] (hintAt (take 48 (ans + 1)) i) := by
    refine ⟨(ok_iff ..).2 ⟨by simp [hintAt, size, centred], by rw [mu, high _ _ rfl, hit]; rfl⟩, ?_⟩
    exact (Finset.card_le_one.2 fun a ha b hb => Fin.ext
      ((of_decide_eq_true (Finset.mem_filter.1 ha).2).trans (of_decide_eq_true (Finset.mem_filter.1 hb).2).symm)).trans (by norm_num)
  have ok' : Good h level.pk [] (flat (take 48 ans) 0) := good_flat zero_short (by
    rw [mu, high _ _ rfl, off' _ fun e => ?_]
    have := hints_eq (s := flat (take 48 ans) 0) (s' := hintAt (take 48 (ans + 1)) i) rfl (w1Encode_injective (List.append_cancel_left e))
    simpa [flat, hintAt] using congrFun this ⟨i, by omega⟩)
  refine ⟨tab 0 h, fun win => pos_of (tab 0 h) (reaches (tab 0 h) first hp rfl fun σ B _ D _ rel => ?_)⟩
  refine win σ B (hintAt (take 48 (ans + 1)) i) D.key rel ?_ ?_ ?_ ?_
  · exact mem_hinted.2 ⟨i, by rw [← map_take]; rfl⟩
  · exact ok
  · exact ok'
  · exact (ans_ne (by decide)).symm
theorem other_wins : Other := fun k new => by
  obtain ⟨g, go⟩ := both_valid k
  refine ⟨go (last := plain new) fun σ B s hk rel hs ok _ ne =>
    ⟨_, map_at.2 ⟨s, hs, rfl⟩, won_at ⟨_, hk, .inl ⟨_, rfl, ok, .inl ?_⟩⟩⟩, never_late new fun _ _ _ h => ?_⟩
  · rw [rel]; cases new <;> exact fun x hx c => by cases List.mem_singleton.1 hx; exact ne c.2.symm
  · obtain ⟨_, -, rfl⟩ := map_at.1 h; rfl
theorem split : Split := fun k new => by
  obtain ⟨g, go⟩ := both_valid k
  refine ⟨needs_second fun g v _ e o ho => ?_, go fun σ B s hk _ hs ok ok' _ => ⟨_, map_at.2 ⟨s, hs, rfl⟩, ?_⟩⟩
  · obtain ⟨_, hs, rfl⟩ := map_at.1 ho
    obtain ⟨i, rfl⟩ := mem_hinted.1 hs
    exact ⟨rfl, rfl, fun h => other_ne e h.2.1⟩
  · simp only [bothValid, hk]
    exact bind_at _ (sure_at (accepts_at' ..)) (bind_at _ (sure_at (accepts_at' ..)) ((PMF.mem_support_pure_iff ..).2 (@decide_eq_true _ (_) ⟨ok', ok⟩).symm))
end Moulin.IdealSigner.Strong.Witness
