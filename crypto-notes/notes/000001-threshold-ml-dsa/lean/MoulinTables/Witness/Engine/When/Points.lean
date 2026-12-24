import MoulinTables.Witness.Engine.When.Plan
import MoulinTables.Witness.Engine.Honest.Point

/-! # After the batch each party holds its points of the true values -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Honest
open MoulinCores.Run.Honest (resultOf)
open MoulinCores.Run.Wired (wire_draw_none)
open SeedEngine.Proof.Plain (wire_known_none)

theorem fill_nil {ι R : Type} [CommRing R] (π : Points ι R) (s : R) (B : Finset ι) (j) : π.fill s B 0 0 j = 0 := by simp [Points.fill]

theorem gives (out : ValuesOut) : Gives := by
  intro p F C' L salt key h named rid d j a g t υ sh ok fair ha sl str P n
  have zero (U) (u : U ≠ C') : (h.t U).1.seed = 0 ∧ (h.t U).1.guard = 0 ∧ (h.t U).1.toss = 0 := by
    rw [str, streamsOf, show Setting.pick (G := F.setting ∅ C') t (withRounds _ υ) U = _ from if_neg u]; exact ⟨rfl, rfl, rfl⟩
  set V := vaultOf C' h.t key a n sh with hV
  set k := keysOf g h.t a n with hk
  have vn : V.nonces n = nonceOf C' h.t key.2 a := update_self ..
  have vk : V.kits n = kitOf C' h.t a := update_self ..
  have vc : F.R.enc (V.coins n) = tossOf h.t a := by
    rw [show V.coins n = invFun F.R.enc (tossOf h.t a) from update_self ..]; exact rightInverse_invFun ok.coin.2 _
  have keys : Keys C' h.t a (k (.coinKeys n)) (k (.kitKeys n)) := fun l => by
    simp only [hk, keysOf, if_pos, and_self, implies_true]
  have card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [ok.seeds, Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨o₁, o₂⟩ := out p F ∅ C' L (Honest.order salt) key.2 h (fun _ => ()) named P.depth ok card (fun _ => fair) le_rfl a
  have one : a.val < 1 := by omega
  obtain ⟨x₁, x₂, se⟩ := o₁ one
  obtain ⟨ma, bi⟩ := o₂ one
  have ex : ∃ b, n = F.name rid b := ⟨a, rfl⟩
  have ch : ex.choose = a := Fin.ext (Nat.add_left_cancel ex.choose_spec).symm
  set e := P.run h (fun _ => ()) named P.depth
  have pt (k' : Sort' p) (o : F.Made k') (u) (hu : (Honest.order salt).out (C := ∅) (C' := C') k' o = some u) :
      (((resultOf P rid h e d j).held k' o).map (·.point)).getD 0 = (F.kind k').pts.fill ((F.kind k').slot u.wire.slot) C'.1 (P.wire u.wire none h e) 0 j := by
    simp only [resultOf, P, Order.program, hu]; rfl
  have ow (k' : Sort' p) (o : F.Made k') (u) (hu : (Honest.order salt).out (C := ∅) (C' := C') k' o = some u) :
      (((resultOf P rid h e d j).held k' o).bind (·.value)).getD 0 = if j ∈ u.knows then P.wire u.wire none h e else 0 := by
    simp only [resultOf, P, Order.program, hu, Option.map_some, Option.bind_some]; split_ifs <;> rfl
  have own {k' : Sort' p} (s l) (f : F.Sources → (F.kind k').V) : P.wire (owned s k' l f) none h e = ownOf h.t l fun t => (F.kind k').up (f t) := by
    rw [owned, wire_known_none, ownOf, sum_filter]; exact sum_congr rfl fun U _ => by split_ifs <;> simp_all [MoulinCores.Run.val]
  have dr {k' : Sort' p} (s) (f : F.Sources → (F.kind k').V) : P.wire (draw s k' f) none h e = ∑ U, (F.kind k').up (f (h.t U).1) := wire_draw_none ..
  have nil {β : Type} [AddCommMonoid β] {l} (hl : l ∈ C'.1) (f : F.Sources → β) (z : ∀ U, U ≠ C' → f (h.t U).1 = 0) : ownOf h.t l f = 0 :=
    sum_eq_zero fun U hU => z U fun x => (mem_filter.1 hU).2 (x ▸ hl)
  let s : KitKeys F.R := k (.kitKeys n); let c : CoinKeys F.R := k (.coinKeys n)
  have σ (l) : ownOf h.t l (·.seed a l false) = (Named.seeds C'.1 {} s l).1 ∧ ownOf h.t l (·.seed a l true) = (Named.seeds C'.1 {} s l).2 ∧
      ownOf h.t l (·.guard a l false) = Named.guardKey C'.1 {} s l ∧ ownOf h.t l (·.toss a (.inr (l, 0))) = Named.gateKey C'.1 {} c l := by
    by_cases z : l ∈ C'.1
    · simp only [Named.seeds, Named.guardKey, Named.gateKey, if_pos z]
      exact ⟨nil z _ fun U u => by rw [(zero U u).1]; rfl, nil z _ fun U u => by rw [(zero U u).1]; rfl, nil z _ fun U u => by rw [(zero U u).2.1]; rfl,
        nil z _ fun U u => by rw [(zero U u).2.2]; rfl⟩
    · simp only [Named.seeds, Named.guardKey, Named.gateKey, if_neg z]; exact (keys l).1 z
  have a0 : (a : ℕ) = 0 := ha
  have here : Kept C'.1 key V k j (learn (keyMine F C' key j) rid (resultOf P rid h e d j)) n := by
    refine ⟨?_, fun i t ht => ?_, ⟨funext fun i => ?_, ?_⟩, ⟨funext fun l => ?_, funext fun l => ?_, ?_, ?_⟩, fun b l => congrArg (· * _) ?_⟩ <;>
      simp only [learn, dif_pos ex, ch]
    · rw [a0]; exact sl.2
    · rw [sum_eq_single t (fun t' _ ne => ?_) fun z => absurd (mem_univ _) z, pt (.lane t) (a, i) _ (if_pos ⟨one, ht⟩), dr, vn]
      · exact congrArg (F.R.ptsQ.fill (F.R.lanes.x t) C'.1 · 0 j) (Finset.sum_apply ..).symm
      · have : (Honest.order salt).out (C := ∅) (C' := C') (.lane t') (a, i) = none := if_neg fun z => ne (Fin.ext (z.2.symm.trans ht))
        simp only [resultOf, P, Order.program, this]; rfl
    · rw [pt .wide (a, some i) _ (if_pos one), vn]; exact congrArg (F.R.ptsL.fill 0 C'.1 · 0 j) (se i _ (if_pos one))
    · rw [pt .wide (a, none) _ (if_pos one), vk]; exact congrArg (F.R.ptsL.fill 0 C'.1 · 0 j) (ma _ (if_pos one))
    · rw [pt .key (a, l, false) _ (if_pos one), pt .key (a, l, true) _ (if_pos one), own, own, ← (σ l).1, ← (σ l).2.1, ← sl.2, ← a0]; rfl
    · rw [pt .guard (a, l, false) _ (if_pos one), pt .guard (a, l, true) _ (if_pos one), ← (σ l).2.2.1, ← (keys l).2.1]
      exact congrArg₂ _ (congrArg (F.R.ptsL.fill 0 C'.1 · 0 j) (own ..)) (congrArg (F.R.ptsL.fill 0 C'.1 · 0 j) (dr ..))
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [← (σ j).1, sum_eq_single j (fun l _ ne => by rw [ow .key (a, l, false) _ (if_pos one), if_neg (by simpa using ne.symm)]) fun z => absurd (mem_univ _) z,
          ow .key (a, j, false) _ (if_pos one), if_pos (mem_singleton_self _), own]; rfl
      · rw [← (σ j).2.1, sum_eq_single j (fun l _ ne => by rw [ow .key (a, l, true) _ (if_pos one), if_neg (by simpa using ne.symm)]) fun z => absurd (mem_univ _) z,
          ow .key (a, j, true) _ (if_pos one), if_pos (mem_singleton_self _), own]; rfl
    · rw [← (σ j).2.2.1, sum_eq_single j (fun l _ ne => by rw [ow .guard (a, l, false) _ (if_pos one)]; exact if_neg (by simpa using ne.symm))
        fun z => absurd (mem_univ _) z, ow .guard (a, j, false) _ (if_pos one)]
      exact (if_pos (mem_singleton_self _)).trans (own ..)
    · rw [pt .bit (a, b) _ (if_pos one)]
      refine (map_fill F.embE F.pointsE.1 (F.isSlotE _) ((F.pointsE.2 _).trans (congrArg _ (a0 ▸ sl.2))) ..).trans ?_
      rw [bi b _ (if_pos one), ← vk]; rfl
  have nought : Kept C'.1 key V k j (learn (keyMine F C' key j) rid (resultOf P rid h e d j)) 0 := by
    by_cases z : n = 0
    · exact z ▸ here
    have no : ¬ ∃ b, (0 : Name) = F.name rid b := fun ⟨b, hb⟩ => z (by
      have : (Fintype.equivFin F.Dg rid).val * F.most = 0 := Nat.eq_zero_of_add_eq_zero_right hb.symm
      simp only [n, Frame.name, this, a0])
    have wn : V.nonces 0 = ({} : Vault p).nonces 0 := update_of_ne (Ne.symm z) ..
    have wk : V.kits 0 = ({} : Vault p).kits 0 := update_of_ne (Ne.symm z) ..
    have kz : (k (.kitKeys 0) : KitKeys F.R) = 0 := (if_neg (Ne.symm z)).trans (if_pos rfl)
    have u0 : up 0 = 0 := by decide +kernel
    have w0 : widened 0 = 0 := by decide +kernel
    have sd (l) : Named.seeds C'.1 {} (0 : KitKeys F.R) l = 0 := by unfold Named.seeds; split_ifs <;> rfl
    have gk (l) : Named.guardKey C'.1 {} (0 : KitKeys F.R) l = 0 := by unfold Named.guardKey; split_ifs <;> rfl
    refine ⟨?_, fun i t _ => ?_, ⟨funext fun i => ?_, ?_⟩, ?_, fun b l => ?_⟩ <;> simp only [learn, dif_neg no, wn, wk, kz, sd, gk]
    · rfl
    · exact (fill_nil ..).symm
    · rw [show (({} : Vault p).nonces 0).second i = 0 by simp [Nonce.second, u0], map_zero]; exact (fill_nil ..).symm
    · rw [show (({} : Vault p).kits 0).mask = 0 by simp [Kit.mask, w0], map_zero]; exact (fill_nil ..).symm
    · exact ⟨funext fun l => Prod.ext (fill_nil ..).symm (fill_nil ..).symm, funext fun l => Prod.ext (fill_nil ..).symm (fill_nil ..).symm, rfl, rfl⟩
    · exact (mul_zero _).trans (mul_zero _).symm
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨funext fun i => ?_, funext fun i => ?_⟩, funext fun i => ?_, ⟨?_, funext fun l => ?_, ?_⟩, here, nought⟩ <;>
    simp only [learn, dif_pos ex, ch]
  · rw [a0]; exact sl.1
  · rw [pt (.ring 16) (a, .inl i) _ (if_pos ⟨one, rfl⟩), vn]
    exact (map_fill F.down₁ ok.down₁.1 (F.words.isSlot _) ((ok.down₁.2.1 _).trans (congrArg _ (a0 ▸ sl.1))) ..).trans (by rw [x₁]; rfl)
  · rw [pt (.ring 15) (a, .inr i) _ (if_pos ⟨one, rfl⟩), vn]
    exact (map_fill F.down₂ ok.down₂.1 (F.words.isSlot _) ((ok.down₂.2.1 _).trans (congrArg _ (a0 ▸ sl.1))) ..).trans (by rw [x₂]; rfl)
  · rw [pt .zero (a, i) _ (if_pos one), dr, vn]; exact congrArg (F.R.ptsQ.fill 0 C'.1 · 0 j) (Finset.sum_apply ..).symm
  · rw [pt .toss (a, .inl false) _ (if_pos one), pt .toss (a, .inl true) _ (if_pos one), vc]
    exact congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)) (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..))
  · rw [pt .toss (a, .inr (l, 0)) _ (if_pos one), pt .toss (a, .inr (l, 1)) _ (if_pos one), pt .toss (a, .inr (l, 2)) _ (if_pos one), ← (σ l).2.2.2,
      ← (keys l).2.2.1, ← (keys l).2.2.2]
    exact congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (own ..))
      (congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)) (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)))
  · rw [← (σ j).2.2.2, sum_eq_single j (fun l _ ne => by rw [ow .toss (a, .inr (l, 0)) _ (if_pos one)]; exact if_neg (by simpa using ne.symm))
      fun z => absurd (mem_univ _) z, ow .toss (a, .inr (j, 0)) _ (if_pos one)]
    exact (if_pos (mem_singleton_self _)).trans (own ..)

end MoulinTables.Run.When
