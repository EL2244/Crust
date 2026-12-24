import MoulinTables.Witness.Engine.Honest.Batch
import MoulinCores.Witness.Engine.Honest.Batch

/-! # What a party holds after the batch, and streams that give wanted secrets -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores.Run.Honest (resultOf)
open MoulinCores.Run.Wired (wire_draw_none)
open SeedEngine.Proof.Plain (wire_known_none)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

/-- An exact coupling reaches each value on the right. -/
theorem coupled_right {α β : Type} {R : α → β → Prop} {l : PMF α} {r : PMF β} (c : Coupled R 1 0 l r) {b} (hb : b ∈ r.support) : ∃ a, R a b := by
  by_contra! z
  have := c (fun _ => 1) (fun b' => ind (b' ≠ b)) (fun _ => le_rfl) fun a b' h => (ind_pos fun e : b' = b => z a (e ▸ h)).ge
  rw [mean_const, one_mul, add_zero] at this
  have s : mean r (fun b' => ind (b' ≠ b)) + mean r (fun b' => ind (b' = b)) = 1 := by
    rw [← mean_add, mean_congr (g' := fun _ => 1) _ fun b' _ => by by_cases e : b' = b <;> simp [ind, e], mean_const]
  have : mean r (fun b' => ind (b' = b)) = 0 := by
    by_contra ne
    exact absurd ((ENNReal.lt_add_right (mean_ind_ne_top _ _) ne).trans_eq s) (not_lt.2 this)
  exact (mean_ind_eq_zero _ _).1 this b hb rfl
theorem map_fill {ι R R' : Type} [CommRing R] [CommRing R'] {π : Points ι R} {π' : Points ι R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') (B : Finset ι) (v j) : φ (π.fill s B v 0 j) = π'.fill s' B (φ v) 0 j := by
  subst hs
  simp only [Points.fill, Points.phi, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, map_mul, map_prod, map_sub, h]
  refine congrArg _ (prod_congr rfl fun u _ => congrArg _ ?_)
  obtain ⟨a, ha⟩ := z u
  rw [← h, ← map_sub, ← ha, Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map φ.toMonoidHom a)).symm

/-- After the batch each party holds its points of the values of the streams. -/
theorem holds (out : ValuesOut) (ok : F.Ok) {L : F.Layout ∅ C'} {salt} {key : Key} {h : (F.setting ∅ C').Hand} (fair : Fair key.2 h) {named rid d j}
    {a : F.Index} (ha : a.val = 0) (hr : F.name rid a = 0) (sl : F.nonceSlot 0 = default ∧ F.kitSlot 0 = default) {V : Vault p}
    {g : (z : Wire.Table F.R) → z.Val} (zero : ∀ U, U ≠ C' → (h.t U).1.seed = 0 ∧ (h.t U).1.guard = 0 ∧ (h.t U).1.toss = 0)
    (vn : V.nonces 0 = nonceOf C' h.t key.2 a) (vk : V.kits 0 = kitOf C' h.t a) (vc : F.R.enc (V.coins 0) = tossOf h.t a)
    (keys : Keys C' h.t a (g (.coinKeys 0)) (g (.kitKeys 0))) : let P := (order salt).program L
    Holds C'.1 key V g j (learn (keyMine F C' key j) rid (resultOf P rid h (P.run h (fun _ => ()) named P.depth) d j)) := by
  intro P
  have card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [ok.seeds, Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨o₁, o₂⟩ := out p F ∅ C' L (order salt) key.2 h (fun _ => ()) named P.depth ok card (fun _ => fair) le_rfl a
  have one : a.val < 1 := by omega
  obtain ⟨x₁, x₂, se⟩ := o₁ one
  obtain ⟨ma, bi⟩ := o₂ one
  have ex : ∃ b, (0 : Name) = F.name rid b := ⟨a, hr.symm⟩
  have ch : ex.choose = a := Fin.ext ((Nat.eq_zero_of_add_eq_zero_left ex.choose_spec.symm).trans ha.symm)
  set e := P.run h (fun _ => ()) named P.depth
  have pt (k : Sort' p) (o : F.Made k) (u) (hu : (order salt).out (C := ∅) (C' := C') k o = some u) :
      (((resultOf P rid h e d j).held k o).map (·.point)).getD 0 = (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1 (P.wire u.wire none h e) 0 j := by
    simp only [resultOf, P, Order.program, hu]; rfl
  have ow (k : Sort' p) (o : F.Made k) (u) (hu : (order salt).out (C := ∅) (C' := C') k o = some u) :
      (((resultOf P rid h e d j).held k o).bind (·.value)).getD 0 = if j ∈ u.knows then P.wire u.wire none h e else 0 := by
    simp only [resultOf, P, Order.program, hu, Option.map_some, Option.bind_some]; split_ifs <;> rfl
  have own {k : Sort' p} (s l) (f : F.Sources → (F.kind k).V) : P.wire (owned s k l f) none h e = ownOf h.t l fun t => (F.kind k).up (f t) := by
    rw [owned, wire_known_none, ownOf, sum_filter]; exact sum_congr rfl fun U _ => by split_ifs <;> simp_all [MoulinCores.Run.val]
  have dr {k : Sort' p} (s) (f : F.Sources → (F.kind k).V) : P.wire (draw s k f) none h e = ∑ U, (F.kind k).up (f (h.t U).1) := wire_draw_none ..
  have nil {β : Type} [AddCommMonoid β] {l} (hl : l ∈ C'.1) (f : F.Sources → β) (z : ∀ U, U ≠ C' → f (h.t U).1 = 0) : ownOf h.t l f = 0 :=
    sum_eq_zero fun U hU => z U fun x => (mem_filter.1 hU).2 (x ▸ hl)
  let s : KitKeys F.R := g (.kitKeys 0); let c : CoinKeys F.R := g (.coinKeys 0)
  have σ (l) : ownOf h.t l (·.seed a l false) = (Named.seeds C'.1 {} s l).1 ∧ ownOf h.t l (·.seed a l true) = (Named.seeds C'.1 {} s l).2 ∧
      ownOf h.t l (·.guard a l false) = Named.guardKey C'.1 {} s l ∧ ownOf h.t l (·.toss a (.inr (l, 0))) = Named.gateKey C'.1 {} c l := by
    by_cases z : l ∈ C'.1
    · simp only [Named.seeds, Named.guardKey, Named.gateKey, if_pos z]
      exact ⟨nil z _ fun U u => by rw [(zero U u).1]; rfl, nil z _ fun U u => by rw [(zero U u).1]; rfl, nil z _ fun U u => by rw [(zero U u).2.1]; rfl,
        nil z _ fun U u => by rw [(zero U u).2.2]; rfl⟩
    · simp only [Named.seeds, Named.guardKey, Named.gateKey, if_neg z]; exact (keys l).1 z
  have a0 : (a : ℕ) = 0 := ha
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨funext fun i => ?_, funext fun i => ?_⟩, ⟨funext fun i => ?_, fun i t ht => ?_⟩, ⟨funext fun i => ?_, ?_, funext fun b => ?_⟩,
    ⟨funext fun l => ?_, funext fun l => ?_, ?_, ?_⟩, ?_, funext fun l => ?_, ?_⟩ <;> simp only [learn, dif_pos ex, ch]
  · rw [a0]; exact sl
  · rw [pt (.ring 16) (a, .inl i) _ (if_pos ⟨one, rfl⟩), vn]
    exact (map_fill F.down₁ ok.down₁.1 (F.words.isSlot _) ((ok.down₁.2.1 _).trans (congrArg _ (a0 ▸ sl.1))) ..).trans (by rw [x₁]; rfl)
  · rw [pt (.ring 15) (a, .inr i) _ (if_pos ⟨one, rfl⟩), vn]
    exact (map_fill F.down₂ ok.down₂.1 (F.words.isSlot _) ((ok.down₂.2.1 _).trans (congrArg _ (a0 ▸ sl.1))) ..).trans (by rw [x₂]; rfl)
  · rw [pt .zero (a, i) _ (if_pos one), dr, vn]; exact congrArg (F.R.ptsQ.fill 0 C'.1 · 0 j) (Finset.sum_apply ..).symm
  · rw [sum_eq_single t (fun t' _ ne => ?_) fun z => absurd (mem_univ _) z, pt (.lane t) (a, i) _ (if_pos ⟨one, ht⟩), dr, vn]
    · exact congrArg (F.R.ptsQ.fill (F.R.lanes.x t) C'.1 · 0 j) (Finset.sum_apply ..).symm
    · have : (order salt).out (C := ∅) (C' := C') (.lane t') (a, i) = none := if_neg fun z => ne (Fin.ext (z.2.symm.trans ht))
      simp only [resultOf, P, Order.program, this]; rfl
  · rw [pt .wide (a, some i) _ (if_pos one), vn]; exact congrArg (F.R.ptsL.fill 0 C'.1 · 0 j) (se i _ (if_pos one))
  · rw [pt .wide (a, none) _ (if_pos one), vk]; exact congrArg (F.R.ptsL.fill 0 C'.1 · 0 j) (ma _ (if_pos one))
  · rw [pt .bit (a, b) _ (if_pos one)]
    refine (map_fill F.embE F.pointsE.1 (F.isSlotE _) ((F.pointsE.2 _).trans (congrArg _ (a0 ▸ sl.2))) ..).trans ?_
    rw [bi b _ (if_pos one), ← vk]; rfl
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
  · rw [pt .toss (a, .inl false) _ (if_pos one), pt .toss (a, .inl true) _ (if_pos one), vc]
    exact congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)) (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..))
  · rw [pt .toss (a, .inr (l, 0)) _ (if_pos one), pt .toss (a, .inr (l, 1)) _ (if_pos one), pt .toss (a, .inr (l, 2)) _ (if_pos one), ← (σ l).2.2.2,
      ← (keys l).2.2.1, ← (keys l).2.2.2]
    exact congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (own ..))
      (congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)) (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)))
  · rw [← (σ j).2.2.2, sum_eq_single j (fun l _ ne => by rw [ow .toss (a, .inr (l, 0)) _ (if_pos one)]; exact if_neg (by simpa using ne.symm))
      fun z => absurd (mem_univ _) z, ow .toss (a, .inr (j, 0)) _ (if_pos one)]
    exact (if_pos (mem_singleton_self _)).trans (own ..)

/-- Streams that give the secrets of a vault and the keys of a table, with known pieces zero but for `υ_U`. -/
theorem exists_streams (law : LawTouch) (ok : F.Ok) (key : Key) (a : F.Index) (ck kk) {n k} (hn : n ∈ (Vault.answer key (.nonce 0 0) ({} : Vault p)).support)
    (hk : k ∈ (Vault.answer key (.kit 0 0) n.2).support) : ∃ (t : F.Sources × F.Values) (υ : F.Rounds),
    let u := Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)
    k.2.nonces 0 = nonceOf C' u key.2 a ∧ k.2.kits 0 = kitOf C' u a ∧ F.R.enc (k.2.coins 0) = tossOf u a ∧ Keys C' u a ck kk ∧ k.2.shifts = fun _ => none := by
  have sp {β : Type} [Zero β] : spread (C' := C') (fun _ => (0 : β)) = 0 := funext fun i => by simp [spread]
  have all {α : Type} {m} {l : PMF α} {x} (h : x ∈ l.support) : (fun _ => x) ∈ (each m fun _ => l).support :=
    MoulinCores.Run.Honest.mem_each fun _ => h
  simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hn hk
  obtain ⟨x, hx, r, hr, μ, hμ, rfl⟩ := hn
  obtain ⟨υ, hυ, hid, hh, E, hE, o, ho, rfl⟩ := hk
  obtain ⟨l, -, -, c⟩ := coupled_right (law p F ∅ C' key.2 (fun _ => (default, 0)) (fun _ => ck) (fun _ => kk) ok)
    (b := (fun _ => ⟨⟨0, (fun i => (product x key.2 i : Short)) - ∑ U : Fin p.seeds, (0 : Fin p.seeds → Fin 256 → Short) U - r⟩, x, r, μ⟩,
      fun _ => ⟨⟨fun U => (0, υ U), o - E.1 - scaledSum (fun U => (0, υ U)) hid⟩, hid, E⟩, fun _ => 0, (default, 0), 0)) (by
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨_, ?_, _, ?_, _, all (PMF.mem_support_uniformOfFintype _), _, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, rfl⟩
    · refine MoulinCores.Run.Honest.mem_each fun _ => ?_
      erw [sp]
      simp only [nonceDraw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨x, hx, r, hr, μ, hμ, rfl⟩
    · refine MoulinCores.Run.Honest.mem_each fun _ => ?_
      erw [sp]
      simp only [kitDraw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨υ, hυ, hid, hh, E, hE, o, ho, rfl⟩)
  exact ⟨_, l.2, by simpa only [update_self] using (c a).1, by simpa only [update_self, Pi.zero_apply] using (c a).2.1, (c a).2.2.1, (c a).2.2.2, rfl⟩

end MoulinTables.Run.Honest
