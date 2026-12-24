import LargeTables.Proof.Wire.Honest.StockPhases

/-! # Honest runs on messages: the key and the stock -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus KeyTest Fit ShortShift shift offset)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Level firstMark free free_insert split_range kit_reaches nonce_reaches)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R} {w : Prop}
  {v : Choices p} {M : Set Item} {tk : Name → Moulin.Digits} {done : Set Name} {n : ℕ} {s : St R}

/-- An item is drawn, and all hold it. -/
theorem item_step {β : Type} {y : Item} (hw : Wired C C' named key) (h : Lv C C' key w M M (free M) tk done n s) (new : y ∉ M) {W : Vault p → Prop}
    (want : w → ∃ z ∈ (Vault.answer key (drawing y) s.2.vault).support, W z.2) {f : Adversary p β} {P}
    (next : ∀ t, Lv C C' key w (insert y M) (insert y M) (update (free M) y (some (firstMark y))) tk done n t → (∀ x ≠ y, Alike s.2.vault t.2.vault x) →
      (w → W t.2.vault) → Reach w (lawWith (host H g C Q C' key named 0) f t) P) :
    Reach w (lawWith (host H g C Q C' key named 0) (ask (making y) >>= fun _ => (Cᶜ.toList.forM fun j => do let _ ← ask (.hold j y)) >>= fun _ => f) s) P :=
  (make_step h new want).seq fun _ ⟨a, b, c⟩ => (hold_all a (hw.2.2.2.1 y) (Set.mem_insert _ _) new (if_neg new)).seq fun _ ⟨d, e⟩ => next _ d (e ▸ b) (e ▸ c)
theorem item_end {y : Item} (hw : Wired C C' named key) (h : Lv C C' key w M M (free M) tk done n s) (new : y ∉ M) {W : Vault p → Prop}
    (want : w → ∃ z ∈ (Vault.answer key (drawing y) s.2.vault).support, W z.2) {P : Unit × St R → Prop}
    (next : ∀ t, Lv C C' key w (insert y M) (insert y M) (update (free M) y (some (firstMark y))) tk done n t → (∀ x ≠ y, Alike s.2.vault t.2.vault x) →
      (w → W t.2.vault) → P ((), t)) :
    Reach w (lawWith (host H g C Q C' key named 0) (ask (making y) >>= fun _ => Cᶜ.toList.forM fun j => do let _ ← ask (.hold j y)) s) P :=
  (make_step h new want).seq fun _ ⟨a, b, c⟩ => (hold_all a (hw.2.2.2.1 y) (Set.mem_insert _ _) new (if_neg new)).mono fun _ ⟨d, e⟩ => next _ d (e ▸ b) (e ▸ c)

theorem stock_reach (h : Runs C Q v key) (hw : Wired C C' named key) (c : Name → Chal) (pass : Name → Prop)
    (hc : w → Verdict ∧ ∀ κ, Fit (c κ) ∧ ShortShift (shift (c κ) key.2)) (first : Lv C C' key w ∅ ∅ (free ∅) 0 ∅ 0 s) :
    Reach w (lawWith (host H g C Q C' key named 0) (stock C v key.pub) s) fun r => (∃ b, (w → b = 1) ∧ Opened C C' key v b r.1 r.2) ∧ (w →
      (∀ a < v.stock, r.2.2.vault.nonces a = 0 ∧ r.2.2.vault.masks a = 0 ∧ r.1.getD a 0 = MoulinTables.Honest.quiet key.1.2 0) ∧
      ∀ κ < 2 * v.stock, ((r.2.2.vault.kits κ).Passes (index (statistic key.2 0 (c κ) + (r.2.2.vault.kits κ).mask)) ↔ pass κ)) := by
  have ne : Cᶜ.Nonempty := by
    have a := h.1.overlap; have b : #v.signers ≤ p.N := by simpa using card_le_univ v.signers
    have := h.2.1; have := h.2.2.1
    exact card_pos.1 (by rw [card_compl, Fintype.card_fin]; omega)
  let I (f : ℕ → Item) (d : List ℕ) : Set Item := {y | ∃ n ∈ d, y = f n}
  have ins (M : Set Item) (f d n) : M ∪ I f (d ++ [n]) = insert (f n) (M ∪ I f d) := by ext y; simp [I, or_and_right, exists_or, or_assoc, or_comm, or_left_comm]
  let K (V : Vault p) (κ : Name) := (V.kits κ).Passes (index (statistic key.2 0 (c κ) + (V.kits κ).mask)) ↔ pass κ
  rw [stock]
  refine Reach.seq (M := fun r => Lv C C' key w (∅ ∪ I .coin [0, 1]) (∅ ∪ I .coin [0, 1]) (free (∅ ∪ I .coin [0, 1])) 0 ∅ 0 r.2)
    (Reach.forM (Inv := fun d => Lv C C' key w (∅ ∪ I .coin d) (∅ ∪ I .coin d) (free (∅ ∪ I .coin d)) 0 ∅ 0) (List.range 2) [] (fun d k rest t e i => ?_)
      (by simpa [I] using first)) fun r i => ?_
  · obtain ⟨rfl, -⟩ := split_range e
    rw [ins, ← free_insert]
    exact item_end (y := .coin k) (W := fun _ => True) hw i (by simp [I]) (fun _ => let ⟨z, hz⟩ := PMF.support_nonempty _; ⟨z, hz, trivial⟩)
      fun t a _ _ => a
  set M₀ := ∅ ∪ I .coin [0, 1] with hM₀
  refine Reach.seq (Reach.forM (Inv := fun d t => Lv C C' key w (M₀ ∪ I .kit d) (M₀ ∪ I .kit d) (free (M₀ ∪ I .kit d)) 0 ∅ 0 t ∧ (w → ∀ κ ∈ d, K t.2.vault κ))
    (List.range (2 * v.stock)) [] (fun d k rest t e ⟨i, i'⟩ => ?_) ⟨by simpa [I] using i, by simp⟩) fun r ⟨i, ki⟩ => ?_
  · obtain ⟨rfl, -⟩ := split_range e
    rw [ins, ← free_insert]
    refine item_end (y := .kit k) (W := (K · k)) hw i (by simp [I, hM₀]) (fun y => ?_) fun u a b b' => ⟨a, fun y κ hκ => ?_⟩
    · obtain ⟨x, hx, e⟩ := kit_reaches (hc y).1 key ((hc y).2 k).1 ((hc y).2 k).2 k t.2.vault (pass k)
      exact ⟨_, hx, by simpa only [K, update_self] using e⟩
    · by_cases e : κ = k
      · exact e ▸ b' y
      · simpa only [K, show u.2.vault.kits κ = _ from b (.kit κ) (by simpa using e)] using i' y κ (by simpa [e] using hκ)
  simp only [List.nil_append] at i ki
  set M₁ := M₀ ∪ I .kit (List.range (2 * v.stock)) with hM₁
  refine (Reach.mapM (Inv := fun d o t => o.length = d.length ∧ (∃ tk, (∀ a ∈ d, tk a = v.commit key.1.2 a (o.getD a 0)) ∧
      Lv C C' key w (M₁ ∪ I .attempt d) (M₁ ∪ I .attempt d) (free (M₁ ∪ I .attempt d)) tk {a | a ∈ d} d.length t) ∧ t.2.vault.kits = r.2.2.vault.kits ∧
      (w → ∀ a ∈ d, t.2.vault.nonces a = 0 ∧ t.2.vault.masks a = 0 ∧ o.getD a 0 = MoulinTables.Honest.quiet key.1.2 0)) (List.range v.stock) [] []
    (fun d a rest o t e ⟨len, ⟨tk, ht, i⟩, kv, old⟩ => ?_) ⟨rfl, ⟨0, by simp, by simpa [I] using i⟩, rfl, by simp⟩).mono
    fun u ⟨len, ⟨tk, ht, i⟩, kv, x⟩ => ⟨?_, fun y => ⟨fun a ha => by simpa using x y a (by simpa using ha), fun κ hκ => by
      simpa only [K, kv] using ki y κ (by simpa using hκ)⟩⟩
  · simp only [List.nil_append] at len ht i
    have m1 (k) (hk : k < 2) : Item.coin k ∈ M₁ ∪ I .attempt (List.range v.stock) := by
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hk)) with rfl | rfl <;> simp [hM₁, hM₀, I]
    have m2 (k) (hk : k < 2 * v.stock) : Item.kit k ∈ M₁ ∪ I .attempt (List.range v.stock) := by simp [hM₁, hM₀, I, hk]
    have m3 (k) (hk : k < v.stock) : Item.attempt k ∈ M₁ ∪ I .attempt (List.range v.stock) := by simp [I, hk]
    obtain ⟨b, b1, sh⟩ := i.knows.shared hw.1 m1 m2 m3
    refine ⟨b, b1, i.tally, ⟨i.level.key, i.level.called, fun j hj => ?_⟩, i.shifts, sh, by simpa using len, fun a ha => i.masks a (by simp [hM₁, hM₀, I]; omega)⟩
    obtain ⟨x, y⟩ := i.level.mark j hj
    exact ⟨fun k hk => by rw [x]; exact if_pos (m1 k hk), fun k hk => by rw [x]; exact if_pos (m2 k hk),
      fun k hk => ⟨by rw [x]; exact if_pos (m3 k hk), y ▸ ht k (by simpa using hk)⟩⟩
  obtain ⟨rfl, ha⟩ := split_range e
  have new : Item.attempt a ∉ M₁ ∪ I .attempt (List.range a) := by simp [I, hM₁, hM₀]
  refine item_step (y := .attempt a) (W := fun V => V.nonces a = 0 ∧ V.masks a = 0) hw i new
    (fun _ => ⟨_, nonce_reaches key a t.2.vault, update_self .., update_self ..⟩) fun u i b b' => ?_
  refine (commit_all h.1 hw.1 hw.2.1 hw.2.2.1 ne i (Set.mem_insert _ _) (by simp) (update_self ..)
    (by rw [List.length_range]; exact ha.trans_le h.2.2.2.2.2.2.1) _ (centred (-offset 0) - (v.help a).1, -(v.help a).2)).seq fun x ⟨i, e₁, sx⟩ => ?_
  refine (take_all i (Set.mem_insert _ _) (update_self ..)).seq fun z ⟨i, e₂⟩ => .pure ?_
  simp only [List.length_range] at len
  have get (y : Sums) (k) (hk : k < a) : (o ++ [y]).getD k 0 = o.getD k 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (len ▸ hk : k < o.length)]
  have top (y : Sums) : (o ++ [y]).getD a 0 = y := by simp [List.getD_eq_getElem?_getD, ← len]
  have ev : z.2.2.vault = u.2.vault := e₂.trans e₁
  refine ⟨by simp [len], ⟨_, fun k hk => ?_, by
    rw [update_idem, free_insert] at i
    rw [ins]; convert i using 1
    · ext; simp [or_comm]
    · simp⟩, by rw [ev, ← kv]; exact funext fun κ => b (.kit κ) nofun, fun y k hk => ?_⟩
  · rcases List.mem_append.1 hk with hk | hk
    · have : k < a := by simpa using hk
      rw [update_of_ne this.ne, ht k hk, get _ k this]
    · obtain rfl := List.mem_singleton.1 hk
      rw [update_self, top]; rfl
  · rw [ev]
    rcases List.mem_append.1 hk with hk | hk
    · have : k < a := by simpa using hk
      obtain ⟨e1, e2⟩ := b (.attempt k) (by simpa using this.ne)
      rw [e1, e2, get _ k this]; exact old y k hk
    · obtain rfl := List.mem_singleton.1 hk
      refine ⟨(b' y).1, (b' y).2, ?_⟩
      rw [top, sx y, (b' y).2]
      simp only [MoulinTables.Honest.quiet, modq_sub, modq_neg, modq_centred, Option.getD_some, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> abel

theorem partStock : PartStock := fun p R H g C C' Q key named v h hw => by
  have k := law_key (H := H) (g := g) (C := C) (C' := C') (Q := Q) (named := named) (e := 0) h.2.2.2.2.2.2.2.2.2
  have o : opening H g C Q C' key named v = lawWith (host H g C Q C' key named 0) (stock C v key.pub) ({},
      { shared := True, desk := { book := { key := some key.pub, keyed := True }, mine := fun j => { key := keyPoints C' key.2 (fun _ => {}) j } } }) := by
    rw [opening, k]; exact (PMF.pure_bind _ _).trans (if_pos rfl)
  have first (w : Prop) : Lv C C' key w ∅ ∅ (free ∅) 0 ∅ 0 (({}, { shared := True, desk := { book := { key := some key.pub, keyed := True }, mine := fun j =>
      { key := keyPoints C' key.2 (fun _ => {}) j } } }) : St R) :=
    ⟨rfl, ⟨rfl, fun _ _ => ⟨funext fun _ => by simp [free], rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩, rfl, trivial, fun _ _ => rfl, by simp,
      ⟨fun _ _ => rfl, nofun⟩, fun _ _ => rfl⟩
  refine ⟨fun r hr => by rw [k] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr], fun r hr => ?_, fun c pass hv hc => ?_⟩
  · obtain ⟨b, -, x⟩ := ((stock_reach (H := H) (g := g) (w := False) h hw 0 (fun _ => True) nofun (first _)).1 id r (o ▸ hr)).1
    exact ⟨b, x⟩
  · obtain ⟨r, hr, ⟨b, e, x⟩, y⟩ := (stock_reach (H := H) (g := g) (w := True) h hw c pass (fun _ => ⟨hv, hc⟩) (first _)).2 trivial
    exact ⟨r, o ▸ hr, e trivial ▸ x, y trivial⟩

end LargeTables.Wire.Calm
