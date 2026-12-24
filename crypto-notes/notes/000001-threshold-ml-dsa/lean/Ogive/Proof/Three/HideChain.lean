import Ogive.Proof.Three.HideFrame
/-! # Three signers on the box of terms: chains of digests -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s : St Γ} {a : Rho × Mat} {i : Γ.Party} {d₁ : Hash}
namespace Chains

/-- The digest pb before the stage number t. -/
def pbAt (β : Books Γ) (y : Γ.Party × Hash) : ℕ → Hash | 0 => y.2 | t + 1 => (β.stages y)[t]?.elim 0 (·.pb)
theorem pbAt_last {y} (h : β.stages y ≠ []) : (β.stages y).getLast?.elim 0 (·.pb) = pbAt β y (β.stages y).length := by
  obtain ⟨n, m⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 h)
  rw [List.getLast?_eq_getElem?, m]; rfl
theorem has_pb (w : WiredLists G β e s a) {y t z} (h : (β.stages y)[t]? = some z) : Has G s (atH (.asked (pbAt β y t) z.rq)) z.pb := by
  have := w.pbs y t z h; cases t <;> exact this
theorem dig_stage (t : TidyDigests β e) {y} {k : ℕ} {z} (h : (e.digs y)[k]? = some z) : ∃ x, (β.stages y)[k]? = some x :=
  ⟨_, List.getElem?_eq_getElem (t.length y ▸ (List.getElem?_eq_some_iff.1 h).1)⟩
theorem listed_of_digs (t : TidyLists late β e) {y} (h : e.digs y ≠ []) : ∃ l, β.lists y = some l := by
  cases m : β.lists y with
  | none => exact (h (t.empty y m).2.2.2.2.1).elim
  | some l => exact ⟨l, rfl⟩
theorem keyed (t : Tidy late β e) {y l} (h : β.lists y = some l) : ∃ k, β.key = some k := by
  obtain ⟨P, p, -⟩ := t.lists.lists y.1 y.2 l h
  exact Option.isSome_iff_exists.1 (t.blocks.pools _ _ p).2.1
/-- The coin of a digest is the one that passed. -/
theorem dig_coin (t : Tidy late β e) {i d} {k : ℕ} {z} (h : (e.digs (i, d))[k]? = some z) : e.coined (i, d) = some z.coin := by
  obtain ⟨x, m⟩ := dig_stage (t.digests nofun) h
  obtain ⟨l, c⟩ := listed_of_digs t.lists (List.ne_nil_of_mem (List.mem_of_getElem? h))
  rw [((t.digests nofun).dig _ _ _ _ m h).1]
  exact (t.lists.stage i d l k x c m).2.2.2.2.1
/-- Equal histories have covered the same places. -/
theorem start_eq (t : Tidy late β e) {i i' d} {k : ℕ} (l : k ≤ (e.digs (i, d)).length) (h : (e.digs (i, d)).take k = (e.digs (i', d)).take k) :
    startOf β i d k = startOf β i' d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih (by omega) (by simpa [List.take_take] using congrArg (List.take k) h)
    have z : (e.digs (i, d))[k]? = some (e.digs (i, d))[k] := List.getElem?_eq_getElem l
    have z' : (e.digs (i', d))[k]? = some (e.digs (i, d))[k] := by
      have := congrArg (·[k]?) h
      simp only [List.getElem?_take, Nat.lt_succ_self, if_true] at this
      exact this ▸ z
    have key {j} (m : (e.digs (j, d))[k]? = some (e.digs (i, d))[k]) : startOf β j d (k + 1) = startOf β j d k + (e.digs (i, d))[k].n := by
      obtain ⟨x, p⟩ := dig_stage (t.digests nofun) m
      obtain ⟨l, c⟩ := listed_of_digs t.lists (List.ne_nil_of_mem (List.mem_of_getElem? m))
      have q := congrArg Prod.fst ((t.digests nofun).dig _ _ _ _ p m).2.1
      rw [startOf, p, show (e.digs (i, d))[k].n = x.rq.sizes.1 from q]
      exact (t.lists.stage j d l k x c p).2.2.2.1
    rw [key z, key z', ih]
variable (b : Base G s) (n : ¬ s.hit) (t : Tidy late β e) (w : WiredLists G β e s a)
include b n
theorem apartH {x x' : Point .three Γ} {y : x.Ans} {y' : x'.Ans} (h : Has G s (atH x) y) (h' : Has G s (atH x') y') {d : Hash}
    (m : mark (atH x) y = some (.inl d)) (m' : mark (atH x') y' = some (.inl d)) : x = x' := Sum.inl.inj (Sum.inr.inj (Cell.ora.inj (h.apart b n h' m m')))
include t w
/-- **A digest pb names its list.** -/
theorem pb_root {y y' l l'} (h : β.lists y = some l) (h' : β.lists y' = some l') {k k' : ℕ} (m : k ≤ (β.stages y).length) (m' : k' ≤ (β.stages y').length)
    (c : pbAt β y k = pbAt β y' k') : y.2 = y'.2 := by
  obtain ⟨key, hk⟩ := keyed t h
  have mixed {y y' l} (h : β.lists y = some l) {k : ℕ} (m : k + 1 ≤ (β.stages y').length) (c : y.2 = pbAt β y' (k + 1)) : False := by
    have z := List.getElem?_eq_getElem (l := β.stages y') m
    have := apartH b n (w.lists y l key h hk).1 (has_pb w z) rfl (by rw [c, pbAt, z]; rfl)
    cases this
  induction k generalizing k' with
  | zero => cases k'; exacts [c, (mixed h m' c).elim]
  | succ k ih =>
    cases k' with
    | zero => exact (mixed h' m c.symm).elim
    | succ k' =>
      have z := List.getElem?_eq_getElem (l := β.stages y) m; have z' := List.getElem?_eq_getElem (l := β.stages y') m'
      rw [pbAt, pbAt, z, z'] at c
      have := apartH b n (has_pb w z) (has_pb w z') rfl (congrArg (some ∘ Sum.inl) c.symm)
      exact ih (by omega) (by omega) (Point.asked.inj this).1
/-- **The check SameCall.** z is the last digest of the party, c its Claim, and pb the digest of its request. -/
theorem sameCall {k told pb z c d lb} (g : β.gave (i, d₁) = none) (hz : (e.digs (i, d₁)).getLast? = some z)
    (hp : Has G s (atH (.asked ((β.stages (i, d₁)).getLast?.elim 0 (·.pb)) (.release k told))) pb)
    (hc : Has G s (atH (.claim z.d c.1 k (claimed k) c.2)) d) (hl : Has G s (atH (.call d k)) lb) : SameCall β e i d₁ pb (c, k, lb) := by
  have dg := t.digests nofun
  have ne : e.digs (i, d₁) ≠ [] := fun x => by simp [x] at hz
  obtain ⟨l, m⟩ := listed_of_digs t.lists ne
  refine ⟨fun i' d' y' p q => ?_, fun d' x p q => ?_⟩
  · obtain ⟨z', u, d₀, hc', hl'⟩ := w.lbs _ _ p
    obtain ⟨rfl, r⟩ := Point.call.inj (apartH b n hl hl' rfl (congrArg (some ∘ Sum.inl) q))
    obtain ⟨r₁, r₂, -, -, r₃⟩ := Point.claim.inj (apartH b n hc hc' rfl rfl)
    rw [List.getLast?_eq_getElem?] at hz
    rw [Option.mem_def, List.getLast?_eq_getElem?] at u
    obtain ⟨v₁, v₂, v₃⟩ := dg.stages _ _ _ _ _ _ u hz r₁.symm
    obtain rfl : d' = d₁ := v₁
    have l₁ := (List.getElem?_eq_some_iff.1 hz).1; have l₂ := (List.getElem?_eq_some_iff.1 u).1
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rintro rfl; rw [lbs_none dg g] at p; cases p
    · rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at v₃
    · obtain ⟨⟨o, pc⟩, k', lb'⟩ := y'
      dsimp only at q r r₂ r₃
      rw [q, ← r, ← r₂, ← r₃]
  · obtain ⟨y, u, -⟩ := t.lists.gave _ _ p
    have ne' : β.stages (i, d') ≠ [] := fun x => by simp [x] at u
    have ne₁ : β.stages (i, d₁) ≠ [] := fun x => ne (List.length_eq_zero_iff.1 (by rw [dg.length, x]; rfl))
    obtain ⟨l', m'⟩ := listed_of_digs (y := (i, d')) t.lists fun x => ne' (List.length_eq_zero_iff.1 (by rw [← dg.length, x]; rfl))
    have := (Point.asked.inj (apartH b n (w.gave _ _ p) hp rfl (congrArg (some ∘ Sum.inl) q.symm))).1
    rw [pbAt_last ne', pbAt_last ne₁] at this
    obtain rfl : d' = d₁ := pb_root b n t w m' m le_rfl le_rfl this
    rw [g] at p; cases p
omit b n t w in
variable (G e s) in
/-- What the digest d₀ before a stage holds, for the stage number k. -/
def Before (x : Γ.Party × Hash) (y : Dig Γ) (d₀ : Hash) : ℕ → Prop
  | 0 => Has G s (atH (.opened x.2 y.coin)) d₀
  | k + 1 => ∃ z ∈ (e.digs x)[k]?, ∃ c ∈ y.told, Has G s (atH (.claim z.d c.1 z.places.length 0 c.2)) d₀
/-- **The check SameStage.** -/
theorem sameStage {l k y d₀} (hl : β.lists (i, d₁) = some l) (hk : β.key = some k) (hc : e.coined (i, d₁) = some y.coin)
    (h₀ : e.digs (i, d₁) = [] → y.told = none)
    (hp : y.places = Hop.eval (outer G) (picks a.2 k.2 d₁ l y.coin (startOf β i d₁ (e.digs (i, d₁)).length) y.n))
    (hd : Has G s (atH (.stage d₀ y.n y.kit (y.places.map (·.2.2.ctilde)))) y.d) (hb : Before G e s (i, d₁) y d₀ (e.digs (i, d₁)).length) :
    SameStage e i d₁ y := by
  have dg := t.digests nofun
  intro i' d' j m₀
  obtain ⟨z, hz, m⟩ := Option.map_eq_some_iff.1 m₀
  clear m₀
  obtain ⟨l', hl'⟩ := listed_of_digs t.lists (List.ne_nil_of_mem (List.mem_of_getElem? hz))
  obtain ⟨p, d₀', hd', hb'⟩ := w.digs _ l' k j z hl' hk hz
  obtain ⟨rfl, r₁, r₂, -⟩ := Point.stage.inj (apartH b n hd' hd rfl (congrArg (some ∘ Sum.inl) m.symm))
  obtain ⟨x, hx⟩ := dig_stage dg hz
  have fin (same : d' = d₁) (len : j = (e.digs (i, d₁)).length) (pre : (e.digs (i', d')).take j = e.digs (i, d₁)) (co : z.coin = y.coin) (told : z.told = y.told) :
      d' = d₁ ∧ i' ≠ i ∧ (e.digs (i', d')).take (j + 1) = e.digs (i, d₁) ++ [y] := by
    subst same
    have lt := (List.getElem?_eq_some_iff.1 hz).1
    refine ⟨rfl, by rintro rfl; omega, ?_⟩
    obtain rfl : l' = l := t.lists.same _ _ _ _ _ hl' hl
    have st : startOf β i' d' j = startOf β i d' j := start_eq t lt.le (by rw [pre, List.take_of_length_le len.ge])
    have pl : z.places = y.places := by rw [p, hp, co, r₁, ← len]; dsimp only; rw [st]
    rw [List.take_add_one, pre, hz]
    have key {z y : Dig Γ} (a : z.coin = y.coin) (b : z.told = y.told) (c : z.n = y.n) (d : z.kit = y.kit) (f : z.places = y.places) (g : z.d = y.d) : z = y := by
      cases z; cases y; simp_all
    rw [key co told r₁ r₂ pl m]; rfl
  cases j with
  | zero =>
    cases len : (e.digs (i, d₁)).length with
    | zero =>
      rw [len] at hb
      obtain ⟨u, v⟩ := Point.opened.inj (apartH b n hb' hb rfl rfl)
      have nil := List.length_eq_zero_iff.1 len
      exact fin u len.symm (by rw [nil]; rfl) v (((dg.dig _ _ _ _ hx hz).2.2.2.1.2 rfl).trans (h₀ nil).symm)
    | succ k₀ =>
      rw [len] at hb; obtain ⟨_, -, _, -, hb⟩ := hb
      cases apartH b n hb' hb rfl rfl
  | succ j =>
    obtain ⟨z', u', c', v', hb'⟩ := hb'
    cases len : (e.digs (i, d₁)).length with
    | zero => rw [len] at hb; cases apartH b n hb' hb rfl rfl
    | succ k₀ =>
      rw [len] at hb; obtain ⟨z₀, u, c, v, hb⟩ := hb
      obtain ⟨q₁, q₂, -, -, q₃⟩ := Point.claim.inj (apartH b n hb' hb rfl rfl)
      obtain ⟨same, rfl, pre⟩ := dg.stages _ _ _ _ _ _ u' u q₁
      obtain rfl : d' = d₁ := same
      have pre' : (e.digs (i', d')).take (j + 1) = e.digs (i, d') := pre.trans (List.take_of_length_le len.le)
      have zz : z' = z₀ := by
        have := congrArg (·[j]?) pre'
        simp only [List.getElem?_take, Nat.lt_succ_self, if_true] at this
        exact Option.some.inj (u'.symm.trans (this.trans u))
      refine fin rfl len.symm pre' ?_ (v'.trans ((congrArg some (Prod.ext q₂ q₃)).trans v.symm))
      have c₁ := (dig_coin t hz).symm.trans (dig_coin t u'); have c₂ := hc.symm.trans (dig_coin t u)
      rw [Option.some.inj c₁, Option.some.inj c₂, zz]
end Chains
end Ogive.Three.Proof.Hide
