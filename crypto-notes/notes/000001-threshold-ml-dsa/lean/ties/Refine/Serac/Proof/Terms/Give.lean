import Refine.Serac.Proof.Terms.Both
/-! # Products and deposits of the first kind -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (deg Ident)
open Refine.SeedEngine.Proof (digits_one)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.First
open Common (Bytes Vec)
open _root_.MoulinCores (Name)
open _root_.MoulinCores.Wire.First (Table Named Hidden twinPoint twinWeight)
open _root_.MoulinCores.Run.First (ownProducts ownGive)
variable {π : Model} {sh : key.Share} {c : π.Crew} {S : ℕ} {j : π.Party} (M : Tools sh.group.profile π)

theorem _root_.Refine.Serac.Terms.At.row (h : At π sh c S j) : Row sh.group.profile := h.share.group.row
theorem _root_.Refine.Serac.Terms.At.signers (h : At π sh c S j) : Is (π.signers c) S := is_signers h.row h.models h.crew
theorem _root_.Refine.Serac.Terms.At.all (h : At π sh c S j) : Is (univ : Finset π.Party) (everyone sh.group.profile) :=
  is_univ h.row h.models
theorem _root_.Refine.Serac.Terms.At.count (h : At π sh c S j) : (listed S).length = T sh.group.profile := h.crew.1.length
theorem slot_zero (hp : Row sh.group.profile) (k : sh.group.profile.kind = .First) (a : (R sh M).Slot) : a = 0 := by
  have := (hp.first k).2.2.1
  have b : a.val < slots sh.group.profile - 1 + 1 := a.2
  exact Fin.ext (by show a.val = 0; omega)
theorem twinWeight_eq {O : Finset π.Party} {U : ℕ} (h : Is O U) (hj : j.val = sh.me.val) :
    twinWeight (R := R sh M) O j 0 = (inSix (weights sh U).1, (weights sh U).2) := by
  have a := weightSix M h j
  have b := weightK M h 0 j
  rw [hj] at a b
  exact Prod.ext a b

/-- The hidden values for a kit. -/
abbrev hiddenOf (T : (z : Table (R sh M)) → z.Val) (κ : Name) : Hidden (R sh M) :=
  ⟨T .tagKeys, T (.blinds κ.1), (T (.screens κ)).1, (T (.screens κ)).2⟩
variable {M} {T : (z : Table (R sh M)) → z.Val} {C' : Finset π.Party} {m : Named (R sh M)} {α : Name} {β : Twin}

/-- The products of a holder with the blinds. -/
theorem products_eq (h : At π sh c S j) (k : sh.group.profile.kind = .First) (hb : Blinded sh M j T C' m α β) (x : (R sh M).Values) :
    let own := ownProducts C' univ m (hiddenOf M T α) x j
    let L := weights sh (everyone sh.group.profile)
    (∀ i, own.outputs.gamma i = inSix L.1 * β.1 * x.gamma i) ∧ (∀ i, own.outputs.product i = inSix L.1 * β.1 * x.product i) ∧
    own.outputs.mask = inSix L.1 * β.1 * x.mask ∧ (∀ i, own.outputs.cells i = L.2 * β.2 * x.cells i) ∧ own.one = (inSix L.1 * β.1, L.2 * β.2) := by
  have e : ∀ a, twinWeight (R := R sh M) univ j a * twinPoint C' j a (m.blind a) (T (.blinds α.1)) =
      (inSix (weights sh (everyone sh.group.profile)).1 * β.1, (weights sh (everyone sh.group.profile)).2 * β.2) := fun a => by
    obtain rfl := slot_zero M h.row k a
    rw [twinWeight_eq M h.all h.me, hb]; rfl
  exact ⟨fun i => congrArg (·.1 * x.gamma i) (e _), fun i => congrArg (·.1 * x.product i) (e _), congrArg (fun z : Twin => z.1 * x.mask) (e _),
    fun i => congrArg (·.2 * x.cells i) (e _), e _⟩
theorem screened_eq (h : At π sh c S j) {κ : items.Kit} (hs : Screened sh M S j T C' m α κ) (x : (R sh M).Values) {i : ℕ}
    (hi : i < (listed S).length) : let L := weights sh (everyone sh.group.profile)
    entry (fun l => twinPoint (R := R sh M) C' j 0 (m.factor l) ((T (.screens α)).2 l)) (listed S)[i]! = twin κ.factors.val[i]! ∧
    entry (ownProducts C' univ m (hiddenOf M T α) x j).screened (listed S)[i]! =
      (inSix L.1, L.2) * twin κ.factors.val[i]! * twin κ.screens := by
  have len := congrArg List.length hs.2
  simp only [toward, List.length_map] at len
  have e := congrArg (·[i]!) hs.2
  simp only [toward_get _ hi] at e
  have e' : (κ.factors.val.map twin)[i]! = twin κ.factors.val[i]! := by simp [len ▸ hi]
  rw [e'] at e
  obtain ⟨lt, -⟩ := lt_of_listed h.signers (l := (listed S)[i]!) (by simp [hi])
  refine ⟨e, ?_⟩
  rw [entry_of_lt _ lt] at e ⊢
  rw [← e, ← hs.1, ← twinWeight_eq M h.all h.me]
  rfl

theorem give_returns (x : (R sh M).Values) (y : MoulinCores.Wire.First.Lot) :
    Returns T (ownGive (fun _ => univ) ∅ C' c m x α j y)
      ((ownProducts C' univ m (hiddenOf M T α) x j).part y + ∑ l ∈ π.signers c \ ∅, T (.hands y) j l) := fun _ => rfl

theorem deposit_tab (h : At π sh c S j) (layer : List Bytes) (pool : Bytes) (y : Lot) {n : ℕ × ℕ} (x : Both) (hp : x.p.length = n.1)
    (hk : x.k.length = n.2) (z : π.Party → Both) (hz : ∀ l ∈ π.signers c, handed (sealedKid sh.group) layer[l.val]! pool y j.val l.val (.zeros n) = some (z l)) :
    let L := weights sh (everyone sh.group.profile)
    deposit sh layer S pool y x = some (tab n (fun i => x.p[i]! * inSix L.1 + ∑ l ∈ π.signers c, (z l).p[i]!)
      fun i => x.k[i]! * L.2 + ∑ l ∈ π.signers c, (z l).k[i]!).write := by
  intro L
  have e : x.scale L = tab n (fun i => x.p[i]! * inSix L.1) fun i => x.k[i]! * L.2 := by
    conv_lhs => rw [tab_self x hp hk]
    simp only [Both.scale, tab, List.map_map, Function.comp_def]
  have := h.signers.lists.shifts (fun l => (handTapes (sealedKid sh.group) layer[l]! pool y sh.me.val l).1)
    (fun l => (handTapes (sealedKid sh.group) layer[l]! pool y sh.me.val l).2) (fun _ => 1) z (fun l hl => by rw [← h.me]; exact hz l hl)
    (fun i => x.p[i]! * inSix L.1) fun i => x.k[i]! * L.2
  simp only [one_smul] at this
  unfold deposit handed
  rw [e, this]; rfl

theorem append_left {γ : Type} [Inhabited γ] (a b : List γ) {i : ℕ} (h : i < a.length) : (a ++ b)[i]! = a[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem append_right {γ : Type} [Inhabited γ] (a b : List γ) {n : ℕ} (h : a.length = n) (i : ℕ) : (a ++ b)[n + i]! = b[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, ← h]
theorem map_get {γ δ : Type} [Inhabited γ] [Inhabited δ] (g : γ → δ) (l : List γ) {i : ℕ} (h : i < l.length) : (l.map g)[i]! = g l[i]! := by
  simp [h]
theorem atPool_get (h : (resPs sh.gamma.val).length = 128) : (∀ i < 128, (atPool sh β).p[i]! = β.1 * inSix (resPs sh.gamma.val)[i]!) ∧
    (atPool sh β).p[128]! = β.1 :=
  ⟨fun i hi => (append_left _ _ (by rw [List.length_map]; omega)).trans (map_get _ _ (by omega)),
    append_right _ [β.1] (n := 128) (by rw [List.length_map, h]) 0⟩
theorem atKit_get (κ : items.Kit) : (∀ b < 63, (atKit sh β κ).k[b]! = β.2 * inE (deg sh.group.profile.cores) (nats κ.products.val)[b + 1]!) ∧
    ∀ i < κ.factors.val.length, ((atKit sh β κ).p[1 + i]!, (atKit sh β κ).k[63 + i]!) = twin κ.factors.val[i]! * twin κ.screens := by
  have lk : ((nats κ.products.val).drop 1).length = 63 := by simp
  refine ⟨fun b hb => ?_, fun i hi => Prod.ext ?_ ?_⟩
  · refine (append_left _ _ (by rw [List.length_map]; omega)).trans ((map_get _ _ (by omega)).trans ?_)
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop, add_comm 1 b]
  · rw [add_comm 1 i]
    exact (map_get _ _ (by rw [List.length_map]; exact hi)).trans (congrArg Prod.fst (map_get _ _ hi))
  · exact (append_right _ _ (by rw [List.length_map, lk]) i).trans
      ((map_get _ _ (by rw [List.length_map]; exact hi)).trans (congrArg Prod.snd (map_get _ _ hi)))

theorem gives_holds : Gives := by
  intro π sh M layer S j T C' c m a x κ α β y p h k _ hb give
  have sig : ∀ l ∈ π.signers c, S.testBit l.val := fun l hl => (h.signers.2.2 l).1 hl
  obtain ⟨e1, e2, e3, e4, e5⟩ := products_eq h k hb (points sh M atRoots a x (resPs y.u.val) κ)
  refine ⟨fun kit hκ hs hands => ?_, fun ν pool nonce hu hands => ?_⟩
  · choose! X Y hX hY pX pY using hands
    have lg : (resPs sh.gamma.val).length = 128 := by simp [resPs, h.share.gamma.1]
    have lf : κ.factors.val.length = (listed S).length := by rw [hκ.factors.1, h.count, tagging, if_pos k]
    have lk : (nats κ.products.val).length = 64 := by simp
    have d1 := deposit_tab h layer kit.1 .pool (n := (129, 1)) (atPool sh β) (by simp [atPool, lg]) rfl X fun l hl => hX l (sig l hl)
    have d2 := deposit_tab h layer kit.1 (.kit kit.2) (n := (1 + (listed S).length, 63 + (listed S).length)) (atKit sh β κ)
      (by simp [atKit, lf, add_comm]) (by simp [atKit, lf]) Y fun l hl => by rw [h.count]; exact hY l (sig l hl)
    refine ⟨_, _, _, _, d1, d2, give_returns _ _, give_returns _ _, ?_, ?_⟩
    · convert isPool_tab _ _ using 1
      rw [sdiff_empty, sum_congr rfl fun l hl => (pX l (sig l hl)).2.2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [spread_add, spread_sum, Prod.fst_add, Prod.fst_sum]
        refine congrArg₂ (· + ·) ?_ rfl
        funext i
        refine (e1 i).trans ?_
        rw [spread_congr (g := fun i => (atPool sh β).p[i]! * _) (g' := fun i => inSix (weights sh (everyone p)).1 * β.1 * inSix (resPs sh.gamma.val)[i]!)
          fun i hi => by rw [(atPool_get lg).1 i hi]; ring, spread_mul]
        rfl
      · rw [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum]
        refine congrArg₂ (· + ·) ?_ rfl
        refine (congrArg Prod.fst e5).trans ?_
        rw [(atPool_get lg).2]; exact mul_comm ..
      · rw [Prod.snd_add, Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
        refine congrArg₂ (· + ·) ?_ rfl
        refine (congrArg Prod.snd e5).trans ?_
        exact mul_comm _ β.2
    · have parts := fun l hl => (pY l (sig l hl)).parts
      convert isKit_tab _ _ _ ((ownProducts C' univ m (hiddenOf M T α) (points sh M atRoots a x (resPs y.u.val) κ) j).screened +
        ∑ l ∈ π.signers c, (T (.hands (.kit α)) j l).2.2) fun i hi => ?_ using 1
      · rw [sdiff_empty]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [Prod.fst_add, Prod.fst_sum, sum_congr rfl fun l hl => (parts l hl).1]
          refine congrArg₂ (· + ·) ?_ rfl
          refine e3.trans ?_
          simp only [atKit, List.getElem!_cons_zero, points]; ring
        · rw [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, sum_congr rfl fun l hl => (parts l hl).2.1, ← cells_sum]
          have : (ownProducts C' univ m (hiddenOf M T α) (points sh M atRoots a x (resPs y.u.val) κ) j).outputs.cells =
              cells fun a => (weights sh (everyone p)).2 * β.2 * inE (deg p.cores) (nats κ.products.val)[a]! :=
            funext fun i => (e4 i).trans (cells_mul ..).symm
          refine (congrArg (· + _) this).trans ?_
          rw [← cells_add]
          refine cells_congr fun a ha => ?_
          simp only [withPool, tab]
          split_ifs with z
          · rw [range_get _ (by omega), z, hκ.one]
            refine congrArg₂ (· + ·) ?_ rfl
            rw [inE, digits_one, mul_one]; exact mul_comm _ β.2
          · refine congrArg₂ (· + ·) ?_ rfl
            obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
            rw [Nat.succ_sub_one, (atKit_get κ).1 b (by omega)]
            ring
        · rw [Prod.snd_add, Prod.snd_add, Prod.snd_sum, Prod.snd_sum]; rfl
      · obtain ⟨lt, -⟩ := lt_of_listed h.signers (l := (listed S)[i]!) (by simp [hi])
        have s := (screened_eq h hs (points sh M atRoots a x (resPs y.u.val) κ) hi).2
        have t := fun l hl => (parts l hl).2.2 i hi
        simp only [entry_of_lt _ lt] at s t ⊢
        rw [Pi.add_apply, s, Finset.sum_apply, sum_congr rfl t]
        have g := (atKit_get (sh := sh) (β := β) κ).2 i (lf ▸ hi)
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, Prod.fst_sum, mul_assoc, ← g]
          exact congrArg (· + _) (mul_comm ..)
        · rw [Prod.snd_add, Prod.snd_sum, mul_assoc, ← g]
          exact congrArg (· + _) (mul_comm ..)
  · choose! Z hZ pZ using hands
    have lu : (resPs y.u.val).length = 256 := by simp [resPs, hu]
    have d := deposit_tab h layer pool (.nonce nonce.1 nonce.2) (n := (256, 0)) (atNonce β y) (by simp [atNonce, lu]) rfl Z fun l hl => hZ l (sig l hl)
    refine ⟨_, _, d, give_returns _ _, ?_⟩
    convert isNonce_tab _ _ using 1
    funext i
    rw [sdiff_empty, Pi.add_apply, Finset.sum_apply, sum_congr rfl fun l hl => (pZ l (sig l hl)).get i]
    refine congrArg₂ (· + ·) ?_ rfl
    refine (e2 i).trans ?_
    rw [show (atNonce β y).p[i.val]! = β.1 * inSix (resPs y.u.val)[i.val]! from map_get _ _ (by rw [lu]; exact i.2)]
    simp only [points]; ring

end Refine.Serac.Terms.Proof
