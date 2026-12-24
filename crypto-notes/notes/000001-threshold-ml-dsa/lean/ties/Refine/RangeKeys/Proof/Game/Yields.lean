import Refine.RangeKeys.Proof.Game.Oracles
/-! # Programs of the reduction, and steps that read the fixed functions alone -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

section Programs
variable {g : Group} {W : World (frame Y g)} {m m₁ m' : Model Y} {α β : Type}
theorem yields_pure (v : α) : Yields W (pure v) m v m := rfl
theorem Yields.bind {p : Below Y α} {f : α → Below Y β} {v : α} {u : β} (h : Yields W p m v m₁) (h' : Yields W (f v) m₁ u m') :
    Yields W (p >>= f) m u m' := by
  have : ∀ (p : Below Y α) m, eval W.T ((p >>= f).serve (Full.host g.a W.sk) m) =
      (eval W.T (p.serve (Full.host g.a W.sk) m)).bind fun r => eval W.T ((f r.1).serve (Full.host g.a W.sk) r.2) := fun p => by
    induction p with
    | ret a => exact fun _ => rfl
    | draw l k ih => exact fun _ => rfl
    | ask x k ih =>
      intro m
      refine (eval_bind _ (Full.host g.a W.sk x m) _).trans (Eq.trans ?_ (congrArg (Option.bind · _) (eval_bind _ (Full.host g.a W.sk x m) _).symm))
      cases eval W.T (Full.host g.a W.sk x m) with
      | none => rfl
      | some r => exact ih ..
  unfold Yields at *
  rw [this, h]; exact h'
theorem yields_move {x : Full.Move Y.G (eight Y.sam)} {out} (h : Bridge.Does W x out m m') : Yields W (move x) m out m' :=
  (eval_bind _ (Full.host g.a W.sk x m) _).trans (by rw [show Refine.Nilas.eval W.T _ = _ from h]; rfl)
theorem yields_ask {κ l x out} (h : Serves W κ l x out m m') : Yields W (ask κ l x) m out m' := yields_move h
theorem Yields.map {p : Below Y α} {v : α} (f : α → β) (h : Yields W p m v m') : Yields W (f <$> p) m (f v) m' :=
  h.bind (f := fun a => pure (f a)) (yields_pure _)
theorem yields_get (z : Open Y) : Yields W z.get m (W.T z.point) m := by
  cases z <;> exact yields_move rfl
/-- A table with the true answers at the listed points. -/
def fetched (T T₀ : Table Y.sam) (zs : List (Open Y)) : Table Y.sam := zs.foldl (fun U z => update U z.point (T z.point)) T₀
theorem yields_fetch (T₀ : Table Y.sam) (zs : List (Open Y)) : Yields W (fetch T₀ zs) m (fetched W.T T₀ zs) m := by
  induction zs generalizing T₀ with
  | nil => rfl
  | cons z zs ih => exact ((yields_get z).map _).bind (ih _)
theorem fetched_at (T T₀ : Table Y.sam) (zs : List (Open Y)) (p) (h : T₀ p = T p ∨ ∃ z ∈ zs, z.point = p) : fetched T T₀ zs p = T p := by
  induction zs generalizing T₀ with
  | nil => exact h.resolve_right nofun
  | cons z zs ih =>
    refine ih _ ?_
    by_cases c : p = z.point
    · subst c; exact .inl (update_self ..)
    · rcases h with h | ⟨y, hy, e⟩
      · exact .inl ((update_of_ne c ..).trans h)
      · exact .inr ⟨y, (List.mem_cons.1 hy).resolve_left fun k => c (k ▸ e.symm), e⟩
end Programs

namespace Plain
variable {O : Oracles} (p : Plain Y a O)
include p
theorem dig_eq (s : String) (h : label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/dealer" ∧ label s ≠ label "range-keys/stream" := by decide) : dig O s = dig (based Y a) s := funext fun x => by
  simp only [dig, p.g _ h.1 h.2.1 h.2.2.1 h.2.2.2]
theorem short_eq (s : String) (h : label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/dealer" ∧ label s ≠ label "range-keys/stream" := by decide) : short O s = short (based Y a) s := funext fun x => by
  simp only [short, p.g _ h.1 h.2.1 h.2.2.1 h.2.2.2]
theorem vals_eq (s : String) (h : label s ≠ label "range-keys/draw" ∧ label s ≠ label "range-keys/dealer" ∧
    label s ≠ label "range-keys/stream" := by decide) : vals O s = vals (based Y a) s := by
  funext x n m; simp only [vals, p.values _ h.1 h.2.1 h.2.2]
theorem dig_fixed (s : String) (h : label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/dealer" ∧ label s ≠ label "range-keys/stream" := by decide) (h' : label s ≠ label "range-keys/rho" := by decide) :
    dig O s = dig Y.O s := (p.dig_eq s h).trans (funext fun x => by simp only [dig, based, if_neg h'])
theorem keyDig_eq : keyDig O = keyDig (based Y a) := p.dig_eq _
theorem headerDig_eq : headerDig O = headerDig (based Y a) := by funext _ _ _; simp only [headerDig, p.dig_eq "range-keys/header"]
theorem tagKey_eq : tagKey O = tagKey (based Y a) := by funext _ _ _ _; simp only [tagKey, p.short_eq "range-keys/tagkey"]
theorem tag_eq : Spec.tag O = Spec.tag (based Y a) := by funext _ _ _ _; simp only [Spec.tag, p.short_eq "range-keys/tag"]
theorem leaf_eq : leaf O = leaf (based Y a) := by funext _ _; simp only [leaf, p.dig_eq "range-keys/leaf"]
theorem echo_eq : Links.echo O = Links.echo (based Y a) := by funext _ _; simp only [Links.echo, p.tag_eq]
theorem counts_eq : Links.Counts O = Links.Counts (based Y a) := by funext _ _ _ _; simp only [Links.Counts, p.tag_eq]
theorem hold_eq : Links.hold O = Links.hold (based Y a) := by funext _ _ _ _; unfold Links.hold; rw [p.counts_eq]
theorem sign_eq : Identity.sign O = Identity.sign (based Y a) := by funext _ _ _ _; simp only [Identity.sign, p.sign]
theorem oneTime_eq : oneTime O = oneTime (based Y a) := by funext _; simp only [oneTime, p.keygen]; rfl
theorem weights_eq : testWeights O = testWeights (based Y a) := by
  funext _ _ _ _ _; simp only [testWeights, p.dig_eq "range-keys/core", p.vals_eq "range-keys/weights"]
theorem sort_eq : sort O = sort (based Y a) := by funext _ _ _ _; unfold sort; rw [p.vals_eq "range-keys/spares"]
theorem layout_eq : layout O = layout (based Y a) := by funext _ _ _ _; simp only [layout, p.sort_eq]
theorem spot_eq : spotValues O = spotValues (based Y a) := by
  funext _ _ _ _ _; simp only [spotValues, p.sort_eq, p.vals_eq "range-keys/spot"]
theorem authentic_eq : Authentic O = Authentic (based Y a) := by
  funext _ _ _ _ _ _ _ _ _
  simp only [Authentic, Sealed, p.dig_eq "range-keys/digests", p.leaf_eq, p.keyDig_eq, p.headerDig_eq, p.verify]; rfl
theorem hello_eq : hello O = hello (based Y a) := by
  funext _ _ _ _; simp only [hello, p.short_eq "range-keys/once", p.oneTime_eq, p.keyDig_eq]
theorem join_eq : Greeted.join O = Greeted.join (based Y a) := by
  funext _ _ _ _ _ _ _ _ _
  simp only [Greeted.join, sessionId, joinDig, p.dig_eq "range-keys/session", p.dig_eq "range-keys/kem", p.dig_eq "range-keys/join",
    p.keyDig_eq, p.sign_eq, p.kemKey]; rfl
theorem admit_eq : Joined.admit O = Joined.admit (based Y a) := by
  have : JoinedBy O = JoinedBy (based Y a) := by
    funext _ _ _ _ _; simp only [JoinedBy, Group.Signed, joinDig, p.dig_eq "range-keys/join", p.keyDig_eq, p.verify]; rfl
  funext _ _ _; unfold Joined.admit; rw [this]
theorem close_eq : Joined.close O = Joined.close (based Y a) := by
  funext _ _ _ _ _ _ _; simp only [Joined.close, p.tagKey_eq, p.headerDig_eq]
theorem signerHold_eq : hold O = hold (based Y a) := by funext _ _ _; unfold hold; rw [p.hold_eq]
end Plain

/-! ## Zeros in place of honest points -/

theorem honest_iff (i : Fin Y.n) : Honest (Y := Y) (i.val + 1) ↔ i ∉ Y.C :=
  ⟨fun h c => h i c rfl, fun h j hj e => h (Fin.ext (Nat.succ_injective e) ▸ hj)⟩
theorem hide_get (h : Holdings) (i : ℕ) : (hide Y h).points[i]! =
    if Honest (Y := Y) (i + 1) then h.points[i]!.map fun _ => 0 else h.points[i]! := by
  by_cases c : i < h.points.length
  · simp [hide, c]
  · rw [getElem!_neg _ i (by simpa [hide] using c), getElem!_neg _ i c]; split <;> rfl
theorem hide_nil (h : Holdings) (i : ℕ) : (hide Y h).points[i]! = [] ↔ h.points[i]! = [] := by
  rw [hide_get]; split <;> simp
theorem dealIs_hide {g : Group} (x : DealEchoed) (d) : DealIs (F := frame Y g) { x with held := hide Y x.held } d ↔ DealIs (F := frame Y g) x d := by
  simp only [DealIs, ne_eq, hide_nil]; rfl
theorem dealIs_unique {F : Frame} {x : DealEchoed} {d d'} (h : DealIs (F := F) x d) (h' : DealIs (F := F) x d') : d = d' := by
  obtain ⟨c, cm, key, kept⟩ := d
  obtain ⟨c', cm', key', kept'⟩ := d'
  obtain rfl : c = c' := Finset.ext fun i => (h.2 i).1.trans (h'.2 i).1.symm
  congr
  · funext i
    by_cases k : i ∈ c
    · exact joinDigs_inj (((h.2 i).2.1 k).2.symm.trans ((h'.2 i).2.1 k).2)
    · exact ((h.2 i).2.2.1 k).trans ((h'.2 i).2.2.1 k).symm
  · exact funext fun i => Fin.ext ((h.2 i).2.2.2.1.trans (h'.2 i).2.2.2.1.symm)
  · exact funext fun i => funext fun n => Fin.ext (((h.2 i).2.2.2.2 n).trans ((h'.2 i).2.2.2.2 n).symm)
theorem planIs_unique {F : Frame} {y : Plan} {π π' : GamePlan F} (h : PlanIs y π) (h' : PlanIs y π') (e : π.deal = π'.deal) : π = π' := by
  obtain ⟨d, r, P, K, sum⟩ := π
  obtain ⟨d', r', P', K', sum'⟩ := π'
  have hP := h.2.2.1.symm.trans h'.2.2.1
  obtain rfl : r = r' := by simpa using congrArg List.length hP
  congr
  · exact DFunLike.ext _ _ fun i => Fin.ext (Nat.succ_injective (congrFun (List.ofFn_injective hP) i))
  · exact DFunLike.ext _ _ fun i => Fin.ext (Nat.succ_injective (congrFun (List.ofFn_injective (h.2.2.2.1.symm.trans h'.2.2.2.1)) i))
  · exact h.2.2.2.2.symm.trans h'.2.2.2.2
theorem plus_pack {u v : Vals} (h : u.length = v.length) (hv : v ≠ []) : plus (pack v) u = pack (addVals u v) := by
  have : pack v ≠ [] := fun e => by
    have := congrArg List.length e
    have := List.length_pos_of_ne_nil hv
    simp only [pack_length, packedLen, List.length_nil] at *; omega
  rw [plus, if_neg this, h, unpack_pack]; rfl
theorem opVals_length {n : ℕ} (o : Fin n → Op) : (opVals o).length = 17 * n := flatten_length _ fun _ => List.length_ofFn
theorem opVals_add {n : ℕ} (o o' : Fin n → Op) : addVals (opVals o) (opVals o') = opVals fun j => o j + o' j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [opVals, List.ofFn_succ (n := n), List.flatten_cons, addVals] at ih ⊢
    rw [List.zipWith_append (by simp only [List.length_ofFn]), ih]
    exact congrArg (· ++ _) (List.ext_getElem (by simp only [List.length_zipWith, List.length_ofFn, min_self]) fun _ _ _ => by
      simp only [List.getElem_zipWith, List.getElem_ofFn, Pi.add_apply])

end Refine.RangeKeys.Code
