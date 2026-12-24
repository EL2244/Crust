import Refine.RangeKeys.Proof.Game.Decide
/-! # Rounds 8 and 9 play the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G} {π : GamePlan F}

theorem vec5_ofFn (v : Vec 5 Fq) : vec5 (List.ofFn v) = v := by
  funext i; unfold vec5; exact ofFn_get v i
theorem fix_append {h : Bytes} (len : h.length = 64) (x : Bytes) : List.ofFn (fix 64 (h ++ x)) = h := by
  refine List.ext_getElem (by rw [List.length_ofFn, len]) fun i _ hi => ?_
  rw [List.getElem_ofFn, fix, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]; rfl
theorem place_counted (ok : π.Ok) (w : Option ℕ) (j : Fin F.G.D) : (π.place w j).1 ∈ π.deal.counted := by
  cases w with
  | none => obtain ⟨i, e⟩ := ok.2 j; show π.K j ∈ _; exact e ▸ ok.1 i
  | some v => exact ok.1 _
/-- What a party gathers for the key or for a nonce. -/
theorem gather_of (hF : F.Ok) {h : Holdings} (w : Option ℕ) {u : Fin F.G.D → Share}
    (hu : ∀ j, h.points[(π.place w j).1.val]!.length = F.sh.values F.g ∧ shareAt h.points[(π.place w j).1.val]! (π.place w j).2.val = u j ∧
      h.digests[(π.place w j).1.val]! = joinDigs (π.deal.cm (π.place w j).1)) :
    h.gather (List.ofFn fun j => ((π.place w j).1.val + 1, (π.place w j).2.val)) =
      (List.ofFn (∑ j, (u j).2), opVals fun j => (u j).1, digsAt π w) := by
  unfold Holdings.gather
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn]) fun k hk _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.map_ofFn, List.sum_ofFn, comp_def,
      Nat.add_sub_cancel, Finset.sum_apply, ← fun j => (hu j).2.1]
    rfl
  · simp only [List.flatMap_def, List.map_ofFn, comp_def, Nat.add_sub_cancel, opVals]
    refine congrArg _ (congrArg _ (funext fun j => ?_))
    have a := (π.place w j).2.isLt
    have len : (cut h.points[(π.place w j).1.val]! (1314 * (π.place w j).2.val + 17) 17).length = 17 := by
      have := hF.2.2.2.2.2.2.1
      rw [cut_length, (hu j).1, Shape.values]; omega
    refine list_ext! (by rw [len, List.length_ofFn]) fun k hk => ?_
    rw [len] at hk
    rw [cut_get _ _ _ _ hk, ofFn_get _ ⟨k, hk⟩, ← (hu j).2.1]; rfl
  · simp only [List.flatMap_def, List.map_ofFn, comp_def, Nat.add_sub_cancel, digsAt, fun j => (hu j).2.2, cut_joinDigs]; rfl
theorem gather_eq (hF : F.Ok) {x : DealEchoed} (h : EchoedIn W κ l s x π.deal) (ok : π.Ok) (w : Option ℕ) :
    x.held.gather (List.ofFn fun j => ((π.place w j).1.val + 1, (π.place w j).2.val)) =
      (List.ofFn (sumAt W κ l π w), opVals fun j => (sharesAt W κ l π w j).1, digsAt π w) :=
  gather_of hF w fun j => have is := (h.2.2.2.1.2 _).2.1 (place_counted ok w j)
    ⟨(h.2.1 _ is.1).2.1, congrArg (shareAt · _) (h.2.1 _ is.1).1, is.2⟩
/-- The key lots and the layout of the code are the places of the plan. -/
theorem plan_places (hF : F.Ok) {x : DealEchoed} (is : DealIs x π.deal) {y : Plan} (pl : PlanIs y π) :
    let Y := layout F.O F.g F.sh x.deal y.passing
    (y.makers.map fun i => (sort F.O F.g F.sh x.deal i).key) = List.ofFn (fun j => (π.place none j).2.val) ∧
    y.makers.zip (List.ofFn fun j => (π.place none j).2.val) = List.ofFn (fun j => ((π.place none j).1.val + 1, (π.place none j).2.val)) ∧
    Y.nonces = π.size ∧ ∀ v < π.size, (∀ j : Fin F.G.D, Y.place v j.val = ((π.place (some v) j).1.val + 1, (π.place (some v) j).2.val)) ∧
      (List.range (F.g.f + 1)).map (Y.place v) = List.ofFn fun j => ((π.place (some v) j).1.val + 1, (π.place (some v) j).2.val) := by
  obtain ⟨ok, -, hP, hK, -⟩ := pl
  have hD : F.G.D = F.g.f + 1 := congrArg (· + 1) hF.f
  have place : ∀ v < π.size, ∀ j : Fin F.G.D, (layout F.O F.g F.sh x.deal y.passing).place v j.val =
      ((π.place (some v) j).1.val + 1, (π.place (some v) j).2.val) := fun v hv j => by
    have lt : (v * F.G.D + j.val) / (π.r + 1) < F.G.ny := by
      have := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).1 (Nat.succ_le_of_lt (hv.trans_le (min_le_right ..)))
      refine (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2 ?_
      have := j.isLt
      rw [Nat.succ_mul] at *
      unfold _root_.RangeKeys.Setting.D at *; nlinarith
    simp only [Layout.place, layout, hP, List.length_ofFn, List.map_ofFn, ← hD]
    refine Prod.ext (ofFn_get _ (Fin.ofNat _ _)) ?_
    refine (congrArg (·[_]!) (ofFn_get _ (Fin.ofNat (π.r + 1) (v * F.G.D + j.val)))).trans ?_
    have len := (sort_facts (O := F.O) hF.1 hF.2.1 x.deal ((π.P (Fin.ofNat _ (v * F.G.D + j.val))).val + 1)).2.2.2.1
    rw [← hF.2.2.2.2.2.2.2.2.1] at len
    refine Eq.trans ?_ ((is.2 _).2.2.2.2 _).symm
    rw [List.getD_eq_getElem _ _ (len ▸ lt)]; exact getElem!_pos ..
  refine ⟨?_, ?_, ?_, fun v hv => ⟨place v hv, ?_⟩⟩
  · rw [hK, List.map_ofFn]; exact congrArg _ (funext fun j => (is.2 _).2.2.2.1.symm)
  · rw [hK]
    exact List.ext_getElem (by simp only [List.length_zip, List.length_ofFn, min_self]) fun k _ _ => by
      simp only [List.getElem_zip, List.getElem_ofFn]; rfl
  · simp only [layout, Shape.usable, _root_.RangeKeys.Plan.size, hP, List.length_ofFn, hD, hF.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1]
  · refine List.ext_getElem (by simp [hD]) fun k hk h' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact place v hv ⟨k, by simpa using h'⟩

theorem follows_openKey (hF : F.Ok) (hl : l ∉ F.G.C) {x : PlanEchoed} (h : Plays W κ l s (.planned x))
    (hO : Reads W κ O x.earlier.session.sid) {tags : Bytes} (fair : Fair W κ l s O (.planned x) (.openKey tags)) :
    Follows W κ l s O (.planned x) (.openKey tags) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, hh, e⟩ := bind_ok e
  obtain ⟨π, hπ, ech, pl, un⟩ := h
  obtain ⟨inn, got, ris, is, hd⟩ := id ech
  have ok := pl.1
  have holds : s.1.HoldsPlan κ l π := ⟨hπ, (show (s.1.proc κ l).plan = some π from hπ) ▸ quorum_of_hold hF hl inn.2 hh fair rfl⟩
  have hD : F.G.D = F.g.f + 1 := congrArg (· + 1) hF.f
  obtain ⟨lots, zip, size, place⟩ := plan_places hF is pl
  have lay : layout O F.g F.sh = layout F.O F.g F.sh := by funext _ _; simp only [layout, sort_congr hO]
  simp only [inn.1, sort_congr hO, lay] at e
  rw [lots, zip, gather_eq hF ech ok] at e
  cases e
  refine ⟨s, .refl s, ⟨π, holds, inn, pl, un.1, rfl, rfl, by dsimp only; exact vec5_ofFn (sumAt W κ l π none), ⟨size, hD.symm, by simp [size],
    fun v _ => (un.2 v).2, fun v hv => ⟨?_, (place v hv).1⟩⟩, fun v => (un.2 v).2⟩, ⟨rfl, rfl⟩, rfl, π, hπ, _, serves (s₁ := s.1) hl (by
      simp only [act, holds.1, if_pos holds, eval_map, eval_call]; rfl), ?_⟩
  · rw [range_map_get _ (size ▸ hv)]
    simp only [Holdings.nonce, (place v hv).2, gather_eq hF ech ok, NonceIn]
    exact ⟨by rw [dig, dig, hO.group], (if_neg nofun).mpr ⟨(un.2 v).2, rfl, rfl, (if_pos trivial).mpr (un.2 v).1⟩⟩
  · simp only [sharesAt_eq]; rfl

theorem follows_vouch (hF : F.Ok) (hl : l ∉ F.G.C) {x : KeyOpened} (h : Plays W κ l s (.opened x))
    (hO : Reads W κ O x.session.sid) (id : Identity) (ops rnd : Bytes) : Follows W κ l s O (.opened x) (.vouch id ops rnd) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨_, -, e⟩ := bind_ok e
  split_ifs at e
  obtain ⟨t, ht, e⟩ := bind_ok e
  obtain ⟨σ, hσ, e⟩ := bind_ok e
  cases e
  obtain ⟨π, holds, inn, pl, t0, lots, digs, share, non, kn⟩ := h
  obtain ⟨ok, dok, -, hK, sum⟩ := pl
  unfold openKey at ht
  simp only [hK, List.length_ofFn, lots, digs, sum] at ht
  split_ifs at ht with c1 c2
  let c j : Dig × Cover F.G := W.T (.g (κ, π.place none j) (opsOf ops j))
  have ek : ∀ j : Fin F.G.D, commitKey O x.session.sid (List.ofFn fun i => (π.K i).val + 1)[j.val]!
      (List.ofFn fun j => (π.place none j).2.val)[j.val]! (cut ops (51 * j.val) 51) = (List.ofFn (c j).1, (c j).2.1) := fun j => by
    have := j.isLt
    rw [ofFn_get, ofFn_get, ← opBytes_opsOf c2.1 j (by omega)]
    exact hO.key _ _ _ (dok.2 _).1
  have hc : ∀ j, (c j).1 = π.deal.cm (π.place none j).1 (π.place none j).2 := fun j => by
    have := c2.2 j j.isLt
    rw [ek, digsAt, cut_joinDigs] at this
    exact (List.ofFn_injective this).symm
  obtain rfl : t = π.sum - (∑ j, (c j).2).1 := by
    cases ht; rw [Finset.sum_range, Prod.fst_sum, Finset.sum_congr rfl fun j _ => congrArg Prod.snd (ek j)]
  set t := π.sum - (∑ j, (c j).2).1
  let p := s.1.proc κ l
  let m := F.G.str (PK.of F.g.a t) (F.g.h ++ x.session.terms.bytes)
  let s₁ : _root_.RangeKeys.State F.G := { s.1.put κ l { p with t := some t } with vouched := (l, m) :: s.1.vouched }
  have hp : s₁.proc κ l = { p with t := some t } := _root_.RangeKeys.put_same ..
  have mv : Moved κ l s (s₁, s.2) := .of_next (.key π t _ holds t0)
  have zero : (0 : Fin 128 → ℕ) = (s₁.proc κ l).load 0 := by
    funext j; rw [hp]; simp [_root_.RangeKeys.Process.load, show ∀ v, p.known v = none from kn]
  refine ⟨(s₁, s.2), mv, ⟨π, mv.le.holdsPlan holds, ok, dok, inn, ⟨t, by rw [hp]; rfl, rfl⟩, congrArg (take 64) (hO.h _), share, ?_, zero,
    fun _ => Nat.zero_le _⟩, by rw [hp]; exact ⟨rfl, rfl⟩, serves hl ?_, PK.of F.g.a t, rfl, rfl, ?_⟩
  · refine ⟨non.1, non.2.1, non.2.2.1, fun v _ => by rw [hp]; exact kn v, fun v hv => ⟨?_, (non.2.2.2.2 v hv).2⟩⟩
    have h1 := (non.2.2.2.2 v hv).1
    simp only [NonceIn, hp] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    split at h2
    · obtain ⟨_, _, -, -, k, -⟩ := h2; rw [kn] at k; cases k
    · rename_i c; rw [if_neg c]
      refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_⟩
      have h3 := h2.2.2.2
      split at h3
      · rename_i c; rw [if_pos c]; exact h3
      · rename_i c; rw [if_neg c]
        obtain ⟨r, a, b, c, d⟩ := h3
        exact ⟨r, a, b, c, fun k => mv.le.holdsRequest (d k)⟩
  · simp only [act, holds.1, if_pos (And.intro holds t0), eval_bind, eval_pads, Option.bind_some, eval_pure]
    rw [if_pos hc]
    simp only [s₁, p, holds.1]; rfl
  · have hm : m = Nilas.formatted (label "range-keys/vouch") (statement F.g (PK.of F.g.a t).encode x.session.terms) := by
      have len := hF.1.2.2.2.2.2.1
      simp only [m, hF.2.2.2.2.2.2.2.2.2.2.2, vouchString, statement]
      rw [List.drop_left' len, fix_append len]
    show O.sign id.set id.sec m _ = _
    rw [hm]
    unfold Identity.sign at hσ
    split at hσ
    · cases hσ; assumption
    · cases hσ

end Refine.RangeKeys.Bridge
