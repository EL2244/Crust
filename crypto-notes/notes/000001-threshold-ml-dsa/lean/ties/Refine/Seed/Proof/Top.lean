import Refine.Seed.Statement.Top
import Refine.Seed.Proof.Votes
import Seed.Main

/-! # The model's bounds on the code's games -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed

namespace Games
open Finset

/-! ## Values, keys and digests as words and bytes -/

theorem word_val (x : F) : (word x).val = x.val := by
  show (BitVec.ofNat 16 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]
  have := ZMod.val_lt x
  omega

theorem fv_word (x : F) : fv (word x) = x := by simp [fv, word_val]

theorem fvs_words (l : List F) : fvs (l.map word) = l := by
  rw [fvs, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x _ => fv_word x

theorem reduced_words (l : List F) : Reduced (l.map word) := fun x hx => by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [word_val]
  exact ZMod.val_lt z

/-- Words below 3329 are the words of their values. -/
theorem words_fvs {l : List U16} (h : Reduced l) : (fvs l).map word = l := by
  rw [fvs, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x hx => UScalar.eq_of_val_eq ?_
  show (word (fv x)).val = x.val
  rw [word_val, fv, ZMod.val_natCast, Nat.mod_eq_of_lt (h x hx)]

theorem byte_arr (N : Usize) (f : Fin N.val → Fin 256) (i : Fin N.val) : Rust.byte (Rust.arr N f).val[i.val]! = f i := by
  have h := congrFun (Rust.fixed_arr N f) i
  have hl : i.val < (Rust.arr N f).val.length := by simp
  rw [getElem!_pos (Rust.arr N f).val i.val hl]
  have h' : (List.map Rust.byte (Rust.arr N f).val).getD i.val 0 = f i := h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl] at h'
  exact h'

theorem key_keyArr (k : Key) : key (keyArr k) = k :=
  funext fun i => byte_arr 32#usize _ ⟨i.val, by simp⟩

theorem dig_digArr (d : Dig) : dig (digArr d) = d :=
  funext fun i => byte_arr 48#usize _ ⟨i.val, by simp⟩

theorem pairOf_flat {tl : ℕ} (y : Model.PairT tl) : pairOf tl (padList y.1 ++ List.ofFn y.2) = y := by
  obtain ⟨⟨a, b⟩, c⟩ := y
  simp only [pairOf, padList, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> funext i
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [-List.ofFn_succ])]
    exact Model.getD_ofFn a i
  · rw [List.getD_append _ _ _ _ (by simp [-List.ofFn_succ]), List.getD_append_right _ _ _ _ (by simp [-List.ofFn_succ])]
    simp [-List.ofFn_succ, List.getD_eq_getElem?_getD]
  · rw [List.getD_append_right _ _ _ _ (by simp [-List.ofFn_succ])]
    simp [-List.ofFn_succ, List.getD_eq_getElem?_getD]

theorem head_getD {tl : ℕ} (y : Model.PadT tl) (i : Fin 21) : (padList y).getD i.val 0 = y.1 i := by
  rw [padList, List.getD_append _ _ _ _ (by simp [-List.ofFn_succ])]
  exact Model.getD_ofFn y.1 i

theorem small_fits {n : ℕ} (h : n ≤ 2 ^ 31) : n ≤ Usize.max := by
  have := Rust.usize_big
  omega

/-- A game's chance grows with its event. -/
theorem play_mono {S : Type} [Fintype S] {st : setup.Setup} {α : Type} (rule) (real : Bool)
    (𝒜 : (setupOf S st).Adversary Key Key α) {E E' : α → (setupOf S st).Draws Key Key → (setupOf S st).State Key → Prop}
    (h : ∀ a ω σ, E a ω σ → E' a ω σ) : (setupOf S st).play rule real 𝒜 E ≤ (setupOf S st).play rule real 𝒜 E' := by
  unfold _root_.Seed.Setup.play
  rw [_root_.Seed.Tree.chance_eq (fun x σ => _root_.Seed.Setup.step σ rule x) {}
      (fun ω σ x => _root_.Seed.Setup.reply σ real ω x) 𝒜 E,
    _root_.Seed.Tree.chance_eq (fun x σ => _root_.Seed.Setup.step σ rule x) {}
      (fun ω σ x => _root_.Seed.Setup.reply σ real ω x) 𝒜 E']
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (_root_.Seed.Tree.prob_le_one _ _ _))
    (_root_.Seed.Tree.prob_mono _ _ fun a ω xs => h a ω _)

end Games

theorem oracles_of : OraclesOf := by
  intro S run hrun st base ω s r hr
  have hs : ∃ s, run s = dig r := ⟨s, hr⟩
  have hc : hs.choose = s := hrun (hs.choose_spec.trans hr.symm)
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro u j h κ
    have e : @hash.key (extOf S run st base ω) r u j h κ =
        .ok (keyArr (ω.key hs.choose (r32 u.val) (fv j) (fv h) (key κ))) := dif_pos hs
    rw [e, spec_ok, Games.key_keyArr, hc]
  · intro u j h κ n hn
    have hu : (r32 u.val).val = u.val := Nat.mod_eq_of_lt (by scalar_tac)
    have hp := Model.padLen_ge st.plan u.val
    have hl : (wordsOf (ω.pad hs.choose (r32 u.val) (fv j) (fv h) (key κ))).length = n.val := by
      simp only [wordsOf, padList, List.length_map, List.length_append, List.length_ofFn]
      show 21 + (padLen st.plan (r32 u.val).val - 21) + 21 = _
      rw [hu]
      omega
    have hm : (wordsOf (ω.pad hs.choose (r32 u.val) (fv j) (fv h) (key κ))).length ≤ Usize.max := by
      rw [hl]
      scalar_tac
    have e : @hash.pad (extOf S run st base ω) r u j h κ n = .ok (alloc.vec.Vec.from _ hm) :=
      (dif_pos hs).trans (dif_pos ⟨hn, hm⟩)
    rw [e, spec_ok]
    have ev := alloc.vec.Vec.from_val _ hm
    refine ⟨by show (alloc.vec.Vec.from _ hm).val.length = _; rw [ev]; exact hl, by rw [ev]; exact Games.reduced_words _, ?_⟩
    rw [ev, ← hc]
    exact (congrArg (pairOf _) (Games.fvs_words _)).trans (Games.pairOf_flat _)
  · intro view b y hb
    have hu : unpack12 (Rust.nats b.val) 21 = some (List.ofFn fun i : Fin 21 => (y i).val) := by
      have := unpack12_pack12 (List.ofFn fun i : Fin 21 => (y i).val) fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact ZMod.val_lt (y i)
      rw [List.length_ofFn] at this
      rw [hb, this]
    have e : @hash.seed (extOf S run st base ω) r view b = .ok (keyArr (ω.seed hs.choose (v64 view.val)
        fun i => (((List.ofFn fun i : Fin 21 => (y i).val).getD i.val 0 : ℕ) : F))) := by
      refine (dif_pos hs).trans ?_
      rw [hu]
    rw [e, spec_ok, Games.key_keyArr, hc]
    congr 1
    funext i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    exact ZMod.natCast_zmod_val _

/-- The code's seed of view u, on P_v(0) for the model's row v of u, is the model's. -/
theorem code_seed {S : Type} {run : S → Dig} (hrun : Function.Injective run) (st : setup.Setup) (base : varve.Ext)
    (ω : (setupOf S st).Draws Key Key) (s : S) (u : ViewN) (D : (setupOf S st).Deal) :
    codeSeed S run st base ω s u D = ω.seed s u (_root_.Seed.Setup.point ω s D ((setupOf S st).row u) 0).1 := by
  unfold codeSeed
  dsimp only
  set y := _root_.Seed.Setup.point ω s D ((setupOf S st).row u) 0 with hy
  have hl : ((padList y).map word).length = 21 + (setupOf S st).t ((setupOf S st).row u) := by
    rw [List.length_map]
    exact Model.padList_length _
  have ht : (setupOf S st).t ((setupOf S st).row u) ≤ 226 :=
    le_trans (Nat.sub_le _ _) (Model.padLen_le st.plan _)
  have hm : ((padList y).map word).length ≤ Usize.max := Games.small_fits (by omega)
  rw [dif_pos hm]
  have ev := Slice.from_val _ hm
  have hs := @seeds (extOf S run st base ω) st (digArr (run s)) ⟨BitVec.ofNat 64 u.val⟩ (Slice.from _ hm) S run ω s
    (oracles_of S run hrun st base ω s _ (Games.dig_digArr _).symm)
    (by show 21 ≤ (Slice.from _ hm).val.length; rw [ev]; omega) (by rw [ev]; exact Games.reduced_words _)
  obtain ⟨o, ho, hk⟩ := spec_imp_exists hs
  have ex : ∃ o, @table.seed (extOf S run st base ω) (digArr (run s)) ⟨BitVec.ofNat 64 u.val⟩ (Slice.from _ hm) = .ok o :=
    ⟨o, ho⟩
  rw [dif_pos ex]
  have eo : ex.choose = o := by
    have := ex.choose_spec.symm.trans ho
    exact (spec_ok (p := fun x => ex.choose = x) o).1 (this ▸ (spec_ok _).2 rfl)
  rw [eo, hk, ev]
  congr 1
  · apply Fin.ext
    show (BitVec.ofNat 64 u.val).toNat % 2 ^ 64 = u.val
    rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
  · funext i
    have hi : i.val < ((padList y).map word).length := by have : i.val < 21 := i.isLt; omega
    rw [getElem!_pos _ i.val hi, List.getElem_map, Games.fv_word, ← Games.head_getD y i,
      List.getD_eq_getElem _ _ (by rwa [List.length_map] at hi)]

theorem seed_is : SeedIs := by
  intro S _ run hrun st base _
  refine ⟨code_seed hrun st base, fun rule real α 𝒜 E => ?_⟩
  have : ∀ σ ω x, replyCode S run st base σ real ω x = _root_.Seed.Setup.reply σ real ω x := by
    intro σ ω x
    cases x with
    | testSeed s u =>
      simp only [replyCode, _root_.Seed.Setup.reply, code_seed hrun]
      congr 1
      funext D
      congr
    | _ => rfl
  unfold playCode _root_.Seed.Setup.play
  simp only [this]

namespace Games
variable {S : Type} {st : setup.Setup} {hd : table.Head} {ω : (setupOf S st).Draws Key Key} {s : S}
  {D : (setupOf S st).Deal} {X : (setupOf S st).Fix Key} {v : RowN}

/-- A field that the model reads passes. -/
theorem passes_of {j : U16} {b : List U8} (h : (readField st hd ω s D X v j b).isSome) :
    ∃ J, decodeField st hd j b = some J ∧ _root_.Seed.Setup.Passes ω s D X v (pt j) J.1 J.2 := by
  obtain ⟨y, h⟩ := Option.isSome_iff_exists.1 h
  unfold readField at h
  obtain ⟨J, hJ, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with c
  exact ⟨J, hJ, c⟩

/-- A party of the head sits at a point of the committee. -/
theorem in_committee (hh : HeadOk st hd) {j : U16} (h : j ∈ hd.dealers.val ∨ j ∈ hd.missing.val) :
    pt j ∈ (setupOf S st).committee s := by
  obtain ⟨-, h1, h2, -⟩ := hh
  have : 1 ≤ j.val ∧ j.val ≤ st.n.val := h.elim (h1 j) fun hx => by
    have : j.val ∈ Rust.nats hd.missing.val := List.mem_map_of_mem hx
    rw [h2, List.mem_filter, List.mem_range'_1] at this
    omega
  exact Finset.mem_image.2 ⟨j.val - 1, Finset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel this.1]; rfl⟩

/-- Fields that open a value in the model are those of T parties of the committee, each passes, and the value is the
model's opened value. -/
theorem opened_of (hs : SetupOk st) (hh : HeadOk st hd) {voters : List U16} {fields : List (List U8)} {l : List F}
    (h : openFields st hd ω s D X v voters fields = some l) (A : F → F → Key → Prop)
    (hA : ∀ k < voters.length, ∀ J ∈ decodeField st hd voters[k]! fields[k]!, ∀ h ∈ J.1, A (pt voters[k]!) h (J.2 h)) :
    ∃ signers J ks, signers ⊆ (setupOf S st).committee s ∧ signers.card = (setupOf S st).T s ∧
      (∀ j ∈ signers, _root_.Seed.Setup.Passes ω s D X v j (J j) (ks j) ∧ ∀ h ∈ J j, A j h (ks j h)) ∧
      l = padList (_root_.Seed.Setup.opened ω s D X v signers J ks) := by
  unfold openFields at h
  split_ifs at h with c
  obtain ⟨lv, lf, rise, pass⟩ := c
  obtain ⟨sd, sm, -⟩ := Model.small hs hh
  have mem : ∀ k (hk : k < voters.length), voters[k] ∈ hd.dealers.val ∨ voters[k] ∈ hd.missing.val := fun k hk => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (pass k hk)
    have := (Model.readField_some hy).1
    rwa [getElem!_pos voters k hk] at this
  have hv : ∀ x ∈ voters, x.val < 3329 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact (mem k hk).elim (sd _) (sm _)
  have nd : (voters.map pt).Nodup := List.Nodup.map_on
    (fun x hx y hy e => UScalar.eq_of_val_eq (Model.cast_inj (hv x hx) (hv y hy) e))
    (rise.imp fun h e => by rw [e] at h; exact lt_irrefl _ h)
  have at' : ∀ j ∈ pts voters, ∃ k, ∃ hk : k < voters.length, j = pt voters[k] := fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, rfl⟩
  refine ⟨pts voters, _, _, fun j hj => ?_, ?_, fun j hj => ?_, (Option.some.inj h).symm⟩
  · obtain ⟨k, hk, rfl⟩ := at' j hj
    exact in_committee hh (mem k hk)
  · rw [pts, List.toFinset_card_of_nodup nd, List.length_map, lv]
    rfl
  · obtain ⟨k, kv, rfl⟩ := at' j hj
    have kf : k < fields.length := by omega
    obtain ⟨J, hJ, hp⟩ := passes_of (pass k kv)
    have ha := hA k kv J hJ
    rw [getElem!_pos voters k kv] at hJ hp ha
    rw [getElem!_pos fields k kf] at hJ
    have fi : voters.findIdx (fun x => decide (pt x = pt voters[k])) = k := by
      refine (List.findIdx_eq kv).2 ⟨decide_eq_true rfl, fun i hi => decide_eq_false fun e => ?_⟩
      have := List.pairwise_iff_getElem.1 rise i k (by omega) kv hi
      have := Model.cast_inj (hv _ (List.getElem_mem _)) (hv _ (List.getElem_mem _)) e
      omega
    simp only [fi, List.getD_eq_getElem _ _ kv, List.getD_eq_getElem _ _ kf, hJ, Option.getD_some]
    exact ⟨hp, ha⟩

/-- The model's row of a view that the plan sends to a row is that row. -/
theorem row_of {rw : table.Row} {view : U64} (h : rowOfView st.plan view.val = some rw.u.val) :
    (setupOf S st).row (v64 view.val) = rowN rw := by
  apply Fin.ext
  show (rowOfView st.plan (view.val % 2 ^ 64)).getD 0 % 2 ^ 32 = rw.u.val % 2 ^ 32
  rw [Nat.mod_eq_of_lt (a := view.val) (by scalar_tac), h, Option.getD_some]

theorem of_ok {α : Type} {x : Result α} {a : α} {P : α → Prop} (h : x ⦃ P ⦄) (e : x = .ok a) : P a :=
  (spec_ok a).1 (e ▸ h)

end Games

theorem code_other_is : CodeOtherIs := by
  rintro S run hrun st base σ ω hs ⟨s, hso, D, hD, X, hX, hd, rw, view, voters, fields, y, hrn, hh, hr, asked, ev⟩
  have ho := oracles_of S run hrun st base ω s hd.run hrn.symm
  have main : ∀ l, openFields st hd ω s D X (rowN rw) voters.val (fields.val.map (·.val)) = some l →
      l ≠ padList (_root_.Seed.Setup.point ω s D (rowN rw) 0) → _root_.Seed.Setup.OtherValue σ ω := fun l hl ne => by
    have lens : voters.val.length = fields.val.length := by
      have := hl
      unfold openFields at this
      split_ifs at this with c
      have := c.2.1
      rw [List.length_map] at this
      exact c.1.trans this.symm
    obtain ⟨signers, J, ks, h1, h2, h3, h4⟩ := Games.opened_of hs hh.1 hl
      (fun j h k => (s, rowN rw, j, h, k) ∈ σ.asked) fun k hk J hJ => asked k hk J (by
        have kf : k < fields.val.length := lens ▸ hk
        rwa [getElem!_pos (fields.val.map (·.val)) k (by rwa [List.length_map]), List.getElem_map,
          ← getElem!_pos fields.val k kf] at hJ)
    exact ⟨s, hso, D, hD, X, hX, rowN rw, signers, J, ks, h1, h2, h3, fun e => ne (by rw [h4, e])⟩
  letI := extOf S run st base ω
  have bound {y} (e : table.Row.open rw st hd view voters fields = .ok (some y)) : OfHead st hd rw := bound_of rfl e
  rcases ev with ⟨e, ne⟩ | ⟨o, e, ne⟩
  · obtain ⟨h1, h2⟩ := Games.of_ok
      (@opens (extOf S run st base ω) st hd rw view voters fields S run ω s D X hs ho hh hr (bound e)) e
    rw [Option.map_some] at h2
    split_ifs at h2 with c
    refine main _ h2.symm fun q => ne ?_
    rw [← Games.words_fvs (h1 y rfl), q]
    exact congrArg (fun v => (padList (_root_.Seed.Setup.point ω s D v 0)).map word) (Games.row_of c).symm
  · have hb : OfHead st hd rw := by
      obtain ⟨_ | y, q, e⟩ := ok_of_bind e
      · simp at e
      · exact bound q
    have h2 := (Games.of_ok
      (@open_seeds (extOf S run st base ω) st hd rw view voters fields S run ω s D X hs ho hh hr hb) e).2
    rw [Option.map_some] at h2
    split_ifs at h2 with c
    obtain ⟨l, hl, h2⟩ := Option.map_eq_some_iff.1 h2.symm
    replace h2 := (Prod.mk.inj h2).1
    refine main l hl fun q => ne ?_
    rw [code_seed hrun, ← h2, q]
    congr 1
    funext i
    exact (Games.head_getD _ i).trans
      (congrArg (fun v => (_root_.Seed.Setup.point ω s D v 0).1 i) (Games.row_of c).symm)

theorem code_unique : CodeUnique := by
  intro S _ run hrun st base N ε hs hok rule real 𝒜 n hn
  rw [(seed_is S run hrun st base hs).2]
  exact (Games.play_mono rule real 𝒜 fun _ ω σ h => code_other_is S run hrun st base σ ω hs h).trans
    ((_root_.Seed.game_claim (setupOf S st) N ε hok).1 rule real 𝒜 n
      (by convert hn using 1; funext x; cases x <;> rfl))

theorem code_hidden : CodeHidden := by
  intro S _ run hrun st base N ε hs hok 𝒜 n m hn hm
  rw [(seed_is S run hrun st base hs).2, (seed_is S run hrun st base hs).2]
  exact (_root_.Seed.game_claim (setupOf S st) N ε hok).2.1 𝒜 n m
    (by convert hn using 1; funext x; cases x <;> rfl) (by convert hm using 1; funext x; cases x <;> rfl)

theorem bounds_small : BoundsSmall := by
  intro n N hN
  have hc : ((Fintype.card RowN : ℕ) : ℝ) = 2 ^ 32 := by rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  generalize Fintype.card RowN = c at hc ⊢
  have h1 : (N : ℝ) ^ 2 ≤ 2 ^ 14 := by exact_mod_cast (Nat.pow_le_pow_left hN 2).trans (by norm_num)
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : ((n + 1 * c * N ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ 46 := by
    push_cast
    rw [hc]
    linarith
  have h3 : (2 : ℝ) ^ 46 * (1 / 3329 ^ 21) ≤ 1 / 2 ^ 150 := by norm_num
  calc _ ≤ ((n : ℝ) + 1) * 2 ^ 46 * (1 / 3329 ^ 21) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((n : ℝ) + 1) * (2 ^ 46 * (1 / 3329 ^ 21)) := mul_assoc _ _ _
    _ ≤ ((n : ℝ) + 1) * (1 / 2 ^ 150) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := mul_one_div _ _

theorem ok_at : OkAt := by
  intro S st hs
  obtain ⟨h4, hn, hf, ht, -⟩ := hs
  refine ⟨by positivity, fun s => ⟨fun h => ?_, ?_, ?_⟩, fun v d y hd => ?_⟩
  · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
    rw [Finset.mem_range] at hi
    have := Model.cast_inj (a := i + 1) (b := 0) (by omega) (by omega) (by rw [e, Nat.cast_zero])
    omega
  · exact Finset.card_image_le.trans (Finset.card_range _).le
  · show st.f.val < st.t.val
    omega
  · have hp := Model.padLen_le st.plan v.val
    have hj : join (padLen st.plan v.val - 21) d ≠ 0 := fun e => hd (Prod.ext
      (funext fun i => (Fin.append_left d.1 d.2 i).symm.trans (congrFun e (Fin.castAdd _ i)))
      (funext fun i => (Fin.append_right d.1 d.2 i).symm.trans (congrFun e (Fin.natAdd _ i))))
    have := _root_.Seed.hankel_universal (F := F) 21 246 (21 + (padLen st.plan v.val - 21)) (by omega) _ y hj
    rw [ZMod.card] at this
    exact le_of_eq (by exact_mod_cast this)

theorem hidden_small : HiddenSmall := by
  intro n m N hN
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  have h1 : (N : ℝ) ^ 2 ≤ 2 ^ 14 := by exact_mod_cast (Nat.pow_le_pow_left hN 2).trans (by norm_num)
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : ((n + 1 * N ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ 14 := by
    push_cast
    linarith
  have h3 : (2 : ℝ) ^ 14 / ((256 ^ 32 : ℕ) : ℝ) ≤ 1 / 2 ^ 200 := by norm_num
  have h4 : (1 : ℝ) / ((3329 : ℕ) : ℝ) ^ 21 ≤ 1 / 2 ^ 200 := by norm_num
  calc _ ≤ ((n : ℝ) + 1) * 2 ^ 14 / ((256 ^ 32 : ℕ) : ℝ) + m * (1 / ((3329 : ℕ) : ℝ) ^ 21) := by
        rw [mul_one_div]
        exact add_le_add (div_le_div_of_nonneg_right h2 (by positivity)) le_rfl
    _ ≤ ((n : ℝ) + 1) * (1 / 2 ^ 200) + m * (1 / 2 ^ 200) := by
        rw [mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (mul_le_mul_of_nonneg_left h4 hm)
    _ = _ := by ring

namespace Games
open Finset

/-! ## A head and rows that hold the model's table -/

/-- The parties of 1 to n whose points lie in A, rising. -/
def listOf (n : ℕ) (A : Finset F) : List U16 :=
  ((List.range' 1 n).filter fun j : ℕ => decide ((j : F) ∈ A)).map fun j : ℕ => word (j : F)

theorem pt_val {x : U16} (h : x.val < 3329) : (pt x).val = x.val := by
  rw [pt, fv, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem nats_listOf {n : ℕ} (hn : n ≤ 128) (A : Finset F) :
    Rust.nats (listOf n A) = (List.range' 1 n).filter fun j : ℕ => decide ((j : F) ∈ A) := by
  rw [Rust.nats, listOf, List.map_map]
  conv_rhs => rw [← List.map_id (List.filter _ _)]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range'_1.1 (List.mem_filter.1 hj).1
  show (word (j : F)).val = j
  rw [word_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem listOf_rises {n : ℕ} (hn : n ≤ 128) (A : Finset F) : (listOf n A).Pairwise (·.val < ·.val) := by
  have : (Rust.nats (listOf n A)).Pairwise (· < ·) := by
    rw [nats_listOf hn]
    exact (List.pairwise_lt_range' ..).filter _
  exact List.pairwise_map.1 this

theorem listOf_range {n : ℕ} (hn : n ≤ 128) (A : Finset F) : ∀ j ∈ listOf n A, 1 ≤ j.val ∧ j.val ≤ n := fun j hj => by
  have : j.val ∈ Rust.nats (listOf n A) := List.mem_map_of_mem hj
  rw [nats_listOf hn, List.mem_filter, List.mem_range'_1] at this
  omega

theorem listOf_length (n : ℕ) (A : Finset F) : (listOf n A).length ≤ n := by
  rw [listOf, List.length_map]
  exact (List.length_filter_le ..).trans (List.length_range' ..).le

theorem pts_listOf {n : ℕ} {A : Finset F} (hA : A ⊆ (range n).image fun i => ((i + 1 : ℕ) : F)) :
    pts (listOf n A) = A := by
  ext x
  simp only [pts, listOf, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨_, ⟨j, ⟨-, hj⟩, rfl⟩, rfl⟩
    rwa [pt, fv_word]
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hA hx)
    rw [mem_range] at hi
    exact ⟨_, ⟨i + 1, ⟨by omega, hx⟩, rfl⟩, fv_word _⟩

theorem card_pts {l : List U16} (rise : l.Pairwise (·.val < ·.val)) (hv : ∀ x ∈ l, x.val < 3329) :
    #(pts l) = l.length := by
  rw [pts, List.toFinset_card_of_nodup (List.Nodup.map_on (f := pt)
    (fun x hx y hy e => UScalar.eq_of_val_eq (Model.cast_inj (hv x hx) (hv y hy) e))
    (rise.imp fun h e => by rw [e] at h; exact lt_irrefl _ h)), List.length_map]

/-- The t lowest points of a rising list are its first t. -/
theorem low_take {l : List U16} (rise : l.Pairwise (·.val < ·.val)) (hv : ∀ x ∈ l, x.val < 3329) {B : Finset F} {t : ℕ}
    (hB : B ⊆ pts l) (low : ∀ j ∈ B, ∀ i ∈ pts l \ B, j.val < i.val) (hc : #B = t) : B = pts (l.take t) := by
  have card : ∀ k, #(pts (l.take k)) = min k l.length := fun k => by
    rw [card_pts (rise.sublist (List.take_sublist ..)) fun x hx => hv x (List.mem_of_mem_take hx), List.length_take]
  refine eq_of_subset_of_card_le (fun j hj => ?_) (by rw [card, hc]; exact min_le_left ..)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hB hj))
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases c : k < t
  · exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩))
  have sub : pts (l.take (k + 1)) ⊆ B := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hz
    by_contra out
    have lt := low _ hj _ (mem_sdiff.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem (List.getElem_mem _)), out⟩)
    rw [pt_val (hv _ (List.getElem_mem _)), pt_val (hv _ (List.getElem_mem _))] at lt
    rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with h | rfl
    · have := List.pairwise_iff_getElem.1 rise i k (by omega) hk h
      omega
    · exact lt_irrefl _ lt
  have := card_le_card sub
  rw [card] at this
  omega

theorem through_node {M : Type} [AddCommGroup M] [Module F M] {J : Finset F} (y : F → M) {x : F} (hx : x ∈ J) :
    _root_.Seed.through J y x = y x := by
  unfold _root_.Seed.through
  have mem : ∀ i l, l ∈ @erase F (fun a b => Classical.propDecidable (a = b)) J i ↔ l ≠ i ∧ l ∈ J := fun i l =>
    @mem_erase F (fun a b => Classical.propDecidable (a = b)) l i J
  rw [sum_eq_single_of_mem x hx fun i _ ne => by
    rw [prod_eq_zero ((mem i x).2 ⟨ne.symm, hx⟩) (by rw [sub_self, zero_div]), zero_smul],
    prod_eq_one fun l hl => div_self (sub_ne_zero.2 ((mem x l).1 hl).1.symm), one_smul]

theorem chunks_length {w : ℕ} {g : ℕ → List F} (hg : ∀ k, (g k).length = w) (c : ℕ) :
    ((List.range c).flatMap g).length = w * c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hg, Nat.mul_succ]

/-- Piece k of pieces of one width, laid side by side. -/
theorem chunk {w : ℕ} {g : ℕ → List F} (hg : ∀ k, (g k).length = w) {c k : ℕ} (hk : k < c) (Q : List F) :
    (((List.range c).flatMap g ++ Q).drop (w * k)).take w = g k := by
  induction c generalizing Q with
  | zero => omega
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact ih h _
    · rw [List.drop_left' (chunks_length hg k), List.take_left' (hg k)]

theorem getD_slice (l : List F) (a : ℕ) {w i : ℕ} (hi : i < w) : ((l.drop a).take w).getD i 0 = l.getD (a + i) 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

variable {S : Type} {st : setup.Setup} {hd : table.Head} {ω : (setupOf S st).Draws Key Key} {s : S}
  {D : (setupOf S st).Deal} {X : (setupOf S st).Fix Key}

/-- For a head that names the dealing, each row of the plan can hold the model's entries. -/
theorem row_exists (hh : HeadIs st hd ω s D X) (hdl : hd.dealers.length ≤ 128)
    (hml : hd.missing.length ≤ 128) (hhl : hd.helpers.length ≤ 128) (u : Usize) (h1 : 1 ≤ u.val)
    (h2 : u.val ≤ rowsOf st.plan) : ∃ rw : table.Row, rw.u = u ∧ RowHolds st hd rw ω s D X := by
  obtain ⟨m, hm⟩ : ∃ m, m = padLen st.plan (r32 u.val).val := ⟨_, rfl⟩
  have ge : 21 ≤ m := hm ▸ Model.padLen_ge st.plan _
  have le : m ≤ 226 := hm ▸ Model.padLen_le st.plan _
  have tl : (setupOf S st).t (r32 u.val) = m - 21 := by rw [hm]; rfl
  let e : U16 → F → (setupOf S st).Pair (r32 u.val) := fun j h => _root_.Seed.Setup.entry ω s D X (r32 u.val) (pt j) h
  let a : ℕ → List F := fun k => List.ofFn (e hd.dealers.val[k]! 0).2
  let b : ℕ → List F := fun k => padList (e hd.dealers.val[st.t.val + k]! 0).1
  let c : ℕ → List F := fun k =>
    Model.flat (e hd.missing.val[k / hd.helpers.length]! (pt hd.helpers.val[k % hd.helpers.length]!))
  have la : ∀ k, (a k).length = 21 := fun k => List.length_ofFn
  have lb : ∀ k, (b k).length = m := fun k => (Model.padList_length _).trans (by omega)
  have lc : ∀ k, (c k).length = m + 21 := fun k => by
    have := Model.padList_length (e hd.missing.val[k / hd.helpers.length]! (pt hd.helpers.val[k % hd.helpers.length]!)).1
    show (padList _ ++ List.ofFn _).length = _
    rw [List.length_append, this, List.length_ofFn]
    omega
  obtain ⟨A, hA⟩ : ∃ A, A = (List.range hd.dealers.length).flatMap a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (List.range (hd.dealers.length - st.t.val)).flatMap b := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (List.range (hd.missing.length * hd.helpers.length)).flatMap c := ⟨_, rfl⟩
  have lA : A.length = 21 * hd.dealers.length := hA ▸ chunks_length la _
  have lB : B.length = m * (hd.dealers.length - st.t.val) := hB ▸ chunks_length lb _
  have lC : C.length = (m + 21) * (hd.missing.length * hd.helpers.length) := hC ▸ chunks_length lc _
  have len : ((A ++ (B ++ C)).map word).length = 21 * hd.dealers.length + m * (hd.dealers.length - st.t.val) +
      (m + 21) * hd.missing.length * hd.helpers.length := by
    rw [List.length_map, List.length_append, List.length_append, lA, lB, lC, Nat.mul_assoc, Nat.add_assoc]
  have fits : ((A ++ (B ++ C)).map word).length ≤ Usize.max := small_fits (by
    have b1 : m * (hd.dealers.length - st.t.val) ≤ 226 * 128 := Nat.mul_le_mul le (by omega)
    have b2 : (m + 21) * hd.missing.length * hd.helpers.length ≤ 247 * 128 * 128 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hml) hhl
    omega)
  have ev := alloc.vec.Vec.from_val _ fits
  refine ⟨⟨u, alloc.vec.Vec.from _ fits, hd.sid⟩, rfl, ?_⟩
  unfold RowHolds
  simp only [rowN, ev, fvs_words, ← hm]
  refine ⟨h1, h2, by show (alloc.vec.Vec.from _ fits).val.length = _; rw [ev, len], reduced_words _,
    fun k hk => ⟨?_, ?_⟩, fun k hk i hi => ?_⟩
  · funext i
    rw [← getD_slice _ _ (show i.val < 21 from i.isLt), hA, chunk la hk]
    exact Model.getD_ofFn _ i
  · split_ifs with ct
    · have kl : k < hd.dealers.val.length := hk
      have base : pt hd.dealers.val[k]! ∈ D.base := by
        rw [hh.2.2.1, getElem!_pos _ k kl]
        exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩))
      have zero : (e hd.dealers.val[k]! 0).1 = 0 := by
        simp only [e, _root_.Seed.Setup.entry, _root_.Seed.Setup.point, _root_.Seed.Setup.column, if_true,
          through_node _ base, sub_self]
      show padList (e hd.dealers.val[k]! 0).1 = _
      rw [zero]
      refine List.eq_replicate_iff.2 ⟨(Model.padList_length _).trans (by omega), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h | h <;> obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h <;> rfl
    · rw [← lA, List.drop_length_add_append, hB, chunk lb (by omega)]
      show padList (e hd.dealers.val[k]! 0).1 = padList (e hd.dealers.val[st.t.val + (k - st.t.val)]! 0).1
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt ct)]
  · have lt : k * hd.helpers.length + i < hd.missing.length * hd.helpers.length :=
      lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk)
    rw [← lA, ← lB, Nat.add_assoc, List.drop_length_add_append, List.drop_length_add_append, hC,
      ← List.append_nil (List.flatMap c _), chunk lc lt]
    have d1 : (k * hd.helpers.length + i) / hd.helpers.length = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
    have d2 : (k * hd.helpers.length + i) % hd.helpers.length = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [c, d1, d2]
    exact (pairOf_flat _).symm

end Games

theorem tables_exist : TablesExist := by
  intro S run st ω s D X hs hD ht hb low hc hX hl
  have hn := hs.2.1
  have small : ∀ A, ∀ x ∈ Games.listOf st.n.val A, x.val < 3329 := fun A x hx => by
    have := (Games.listOf_range hn A x hx).2
    omega
  have fit : ∀ A, (Games.listOf st.n.val A).length ≤ Usize.max := fun A =>
    Games.small_fits (by have := Games.listOf_length st.n.val A; omega)
  obtain ⟨H, hH⟩ : ∃ H, H = if Games.listOf st.n.val D.dealersᶜ = [] then (∅ : Finset F) else X.listed := ⟨_, rfl⟩
  have hHc : H ⊆ (setupOf S st).committee s := by
    rw [hH]
    split_ifs
    exacts [Finset.empty_subset _, hX]
  have fc : ((List.ofFn (_root_.Seed.Setup.coin ω s D 0)).map word).length = 246 := by
    rw [List.length_map, List.length_ofFn]
    rfl
  have fc' : ((List.ofFn (_root_.Seed.Setup.coin ω s D 0)).map word).length ≤ Usize.max := Games.small_fits (by omega)
  let hd : table.Head := ⟨st.sid, digArr (run s), .from _ (fit D.dealers), .from _ (fit D.dealersᶜ),
    .from _ (fit H), .from _ fc', digArr (run s)⟩
  have e1 : hd.dealers.val = Games.listOf st.n.val D.dealers := alloc.vec.Vec.from_val _ _
  have e2 : hd.missing.val = Games.listOf st.n.val D.dealersᶜ := alloc.vec.Vec.from_val _ _
  have e3 : hd.helpers.val = Games.listOf st.n.val H := alloc.vec.Vec.from_val _ _
  have e4 : hd.coin.val = (List.ofFn (_root_.Seed.Setup.coin ω s D 0)).map word := alloc.vec.Vec.from_val _ _
  have pd := Games.pts_listOf hD
  have ph := Games.pts_listOf hHc
  have cd := Games.card_pts (Games.listOf_rises hn D.dealers) (small _)
  have ch := Games.card_pts (Games.listOf_rises hn H) (small _)
  rw [pd] at cd
  rw [ph] at ch
  have hh : HeadIs st hd ω s D X := by
    refine ⟨⟨e1 ▸ Games.listOf_rises hn _, e1 ▸ Games.listOf_range hn _, ?_, e3 ▸ Games.listOf_rises hn _,
      e3 ▸ Games.listOf_range hn _, ?_, ?_, ?_, e4 ▸ Games.reduced_words _⟩, e1 ▸ pd.symm, ?_, fun ne => ?_, fun i => ?_⟩
    · rw [e1, e2, Games.nats_listOf hn, Games.nats_listOf hn]
      refine List.filter_congr fun j hj => ?_
      simp only [Finset.mem_compl, List.mem_filter, hj, true_and, decide_eq_true_eq]
    · show _ ≤ hd.dealers.val.length
      rw [e1, ← cd]
      exact ht
    · show hd.helpers.val.length = if hd.missing.val.length = 0 then 0 else _
      rw [e2, e3, ← ch, hH]
      simp only [List.length_eq_zero_iff]
      split_ifs
      exacts [rfl, hl]
    · show hd.coin.val.length = _
      rw [e4, fc]
    · rw [e1]
      exact Games.low_take (Games.listOf_rises hn _) (small _) (pd.symm ▸ hb) (pd.symm ▸ low) hc
    · rw [e3, ph, hH, if_neg (e2 ▸ ne)]
    · have hi : i.val < ((List.ofFn (_root_.Seed.Setup.coin ω s D 0)).map word).length := by
        rw [fc]
        exact i.isLt
      rw [e4, getElem!_pos _ i.val hi, List.getElem_map, Games.fv_word, List.getElem_ofFn]
      rfl
  refine ⟨hd, ⟨rfl, Games.dig_digArr _⟩, hh, fun u d h1 h2 => ?_⟩
  have len : ∀ A, (Games.listOf st.n.val A).length ≤ 128 := fun A => (Games.listOf_length _ A).trans hn
  have hu : u ≤ Usize.max := Games.small_fits (by
    obtain ⟨-, -, -, -, -, b1, b2, -⟩ := hs
    unfold rowsOf at h2
    omega)
  obtain ⟨x, rfl⟩ : ∃ x : Usize, x.val = u := ⟨Usize.ofNatCore u (by scalar_tac), by simp⟩
  obtain ⟨rw, e, hr⟩ := Games.row_exists hh (by show hd.dealers.val.length ≤ _; rw [e1]; exact len _)
    (by show hd.missing.val.length ≤ _; rw [e2]; exact len _) (by show hd.helpers.val.length ≤ _; rw [e3]; exact len _)
    x h1 h2
  exact ⟨{ rw with head := d }, ⟨e ▸ rfl, rfl⟩, hr⟩

end Refine.Seed.Proof
