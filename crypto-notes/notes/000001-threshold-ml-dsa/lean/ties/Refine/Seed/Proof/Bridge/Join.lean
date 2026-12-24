import Refine.Seed.Proof.Bridge.Games

/-! # The true table as a table of Seed.Setup -/

namespace Refine.Seed.Bridge.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Refine.Seed.Bridge Classical

namespace Join

open Finset Refine.Seed.Proof Refine.Seed.Session.Proof Rust
open Refine.Seed.Proof.Model (PairT flat)
open _root_.Seed (through hankel)
open _root_.Seed.Session (Frame Kinds Pairs tag dom at')
open _root_.Seed.Session.Real (Draws State Record value trueTable family truth column)
attribute [local irreducible] rising

/-! ## Pairs whose tails have one length under two names -/

/-- A pair with a tail of a values, read as one with a tail of b values. -/
def recast (a b : ℕ) : PairT a →ₗ[F] PairT b where
  toFun y := ((y.1.1, fun i => if h : i.val < a then y.1.2 ⟨i.val, h⟩ else 0), y.2)
  map_add' x y := Prod.ext (Prod.ext rfl (funext fun i => by
    by_cases h : i.val < a
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dif_pos h]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dif_neg h, add_zero])) rfl
  map_smul' c x := Prod.ext (Prod.ext rfl (funext fun i => by
    by_cases h : i.val < a
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dif_pos h, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dif_neg h, smul_zero])) rfl

theorem recast_self (a : ℕ) (y : PairT a) : recast a a y = y :=
  Prod.ext (Prod.ext rfl (funext fun i => dif_pos i.isLt)) rfl

theorem pad_recast {a b : ℕ} (h : a = b) (y : PairT a) : padList (recast a b y).1 = padList y.1 := by
  subst h; rw [recast_self]

theorem mac_recast {a b : ℕ} (h : a = b) (g : Fin 246 → F) (y : PairT a) :
    hankel 21 g (join b (recast a b y).1) = hankel 21 g (join a y.1) := by
  subst h; rw [recast_self]

theorem pairOf_recast {a b : ℕ} (h : a = b) (y : PairT a) : pairOf b (flat y) = recast a b y := by
  subst h; rw [recast_self]; exact Games.pairOf_flat y

theorem map_through {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] (L : M →ₗ[F] N)
    (J : Finset F) (y : F → M) (x : F) : L (through J y x) = through J (fun i => L (y i)) x := by
  simp only [through, map_sum, map_smul]

theorem through_congr {M : Type} [AddCommGroup M] [Module F M] {J : Finset F} {y y' : F → M} (h : ∀ i ∈ J, y i = y' i)
    (x : F) : through J y x = through J y' x := sum_congr rfl fun i hi => by rw [h i hi]

variable {st : setup.Setup}

/-- A pair of the machine's row v as one of the row u of Seed.Setup. -/
def up (v : Session.Rows st) (u : RowN) : (model st).Pair v →ₗ[F] (setupOf Unit st).Pair u := recast _ _

theorem lift_at (y : Pairs (model st)) (u : RowN) (v : Session.Rows st) (h : (Fin.ofNat _ (u.val - 1) : Session.Rows st) = v) :
    liftPairs y u = up v u (y v) := by
  subst h; rfl

/-- All that a party deals, over the rows of Seed.Setup. -/
def liftRow (st : setup.Setup) : (model st).Row →ₗ[F] (setupOf Unit st).Row where
  toFun y := (liftPairs y.1, y.2)
  map_add' x y := Prod.ext (funext fun u => (up _ u).map_add (x.1 (.ofNat _ (u.val - 1))) (y.1 (.ofNat _ (u.val - 1)))) rfl
  map_smul' c x := Prod.ext (funext fun u => (up _ u).map_smul c (x.1 (.ofNat _ (u.val - 1)))) rfl

theorem row_val (hs : SetupOk st) (v : Session.Rows st) : (r32 (v.val + 1)).val = v.val + 1 := by
  have := row_lt hs.2.2.2.2 v
  have := rows_le hs.2.2.2.2
  exact Nat.mod_eq_of_lt (by omega)

theorem row_back (hs : SetupOk st) (v : Session.Rows st) :
    (Fin.ofNat _ ((r32 (v.val + 1)).val - 1) : Session.Rows st) = v := by
  rw [row_val hs]; exact rowAt_self v

theorem tail_eq (hs : SetupOk st) (v : Session.Rows st) : (model st).t v = (setupOf Unit st).t (r32 (v.val + 1)) := by
  show _ = padLen st.plan (r32 (v.val + 1)).val - 21
  rw [row_val hs]; rfl

/-! ## The dealing of the true families -/

variable {Pr G Col : Type} {A : Kinds} {k : ℕ} {w : Frame (model st) Pr A Key G Col k} (z : Draws w Dig Key)
  (σ : State w Dig) (r : w.τ.Run) (D : Record w Dig) (ω : (setupOf Unit st).Draws Key Key)

theorem dealt_eq {i : F} (hi : i ∈ dom (p := model st) () D.1) (x : F) :
    _root_.Seed.Setup.dealt ω () (dealOf σ r D) i x = liftRow st (truth σ r D i x) := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hi).2
  refine (if_pos hi).trans ?_
  rw [truth, hd, Option.map_some, Option.getD_some, at', map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul]
  refine congrArg (x ^ l • ·) ?_
  show liftRow st (((D.1 i).map fun d => family σ r i d l).getD 0) = _
  rw [hd]; rfl

theorem coin_eq : _root_.Seed.Setup.coin ω () (dealOf σ r D) 0 = (trueTable z σ r D).coin :=
  sum_congr rfl fun i hi => by rw [dealt_eq σ r D ω hi]; rfl

theorem low_sub (n : ℕ) (M : Finset F) : low n M ⊆ M := fun _ hj =>
  mem_rising.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))

variable {v : Session.Rows st}

theorem dealt_at (hs : SetupOk st) {i : F} (hi : i ∈ dom (p := model st) () D.1) (x : F) :
    (_root_.Seed.Setup.dealt ω () (dealOf σ r D) i x).1 (r32 (v.val + 1)) = up v _ ((truth σ r D i x).1 v) := by
  rw [dealt_eq σ r D ω hi]; exact lift_at _ _ v (row_back hs v)

theorem column_eq (hs : SetupOk st) (hw : w.base.low = low) (j x : F) :
    _root_.Seed.Setup.column ω () (dealOf σ r D) (r32 (v.val + 1)) j x = up v _ (column σ r D j x v) := by
  rw [column, hw]
  refine (through_congr (fun i hi => dealt_at σ r D ω hs (low_sub _ _ hi) x) j).trans ?_
  exact (map_through ((up v _).comp (LinearMap.proj v)) _ (fun i => (truth σ r D i x).1) j).symm

theorem check_eq (hs : SetupOk st) (y : (model st).Pair v) :
    _root_.Seed.Setup.check ω () (dealOf σ r D) (r32 (v.val + 1)) (up v _ y) = tag (trueTable z σ r D).coin y := by
  unfold _root_.Seed.Setup.check
  rw [coin_eq z]
  exact congrArg (y.2 + ·) (mac_recast (tail_eq hs v) _ y)

theorem entry_dealer (hs : SetupOk st) (hw : w.base.low = low) {j : F} (hj : j ∈ dom (p := model st) () D.1) :
    _root_.Seed.Setup.entry ω () (dealOf σ r D) (fixOf D) (r32 (v.val + 1)) j 0 =
      up v _ ((trueTable z σ r D).entry v j 0) := by
  have e : (trueTable z σ r D).entry v j 0 = (value σ r D v j - ((truth σ r D j 0).1 v).1,
      tag (trueTable z σ r D).coin ((truth σ r D j 0).1 v)) := (if_pos rfl).trans (if_pos hj)
  rw [e, _root_.Seed.Setup.entry, if_pos rfl, _root_.Seed.Setup.point, column_eq σ r D ω hs hw, dealt_at σ r D ω hs hj,
    check_eq z σ r D ω hs]
  have := congrArg Prod.fst ((up v (r32 (v.val + 1))).map_sub (column σ r D j 0 v) ((truth σ r D j 0).1 v))
  exact Prod.ext this.symm rfl

theorem entry_helper (hs : SetupOk st) (hw : w.base.low = low) {j h : F}
    (hj : j ∈ (model st).committee ()) (hj' : j ∉ dom (p := model st) () D.1) (hh : h ∈ dom (p := model st) () D.2) (h0 : h ≠ 0) :
    _root_.Seed.Setup.entry ω () (dealOf σ r D) (fixOf D) (r32 (v.val + 1)) j h =
      up v _ ((trueTable z σ r D).entry v j h) := by
  obtain ⟨o, ho⟩ : ∃ o : (model st).Pair v, o = (((D.2 h).bind fun x => x j).map fun x => x.2 v).getD 0 := ⟨_, rfl⟩
  have e : (trueTable z σ r D).entry v j h =
      (o.1, tag (trueTable z σ r D).coin (column σ r D j h v) - tag (trueTable z σ r D).coin o) := by
    subst ho
    exact (if_neg h0).trans (Prod.ext rfl (congrArg (· - _)
      (if_pos ((@mem_sdiff F (fun a b => propDecidable (a = b)) _ _ _).2 ⟨hj, hj'⟩))))
  have f : _root_.Seed.Setup.file ω () (dealOf σ r D) (fixOf D) (r32 (v.val + 1)) j h = up v _ o := by
    refine (if_pos hh).trans ((lift_at _ _ v (row_back hs v)).trans (congrArg _ ?_))
    subst ho
    cases (D.2 h).bind fun x => x j <;> rfl
  rw [e, _root_.Seed.Setup.entry, if_neg h0, f, column_eq σ r D ω hs hw, check_eq z σ r D ω hs, check_eq z σ r D ω hs]
  rfl

/-! ## The parts of the claim -/

open TableRead

theorem oracles [varve.Ext] {O : Bridge.Calls} (hO : Bridge.CallsAre O) (a : Std.Array U8 48#usize) (run : Dig)
    (h : dig a = run) : Oracles st (fun _ => run) a (drawOf O w run) () := by
  subst h
  have e32 : ∀ u : U32, (r32 u.val).val = u.val := fun u => Nat.mod_eq_of_lt (by scalar_tac)
  have e8 : ∀ j : U8, (fv j).val = j.val := fun j => val_cast (by scalar_tac)
  refine ⟨rfl, fun u j h κ => ?_, fun u j h κ n hn => ?_, fun view b y hb => ?_⟩
  · refine spec_mono (hO.1.2.2.2.2.2.2.2.2.2.1 a u j h κ) fun k hk => hk.trans ?_
    show _ = O.H.key (dig a) (r32 u.val).val (fv j).val (fv h).val (key κ)
    rw [e32, e8, e8]
  · refine spec_mono (CallsAre.pad_is hO.1 a u j h κ n (by have := pad_le st.plan u.val; omega)) fun e ⟨h1, h2⟩ => ?_
    have i : Is e.val _ := h2
    refine ⟨h1, i.red, congrArg (pairOf _) (i.eq.trans ?_)⟩
    rw [e32, e8, e8, hn]
  · refine spec_mono (hO.2.2 a view b) fun o ho => ho.trans ?_
    show _ = O.seed (dig a) (v64 view.val).val (packF (List.ofFn (n := 21) y))
    rw [hb, show (v64 view.val).val = view.val from Nat.mod_eq_of_lt (by scalar_tac), packF, residues, List.map_ofFn]
    rfl

variable {ct : A.Ct → List ℕ} {hd : table.Head}

theorem base_eq (hn : Names (down ct (trueTable z σ r D)) hd) :
    (dealOf σ r D).base = pts (hd.dealers.val.take st.t.val) := by
  have e : fvs hd.dealers.val = rising (dom (p := model st) () D.1) := (Is.of_numbers hn.dealers).eq
  show ((rising _).take _).toFinset = _
  rw [← e, pts, List.map_take]; rfl

theorem head_is (hn : Names (down ct (trueTable z σ r D)) hd) (ha : HeadOk st hd) :
    HeadIs st hd ω () (dealOf σ r D) (fixOf D) := by
  refine ⟨ha, (pts_of hn.dealers).symm, base_eq z σ r D hn, fun _ => (pts_of hn.helpers).symm, fun i => ?_⟩
  rw [coin_eq z]
  exact (hn.coin.getD i.val).trans (Model.getD_ofFn (n := 246) _ i)

theorem row_holds (hs : SetupOk st) (hw : w.base.low = low) (hn : Names (down ct (trueTable z σ r D)) hd)
    {rw : table.Row} (hu : rw.u.val = v.val + 1) (hv : Is rw.values.val (leafList (down ct (trueTable z σ r D)) v)) :
    RowHolds st hd rw ω () (dealOf σ r D) (fixOf D) := by
  obtain ⟨r1, r2, r3, r4⟩ := row_ok hs hn hu hv
  have c1 : hd.dealers.length = #(down ct (trueTable z σ r D)).dealers := count_of hn.dealers
  have c2 : hd.missing.length = #(others (down ct (trueTable z σ r D))) := count_of hn.missing
  have c3 : hd.helpers.length = #(down ct (trueTable z σ r D)).listed := count_of hn.helpers
  have hm : padLen st.plan (r32 (v.val + 1)).val = padLen st.plan (v.val + 1) := by rw [row_val hs]
  have ge := pad_ge st.plan (v.val + 1)
  unfold RowHolds rowN
  dsimp only at r4 ⊢
  rw [hu] at r1 r2 r4 ⊢
  rw [hv.eq]
  refine ⟨r1, r2, by rw [hm]; exact r4, r3, fun k hk => ?_, fun k hk i hi => ?_⟩
  · have kl : k < hd.dealers.val.length := hk
    have hk' : k < (rising (down ct (trueTable z σ r D)).dealers).length := by rw [rising_length, ← c1]; exact hk
    have e : pt hd.dealers.val[k]! = (rising (down ct (trueTable z σ r D)).dealers)[k] := by
      rw [getElem!_pos _ k kl]; exact at_of hn.dealers k kl hk'
    have mem : pt hd.dealers.val[k]! ∈ dom (p := model st) () D.1 := e ▸ mem_rising.1 (List.getElem_mem hk')
    refine ⟨?_, ?_⟩
    · rw [entry_dealer z σ r D ω hs hw mem, e]
      funext i
      rw [← Games.getD_slice _ _ (show i.val < 21 from i.isLt), leaf_tag v k hk']
      exact Model.getD_ofFn (n := 21) _ i
    · split_ifs with c
      · have base : pt hd.dealers.val[k]! ∈ (dealOf σ r D).base := by
          rw [base_eq z σ r D hn, getElem!_pos _ k kl]
          exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩))
        have zero : (_root_.Seed.Setup.entry ω () (dealOf σ r D) (fixOf D) (r32 (v.val + 1)) (pt hd.dealers.val[k]!) 0).1 = 0 := by
          simp only [_root_.Seed.Setup.entry, _root_.Seed.Setup.point, _root_.Seed.Setup.column, if_true,
            Games.through_node _ base, sub_self]
        rw [zero]
        refine List.eq_replicate_iff.2 ⟨(Model.padList_length _).trans ?_, fun x hx => ?_⟩
        · show 21 + (padLen st.plan (r32 (v.val + 1)).val - 21) = _
          omega
        · rcases List.mem_append.1 hx with h | h <;> obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h <;> rfl
      · rw [entry_dealer z σ r D ω hs hw mem, e, hm, c1, leaf_offset v k hk' (by omega)]
        exact pad_recast (tail_eq hs v) _
  · have kl : k < hd.missing.val.length := hk
    have il : i < hd.helpers.val.length := hi
    have hk' : k < (rising (others (down ct (trueTable z σ r D)))).length := by rw [rising_length, ← c2]; exact hk
    have hi' : i < (rising (down ct (trueTable z σ r D)).listed).length := by rw [rising_length, ← c3]; exact hi
    have e1 : pt hd.missing.val[k]! = (rising (others (down ct (trueTable z σ r D))))[k] := by
      rw [getElem!_pos _ k kl]; exact at_of hn.missing k kl hk'
    have e2 : pt hd.helpers.val[i]! = (rising (down ct (trueTable z σ r D)).listed)[i] := by
      rw [getElem!_pos _ i il]; exact at_of hn.helpers i il hi'
    have m1 := mem_sdiff.1 (mem_rising.1 (List.getElem_mem hk'))
    have m2 : (rising (down ct (trueTable z σ r D)).listed)[i] ∈ dom (p := model st) () D.2 :=
      mem_rising.1 (List.getElem_mem hi')
    have ne : (rising (down ct (trueTable z σ r D)).listed)[i] ≠ 0 := fun e => by
      have := ((mem_committee hs.2.1).1 (dom_sub _ m2)).1
      rw [e] at this
      exact absurd this (by decide)
    obtain ⟨R, e⟩ := leaf_helped (t := down ct (trueTable z σ r D)) v k hk' i hi'
    rw [e1, e2, entry_helper z σ r D ω hs hw m1.1 m1.2 m2 ne]
    refine (pairOf_recast (tail_eq hs v) _).symm.trans (congrArg (pairOf _) ?_)
    rw [hm, c1, c3, e, ← List.append_assoc]
    exact (List.take_left' (pair_length v _)).symm

end Join

open Join Refine.Seed.Session.Proof Refine.Seed.Session.Proof.TableRead in
theorem true_holds [varve.Ext] : TrueHolds := by
  intro O st Pr G Col _ A k w ct z σ r D x hO hs hA hw t ω hx ha
  have hn := names_of hx
  refine ⟨oracles hO _ _ hn.run, head_is z σ r D ω hn ha.1, fun rw hr => ?_, fun hc id j hi => ⟨hi.1, fun a ea h hh => ?_⟩,
    fun v j => ⟨?_, fun h hh => ?_⟩⟩
  · have := hx.2.2.1 ▸ List.mem_map_of_mem (f := fun x : table.Row => (x.u.val, words x.values)) hr
    obtain ⟨v, -, e⟩ := List.mem_map.1 this
    obtain ⟨hu, hv⟩ := Prod.mk.inj e
    exact ⟨row_holds z σ r D ω hs hw hn hu.symm hv.symm, bound hs hO.1.2.1 ha.1 hx hr⟩
  · have hf := Play.formed_true (O := O) hw hc hx ha
    obtain ⟨la, ej, -⟩ := List.idxOf?_eq_some_iff.1 ea
    have lh : h < x.head.helpers.val.length := hh
    have la' : a < (rising (others (down ct t))).length := by rw [rising_length, ← count_of hn.missing]; exact la
    have lh' : h < (rising (down ct t).listed).length := by rw [rising_length, ← count_of hn.helpers]; exact hh
    have e1 : pt j = (rising (others (down ct t)))[a] := ej ▸ at_of hn.missing a la la'
    have e2 : pt x.head.helpers.val[h]! = (rising (down ct t).listed)[h] := by
      rw [getElem!_pos _ h lh]; exact at_of hn.helpers h lh lh'
    have m2 : pt x.head.helpers.val[h]! ∈ (down ct t).listed := e2 ▸ mem_rising.1 (List.getElem_mem lh')
    have at' := capsule_at hf a la' h lh'
    rw [← e1, ← e2] at at'
    obtain ⟨b, eb, lb⟩ := hf.2.2.2.2.2 (pt j) (e1 ▸ mem_rising.1 (List.getElem_mem la')) _ m2
    obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.1 eb
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 ec
    have e : (fixOf D).capsule (pt j) (pt x.head.helpers.val[h]!) = some (w.decaps (.inr ((model st).party () (pt j))) y.1) :=
      congrArg (Option.map _) ey
    rw [if_pos (show _ ∈ (fixOf D).forged from m2), e]
    refine Eq.trans ?_ (hi.2 _ lb)
    rw [← Option.some.inj (at'.trans eb), ← show Rust.nats x.capsules.val = _ from hx.2.1.1, ← count_of hn.helpers, opened,
      nats_take, nats_drop]
    rfl
  · rw [_root_.Seed.Setup.point, column_eq σ r D ω hs hw]
    exact pad_recast (tail_eq hs v) _
  · have key : ∀ κ, ω.key () (r32 (v.val + 1)) j h κ = z.key t.run v j h κ := fun κ => by
      show O.H.key t.run (r32 (v.val + 1)).val j.val h.val κ = _
      rw [row_val hs]; exact hA.1 _ v j h κ
    unfold _root_.Seed.Setup.derived _root_.Seed.Session.Real.derived
    by_cases h0 : h = 0
    · rw [if_neg fun c => c.1 h0, if_pos h0]
      show ω.key () _ j h (ω.secret (_root_.Seed.Setup.name _ () j h)) = _
      rw [key, _root_.Seed.Setup.name, if_pos h0]; rfl
    · obtain ⟨h1, h2⟩ := hh.resolve_left h0
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h2
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
      have e : (fixOf D).capsule j h = some (w.decaps (.inr ((model st).party () j)) y.1) := congrArg (Option.map _) hy
      rw [if_pos ⟨h0, h1⟩, if_neg h0, e, hc]
      exact key _

end Refine.Seed.Bridge.Proof
