import Refine.Seed.Proof.Bridge.Code
import Refine.Seed.Proof.Top

/-! # The calls in the session's games -/

namespace Refine.Seed.Bridge.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Refine.Seed.Bridge Classical
open Refine.Seed.Proof Refine.Seed.Session.Proof Rust Common
open _root_.Seed.Session (Table Frame Kinds Types dom)
open _root_.Seed.Session.Real (Draws State Tab Of value derived trueTable)
attribute [local irreducible] rising

namespace Play

/-! ## Chances, lists and fields -/

theorem chance_or {Ω Q α St : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St)
    (init : St) (𝒜 : Prog Q R α) {E E₁ E₂ : α → Ω → St → Prop} (e : ∀ a ω s, E a ω s → E₁ a ω s ∨ E₂ a ω s) :
    _root_.Seed.chance h init 𝒜 E ≤ _root_.Seed.chance h init 𝒜 E₁ + _root_.Seed.chance h init 𝒜 E₂ := by
  have top : ∀ rep (E : α → Ω → List Q → Prop), _root_.Seed.Tree.prob (R := R) rep 𝒜 E ≠ ⊤ := fun rep E =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (_root_.Seed.Tree.prob_le_one _ _ _)
  rw [_root_.Seed.Tree.chance_any, _root_.Seed.Tree.chance_any, _root_.Seed.Tree.chance_any,
    ← ENNReal.toReal_add (top _ _) (top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _ _, top _ _⟩) ?_
  unfold _root_.Seed.Tree.prob
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun ω _ => ?_) _
  rw [← _root_.Seed.Tree.val_add]
  refine _root_.Seed.Tree.val_mono _ (fun a ys => ?_) _ _
  split_ifs with c c1 c2 c2
  · exact le_self_add
  · exact le_self_add
  · exact le_add_self
  · exact absurd (e _ _ _ c) (not_or.2 ⟨c1, c2⟩)
  all_goals exact zero_le

/-- A bound on sizes holds for any two listings of the same types. -/
theorem card_le_any {α β : Type} {i i' : Fintype α} {j j' : Fintype β} (h : @Fintype.card α i ≤ @Fintype.card β j) :
    @Fintype.card α i' ≤ @Fintype.card β j' := by
  rwa [Subsingleton.elim i' i, Subsingleton.elim j' j]

theorem calls_congr {Q α : Type} {R : Q → Type} {p : Prog Q R α} {o o' : Q → Bool} {n : ℕ} (h : p.Calls o n)
    (e : ∀ x, o x = o' x) : p.Calls o' n := funext e ▸ h

/-- Chunks of at most c values that fill c places each have c values each. -/
theorem full {α β : Type} {l : List α} {g : α → List β} {c : ℕ} (h : ∀ a ∈ l, (g a).length ≤ c) :
    (l.flatMap g).length ≤ c * l.length ∧ ((l.flatMap g).length = c * l.length → ∀ a ∈ l, (g a).length = c) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i1, i2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    refine ⟨by omega, fun e b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · exact i2 (by omega) b hb

section Congr
variable {st : setup.Setup} {τ : Types} {t : Table (model st) τ.Run τ.Ct}
  {pad : τ.Run → (v : Session.Rows st) → F → F → τ.K → (model st).Pair v} {v : Session.Rows st} {j : F} {J : Finset F}
  {ks ks' : F → τ.K}

theorem passes_congr (h : ∀ x ∈ J, ks x = ks' x) (p : Table.Passes t pad v j J ks) : Table.Passes t pad v j J ks' :=
  ⟨p.1, p.2.1, fun x hx => h x hx ▸ p.2.2 x hx⟩

theorem read_congr (h : ∀ x ∈ J, ks x = ks' x) : Table.read t pad v j J ks = Table.read t pad v j J ks' :=
  Finset.sum_congr rfl fun x hx => by simp only [h x hx]

end Congr

variable {st : setup.Setup}

theorem row_of {view : U64} {v : Session.Rows st} (h : rowOfView st.plan view.val = some (v.val + 1)) :
    v = (model st).row (v64 view.val) := by
  apply Fin.ext
  show v.val = ((rowOfView st.plan (view.val % 2 ^ 64)).getD 1 - 1) % (rowsOf st.plan - 1 + 1)
  rw [Nat.mod_eq_of_lt (a := view.val) (by scalar_tac), h, Option.getD_some, Nat.add_sub_cancel, Nat.mod_eq_of_lt v.isLt]

theorem index_of {H : Session.Calls} {t : Made st} {x : table.Table} (hx : TableIs H t x) {rw : table.Row}
    (h : rw ∈ x.rows.val) : ∃ v : Session.Rows st, x.rows.val[v.val]? = some rw := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  have l := congrArg List.length hx.2.2.1
  rw [List.length_map, List.length_map, Session.rows, List.length_finRange] at l
  exact ⟨⟨k, l ▸ hk⟩, List.getElem?_eq_getElem hk⟩

theorem party_mem (hs : SetupOk st) {j : U16} (h1 : 1 ≤ j.val) (h2 : j.val ≤ st.n.val) :
    pt j ∈ (model st).committee () := by
  have n := hs.2.1
  have e : (pt j).val = j.val := val_cast (by omega)
  exact (mem_committee n).2 (by omega)

/-- The places that a passing field names. -/
theorem place_of {t : Made st} {pad} {v : Session.Rows st} {j : F} {J : Finset F} {ks : F → Key}
    (hj : j ∈ (model st).committee ()) (p : Table.Passes (τ := types st) t pad v j J ks) :
    ∀ h ∈ J, h = 0 ∨ (j ∈ others t ∧ h ∈ t.listed) := fun h hh => by
  have := p.1 hh
  unfold Table.places at this
  split_ifs at this with c
  · exact .inl (Finset.mem_singleton.1 this)
  · exact .inr ⟨Finset.mem_sdiff.2 ⟨hj, c⟩, this⟩

/-- What T fields open, as the games' events say it. -/
theorem opened_of {O : Calls} {t : Made st} {hd : table.Head} {v : Session.Rows st} (hs : SetupOk st) (hh : HeadOk st hd)
    {voters : List U16} {fields : List (alloc.vec.Vec U8)} {y : (model st).Pad v}
    (h : openedBy O t hd v voters fields = some y) (A : F → F → Key → Prop)
    (hA : ∀ k < voters.length, ∀ J ∈ decodeField st hd voters[k]! fields[k]!.val, ∀ h ∈ J.1, A (pt voters[k]!) h (J.2 h)) :
    ∃ signers J ks, signers ⊆ (model st).committee () ∧ signers.card = st.t.val ∧
      (∀ j ∈ signers, Table.Passes (τ := types st) t (pads st O) v j (J j) (ks j) ∧ ∀ h ∈ J j, A j h (ks j h)) ∧
      y = Table.opened (τ := types st) t (pads st O) v signers J ks := by
  unfold openedBy at h
  split_ifs at h with c
  obtain ⟨lv, lf, rise, pass⟩ := c
  obtain ⟨sd, sm, -⟩ := Model.small hs hh
  have mem : ∀ k (hk : k < voters.length), voters[k] ∈ hd.dealers.val ∨ voters[k] ∈ hd.missing.val := fun k hk => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (pass k hk)
    have := (TableRead.shows_some hy).1
    rwa [getElem!_pos voters k hk] at this
  have hv : ∀ x ∈ voters, x.val < 3329 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact (mem k hk).elim (sd _) (sm _)
  have at' : ∀ j ∈ pts voters, ∃ k, ∃ hk : k < voters.length, j = pt voters[k] := fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, rfl⟩
  refine ⟨pts voters, _, _, fun j hj => ?_, ?_, fun j hj => ?_, (Option.some.inj h).symm⟩
  · obtain ⟨k, hk, rfl⟩ := at' j hj
    rcases mem k hk with c | c
    · exact party_mem hs (hh.2.1 _ c).1 (hh.2.1 _ c).2
    · have : voters[k].val ∈ nats hd.missing.val := List.mem_map_of_mem c
      rw [hh.2.2.1] at this
      have := List.mem_range'_1.1 (List.mem_of_mem_filter this)
      exact party_mem hs (by omega) (by omega)
  · rw [Games.card_pts rise hv, lv]
  · obtain ⟨k, kv, rfl⟩ := at' j hj
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (pass k kv)
    obtain ⟨J, hJ, hp⟩ := Option.bind_eq_some_iff.1 hy
    have ha := hA k kv J hJ
    have fi : voters.findIdx (fun x => decide (pt x = pt voters[k])) = k := by
      refine (List.findIdx_eq kv).2 ⟨decide_eq_true rfl, fun i hi => decide_eq_false fun e => ?_⟩
      have := List.pairwise_iff_getElem.1 rise i k (by omega) kv hi
      have := Model.cast_inj (hv _ (List.getElem_mem _)) (hv _ (List.getElem_mem _)) e
      omega
    simp only [fi, hJ, Option.getD_some]
    rw [getElem!_pos voters k kv] at hp ha
    split_ifs at hp with c
    exact ⟨c, ha⟩

/-! ## The game's tables -/

section Game
variable {Pr G Col : Type} {A : Kinds} {k : ℕ} {w : Frame (model st) Pr A Key G Col k} {ct : A.Ct → List ℕ}
  {z : Draws w Dig Key} {σ : State w Dig} {O : Calls} {t : Tab w Dig}

theorem pads_eq (h : Answers O z) : pads st O = fun r v j h κ => z.pad r.1 v j h κ := by
  funext r v j h' κ; exact h.2.1 r v j h' κ

theorem passes_down (h : Answers O z) {v j J ks} : Table.Passes (τ := types st) (down ct t) (pads st O) v j J ks ↔
    Table.Passes (τ := _root_.Seed.Session.Real.τ w Dig) t z.pad v j J ks := by
  rw [pads_eq h]; rfl
theorem read_down (h : Answers O z) {v j J ks} : Table.read (τ := types st) (down ct t) (pads st O) v j J ks =
    Table.read (τ := _root_.Seed.Session.Real.τ w Dig) t z.pad v j J ks := by
  rw [pads_eq h]; rfl
theorem opened_down (h : Answers O z) {v s J ks} : Table.opened (τ := types st) (down ct t) (pads st O) v s J ks =
    Table.opened (τ := _root_.Seed.Session.Real.τ w Dig) t z.pad v s J ks := by
  rw [pads_eq h]; rfl

/-- A true table that an accepted table of the code holds is well formed. -/
theorem formed_true [Fintype Pr] (hl : w.base.low = Session.low) (hc : ∀ c, (ct c).length ≤ 1568) {x : table.Table} {r D}
    (hx : TableIs O.H (down ct (trueTable z σ r D)) x) (ha : Accepted st x) : Formed (down ct (trueTable z σ r D)) := by
  obtain ⟨⟨⟩, L⟩ := r
  have hn := TableRead.names_of hx
  have c1 := TableRead.count_of hn.dealers
  have c2 := TableRead.count_of hn.missing
  have c3 := TableRead.count_of hn.helpers
  refine ⟨dom_sub _, dom_sub _, c1 ▸ ha.1.2.2.2.2.2.1, ?_, fun v j hj => ?_, fun j hj h hh => ?_⟩
  · have e : x.head.helpers.val.length = if x.head.missing.val.length = 0 then 0 else 2 * st.f.val + 1 :=
      ha.1.2.2.2.2.2.2.1
    rw [← c3, e, c2]
    exact if_congr Finset.card_eq_zero rfl rfl
  · have hj' : j ∈ Session.low st.t.val (dom (p := model st) () D.1) := hj
    have hd : j ∈ dom (p := model st) () D.1 := mem_rising.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj'))
    refine (congrArg Prod.fst ((if_pos rfl).trans (if_pos hd))).trans ?_
    show (_root_.Seed.through (w.base.low st.t.val (dom (p := model st) () D.1))
      (fun i => (_root_.Seed.Session.Real.truth σ ((), L) D i 0).1) j v).1 - _ = 0
    rw [hl, Games.through_node _ hj', sub_self]
  · have small : ∀ j h, (((down ct (trueTable z σ ((), L) D)).capsule j h).getD []).length ≤ 1568 := fun j h => by
      show ((((trueTable z σ ((), L) D).capsule j h).map ct).getD []).length ≤ 1568
      rcases (trueTable z σ ((), L) D).capsule j h with _ | c
      · exact Nat.zero_le _
      · exact hc c
    generalize down ct (trueTable z σ ((), L) D) = u at *
    have len : (Session.capsuleBytes u).length = 1568 * (rising u.listed).length * (rising (others u)).length := by
      have e : x.capsules.val.length = 1568 * x.head.missing.val.length * x.head.helpers.val.length := ha.2
      rw [← hx.2.1.1, octets, Rust.nats_length, e, c2, c3, rising_length, rising_length]; ring
    have e1 := (full (g := fun j => (rising u.listed).flatMap fun h => (u.capsule j h).getD [])
      fun j _ => (full fun h _ => small j h).1).2 len j (mem_rising.2 hj)
    have e2 := (full fun h _ => small j h).2 e1 h (mem_rising.2 hh)
    rcases e : u.capsule j h with _ | c
    · rw [e] at e2; cases e2
    · rw [e] at e2; exact ⟨c, rfl, e2⟩

/-- The code shows y for party j exactly if the view reads the row and the field of its derived keys shows y. -/
theorem shows_iff {X : varve.Ext} {u : Made st} {x : table.Table} (hO : @CallsAre X O) (hs : SetupOk st) (hf : Formed u)
    (hx : TableIs O.H u x) {v : Session.Rows st} {rw : table.Row} (hr : x.rows.val[v.val]? = some rw) {id} {j : U16}
    (hj : j.val < 3329) {view : U64} {y : List F} : Shows st X id j x rw view y ↔
      rowOfView st.plan view.val = some (v.val + 1) ∧ ∃ b : List U8,
        fieldOf O u v (pt j) (keyOf O id u v (pt j)) = some (nats b) ∧ shows O.H nobody u x.head v j b = some y := by
  obtain ⟨rw', hr', -, check, -⟩ := @reads X O st u x hO hs hf hx v
  obtain rfl : rw' = rw := Option.some.inj (hr'.symm.trans hr)
  have vote := @votes X O st u x hO hs hf hx id j (alloc.vec.Vec.deref x.capsules) hj (Rust.deref_val _)
  constructor
  · rintro ⟨vt, b, o, e1, e2, e3, rfl⟩
    obtain ⟨vt', e, field⟩ := Games.of_ok vote e1
    obtain rfl : vt = vt' := Option.some.inj e
    have f := Games.of_ok (field v rw' hr view) e2
    have c := (Games.of_ok (check view j _) e3).2
    split_ifs at f c with d
    · exact ⟨d, b.val, f.symm, by rw [← Rust.deref_val b]; exact c.symm⟩
    · cases f
  · rintro ⟨d, b, f, c⟩
    obtain ⟨r, e1, vt, rfl, field⟩ := spec_imp_exists vote
    obtain ⟨o, e2, g⟩ := spec_imp_exists (field v rw' hr view)
    rw [if_pos d, f] at g
    obtain ⟨b', rfl, g'⟩ := Option.map_eq_some_iff.1 g
    obtain rfl : b'.val = b := nats_injective g'
    obtain ⟨o, e3, -, g⟩ := spec_imp_exists (check view j (alloc.vec.Vec.deref b'))
    rw [if_pos d, Rust.deref_val, c] at g
    obtain ⟨o', rfl, g'⟩ := Option.map_eq_some_iff.1 g
    exact ⟨vt, b', o', e1, e2, e3, g'⟩

end Game
end Play

theorem shown : Bridge.Shown := by
  intro O st Pr G Col A k w ct z t id j ha hf hh v h c
  unfold keyOf derived
  refine (ha.1 t.run v j h _).trans (congrArg _ ?_)
  by_cases h0 : h = 0
  · rw [if_pos h0, if_pos h0]; exact hh.1
  rw [if_neg h0, if_neg h0]
  obtain ⟨c', e, l⟩ := hf.2.2.2.2.2 j (c.resolve_left h0).1 h (c.resolve_left h0).2
  obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.1 (show (t.capsule j h).map ct = some c' from e)
  show (((t.capsule j h).map ct).map (decaps O id)).getD 0 = _
  rw [e']
  exact hh.2 d l

open Play _root_.Seed.Session.Real in
theorem events : Events := by
  intro st hs Pr G Col _ A k w ct z σ hl hc
  have n := hs.2.1
  -- a final table is false or well formed
  have formed : ∀ {X O t x}, Final O ct z σ X t x → FalseTable z σ ∨ Formed (down ct t) := fun {X O t x} h => by
    by_cases c : ∃ r D, Of z σ r D t ∧ t = trueTable z σ r D
    · obtain ⟨r, D, -, rfl⟩ := c
      exact .inr (formed_true hl hc h.2.2.2.1 h.2.2.2.2)
    · exact .inl ⟨t, h.2.2.1, c⟩
  -- a field that the code shows gives a true point, or a false field is there
  have sound : ∀ {X O t x}, Final O ct z σ X t x → Formed (down ct t) → ∀ {j : U16} {id}, 1 ≤ j.val → j.val ≤ st.n.val →
      Holder O w ct id ((model st).party () (pt j)) → ∀ {v b y},
      fieldOf O (down ct t) v (pt j) (keyOf O id (down ct t) v (pt j)) = some (nats b) →
      shows O.H nobody (down ct t) x.head v j b = some y →
      FalseField z σ ∨ ∃ r D, Of z σ r D t ∧ y = padList (value σ r D v (pt j)) := by
    intro X O t x h hf j id j1 j2 hh v b y f s
    have hj := party_mem hs j1 j2
    obtain ⟨J, p, rfl⟩ := (fields O st _ x v j _ hs hf h.2.2.2.1 (by omega)).1 b f y s
    have same : ∀ a ∈ J, keyOf O id (down ct t) v (pt j) a = derived z t.run t.s v (pt j) a (t.capsule (pt j) a) :=
      fun a ha => shown O st Pr G Col A k w ct z t id _ h.2.1 hf hh v a (place_of hj p a ha)
    have p' := (passes_down h.2.1).1 (passes_congr same p)
    rw [read_congr (τ := types st) same, read_down h.2.1]
    by_cases c : ∃ r D, Of z σ r D t ∧ Table.read (τ := τ w Dig) t z.pad v (pt j) J
        (fun a => derived z t.run t.s v (pt j) a (t.capsule (pt j) a)) = value σ r D v (pt j)
    · obtain ⟨r, D, o, e⟩ := c
      exact .inr ⟨r, D, o, congrArg padList e⟩
    · exact .inl ⟨t, h.2.2.1, v, pt j, hj, J, p', c⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨X, O, t, x, h, rw, hrw, view, voters, flds, o, e, asked, ne⟩
    refine (formed h).symm.imp_left fun hf => ?_
    obtain ⟨v, hv⟩ := index_of h.2.2.2.1 hrw
    obtain ⟨rw', hr', -, -, opens⟩ := @reads X O st _ x h.1 hs hf h.2.2.2.1 v
    obtain rfl : rw' = rw := Option.some.inj (hr'.symm.trans hv)
    have c := (Games.of_ok (opens view voters flds) e).2
    split_ifs at c with d
    swap
    · cases c
    obtain rfl := row_of d
    obtain ⟨y, hy, c⟩ := Option.map_eq_some_iff.1 c.symm
    obtain ⟨c1, c2⟩ := Prod.mk.inj c
    obtain ⟨s, J, ks, s1, s2, s3, rfl⟩ := opened_of hs h.2.2.2.2.1 hy
      (fun j a κ => (t.run, (model st).row (v64 view.val), j, a, κ) ∈ σ.asked) asked
    refine ⟨t, h.2.2.1, _, s, J, ks, s1, s2, fun j hj => ⟨(passes_down h.2.1).1 (s3 j hj).1, (s3 j hj).2⟩,
      fun ⟨r, D, hOf, q⟩ => ne ⟨r, D, hOf, ?_, ?_⟩⟩
    · rw [← c2, opened_down h.2.1, q]
    · have u : (v64 view.val).val = view.val := Nat.mod_eq_of_lt (by scalar_tac)
      rw [← c1, opened_down h.2.1, q, hOf.2.1]
      have a := h.2.1.2.2 t.run (v64 view.val) (value σ r D ((model st).row (v64 view.val)) 0).1
      rw [u] at a
      exact a
  · rintro ⟨X, O, t, x, h, j, id, rw, hrw, view, j1, j2, honest, hh, d, ne⟩
    rcases formed h with c | hf
    · exact .inl (.inr c)
    have hj := party_mem hs j1 j2
    obtain ⟨v, hv⟩ := index_of h.2.2.2.1 hrw
    obtain ⟨rw', hr', hu, -⟩ := @reads X O st _ x h.1 hs hf h.2.2.2.1 v
    obtain rfl : rw' = rw := Option.some.inj (hr'.symm.trans hv)
    rw [hu] at d
    obtain rfl := row_of d
    by_cases c : ∃ r D, Of z σ r D t ∧ ∃ J, Table.Passes (τ := τ w Dig) t z.pad ((model st).row (v64 view.val)) (pt j) J
        (fun a => derived z t.run t.s ((model st).row (v64 view.val)) (pt j) a (t.capsule (pt j) a)) ∧
        Table.read (τ := τ w Dig) t z.pad ((model st).row (v64 view.val)) (pt j) J
          (fun a => derived z t.run t.s ((model st).row (v64 view.val)) (pt j) a (t.capsule (pt j) a)) =
          value σ r D ((model st).row (v64 view.val)) (pt j)
    swap
    · exact .inl (.inl ⟨t, h.2.2.1, _, pt j, hj, honest, c⟩)
    obtain ⟨-, -, -, J, p, -⟩ := c
    have p1 := (passes_down (ct := ct) h.2.1).2 p
    have p2 := passes_congr (τ := types st) (fun a ha => (shown O st Pr G Col A k w ct z t id _ h.2.1 hf hh _ a
      (place_of hj p1 a ha)).symm) p1
    obtain ⟨l, f, s⟩ := (fields O st _ x _ j _ hs hf h.2.2.2.1 (by omega)).2 hj ⟨J, p2⟩
    obtain ⟨r, -, vt, rfl, field⟩ := spec_imp_exists (@votes X O st _ x h.1 hs hf h.2.2.2.1 id j
      (alloc.vec.Vec.deref x.capsules) (by omega) (Rust.deref_val _))
    obtain ⟨o, -, g⟩ := spec_imp_exists (field _ rw' hv view)
    rw [if_pos d, f] at g
    obtain ⟨b, -, g'⟩ := Option.map_eq_some_iff.1 g
    obtain ⟨y, s⟩ := Option.isSome_iff_exists.1 (s b.val g')
    have f' : fieldOf O (down ct t) _ (pt j) _ = some (nats b.val) := f.trans (congrArg some g'.symm)
    rcases sound h hf j1 j2 hh f' s with c | ⟨r, D, hOf, rfl⟩
    · exact .inr c
    · exact absurd ⟨r, D, hOf, (shows_iff h.1 hs hf h.2.2.2.1 hv (by omega)).2 ⟨d, b.val, f', s⟩⟩ ne
  · rintro ⟨X, O, t, x, h, j, id, rw, hrw, view, y, j1, j2, hh, sh, ne⟩
    refine (formed h).symm.imp_left fun hf => ?_
    obtain ⟨v, hv⟩ := index_of h.2.2.2.1 hrw
    obtain ⟨d, b, f, s⟩ := (shows_iff h.1 hs hf h.2.2.2.1 hv (by omega)).1 sh
    obtain rfl := row_of d
    exact (sound h hf j1 j2 hh f s).resolve_right ne

theorem meets : Meets := by
  intro X O hO st hs Pr G Col A k w z
  let flat (r : Dig) (v : Session.Rows st) (j h : F) (κ : Key) : List F :=
    padList (z.pad r v j h κ).1 ++ List.ofFn (n := 21) (z.pad r v j h κ).2
  let H : Session.Calls := { O.H with
    key := fun r u j h κ => z.key r (rowAt st (u - 1)) j h κ
    pad := fun r u j h κ n => (List.range n).map ((flat r (rowAt st (u - 1)) j h κ).getD · 0) }
  let seed (r : Dig) (u : ℕ) (b : List ℕ) : Key := z.seed r (v64 u) fun i => ((unpackF b 21).getD []).getD i.val 0
  have fits : ∀ r u j h κ (n : Usize), ((H.pad r u j h κ n.val).map word).length ≤ Usize.max := fun r u j h κ n => by
    simp only [H, List.length_map, List.length_range]; scalar_tac
  refine ⟨{ X with
      hash_key := fun r u j h s => .ok (keyArr (H.key (dig r) u.val j.val h.val (key s)))
      hash_pad := fun r u j h s n => .ok (alloc.vec.Vec.from _ (fits (dig r) u.val j.val h.val (key s) n))
      hash_seed := fun r u b => .ok (keyArr (seed (dig r) u.val (nats b.val)))
      hash_kem_seed := fun s => .ok s }, ⟨H, { O.K with kemSeed := id }, seed⟩, ?_, ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -, a12⟩, ⟨-, b2⟩, -⟩ := hO
    refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun _ _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _),
      fun r u j h s n _ => (spec_ok _).2 ?_, a12⟩, ⟨fun _ => (spec_ok _).2 rfl, b2⟩,
      fun _ _ _ => (spec_ok _).2 (Games.key_keyArr _)⟩
    have ev := alloc.vec.Vec.from_val _ (fits (dig r) u.val j.val h.val (key s) n)
    refine ⟨?_, ?_⟩
    · show (alloc.vec.Vec.from _ (fits (dig r) u.val j.val h.val (key s) n)).val.length = _
      rw [ev]; simp only [H, List.length_map, List.length_range]
    · rw [ev, Rust.nats, residues, List.map_map]
      exact List.map_congr_left fun x _ => Games.word_val x
  · intro r v j h κ
    show z.key r (rowAt st (v.val + 1 - 1)) (j.val : F) (h.val : F) κ = _
    rw [Nat.add_sub_cancel, rowAt_self, cast_val, cast_val]
  · intro r v j h κ
    show pairOf _ ((List.range (padLen st.plan (v.val + 1) + 21)).map
      ((flat r.1 (rowAt st (v.val + 1 - 1)) (j.val : F) (h.val : F) κ).getD · 0)) = _
    rw [Nat.add_sub_cancel, rowAt_self, cast_val, cast_val, ← TableRead.pair_length v (z.pad r.1 v j h κ)]
    refine (congrArg (pairOf _) ?_).trans (Games.pairOf_flat _)
    apply List.ext_getElem (by rw [List.length_map, List.length_range])
    intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2
  · intro r u y
    show z.seed r (v64 u.val) (fun i => ((unpackF (packF (List.ofFn y)) 21).getD []).getD i.val 0) = _
    have e := unpackF_packF (List.ofFn y)
    rw [List.length_ofFn] at e
    rw [e, show v64 u.val = u from Fin.ext (Nat.mod_eq_of_lt u.isLt)]
    exact congrArg _ (funext fun i => Model.getD_ofFn y i)

open _root_.Seed.Session.Real in
theorem bounds : Bounds := by
  intro st hs Pr G Col L Sd Cn EK DK Ct k _ _ _ _ _ _ _ _ _ _ _ w kem ct N B ε η γ hl hc hok hsp hN hP hC real 𝒜 q c n l
    h1 h2 h3 h4
  obtain ⟨-, k2, k3, k4⟩ := (kclaim (Y := Key) (Dg := Dig) w kem N B ε η γ hok hsp hN
    (Play.card_le_any hP) (Play.card_le_any hC)).1 real 𝒜 q c n l h1
    (Play.calls_congr h2 fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
    (Play.calls_congr h3 fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
    (Play.calls_congr h4 fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
  have ev := fun x z σ => events st hs Pr G Col _ k (withSecrets w x (onSeeds kem)) ct z σ hl hc
  have u1 : kPlay real kem 𝒜 (fun _ _ z σ => OtherOpening ct z σ) ≤ kPlay real kem 𝒜 (fun _ _ z σ => OtherValue z σ) +
      kPlay real kem 𝒜 (fun _ _ z σ => Untrue z σ) :=
    Play.chance_or _ _ _ fun _ y _ h => ((ev y.1 _ _).1 h).imp_right .inl
  have u2 : kPlay real kem 𝒜 (fun _ _ z σ => NoVote ct z σ) ≤ kPlay real kem 𝒜 (fun _ _ z σ => FalseField z σ) +
      kPlay real kem 𝒜 (fun _ _ z σ => Untrue z σ) :=
    Play.chance_or _ _ _ fun _ y _ h => ((ev y.1 _ _).2.1 h).symm.imp_right fun c => c.elim (fun a => .inr (.inr (.inl a))) .inl
  have u3 : kPlay real kem 𝒜 (fun _ _ z σ => FalseVote ct z σ) ≤ kPlay real kem 𝒜 (fun _ _ z σ => FalseField z σ) +
      kPlay real kem 𝒜 (fun _ _ z σ => Untrue z σ) :=
    Play.chance_or _ _ _ fun _ y _ h => ((ev y.1 _ _).2.2 h).imp_right .inl
  exact ⟨by linarith, by linarith, by linarith⟩

end Refine.Seed.Bridge.Proof
