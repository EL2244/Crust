import Refine.Stateless.Proof.StartBase
import Refine.Stateless.Proof.LinkFact
import Refine.Stateless.Proof.LinkSession
/-! # The facts that an evaluator needs before a session for attempts -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)

theorem limit_val : params.LIMIT.val = 1024 := by unfold params.LIMIT; rfl

/-- The two other members of a valid session. -/
theorem others_two {s : Listing} (hv : s.Valid) {e : ℕ} (he : e = s.E₁ ∨ e = s.E₂) :
    ∃ a b, s.others e = [a, b] ∧ a < 4 ∧ b < 4 ∧ a ≠ e ∧ b ≠ e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hv
  rcases he with rfl | rfl
  · exact ⟨s.D, s.E₂, by simp [Listing.others, h3, h5.symm], h0, h2, h3, h5.symm⟩
  · exact ⟨s.D, s.E₁, by simp [Listing.others, h4, h5], h0, h1, h4, h5⟩

theorem others_of_spec (s : link.Session) (me : Usize) (h : ((listing s).others me.val).length = 2) :
    party.others_of s me ⦃ o => nats o.val = (listing s).others me.val ⦄ := by
  have hl : (listing s).others me.val = (nats s.roles.val).filter (· ≠ me.val) := by rw [roles_val s]; rfl
  rw [hl] at h ⊢
  have l3 : s.roles.val.length = 3 := s.roles.property
  have sub (k : ℕ) : (((nats s.roles.val).take k).filter (· ≠ me.val)).length ≤ 2 :=
    h ▸ ((List.take_sublist k _).filter _).length_le
  unfold party.others_of party.others_of_loop
  refine index_loop _ (fun k (x : Std.Array Usize 2#usize × Usize) =>
    (nats x.1.val).take x.2.val = ((nats s.roles.val).take k).filter (· ≠ me.val) ∧
    x.2.val = (((nats s.roles.val).take k).filter (· ≠ me.val)).length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, k⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 3 := by simpa using hi
    have l2 : o.val.length = 2 := o.property
    have ht : (nats s.roles.val).take (i.val + 1) = (nats s.roles.val).take i.val ++ [(s.roles.val[i.val]).val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp [nats]
    have := sub (i.val + 1)
    dsimp only at h1 h2
    simp only [party.others_of_loop.body, vec_wipe, e, bind_tc_ok]
    step as ⟨x, ex⟩
    split
    · rename_i c
      have c : x.val ≠ me.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
      rw [ht, List.filter_append, List.filter_cons_of_pos (by simpa [← ex] using c)] at this ⊢
      simp only [List.filter_nil, List.length_append, List.length_cons, List.length_nil] at this
      step as ⟨y, ey⟩
      step as ⟨a, ea⟩
      step as ⟨k1, ek⟩
      refine ⟨_, rfl, ?_, by simp [ek, h2]⟩
      dsimp only
      rw [ek, ← h1, ea, ey, List.take_add_one]
      simp [nats, List.map_set, List.take_set_of_le, List.getElem?_set_self (show k.val < (o.val.map _).length by simp; omega)]
    · rename_i c
      have c : x.val = me.val := by simpa using c
      rw [ht, List.filter_append, List.filter_cons_of_neg (by simpa [← ex] using c)]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · rintro it it' ⟨o, k⟩ e ⟨h1, h2⟩
    simp only [party.others_of_loop.body, vec_wipe, e, bind_tc_ok]
    have l2 : o.val.length = 2 := o.property
    have e3 : (nats s.roles.val).take (3#usize).val = nats s.roles.val := List.take_of_length_le (by simp [l3])
    rw [e3] at h1 h2
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← h1, List.take_of_length_le (by rw [h2, h, nats_length, l2])]

variable [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}

theorem holds_spec (R : Runs O) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (mu : Std.Array U8 64#usize)
    (o : Std.Array Usize 2#usize) {s : Listing} (hv : s.Valid) (he : e.val = s.E₁ ∨ e.val = s.E₂) (ho : nats o.val = s.others e)
    (g : link.Given) (x : Offered) (hx : IsOffered g x) :
    party.holds k mu o g ⦃ b => b = true ↔ K.Z.Holds (bytes mu.val) s e x ⦄ := by
  obtain ⟨a, b, eo, a4, b4, ae, be⟩ := others_two hv he
  obtain ⟨me, kd, -, ck⟩ := hk.me
  obtain ⟨hf, hp⟩ := hx
  have l2 : o.val.length = 2 := o.property
  have oa : (o.val[0]).val = a := by
    have := congrArg (·[0]?) (ho.trans eo); simpa [nats, List.getElem?_eq_getElem (show 0 < o.val.length by omega)] using this
  have ob : (o.val[1]).val = b := by
    have := congrArg (·[1]?) (ho.trans eo); simpa [nats, List.getElem?_eq_getElem (show 1 < o.val.length by omega)] using this
  have pair (j : Usize) (hj : j.val < 4) (hne : j.val ≠ e.val) (p : Std.Array U8 32#usize)
      (ep : p = k.pair.val[j.val]!) : bytes p.val = K.Z.pair e (if e.val = j.val then k.me.val else j.val) := by
    rw [if_neg hne.symm, ep]
    exact (hk.others ⟨j.val, hj⟩ fun h => hne (congrArg Fin.val h)).2.1
  unfold party.holds Seals.Holds
  rw [hp]
  cases g.proof with
  | Cookie c =>
    simp only [lift, bind_tc_ok]
    step with cookie_spec R K.Z e k.cookie k.kd mu g.fact x.fact hm kd ck hf as ⟨y, ey⟩
    step as ⟨r, er⟩
    rw [er, ← ey]; simp
  | Pair c d =>
    simp only [lift, bind_tc_ok]
    step as ⟨i, ei⟩
    have ei' : i.val = a := by rw [ei, ← oa]
    step as ⟨p, ep⟩
    step as ⟨i1, ei1⟩
    obtain rfl : i1 = i := ei1.trans ei.symm
    step with directed_spec R K.Z e p k.kd mu i1 k.me g.fact x.fact hm kd
      (pair i1 (by omega) (by omega) p (by rw [ep, getElem!_pos])) hf as ⟨y, ey⟩
    step as ⟨j, ej⟩
    have ej' : j.val = b := by rw [ej, ← ob]
    step as ⟨p', ep'⟩
    step as ⟨j1, ej1⟩
    obtain rfl : j1 = j := ej1.trans ej.symm
    step with directed_spec R K.Z e p' k.kd mu j1 k.me g.fact x.fact hm kd
      (pair j1 (by omega) (by omega) p' (by rw [ep', getElem!_pos])) hf as ⟨z, ez⟩
    step as ⟨r1, e1⟩
    step as ⟨r2, e2⟩
    rw [eo, ei', me] at *
    rw [ej'] at ez
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ← ey, ← ez]
    split
    · rename_i c1
      exact (spec_ok _).2 (by simpa [e2] using fun _ => e1.1 c1)
    · rename_i c1
      exact (spec_ok _).2 ⟨fun h => absurd h (by simp), fun h => absurd (e1.2 (by simpa using h.1)) c1⟩

theorem all_hold_spec (mu : Std.Array U8 64#usize) (o : Std.Array Usize 2#usize) (given : Slice link.Given) (P : ℕ → Prop)
    (h : ∀ j (hj : j < given.val.length), party.holds k mu o given.val[j] ⦃ b => b = true ↔ P j ⦄) :
    party.all_hold k mu o given ⦃ b => b = true ↔ ∀ j < given.val.length, P j ⦄ := by
  unfold party.all_hold party.all_hold_loop
  refine spec_mono (all_loop _ P _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro i it it' x _ hi en
    have hi : i.val < given.val.length := by simpa using hi
    simp only [party.all_hold_loop.body, vec_wipe, en, bind_tc_ok]
    split
    · step as ⟨g, eg⟩
      subst eg
      step with h i.val hi as ⟨b, eb⟩
      exact ⟨_, rfl, by simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' x en
    simp [party.all_hold_loop.body, en]

section AllHold
variable (mu : Std.Array U8 64#usize) (o : Std.Array Usize 2#usize) (given : Slice link.Given)
  (hh : ∀ g ∈ given.val, party.holds k mu o g = ok true)
include hh

theorem has_fact_spec (f : link.Fact) : party.has_fact k mu o given f ⦃ b => b = true ↔ f ∈ given.val.map (·.fact) ⦄ := by
  unfold party.has_fact party.has_fact_loop
  refine index_loop _ (fun j (b : Bool) => b = true ↔ f ∈ (given.val.take j).map (·.fact)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi en hx
    have hi : i.val < given.val.length := by simpa using hi
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [party.has_fact_loop.body, vec_wipe, en, bind_tc_ok]
    rw [List.map_append, List.mem_append, ← hx]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    · rename_i c
      step as ⟨g, eg⟩
      step as ⟨b, eb⟩
      split
      · step as ⟨g1, eg1⟩
        rw [hh g1 (eg1 ▸ List.getElem_mem _), bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp [← eg, ← eb.1 ‹_›]⟩
      · rename_i c'
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have : f ≠ g.fact := fun h => c' (eb.2 h.symm)
        simp [← eg, this, c]
  · intro it it' x en hx
    simp only [party.has_fact_loop.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩

/-- The given fact is a rounding of the nonce ν. -/
def isRounding (ν : U32) (g : link.Given) : Bool := match g.fact with | .Rounding n _ => n = ν | _ => false

theorem rounding_place_spec (ν : U32) :
    party.rounding_place k mu o given ν ⦃ f => f.val = given.val.findIdx (isRounding ν) ⦄ := by
  have hle := List.findIdx_le_length (p := isRounding ν) (xs := given.val)
  unfold party.rounding_place party.rounding_place_loop
  refine index_loop _ (fun j (f : Usize) => f.val = if given.val.findIdx (isRounding ν) < j then given.val.findIdx (isRounding ν)
    else given.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi en hx
    have hi : i.val < given.val.length := by simpa using hi
    simp only [party.rounding_place_loop.body, vec_wipe, en, bind_tc_ok]
    split
    · rename_i c
      have c : x.val = given.val.length := by simp [c]
      have ge : i.val ≤ given.val.findIdx (isRounding ν) := by split at hx <;> omega
      step as ⟨g, eg⟩
      have hg : party.gives_rounding k mu o g ν = ok (isRounding ν g) := by
        unfold party.gives_rounding isRounding
        cases g.fact with
        | Rounding n v => by_cases c : n = ν <;> simp [c, hh g (eg ▸ List.getElem_mem _)]
        | Low => rfl
        | High => rfl
      rw [hg, bind_tc_ok]
      split
      · rename_i b
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have : ¬ i.val < given.val.findIdx (isRounding ν) := fun h => by
          have := List.not_of_lt_findIdx h; simp [← eg, b] at this
        rw [if_pos (by omega)]; omega
      · rename_i b
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have : given.val.findIdx (isRounding ν) ≠ i.val := fun h => b (by
          have := List.findIdx_getElem (p := isRounding ν) (xs := given.val) (w := by omega)
          simpa [h, eg] using this)
        rw [if_neg (by omega), c]
    · rename_i c
      have c : x.val ≠ given.val.length := fun h => c (UScalar.eq_of_val_eq (by simpa using h))
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      split at hx
      · rw [if_pos (by omega), hx]
      · omega
  · intro it it' x en hx
    simp only [party.rounding_place_loop.body, vec_wipe, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [Slice.len_val, Slice.length] at hx
    split at hx <;> omega

theorem lower_attempts_spec (ν first : U32) : party.lower_attempts_failed k mu o given ν first ⦃ b => b = true ↔
    ∀ a : U32, a.val < first.val → .Low ν a ∈ given.val.map (·.fact) ⦄ := by
  unfold party.lower_attempts_failed party.lower_attempts_failed_loop
  refine span_loop steps32 _ (fun j (b : Bool) => b = true ↔ ∀ a : U32, a.val < j → .Low ν a ∈ given.val.map (·.fact)) _ _ _ _
    (by simp) ?_ ?_
  · intro i it it' x _ hi en hx
    have step' (b : Bool) (h : b = true ↔ x = true ∧ .Low ν i ∈ given.val.map (·.fact)) :
        b = true ↔ ∀ a : U32, a.val < i.val + 1 → .Low ν a ∈ given.val.map (·.fact) := by
      rw [h, hx]
      refine ⟨fun ⟨u, v⟩ a ha => ?_, fun u => ⟨fun a ha => u a (by omega), u i (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | c
      exacts [u a c, UScalar.eq_of_val_eq c ▸ v]
    simp only [party.lower_attempts_failed_loop.body, vec_wipe, en, bind_tc_ok]
    split
    · step with has_fact_spec mu o given hh as ⟨b, eb⟩
      exact .inl ⟨_, rfl, step' _ (by simp only [eb, *, true_and])⟩
    · exact (spec_ok _).2 (.inl ⟨_, rfl, step' _ (by simp [*])⟩)
  · intro it it' x en hx
    simp only [party.lower_attempts_failed_loop.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩

omit hh [nunatak_stateless.Ext] in
theorem lists_spec (l : Slice U32) (ν : U32) : party.lists l ν ⦃ b => b = true ↔ ν ∈ l.val ⦄ := by
  unfold party.lists party.lists_loop
  refine index_loop _ (fun j (b : Bool) => b = true ↔ ν ∈ l.val.take j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi en hx
    have hi : i.val < l.val.length := by simpa using hi
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [party.lists_loop.body, vec_wipe, en, bind_tc_ok]
    rw [List.mem_append, ← hx]
    step as ⟨y, ey⟩
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by simp [← ey, c]⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by simp [← ey, Ne.symm c]⟩
  · intro it it' x en hx
    simp only [party.lists_loop.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩

theorem lower_nonces_spec (l : Slice U32) (hl : l.val ≠ []) : party.lower_nonces_failed k mu o given l ⦃ b => b = true ↔
    ∀ ν : U32, ν.val < (nats l.val).getLast! → ν ∉ l.val → .High ν ∈ given.val.map (·.fact) ⦄ := by
  have := List.length_pos_iff.2 hl
  unfold party.lower_nonces_failed party.lower_nonces_failed_loop
  step as ⟨i, ei⟩
  step as ⟨g, eg⟩
  have hg : g.val = (nats l.val).getLast! := by
    have : i.val = l.val.length - 1 := by simpa using ei
    rw [eg, List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simp [nats, this]
  rw [← hg]
  refine span_loop steps32 _ (fun j (b : Bool) => b = true ↔ ∀ ν : U32, ν.val < j → ν ∉ l.val →
    .High ν ∈ given.val.map (·.fact)) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' x _ hi en hx
    have step' (b : Bool) (h : b = true ↔ x = true ∧ (i ∉ l.val → .High i ∈ given.val.map (·.fact))) :
        b = true ↔ ∀ a : U32, a.val < i.val + 1 → a ∉ l.val → .High a ∈ given.val.map (·.fact) := by
      rw [h, hx]
      refine ⟨fun ⟨u, v⟩ a ha => ?_, fun u => ⟨fun a ha => u a (by omega), u i (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | c
      exacts [u a c, UScalar.eq_of_val_eq c ▸ v]
    simp only [party.lower_nonces_failed_loop.body, vec_wipe, en, bind_tc_ok]
    split
    · step with lists_spec as ⟨c, ec⟩
      split
      · exact (spec_ok _).2 (.inl ⟨_, rfl, step' _ (by simp [*, ec.1 ‹_›])⟩)
      · rename_i c'
        step with has_fact_spec mu o given hh as ⟨b, eb⟩
        exact .inl ⟨_, rfl, step' _ (by simp only [eb, *, true_and, ← ec]; simp)⟩
    · exact (spec_ok _).2 (.inl ⟨_, rfl, step' _ (by simp [*])⟩)
  · intro it it' x en hx
    simp only [party.lower_nonces_failed_loop.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
end AllHold

omit [nunatak_stateless.Ext] in
theorem first_attempt_spec (s : link.Session) (ν : U32) (hv : (listing s).Valid) (hν : ν.val ∈ (listing s).nonces) :
    party.first_attempt s ν ⦃ r => r.val = (listing s).least ν.val ⦄ := by
  have hi : (listing s).items = s.items.val.map fun x => (x.1.val, x.2.val) := rfl
  unfold party.first_attempt party.first_attempt_loop
  refine index_loop _ (fun j (r : U32) => (r.val = 1024 ∨ (ν.val, r.val) ∈ (listing s).items) ∧
    ∀ x ∈ s.items.val.take j, x.1 = ν → r.val ≤ x.2.val) _ _ _ _ (by simp) ⟨.inl limit_val, by simp⟩ ?_ ?_
  · rintro i it it' x hi' en ⟨h1, h2⟩
    have hi' : i.val < s.items.val.length := by simpa using hi'
    rw [List.take_add_one, List.getElem?_eq_getElem hi']
    simp only [party.first_attempt_loop.body, vec_wipe, en, bind_tc_ok, Option.toList_some, List.mem_append, List.mem_singleton]
    step as ⟨a, b, e1⟩
    split
    · rename_i c
      step as ⟨a1, b1, e2⟩
      obtain ⟨rfl, rfl⟩ : a1 = a ∧ b1 = b := Prod.mk.inj (e2.trans e1.symm)
      split
      · rename_i lt
        step as ⟨a2, b2, e3⟩
        obtain ⟨rfl, rfl⟩ : a2 = a1 ∧ b2 = b1 := Prod.mk.inj (e3.trans e1.symm)
        have lt : b2.val < x.val := lt
        refine ⟨_, rfl, .inr (hi ▸ List.mem_map.2 ⟨_, List.getElem_mem hi', by rw [← e1, c]⟩), ?_⟩
        rintro y (hy | rfl) ey
        exacts [lt.le.trans (h2 y hy ey), by rw [← e1]]
      · rename_i lt
        have lt : ¬ b1.val < x.val := lt
        refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
        rintro y (hy | rfl) ey
        exacts [h2 y hy ey, by rw [← e1]; exact not_lt.1 lt]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
      rintro y (hy | rfl) ey
      exacts [h2 y hy ey, absurd (by rw [← e1] at ey; exact ey) c]
  · rintro it it' x en ⟨h1, h2⟩
    simp only [party.first_attempt_loop.body, vec_wipe, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 (hi ▸ hv.least_mem hν)
    have := h2 y (by simpa using hy) (UScalar.eq_of_val_eq (congrArg Prod.fst ey))
    have e2 : y.2.val = (listing s).least ν.val := congrArg Prod.snd ey
    have := hv.least_lt hν
    rcases h1 with h1 | h1
    · omega
    · have := (hv.mem_items.1 h1).2.1; omega

omit [nunatak_stateless.Ext] in
/-- The first given rounding of a nonce is the first offered one. -/
theorem rounding_first (ν : U32) {gl : List link.Given} {l : List Offered} (h : List.Forall₂ IsOffered gl l) :
    match gl[gl.findIdx (isRounding ν)]? with
    | none => Seals.rounding l ν.val = none
    | some g => ∃ v γ, g.fact = .Rounding ν v ∧ Below 8 v.val γ ∧ Seals.rounding l ν.val = some γ := by
  induction h with
  | nil => rfl
  | @cons g x gl l hx _ ih =>
    obtain ⟨f, p⟩ := g
    obtain ⟨y, p'⟩ := x
    have hf : IsTold f y := hx.1
    rw [List.findIdx_cons, Seals.rounding, List.findSome?_cons]
    cases f <;> cases y <;> simp only [IsTold] at hf
    · rename_i n v m γ
      by_cases c : n = ν
      · subst c; simpa [isRounding, hf.1] using hf.2
      · have : m ≠ ν.val := fun e => c (UScalar.eq_of_val_eq (hf.1.trans e))
        simpa [isRounding, c, this, Seals.rounding] using ih
    · simpa [isRounding, Seals.rounding] using ih
    · simpa [isRounding, Seals.rounding] using ih

omit [nunatak_stateless.Ext] in
theorem told_mem {gl : List link.Given} {l : List Offered} (h : List.Forall₂ IsOffered gl l) {f : link.Fact} {y : Told}
    (hf : IsTold f y) : f ∈ gl.map (·.fact) ↔ y ∈ l.map (·.fact) := by
  induction h with
  | nil => simp
  | cons hx _ ih => simp only [List.map_cons, List.mem_cons, ih, hf.eq_iff hx.1]

omit [nunatak_stateless.Ext] in
theorem all_words {n : ℕ} (hn : n ≤ 1024) (P : ℕ → Prop) : (∀ a : U32, a.val < n → P a.val) ↔ ∀ a < n, P a :=
  ⟨fun h a ha => by simpa [u32_mk_val a (by omega)] using h ⟨BitVec.ofNat 32 a⟩ (by rw [u32_mk_val a (by omega)]; exact ha),
    fun h a ha => h a.val ha⟩

/-- The rounding that the facts give for a nonce, as words. -/
def Rounded (l : List Offered) (v : alloc.vec.Vec U8) (ν : ℕ) : Prop := ∃ γ, Seals.rounding l ν = some γ ∧ Below 8 v.val γ

theorem nonce_facts_spec (s : link.Session) (mu : Std.Array U8 64#usize) (o : Std.Array Usize 2#usize) (given : Slice link.Given)
    (hh : ∀ g ∈ given.val, party.holds k mu o g = ok true) {l : List Offered} (hl : List.Forall₂ IsOffered given.val l)
    (hv : (listing s).Valid) (ν : U32) (hν : ν.val ∈ (listing s).nonces) (gs : alloc.vec.Vec (alloc.vec.Vec U8))
    (hg : gs.val.length < 1000) : party.nonce_facts k s mu o given ν gs ⦃ b gs' =>
      (b = true ↔ (Seals.rounding l ν.val).isSome ∧ ∀ a < (listing s).least ν.val, .low ν.val a ∈ l.map (·.fact)) ∧
      gs'.val.length ≤ gs.val.length + 1 ∧ (b = true → ∃ v, gs'.val = gs.val ++ [v] ∧ Rounded l v ν.val) ⦄ := by
  have hr := rounding_first ν hl
  have hle := List.findIdx_le_length (p := isRounding ν) (xs := given.val)
  have := usize_big
  unfold party.nonce_facts
  step with rounding_place_spec mu o given hh as ⟨f, ef⟩
  rw [← ef] at hr hle
  split
  · rename_i c
    rw [List.getElem?_eq_none (by simp [c])] at hr
    exact (spec_ok _).2 (by simp [show Seals.rounding l ν.val = none from hr])
  · rename_i c
    have c : f.val ≠ given.val.length := fun h => c (UScalar.eq_of_val_eq (by simpa using h))
    step as ⟨g, eg⟩
    rw [List.getElem?_eq_getElem (by omega), ← eg] at hr
    obtain ⟨v, γ, ev, hγ, er⟩ := hr
    simp only [party.rounding_of, ev, vec_clone, bind_tc_ok]
    step as ⟨gs1, e1⟩
    step with first_attempt_spec s ν hv hν as ⟨a, ea⟩
    step with lower_attempts_spec mu o given hh as ⟨b, eb⟩
    refine ⟨?_, by simp [e1], fun _ => ⟨v, e1, γ, er, hγ⟩⟩
    rw [eb, er, ea, ← all_words (hv.least_lt hν).le]
    simp only [Option.isSome_some, true_and]
    exact forall₂_congr fun x _ => told_mem hl ⟨rfl, rfl⟩

theorem needed_spec (R : Runs O) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (s : link.Session) (mu : Std.Array U8 64#usize)
    (given : Slice link.Given) {l : List Offered} (hl : List.Forall₂ IsOffered given.val l) (hv : (listing s).Valid)
    (he : e.val = (listing s).E₁ ∨ e.val = (listing s).E₂) : party.needed_facts k s mu given ⦃ r =>
      Gives r (K.Z.needed (bytes mu.val) (listing s) e l) fun gs _ => List.Forall₂ (Rounded l) gs.val (listing s).nonces ⦄ := by
  obtain ⟨ll, hg⟩ := List.forall₂_iff_get.1 hl
  have me := hk.me.1
  obtain ⟨a, b, eo, -⟩ := others_two hv he
  have n64 : (listing s).nonces.length ≤ 64 := (List.dedup_sublist _).length_le.trans (by simpa using hv.length_le)
  unfold party.needed_facts
  step with others_of_spec s k.me (by rw [me, eo]; rfl) as ⟨o, ho⟩
  rw [me] at ho
  have hs (j : ℕ) (hj : j < given.val.length) := holds_spec R hm hk mu o hv he ho given.val[j] (l[j]'(ll ▸ hj)) (hg j hj _)
  step with all_hold_spec mu o given (fun j => ∀ hj : j < l.length, K.Z.Holds (bytes mu.val) (listing s) e l[j])
    (fun j hj => spec_mono (hs j hj) fun b hb => by rw [hb]; exact ⟨fun h _ => h, fun h => h _⟩) as ⟨c, ec⟩
  have ec : c = true ↔ ∀ x ∈ l, K.Z.Holds (bytes mu.val) (listing s) e x := by
    rw [ec, List.forall_mem_iff_getElem, ll]; exact ⟨fun h j hj => h j hj hj, fun h j _ hj => h j hj⟩
  split
  swap
  · rename_i c0
    exact (spec_ok _).2 (by rw [Seals.needed, if_neg fun h => c0 (ec.2 h.1)]; rfl)
  rename_i c0
  have hh : ∀ g ∈ given.val, party.holds k mu o g = ok true := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨b, eb, h⟩ := spec_imp_exists (hs j hj)
    rw [eb, h.2 (ec.1 c0 _ (List.getElem_mem _))]
  step as ⟨listed, el⟩
  have ln : listed.val.length = (listing s).nonces.length := by rw [← el, nats_length]
  unfold party.needed_facts_loop
  refine spec_bind (index_loop _ (fun j (x : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
    (x.2 = true ↔ ∀ ν ∈ (listing s).nonces.take j, (Seals.rounding l ν).isSome ∧
      ∀ a < (listing s).least ν, .low ν a ∈ l.map (·.fact)) ∧ x.1.val.length ≤ j ∧
    (x.2 = true → List.Forall₂ (Rounded l) x.1.val ((listing s).nonces.take j)))
    (fun x => (x.2 = true ↔ ∀ ν ∈ (listing s).nonces, (Seals.rounding l ν).isSome ∧
      ∀ a < (listing s).least ν, .low ν a ∈ l.map (·.fact)) ∧
      (x.2 = true → List.Forall₂ (Rounded l) x.1.val (listing s).nonces)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨gs, z⟩ hi en ⟨h1, h2, h3⟩
    have hi : i.val < (listing s).nonces.length := by simpa [ln] using hi
    dsimp only at h1 h2 h3
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [party.needed_facts_loop.body, vec_wipe, en, bind_tc_ok, Option.toList_some, List.forall_mem_append, List.forall_mem_singleton,
      ← h1]
    split
    · rename_i cz
      step as ⟨ν, eν⟩
      have eν : ν.val = (listing s).nonces[i.val] := by simp [← el, eν, nats]
      step with nonce_facts_spec s mu o given hh hl hv ν (eν ▸ List.getElem_mem _) gs (by omega) as ⟨z', gs', g1, g2, g3⟩
      refine ⟨_, rfl, by rw [g1, eν]; simp [cz], by dsimp only; omega, fun hz => ?_⟩
      obtain ⟨v, ev, hr⟩ := g3 hz
      exact ev ▸ List.rel_append (h3 cz) (.cons (eν ▸ hr) .nil)
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*], by dsimp only; omega, by simp⟩
  · rintro it it' ⟨gs, z⟩ en ⟨h1, -, h3⟩
    simp only [party.needed_facts_loop.body, vec_wipe, en, bind_tc_ok]
    rw [List.take_of_length_le (by simp [ln])] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩
  rintro ⟨gs, z⟩ ⟨h1, h3⟩
  dsimp only at h1 h3
  simp only [Std.uncurry_apply_pair]
  split
  swap
  · rename_i c1
    exact (spec_ok _).2 (by rw [Seals.needed, if_neg fun h => c1 (h1.2 h.2.1)]; rfl)
  rename_i c1
  have ne : (listing s).nonces ≠ [] := by
    have := hv.2.2.2.2.2.2.2.1
    simpa [Listing.nonces] using this
  step with lower_nonces_spec mu o given hh listed.deref (by simpa [← List.length_pos_iff, ln] using ne) as ⟨d, ed⟩
  have ed : d = true ↔ ∀ ν < (listing s).nonces.getLast!, ν ∉ (listing s).nonces → .high ν ∈ l.map (·.fact) := by
    have lt : (listing s).nonces.getLast! < 1024 := hv.nonce_lt (by
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast ne]; exact List.getLast_mem ne)
    rw [ed, deref_val, el, ← all_words lt.le]
    refine forall₂_congr fun x _ => imp_congr (not_congr ?_) (told_mem hl rfl)
    rw [← el]
    exact ⟨List.mem_map_of_mem, fun h => by
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 h; exact UScalar.eq_of_val_eq ey ▸ hy⟩
  split
  · rename_i c2
    exact (spec_ok _).2 (by rw [Seals.needed, if_pos ⟨ec.1 c0, h1.1 c1, ed.1 c2⟩]; exact h3 c1)
  · rename_i c2
    exact (spec_ok _).2 (by rw [Seals.needed, if_neg fun h => c2 (ed.2 h.2.2)]; rfl)

end Refine.Stateless
