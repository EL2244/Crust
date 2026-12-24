import Refine.NunatakCores.Statement.KeyHost
import Refine.NunatakCores.Proof.Keygen.Values
import Refine.NunatakCores.Proof.Keygen.Facts
/-! # The coordinator of a key generation -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

theorem put_there {p : Option Public} {v : Vec} (hv : v.There) {y : ℕ → Vec} {u : ℕ} (h : (y u).There ∨ p.map (·.val) = some u) :
    (put p v y u).There := by
  cases p with
  | none => simpa [put] using h
  | some p =>
    simp only [put, Option.elim, Function.update]
    split_ifs with c
    · subst c; exact hv
    · exact h.resolve_right fun e => c (by simpa using e.symm)
theorem sumOf_there {ring : Ring} {count : ℕ} {l : List Bytes} {v : Vec} (hr : RingOk ring) (h : sumOf ring count l = some v) : v.There := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have all : ∀ x ∈ a, x.Has ring count := by
    clear h
    intro x hx
    induction l generalizing a with
    | nil => simp at ha; simp [ha] at hx
    | cons b l ih =>
      rw [List.mapM_cons] at ha
      obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨z, hz, ha⟩ := Option.bind_eq_some_iff.1 ha
      cases ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact has_of_decode hr hy
      · exact ih z hz hx
  have : ∀ (a : List Vec) (s : Vec), s.Has ring count → (∀ x ∈ a, x.Has ring count) → (a.foldl Vec.add s).Has ring count := by
    intro a
    induction a with
    | nil => exact fun _ h _ => h
    | cons x a ih => exact fun s hs h => ih _ (hs.add (h x (by simp))) fun y hy => h y (by simp [hy])
  exact (this a _ (Vec.has_zero ..) all).there
theorem answer_there {P : Plan} (ok : Plain P) {r i : ℕ} {m : List Bytes} {a : Answer} (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
    (hi : i < (places P r).length) (h : answer P r m i = some a) {y : ℕ → Vec} {u : ℕ} : let s := step P (places P r)[i]!
    (y u).There ∨ s.kind = .Open ∧ s.mask = none ∧ s.public.map (·.val) = some u → (a.keep y u).There := by
  intro s hy
  have hs : (places P r)[i]! < P.steps.val.length := by
    rw [getElem!_pos (places P r) i hi]; exact ((ok.mem_places h1 h2).1 (List.getElem_mem hi)).1
  unfold answer at h
  dsimp only at h
  split at h
  · rename_i k e
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h
    refine put_there (by simp [Batch.residuesOf, Vec.There]) (.inl (put_there (by simp [Vec.There]) (.inl (hy.resolve_right fun c => ?_))))
    exact nomatch e.symm.trans c.1
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    have tv : v.There := by
      split_ifs at hv
      · cases hv; unfold unpacked; dsimp only; (repeat' split) <;> simp [Vec.There, numbersOf]
      · exact sumOf_there (ok.sized hs).ring hv
    dsimp only
    split_ifs with c
    · exact put_there tv (hy.imp_right (·.2.2))
    · exact hy.resolve_right fun e => c e.2.1
theorem fold_there {l : List Answer} {u : ℕ} (h : ∀ a ∈ l, ∀ y, (y u).There → (a.keep y u).There) {y : ℕ → Vec}
    (hy : (y u).There ∨ ∃ a ∈ l, ∀ y, (a.keep y u).There) : (l.foldl (fun y a => a.keep y) y u).There := by
  induction l generalizing y with
  | nil => simpa using hy
  | cons a l ih =>
    refine ih (fun b hb => h b (by simp [hb])) ?_
    rcases hy with hy | ⟨b, hb, e⟩
    · exact .inl (h a (by simp) y hy)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact .inl (e y)
      · exact .inr ⟨b, hb, e⟩
/-- A vector that opens in round t is there once the coordinator has passed this round. -/
theorem coordinate_there {P : Plan} (ok : Plain P) {u count t : ℕ} {ring : Ring} (h : OpenAt P u ring count t) {c : Coordinator}
    (hc : ∀ r ∈ c.next, t < r → (c.publics u).There) (m : List Bytes) :
    ∀ r ∈ (coordinate P c m).2.next, t < r → ((coordinate P c m).2.publics u).There := by
  obtain ⟨-, p, hp, hk, hm, hu, ht⟩ := h
  have round := ok.steps p hp
  unfold coordinate
  split
  · exact hc
  rename_i r hr
  dsimp only
  generalize unsealed P r c.g m = m' at *
  split_ifs with c1 c2 c3
  · exact hc
  · intro r' e lt
    cases e
    dsimp only
    clear c1 m
    rename' m' => m
    have mem {a : Answer} (ha : a ∈ answers P r m) : ∃ i < (places P r).length, answer P r m i = some a := by
      unfold answers at ha
      rw [if_pos c3.1] at ha
      obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 ha
      exact ⟨i, List.mem_range.1 ((List.takeWhile_sublist _).subset hi), e⟩
    refine fold_there (fun a ha y hy => ?_) ?_
    · obtain ⟨i, hi, e⟩ := mem ha
      exact answer_there ok c2.1 c2.2 hi e (.inl hy)
    by_cases c : t < r
    · exact .inl (hc r hr c)
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((ok.mem_places c2.1 c2.2).2 ⟨hp, by omega⟩)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (c3.2.1 i hi)
    refine .inr ⟨a, ?_, fun y => answer_there ok c2.1 c2.2 hi ha (.inr (by rw [getElem!_pos _ i hi, e]; exact ⟨hk, hm, hu⟩))⟩
    unfold answers
    rw [if_pos c3.1, List.takeWhile_eq_self_iff.2 fun j hj => c3.2.1 j (List.mem_range.1 hj)]
    exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, ha⟩
  · intro r' e; cases e
  all_goals
    intro r' e lt
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    refine hc r hr ?_
    have := round.2.2.2.1
    have := round.2.2.2.2.1
    omega

theorem salts_loop (m : Slice (alloc.vec.Vec U8)) (n : Usize) (v : alloc.vec.Vec (Array U8 64#usize)) (hm : m.val.length = n.val)
    (hv : v.val.length = n.val) : keygen.Host.round_loop ⟨0#usize, n⟩ m v true ⦃ w b => (b = true ↔ ∀ x ∈ owned m.val, x.length = 64) ∧
      (b = true → w.val.map (fun s => bytes s.val) = owned m.val) ⦄ := by
  unfold keygen.Host.round_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 64#usize) × Bool) => x.1.val.length = n.val ∧
    (x.2 = true ↔ ∀ y ∈ (owned m.val).take k, y.length = 64) ∧
    (x.2 = true → (x.1.val.map fun s => bytes s.val).take k = (owned m.val).take k)) _ _ _ _ (by simp) ⟨hv, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨w, b⟩ hi e ⟨I1, I2, I3⟩
    dsimp only at I1 I2 I3
    have hi' : i.val < (owned m.val).length := by simp [owned]; omega
    have oi : (owned m.val)[i.val] = bytes (m.val[i.val]'(by omega)).val := by simp [owned]
    simp only [keygen.Host.round_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    split
    · rename_i c
      have c : b = true ∧ x.val.length = 64 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        exact ⟨c.1, by simpa using congrArg UScalar.val c.2⟩
      step as ⟨a, back, ha, hback⟩
      step as ⟨s, back2, hs, hback2⟩
      step as ⟨y, hy⟩
      have la : a.val.length = 64 := a.property
      have ly : y.val.length = 64 := by rw [hy, ← hx]; exact c.2
      step with core.slice.Slice.copy_from_slice.step_spec _ s y.deref (by show s.val.length = y.deref.val.length; rw [hs, la, deref_val, ly])
        as ⟨z, hz⟩
      have ez : bytes (back2 z).val = (owned m.val)[i.val] := by
        rw [hback2, hz, Array.from_slice_val _ _ (by simpa using ly), deref_val, oi, hy]
      refine ⟨_, rfl, by simp [hback, I1], ⟨fun _ y hy => ?_, fun _ => rfl⟩, fun _ => ?_⟩
      · rw [List.take_add_one, List.getElem?_eq_getElem hi', List.mem_append] at hy
        rcases hy with hy | hy
        · exact I2.1 c.1 y hy
        · rw [List.mem_singleton.1 hy, ← ez]; simp
      · dsimp only
        rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, List.take_add_one, List.take_add_one, List.take_set_of_le le_rfl, I3 c.1,
          List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem hi', ez]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, I1, ⟨fun h => Bool.noConfusion h, fun h => ?_⟩, fun h => Bool.noConfusion h⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi'] at h
      have h1 := I2.2 fun y hy => h y (List.mem_append_left _ hy)
      have h2 := h _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [oi, bytes_length, ← hx] at h2
      exact absurd (by rw [h1, Bool.true_and, decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simpa using h2)) c
  · rintro it it' ⟨w, b⟩ e ⟨I1, I2, I3⟩
    dsimp only at I1 I2 I3
    simp only [keygen.Host.round_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    have lo : (owned m.val).length ≤ n.val := by simp [owned]; omega
    rw [List.take_of_length_le lo] at I2 I3
    rw [List.take_of_length_le (by simp; omega)] at I3
    exact ⟨_, rfl, I2, I3⟩

theorem Planned.facts {p t P L} (h : Planned p t P L) : Facts p t P (names L) := h.2.2.2 ▸ Keygen.facts h.1 h.2.1 h.2.2.1
theorem all_spec (n : Usize) (h : n.val ≤ 31) {β : Type} {f : U32 → Result β} {post : β → Prop}
    (hf : ∀ x : U32, x.val = 2 ^ n.val - 1 → f x ⦃ post ⦄) : (do let i ← 1#u32 <<< n; let j ← i - 1#u32; f j) ⦃ post ⦄ := by
  have lt : 2 ^ n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pos : 0 < 2 ^ n.val := by positivity
  step as ⟨i, hi⟩
  have : i.val = 2 ^ n.val := by rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using lt)]
  step as ⟨j, hj⟩
  exact hf j (by omega)

variable (W : Words64) (R : Batch.Relays) {h : keygen.Host} {P : Plan} {x : Host} (H : Hosts h P x) (ok : Plain P)
include W R H ok
theorem host_round (m : Slice (alloc.vec.Vec U8)) : keygen.Host.round h m ⦃ r h' =>
    Matches (fun a b => owned a.val = b) r (hosts h P x (owned m.val)).1 ∧ Hosts h' P (hosts h P x (owned m.val)).2 ∧
    h'.profile = h.profile ∧ h'.terms = h.terms ∧ h'.setup = h.setup ∧ h'.layout = h.layout ⦄ := by
  obtain ⟨b, c⟩ := x
  obtain ⟨⟨pl, hp⟩, hr, ho⟩ := H
  have F := pl.facts
  have n31 : h.terms.n.val ≤ 31 := F.terms.2.2.2.1
  have big := umax W
  dsimp only at hp hr ho
  unfold keygen.Host.round hosts
  cases c with
  | some c =>
    obtain ⟨r, er, hr⟩ : ∃ r, h.relay = some r ∧ Coordinates P r c := by
      cases e : h.relay <;> rw [e] at hr <;> cases hr
      exact ⟨_, rfl, ‹_›⟩
    simp only [er]
    refine spec_bind (((R W P ok).2 r c hr).1 m) fun ⟨o, r'⟩ ⟨h1, h2⟩ => ?_
    have t1 := coordinate_there ok F.rho (c := c) (fun r e => (ho c rfl r e).1) (owned m.val)
    have t2 := coordinate_there ok F.t (c := c) (fun r e => (ho c rfl r e).2) (owned m.val)
    generalize coordinate P c (owned m.val) = a at h1 h2 t1 t2
    obtain ⟨e, c'⟩ := a
    cases o <;> cases e <;> try exact h1.elim
    · simp only [Std.uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
      exact ⟨h1, ⟨⟨pl, hp⟩, .some h2, fun c e r hr => by cases e; exact ⟨t1 r hr, t2 r hr⟩⟩, rfl, rfl, rfl, rfl⟩
    · simp only [Std.uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, if_true, spec_ok]
      exact ⟨h1, ⟨⟨pl, hp⟩, .none, fun c e => nomatch e⟩, rfl, rfl, rfl, rfl⟩
  | none =>
    have er : h.relay = none := by cases e : h.relay <;> rw [e] at hr <;> cases hr
    have gone : Hosts { h with plan := none } P (false, none) := ⟨⟨pl, rfl⟩, er ▸ .none, fun c e => nomatch e⟩
    simp only [er, hp]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok,
        Roots.branch_err, Roots.residual, true_or, if_true, spec_ok]
      exact ⟨rfl, er ▸ gone, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [if_true, core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok, Roots.branch_ok,
        Bool.true_eq_false, false_or]
      have lo : (owned m.val).length = m.val.length := by simp [owned]
      split
      · rename_i c
        have c : m.val.length ≠ h.terms.n.val := by simpa [bne_iff_ne] using c
        rw [if_pos (by omega)]
        exact (spec_ok _).2 ⟨rfl, er ▸ gone, rfl, rfl, rfl, rfl⟩
      rename_i c
      have c : m.val.length = h.terms.n.val := by simpa [bne_iff_ne] using c
      rw [if_neg (by omega)]
      refine spec_bind (fromElem_spec _ _ (array_clone _) _) fun v hv => ?_
      refine spec_bind (salts_loop m _ v c (by simp [hv])) fun ⟨w, g⟩ ⟨h1, h2⟩ => ?_
      cases g with
      | false =>
        rw [if_pos (by by_contra e; push Not at e; exact Bool.noConfusion (h1.2 e))]
        simp only [Std.uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨rfl, er ▸ gone, rfl, rfl, rfl, rfl⟩
      | true =>
        rw [if_neg (by push Not; exact h1.1 rfl)]
        simp only [Std.uncurry_apply_pair, if_true]
        have h2 := h2 rfl
        have lw : w.val.length = h.terms.n.val := by simpa [lo, c] using congrArg List.length h2
        step with stand_in_spec _ _ pl.1 F.terms.2 as ⟨kid, hkid⟩
        refine all_spec _ n31 fun a ha => ?_
        step as ⟨s, hs⟩
        have rb : requestBytes ⟨kid, h.setup, a, 0#u32, alloc.vec.Vec.new U8, w⟩ = asked h (owned m.val) := by
          simp [requestBytes, asked, hkid, ha, h2]
        step as ⟨id, hid⟩
        refine spec_bind ((R W P ok).1 id) fun r hr => ?_
        step as ⟨e, he⟩
        refine spec_bind (fromElem_spec _ _ (vec_clone _) _) fun out hout => (spec_ok _).2 ⟨?_, ⟨⟨pl, rfl⟩, .some ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
        · show owned out.val = _
          rw [hout, owned, List.map_replicate, he, rb]
        · rwa [hid, rid, nameInput, rb, hs, show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty], List.append_nil] at hr
        · rintro _ ⟨⟩ _ ⟨⟩; omega

theorem host_group : keygen.Host.group h ⦃ r => match r with
    | some g => ∃ c ∈ x.2, c.next = some (rounds P + 2) ∧
        IsGroup h.profile h.terms c.g (c.publics h.layout.rho.val) (c.publics h.layout.t.2.val) g
    | none => ∀ c ∈ x.2, c.next = some (rounds P + 2) → expandA ml65 real used (seed (c.publics h.layout.rho.val)) = none ⦄ := by
  obtain ⟨b, c⟩ := x
  obtain ⟨⟨pl, hp⟩, hr, ho⟩ := H
  have F := pl.facts
  dsimp only at hr ho
  unfold keygen.Host.group
  cases hr' : h.relay <;> rw [hr'] at hr <;> cases hr
  · exact (spec_ok _).2 fun c e => nomatch e
  rename_i r c hr
  obtain ⟨-, h1, -, h2, h3⟩ := (R W P ok).2 r c hr
  refine spec_bind h1 fun e he => ?_
  split
  · rename_i c1
    have nx := he.1 c1
    have r4 : 4 ≤ rounds P := by
      obtain ⟨-, i, hi, -, -, -, e⟩ := F.t
      exact e ▸ (ok.steps i hi).2.2.2.2.1
    obtain ⟨t1, t2⟩ := ho c rfl _ nx
    obtain ⟨a1, a2, a3, -⟩ : IsShown P h.layout.rho.val .Bit 256 := F.rho.1
    obtain ⟨b1, b2, b3, b4⟩ : IsShown P h.layout.t.2.val .Residue 1536 := F.t.1
    refine spec_bind (h3 _ a1).2.1 fun w hw => ?_
    rw [if_pos ⟨a2, t1 (by omega)⟩, a3] at hw
    refine spec_bind (h3 _ b1).1 fun v hv => ?_
    obtain ⟨rv, ev⟩ := (hr.publics.at b1 b4).asQ b2 hv
    refine spec_bind h2 fun d hd => ?_
    have has := ((hr.publics.at b1 b4).has (t2 (by omega))).2
    rw [b2, b3] at has
    refine spec_mono (group_spec _ _ d w v pl.1 ok.degree hw (by simpa [has.2] using congrArg List.length ev) rv ev) fun g hg => ?_
    cases g with
    | none => rintro _ ⟨⟩ _; exact hg
    | some g => exact ⟨c, rfl, nx, hd ▸ hg.1⟩
  · rename_i c1
    exact (spec_ok _).2 fun c' e nx => by cases e; exact absurd (he.2 nx) c1

end Refine.NunatakCores.Keygen
