import Refine.Nilas.Statement.Coordinator
import Refine.Nilas.Proof.Vector
/-! # The coordinator's handling of replies: the first party to blame, lengths, and replies joined or unpacked -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

/-! ## The group of a key -/

theorem differs_eq (x : coordinator.Origin) (grp : list.Group) : x.differs grp = ok (decide (Other grp x)) := by
  unfold coordinator.Origin.differs Other
  simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
  split <;> simp [*]
theorem Other.differs {x grp} (h : Other grp x) : x.differs grp = ok true := by rw [differs_eq, decide_eq_true h]
section
variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {grp : list.Group}
theorem HoldsOrigin.same {x} (h : HoldsOrigin O set P L x) (hG : GroupIs O grp P L set) : x.differs grp = ok false := by
  obtain ⟨-, -, -, -, -, -, -, -, hh, -, -, -, -, -, -, hρ, -⟩ := hG
  have a : grp.list.hash = x.list := Std.Array.ext _ _ ((fixed_inj grp.list.hash.property x.list.property).1 (hh.trans h.1.symm))
  have b : grp.basis.rho = x.rho := Std.Array.ext _ _ ((fixed_inj grp.basis.rho.property x.rho.property).1 (hρ.trans h.2.symm))
  rw [differs_eq, decide_eq_false fun c => c.elim (· a) (· b)]
theorem HoldsOpening.same {x o} (h : HoldsOpening O set P L x o) (hG : GroupIs O grp P L set) :
    x.origin.differs grp = ok false := h.2.2.2.2.2.2.2.2.2.2.2.same hG
theorem HoldsKey.same {x k} (h : HoldsKey O set P L x k) (hG : GroupIs O grp P L set) :
    x.origin.differs grp = ok false := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.same hG
end

/-! ## The first party to blame -/

/-- The party at the first place below `k` that fails the test. -/
def firstAt (S : List ℕ) (good : ℕ → Prop) (k : ℕ) : Option ℕ :=
  ((List.range k).find? fun j => ¬ good j).map (S[·]!)

@[simp] theorem firstAt_zero (S : List ℕ) (good : ℕ → Prop) : firstAt S good 0 = none := rfl

theorem firstAt_eq_none {S : List ℕ} {good : ℕ → Prop} {k : ℕ} : firstAt S good k = none ↔ ∀ j < k, good j := by
  simp [firstAt]

theorem firstAt_congr (S : List ℕ) {good good' : ℕ → Prop} {k : ℕ} (h : ∀ j < k, good j ↔ good' j) :
    firstAt S good k = firstAt S good' k := by
  unfold firstAt
  congr 1
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.find?_append, List.find?_append, ih fun j hj => h j (by omega)]
    simp [List.find?_cons, h k (by omega)]

theorem firstBad_eq {α : Type} [Inhabited α] (S : List ℕ) (xs : List α) (good : ℕ → α → Prop) (h : xs.length = S.length) :
    Nilas.firstBad S xs good = firstAt S (fun j => good j xs[j]!) S.length := by
  have e : (S.zip xs).zipIdx = (List.range S.length).map fun j => ((S[j]!, xs[j]!), j) := by
    refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
    have hj : j < S.length := by simpa using h2
    simp [hj, h ▸ hj]
  rw [Nilas.firstBad, e, List.find?_map, Option.map_map]
  rfl

/-- One turn of a loop that keeps the first party to blame. -/
theorem first_spec {S : List ℕ} {good : ℕ → Prop} {k : ℕ} {bad : Option U8} (b : Bool) (p : U8)
    (h : bad.map (·.val) = firstAt S good k) (hb : b = true ↔ good k) (hp : p.val = S[k]!) :
    coordinator.first bad b p ⦃ r => r.map (·.val) = firstAt S good (k + 1) ⦄ := by
  unfold coordinator.first
  rw [firstAt, List.range_succ, List.find?_append, Option.map_or, ← firstAt, ← h]
  rcases bad with _ | a
  · by_cases c : good k
    · simp [core.option.Option.is_none, hb.2 c, c]
    · have : b = false := by simpa using fun e => c (hb.1 e)
      simp [core.option.Option.is_none, this, c, hp]
  · simp [core.option.Option.is_none]

theorem refuses_own {β : Type} {why : Abort} {k : Nilas.Abort} (h : abortOf why = some k) :
    Refuses (β := β) (.Err ⟨none, why⟩) (Nilas.unblamed k) := ⟨_, rfl, rfl, h⟩
theorem refuses_blame {β : Type} {why : Abort} {k : Nilas.Abort} {p : U8} {n : ℕ} (hp : p.val = n)
    (h : abortOf why = some k) : Refuses (β := β) (.Err ⟨some p, why⟩) (Nilas.blame n k) := ⟨_, rfl, congrArg some hp, h⟩

theorem own_eq (why : Abort) : coordinator.own why = ok ⟨none, why⟩ := rfl
theorem blame_eq (p : U8) (why : Abort) : coordinator.blame p why = ok ⟨some p, why⟩ := rfl
theorem unless_none {T : Type} (why : Abort) (v : T) : coordinator.unless none why v = ok (.Ok v) := rfl
theorem unless_some {T : Type} (p : U8) (why : Abort) (v : T) :
    coordinator.unless (some p) why v = ok (.Err ⟨some p, why⟩) := by simp [coordinator.unless, blame_eq]
theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem residual_eq (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-! ## Replies -/

@[simp] theorem replies_length (v : Slice (alloc.vec.Vec U8)) : (replies v).length = v.val.length := by simp [replies]
theorem replies_get (v : Slice (alloc.vec.Vec U8)) {j : ℕ} (h : j < v.val.length) : (replies v)[j]! = bytes v.val[j].val := by
  simp [replies, h]
theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) {m : ℕ} (h : m < l.length) : (nats l)[m]! = l[m].val := by
  simp [nats, h]

theorem lengthsOf_ok {S : List ℕ} {xs : List Bytes} {len : ℕ} :
    lengthsOf S xs len = .ok () ↔ xs.length = S.length ∧ ∀ x ∈ xs, x.length = len := by
  unfold lengthsOf
  by_cases c : xs.length = S.length
  · rw [if_neg (not_not.2 c), firstBad_eq _ _ _ c]
    rcases e : firstAt S (fun j => xs[j]!.length = len) S.length with _ | p
    · refine iff_of_true rfl ⟨c, fun x hx => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simpa [hj] using firstAt_eq_none.1 e j (by omega)
    · refine iff_of_false (by simp) fun h => ?_
      have : firstAt S (fun j => xs[j]!.length = len) S.length = none := firstAt_eq_none.2 fun j hj => by
        rw [getElem!_pos xs j (by omega)]; exact h.2 _ (List.getElem_mem _)
      rw [this] at e; cases e
  · simp [c]

@[step] theorem lengths_spec (S : Slice U8) (v : Slice (alloc.vec.Vec U8)) (len : Usize) :
    coordinator.lengths S v len ⦃ r => match lengthsOf (nats S.val) (replies v) len.val with
      | .error f => Refuses r f
      | .ok () => r = .Ok S.len ⦄ := by
  unfold coordinator.lengths lengthsOf
  dsimp only
  split
  · rw [if_pos (by simp; scalar_tac)]
    simp only [own_eq, bind_tc_ok, spec_ok]
    exact refuses_own rfl
  have hl : v.val.length = S.val.length := by scalar_tac
  rw [if_neg (by simp [hl]), firstBad_eq _ _ _ (by simp [hl])]
  have loop_ : coordinator.lengths_loop ⟨0#usize, S.len⟩ S v len none ⦃ r =>
      r.map (·.val) = firstAt (nats S.val) (fun j => (replies v)[j]!.length = len.val) S.val.length ⦄ := by
    unfold coordinator.lengths_loop
    refine index_loop _ (fun k (b : Option U8) =>
      b.map (·.val) = firstAt (nats S.val) (fun j => (replies v)[j]!.length = len.val) k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' b hk e hI
      replace hk : k.val < S.val.length := by simpa using hk
      dsimp only
      unfold coordinator.lengths_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨p, hp⟩
      apply spec_bind (first_spec _ p hI ?_ (by rw [nats_at _ hk, hp]))
      · intro r hr
        exact (spec_ok _).2 ⟨_, rfl, hr⟩
      · rw [replies_get _ (by omega), ← hx, bytes_length, decide_eq_true_iff]
        scalar_tac
    · intro it it' b e hI
      dsimp only
      unfold coordinator.lengths_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
  apply spec_bind loop_
  intro b hb
  rw [nats_length, ← hb]
  rcases b with _ | p
  · exact (spec_ok _).2 rfl
  · rw [unless_some]; exact (spec_ok _).2 (refuses_blame rfl rfl)

/-- The test of lengths and the `?` after it: a fault leaves at once, and else the step goes on with the count. -/
theorem after_lengths {β : Type} (S : Slice U8) (v : Slice (alloc.vec.Vec U8)) (len : Usize)
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible coordinator.Fault) Usize → Result β)
    (post : β → Prop)
    (bad : ∀ e g, lengthsOf (nats S.val) (replies v) len.val = .error g → FaultIs e g → f (.Break (.Err e)) ⦃ post ⦄)
    (good : lengthsOf (nats S.val) (replies v) len.val = .ok () → v.val.length = S.val.length →
      (∀ x ∈ v.val, x.val.length = len.val) → f (.Continue S.len) ⦃ post ⦄) :
    (do let r ← coordinator.lengths S v len
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        f cf) ⦃ post ⦄ := by
  apply spec_bind (lengths_spec S v len)
  intro r hr
  rcases e : lengthsOf (nats S.val) (replies v) len.val with g | ⟨⟨⟩⟩ <;> rw [e] at hr
  · obtain ⟨x, rfl, hx⟩ := hr
    rw [branch_err, bind_tc_ok]
    exact bad x g e hx
  · obtain rfl : r = .Ok S.len := hr
    rw [branch_ok, bind_tc_ok]
    obtain ⟨h1, h2⟩ := lengthsOf_ok.1 e
    exact good e (by simpa using h1) fun x hx => by simpa using h2 (bytes x.val) (List.mem_map_of_mem hx)

@[step] theorem joined_spec (v : Slice (alloc.vec.Vec U8)) (len : Usize) (h : ∀ x ∈ v.val, len.val ≤ x.val.length)
    (hm : len.val * v.val.length ≤ Usize.max) :
    coordinator.joined v len ⦃ r => r.val.length = len.val * v.val.length ∧
      bytes r.val = ((replies v).map (·.take len.val)).flatten ⦄ := by
  unfold coordinator.joined coordinator.joined_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec U8) => out.val.length = len.val * k ∧
    bytes out.val = (((replies v).take k).map (·.take len.val)).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hk e ⟨I1, I2⟩
    replace hk : k.val < v.val.length := by simpa using hk
    have hle : len.val * (k.val + 1) ≤ len.val * v.val.length := Nat.mul_le_mul_left _ hk
    rw [Nat.mul_succ] at hle
    dsimp only
    unfold coordinator.joined_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx' : len.val ≤ x.val.length := h x (hx ▸ List.getElem_mem _)
    step as ⟨s, hs, hs'⟩
    have hsl : s.val.length = len.val := by rw [hs]; simp; omega
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by rw [ho, List.length_append, I1, hsl, Nat.mul_succ], ?_⟩
    rw [ho, bytes_append, I2, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), hs, hx]
    simp [replies, bytes_take, List.slice]
  · rintro it it' out e hI
    dsimp only
    unfold coordinator.joined_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using hI⟩

@[step] theorem padded_spec (v : Slice (alloc.vec.Vec U8)) (b : U32) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 23)
    (h : ∀ x ∈ v.val, 64 + 192 * b.val ≤ x.val.length) :
    coordinator.padded v b ⦃ r => r.val.length = v.val.length ∧ ∀ j < v.val.length, Within (2 ^ b.val) 6 (r.val[j]!).val ∧
      ∀ i < 1536, nat (r.val[j]!).val i = field b.val ((replies v)[j]!.drop 64) i ⦄ := by
  have hv := v.property
  unfold coordinator.padded coordinator.padded_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec WordsK) => out.val.length = k ∧ ∀ j < k, Within (2 ^ b.val) 6 (out.val[j]!).val ∧
    ∀ i < 1536, nat (out.val[j]!).val i = field b.val ((replies v)[j]!.drop 64) i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hk e ⟨I1, I2⟩
    replace hk : k.val < v.val.length := by simpa using hk
    dsimp only
    unfold coordinator.padded_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx' := h x (hx ▸ List.getElem_mem _)
    apply spec_bind (get_vector_spec _ 64#usize b h1 h2 (by simpa using hx'))
    rintro a ⟨ha, ha'⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by simp [ho, I1], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [ho, List.getElem!_append_left _ _ _ (by omega)]
      exact I2 j c
    · have : o.val[k.val]! = a := by simp [ho, ← I1]
      rw [this, replies_get _ hk, ← hx]
      exact ⟨ha, by simpa using ha'⟩
  · rintro it it' out e hI
    dsimp only
    unfold coordinator.padded_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

/-! ## Joined replies as the model reads them -/

theorem flatten_fix (n : ℕ) (xs : List Bytes) (h : ∀ x ∈ xs, n ≤ x.length) :
    ((xs.map (fix n)).map List.ofFn).flatten = (xs.map (·.take n)).flatten := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have e : fix n x = fix n (x.take n) := by funext i; simp [fix, List.getD_eq_getElem?_getD]
  rw [Function.comp, e, ofFn_fix _ _ (by simp [h x hx])]

theorem digestsOf_joined (ds : List Dig) : digestsOf ds.length (joined ds) = ds := by
  have chunk : ∀ (l : List Dig) (j : ℕ) (hj : j < l.length), ((joined l).drop (64 * j)).take 64 = List.ofFn l[j] := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons a l ih =>
      intro j hj
      have e : joined (a :: l) = List.ofFn a ++ joined l := by simp [joined]
      rcases j with _ | j
      · rw [e, Nat.mul_zero, List.drop_zero, List.take_left' (by simp)]; rfl
      · rw [e, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (by simp), ih j (by simpa using hj)]; rfl
  refine List.ext_getElem (by simp [digestsOf]) fun j h1 h2 => ?_
  simp only [digestsOf, List.getElem_map, List.getElem_range, chunk ds j h2, fix_ofFn]

/-- The first 64 bytes of each reply, joined, are the digests of the decoded replies. -/
theorem digestsAre_joined {x : List U8} {xs : List Bytes} (h : ∀ y ∈ xs, 64 ≤ y.length) (hl : x.length = 64 * xs.length)
    (hx : bytes x = (xs.map (·.take 64)).flatten) : bytes x = joined (xs.map (fix 64)) ∧ DigestsAre x (xs.map (fix 64)) := by
  have e : bytes x = joined (xs.map (fix 64)) := by rw [hx, joined, flatten_fix 64 xs h]
  exact ⟨e, by simpa using hl, by rw [e, digestsOf_joined]⟩

/-- The digest at place `j` of the bytes is the model's digest at that place. -/
theorem DigestsAre.at {x : List U8} {ds : List Dig} (h : DigestsAre x ds) {j : ℕ} (hj : j < ds.length) (d : Dig) :
    fix 64 ((bytes x).drop (64 * j)) = d ↔ ds[j]? = some d := by
  have e : ds[j]? = some (fix 64 ((bytes x).drop (64 * j))) := by
    rw [← h.2, digestsOf, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    congr 1; funext i; simp [fix, List.getD_eq_getElem?_getD]
  rw [e, Option.some_inj]

end Refine.Nilas
