import Refine.Seed.Proof.Batch.Collide

/-! # Posts of a batch read back -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
open _root_.Seed.Phase hiding Tables Core Game

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

theorem out_inj {α β : Type} {a a' : α} {b b' : β} (h : some (a, some b) = some (a', some b')) : a = a' ∧ b = b' :=
  ⟨(Prod.mk.inj (Option.some.inj h)).1, Option.some.inj (Prod.mk.inj (Option.some.inj h)).2⟩
theorem out_none {α β : Type} {a a' : α} {b : β} (h : some (a, none) = some (a', some b)) : False := by
  cases (Prod.mk.inj (Option.some.inj h)).2

theorem width_pos (hk : keys st ≠ 0) : 0 < width st := Nat.div_pos (by omega) (by omega)

theorem slice_back {w : ℕ} (h0 : 0 < w) (hw : w ≤ width st) : ∀ z : Option (Columns st → F),
    (∀ y ∈ z, ∀ k, w ≤ k.val → y k = 0) → (unpackF (sliceBytes w z) w).map (columns st) = z
  | none, _ => congrArg _ (Params.unpackF_nil h0)
  | some y, hy => by rw [unpack_sliceBytes hw, Option.map_some, columns_take y (hy y rfl)]

theorem digIn_bytes (d : Dig) (rest : List ℕ) : digIn (Log.bytesOf d ++ rest) 0 = d :=
  Params.digIn_of fun n => by rw [Nat.zero_add]; exact Params.ofFn_at (fun i => (d i).val) rest n

section Back
variable {π' : Process} {r m' : Member F (types st)} {a : Dig} {s : List ℕ} {i : F}

theorem read_state (hM : activeOf st r = activeOf st m') (x : F → Option (Bool × Dig)) (hx : ∀ j ∉ activeOf st m', x j = none)
    (ps pt) : bodyOf H st π' r .state i ⟨a, ps, bodyBytes st π m' (.state x), s, pt, false⟩ = (.state x, none, none) := by
  obtain ⟨g, eb, hg⟩ : ∃ g, bodyBytes st π m' (.state x) = (rising (activeOf st m')).flatMap g ∧
      ∀ j, g j = match x j with
        | some (b, id) => (if b then 1 else 2) :: Log.bytesOf id
        | none => 0 :: List.replicate 48 0 := ⟨_, rfl, fun j => by dsimp only; rcases x j with _ | ⟨b, d⟩ <;> rfl⟩
  rw [eb]
  unfold bodyOf
  dsimp only
  rw [hM]
  generalize activeOf st m' = M at hx
  have c : ∀ j ∈ rising M, (g j).length = 49 := fun j _ => by
    rw [hg]; split
    · rw [List.length_cons, bytesOf_length]
    · rfl
  refine congrArg (fun y => (Body.state y, _, _)) (funext fun j => ?_)
  by_cases hj : j ∈ M
  · have hk := List.idxOf_lt_length_of_mem (mem_rising.2 hj)
    have at' {n : ℕ} (hn : n < 49) : ((rising M).flatMap g)[49 * (rising M).idxOf j + n]? = (g j)[n]? := by
      have := Params.chunk_at c [] hk hn
      rwa [List.append_nil, List.getElem_idxOf] at this
    have g0 : ((rising M).flatMap g)[49 * (rising M).idxOf j]? = (g j)[0]? := by
      have := at' (n := 0) (by omega)
      rwa [Nat.add_zero] at this
    have := hg j
    rcases e : x j with _ | ⟨b, d⟩ <;> rw [e] at this
    · rw [Params.getD_nat (g0.trans (congrArg (·[0]?) this)), if_neg (by simp)]
    · dsimp only at this
      rw [this] at g0 at'
      rw [Params.getD_nat g0, if_pos ⟨by rw [Params.flat_len c, rising_length], hj, by cases b <;> simp⟩,
        Params.digIn_of (d := d) fun n => by
          rw [Nat.add_assoc, at' (by omega), Nat.add_comm 1, List.getElem?_cons_succ]; exact Params.ofFn_at' _ n]
      cases b <;> rfl
  · rw [if_neg fun k => hj k.2.1, hx j hj]

theorem read_gather (wp : 0 < width st) (x ps pt) :
    bodyOf H st π' r .gather i ⟨a, ps, bodyBytes st π m' (.gather x), s, pt, false⟩ = (.gather x, none, none) := by
  unfold bodyOf bodyBytes
  rcases x with _ | ⟨d, z⟩
  · rfl
  · dsimp only [Option.map_some, Option.getD_some]
    rw [if_pos (by rw [List.length_append, bytesOf_length]; omega), digIn_bytes, List.drop_left' (bytesOf_length _),
      slice_back wp le_rfl _ fun _ _ k hk => absurd k.isLt (not_lt.2 hk)]

variable (H π π' r a s) in
/-- The post y of the state m' reads back. -/
def Returns (m' : Member F (types st)) (y : Post F (types st)) : Prop := ∀ step ∈ m'.last,
  (step = .gatherKeys → ranks (m'.squares.getD 0) ≠ []) →
  let parts := partsBytes st m' y
  let z := bodyOf H st π' r step π.me ⟨a, parts.map H.S.part, bodyBytes st π m' y.2.1, s, parts[π'.me - 1]?, false⟩
  z.1 = y.2.1 ∧ z.2.2 = y.2.2.2 π'.me ∧ (π'.me ≠ π.me → z.2.1 = y.2.2.1 π'.me)

theorem Returns.plain {step k b} (hl : m'.last = some step) (hp : partsBytes st m' (k, b, fun _ => none, fun _ => none) = [])
    (h : (step = .gatherKeys → ranks (m'.squares.getD 0) ≠ []) →
      bodyOf H st π' r step π.me ⟨a, [], bodyBytes st π m' b, s, none, false⟩ = (b, none, none)) :
    Returns H π π' r a s m' (k, b, fun _ => none, fun _ => none) := by
  intro step' hs hg
  obtain rfl : step = step' := Option.some.inj (hl.symm.trans hs)
  dsimp only
  rw [hp, List.map_nil, List.getElem?_nil, h hg]
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem returns_void {k} (hl : m'.last = some .decide) :
    Returns H π π' r a s m' (k, .decide none, fun _ => none, fun _ => none) :=
  .plain hl rfl fun _ => by unfold bodyOf; exact if_pos ⟨rfl, rfl⟩

theorem returns_follow {q e x y} (h : follow q e m x = some (m', some y)) : Returns H π π' r a s m' y := by
  unfold follow at h
  split at h
  · obtain ⟨rfl, rfl⟩ := out_inj h
    refine .plain rfl rfl fun _ => ?_
    unfold bodyOf
    refine (if_pos List.length_ofFn).trans ?_
    exact congrArg (fun y => (Body.reveal y, _, _)) (Params.keyIn_of fun n => by
      rw [Nat.zero_add]; exact Params.ofFn_at' (fun i => (seedOf q e m i).val) n)
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := out_inj h
      refine .plain rfl rfl fun _ => ?_
      unfold bodyOf bodyBytes
      dsimp only
      rw [unpackF_packF' List.length_ofFn, Option.map_some, Option.getD_some]
      exact congrArg (fun y => (Body.digits y, _, _)) (funext fun l => Params.getD_of (Params.ofFn_at' _ l))
    · exact (out_none h).elim
  · exact (out_none h).elim

theorem part_at (hs : SetupOk st) (h1 : (π'.me : F) ∈ activeOf st m') (h2 : π'.me ≤ st.n.val) {α : Type} (g : F → α) :
    ((parties st).map g)[π'.me - 1]? = some (g π'.me) := by
  have := Params.parties_getElem? hs (List.mem_toFinset.1 (active_sub m' h1))
  rw [val_cast (by have := hs.2.1; omega)] at this
  rw [List.getElem?_map, this]; rfl
end Back

/-- ReadsBack, on any state that keeps the invariant. -/
theorem reads_back_of : ∀ H st γ π π' c m t b m' y r a s, Ready H st → Admits st γ π c →
  Inv H st γ π c m t → next H st γ π m c t b = some (m', some y) → r.out = m'.out →
  (m'.went → r.squares = m'.squares) → (π'.me : F) ∈ activeOf st m' → π'.me ≤ st.n.val → ∀ step ∈ m'.last,
  (step = .gatherKeys → ranks (m'.squares.getD 0) ≠ []) →
  let parts := partsBytes st m' y
  let z := bodyOf H st π' r step π.me ⟨a, parts.map H.S.part, bodyBytes st π m' y.2.1, s, parts[π'.me - 1]?, false⟩
  z.1 = y.2.1 ∧ z.2.2 = y.2.2.2 π'.me ∧ (π'.me ≠ π.me → z.2.1 = y.2.2.1 π'.me) := by
  intro H st γ π π' c m t b m' y r a s hr ha h e ho hq h1 h2
  show Returns H π π' r a s m' y
  have hs := hr.2.1
  have ar := active_congr ho
  have wp := width_pos ha.2.2.2.2.2.2.2.2.2.2
  have pl := parties_length (st := st)
  have w := h.went
  unfold next at e
  rcases hl : m.last with _ | u
  · simp only [_root_.Seed.Phase.round, hl, _root_.Seed.Phase.join] at e
    split at e
    · obtain ⟨rfl, rfl⟩ := out_inj e
      exact .plain rfl rfl fun _ => by unfold bodyOf; exact if_pos (hr.2.2.2.1.1 _)
    · cases e
  rw [round_eq hl, noted_eq] at e
  rw [last_some hl] at w
  have hx : ∀ q n j ek, joinsIn q n (view (planOf H st γ m) m (inboxOf H st γ π m c t b)).1 j = some ek →
    j ∈ active q n ∧ ek.length = 1568 ∧ H.S.kemValid ek := fun q n j ek k => joinsIn_some k
  generalize (noted (planOf H st γ m) m (inboxOf H st γ π m c t b) u).seen = sn at e
  generalize (noted (planOf H st γ m) m (inboxOf H st γ π m c t b) u).twice = tw at e
  generalize (view (planOf H st γ m) m (inboxOf H st γ π m c t b)).1 = x at e hx
  generalize inboxOf H st γ π m c t b = x' at e
  have hA := many_of hs ha h.out
  have me := me_active hs ha h.out
  obtain ⟨wd, eq, ew⟩ : ∃ wd, planOf H st γ m = plan H st γ #(activeOf st m) wd ∧
    wd = if m.went then keysWidth (m.squares.getD 0) else width st := ⟨_, rfl, rfl⟩
  rw [eq] at e
  unfold stepOf at e
  split at e
  · exact returns_follow e
  cases u <;> simp only [number] at w <;> dsimp only at e
  · unfold deal at e
    split_ifs at e with k1 k2
    · obtain ⟨rfl, rfl⟩ := out_inj e; exact returns_void rfl
    · exact (out_none e).elim
    obtain ⟨rfl, rfl⟩ := out_inj e
    generalize hn : ({ m with seen := sn, twice := tw } : Member F (types st)) = n at k1 k2 h1 ar ⊢
    have an : activeOf st n = activeOf st m := by rw [← hn]; rfl
    have hJ : Joined H (activeOf st m) (joinsIn (plan H st γ #(activeOf st m) wd) n x) :=
      ⟨fun j => ⟨fun k => by
        obtain ⟨ek, e⟩ := Option.isSome_iff_exists.1 k
        rw [← an, ← active_eq n]; exact (hx _ _ _ _ e).1, fun k => by
        by_contra d; exact k1 ⟨j, by rw [active_eq, an]; exact k, by simpa using d⟩⟩, fun j ek e => (hx _ _ _ _ e).2⟩
    generalize joinsIn (plan H st γ #(activeOf st m) wd) n x = J at hJ h1 ar ⊢
    generalize hf : frameOf (plan H st γ #(activeOf st m) wd) { n with joins := some J } = fr
    have f1 : fr.active = activeOf st m := by rw [← hf, ← an]; exact active_eq ..
    have f2 : fr.joins = J := by rw [← hf]; rfl
    replace ar : activeOf st r = fr.active := ar.trans (an.trans f1.symm)
    replace h1 : (π'.me : F) ∈ fr.active := by rw [f1, ← an]; exact h1
    rw [← f1, ← f2] at hJ
    rw [← f1] at hA me ⊢
    intro step hs' _
    obtain rfl := Option.some.inj hs'
    have ea : activeOf st { n with joins := some J, last := some .deal } = fr.active := an.trans f1.symm
    dsimp only [partsBytes, bodyBytes]
    rw [ea, part_at (m' := r) hs (ar ▸ h1) h2, read_deal hs _ (dealing_fst _ hA _) (by rw [ar]; exact dealing_snd _ _) _
      (List.map_map ..) (by rw [ar]), ar]
    refine ⟨rfl, rfl, fun k => (parts_back _ hr.2.2.2.1 hs hA hJ h1 fun z => k ?_).2⟩
    have := congrArg ZMod.val z
    have := hs.2.1
    have := ha.2.2.2.2.2.2.1
    rwa [val_cast (by omega), show (env H st π).me = π.me from rfl, val_cast (by omega)] at *
  · obtain ⟨rfl, rfl⟩ := out_inj e
    refine .plain rfl rfl fun _ => read_state ar _ (fun j hj => ?_) _ _
    rw [receive, if_pos (by rw [active_eq]; exact hj)]; rfl
  · unfold spread at e
    split at e <;> obtain ⟨rfl, rfl⟩ := out_inj e
    swap
    · exact returns_void rfl
    rw [w] at ew
    obtain rfl : wd = width st := ew
    intro step hs' _
    obtain rfl := Option.some.inj hs'
    dsimp only [partsBytes, bodyBytes]
    rw [part_at hs h1 h2, active_eq]
    generalize maskedOf (F := F) (τ := types st) _ _ _ = z
    replace h1 : (π'.me : F) ∈ activeOf st { m with seen := sn, twice := tw } := h1
    have sub := active_sub { m with seen := sn, twice := tw }
    generalize activeOf st { m with seen := sn, twice := tw } = A at h1 sub ⊢
    unfold bodyOf
    dsimp only
    rw [if_neg (by rw [List.length_map, List.length_map, pl]; exact fun k => k rfl), List.map_map,
      Function.comp_def, digestsOf_map hs (slices_off sub z _)]
    rw [slices, if_pos h1, Option.map_some, unpack_sliceBytes le_rfl]
    exact ⟨by simp [plan], congrArg some (columns_take _ fun k hk => absurd k.isLt (not_lt.2 hk)), fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := out_inj e
    exact .plain rfl rfl fun _ => read_gather wp _ _ _
  · simp only [_root_.Seed.Phase.decide] at e
    split at e
    · obtain ⟨rfl, rfl⟩ := out_inj e
      refine .plain rfl rfl fun _ => ?_
      unfold bodyOf
      refine (if_neg fun k => ?_).trans ((if_pos ⟨rfl, bytesOf_length _⟩).trans ?_)
      · have := (congrArg List.length k.2).symm.trans (bytesOf_length _); cases this
      · exact congrArg (fun y => (Body.decide (some y), _, _)) 
          ((congrArg (digIn · 0) (List.append_nil _).symm).trans (digIn_bytes _ []))
    · split at e
      · exact returns_follow e
      · obtain ⟨rfl, rfl⟩ := out_inj e
        exact returns_void rfl
  · exact returns_follow e
  · unfold blame at e
    dsimp only at e
    split at e <;> exact (out_none e).elim
  · simp only [spreadKeys, Option.bind_eq_some_iff] at e
    obtain ⟨W, -, v, -, z, ez, e⟩ := e
    obtain ⟨rfl, rfl⟩ := out_inj e
    replace ez : m.squares = some z := ez
    replace hq : r.squares = some z := (hq w).trans ez
    rw [w, ez] at ew
    obtain rfl : wd = keysWidth z := ew
    cases (env H st π).tails with
    | none => exact .plain rfl rfl fun _ => rfl
    | some tl =>
    intro step hs' _
    obtain rfl := Option.some.inj hs'
    dsimp only [partsBytes, bodyBytes, Option.map_some, Option.getD_some]
    rw [part_at hs h1 h2, active_eq]
    replace h1 : (π'.me : F) ∈ activeOf st { m with seen := sn, twice := tw } := h1
    have sub := active_sub { m with seen := sn, twice := tw }
    generalize activeOf st { m with seen := sn, twice := tw } = A at h1 sub ⊢
    rw [ez, Option.getD_some]
    have zz := keys_zero (H := H) (γ := γ) #(activeOf st m) (keysWidth z) A z (W 0) (v, tl) π'.me
    generalize (plan H st γ _ _).lin z (W 0) (v, tl) + (plan H st γ _ _).const z (W 0) = u at zz ⊢
    unfold bodyOf
    dsimp only
    rw [if_neg (fun k => by have := congrArg List.length k; rw [List.length_map, List.length_map, pl] at this; have := hs.1; simp_all),
      List.map_map, Function.comp_def, digestsOf_map hs (slices_off sub u _), hq]
    rw [slices, if_pos h1] at zz ⊢
    refine ⟨rfl, ?_, fun _ => rfl⟩
    rw [Option.bind_some, Option.getD_some, unpack_sliceBytes (keysWidth_le z), Option.map_some, columns_take _ (zz _ rfl)]
  · simp only [gatherKeys] at e
    split at e
    · cases e
    obtain ⟨rfl, rfl⟩ := out_inj e
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (h.squared (by rw [last_some hl]; decide))
    refine .plain rfl rfl fun g => congrArg (fun y => (Body.gatherKeys y, _, _)) ?_
    have g := g rfl
    rw [hq w]
    dsimp only [bodyBytes] at g ⊢
    rw [ez] at g ⊢
    refine slice_back (Nat.div_pos (by have := List.length_pos_iff.2 g; have := hs.2.2.1; have := hs.2.1; omega) (by omega))
      (keysWidth_le _) _ fun y hy k hk => ?_
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hW
    exact List.getD_eq_default _ _ (((Params.decode_sound hV).1 0).trans_le hk)
  · simp only [«show», Option.bind_eq_some_iff] at e
    obtain ⟨W, -, v, -, z, -, e⟩ := e
    obtain ⟨rfl, rfl⟩ := out_inj e
    exact .plain rfl rfl fun _ => congrArg (fun y => (Body.show y, _, _))
      ((congrArg (digIn · 0) (List.append_nil _).symm).trans (digIn_bytes _ []))
  · cases e

theorem reads_back : ReadsBack := fun H st γ π π' c m t b m' y r a s hr _ ha h =>
  reads_back_of H st γ π π' c m t b m' y r a s hr ha (Reached.inv h)

end Refine.Seed.Batch.Proof
