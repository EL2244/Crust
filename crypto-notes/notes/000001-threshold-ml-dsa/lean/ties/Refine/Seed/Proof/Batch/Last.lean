import Refine.Seed.Proof.Batch.Middle
import Refine.Seed.Proof.Batch.Follow
import Refine.Seed.Proof.Batch.Params

/-! # The second round of the keys, and the root -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
attribute [local irreducible] keysWidth ranks squaresList

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (Slot listOf)

/-- A step after the slices of the keys. -/
theorem Holds.late (h : Holds H st γ π m c t r) (hn : 25 ≤ last st m) (hp : t.posted ≠ some .deal ∧ t.posted ≠ some .state)
    (s : varve_keys.batch.Step) (hs : 26 ≤ number (toStep s)) (ctx : Std.Array U8 48#usize)
    (hc : dig ctx = contextOf st (context (planOf H st γ m) m (toStep s))) (op) (sg) (hg : sg = none) (ks)
    (hk : if number (toStep s) = 27 then ∃ k ∈ ks, KeysAre H st γ { m with last := some (toStep s), opened := op } k
      else ks = none) :
    Holds H st γ π { m with last := some (toStep s), opened := op } c { t with posted := some (toStep s) }
      { r with last := some s, context := ctx, signer := sg, keys := ks } := by
  rw [holds_iff] at h ⊢
  rw [context_flat] at hc
  obtain ⟨a1, -, -, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, -, a25, -⟩ := h
  have e : last st { m with last := some (toStep s), opened := op } = number (toStep s) := rfl
  rw [if_neg (by omega)] at a8 a14 a22 a23
  rw [if_pos hn] at a16 a17
  rw [if_neg hp.1] at a11
  rw [if_neg hp.2] at a12
  refine ⟨a1, (number_toStep s).symm, hc.trans (by cases s <;> rfl), a4, a5, a6, a7, a8.trans (if_neg (by omega)).symm, a9, a10,
    a11.trans (if_neg fun u => ?_).symm, a12.trans (if_neg fun u => ?_).symm, a13,
    a14.trans (if_neg (by omega)).symm, a15, a16.trans (if_pos (by omega)).symm,
    a17.trans (if_pos (by omega)).symm, a18, a19, a20, a21, a22.trans (if_neg (by omega)).symm,
    a23.trans (if_neg (by omega)).symm, hg.trans (if_neg (by omega)).symm, a25, hk⟩
  all_goals rw [Option.some.inj u] at hs; exact absurd hs (by decide)

open _root_.Seed.Phase hiding Tables in
/-- From the slices of the keys on, the member holds the digits. -/
theorem digits_kept {m' y} {b : Slice U8} (e : next H st γ π m c t (nats b.val) = some (m', y)) (hn : m'.last ≠ none)
    (h : 25 ≤ last st m → m.digits.isSome) : 25 ≤ last st m' → m'.digits.isSome := by
  have fo : ∀ {q e X} {n : Member F (types st)}, last st n ≤ 24 → follow q e n X = some (m', y) → last st m' ≤ 24 := by
    intro q e X n a f
    unfold follow at f
    split at f
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj f); exact Nat.le_of_ble_eq_true rfl
    split at f
    · split at f <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj f)
      exacts [le_rfl, a]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj f); exact a
  unfold next at e
  rcases hl : m.last with _ | s
  · simp only [_root_.Seed.Phase.round, hl, _root_.Seed.Phase.join] at e
    split at e <;> cases e
    simp [last, number]
  rw [round_eq hl] at e
  generalize hu : noted (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) s = u at e
  have n : last st u = number s := by rw [← hu, ← last_some hl]; unfold noted; split <;> rfl
  have d : u.digits = m.digits := by rw [← hu]; unfold noted; split <;> rfl
  rw [last_some hl, ← d] at h
  intro a
  unfold stepOf at e
  split at e
  · rename_i k
    have := fo (by rw [n]; cases s <;> simp_all [number, Step.early]) e; omega
  cases s <;> simp only [number] at n h <;> dsimp only at e
  · unfold deal at e
    split_ifs at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    exacts [absurd a (by simp [last, number]), by omega, absurd a (by simp [last, number])]
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact absurd a (by simp [last, number])
  · unfold spread at e
    split at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e) <;> exact absurd a (by simp [last, number])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact absurd a (by simp [last, number])
  · simp only [_root_.Seed.Phase.decide] at e
    split at e
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact absurd a (by simp [last, number])
    · split at e
      · have := fo (by omega) e; omega
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact absurd a (by simp [last, number])
  · have := fo (by omega) e; omega
  · simp only [blame] at e
    split at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    · have : ∀ (v : Member F (types st)) q x k s, (late q v x k s).last = v.last := fun v q x k s => by
        unfold late; split <;> rfl
      have : last st (catchUp (planOf H st γ m) u (inboxOf H st γ π m c t (nats b.val))) = last st u := by
        unfold catchUp last; dsimp only; split <;> simp only [note, this]
      omega
    · exact absurd rfl hn
  · simp only [spreadKeys, Option.bind_eq_some_iff] at e
    obtain ⟨W, -, a, -, z, -, e⟩ := e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · simp only [gatherKeys] at e
    split at e
    · cases e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact h le_rfl
  · simp only [«show», Option.bind_eq_some_iff] at e
    obtain ⟨W, -, a, -, z, -, e⟩ := e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact h (by omega)
  · cases e

theorem Reached.digits (h : Reached H st γ π c m t) : 25 ≤ last st m → m.digits.isSome := by
  induction h with
  | start => simp [last, start]
  | step b _ _ e hn h => exact digits_kept e hn h

theorem take_cols {w : ℕ} (hw : w ≤ width st) {l : List F} (hl : l.length = w) : (List.ofFn (columns st l)).take w = l := by
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn]; omega) fun k _ _ => ?_
  rw [List.getElem_take, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ _

variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}

/-- The length of the list of keys, and its columns. -/
theorem World.columns {β : Type} (w : World H st γ π c m t r) (hn : 25 ≤ last st m) (g : Usize → Usize → Result β) (P : β → Prop)
    (hg : ∀ len wd, len.val = (ranks (m.squares.getD 0)).length * 1229 → wd.val = keysWidth (m.squares.getD 0) →
      len.val ≤ (st.f.val + 1) * wd.val → (st.f.val + 1) * wd.val ≤ 2 ^ 28 → wd.val ≤ 2 ^ 28 → g len wd ⦃ P ⦄) :
    (do let i1 ← varve_keys.ring.VECTOR + setup.TAIL
        let len ← r.ranks.len * i1
        let wd ← open.columns st.f len
        g len wd) ⦃ P ⦄ := by
  have hV : varve_keys.ring.VECTOR.val = 1024 := by simp [varve_keys.ring.VECTOR]
  have hT : setup.TAIL.val = 205 := by simp [setup.TAIL]
  have e := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [if_pos hn] at e
  have l : r.ranks.val.length = (ranks (m.squares.getD 0)).length := by rw [← e, Rust.nats_length]
  have : (ranks (m.squares.getD 0)).length ≤ keys st := by
    unfold ranks; exact (List.length_filter_le ..).trans (List.length_range ..).le
  have := w.keys_pos
  have := w.big
  have := (setup_sizes w.ok).2.2.1
  step as ⟨i1, h1⟩
  step as ⟨len, h2⟩
  (try dsimp only); refine spec_bind (Session.Proof.spreading.1 st.f len (by omega)) ?_; rintro wd h3
  have e1 : len.val = (ranks (m.squares.getD 0)).length * 1229 := by rw [h2, h1, hV, hT, ← l]; simp
  obtain ⟨a1, a2, a3⟩ := columnsOf_spec st.f.val len.val
  rw [← h3] at a1 a2 a3
  exact hg len wd e1 (by rw [h3, e1]; unfold keysWidth; rfl) a2 (by omega) (by omega)

theorem gather_keys_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = some .spreadKeys)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spreadKeys) .spreadKeys)) :
    varve_keys.batch.Member.gather_keys r st id ps b ⦃ o => Session.Proof.Fits H.S π.me
      (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spreadKeys) .spreadKeys) →
      Outcome H st γ π c t r id k
      (_root_.Seed.Phase.gatherKeys (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have n : last st m = 25 := last_some hl
  have p : t.posted = some .spreadKeys := (w.inv.posted (by simp [hl])).trans hl
  have hw : m.went = true := by rw [w.inv.went, n]; rfl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (w.inv.squared (by omega))
  have hn := w.ok.2.1
  have big := w.big
  have hf := (setup_sizes w.ok).2.2.1
  have hX : heard H st γ π c m (nats b.val) .spreadKeys = fun j => (postOf H st π m c (nats b.val)
    (context (planOf H st γ m) m .spreadKeys) .spreadKeys j).map (bodyOf H st π m .spreadKeys j) := rfl
  generalize postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spreadKeys) .spreadKeys = x at *
  generalize heard H st γ π c m (nats b.val) = X at *
  obtain ⟨_, _, _, _, g⟩ := h.reads
  have say : ∀ (Z : Option (Columns st → F)) (body : alloc.vec.Vec U8), nats body.val = sliceBytes (keysWidth (m.squares.getD 0)) Z →
      body.val.length ≤ 2 ^ 50 →
      (do let (reply, r1) ← varve_keys.batch.Member.post r id .GatherKeys r.context body.slice (Std.Array.empty _).to_slice
          ok (reply, { r1 with signer := none })) ⦃ o => Outcome H st γ π c t r id k
        (_root_.Seed.Phase.post (planOf H st γ m) m .gatherKeys (.gatherKeys Z)) .TooFew o ⦄ := fun Z body h5 hb => by
    (try dsimp only); refine spec_bind (w.post hk id { m with last := some .gatherKeys } (context (planOf H st γ m) m .gatherKeys, .gatherKeys Z, fun _ => none,
      fun _ => none) r .GatherKeys r.context body.slice (Std.Array.empty _).to_slice ⟨rfl, rfl⟩ rfl rfl rfl (.inr (by omega)) rfl
      (w.context_is hl) h5 (by rw [no_parts]; rfl) hb (by rw [no_parts]; simp)) ?_; rintro ⟨o, r1⟩ ⟨e1, e2⟩
    dsimp only at e1 e2
    subst e1
    refine ret (outcome_post ?_ e2)
    have ks := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [if_neg (by omega)] at ks
    rw [after, if_neg (by simp)]
    exact Holds.late w.holds n.ge (by simp [p]) .GatherKeys (by decide) _ (w.context_is hl :) m.opened none rfl r.keys
      ((if_neg (by decide)).mpr ks)
  unfold varve_keys.batch.Member.gather_keys
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine w.columns n.ge _ _ fun len wd _ e2 _ _ _ => ?_
  (try dsimp only); refine spec_bind (of_parts_is g hn wd (by unfold packedLen; omega)) ?_; rintro pts hp
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  (try dsimp only); refine spec_bind (open_is hp hf i4 (by omega)) ?_; rintro o ho
  rw [e2] at ho
  have le := keysWidth_le (st := st) (m.squares.getD 0)
  have eW : Session.Proof.Fits H.S π.me x → _root_.Seed.Phase.gatherKeys (planOf H st γ m) (env H st π) m X =
      (fun W : Option (F → Columns st → F) => if ¬ (planOf H st γ m).timely ∧ W = none then none else
        _root_.Seed.Phase.post (planOf H st γ m) m .gatherKeys (.gatherKeys (W.map (· 0))))
      ((decode st (keysWidth (m.squares.getD 0)) fun j => (x j).bind fun u =>
        u.part.bind (unpackF · (keysWidth (m.squares.getD 0)))).map fun W z => columns st (W z)) := fun f => by
    unfold _root_.Seed.Phase.gatherKeys
    refine congrArg (fun W : Option (F → Columns st → F) => if ¬ (planOf H st γ m).timely ∧ W = none then none else
      _root_.Seed.Phase.post (planOf H st γ m) m .gatherKeys (.gatherKeys (W.map (· 0)))) ?_
    show decCol st _ _ = _
    unfold decCol
    rw [show (m.squares.map keysWidth).getD (width st) = keysWidth (m.squares.getD 0) by rw [hy]; rfl]
    refine congrArg (fun u => Option.map _ (decode st _ u)) (funext fun j => ?_)
    rw [hX, active_planOf]
    dsimp only
    cases e : x j with
    | none => split <;> rfl
    | some u =>
      rw [if_pos (h.bytes hn e).1]
      simp only [Option.map_some, bodyOf, Option.bind_some]
      cases ep : u.part with
      | none => split_ifs <;> rfl
      | some z =>
        have f1 := f j u e z ep
        rw [if_neg fun a => by simp [a] at f1]
        cases eu : unpackF z (keysWidth (m.squares.getD 0)) with
        | none => simp only [Option.bind_some, eu]; rfl
        | some l =>
          simp only [Option.bind_some, eu, Option.map_some]
          rw [Option.filter_some, if_pos (by
            simp only [decide_eq_true_eq]
            rw [show (env H st π).me = π.me from rfl, digest_mine w f1, ← sliceBytes_columns le ((h.bytes hn e).2.2 z ep) eu,
              planOf, hw]; rfl)]
          exact keep_cols (c := some l) le fun l' hl' => by cases hl'; exact (unpackF_some eu).2.1
  cases e : decode st (keysWidth (m.squares.getD 0)) fun j => (x j).bind fun u =>
      u.part.bind (unpackF · (keysWidth (m.squares.getD 0))) with
  | none =>
    rw [e] at ho eW
    obtain rfl : o = none := by simpa using ho
    dsimp only
    split
    · rename_i a
      refine spec_mono (say none (alloc.vec.Vec.new U8) rfl (by simp)) fun o ho f => ?_
      rw [eW f]
      beta_reduce
      rw [if_neg fun d => d.1 a]; exact ho
    · rename_i a
      refine ret fun f => ?_
      rw [eW f]
      beta_reduce
      rw [if_pos ⟨a, rfl⟩]; rfl
  | some W =>
    rw [e] at ho eW
    obtain ⟨v, rfl, ev⟩ := Option.map_eq_some_iff.1 ho
    have lW := decode_length e 0
    (try dsimp only); refine spec_bind (packed_is v.slice ev (by rw [lW, ← e2]; unfold packedLen; omega)) ?_; rintro body hb
    have lb := congrArg List.length hb
    rw [Rust.nats_length, packF_length, lW, ← e2, packedLen] at lb
    refine spec_mono (say (some (columns st (W 0))) body (hb.trans (congrArg packF (take_cols le lW).symm)) (by omega))
      fun o ho f => ?_
    rw [eW f]
    beta_reduce
    rw [if_neg (by simp)]; exact ho

theorem show_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = some .gatherKeys)
    (hd : m.digits.isSome) (hid : Log.SigningOk id.signing)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .gatherKeys) .gatherKeys)) :
    varve_keys.batch.Member.show r st id ps b ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.show (planOf H st γ m) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have n : last st m = 26 := last_some hl
  have p : t.posted = some .gatherKeys := (w.inv.posted (by simp [hl])).trans hl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (w.inv.squared (by omega))
  obtain ⟨ω, hω⟩ := Option.isSome_iff_exists.1 hd
  have hn := w.ok.2.1
  have big := w.big
  have hf := (setup_sizes w.ok).2.2.1
  have hX : heard H st γ π c m (nats b.val) .gatherKeys = fun j => (postOf H st π m c (nats b.val)
    (context (planOf H st γ m) m .gatherKeys) .gatherKeys j).map (bodyOf H st π m .gatherKeys j) := rfl
  generalize postOf H st π m c (nats b.val) (context (planOf H st γ m) m .gatherKeys) .gatherKeys = x at *
  generalize heard H st γ π c m (nats b.val) = X at *
  obtain ⟨_, _, _, _, g⟩ := h.reads
  have le := keysWidth_le (st := st) (m.squares.getD 0)
  have eS : _root_.Seed.Phase.show (planOf H st γ m) m X = (decode st (keysWidth (m.squares.getD 0)) fun j => (x j).bind fun u =>
      unpackF u.body (keysWidth (m.squares.getD 0))).bind fun W =>
      _root_.Seed.Phase.post (planOf H st γ m) { m with opened := some (listOf (τ := types st) fun z => columns st (W z)) } .show
        (.show ((planOf H st γ m).root (m.squares.getD 0) (m.digits.getD 0) (listOf (τ := types st) fun z => columns st (W z)))) := by
    unfold _root_.Seed.Phase.show
    refine Eq.trans (congrArg₂ Option.bind (?_ : _ = (decode st (keysWidth (m.squares.getD 0)) fun j => (x j).bind fun u =>
      unpackF u.body (keysWidth (m.squares.getD 0))).map fun W z => columns st (W z)) (funext fun W => ?_ : _ = fun W =>
      _root_.Seed.Phase.post (planOf H st γ m) { m with opened := some (listOf W) } .show
        (.show ((planOf H st γ m).root (m.squares.getD 0) (m.digits.getD 0) (listOf W))))) (Option.bind_map ..)
    · show decCol st _ _ = _
      unfold decCol
      rw [show (m.squares.map keysWidth).getD (width st) = keysWidth (m.squares.getD 0) by rw [hy]; rfl]
      refine congrArg (fun u => Option.map _ (decode st _ u)) (funext fun j => ?_)
      rw [hX, active_planOf]
      dsimp only
      cases e : x j with
      | none => split <;> rfl
      | some u =>
        rw [if_pos (h.bytes hn e).1]
        simp only [Option.map_some, bodyOf, Option.bind_some]
        exact keep_cols le fun l hl => (unpackF_some hl).2.1
    · refine (congrArg (Option.bind · _) hy).trans ((congrArg (Option.bind · _) hω).trans ?_)
      rw [show m.squares.getD 0 = y by rw [hy]; rfl, show m.digits.getD 0 = ω by rw [hω]; rfl]; rfl
  rw [eS]
  unfold varve_keys.batch.Member.show
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine w.columns (by omega) _ _ fun len wd e1 e2 a1 a2 a3 => ?_
  (try dsimp only); refine spec_bind (of_bodies_is g hn wd (by unfold packedLen; omega)) ?_; rintro pts hp
  (try dsimp only); refine spec_bind (list_is hp hf len (by omega)) ?_; rintro o ho
  rw [e2] at ho a1
  cases e : decode st (keysWidth (m.squares.getD 0)) fun j => (x j).bind fun u => unpackF u.body (keysWidth (m.squares.getD 0)) with
  | none =>
    rw [e] at ho
    obtain rfl : o = none := by simpa using ho
    simp only [varve_keys.batch.need]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret rfl
  | some W =>
    rw [e] at ho
    obtain ⟨v, rfl, ev⟩ := Option.map_eq_some_iff.1 ho
    simp only [varve_keys.batch.need]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    have r1 := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have r2 := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have r3 := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [if_pos (by omega)] at r1 r2
    rw [if_neg (by omega)] at r3
    rw [← bind_assoc]
    (try dsimp only); refine spec_bind (keys_model (γ := γ) (m := { m with last := some .show, opened := some (listOf (τ := types st) fun z => columns st (W z)) })
      w.calls w.ready r.run w.holds.2.2.2.2.1 r.ranks.slice r.seeds.slice v.slice r1 r2 (by
        rw [← e1]; exact ev.trans (congrArg residues (listAt_rows le a1 (decode_length e) fun _ _ _ => rfl).symm))
      w.admits.2.2.2.2.2.2.2.2.2.2) ?_; rintro ks hks
    (try dsimp only); refine spec_bind (root_model w.calls hks) ?_; rintro a ha
    (try dsimp only); refine spec_bind (w.calls.2.2.2.2.2.2.1 _ _) ?_; rintro root hr
    rw [ha, w.holds.2.2.2.2.2.1] at hr
    refine spec_mono (w.post hk id { m with last := some .show, opened := some (listOf (τ := types st) fun z => columns st (W z)) }
      (.sid, .show (dig root), fun _ => none, fun _ => none) { r with keys := some ks } .Show st.sid root.to_slice
      (Std.Array.empty _).to_slice ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) rfl rfl (by rw [to_slice_val, ← bytesOf_dig]; rfl)
      (by rw [no_parts]; rfl) (by simp) (by rw [no_parts]; simp) fun _ => hid) fun o ho => ?_
    rw [hr] at ho
    refine outcome_post ?_ ho.2
    rw [ho.1, after, if_neg (by simp)]
    exact Holds.late w.holds (by omega) (by simp [p]) .Show (by decide) _ rfl _ r.signer r3 (some ks)
      ((if_pos rfl).mpr ⟨ks, rfl, hks⟩)

end Refine.Seed.Batch.Proof
