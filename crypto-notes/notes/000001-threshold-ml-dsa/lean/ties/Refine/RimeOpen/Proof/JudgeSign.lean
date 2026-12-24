import Refine.RimeOpen.Proof.JudgeRecord
import Refine.RimeOpen.Proof.JudgeBytes
/-! # judge.rs: the tests on one signer's Sign value -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] short sumTest Rime.le
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}

theorem read_response_spec (b : Slice U8) (hb : b.val.length = 3200) : audit.read_response b ⦃ v => v.val.length = 5 ∧
    ∀ i < 1280, coef v.val i = 2 ^ 19 - ((streamOf (bytes b.val)).field 0 20 i : ℕ) ⦄ := by
  unfold audit.read_response
  step as ⟨n, hn⟩
  have n5 : n.val = 5 := by rw [hn]; simp [hb]
  refine spec_bind (pack_take_spec b 20#u32 n (by decide) (by rw [n5, Slice.length, hb]; decide)) fun v ⟨v1, v2, v3⟩ => ?_
  refine spec_bind (fold_spec v.deref fun a ha k hk => ?_) fun w ⟨w1, w2⟩ => ?_
  · have := v3 a (by rwa [deref_val] at ha) k hk
    simp only [show (20#u32).val = 20 from rfl] at this; omega
  rw [deref_val, v1, n5] at w1 w2
  refine spec_mono (Steer.copy_spec core.clone.CloneI32 (fun _ => rfl) _) fun r hr => ?_
  rw [hr, deref_val]
  exact ⟨w1, fun i hi => by rw [w2 i (by omega), v2 i (by omega)]; rfl⟩
theorem place_spec (h : Keyed O y g) (codes : Slice U8) (m : Usize) (hm : m.val ≤ codes.val.length) (hl : m.val ≤ 256) :
    judge.place y codes m ⦃ r => r.val = placeN (nats codes.val) m.val ⦄ := by
  have big := usize_big
  have l5 := h.row.level.l'
  unfold judge.place judge.place_loop
  refine index_loop _ (fun k (s : Usize) => s.val = placeN (nats codes.val) k) _ _ _ _ (by simp) (by simp [placeN]) ?_ ?_
  · intro i it it' s hi e hs
    have le := placeN_le (nats codes.val) i.val
    unfold judge.place_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index codes i (by omega)) fun c hc => ?_
    have b1 : (core.convert.num.FromUsizeBool.from (decide (c = 1#u8))).val = if c.val = 1 then 1 else 0 := by
      by_cases e : c = 1#u8 <;> simp_all [core.convert.num.FromUsizeBool.from, UScalar.eq_equiv]
    have b2 : (core.convert.num.FromUsizeBool.from (decide (c = 2#u8))).val = if c.val = 2 then 1 else 0 := by
      by_cases e : c = 2#u8 <;> simp_all [core.convert.num.FromUsizeBool.from, UScalar.eq_equiv]
    step as ⟨i2, h2⟩
    · split_ifs at b1 <;> scalar_tac
    step as ⟨i3, h3⟩
    · rw [h2, l5, b1]; split_ifs <;> omega
    refine spec_bind (slice_index codes i (by omega)) fun c' hc' => ?_
    rw [hc', ← hc]
    step as ⟨i6, h6⟩
    · rw [b2]; split_ifs <;> simp <;> omega
    have w : i3.val + i6.val = width c.val := by
      rw [h3, h2, h6, l5, b1, b2, width]; split_ifs <;> omega
    have := slot_le c.val
    step as ⟨i7, h7⟩
    step as ⟨s', hs'⟩
    exact ⟨_, rfl, by rw [placeN_succ (by simp; omega), nats_get, ← hc]; omega⟩
  · intro it it' s e hs
    unfold judge.place_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit X in
theorem abstentions_spec (c : judge.Record) : judge.Record.abstentions c ⦃ r => r.val = (nats c.codes.val).count 3 ⦄ := by
  unfold judge.Record.abstentions judge.Record.abstentions_loop
  refine index_loop _ (fun k (s : Usize) => s.val = ((nats c.codes.val).take k).count 3) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    have lt : i.val < c.codes.val.length := by simpa using hi
    have le : s.val ≤ i.val := hs ▸ (List.count_le_length).trans (List.length_take_le ..)
    unfold judge.Record.abstentions_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (vec_index c.codes i lt) fun d hd => ?_
    have b1 : (core.convert.num.FromUsizeBool.from (decide (d = 3#u8))).val = if d.val = 3 then 1 else 0 := by
      by_cases e : d = 3#u8 <;> simp_all [core.convert.num.FromUsizeBool.from, UScalar.eq_equiv]
    step as ⟨s', hs'⟩
    · split_ifs at b1 <;> scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [hs', hs, b1, List.take_add_one, List.getElem?_eq_getElem (by simpa using lt), List.count_append, hd, ← nats_get,
      getElem!_pos _ _ (by simpa using lt)]
    simp [List.count_cons]
  · intro it it' s e hs
    unfold judge.Record.abstentions_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp)]⟩

variable (hX : Computes φ O) (h : Keyed O y g) {j : Fin ℓ.n} {S : SignerSet (G φ κ)} {list : Digests ℓ} {ct : Dig}
variable {x : judge.OpenSession} (hj : j ∈ S.1) (hS : IsSet x.s S.1) (hct : dig x.ssid = ct)
include hX h hj hS hct
theorem excused_spec (c : judge.Record) (hl : IsParty c.l j) (hlist : bytes c.list.val = listBytes list) (i : Usize) {k : Index ℓ}
    (hi : i.val = k.val) (cs : Slice U8) {s : Seed} (hcs : bytes cs.val = s.bytes) :
    judge.Record.excused c y x i cs ⦃ r => r = true ↔ Excused O g j S list ct k s ⦄ := by
  have big := usize_big
  obtain ⟨-, -, -, -, hK, -⟩ := line_sizes ℓ h.row.mem
  have hk := k.isLt
  have at' := list_at list k
  have len : 128 * k.val + 128 ≤ c.list.val.length := by
    have := congrArg List.length at'
    rw [← hlist] at this; simp at this; omega
  unfold judge.Record.excused
  refine spec_bind (coin_seed_spec hX h hl i hi cs hcs) fun o ho => spec_bind (head_spec o _ (by decide)) fun s0 h0 => ?_
  step as ⟨i0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨s1, h1, _⟩
  have q0 : bytes s0.val = (hs O (.cs g.gid j k s)).1.bytes := by
    rw [h0, bytes_take, ho, csBytes]; exact List.take_left' (by simp)
  have q1 : bytes s1.val = (list k).2.bytes := by
    have : ((listBytes list).drop (128 * k.val + 64)).take 64 = (list k).2.bytes := by
      rw [← List.drop_drop, ← show _ = ((_ : Bytes).drop 64).take 64 from List.drop_take (i := 64) (j := 128), at']
      exact List.drop_left' (by simp)
    rw [← this, ← hlist, h1, List.slice, bytes_take, bytes_drop, e1, e3, e0, e2, hi]; congr 1; omega
  rw [slice_eq, bind_tc_ok]
  have iff : s0.val = s1.val ↔ (hs O (.cs g.gid j k s)).1 = (list k).2 := by rw [← Rust.bytes_inj, q0, q1, inj_B]
  refine spec_ite (fun c1 => ?_) fun c1 => (spec_ok _).2 ⟨nofun, fun e => absurd (decide_eq_true (iff.2 e.1)) c1⟩
  refine spec_bind (coin_spec hX h hl i hi o ho x.ssid) fun u hu => spec_bind (at_open h.row S.2 hS hl hj) fun m hm =>
    spec_bind (place_at h.row hm) fun p hp => (spec_ok _).2 ?_
  rw [Excused, ← hct, ← hu, ← hp.1.forcing, and_iff_right (iff.1 (of_decide_eq_true c1))]
  simp
/-- The record keeps v for the outcome o. -/
def KeptAt (v : alloc.vec.Vec Poly) : Outcome → Prop
  | .answer w => v.val.length = 5 ∧ ∀ i : Fin (5 * 256), coef v.val i = w i ∧ |w i| ≤ 2 ^ 19
  | _ => v.val = []
variable {pick : Key} {w : Index ℓ → Wrap ℓ.t} {mu : Bytes} {W : Fin ℓ.K → Vec 6 Fq} {p : Fin ℓ.K → Option Pick}
theorem judged_attempt_spec (hlive : AreLive x.live.val ℓ.K pick) (hp : ArePicks g x.picks.val mu W p) (c : judge.Record) (hl : IsParty c.l j)
    (hlist : bytes c.list.val = listBytes list) (hw : Highs c.highs.val w) (hr : ∀ k, (unwrap (w k)).isSome) (t : Slice Poly)
    (ht : IsVq 6 t.val (rowImage g j S)) (i : Usize) {m : Fin ℓ.K} (hi : i.val = m.val) (hc : c.codes.val.length = ℓ.K)
    (h4 : (c.codes.val[m.val]!).val < 4) (hn : c.responses.val.length = m.val) (b : Slice U8)
    (hb : b.val.length = width (c.codes.val[m.val]!).val) (s : spread.Sums) {l} (hs : IsSums s l) (hll : l.length ≤ m.val) :
    judge.Record.attempt c y x t i b s ⦃ r => let o := decodeAt (c.codes.val[m.val]!).val (bytes b.val)
      (∃ v z, r.2.1 = { c with responses := v } ∧ v.val = c.responses.val ++ [z] ∧ (r.1 = true → KeptAt z o)) ∧
      (r.1 = true ↔ AttemptOk O g j S list ct w (live ℓ.K pick m) (p m) o) ∧
      IsSums r.2.2 (l ++ (answerAt g j S (w (live ℓ.K pick m)) (p m) o).toList) ⦄ := by
  have big := usize_big
  obtain ⟨-, -, -, -, hK, -⟩ := line_sizes ℓ h.row.mem
  have hm := m.isLt
  have lv := live_at hlive m
  have rel := hp.2 m
  unfold judge.Record.attempt
  refine spec_bind (vec_index _ i (by omega)) fun code ec => spec_bind (vec_index _ i (by omega)) fun k ek =>
    spec_bind (vec_index _ i (by rw [hp.1]; omega)) fun o eo => spec_bind (vec_index _ i (by rw [hp.1]; omega)) fun o' eo' => ?_
  rw [hi] at ec ek eo eo'
  rw [← ec] at h4 hb ⊢
  rw [← ek] at lv
  rw [← eo] at rel eo'
  subst eo'
  generalize live ℓ.K pick m = k' at lv ⊢
  have lt := k'.isLt
  have cases : code = 0#u8 ∨ code = 1#u8 ∨ code = 2#u8 ∨ code = 3#u8 := by simp only [UScalar.eq_equiv]; simp; omega
  generalize p m = q at rel ⊢
  cases rel with
  | none =>
    rcases cases with rfl | rfl | rfl | rfl <;> change (ok (s, alloc.vec.Vec.new Poly, _) >>= _) ⦃ _ ⦄ <;> rw [bind_tc_ok] <;>
      refine spec_bind (alloc.vec.Vec.push_spec c.responses _ (by omega)) fun v hv => ?_
    · exact (spec_ok _).2 ⟨⟨v, _, rfl, hv, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, by simpa [answerAt] using hs⟩
    all_goals exact (spec_ok _).2 ⟨⟨v, _, rfl, hv, nofun⟩, ⟨nofun, nofun⟩, by simpa [answerAt] using hs⟩
  | @some pk q ip =>
    rcases cases with rfl | rfl | rfl | rfl
    · change (ok (s, alloc.vec.Vec.new Poly, _) >>= _) ⦃ _ ⦄
      rw [bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec c.responses _ (by omega)) fun v hv => ?_
      exact (spec_ok _).2 ⟨⟨v, _, rfl, hv, nofun⟩, ⟨nofun, nofun⟩, by simpa [answerAt, decodeAt] using hs⟩
    · change ((audit.read_response b >>= _) >>= _) ⦃ _ ⦄
      simp only [bind_assoc_eq]
      refine spec_bind (read_response_spec b hb) fun z ⟨z1, z2⟩ => ?_
      have h6 := h.row.level.k
      have f (i : ℕ) := field_lt (streamOf (bytes b.val)) 0 20 i
      have ez : vz 5 z.deref.val = fun i : Fin (5 * 256) => (2 ^ 19 - ((streamOf (bytes b.val)).field 0 20 i.val : ℕ) : ℤ) :=
        funext fun i => by rw [deref_val]; exact z2 i i.isLt
      have bz : In (-(2 ^ 25)) (2 ^ 25 + 1) z.deref.val := in_of fun i hi => by
        rw [deref_val] at hi ⊢; rw [z2 i (by omega)]; have := f i; omega
      obtain ⟨w1, w2⟩ := highs_iff.1 hw
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      rw [h6] at e3 e5
      step as ⟨s6, e6, _⟩
      obtain ⟨hi', eh⟩ := Option.isSome_iff_exists.1 (hr k')
      refine spec_bind (residue_spec h z.deref (by rw [deref_val, z1]) pk.c (chal_of ip) t s6 ht (hi := hi')
        ⟨by rw [e6]; simp [List.slice]; omega, fun u => ?_⟩) fun res ⟨r1, r2, r3⟩ => ?_
      · have := u.isLt
        have e : (hi' u).val = (w k' u).val := by
          unfold unwrap at eh
          split at eh
          · rename_i a; rw [← Option.some.inj eh]; exact Nat.mod_eq_of_lt (a u)
          · cases eh
        rw [e, ← w2 k' u, coef, coef, e6, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e3, lv.2,
          show (1536 * k'.val + u.val) / 256 = 6 * k'.val + u.val / 256 by omega, show (1536 * k'.val + u.val) % 256 = u.val % 256 by omega]
      have er : vz 6 (alloc.vec.Vec.deref res).val = resOf g j S (w k') q (vz 5 z.deref.val) := by
        rw [deref_val, r3, resOf, eh, ip.c.1]; rfl
      refine spec_bind (at_open h.row S.2 hS hl hj) fun a ha => spec_bind (place_at h.row ha) fun pl ⟨q1, q2⟩ =>
        spec_bind (short_spec q2 _ q1.v _ _ (by rw [deref_val, z1]) (by rw [deref_val, r1])) fun sh hsh =>
        spec_bind (sums_add hs (by omega) pk.c (chal_of ip) _ _ ⟨by rw [deref_val, z1], bz⟩ ⟨by rw [deref_val, r1], fun a ha u hu => ?_⟩
          1#u8 (by decide)) fun s' hs' => ?_
      · have := r2 a (by rwa [deref_val] at ha) u hu; omega
      rw [er, ez] at hsh
      rw [if_pos (show (1#u8).val = 1 from rfl), er, ez, ip.c.1] at hs'
      refine spec_bind (alloc.vec.Vec.push_spec c.responses _ (by omega)) fun v hv => ?_
      have iff : sh = 1#u8 ↔ AttemptOk O g j S list ct w k' (some q) (decodeAt (1#u8).val (bytes b.val)) := by
        rw [UScalar.eq_equiv, hsh]; exact Bool.toNat_eq_one
      have kp : KeptAt z (decodeAt (1#u8).val (bytes b.val)) := ⟨z1, fun i => ⟨z2 i i.isLt, by have := f i; rw [abs_le]; dsimp only; omega⟩⟩
      refine spec_ite (fun c1 => ?_) fun c1 => (spec_ok _).2 ⟨⟨v, _, rfl, hv, nofun⟩, ⟨nofun, fun e => absurd (decide_eq_true (iff.2 e)) c1⟩, hs'⟩
      exact (spec_ok _).2 ⟨⟨v, _, rfl, hv, fun _ => kp⟩, ⟨fun _ => iff.1 (of_decide_eq_true c1), fun _ => rfl⟩, hs'⟩
    · change (ok (s, alloc.vec.Vec.new Poly, _) >>= _) ⦃ _ ⦄
      rw [bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec c.responses _ (by omega)) fun v hv => ?_
      refine spec_bind (excused_spec hX h hj hS hct { c with responses := v } hl hlist k lv.2 b (s := fix 48 (bytes b.val))
        (bytes_fix_self _ ((Rust.bytes_length _).trans hb)).symm) fun e he => ?_
      exact (spec_ok _).2 ⟨⟨v, _, rfl, hv, fun _ => rfl⟩, he, by simpa [answerAt, decodeAt] using hs⟩
    · change (ok (s, alloc.vec.Vec.new Poly, _) >>= _) ⦃ _ ⦄
      rw [bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec c.responses _ (by omega)) fun v hv => ?_
      exact (spec_ok _).2 ⟨⟨v, _, rfl, hv, fun _ => rfl⟩, ⟨fun _ => trivial, fun _ => rfl⟩, by simpa [answerAt, decodeAt] using hs⟩
/-- The call leaves all fields but the codes and the responses as they were. -/
def Rest (c c' : judge.Record) : Prop :=
  Same c c' ∧ c'.cm = c.cm ∧ c'.list = c.list ∧ c'.highs = c.highs ∧ c'.sd = c.sd ∧ c'.sig = c.sig
theorem sign_loop_spec (hlive : AreLive x.live.val ℓ.K pick) (hp : ArePicks g x.picks.val mu W p) (c : judge.Record) (hl : IsParty c.l j)
    (hlist : bytes c.list.val = listBytes list) (hw : Highs c.highs.val w) (hr : ∀ k, (unwrap (w k)).isSome) (t : alloc.vec.Vec Poly)
    (ht : IsVq 6 t.val (rowImage g j S)) (hc : c.codes.val.length = ℓ.K) (h4 : ∀ m : Fin ℓ.K, (nats c.codes.val)[m.val]! < 4)
    (hn : c.responses.val = []) (given : alloc.vec.Vec U8) (hg : given.val.length = placeN (nats c.codes.val) ℓ.K) (s : spread.Sums)
    (hs : IsSums s []) (n : Usize) (hn' : n.val = ℓ.K) :
    judge.Record.sign_loop ⟨0#usize, n⟩ c y.row.suite y.row.bound y.row.wanted y.row.level y.row.t y.row.n y.row.piece y.row.attempts
      y.row.hidden y.row.tilt y.row.off y.row.filter y.row.d y.row.places y.row.estimate y.row.wide y.row.bases y.row.modes y.row.shape y.pid y.gid
      y.sid y.ids y.a y.images y.pk y.set y.public y.tr y.steer y.piece y.nonce y.trials y.blur y.wide x.gid x.s x.step x.quiet x.records
      x.ctx x.msg x.mu x.ssid x.live x.sum x.picks given t s true ⦃ r => let z := decodeAll ℓ.K (nats c.codes.val) (bytes given.val)
        (∃ v, r.1 = { c with responses := v } ∧ v.val.length = ℓ.K ∧ (r.2.2 = true → ∀ m : Fin ℓ.K, KeptAt v.val[m.val]! (z m))) ∧
        (r.2.2 = true ↔ ∀ m, AttemptOk O g j S list ct w (live ℓ.K pick m) (p m) (z m)) ∧
        IsSums r.2.1 ((List.finRange ℓ.K).filterMap fun m => answerAt g j S (w (live ℓ.K pick m)) (p m) (z m)) ⦄ := by
  have big := usize_big
  obtain ⟨-, -, -, -, hK, -⟩ := line_sizes ℓ h.row.mem
  have ln : (nats c.codes.val).length = ℓ.K := by simpa using hc
  generalize hz : decodeAll ℓ.K (nats c.codes.val) (bytes given.val) = z
  unfold judge.Record.sign_loop
  refine index_loop _ (fun k (r : judge.Record × spread.Sums × Bool) =>
    (∃ v, r.1 = { c with responses := v } ∧ v.val.length = k ∧ (r.2.2 = true → ∀ m : Fin ℓ.K, m.val < k → KeptAt v.val[m.val]! (z m))) ∧
    (r.2.2 = true ↔ ∀ m : Fin ℓ.K, m.val < k → AttemptOk O g j S list ct w (live ℓ.K pick m) (p m) (z m)) ∧
    IsSums r.2.1 (((List.finRange ℓ.K).take k).filterMap fun m => answerAt g j S (w (live ℓ.K pick m)) (p m) (z m))) _ _ _ _ (by simp)
    ⟨⟨c.responses, rfl, by simp [hn], fun _ _ => nofun⟩, ⟨fun _ _ => nofun, fun _ => rfl⟩, hs⟩ ?_ ?_
  · rintro i it it' ⟨_, s1, all⟩ hi e ⟨⟨v, rfl, v1, v2⟩, a1, a2⟩
    have lt : i.val < ℓ.K := hn' ▸ hi
    dsimp only at v2 a1 a2 ⊢
    unfold judge.Record.sign_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (place_spec h _ i (by rw [deref_val]; omega) (by omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (place_spec h _ i2 (by rw [deref_val]; omega) (by omega)) fun i3 e3 => ?_
    rw [deref_val] at e1 e3
    have mono := placeN_mono (nats c.codes.val) (m := i.val + 1) (n := ℓ.K) lt ln.ge
    rw [e2] at e3
    rw [placeN_succ (by omega)] at e3 mono
    step as ⟨u, hu, _⟩
    have eu : u.val = (given.val.drop (placeN (nats c.codes.val) i.val)).take (width (nats c.codes.val)[i.val]!) := by
      rw [hu, List.slice, e1, e3]; congr 1; omega
    have ez : z ⟨i.val, lt⟩ = decodeAt (c.codes.val[i.val]!).val (bytes u.val) := by
      rw [← hz, decodeAll, eu, bytes_take, bytes_drop, nats_get]
    refine spec_bind (judged_attempt_spec hX h hj hS hct hlive hp { c with responses := v } hl hlist hw hr t.deref (by rw [deref_val]; exact ht) i
      (m := ⟨i.val, lt⟩) rfl hc (by simpa only [nats_get] using h4 ⟨i.val, lt⟩) v1 u (by rw [eu, ← nats_get, List.length_take, List.length_drop]; dsimp only; omega) s1 a2
      ((List.length_filterMap_le ..).trans (List.length_take_le ..))) ?_
    rintro ⟨ok1, _, s2⟩ ⟨⟨v', z', rfl, f1, f2⟩, f3, f4⟩
    dsimp only at f1 f2 f3 f4
    rw [← ez] at f2 f3 f4
    refine (spec_ok _).2 ⟨_, rfl, ⟨v', rfl, by simp [f1, v1], fun b m hm => ?_⟩, ?_, ?_⟩
    · rw [Bool.and_eq_true] at b
      rw [f1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with lt' | eq
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val _ (by omega)]
        exact v2 b.1 m lt'
      · obtain rfl : m = ⟨i.val, lt⟩ := Fin.ext eq
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
        simpa using f2 b.2
    · rw [Bool.and_eq_true, a1, f3]
      refine ⟨fun b m hm => ?_, fun b => ⟨fun m hm => b m (by omega), b _ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with lt' | eq
      · exact b.1 m lt'
      · obtain rfl : m = ⟨i.val, lt⟩ := Fin.ext eq
        exact b.2
    · rw [take_next lt, List.filterMap_append]
      convert f4 using 2
      rw [List.filterMap_cons]
      cases answerAt g j S (w (live ℓ.K pick ⟨i.val, lt⟩)) (p ⟨i.val, lt⟩) (z ⟨i.val, lt⟩) <;> rfl
  · rintro it it' ⟨_, s1, all⟩ e ⟨⟨v, rfl, v1, v2⟩, a1, a2⟩
    dsimp only at v2 a1 a2 ⊢
    unfold judge.Record.sign_loop.body
    simp only [e, bind_tc_ok]
    rw [hn'] at v1 v2 a1 a2
    rw [List.take_of_length_le (by simp)] at a2
    exact (spec_ok _).2 ⟨_, rfl, ⟨v, rfl, v1, fun b m => v2 b m m.isLt⟩, a1.trans ⟨fun b m => b m m.isLt, fun b m _ => b m⟩, a2⟩

omit X hX h hj hS hct in
theorem AttemptOk.small (hP : Sane (placeOf ℓ j S.1)) {k q o} (a : AttemptOk O g j S list ct w k q o) : Small o := by
  cases o with
  | answer z =>
    cases q with
    | none => cases a
    | some q =>
      intro i
      have a : (z i).natAbs ≤ (1058 * (placeOf ℓ j S.1).V).sqrt :=
        (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans (by
          replace a : short _ _ _ = true := a
          unfold short at a; exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ a).1)
      exact a.trans_lt (Nat.sqrt_lt'.2 (by have := hP.2.1; omega))
  | _ => trivial
/-- Sign: the bytes stand for outcomes that pass the judge's tests. -/
theorem record_sign_spec (hlive : AreLive x.live.val ℓ.K pick) (hp : ArePicks g x.picks.val mu W p) (c : judge.Record) (hl : IsParty c.l j)
    (hlist : bytes c.list.val = listBytes list) (hw : Highs c.highs.val w) (hr : ∀ k, (unwrap (w k)).isSome)
    (hn : c.responses.val = []) (b : Slice U8) : judge.Record.sign c y x b ⦃ r c' => Rest c c' ∧
      ((¬ ∃ z, signBytes z = bytes b.val ∧ SignOk O g j S list ct pick w p z) → Refuses r (.party (j.val + 1))) ∧
      ∀ z, signBytes z = bytes b.val → SignOk O g j S list ct pick w p z → r = .Ok () ∧ Outs c' z ⦄ := by
  have big := usize_big
  obtain ⟨-, -, -, -, hK, -⟩ := line_sizes ℓ h.row.mem
  have hA := h.row.attempts
  have lc (f : Fin ℓ.K → ℕ) : (codesBytes f).length = (2 * ℓ.K + 7) / 8 := by simp [codesBytes]
  have head (z : Fin ℓ.K → Outcome) (e : signBytes z = bytes b.val) : (2 * ℓ.K + 7) / 8 ≤ b.val.length ∧
      (bytes b.val).take ((2 * ℓ.K + 7) / 8) = codesBytes fun k => codeOf (z k) :=
    ⟨by have := congrArg List.length e; rw [signBytes, List.length_append, lc, Rust.bytes_length] at this; omega,
      by rw [← e, signBytes, List.take_left' (lc _)]⟩
  have lt4 (o : Outcome) : codeOf o < 4 := by cases o <;> simp [codeOf]
  unfold judge.Record.sign
  refine spec_bind (start_e _ b) fun r0 a0 => spec_bind (reader_codes_spec r0 b 2#usize _ a0.le (.inr rfl) (by omega)) ?_
  rintro ⟨res, r1⟩ ⟨q1, q2⟩
  simp only [show (2#usize).val = 2 from rfl, hA, a0.2.1, List.length_nil, Nat.sub_zero, List.drop_zero, zero_add] at q2
  have bad (no : ∀ z : Fin ℓ.K → Outcome, signBytes z ≠ bytes b.val) (c' : judge.Record) (hc' : Rest c c') :
      Rest c c' ∧ ((¬ ∃ z, signBytes z = bytes b.val ∧ SignOk O g j S list ct pick w p z) →
        Refuses (.Err (.Party c.l) : Res Unit) (.party (j.val + 1))) ∧
      ∀ z, signBytes z = bytes b.val → SignOk O g j S list ct pick w p z → (.Err (.Party c.l) : Res Unit) = .Ok () ∧ Outs c' z :=
    ⟨hc', fun _ => blames hl, fun z e => absurd e (no z)⟩
  split_ifs at q2 with c1 c2
  rotate_left
  · obtain ⟨-, rfl⟩ := q2
    refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok, a0.1]
    exact (spec_ok _).2 (bad (fun z e => c2 ((head z e).2 ▸ (codes_number fun _ => lt4 _).1)) c ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, -⟩ := q2
    refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok, a0.1]
    exact (spec_ok _).2 (bad (fun z e => c1 (head z e).1) c ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨q3, v, rfl, hv⟩ := q2
  generalize hx : (bytes b.val).take ((2 * ℓ.K + 7) / 8) = hd at head c2 hv
  obtain ⟨a1, lh⟩ := a0.next (r' := r1) (n := (2 * ℓ.K + 7) / 8) (y := hd) q1 (by rw [q3, a0.2.1]; simp) (by rw [a0.2.1]; exact c1)
    (by rw [a0.2.1, ← hx]; rfl)
  have ln : (nats v.val).length = ℓ.K := by simp [hv]
  have lv : v.val.length = ℓ.K := by simpa using ln
  have get (m : Fin ℓ.K) : (nats v.val)[m.val]! = Rust.number hd / 2 ^ (2 * m.val) % 2 ^ 2 := by
    rw [getElem!_pos _ _ (by omega)]; simp [hv]
  have code (z : Fin ℓ.K → Outcome) (e : signBytes z = bytes b.val) (m : Fin ℓ.K) : (nats v.val)[m.val]! = codeOf (z m) := by
    rw [get, (head z e).2, (codes_number fun _ => lt4 _).2]
  have total (z : Fin ℓ.K → Outcome) (e : signBytes z = bytes b.val) : b.val.length = (2 * ℓ.K + 7) / 8 + placeN (nats v.val) ℓ.K := by
    have := flat_take (f := fun m => outcomeBytes (z m)) ln (fun m => by rw [outcome_len, code z e]) ℓ.K le_rfl
    rw [List.take_of_length_le (by simp)] at this
    rw [← Rust.bytes_length, ← e, signBytes, List.length_append, lc, this]
  refine try_ok _ _ (spec_bind (place_spec h _ _ (by simp [deref_val]) (by simp; omega)) fun n hn' => spec_bind (take_e a1 n) ?_)
  rw [deref_val, show (alloc.vec.Vec.len v).val = ℓ.K by simpa using lv] at hn'
  rintro ⟨_, r2⟩ (⟨u, rfl, a2, lu⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (bad (fun z e => by have := total z e; simp only [List.nil_append, lh] at no; omega) _ ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩)
  refine try_ok _ _ (spec_bind (done_e a2) ?_)
  rintro _ (⟨rfl, all⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (bad (fun z e => by
      have := total z e; simp only [List.nil_append, List.length_append, lh, Rust.bytes_length] at no; omega) _ ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩)
  have h4 (m : Fin ℓ.K) : (nats v.val)[m.val]! < 4 := by rw [get]; exact Nat.mod_lt _ (by norm_num)
  refine try_ok _ _ (spec_bind (share_image_spec h hl hS hj) fun t ht => spec_bind (sums_new h.row.level) fun s hs =>
    spec_bind (sign_loop_spec hX h hj hS hct hlive hp { c with codes := v } hl hlist hw hr t ht lv h4 hn u (lu.trans hn') s hs _
      (by simpa using lv)) ?_)
  rintro ⟨_, s', ok1⟩ ⟨⟨rs, rfl, k1, k2⟩, k3, k4⟩
  dsimp only at k2 k3 k4
  generalize hz : decodeAll ℓ.K (nats v.val) (bytes u.val) = z0 at k2 k3 k4
  have e0 : signBytes z0 = bytes b.val := by
    rw [all, List.nil_append, signBytes, ← hz, decodeAll_bytes ln h4 (by rw [Rust.bytes_length, lu, hn']), ← codes_of lh c2]
    exact congrArg (codesBytes · ++ _) (funext fun m => by rw [decodeAll, decode_code (h4 m), get])
  obtain ⟨m0, -, hm0⟩ := spec_imp_exists (at_open h.row S.2 hS hl hj)
  have sane : Sane (placeOf ℓ j S.1) := places_sane ℓ h.row.mem _ (List.mem_of_getElem? hm0)
  have one (z : Fin ℓ.K → Outcome) (e : signBytes z = bytes b.val) (a : SignOk O g j S list ct pick w p z) : z = z0 := funext fun m => by
    have eu : bytes u.val = (List.finRange ℓ.K).flatMap fun m => outcomeBytes (z m) := by
      rw [all, List.nil_append, signBytes] at e
      exact (List.append_inj e (by rw [lc, lh])).2.symm
    rw [← hz, decodeAll, eu, flat_slot ln fun m => by rw [outcome_len, code z e], code z e, decode_self ((a.1 m).small sane)]
  refine spec_bind (show _ ⦃ fun b1 : Bool => b1 = true ↔ SignOk O g j S list ct pick w p z0 ⦄ from ?_) fun b1 hb1 => ?_
  · refine spec_ite (fun c3 => spec_bind (at_open h.row S.2 hS hl hj) fun a ha => spec_bind (place_at h.row ha) fun pl ⟨p1, p2⟩ =>
      spec_mono (sums_holds k4 ((List.length_filterMap_le ..).trans (by simp; omega)) h.row.level p2 _ p1.v) fun r hr' => ?_)
      fun c3 => (spec_ok _).2 ⟨nofun, fun a => absurd (k3.2 a.1) c3⟩
    rw [hr', SignOk, and_iff_right (k3.1 c3)]
  have l0 : c.l ≠ 0#u16 := fun e => by have : c.l.val = j.val + 1 := hl; rw [e] at this; simp at this
  cases b1
  · simp only [sets.first, judge.convict, if_true, Bool.false_eq_true, if_false, bind_tc_ok, if_neg l0]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, fun _ => blames hl, fun z e a => absurd (hb1.2 (one z e a ▸ a)) nofun⟩
  · simp only [sets.first, judge.convict, if_true, bind_tc_ok]
    refine (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, fun no => absurd ⟨z0, e0, hb1.1 rfl⟩ no, fun z e a => ⟨rfl, ?_, k1, fun m => ?_⟩⟩
    · exact List.ext_getElem (by simp [lv]) fun m h1 h2 => by
        rw [List.getElem_ofFn, ← code z e, getElem!_pos]
    · have := k2 (k3.2 (hb1.1 rfl).1) m
      have lt : m.val < rs.val.length := by rw [k1]; exact m.isLt
      rw [← one z e a, getElem!_pos rs.val _ lt] at this
      refine ⟨_, List.getElem?_eq_getElem lt, ?_⟩
      cases hm : z m <;> rw [hm] at this <;> exact this
end Rime.Tie.OpenTie
