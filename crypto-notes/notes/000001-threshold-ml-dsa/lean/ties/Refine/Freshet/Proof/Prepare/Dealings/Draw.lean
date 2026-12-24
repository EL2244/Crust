import Refine.Freshet.Proof.Prepare.Dealings.Keys
/-! # Round 3, first half: draw -/
noncomputable section
namespace Refine.Freshet.Prepare.Dealings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open ControlFlow
open Refine.Nilas (label branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves A32 A64 vidx sidx srange sto sfrom vrange vmut' vget vempty vpush
  get_last vfill zmut zref znew aext dext bytes_zeros' less times yes no party_loop upto_succ one_yes one_no mem_upto upto_get
  upto_ext owned_get small_cast8 bytes_cut bytes_get nats_get set_get! take_succ! idx_get not_mem_take get_mem byte_one)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen subVals)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem sized_first {α : Type} {rows : List (List α)} {n len : ℕ} (h : Sized rows n len) (h1 : 1 ≤ n) : rows[0]!.length = len :=
  h.2 _ (get_mem (h.1 ▸ h1))
theorem sized_push {α : Type} {rows : List (List α)} {n len : ℕ} (h : Sized rows n len) {v : List α} (hv : v.length = len) :
    Sized (rows ++ [v]) (n + 1) len :=
  ⟨by simp [h.1], fun r hr => (List.mem_append.1 hr).elim (h.2 r) fun e => by rw [List.mem_singleton.1 e, hv]⟩

theorem draw_loop_spec [X : Ext] (U : On X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (me : Usize) (sid : A64)
    (k : party.Keys) (d : deal.Dealing) (base : alloc.vec.Vec U32) (hm : me.val ∈ g.s.parties) (hk : (keysOf k).Ok g)
    (hb : nats base.val = 0 :: g.followers me.val) (hr : DealingRed d) (h1 : Sized (dealingOf d).low 1 ((shapeOf x).low g))
    (h2 : Sized (dealingOf d).high g.s.slots ((shapeOf x).high g)) :
    party.Joined.draw_loop ⟨1#usize, base.len⟩ me x sid grp.setting.n grp.setting.f grp.setting.t grp.setting.slots
      grp.setting.degree grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses
      grp.members grp.basis k d base ⦃ k' d' => k' = k ∧ DealingRed d' ∧ dealingOf d' = (g.followers me.val).foldl (fun d l =>
        d.addStream (stream O (bytes sid.val) me.val l (keysOf k).secrets[l - 1]! ((shapeOf x).low g + (shapeOf x).high g)))
          (dealingOf d) ∧ Sized (dealingOf d').low (g.s.f + 1) ((shapeOf x).low g) ∧
        Sized (dealingOf d').high (g.s.degree + 1) ((shapeOf x).high g) ∧ d'.digests = d.digests ∧ d'.back = d.back ⦄ := by
  have hs := U.group.setting.ok
  have s2 := hs.2
  obtain ⟨-, z1, -, -, -, -, z2, -, z3, -⟩ := hs.sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, y1, y2, -⟩ := hx.sizes hs
  obtain ⟨f1, -, f3⟩ := Group.followers_mem hs hm
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  have big := usize_big
  have lb : base.val.length = g.s.f + 1 := by simpa [f1] using congrArg List.length hb
  have lk : k.secrets.val.val.length = g.s.n := by simpa [keysOf] using hk.2.2.1
  generalize g.followers me.val = F at hb f1 f3
  unfold party.Joined.draw_loop
  refine party_loop _ (fun j (y : deal.Dealing) => DealingRed y ∧ dealingOf y = (F.take j).foldl (fun d l =>
      d.addStream (stream O (bytes sid.val) me.val l (keysOf k).secrets[l - 1]! ((shapeOf x).low g + (shapeOf x).high g)))
        (dealingOf d) ∧ Sized (dealingOf y).low (j + 1) ((shapeOf x).low g) ∧
      Sized (dealingOf y).high (g.s.slots + j) ((shapeOf x).high g) ∧ y.digests = d.digests ∧ y.back = d.back) _ g.s.f _ _
    (by simp [lb]) ⟨hr, rfl, h1, h2, rfl, rfl⟩ ?_ ?_
  · rintro i j it it' y hi hj e ⟨k1, k2, k3, k4, k5, k6⟩
    have el : (base.val[j + 1]!).val = F[j]! := by rw [← nats_get, hb]; rfl
    obtain ⟨l1, l2⟩ := mem_parties.1 (f3 (get_mem (f1 ▸ hj : j < F.length)))
    unfold party.Joined.draw_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, zref, vget base hi (by omega)]
    generalize hl : UScalar.cast .Usize base.val[j + 1]! = l
    replace hl : l.val = F[j]! := by rw [← hl, ← el]; simp
    apply spec_bind (low_spec U.wide U.group hx)
    intro a ha
    apply spec_bind (high_spec U.wide U.group hx)
    intro b hb'
    step as ⟨c, hc⟩
    step as ⟨p, hp⟩
    apply spec_bind (vidx _ p (by omega))
    intro s hs'
    apply spec_bind (label_stream_spec U.runs U.wide sid _ _ s c)
    rintro v ⟨v1, v2, v3⟩
    rw [small_cast8 me (by omega), small_cast8 l (by omega), hs', ← arrays_at _ (by omega), hp, hl, hc, ha, hb'] at v3
    have n1 : y.low.val.val.length = j + 1 := by simpa [dealingOf, rowsOf] using k3.1
    have n2 : y.high.val.val.length = g.s.slots + j := by simpa [dealingOf, rowsOf] using k4.1
    have n3 := sized_first k3 (by omega)
    apply spec_bind (add_stream_spec y v k1 v1 (by omega) (by omega) (by omega) (by omega))
    rintro y' ⟨q1, q2⟩
    have lv : (fq v.val).length = (shapeOf x).low g + (shapeOf x).high g := by rw [RangeKeys.fq_length]; omega
    refine (spec_ok _).2 ⟨_, rfl, q2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [take_succ! F (by omega), List.foldl_append, ← k2, q1, v3]; rfl
    · rw [q1]; exact sized_push k3 (by rw [List.length_take]; omega)
    · rw [q1]; exact sized_push k4 (by rw [List.length_drop]; omega)
    · exact (alloc.vec.Vec.ext _ _ (bytes_inj.1 (congrArg Dealing.digests q1))).trans k5
    · exact (alloc.vec.Vec.ext _ _ (bytes_inj.1 (congrArg Dealing.back q1))).trans k6
  · rintro it it' y e ⟨k1, k2, k3, k4, k5⟩
    unfold party.Joined.draw_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le f1.le] at k2
    exact (spec_ok _).2 ⟨_, rfl, rfl, k1, k2, k3, by rwa [z3, Nat.add_comm], k5⟩

theorem draw_spec [X : Ext] (U : On X O grp g) (seed : A64) (lasting : A32) (req : Slice U8) (x : party.Joined)
    (hx : Own g x.session.group ((joinedOf x).Ok g)) : x.draw grp req seed lasting ⦃ r =>
      Gives id drawnOf (DrawnGood g) r ((joinedOf x).draw O g (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄ := by
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  have big := usize_big
  generalize hS : Joined.draw O g _ _ _ _ = S
  unfold Joined.draw at hS
  unfold party.Joined.draw
  apply spec_bind (admit_spec U x req hx)
  rintro (P | e) hr
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show Joined.admit O g _ _ = _ from hr]; rfl
  obtain ⟨hr, good, ins, hl⟩ := hr
  rw [hr] at hS
  dsimp +instances only [Bind.bind, Except.bind] at hS
  obtain ⟨hm, hf⟩ : x.session.me.val ∈ g.s.parties ∧ (shapeOf x.session.shape).Fits g := good.1
  simp only [branch_ok, bind_tc_ok, znew, zref, lift]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  apply spec_bind (fresh_count_spec U.wide U.group hf)
  intro i2 hi2
  apply spec_bind (label_dealer_spec U.runs U.wide seed lasting _ req i1 i2)
  rintro ⟨coins, fresh⟩ ⟨c1, c2, c3, c4, c5⟩
  rw [hi1, hi, hn] at c1 c2 c5
  rw [hi2] at c4 c5
  simp only [uncurry_apply_pair]
  apply spec_bind (sfrom req _ (by omega))
  rintro parts ⟨p1, p2⟩
  apply spec_bind (encapsulate_all_spec U _ parts _ (by rw [deref_val]; exact ins) (by rw [deref_val]; omega)
    (by rw [deref_val]; omega))
  rw [deref_val, deref_val, p1, bytes_drop, c1, hn]
  generalize hK : sealAll O g _ _ _ = K
  rw [show sealAll O g _ _ (bytesG O _ (_ ++ (joinedOf x).session.sid ++ _) _) = K from hK] at hS
  rintro (k | e) hk
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    rw [show K = _ from hk] at hS
    exact (spec_ok _).2 hS.symm
  obtain ⟨rfl, ok'⟩ := hk
  simp only [branch_ok, bind_tc_ok]
  apply spec_bind (dealing_new_spec U.at hf _ _ _ (by rw [deref_val]; exact c3) (by rw [deref_val]; exact c4))
  rintro d ⟨d1, d2, d3, d4, d5, d6⟩
  rw [small_cast8 _ (by have := (mem_parties.1 hm).2; omega), deref_val, c5] at d1
  apply spec_bind (low_base_spec U.group _ hm)
  rintro base ⟨-, b2, -⟩
  apply spec_bind (draw_loop_spec U hf _ x.session.sid k d base hm ok' b2 d2 d3 d4)
  rintro ⟨_, d'⟩ ⟨rfl, e1, e2, e3, e4, e5, e6⟩
  simp only [uncurry_apply_pair]
  step as ⟨i5, hi5⟩
  apply spec_bind (RangeKeys.vfrom coins i5 (by omega))
  rintro s ⟨q1, q2⟩
  apply spec_bind (to_vec_spec s)
  intro rnd hrnd
  refine (spec_ok _).2 ⟨?_, ⟨good, fun l hl => mem_parties.2 (ins.2.2 l hl), ok', ?_, e3, e4, ?_, ?_⟩, e1⟩
  · rw [← hS]
    simp only [drawnOf, e2, d1, hrnd, q1, bytes_drop, c1, hi5, hn]
    rfl
  · simp only [drawnOf, bytes_length, hrnd]; omega
  · simp only [drawnOf, dealingOf, bytes_length, e5]; exact d5
  · simp only [drawnOf, dealingOf, bytes_length, e6]; exact d6

end Refine.Freshet.Prepare.Dealings
