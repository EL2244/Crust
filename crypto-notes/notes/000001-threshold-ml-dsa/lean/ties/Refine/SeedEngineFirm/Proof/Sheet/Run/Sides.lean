import Refine.SeedEngineFirm.Proof.Sheet.Run.Kinds
import Refine.SeedEngineFirm.Proof.Sheet.Run.Tests
import Refine.SeedEngineFirm.Proof.Sheet.Word
import Refine.SeedEngineFirm.Proof.Account.Forms
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngineFirm.Proof.Pads
import Refine.SeedEngineFirm.Proof.Vectors.Factors
import Refine.SeedEngineFirm.Proof.Vectors.Scales
/-! # Words at a holder and messages in a shadow -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}
open Vectors
open seed_engine.firm.account.record (Sent)

/-- The words of round r in the set L are still there. -/
def Live (c : Scene) (r : ℕ) (d : List store.Data) (L : ℕ → Prop) : Prop := ∀ f ∈ c.word, ∀ n, L n → ∃ h : n < d.length,
  IsVec (deg c.P) (deg c.P) (askRing (asks c.P r)[n]!) (asks c.P r)[n]!.count.val d[n] (f r n) ∧ (f r n).There ∧ ∀ h l, f r n = .two h l → h = 32
theorem Live.take {d L} (h : Live c r d L) (n : ℕ) : Live c r (d.set n .None) fun k => L k ∧ k ≠ n := fun f hf k hk => by
  obtain ⟨a, b⟩ := h f hf k hk.1
  exact ⟨by simpa, by rwa [List.getElem_set_ne (Ne.symm hk.2)]⟩
/-- The other side of a vector, whole or in points. -/
def IsOther (P : Plan) (l : Load) (d : store.Data) (v : Vec) : Prop := if IsWholeRing l.ring then
  IsVec (deg P) 1 l.ring ((l.places P).map fun a => (step P a.1).count.val).sum d v ∧ v.There else IsPoints (deg P) l.ring l.count d v
theorem whole_iff (ring : Batch.Ring) : program.Ring.whole ring = ok (decide (IsWholeRing ring)) := by cases ring <;> simp [program.Ring.whole, IsWholeRing]
theorem commits {bits ring} (h : FirmRing bits ring) (hb : bits ≤ 22) (w : IsWholeRing ring) : Commits ring := by
  rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, h1, ⟨rfl, -⟩ | ⟨rfl, e⟩⟩ <;> simp_all [IsWholeRing, Commits]
  omega
theorem check_of {ring} (h : Commits ring) : CheckRing ring ∧ Served ring := by
  rcases h with rfl | rfl | rfl | ⟨n, rfl, a, b⟩ <;> simp [CheckRing, Served]; omega
theorem has_lane {m ring n d v} (hr : LaneRing ring) (h : IsPoints m ring n d v) : v.Has ring n := by
  rcases hr with rfl | rfl | rfl <;> exact (IsVec.has h.1 h.2).2
theorem zero_points (W : Words64) {m : Usize} (hm : Degree m.val) {ring} (hr : LaneRing ring) (n : Usize) (hn : n.val < cap) :
    firm.mirror.zeros ring n m ⦃ d => IsPoints m.val ring n.val d (.zero ring n.val) ⦄ := by
  refine spec_mono ((blanks_holds W).1 ring n m (.inl hm) (by rcases hr with rfl | rfl | rfl <;> simp [RingOk, PlainRing, ShortRing])
    (by rcases hr with rfl | rfl | rfl <;> simp [Served]) (by simp [cap] at hn; omega) _ hm fun _ => rfl) fun d h => ?_
  rcases hr with rfl | rfl | rfl <;> exact ⟨h, nofun⟩
theorem nought_spec (W : Words64) {t} (ht : Valid t) {a l} (ha : IsLoad a l) (hr : LaneRing l.ring) (hc : l.count < cap) :
    firm.account.sides.nought t a ⦃ d => IsPoints (degreeOf t) l.ring l.count d (.zero l.ring l.count) ⦄ := by
  obtain ⟨f1, f2, f3, -⟩ := ha.fields
  unfold firm.account.sides.nought
  simp only [Pads.class_eq, bind_tc_ok]
  refine spec_bind (Pₘ := (· = l.ring)) (by rw [f1, f2]; rcases hr with e | e | e <;> simp [e, classAt, classOf]) ?_
  rintro _ rfl
  step as ⟨e, he⟩
  rw [← f3, ← he.2.1]
  exact zero_points W (he.2.1 ▸ he.1) hr _ (f3 ▸ hc)
/-- Minus a whole vector. -/
theorem negated (W : Words64) {m ring} (hm : Degree m) (h : Commits ring) (n : Usize) (hn : n.val < cap) {d v} (hd : IsVec m 1 ring n.val d v) (t : v.There) :
    (do let z ← firm.mirror.zeros ring n 1#usize; firm.account.forms.minus ring z d) ⦃ r => IsVec m 1 ring n.val r v.neg ∧ v.neg.There ⦄ := by
  obtain ⟨c1, c2⟩ := check_of h
  refine spec_bind ((blanks_holds W).1 ring n 1#usize (.inr rfl) (Entries.check_ok c1) c2 (by simp [cap] at hn; omega) m hm (by simp)) fun z hz => ?_
  have main : ∀ {R T : Type} [CommRing R] {C : Field R T}, Account.Carries C → C.whole = ring → (∀ r y, C.Holds r y → y.length = n.val → IsVec m 1 ring n.val r (C.wrap y)) →
      C.values (.zero ring n.val) = List.replicate n.val 0 → C.wrap (C.values v.neg) = v.neg → v.neg.There →
      firm.account.forms.minus ring z d ⦃ r => IsVec m 1 ring n.val r v.neg ∧ v.neg.There ⦄ := fun {R T _ C} A e back zero wrap there => by
    obtain ⟨a1, a2, -⟩ := A.read (.inl e.symm) hz (Vec.has_zero ..).there
    obtain ⟨b1, b2, b3, -⟩ := A.read (.inl e.symm) hd t
    refine spec_mono (e ▸ A.minus z d _ _ a1 (.inl b1) (by omega)) fun r hr => ⟨?_, there⟩
    rw [zero, show List.zipWith (· - ·) (List.replicate n.val 0) (C.values v) = C.values v.neg by
      rw [b3]; exact List.ext_getElem (by simp [b2]) fun _ _ _ => by simp] at hr
    exact wrap ▸ back r _ hr (by rw [b3]; simpa)
  rcases h with rfl | rfl | rfl | ⟨k, rfl, k1, k2⟩
  · obtain ⟨a, rfl, rfl, -⟩ := hd.k t
    exact main (Account.carriesK W) rfl (by rintro _ _ ⟨l, rfl, -, rfl⟩ h; exact ⟨rfl, by simpa [fieldK, checkK] using h, rfl⟩) rfl rfl nofun
  · obtain ⟨a, rfl, rfl, -⟩ := hd.f t
    exact main (Account.carriesF W) rfl (by rintro _ _ ⟨l, rfl, g, rfl⟩ h; exact ⟨rfl, by simpa [fieldF, checkF] using h, g, rfl⟩) rfl rfl nofun
  · obtain ⟨a, rfl, rfl, -⟩ := hd.p26 t
    exact main (Account.carriesP W) rfl (by rintro _ _ ⟨l, rfl, g, rfl⟩ h; exact ⟨rfl, by simpa [fieldP, checkP] using h, g, rfl⟩) rfl rfl nofun
  · obtain ⟨a, rfl, rfl, k3, la, ua⟩ := hd.lam t
    obtain ⟨b, rfl, eb, -, lb, ub⟩ := hz.lam nofun
    simp only [firm.account.forms.minus, Mirror.copy_eq, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair, firm.account.forms.width, store.Data.l]
    refine spec_bind (Account.zip_less (G := fun x : lam.Lam => Under k.val x.val) (φ := elL k.val) (op := (lam.Lam.minus · · k)) (f := (· - ·))
      (fun a b _ _ => Polys.lam_minus a b k (by omega)) b.slice a.deref ub (by simpa using ua) (by rw [deref_val, la]; exact lb.le)) fun r h => (spec_ok _).2 ⟨?_, nofun⟩
    have e : r.val.map (elL k.val) = (a.val.map (elL k.val)).map (- ·) := by
      rw [h.2, show b.slice.val.map (elL k.val) = List.replicate n.val 0 from (by simpa [Vec.zero] using eb.symm : b.val.map (elL k.val) = _), deref_val]
      exact List.ext_getElem (by simp [la]) fun _ _ _ => by simp
    exact ⟨⟨k, rfl, rfl, k3⟩, by simpa [la] using congrArg List.length e, h.1, by rw [vec_mk_val, e]⟩
theorem inE_one {m : ℕ} (h : Degree m) : inE m 1 = 1 := by
  rcases h with rfl | rfl | rfl <;> simp [inE, Finset.sum_range_succ, bitK]
theorem less_spec (W : Words64) {B : Plan} (h : Online B) (h1 : 1 ≤ r) (h2 : r ≤ rounds B) {l} (hl : l ∈ loads B r) {a} (ha : IsLoad a l) (n : Usize)
    (hn : IsWholeRing l.ring → n.val = ((l.places B).map fun a => (step B a.1).count.val).sum ∧ n.val < cap ∧ Commits l.ring) (b : Slice U8) :
    firm.account.sides.less B.terms a n b ⦃ x => Matches (fun d v => IsOther B l d v.neg) x (orElse .Malformed (if IsWholeRing l.ring then
      decode l.ring ((l.places B).map fun a => (step B a.1).count.val).sum (bytes b.val) else takeBundle (deg B) l (bytes b.val))) ⦄ := by
  obtain ⟨f1, f2, f3, -⟩ := ha.fields
  have ht := h.laid.terms
  have hm := (degree_of ht).1
  unfold firm.account.sides.less IsOther
  rw [whole_iff, f2, bind_tc_ok]
  by_cases w : IsWholeRing l.ring <;> simp only [w, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · obtain ⟨n1, n2, n3⟩ := hn w
    obtain ⟨z, ez, -⟩ := spec_imp_exists ((blanks_holds W).1 l.ring n 1#usize (.inr rfl) (Entries.check_ok (check_of n3).1) (check_of n3).2
      (by simp [cap] at n2; omega) _ hm (by simp))
    have neg := fun d v => negated W hm n3 n n2 (d := d) (v := v)
    simp only [ez, bind_tc_ok, ← n1] at neg ⊢
    step with decode_spec W (deg B) l.ring n b (Entries.check_ok (check_of n3).1) (by simp [cap] at n2; omega) as ⟨x, k0⟩
    rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨d, v, rfl, k, hd⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
    · exact (spec_ok _).2 rfl
    · exact spec_bind (neg d v hd (has_of_decode (Entries.check_ok (check_of n3).1) k).there) fun _ h => (spec_ok _).2 h
  have P : Pointed (deg B) l := by
    have pos : 0 < deg B := hm.bounds.1.trans_lt' (by norm_num)
    rcases h.kind h1 h2 hl with ⟨s, most, k, -⟩ | ⟨q, k, -, -, -, e1, e2⟩ | ⟨q, k, -, -, e0, e1, e2⟩
    · exact k.pointed pos
    · have S := h.place k.place.1
      have c := (h.laid.toFramed.sized k.place.1).count
      have lane : LaneRing l.ring := by
        rcases k.ring ▸ S.ring with (e | e | e | e) | (e | e) | ⟨n, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> simp_all [LaneRing, IsWholeRing]
        have := (S.wide n (k.ring ▸ e)).1; simp [k.place.2.1] at this
      rcases lane with e | e | e <;> refine ⟨by simp [LaneRing, e], ?_, ?_⟩ <;> simp only [e1, e2, e, wordCount, ringBytes, reduceCtorEq, if_true, if_false,
        exists_false, or_false, or_self, Nat.mul_comm] <;> first | exact c | exact ((upto_le pos).2).trans_lt c
    · exact ⟨by simp [LaneRing, e0], e1 ▸ (h.laid.toFramed.sized k.place.1).count, by simp [e0, e2]⟩
  have take := take_spec W ht ha P b
  rcases P.ring with lane | ⟨k, e, k1, k2⟩
  · step with nought_spec W ht ha lane P.count as ⟨z, hz⟩
    have main : (do
        let i ← mldsa.ring.Q - 1#u32
        let i1 ← fp.MOD - 1#u32
        let i3 ← lift (IScalar.hcast .Usize (read_discriminant a.ask.class : Isize))
        let less ← Array.index_usize (Array.make 3#usize [1#u32, i, i1]) i3
        let r ← bundle.firm.take B.terms a b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do let sum1 ← bundle.firm.add_scaled B.terms a.ask.class z val less; ok (core.result.Result.Ok sum1)
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual store.Data (core.convert.FromSame Abort) residual)
        ⦃ x => Matches (fun d v => IsPoints (deg B) l.ring l.count d v.neg) x (orElse .Malformed (takeBundle (deg B) l (bytes b.val))) ⦄ := by
      have q : mldsa.ring.Q.val = 8380417 := Mldsa.Q_val
      have p : fp.MOD.val = 1021 := by simp [fp.MOD]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have no := (Pads.class_no a.ask.class).2
      have c3 : classNo a.ask.class < 3 := by rw [f1]; rcases lane with e | e | e <;> simp [e, classAt, classOf, classNo]
      simp only [Std.lift, bind_tc_ok]
      step as ⟨x, hx⟩
      have F : IsFactor (deg B) (classAt l.ring) x ⟨1, -1, 1, 1, -1, 1⟩ := by
        rw [hx, ← getElem!_pos, no, f1, Array.make_val]
        rcases lane with e | e | e <;> simp only [e, classAt, classOf, classNo, IsFactor, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero,
          List.getElem!_cons_succ]
        · exact ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (hm.bounds.1.trans_lt' (by norm_num))), inE_one hm⟩
        · exact ⟨by rw [show i.val = 8380416 by omega]; decide, by rw [res, show i.val = 8380416 by omega]; decide⟩
        · exact ⟨by omega, by rw [resS, show i1.val = 1020 by omega]; decide⟩
      step with take as ⟨o, k0⟩
      rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨d, v, rfl, k, hd⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, show takeBundle (deg B) l _ = _ from k]
      · exact (spec_ok _).2 rfl
      refine spec_bind (f1 ▸ scales W B.terms l.ring l.count z d x _ v _ ht lane P.count hz hd F) fun y hy => (spec_ok _).2 ?_
      have has := has_lane lane hd
      rw [(has.scale _).zero_add] at hy
      rwa [show v.scale ⟨1, -1, 1, 1, -1, 1⟩ = v.neg by
        rcases lane with e | e | e <;> rw [e] at has <;> rw [has.1] <;> simp [Vec.neg, Vec.scale, CharTwo.neg_eq]] at hy
    rcases lane with e | e | e <;> rw [e] at main ⊢ <;> exact main
  · have M := umax W
    have c := P.count
    have h8 := hm.bounds.2.1
    unfold firm.account.sides.nought
    simp only [Pads.class_eq, f1, f2, e, classAt, classOf, bind_tc_ok, bind_assoc, List.getD_cons_succ, List.getD_cons_zero, reduceCtorEq, decide_false,
      Bool.false_eq_true, if_false]
    step as ⟨s, hs⟩
    step with Mirror.zeros_spec W (.Z k) a.ask.count s.m (deg B) (hs.2.1 ▸ h8) (.inr (.inl (.inl ⟨k, .inl rfl, k1, k2⟩))) ⟨nofun, nofun⟩
      (by simp [cap] at c; omega) as ⟨z, _, hz⟩
    obtain ⟨z, rfl, ez⟩ := hz k rfl
    step with take as ⟨o, k0⟩
    rw [e] at k0
    rcases Take.cases k0 with ⟨rfl, g⟩ | ⟨d, v, rfl, g, x, rfl, lx, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, show takeBundle (deg B) l _ = _ from g]
    · exact (spec_ok _).2 rfl
    unfold firm.account.forms.minus firm.account.forms.minus_wide firm.account.forms.minus_wide_loop
    simp only [(blanks_holds W).2.1, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift, store.Data.wide, uncurry_apply_pair, bind_assoc]
    have lz : z.slice.val.length = x.val.length := by rw [show z.slice.val = z.val from rfl, ez, lx, hs.2.1, f3]; simp
    refine spec_bind (set_loop (fun s : Slice U64 => s.val) _ (fun i y => (y.val : Lam k.val) = -((nats x.val)[i]! : ℕ)) (fun _ => True) _ _ z.slice (by simp) (by simp)
      trivial ?_ fun it it' s e => by simp [firm.account.forms.minus_wide_loop.body, e]) fun y ⟨y1, _, y2, _⟩ => (spec_ok _).2 ⟨⟨y⟩, rfl, y1.trans (lz.trans lx), ?_⟩
    · intro i it it' s _ hi e hl _ same
      have : i.val < s.val.length := by rw [hl]; simpa using hi
      have : i.val < x.deref.val.length := by rw [deref_val]; omega
      simp only [firm.account.forms.minus_wide_loop.body, e, bind_tc_ok, Std.lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨s1, hs1⟩
      refine ⟨_, _, rfl, by rw [hs1, Slice.set_val_eq], ?_⟩
      have u0 : u.val = 0 := by rw [hu, ← getElem!_pos s.val, same, show z.slice.val = z.val from rfl, ez, getElem!_pos _ _ (by rw [← ez]; exact hl ▸ ‹i.val < s.val.length›)]; simp
      have ev : (nats x.val)[i.val]! = v.val := by rw [Start.nats_get _ _ (by simpa using this), hv]; simp only [deref_val]
      have := v.hBounds
      rw [ev, core.num.U64.wrapping_sub_val_eq, u0, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← Nat.mod_add_div (_ + v.val) (2 ^ 64), Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, two_pow_L (by omega), zero_mul, add_zero]
      simp [UScalar.size, U64.size, U64.numBits] at *
      rw [show (18446744073709551616 - v.val + v.val) % 18446744073709551616 = 0 by omega]; simp
    · simp only [Vec.neg, pointsZ, List.map_map, vec_mk_val]
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      simp only [Function.comp, along, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Nat.mul_le_mul_right l.count (show j + 1 ≤ deg B from Finset.mem_range.1 hj)
      have lt : j * l.count + i < y.val.length := by
        rw [y1, lz, lx]; rw [Nat.add_mul] at this; have := List.mem_range.1 hi; change _ < deg B * _; omega
      rw [Start.nats_get _ _ lt, ← getElem!_pos y.val, y2 _ (by simp) (lt.trans_eq y1), neg_mul]; rfl
theorem worded_spec (W : Words64) (h : Staged c p st lines last) (h1 : 1 ≤ r) (h2 : r ≤ last) (hi : i < (loads c.P r).length) {a} (ha : IsLoad a (loads c.P r)[i])
    (n j : Usize) (hj : j.val = c.j) (hn : IsWholeRing (loads c.P r)[i].ring → n.val = (((loads c.P r)[i].places c.P).map fun a => (step c.P a.1).count.val).sum ∧
      n.val < cap ∧ Commits (loads c.P r)[i].ring) (d : Slice store.Data) {L f} (hf : c.word = some f) (live : Live c r d.val L)
    (mine : ∀ k ∈ (loads c.P r)[i].word, L k) : firm.account.sides.worded c.P.terms a n j d ⦃ x d' => let l := (loads c.P r)[i]
      IsOther c.P l x (l.word.elim (.zero l.ring l.count) fun k => if IsWholeRing l.ring then weighedWord c.P.terms l.ring
        ((l.places c.P).map fun a => (step c.P a.1).count.val).sum l.senders c.j (f r k)
        else narrowed l.ring (if l.Plain then (f r k).scale (c.factor l 0) else f r k)) ∧ Live c r d'.val fun k => L k ∧ l.word ≠ some k ⦄ := by
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := ha.fields
  have O := h.plan
  have ht := O.laid.terms
  have hm := (degree_of ht).1
  have r2 := h2.trans h.check.2.2.1
  have K := O.kind h1 r2 (List.getElem_mem hi)
  have fw : a.word.map (·.val) = (loads c.P r)[i].word := by rw [ha.2]
  have pre : preparers c.P < 2 ^ c.P.terms.n.val := (O.asks W r2).1
  have jn : j.val < c.P.terms.n.val := hj ▸ Finset.mem_range.1 (members_subset pre h.sheet.2.2.1)
  unfold firm.account.sides.worded IsOther
  generalize el : (loads c.P r)[i] = l at *
  rcases ew : a.word with _ | k <;> simp only [ew, Option.map_none, Option.map_some] at fw <;> simp only [← fw, Option.elim_none, Option.elim_some]
  · obtain ⟨_, _, -, k⟩ | ⟨_, -, -, k, -⟩ | ⟨q, k, -, -, e, e1, -⟩ := K
    iterate 2 simp [← fw] at k
    simp only [show ¬ IsWholeRing l.ring by simp [e, IsWholeRing], if_false]
    exact spec_bind (nought_spec W ht ha (by simp [LaneRing, e]) (e1 ▸ (O.laid.toFramed.sized k.place.1).count)) fun _ z =>
      (spec_ok _).2 ⟨z, fun g hg n hn => live g hg n hn.1⟩
  obtain ⟨lt, hv, there, two⟩ := live f hf k.val (mine _ fw.symm)
  obtain ⟨-, ask⟩ := ask_at O.facts.1 h1 i hi (el ▸ fw.symm)
  rw [el] at ask
  step as ⟨x, back, hx, hb⟩
  have rest : Live c r (back .None).val fun n => L n ∧ some k.val ≠ some n := by
    rw [hb, Slice.set_val_eq]; exact fun g hg n hn => live.take k.val g hg n ⟨hn.1, fun e => hn.2 (by rw [e])⟩
  have U : a.senders.val < 2 ^ c.P.terms.n.val := by
    rcases K with ⟨_, _, k, -⟩ | ⟨_, -, -, -, k, -⟩ | ⟨_, -, -, k, -⟩
    exacts [f4 ▸ k.senders ▸ pre, f4 ▸ k ▸ pre, by simp [← fw] at k]
  have small : l.count < 2 ^ 32 := O.count h1 r2 (el ▸ List.getElem_mem hi)
  simp only [ask, askFor, askRing, Mirror.word_val (show l.count ≤ Usize.max by have := usize_big; omega), ← hx] at hv
  simp only [core.mem.replace, uncurry_apply_pair, whole_iff, f2, bind_tc_ok]
  by_cases w : IsWholeRing l.ring <;> simp only [w, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · obtain ⟨n1, n2, n3⟩ := hn w
    obtain ⟨_, _, k, -⟩ | ⟨q, k, -, -, -, e1, -⟩ | ⟨_, -, -, k, -⟩ := K
    · rcases k.ring with (e | e | e) | ⟨_, e, -⟩ <;> simp [e, IsWholeRing] at w
    swap; · simp [← fw] at k
    simp only [k.places, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at n1 ⊢
    have same : (unitRing (classNo (classAt l.ring)), l.count) = wordsFor (degreeOf c.P.terms) l.ring n.val := by
      rw [e1, ← n1]
      have : ∀ y, y * 256 / deg c.P = 256 / deg c.P * y := fun y => by rcases hm with e | e | e <;> simp only [show deg c.P = _ from e] <;> omega
      rcases n3 with e | e | e | ⟨_, e, -⟩ <;> simp [e, classAt, classOf, classNo, unitRing, wordsFor, wordCount, this, show degreeOf c.P.terms = deg c.P from rfl]
    refine spec_bind ((wholes_holds W).1 c.P.terms l.ring n x _ ht n2 there (by rw [← same]; exact hv) two) fun y hy => ?_
    rw [if_pos (by rcases n3 with e | e | e | ⟨_, e, -⟩ <;> simp [e])] at hy
    refine spec_bind (weighed_spec W ht n3 hy (by rcases n3 with e | e | e | ⟨_, e, -⟩ <;> simp [e, wholeOf, wholeF, Vec.There]) a.senders j U jn) fun z hz =>
      (spec_ok _).2 ⟨?_, rest⟩
    rwa [f4, hj, n1] at hz
  have kind : LaneRing l.ring ∨ ∃ n, l.ring = .Z n ∧ n.val ≤ 32 ∧ 1 ≤ n.val ∧ l.Packed := by
    obtain ⟨s, _, k, -⟩ | ⟨q, k, -⟩ | ⟨_, -, -, k, -⟩ := K
    · refine k.ring.imp id fun ⟨n, e, a1, _⟩ => ⟨n, e, ?_, a1, s, k.carry⟩
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s (packed_ne (el ▸ List.getElem_mem hi) k.carry)
      have := ((O.place (k.places x hx).1).wide n ((k.places x hx).2.1.trans e)).2; omega
    · have S := O.place k.place.1
      rcases k.ring ▸ S.ring with (e | e | e | e) | (e | e) | ⟨n, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> simp_all [LaneRing, IsWholeRing]
      have := (S.wide n (k.ring ▸ e)).1; simp [k.place.2.1] at this
    · simp [← fw] at k
  rcases kind with lane | ⟨b, e, b1, b2, pk⟩
  · have main : (do
        let sum ← firm.account.sides.nought c.P.terms a
        let i ← firm.account.sides.word_weight c.P.terms a j
        let sum1 ← bundle.firm.add_scaled c.P.terms a.ask.class sum x i
        ok (sum1, back .None)) ⦃ y d' => IsPoints (deg c.P) l.ring l.count y (narrowed l.ring (if l.Plain then (f r k.val).scale (c.factor l 0) else f r k.val)) ∧
          Live c r d'.val fun n => L n ∧ some k.val ≠ some n ⦄ := by
      have pts : IsPoints (deg c.P) l.ring l.count x (f r k.val) := by rcases lane with e | e | e <;> rw [e] at hv ⊢ <;> exact ⟨hv, there⟩
      step with nought_spec W ht ha lane (by simpa [cap] using small) as ⟨z, hz⟩
      refine spec_bind (Pₘ := fun y => IsFactor (deg c.P) (classAt l.ring) y (if l.Plain then c.factor l 0 else 1)) ?_ fun y hy => ?_
      · have one : IsFactor (deg c.P) (classAt l.ring) 1#u32 1 := by
          rcases lane with e | e | e <;> simp only [e, classAt, classOf, IsFactor, List.getD_cons_zero, List.getD_cons_succ]
          · exact ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (hm.bounds.1.trans_lt' (by norm_num))), inE_one hm⟩
          · exact ⟨by decide, rfl⟩
          · exact ⟨by decide, rfl⟩
        unfold firm.account.sides.word_weight Load.Plain Scene.factor Load.Packed
        rw [← f6]
        cases a.carry <;> simp only [carryOf, reduceCtorEq, exists_false, if_false, spec_ok, one, Carry.plain.injEq, exists_eq', if_true]
        rw [f1, ← f4, ← hj]
        exact ((factors c.P.terms j 0#usize 0#usize a.senders ht jn (by simp) U).2.2 0#usize ht.2.2.2.2.1).2.2 _
          (by rcases lane with e | e | e <;> simp [e, classAt, classOf, classNo])
      refine spec_bind (f1 ▸ scales W c.P.terms l.ring l.count z x y _ _ _ ht lane (by simpa [cap] using small) hz pts hy) fun u hu => (spec_ok _).2 ⟨?_, rest⟩
      have has := has_lane lane pts
      rw [(has.scale _).zero_add] at hu
      rwa [show narrowed l.ring (if l.Plain then (f r k.val).scale (c.factor l 0) else f r k.val) = (f r k.val).scale (if l.Plain then c.factor l 0 else 1) by
        rcases lane with e | e | e <;> rw [e] at has ⊢ <;> split <;>
          first | rfl | (rw [has.1]; simp [narrowed, Vec.scale, show (1 : Weights) = ⟨1, 1, 1, 1, 1, 1⟩ from rfl])]
    rcases lane with e | e | e <;> rw [e] at main ⊢ <;> exact main
  · rw [e] at hv ⊢
    refine (spec_ok _).2 ⟨?_, rest⟩
    obtain ⟨y, u, rfl, ev, -, ly, -⟩ := hv.z there
    obtain rfl := two _ _ ev
    rw [if_neg (by obtain ⟨_, k⟩ := pk; rintro ⟨_, k'⟩; rw [k] at k'; cases k'), ev]
    exact ⟨y, rfl, ly, by simp only [narrowed, Vec.ls]; rw [map_pointsZ (m := deg c.P) hm b2 b1]⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
