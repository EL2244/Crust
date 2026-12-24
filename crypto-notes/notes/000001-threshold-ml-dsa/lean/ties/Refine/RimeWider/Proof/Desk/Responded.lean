import Refine.RimeWider.Proof.Desk.Sums
/-! # The last step of the coordinator -/
noncomputable section
namespace Refine.RimeWider.Desks
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index)

/-- The number of entries up to the first that holds a value. -/
def triedOf {α : Type} (l : List (Option α)) : ℕ := min l.length (l.findIdx (·.isSome) + 1)
theorem tried_some {α : Type} {l : List (Option α)} {a : α} (h : l.findSome? id = some a) (x : Option α) :
    (l ++ [x]).findSome? id = some a ∧ triedOf (l ++ [x]) = triedOf l := by
  obtain ⟨o, ho, e⟩ := List.exists_of_findSome?_eq_some h
  have k : l.findIdx (·.isSome) < l.length := List.findIdx_lt_length_of_exists ⟨o, ho, by rw [show o = some a from e]; rfl⟩
  refine ⟨by rw [List.findSome?_append, h]; rfl, ?_⟩
  rw [triedOf, triedOf, List.findIdx_append, if_pos k, List.length_append]; omega
theorem tried_none {α : Type} {l : List (Option α)} (h : l.findSome? id = none) (x : Option α) :
    (l ++ [x]).findSome? id = x ∧ triedOf (l ++ [x]) = triedOf l + 1 := by
  have k : l.findIdx (·.isSome) = l.length := List.findIdx_eq_length.2 fun o ho => by
    have := List.findSome?_eq_none_iff.1 h o ho
    rw [show o = none from this]; rfl
  refine ⟨by rw [List.findSome?_append, h]; cases x <;> rfl, ?_⟩
  rw [triedOf, triedOf, List.findIdx_append, k, if_neg (lt_irrefl _), List.length_append, List.length_singleton]; omega
theorem forM_succ (f : ℕ → Except Why Unit) (n : ℕ) : (List.range (n + 1)).forM f = ((List.range n).forM f >>= fun _ => f n) := by
  rw [List.range_succ]
  generalize List.range n = l
  induction l with
  | nil => show (f n >>= fun _ => pure ()) = f n; cases f n <;> rfl
  | cons a l ih =>
    show (f a >>= fun _ => (l ++ [n]).forM f) = ((f a >>= fun _ => l.forM f) >>= fun _ => f n)
    rw [ih]; cases f a <;> rfl
/-- The word w is 0 if the tests s passed, and else the party that they name. -/
def Names (w : U16) (s : Except Why Unit) : Prop := w.val = 0 ∧ s = .ok () ∨ w.val ≠ 0 ∧ s = .error (.party w.val)

variable [rime_wider.Ext] {φ : Fns} {y : group.Group} {g : Group} (hg : IsGroup φ y g) {x : coordinator.Session} {d : Desk} (hs : IsDesk x d)
include hg hs
theorem responded_loop_spec (vs : Values) (lv : vs.val.length = (members d.S).length)
    (len : ∀ j (hj : j < vs.val.length), vs.val[j].val.length = 3680 * d.picks.length) :
    coordinator.Session.responded_loop ⟨0#usize, x.picks.len⟩ x.signers x.picks y vs none 0#u16 0#u64 ⦃ found wide tried =>
      let made := d.picks.mapIdx fun m p => g.combine φ p (Desk.summed g (owned vs.val) m p)
      Names wide ((List.range d.picks.length).forM fun m => blame (members d.S) fun j => Narrow m (valueOf d.S (owned vs.val) j)) ∧
        (wide.val = 0 → Option.Rel Same found (made.findSome? id) ∧ tried.val = triedOf made) ⦄ := by
  have h0 := zero_not_mem hs.set.2.2
  have lp := hs.picks.1.length_eq
  have few := hs.picks.2.1
  generalize hmade : (d.picks.mapIdx fun m p => g.combine φ p (Desk.summed g (owned vs.val) m p)) = made
  have lm : made.length = d.picks.length := by rw [← hmade, List.length_mapIdx]
  let I (n : ℕ) (s : Option (alloc.vec.Vec U8) × U16 × U64) :=
    Names s.2.1 ((List.range n).forM fun m => blame (members d.S) fun j => Narrow m (valueOf d.S (owned vs.val) j)) ∧ s.2.2.val ≤ n ∧
      (s.2.1.val = 0 → Option.Rel Same s.1 ((made.take n).findSome? id) ∧ s.2.2.val = triedOf (made.take n))
  unfold coordinator.Session.responded_loop
  refine index_loop _ I _ _ _ _ (by simp) ⟨.inl ⟨rfl, rfl⟩, le_rfl, fun _ => ⟨.none, rfl⟩⟩ ?_ ?_
  · rintro m it it' ⟨found, wide, tried⟩ hm e ⟨i1, i0, i2⟩
    have hm : m.val < d.picks.length := by simpa [lp] using hm
    dsimp only at i1 i0 i2
    have pick := (List.forall₂_iff_get.1 hs.picks.1).2 m.val (by omega) hm
    obtain ⟨small, -⟩ := hs.picks.2.2 _ (List.getElem_mem hm)
    generalize hp : d.picks[m.val] = p at small
    unfold coordinator.Session.responded_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, hu⟩
    replace pick : IsPick u p := hu ▸ hp ▸ pick
    refine spec_bind (AllLive.Tie.steer_offset_spec _ pick.offset) fun z ⟨z1, z2, z3⟩ => ?_
    refine spec_bind (add_responses_spec _ vs m _ (by rw [deref_val]; exact hs.set.2.1) h0 lv (by omega) (fun j hj => by
      rw [len j hj]; omega) z1 z2) ?_
    rintro ⟨first, w⟩ ⟨f1, w1, w2, w3⟩
    simp only [uncurry_apply_pair]
    have pass : (if wide = 0#u16 then ok ((⟨w⟩ : alloc.vec.Vec Poly), first) else ok (⟨w⟩, wide) : Result _) ⦃ v k => v = ⟨w⟩ ∧
        Names k ((List.range (m.val + 1)).forM fun m => blame (members d.S) fun j => Narrow m (valueOf d.S (owned vs.val) j)) ∧
        (k.val = 0 → wide.val = 0 ∧ first.val = 0) ⦄ := by
      rw [forM_succ]
      split <;> rename_i k <;> rw [spec_ok]
      · have k0 : wide.val = 0 := by rw [k]; rfl
        rw [(i1.resolve_right fun c => c.1 k0).2, ok_bind]
        refine ⟨rfl, ?_, fun h => ⟨k0, h⟩⟩
        rcases blame_cases (P := fun j => Narrow m.val (valueOf d.S (owned vs.val) j)) h0 (by simp) f1 with ⟨a, b, -⟩ | ⟨a, b⟩
        exacts [.inl ⟨a, b⟩, .inr ⟨a, b⟩]
      · have k0 : wide.val ≠ 0 := fun c => k (UScalar.eq_of_val_eq c)
        rw [(i1.resolve_left fun c => k0 c.1).2, err_bind]
        exact ⟨rfl, .inr ⟨k0, rfl⟩, fun h => absurd h k0⟩
    refine spec_bind pass ?_
    rintro ⟨_, k⟩ ⟨rfl, k1, k2⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (less_fraction_spec hg u.c pick.c.1 (pick.c.2 ▸ small) w w1 w2) fun t ⟨t1, t2, t3⟩ => ?_
    have grow : made.take (m.val + 1) = made.take m.val ++ [g.combine φ p (Desk.summed g (owned vs.val) m.val p)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp only [← hmade, List.getElem_mapIdx, hp]
    cases found with
    | some σ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).2 ⟨_, rfl, k1, by show tried.val ≤ _; omega, fun h => ?_⟩
      obtain ⟨r, c⟩ := i2 (k2 h).1
      generalize ho : (made.take m.val).findSome? id = o at r
      cases r with | some r =>
      rw [grow, (tried_some ho _).1, (tried_some ho _).2]; exact ⟨.some r, c⟩
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      refine spec_bind (U64.add_spec (by simp only [U64.max, U64.numBits, UScalarTy.numBits]; show _ + 1 ≤ _; omega)) fun n hn => ?_
      have hn : n.val = tried.val + 1 := hn
      refine spec_bind (combine_spec hg pick _ (by rw [deref_val]; exact t2)) fun o ho =>
        (spec_ok _).2 ⟨_, rfl, k1, by show n.val ≤ _; omega, fun h => ?_⟩
      obtain ⟨r, c⟩ := i2 (k2 h).1
      generalize hf : (made.take m.val).findSome? id = o' at r
      cases r
      have sum : fqs 5 t.val = Desk.summed g (owned vs.val) m.val p := by
        rw [t3, w3 (k2 h).2, pick.c.2, Desk.summed, ← z3]; rfl
      rw [deref_val] at ho
      rw [grow, (tried_none hf _).1, (tried_none hf _).2, ← c, ← sum]; exact ⟨ho, hn⟩
  · rintro it it' ⟨found, wide, tried⟩ e ⟨i1, -, i2⟩
    unfold coordinator.Session.responded_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val, lp] at i1 i2
    rw [List.take_of_length_le lm.le] at i2
    exact ⟨_, rfl, i1, i2⟩
theorem responded_spec (vs : Values) :
    x.responded y vs ⦃ r x' => Moves (Option.Rel Same) IsDesk d (d.responded φ g (owned vs.val)) r x' ⦄ := by
  have big := usize_big
  have lp := hs.picks.1.length_eq
  have few := hs.picks.2.1
  unfold coordinator.Session.responded Desk.responded
  rw [owned_length, show vs.val.length = vs.len.val by simp]
  rcases gate hs hg 4#u8 vs.len with ⟨e, a, b, gid, st, lv⟩ | ⟨e, a | ⟨a, b⟩⟩
  rotate_left
  · erw [e]; simp only [a, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  · erw [e]; simp only [a, b, try_ok, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  erw [e]
  have hq := hs.set.2.2
  have h0 := zero_not_mem hq
  have lv : vs.val.length = (members d.S).length := by rw [members_length, ← lv]; simp
  simp only [a, b, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (silent_spec vs) fun r hr' => ?_
  by_cases no : [] ∈ owned vs.val
  · simp only [hr', if_pos no, try_err, passed_on, bind_tc_ok, spec_ok, silent_heard _ no, err_bind]; exact moves_err hs
  simp only [hr', if_neg no, try_ok, bind_tc_ok]
  step as ⟨c, hc⟩
  refine spec_bind (Usize.mul_spec (by rw [hc, vec_len_val]; omega)) fun n hn =>
    spec_bind (lengths _ vs n (by rw [deref_val]; exact hs.set.2.1) h0 lv (n := 3680 * d.picks.length)
      (by rw [hn, hc, vec_len_val, lp]) no) fun j hj => ?_
  rcases hj with ⟨a, e, len⟩ | ⟨a, e⟩
  swap
  · simp only [a, e, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  simp only [a, e, ok_bind, try_ok, bind_tc_ok]
  refine spec_bind (responded_loop_spec hg hs vs lv len) ?_
  rintro ⟨found, wide, tried⟩ ⟨i1, i2⟩
  unfold Narrow at i1
  simp only [uncurry_apply_pair]
  rcases i1 with ⟨a, b⟩ | ⟨a, b⟩
  swap
  · simp only [require_some a, b, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err (e := .Party wide) hs
  simp only [require_zero a, b, try_ok, bind_tc_ok, spec_ok, ok_bind]
  obtain ⟨r, t⟩ := i2 a
  rw [triedOf, List.length_mapIdx] at t
  generalize (d.picks.mapIdx fun m p => g.combine φ p (Desk.summed g (owned vs.val) m p)) = made at r t ⊢
  exact moves_ok r ⟨hs.gid, rfl, hs.set, hs.digests, hs.sum, hs.mu, ⟨hs.seeds.1, fun _ => hs.seeds.2 (by rw [st]; decide)⟩, hs.picks,
    fun h => absurd h (by show ¬ 5 ≤ 3; omega), hs.counts.1, t⟩
end Refine.RimeWider.Desks
