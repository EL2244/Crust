import Rime.Proof.Game.KeyBase
import Rime.Reasons.Proof.Formulas
import Rime.Reasons.Witness.Relay
import Rime.Witness.Game
open Rime.Model Rime.Reasons.Formulas Rime.Witness Rime.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness
open Rime.Live hiding p0 e1 e2 e3 e4 sig0 parcel0 in1 in2 in3 in4 m3 st st0 vk0 ev_name ev_step pub0 rec0 group0 held0 got0 keyPlay starts steps recovers stage
open Rime.Live.Sign.M (F)
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} (x : Tests)

variable (C h) in
def bad1 (j : Fin ρ.n) : Party (setting ρ (W0 C h)) → FirstEntry :=
  update (e1 C h (F ρ)) j ⟨0, 0, .replicate (above (G := setting ρ (W0 C h)) j).length 1⟩
theorem one_ne : (1 : Dig) ≠ 0 := fun c => by simpa using congrFun c 0
theorem shape1 (j k) : (bad1 C h j k).deals.length = (above (G := setting ρ (W0 C h)) k).length := by
  unfold bad1; rw [update_apply]; split
  · subst k; simp
  · simp [e1]
theorem check1 (j) {k i : Fin ρ.n} (l : k < i) (pid) :
    (bad1 C h j k).deal (G := setting ρ (W0 C h)) k i = some (τ0 C h (.h (.dealDigest pid k i []))) ↔ k ≠ j := by
  have z : τ0 C h (.h (.dealDigest pid k i [])) = 0 := take_zero ..
  rw [z, FirstEntry.deal, bad1, update_apply]
  split
  · next e => subst e; simp [get_idx ((mem_above (G := setting ρ (W0 C h))).2 l), one_ne]
  · next e => simp [e1, get_idx ((mem_above (G := setting ρ (W0 C h))).2 l), e]
theorem fails1 (e : x.emptyDeals) {j k : Fin ρ.n} (l : j < k) (s : Rime.sent (G := setting ρ (W0 C h)) j k = []) :
    Live.val (τ0 C h) (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (in1 C h (F ρ) h) (.one (bad1 C h j))) = none := by
  simp only [in1, Model.round, Live.val_bind, val_H, Option.bind_some, e, if_true, val_all]
  rw [if_neg]
  · cases Live.val (τ0 C h) (test _) <;> rfl
  intro a
  have := a j (List.mem_finRange j)
  rw [ite_eq_left_iff, imp_iff_not (by simp), not_not] at this
  exact (check1 j l _).1 ((val_test_some ..).1 (this k (List.mem_filter.2 ⟨mem_above.2 l, by simpa using s⟩))) rfl
theorem why1 {j k : Fin ρ.n} (ne : j ≠ h) (l : j < k) (s : Rime.sent (G := setting ρ (W0 C h)) j k = []) :
    (Live.val (τ0 C h) (roundKeys h (in1 C h (F ρ) h) (.one (bad1 C h j)))).bind (fun k => Live.val (τ0 C h)
      (roundWhy (p0 C h (F ρ)) h k (in1 C h (F ρ) h) (.one (bad1 C h j)))) = some (.party (j + 1)) := by
  rw [← Live.val_bind, val_round, if_pos (show Shaped h (.one (bad1 C h j)) from shape1 j)]
  simp only [in1, Formulas.round, first, Formulas.naming]
  rw [if_neg (show ¬ bad1 C h j h ≠ e1 C h (F ρ) h from not_not.2 (update_of_ne ne.symm ..)), find_first (parties_sorted _) (mem_parties j)
    (@decide_eq_true _ (_) ⟨k, mem_above.2 l, s, fun c => (check1 j l _).1 c rfl⟩) fun i _ u c => by
      obtain ⟨k, m, -, c⟩ := @of_decide_eq_true _ (_) c
      exact c ((check1 j (mem_above.1 m) _).2 u.ne)]
  rfl

variable (C h) in
def bad4 (j : Fin ρ.n) : Party (setting ρ (W0 C h)) → Option Seed := update (e4 C h (F ρ)) j (some (1 + 1))
theorem take_seed : B.take 64 (1 : Seed) ≠ 0 := fun e => by simpa [B.take, B.slice] using congrFun e 0
theorem check4 {j : Fin ρ.n} (hj : dealtBy (G := setting ρ (W0 C h)) j ≠ []) (k : Fin ρ.n) : (∃ op ∈ bad4 C h j k,
    (e3 C h (F ρ) k).images.map (·.1) ≠ some (τ0 C h (.h (.image 0 k op))).1) ↔ k = j := by
  by_cases e : k = j
  · subst e; simp [bad4, e3, hj, toyTable, toyH, take_seed.symm]
  · simp only [bad4, update_of_ne e, e, iff_false]
    unfold e4 e3; split <;> simp [toyTable, toyH]
theorem shape4 {j : Fin ρ.n} (hj : dealtBy (G := setting ρ (W0 C h)) j ≠ []) (k) : (bad4 C h j k).isSome ↔ dealtBy k ≠ [] := by
  unfold bad4; rw [update_apply]; split
  · subst k; simpa using hj
  · unfold e4; split <;> simp [*]
theorem fails4 {j : Fin ρ.n} (hj : dealtBy (G := setting ρ (W0 C h)) j ≠ []) :
    Live.val (τ0 C h) (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (in4 C h (F ρ) h) (.four (bad4 C h j))) = none := by
  rw [in4, Model.round, Live.val_bind]
  cases Live.val (τ0 C h) (test _)
  · rfl
  rw [Option.bind_some, Live.val_bind, val_mapM_none _ _ _ j (mem_parties _)]
  · rfl
  · obtain ⟨op, e, n⟩ := (check4 hj j).2 rfl
    rw [Option.mem_def.1 e]
    simp only [Option.elim_some, Live.val_bind, val_H, Option.bind_some, val_test]
    rw [if_neg n]; rfl
theorem why4 {j : Fin ρ.n} (ne : j ≠ h) (hj : dealtBy (G := setting ρ (W0 C h)) j ≠ []) :
    (Live.val (τ0 C h) (roundKeys h (in4 C h (F ρ) h) (.four (bad4 C h j)))).bind (fun k => Live.val (τ0 C h)
      (roundWhy (p0 C h (F ρ)) h k (in4 C h (F ρ) h) (.four (bad4 C h j)))) = some (.party (j + 1)) := by
  rw [← Live.val_bind, val_round, if_pos (show Shaped h (.four (bad4 C h j)) from shape4 hj)]
  simp only [in4, Formulas.round, fourth, Formulas.naming]
  rw [if_neg (show ¬ bad4 C h j h ≠ e4 C h (F ρ) h from not_not.2 (update_of_ne ne.symm ..)), find_first (parties_sorted _) (mem_parties j)
    (@decide_eq_true _ (_) ((check4 hj j).2 rfl)) fun k _ l c => l.ne ((check4 hj k).1 (@of_decide_eq_true _ (_) c))]
  rfl

variable (C h) in
def badRec (j : Fin ρ.n) : RecoveryData (setting ρ (W0 C h)) :=
  ⟨0, ⟨0, 0, fun k => (0, .replicate (above k).length (if k = j then 1 else 0), none), fun _ => 0⟩, Witness.cert0 C h (F ρ)⟩
theorem lens_bad (j k) : Listed k ((badRec C h j).publicValues.ids k).2.1 ((badRec C h j).publicValues.ids k).2.2 ∧
    ((badRec C h j).certifications k).1.1.length = 32 * secretLength k := ⟨by simp [Listed, badRec], by simp [badRec, Witness.cert0]⟩
theorem check_bad (j) : Live.val (τ0 C h) (check (p0 C h (F ρ)) (badRec C h j)) = some (group0 C h (F ρ)) := by
  simp only [check, Live.val_bind, val_test, if_pos (lens_bad j)]
  simp [val_test, val_all, toyTable, toyH, zeroAns, badRec, Witness.cert0, sig0, p0, group0]
theorem unbox_bad (j) : Live.val (τ0 C h) (unbox (toySeed ρ.n h) (group0 C h (F ρ)).gid (number (G := setting ρ (W0 C h)) h)
    ((badRec C h j).certifications h).1) = some (.replicate (32 * secretLength (G := setting ρ (W0 C h)) h) 0) := by
  have l : 32 * secretLength (G := setting ρ (W0 C h)) h ≤ 32 * (setting ρ (W0 C h)).width := Nat.mul_le_mul_left _ (secret_le _)
  exact (unbox' _ _ _ _ _ _ (xor_ones l)).trans (if_pos (by simp; rfl))
theorem ids_bad (j) {k : Fin ρ.n} (l : k < h) : ((badRec C h j).publicValues.ids (min h k)).2.1[(above (G := setting ρ (W0 C h)) (min h k)).idxOf
    (max h k)]? = some 0 ↔ k ≠ j := by
  rw [min_eq_right l.le, max_eq_left l.le]
  show (List.replicate _ _)[_]? = _ ↔ _
  rw [get_idx (mem_above.2 l)]
  by_cases e : k = j
  · simpa [e] using fun c : (1 : Dig) = 0 => by simpa using congrFun c 0
  · simp [e]
theorem fails_rec (hρ : Rowed ρ) {j} (l : j < h) :
    Live.val (τ0 C h) (recover (p0 C h (F ρ)) (toySeed ρ.n h) h (badRec C h j)) = none := by
  rw [recover, Live.val_bind, check_bad, Option.bind_some, Live.val_bind, unbox_bad, Option.bind_some, Live.val_bind]
  have a (x) : Live.val (τ0 C h) (load (badRec C h j).publicValues h x) = none :=
    (Live.val_load (y := rowToy ρ C h (F ρ)) (hρ.fit C h) h _ x).trans
      (if_neg fun c => (ids_bad j l).1 (c.1.2 rfl j (mem_others.2 l.ne)) rfl)
  rw [a]; rfl
theorem why_rec (hρ : Rowed ρ) (hh : h ∉ C) {j} (l : j < h) :
    Live.val (τ0 C h) (why C (.recover h (badRec C h j)) (st C h (F ρ) [] [])) = some (.party (j + 1)) := by
  have v := (values ρ _ (τ0 C h) C (st C h (F ρ) [] [])).2.1 (p0 C h (F ρ)) rfl h (badRec C h j) hh
  rw [v, if_pos (lens_bad j), Formulas.recover, check_bad, Option.bind_some, show (st C h (F ρ) [] []).seed h = toySeed ρ.n h from rfl,
    unbox_bad]
  simp only [Option.elim_some, Formulas.load, keyId' (hρ.fit C h), Formulas.namingBelow]
  rw [if_neg (show ¬ some 0 ≠ some ((badRec C h j).publicValues.ids h).1 from not_not.2 rfl), find_first (parties_sorted _) (mem_parties j) (@decide_eq_true _ (_) ⟨l.ne, fun c => (ids_bad j l).1 c rfl⟩)
    fun k _ u c => (@of_decide_eq_true _ (_) c).2 ((ids_bad j (u.trans l)).2 u.ne)]
  simp only [Option.map_some, if_pos l]; rfl

def wrong (h j i k : Fin ρ.n) : Dig := if i = h ∧ k = j then 1 else 0
theorem wrong_h (j) : wrong h j h = fun k => if k = j then 1 else 0 := by funext k; simp [wrong]
theorem fails_load (hρ : Rowed ρ) {j : Fin ρ.n} (l : j < h) : Live.val (τ0 C h)
    (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (in4' C h (wrong h j h) h) (.four (e4 C h (F ρ)))) = none := by
  by_contra c
  obtain ⟨⟨m, o⟩, hr⟩ := Option.ne_none_iff_exists'.1 c
  simp only [wrong_h, in4', Model.round, Live.val_bind, val_H, Option.bind_some, Option.bind_eq_some_iff, Live.val_pure, Option.some.injEq,
    val_discard, Option.map_eq_some_iff] at hr
  obtain ⟨_, -, pads, -, _, -, vw₄, hv, κ, -, sp, -, by1, hb, u, ⟨ld, hl, -⟩, -⟩ := hr
  have := (Live.val_load (y := rowToy ρ C h (F ρ)) (hρ.fit C h) h _ _).symm.trans hl
  split at this
  · next c => exact (ids_bad (C := C) j l).1 (c.1.2 rfl j (mem_others.2 l.ne)) rfl
  · cases this
theorem why_load (hρ : Rowed ρ) {j : Fin ρ.n} (l : j < h) :
    (Live.val (τ0 C h) (roundKeys h (in4' C h (wrong h j h) h) (.four (e4 C h (F ρ))))).bind (fun k => Live.val (τ0 C h)
      (roundWhy (p0 C h (F ρ)) h k (in4' C h (wrong h j h) h) (.four (e4 C h (F ρ))))) = some (.party (j + 1)) := by
  rw [← Live.val_bind, val_round, if_pos (show Shaped h (.four (e4 C h (F ρ))) from fun k => by unfold e4; split <;> simp [*]),
    wrong_h]
  have four (b) : fourth (τ0 C h) 0 (ids3 C h b) (e4 C h (F ρ)) = none := by
    simp only [fourth, Formulas.naming]
    rw [List.find?_eq_none.2, List.find?_eq_none.2]
    · rfl
    · intro k _ c
      obtain ⟨D, m, c⟩ := @of_decide_eq_true _ (_) c
      have hj : dealer D = some k := of_decide_eq_true (List.mem_filter.1 m).2
      have ne := List.ne_nil_of_mem m
      simp [imageOf, hj, ids3, e3, e4, ne, toyTable, toyH, b_one, get_idx m] at c
      exact absurd (List.idxOf_lt_length_iff.2 m) (by omega)
    · intro k _ c
      have c := @of_decide_eq_true _ (_) c
      revert c
      unfold e4 ids3 e3; split <;> simp [toyTable, toyH]
  simp only [in4', Formulas.round, four, Option.getD_none, ne_eq, not_true_eq_false, if_false, Formulas.load, keyId' (hρ.fit C h), Formulas.namingBelow]
  rw [if_neg (show ¬ ¬ some 0 = some ((published (τ0 C h) 0 (ids3 C h _) (e4 C h (F ρ)) 0 0).ids h).1 from not_not.2 rfl),
    find_first (parties_sorted _) (mem_parties j) (@decide_eq_true _ (_) ⟨l.ne, fun c => (ids_bad (C := C) j l).1 c rfl⟩)
    fun k _ u c => (@of_decide_eq_true _ (_) c).2 ((ids_bad (C := C) j (u.trans l)).2 u.ne)]
  simp only [Option.map_some, if_pos l]; rfl
theorem opens_toy (hρ : Rowed ρ) (b) : Live.val (τ0 C h) (opens h (in4' C h b h) (.four (e4 C h (F ρ)))) = some () := by
  simp only [in4', opens, Live.val_bind, val_test, val_mapM', ite_bind]
  rw [if_pos ⟨trivial, fun j => by unfold e4; split <;> simp [*]⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      unfold e4 ids3 e3; split <;> simp [*, val_test, toyTable, toyH, b_one]]
  exact if_pos fun D => Option.isSome_iff_exists.2 ⟨_, image' (hρ.fit C h) D⟩
theorem only_opens {W : World ρ.n} (i) (a : Run (setting ρ W)) (r) : Only (opens i a r) := by
  cases a <;> cases r <;> try exact .failure
  exact (Only.test _).bind fun _ => (Only.mapM fun _ => .elim (.pure _) fun _ => (Only.H (x := .image ..) trivial).bind fun _ =>
    (Only.test _).bind fun _ => .pure _).bind fun _ => .test _
theorem names : Names := each_of fun ρ hρ C h _ hh Φ g _ fo rp x j hj => by
  have other {β : Type} {f : Fin ρ.n → β} {k v} (n : k ≠ j) : update f j v k = f k := update_of_ne n ..
  refine ⟨fun e ⟨k, l, s⟩ => ⟨_, _, bad1 C h j, own0 hh, ⟨pre0, fun k n v => ?_, e1 C h (F ρ), view0⟩, hears_why x hρ hh fo rp (go0 x hρ) (pre0 (j := j))
      (fails1 x e l s) (why1 hj l s)⟩,
    ⟨_, _, bad2 C h j, own1 hh, ⟨pre1, fun k n v => ?_, e1 C h (F ρ), view1⟩, hears_why x hρ hh fo rp (go1 x hρ) (pre1 (j := j)) (fails2 x j) (why2 hj [])⟩,
    fun l => ⟨_, _, (e3 C h (F ρ), bad3 C h j), own2 hh, ⟨pre2, fun k n v => brings2 n hh rfl (other v), e1 C h (F ρ), view2⟩,
      hears_why x hρ hh fo rp (go2 x hρ) (pre2 (j := j)) (fails3 x l) (why3 l)⟩,
    fun d => ⟨_, _, bad4 C h j, own3 hh, ⟨pre3 (b := 0) fun _ _ _ => rfl, fun k n v => ?_, e1 C h (F ρ), view3⟩,
      hears_why x hρ hh fo rp (go3 x hρ fun _ => rfl) (pre3 (j := j) fun _ _ _ => rfl) (fails4 x d) (why4 hj d)⟩,
    fun l => ?_⟩
  · exact (congrArg (fun e => SentBy _ k (.one e)) (other v)).mpr (sent0 n)
  · exact (congrArg (fun e => SentBy _ k (.two e)) (other v)).mpr (sent1 n)
  · exact (congrArg (fun e => SentBy _ k (.four e)) (other v)).mpr (sent3 n)
  have pre : Pre j (play3 C h (wrong h j)) := pre3 fun i k n => if_neg fun c => n c.2
  have few := (allowed_sizes ρ hρ.listed).1.2.2
  refine ⟨_, _, e4 C h (F ρ), own3 hh, ⟨pre, fun k n _ => sent3 n, e1 C h (F ρ), view3⟩, hears_at x hρ hh fo rp
    (go3 x hρ fun i => if_neg fun c => hj (c.2.symm.trans c.1)) pre (fails_load x hρ l)
    ((Only.need _).bind fun ⟨_, _⟩ => (Only.need _).bind fun _ => (only_opens ..).bind fun _ =>
      only_deliver few (by rintro _ ⟨⟩; simp [p0]) ..) ?_⟩
  show Live.val _ (_ >>= _) = _
  simp only [Live.val_bind, val_need, staged_at hh, Option.bind_some, opens_toy hρ]
  exact (val_deliver (τ0 C h) (s := staged C h _) rfl (staged_at hh) hh _).trans (why_load hρ l)

theorem step_bad {S : SignerSet (setting ρ (W0 C h))} {s : Store ρ (W0 C h)} {j} (m : j ∈ S.1)
    (e : s.revealed (u 0) = some (v0 ρ, cont S false 0)) : Witness.Step .all h s ⟨.sign (u 0) (update 0 j 1), none, []⟩
      { s with revealed := update s.revealed (u 0) none } := by
  refine Sign.mem_ev ?_
  simp only [Controls.session, Model.session, e, Sign.ev_map, Sign.ev_bind, Sign.ev_each]
  rw [if_neg fun c => ?_]
  · rfl
  · have := c j
    rw [if_pos (show j ∈ (cont S false 0).S.1 from m), update_self] at this
    exact take_seed this
theorem tidy_rec {v : Encoding.Wire (setting ρ (W0 C h))} (S : (code v).Sound) (z : Whole.Sizes v)
    (good : ∀ z, Plain z → Whole.Good (code v) z) (r) : Whole.Proper (Whole.Good (code v)) Whole.Rare
    (why C (.recover h r) (st C h (F ρ) [] [])).run fun _ => True := by
  have a (o) : Whole.Tidy (code v) (recoverWhy h r o) fun _ => True := by
    have b : Only (recoverWhy h r o) := Only.firstOf (.orSay (.test _)) (.last (.elim (.pure _) fun _ => only_loadWhy ..))
    exact Whole.proper_mono (proper_only good b) fun _ _ _ _ => trivial
  have b : Whole.Tidy (code v) (attempt (unboxed (p0 C h (F ρ)) (toySeed ρ.n h) h r)) fun _ => True :=
    Whole.proper_bind (Whole.tidy_unboxed S z (by simp [p0]) _ _ _) fun _ _ _ _ => trivial
  have c : Whole.Tidy (code v) (test (h ∉ C) >>= fun _ => attempt (unboxed (p0 C h (F ρ)) (toySeed ρ.n h) h r) >>=
      recoverWhy h r) fun _ => True := Whole.tidy_then (Whole.tidy_any _) fun _ => Whole.tidy_then b a
  exact Whole.proper_mono c fun _ _ => trivial
section
variable (hρ : Rowed ρ) (hh : h ∉ C) {Φ : Face (signer ρ (W0 C h))} {g : (z : Φ.Z) → Φ.V z} (fo : Witness.Follows Φ (τ0 C h) g)
  (rp : Repeats Φ (τ0 C h) g) {j : Fin ρ.n}
include hρ hh fo rp
theorem hearsRec {r w} (no : Live.val (τ0 C h) (recover (p0 C h (F ρ)) (toySeed ρ.n h) h r) = none)
    (e : Live.val (τ0 C h) (why C (.recover h r) (st C h (F ρ) [] [])) = some w) :
    0 < hears (reasons _) x Φ [⟨.name (p0 C h (F ρ)), ()⟩] (.recover h r) w := by
  have m : (false, st C h (F ρ) [] []) ∈ (fixed (τ0 C h) (Controls.answer .all x (.recover h r) (st C h (F ρ) [] []))).support := by
    refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _)
    rw [Live.val] at no; simp [Controls.answer, Model.answer, st, hh, no]
  exact hears_of x fo (path_of x hρ fo rp (reasons _) (y := .recover h r) (named x hρ) (by simp [refuses]) (fun ⟨_, m, _⟩ => nomatch m) m rfl
    (fun v S z good => tidy_rec S z good r) e _)
omit fo rp in
theorem go_reveal (S : SignerSet (setting ρ (W0 C h))) (a : h ∈ S.1) : ∃ K, (K (at' C h)).revealed (u 0) = some (v0 ρ, cont S false 0) ∧
    Go .all x (Witness.keyState C h (F ρ)) ([(offers 0).move (at' C h), (Witness.commits 0 1).move (at' C h)] ++ [(Witness.reveals 0 S false 0).move (at' C h)])
      (now K [(0, h, .bind S 0 (format [] [])), (0, h, .offer), (0, h, .commit), (0, h, .offer)]) := by
  have s₁ := step_offer (C := C) (h := h) .all h empty 0
  have s₂ := step_commit (C := C) (h := h) .all h hρ (s := ⟨update (empty : Store ρ (W0 C h)).offered (u 0) true,
    (empty : Store ρ (W0 C h)).committed, (empty : Store ρ (W0 C h)).revealed⟩) (f := 0) 1 (by simp)
  have s₃ := step_reveal .all h (s := ⟨update (update (update (empty : Store ρ (W0 C h)).offered (u 0) true) (u 0) false) (u 1) true,
    update (empty : Store ρ (W0 C h)).committed (u 0) (v0 ρ), (empty : Store ρ (W0 C h)).revealed⟩) (f := 0) (S := S) false 0 (by simp) a fun _ => rfl
  have go := go_act (x := x) (K := fun _ => empty) (L := []) hh s₁ (go_act hh (by rw [update_self]; exact s₂)
    (go_act hh (by rw [update_self]; exact s₃) (.nil _)))
  refine ⟨_, ?_, go⟩
  rw [update_self]; simp
variable (C h) in
omit hρ hh fo rp in
def toSign (S : SignerSet (setting ρ (W0 C h))) : Moves ρ (W0 C h) :=
  (keyPlay C h (F ρ) ++ [(offers 0).move (at' C h), (Witness.commits 0 1).move (at' C h)]) ++ [(Witness.reveals 0 S false 0).move (at' C h)]
omit hρ hh fo rp in
theorem pre_sign (S) : Pre j (toSign C h S) := by
  rw [toSign, List.append_assoc]
  refine pre_append pre_key fun c m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> exact ⟨rfl, fun _ _ _ => trivial⟩
theorem sign_from (hj : j ≠ h) {S : SignerSet (setting ρ (W0 C h))} (b : j ∈ S.1) {l K L} (go : Go .all x (Witness.keyState C h (F ρ)) l (now K L))
    (rev : (K (at' C h)).revealed (u 0) = some (v0 ρ, cont S false 0)) (pre : Pre j (keyPlay C h (F ρ) ++ l)) : ∃ K' l',
    Go .all x (Witness.keyState C h (F ρ)) l' (now K' L) ∧ ∀ vk, Lifted.OneH.Live.Path g ((asker Φ (keyPlay C h (F ρ) ++ l)
      (.request (at' C h) (.sign (u 0) (update 0 j 1))) vk).serve (host (reasons _) x Φ) (st0 C h (F ρ))) (some (.party (j + 1)), now K' L) := by
  have last := go_act (x := x) (K := K) (L := L) hh (step_bad b rev) (.nil _)
  refine ⟨_, _, go.append last, fun vk => ?_⟩
  obtain _ | ⟨no, end'⟩ := last
  cases end'
  refine path_of x hρ fo rp (reasons _) ((Witness.goes_key .all x (hρ.fit C h)).append go) pre.ok ?_ no rfl (fun v _ _ good => proper_only good ?_) ?_ vk
  · rintro ⟨_, m, c⟩; obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact plain_zero c
  · exact (Only.need _).bind fun ⟨_, _⟩ => (Only.test _).bind fun _ => (Only.need _).bind fun _ =>
      (Only.failing fun _ _ => (Only.commit ..).bind fun _ => .test _).bind fun _ => .pure _
  · refine ((values ρ _ (τ0 C h) C (now K _)).2.2 _ _ _ _ _ _ _ (proc0 hh) hh rev).trans ?_
    have f : ((List.finRange ρ.n).filter (· ∈ (cont S false 0).S.1)).find? (fun k => decide ((τ0 C h (.s (.commit (group0 C h (F ρ)).gid k
        (update (0 : Fin ρ.n → Seed) j 1 k)))).1 ≠ (cont S false 0).commits k)) = some j :=
      find_first ((List.pairwise_lt_finRange _).filter _) (List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true b⟩)
        (decide_eq_true (by rw [update_self]; exact take_seed)) fun k _ l c => of_decide_eq_true c (by
          rw [update_of_ne l.ne]; exact take_zero ..)
    rw [Formulas.sign, f]
    exact congrArg some (if_neg hj)
theorem path_sign (hj : j ≠ h) (S : SignerSet (setting ρ (W0 C h))) (a : h ∈ S.1) (b : j ∈ S.1) : ∃ K l,
    let L := [(0, h, .bind S 0 (format [] [])), (0, h, .offer), (0, h, .commit), (0, h, .offer)]
    Go .all x (Witness.keyState C h (F ρ)) l (now K L) ∧ ∀ vk, Lifted.OneH.Live.Path g ((asker Φ (toSign C h S)
      (.request (at' C h) (.sign (u 0) (update 0 j 1))) vk).serve (host (reasons _) x Φ) (st0 C h (F ρ))) (some (.party (j + 1)), now K L) := by
  obtain ⟨K, rev, go⟩ := go_reveal x hρ hh S a
  have pre := pre_sign (j := j) S
  rw [toSign, List.append_assoc] at pre ⊢
  exact sign_from x hρ hh fo rp hj b go rev pre
end
def joined (S : SignerSet (setting ρ (W0 C h))) : Moves ρ (W0 C h) := moves S (offers 0) ++ (moves S (Witness.commits 0 1) ++
  ((members S).filter (· ≠ h)).map fun i => (Witness.reveals 0 S false 0).move (at' C i))
theorem go_joined (hρ : Rowed ρ) (hh : h ∉ C) (S : SignerSet (setting ρ (W0 C h))) (a : h ∈ S.1) : ∃ K L,
    (K (at' C h)).revealed (u 0) = some (v0 ρ, cont S false 0) ∧
    Go .all x (Witness.keyState C h (F ρ)) (joined S ++ [(Witness.reveals 0 S false 0).move (at' C h)]) (now K L) := by
  have n := members_nodup S; have m := fun i => (mem_members S (i := i)).1
  obtain ⟨K₁, g₁, e₁, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_offer .all i empty 0⟩) (fun _ => empty) [] fun _ _ => rfl
  obtain ⟨K₂, g₂, e₂, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_commit .all i hρ 1 (update_self ..)⟩) K₁ _ e₁
  obtain ⟨K₃, g₃, -, e₃⟩ := go_phase (x := x) _ (n.filter (· ≠ h)) (fun i hi => ⟨(m i (List.mem_of_mem_filter hi)).2,
    step_reveal .all i false 0 (update_self ..) (m i (List.mem_of_mem_filter hi)).1 fun _ => rfl⟩) K₂ _ fun i hi => e₂ i (List.mem_of_mem_filter hi)
  have k := (e₃ (at' C h) fun i hi e => of_decide_eq_true (List.mem_filter.1 hi).2
    ((List.idxOf_inj (Witness.mem_honest.2 hh)).1 e).symm).trans (e₂ h ((mem_members S).2 ⟨a, hh⟩))
  have s := step_reveal (C := C) (h := h) .all h (s := K₃ (at' C h)) (f := 0) (S := S) false 0 (by rw [k]; simp) a fun _ => rfl
  refine ⟨_, _, ?_, (g₁.append (g₂.append g₃)).append (go_act hh s (.nil _))⟩
  rw [update_self]; simp
theorem atSign : AtSign := each_of fun ρ hρ C h _ hh Φ g _ fo rp x j hj S a b => by
  obtain ⟨K, L, rev, go⟩ := go_joined x hρ hh S a
  have pre : Pre j (keyPlay C h (F ρ) ++ (joined S ++ [(Witness.reveals 0 S false 0).move (at' C h)])) := pre_append pre_key fun c m => by
    simp only [joined, moves, List.mem_append, List.mem_map, List.mem_singleton] at m
    obtain (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | rfl := m <;> exact ⟨rfl, fun _ _ _ => trivial⟩
  obtain ⟨_, _, -, p⟩ := sign_from x hρ hh fo rp hj b go rev pre
  have own : owners (keyPlay C h (F ρ) ++ (joined S ++ [(Witness.reveals 0 S false 0).move (at' C h)])) = Witness.honest C := by
    rw [← owners_key (h := h)]; simp [owners, joined, moves, Act.move, List.filterMap_map]
  rw [← List.append_assoc] at pre p own
  refine ⟨_, _, _, _, _, _, _, _, _, own ▸ at_honest hh, ⟨pre, fun _ _ _ => trivial, e1 C h (F ρ), view_append (view_append view_key
    (by simp [joined, moves, Act.move])) (by simp)⟩, fun k m n ne => ?_, hears_of x fo (p _)⟩
  have mk := (mem_members S).2 ⟨m, n⟩
  refine ⟨_, u 0, 0, _, own ▸ at_honest n, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (mem_moves S mk)))), rfl, ?_⟩
  rw [update_of_ne ne]
  by_cases e : k = h
  · exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (fun i => (Witness.reveals 0 S false 0).move (at' C i)) e))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨mk, decide_eq_true e⟩, rfl⟩))))

theorem own_box {W : World ρ.n} (g : Control.Table (signer ρ W)) {p : Description (setting ρ W)} {seed : Key} {i : Party (setting ρ W)}
    {a : Run (setting ρ W)} {e σ o} {r : RecoveryData (setting ρ W)}
    (hr : Live.val g (Model.round x p seed i a (.four e)) = some (.certification r.view r.publicValues ((r.certifications i).1, σ), o))
    (hc : (Live.val g (check p r)).isSome) : (Live.val g (recover p seed i r)).isSome := by
  generalize h1 : r.view = vw, h2 : r.publicValues = pub, h3 : (r.certifications i).1 = b at hr
  cases a with
  | four run rs vw₂ vw₃ rho sid e₃ ps got mine =>
    simp only [Model.round, Live.val_bind, val_H, Option.bind_some, Option.bind_eq_some_iff, Live.val_pure, Option.some.injEq,
      Prod.mk.injEq, Model.Message.certification.injEq, val_discard, Option.map_eq_some_iff] at hr
    obtain ⟨_, -, pads, -, _, -, vw₄, hv, κ, -, sp, -, by1, hb, u, ⟨ld, hl, -⟩, _, -, sg, -, ⟨rfl, rfl, rfl, -⟩, -⟩ := hr
    obtain ⟨gr, hg⟩ := Option.isSome_iff_exists.1 hc
    have gid : gr.gid = g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))) := by
      simp only [check, Live.val_bind, val_H, Option.bind_some, Option.bind_eq_some_iff, Live.val_pure, Option.some.injEq, val_expand] at hg
      obtain ⟨_, -, _, -, rfl⟩ := hg
      rfl
    rw [recover, Live.val_bind, hg, Option.bind_some, Live.val_bind, gid, h1, h3, h2, hb, Option.bind_some, Live.val_bind, hl]
    rfl
  | _ => simp [Model.round] at hr
theorem atRecover : AtRecover := by
  refine ⟨each_of fun _ hρ _ _ _ hh _ _ _ fo rp x j l => ⟨_, _, hearsRec x hρ hh fo rp (fails_rec hρ l) (why_rec hρ hh l)⟩,
    fun ρ W g x s i a e r σ o p hp m y hy => ?_⟩
  rw [fixed_of_noDraw g (Key.sure_round ..), PMF.mem_support_pure_iff] at m
  rw [fixed_told g _ still_reasons, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  dsimp only
  split
  swap
  · exact .head _
  rename_i no
  by_cases c : i ∈ W.C
  · have : Live.val g (why W.C (.recover i r) s) = none := by
      simp only [why, whyWith, val_bind, val_need, Option.mem_def.1 hp, Option.bind_some, val_test, c, not_true, if_false, Option.bind_none]
    exact this ▸ .head _
  have v := (values ρ W g W.C s).2.1 p hp i r c
  simp only [Model.answer, Option.mem_def.1 hp, if_pos c] at hz
  rw [Live.fixed_bind, fixed_of_noDraw g (Control.sure_recover ..), PMF.pure_bind] at hz
  cases (PMF.mem_support_pure_iff ..).1 hz
  have k : Live.val g (check p r) = none := by
    by_contra k
    have := own_box x g m.symm (Option.isSome_iff_ne_none.2 k)
    rw [Live.val] at this
    simp [refuses, this] at no
  show Live.val g (why W.C (.recover i r) s) ∈ _
  rw [v, Formulas.recover, k]
  split <;> simp

theorem otherReasons : OtherReasons := each_of fun ρ hρ C h _ hh Φ g _ fo rp x w m => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  have v (r) := (values ρ _ (τ0 C h) C (st C h (F ρ) [] [])).2.1 (p0 C h (F ρ)) rfl h r hh
  have no {r} (k : Live.val (τ0 C h) (check (p0 C h (F ρ)) r) = none) :
      Live.val (τ0 C h) (recover (p0 C h (F ρ)) (toySeed ρ.n h) h r) = none := by rw [recover, Live.val_bind, k]; rfl
  rcases m with rfl | rfl | rfl
  · exact ⟨_, _, hears_why x hρ hh fo rp (r := .four fun _ => none) (go0 x hρ) (pre0 (j := h)) rfl rfl⟩
  · let r : RecoveryData (setting ρ (W0 C h)) := ⟨0, pub0 C h (F ρ), fun _ => (([], 0), 0, [], [])⟩
    have n : ¬ ∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j := fun c => by
      have := (c h).2; simp [r, secretLength] at this
    exact ⟨_, _, hearsRec x hρ hh fo rp (no (by rw [check, Live.val_bind, val_test, if_neg n]; rfl)) ((v r).trans (congrArg _ (if_neg n)))⟩
  · let r : RecoveryData (setting ρ (W0 C h)) := ⟨0, pub0 C h (F ρ), fun j => ((Witness.cert0 C h (F ρ) j).1, 0, [], [])⟩
    have y (j) : Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j :=
      ⟨by simp [Listed, r, pub0], by simp [r, Witness.cert0]⟩
    have k : Live.val (τ0 C h) (check (p0 C h (F ρ)) r) = none := by
      simp only [check, Live.val_bind, val_H, Option.bind_some, val_all, decide_eq_true_eq, val_test, if_pos y]
      rw [if_neg fun a => by simpa [r, B.bytes, eq_comm (a := ([] : Bytes))] using a h (mem_parties _)]; rfl
    exact ⟨_, _, hearsRec x hρ hh fo rp (no k) ((v r).trans (by rw [if_pos y, Formulas.recover, k]; rfl))⟩
end Rime.Reasons.Witness
