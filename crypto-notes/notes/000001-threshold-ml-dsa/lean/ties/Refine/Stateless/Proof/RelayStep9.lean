import Refine.Stateless.Proof.RelayRead8
/-! # Step 9 of the relay -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

/-! ## The judge, with a test that asks the model -/

def outcome (o : Option Abort) : Except (Option Abort) Unit := o.elim (.ok ()) fun e => .error (some e)
theorem sem_loop_grows (verdict : Entry → Option Abort) (es : List Entry) (f : Entry × ℕ → Run PUnit)
    (hf : ∀ pre e post b', es = pre ++ e :: post → (∀ x ∈ pre, verdict x = none) → Grows b b' →
      ∃ b'', Grows b b'' ∧ sem C.host (f (e, pre.length)) N b' = pure ((outcome (verdict e), N), b''))
    (l pre : List Entry) (e : es = pre ++ l) (hp : ∀ x ∈ pre, verdict x = none) {b' : Book} (g : Grows b b') :
    ∃ b'', Grows b b'' ∧ sem C.host ((l.zipIdx pre.length).forM f) N b' = pure ((outcome (l.findSome? verdict), N), b'') := by
  induction l generalizing pre b' with
  | nil => exact ⟨b', g, rfl⟩
  | cons x l ih =>
    obtain ⟨b₁, g₁, h₁⟩ := hf pre x l b' e hp g
    rw [List.zipIdx_cons, sem_forM_cons, List.findSome?_cons]
    cases hv : verdict x with
    | some y => rw [hv] at h₁; exact ⟨b₁, g₁, sem_bind_error _ _ _ h₁⟩
    | none =>
      rw [hv] at h₁
      obtain ⟨b₂, g₂, h₂⟩ := ih (pre ++ [x]) (by simpa using e) (by simpa [or_imp, forall_and, hv] using hp) g₁
      rw [List.length_append] at h₂
      exact ⟨b₂, g₂, (sem_bind_ok _ _ _ h₁).trans h₂⟩
theorem sem_loop_then (verdict : Entry → Option Abort) (es : List Entry) (f : Entry × ℕ → Run PUnit) (o : Option Abort)
    (hf : ∀ pre e post b', es = pre ++ e :: post → (∀ x ∈ pre, verdict x = none) → Grows b b' →
      ∃ b'', Grows b b'' ∧ sem C.host (f (e, pre.length)) N b' = pure ((outcome (verdict e), N), b'')) :
    ∃ b', Grows b b' ∧ sem C.host (es.zipIdx.forM f >>= fun _ => o.elim (pure ()) (throw <| some ·)) N b =
      pure ((outcome ((es.findSome? verdict).or o), N), b') := by
  obtain ⟨b₁, g₁, h₁⟩ := sem_loop_grows verdict es f hf es [] rfl (by simp) (.refl b)
  refine ⟨b₁, g₁, ?_⟩
  cases hv : es.findSome? verdict with
  | some x => rw [hv] at h₁; exact sem_bind_error _ _ _ h₁
  | none =>
    rw [hv] at h₁
    refine (sem_bind_ok _ _ _ h₁).trans ?_
    cases o <;> rfl
theorem sem_body_last (k j : ℕ) (c : Prop) [Decidable c] (o : Option Abort) (fin : Prop) [Decidable fin] (R : Run PUnit) :
    sem C.host (if k ≤ j then (throw (some Abort.Tag) >>= fun (_ : PUnit) =>
        if c then (o.elim (pure ()) (fun x => throw (some x)) >>= fun (_ : PUnit) => if fin then R else pure ())
        else if fin then R else pure ())
      else if c then (o.elim (pure ()) (fun x => throw (some x)) >>= fun (_ : PUnit) => if fin then R else pure ())
        else if fin then R else pure () : Run PUnit) N b =
    if k ≤ j then pure ((.error (some .Tag), N), b) else (if c then o else none).elim
      (if fin then sem C.host R N b else pure ((.ok (), N), b)) fun e => pure ((.error (some e), N), b) := by
  by_cases hk : k ≤ j
  · simp only [hk, if_true, sem_bind, sem_throw]; rfl
  · simp only [hk, if_false]
    by_cases hc : c
    · cases o <;> by_cases hf : fin <;> simp [hc, hf]
    · by_cases hf : fin <;> simp [hc, hf]
theorem takeWhile_le {α : Type} {P : α → Bool} {pre post : List α} {x : α} (h : ∀ y ∈ pre, P y = true) :
    ((pre ++ x :: post).takeWhile P).length ≤ pre.length ↔ P x = false := by
  rw [List.takeWhile_append_of_pos h, List.takeWhile_cons]
  cases P x <;> simp
theorem final_iff (e : Entry) : (e.test matches .final ..) = true ↔ Final e := by
  unfold Final; cases e.test <;> simp
theorem tests_other (L : Setting) {e : Entry} (h : ¬ Final e) :
    L.tests e = e.claims L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim) := by
  rw [Setting.tests]
  cases ht : e.test
  case final => exact absurd ⟨_, _, ht⟩ h
  all_goals exact Option.or_none
theorem judge_last (G : C.Good N b) {W : Party} (hW : W ≠ C.J) (hWe : W = C.S.E₁ ∨ W = C.S.E₂) (r : Reading) (shown : Claims)
    (last : List Entry → Run Unit) (hl : ∀ e ∈ r.1, e.i ∈ C.items)
    (htest : ∀ e ∈ r.1, (if C.S.other W = C.J then e.claims C.t (chalAt C.a C.t C.p e.i) (C.p.w1 e.i)
        (foundAt (a := C.a) (s := C.s) (J := C.J) (n := C.n) N C.p W shown e) else none) =
      e.claims (C.L W).t ((C.L W).c e.i) ((C.L W).w1 e.i) ((C.L W).seen e.i e.claim))
    (hlast : ∀ pre e post b', r.1 = pre ++ e :: post → (∀ x ∈ pre, (C.L W).Holds x ∧ (C.L W).tests x = none) →
      (C.L W).Holds e → e.claims (C.L W).t ((C.L W).c e.i) ((C.L W).w1 e.i) ((C.L W).seen e.i e.claim) = none → Final e →
      Grows b b' → ∃ b'', Grows b b'' ∧ sem C.host (last (pre ++ [e])) N b' = pure ((outcome ((C.L W).tests e), N), b'')) :
    ∃ b', Grows b b' ∧ sem C.host (judge C.a C.t C.J C.n C.p W r shown last) N b =
      pure ((outcome ((C.L W).refusal r), N), b') := by
  have hk := okCount_listed (V := C.V) (S := C.S) (W := W) r.1 fun e he => (lists_iff G.valid.1).2 (hl e he)
  unfold judge
  rw [sem_bind_ok (a := okCount C.V C.S W (r.1.map fun e => (e.i, e.claim))) (N₁ := N) (b₁ := b) _ _ _
    (sem_need_of (y := some _) none (by rw [sem_bookHost_ask, respond_check, if_pos ⟨G.passed, hWe, hW⟩]; rfl)),
    sem_bind_ok _ _ _ (sem_get ..)]
  dsimp only
  refine sem_loop_then (fun e => if (C.L W).Holds e then (C.L W).tests e else some .Tag) r.1 _ r.2 ?_
  · intro pre e post b' he hp g
    have hp' : ∀ x ∈ pre, (C.L W).Holds x ∧ (C.L W).tests x = none := fun x hx => by
      have := hp x hx
      split_ifs at this with hh
      exact ⟨hh, this⟩
    have hm : e ∈ r.1 := by simp [he]
    have hle : okCount C.V C.S W (r.1.map fun e => (e.i, e.claim)) ≤ pre.length ↔ ¬ (C.L W).Holds e := by
      rw [hk, he]
      exact (takeWhile_le fun y hy => decide_eq_true (hp' y hy).1).trans decide_eq_false_iff_not
    refine Exists.imp (fun b'' (x : Grows b b'' ∧ _ = _) => ⟨x.1, (sem_body_last ..).trans x.2⟩) ?_
    dsimp only
    by_cases hh : (C.L W).Holds e
    · rw [if_neg (mt hle.mp (not_not.mpr hh)), if_pos hh]
      erw [htest e hm]
      cases hc : e.claims (C.L W).t ((C.L W).c e.i) ((C.L W).w1 e.i) ((C.L W).seen e.i e.claim) with
      | some x => exact ⟨b', g, by rw [Setting.tests, hc]; rfl⟩
      | none =>
        rw [Option.elim_none]
        by_cases hf : Final e
        · erw [if_pos ((final_iff e).mpr hf)]
          rw [he, show (pre ++ e :: post).take (pre.length + 1) = pre ++ [e] by simp [List.take_append]]
          exact hlast pre e post b' he hp' hh hc hf g
        · exact ⟨b', g, by erw [if_neg (mt (final_iff e).mp hf)]; rw [tests_other _ hf, hc]; rfl⟩
    · exact ⟨b', g, by rw [if_pos (hle.mpr hh), if_neg hh]; rfl⟩

/-! ## The honest E₂'s message of step 8 -/

/-- The entries of the honest E₂'s message on one nonce. -/
def ents8 (C : Ctx) (m : Claims) (passes : Index → Option Index) (ν : Index) : List Entry := (passes ν).elim [] fun a =>
  (firstResp (resp8 C.V C.S m (ν, a))).elim
    (if LowerFailed C.S (Opens m) (Fails8 C.V C.S m) ν then
      [⟨(ν, a), shownBy C.L₂ (ν, a) highs, .final (dither (C.L₂.X ν C.S.E₁)) fun k => ((C.L₂.P (ν, a) C.S.E₁).1 k).val⟩] else [])
    fun r => [⟨(ν, a), shownBy C.L₂ (ν, a) [.inl r], .resp⟩]
section Honest
variable (T : C.Named) (G : C.Good N b) (hJ : C.S.E₂ ≠ C.J) {m : Claims} {passes : Index → Option Index}
  (hp : ∀ ν a, passes ν = some a ↔ UpTo C.S (Opens m) (ν, a) ∧ Opens m (ν, a))
include G hp
include T hJ in
theorem read8_honest (l pre : List Index) (free : Bool) (e : pre ++ l = (C.items.map (·.1)).dedup)
    (hfree : free = true ↔ ∀ ν ∈ pre, Failed C.S C.items (Opens m) (Fails8 C.V C.S m) ν) :
    read8 passes (fun ν => (ν, 1023) ∈ C.items) l free (l.flatMap (piece8 C.a C.t C.J C.n C.p (send8 C.V C.S m))) =
      (l.flatMap (ents8 C m passes), none) := by
  have Y := lays_of_valid G.valid.1
  induction l generalizing pre free with
  | nil => simp [read8, close]
  | cons ν l ih =>
    have ih' := fun f => ih (pre ++ [ν]) f (by simpa using e)
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← hfree] at ih'
    rw [List.flatMap_cons, List.flatMap_cons, ents8]
    cases ha : passes ν with
    | none =>
      have hn : ∀ a, ¬ (UpTo C.S (Opens m) (ν, a) ∧ Opens m (ν, a)) := fun a x => by rw [(hp _ _).mpr x] at ha; cases ha
      rw [failed_closed hn] at ih'
      rw [piece8_none fun a => send8_off (hn a), List.singleton_append, read8_zero (by simp [ha]), ih' _ (by simp [ha])]
      rfl
    | some a =>
      obtain ⟨hu, ho⟩ := (hp _ _).mp ha
      have hi := (Y.lists _).mp hu.1
      have off := fun a' => send8_other (V := C.V) hu ho (a' := a')
      rw [failed_open hu ho, fails8_iff ho] at ih'
      rw [Option.elim_some]
      cases hv : firstResp (resp8 C.V C.S m (ν, a)) with
      | some r =>
        rw [piece8_resp T G hJ hi off (send8_fails hu ho hv), List.cons_append, List.append_assoc, List.cons_append, shows_eq,
          read8_resp ha, ih' free (by simp [hv])]
        rfl
      | none =>
        have hs := send8_passes hu ho hv
        rw [Option.elim_none, Y.lower e, ← hfree]
        rw [Y.lower e, ← hfree] at hs
        cases free
        · rw [piece8_none fun a' => by
            by_cases h : a' = a
            · rw [h, hs]; exact if_neg Bool.false_ne_true
            · exact off a' h, List.singleton_append, read8_zero (by simp), Bool.false_and, ih' false (by simp [hv]),
            if_neg Bool.false_ne_true]
          rfl
        · rw [piece8_final T G hJ hi off (hs.trans (if_pos rfl)), List.cons_append, List.append_assoc, List.append_assoc,
            List.append_assoc, shows_eq, read8_final ha _ _ _ _ _ fun k => lt_trans (Fin.is_lt _) (by norm_num),
            ih' false (by simp [hv]), if_pos rfl]
          rfl
theorem carries_honest : Carries C (send8 C.V C.S m) ((C.items.map (·.1)).dedup.flatMap (ents8 C m passes)) := by
  have Y := lays_of_valid G.valid.1
  refine ⟨fun e he => ?_, fun ⟨ν, a⟩ hi => ?_, fun i x hx => ?_⟩
  · obtain ⟨ν, -, he⟩ := List.mem_flatMap.mp he
    rw [ents8] at he
    cases ha : passes ν <;> rw [ha] at he
    · cases he
    obtain ⟨hu, ho⟩ := (hp _ _).mp ha
    rw [Option.elim_some] at he
    cases hv : firstResp (resp8 C.V C.S m (ν, _)) <;> rw [hv] at he
    · rw [Option.elim_none] at he
      split_ifs at he with hl
      · rw [List.mem_singleton.mp he]
        dsimp only
        rw [send8_passes hu ho hv, if_pos hl, shown_val, other_E₂ G.valid.1, (on_shown _ _ _).1, highs_toFinset]
        exact ⟨_, rfl⟩
      · cases he
    · rw [List.mem_singleton.mp he]
      dsimp only
      rw [send8_fails hu ho hv, shown_val, other_E₂ G.valid.1]
      exact ⟨_, rfl⟩
  · have ho : UpTo C.S (Opens m) (ν, a) ∧ Opens m (ν, a) := by
      by_contra x; rw [send8_off x] at hi; cases hi
    simp only [List.mem_flatMap]
    suffices ∃ e ∈ ents8 C m passes ν, e.i = (ν, a) from
      this.imp fun e x => ⟨⟨ν, List.mem_dedup.mpr (List.mem_map_of_mem (f := (·.1)) ((Y.lists _).mp ho.1.1)), x.1⟩, x.2⟩
    rw [ents8, (hp _ _).mpr ho, Option.elim_some]
    cases hv : firstResp (resp8 C.V C.S m (ν, a))
    · rw [send8_passes ho.1 ho.2 hv] at hi
      rw [Option.elim_none, if_pos (by by_contra x; rw [if_neg x] at hi; cases hi)]
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · exact ⟨_, List.mem_singleton_self _, rfl⟩
  · rw [send8] at hx
    split_ifs at hx
    · exact Option.mem_some_iff.mp hx ▸ ok_claimOf ..
    · exact Option.mem_some_iff.mp hx ▸ ok_claimOf ..
    · cases hx
    · cases hx
include T in
theorem claims_honest (hm : ∀ i, Opens m i → resp8 C.V C.S m i = (C.V.total i).resp) {ν : Index} :
    ∀ e ∈ ents8 C m passes ν, e.claims C.L₁.t (C.L₁.c e.i) (C.L₁.w1 e.i) (C.L₁.seen e.i e.claim) = none := by
  have sees : ∀ i ps r, r ∈ ps → C.L₁.seen i (shownBy C.L₂ i ps) r = C.V.total i r := fun i ps r hr => by
    rw [seen_eq T]; exact seen_true _ C.S.E₂ _ i (by rw [shown_val, other_E₂ G.valid.1]) (List.mem_toFinset.mpr hr)
  intro e he
  rw [ents8] at he
  cases ha : passes ν <;> rw [ha] at he
  · cases he
  rw [Option.elim_some, hm _ ((hp _ _).mp ha).2] at he
  cases hv : firstResp (C.V.total (ν, _)).resp <;> rw [hv] at he
  · rw [Option.elim_none] at he
    split_ifs at he
    · rw [List.mem_singleton.mp he, claims_final rfl]
      dsimp only
      rw [resp_congr fun r => sees _ _ _ ((mem_highs _).mpr (by simp [respPolys]))]
      exact ⟨firstResp_none.mp hv, fun k => Fin.is_lt _⟩
    · cases he
  · rw [List.mem_singleton.mp he]
    simp only [Entry.claims, must_none]
    obtain ⟨k, hk⟩ := firstResp_some hv
    exact ⟨_, List.mem_toFinset.mpr (List.mem_singleton_self _), k, by
      rw [sees _ _ _ (List.mem_singleton_self _)]; rwa [resp_apply] at hk⟩
end Honest

/-! ## What step 7 opened -/

section Opened
variable {V : Values} {S : Session} {t : Vec 6 Fq} {pk : PK} {m : Claims}
theorem opens_send7 {i : Item} : Opens (send7 H pk t V S m) i ↔ UpTo S (Pass7 H pk t V S m) i ∧ Pass7 H pk t V S m i := by
  rw [Opens, send7]
  by_cases hu : UpTo S (Pass7 H pk t V S m) i
  · rw [if_pos hu]
    by_cases hq : Pass7 H pk t V S m i
    · rw [if_pos hq]; exact ⟨fun _ => ⟨hu, hq⟩, fun _ => ⟨_, rfl, rfl⟩⟩
    · rw [if_neg hq]
      refine ⟨fun ⟨cl, hc, h⟩ => ?_, fun x => absurd x.2 hq⟩
      rw [← Option.mem_some_iff.mp hc, claimOf_ps] at h
      cases hv : firstLow (low6 V S m i) <;> rw [hv] at h
      · exact absurd h low_ne_univ
      · exact absurd h (inr_ne _).1
  · rw [if_neg hu]; exact ⟨fun ⟨_, hc, _⟩ => (by cases hc), fun x => absurd x.1 hu⟩
theorem upTo_send7 {i : Item} : UpTo S (Opens (send7 H pk t V S m)) i ∧ Opens (send7 H pk t V S m) i ↔
    UpTo S (Pass7 H pk t V S m) i ∧ Pass7 H pk t V S m i :=
  ⟨fun x => opens_send7.mp x.2, fun x => ⟨⟨x.1.1, fun a ha hl y => x.1.2 a ha hl (opens_send7.mp y).2⟩, opens_send7.mpr x⟩⟩
theorem send7_open {i : Item} (h : UpTo S (Pass7 H pk t V S m) i ∧ Pass7 H pk t V S m i) :
    send7 H pk t V S m i = some (claimOf V S.E₁ S.E₂ i univ) := by rw [send7, if_pos h.1, if_pos h.2]
theorem resp8_send7 (i : Item) (h : Opens (send7 H pk t V S m) i) : resp8 V S (send7 H pk t V S m) i = (V.total i).resp := by
  rw [resp8, send7_open (opens_send7.mp h), Option.elim_some]
  exact resp_congr fun r => seen_true V _ _ i rfl (Finset.mem_univ _)
theorem passes_iff {O : Item → Prop} {o : List Item} (h : ∀ i, i ∈ o ↔ UpTo S O i ∧ O i) (ν a : Index) :
    (o.find? (·.1 = ν)).map (·.2) = some a ↔ UpTo S O (ν, a) ∧ O (ν, a) := by
  constructor
  · intro x
    obtain ⟨⟨ν', a'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp x
    obtain rfl : ν' = ν := by simpa using List.find?_some hf
    exact (h _).mp (List.mem_of_find?_eq_some hf)
  · intro x
    rw [find_unique ((h _).mpr x) (by simp) fun ⟨ν', a'⟩ hy hq => by
      obtain rfl : ν' = ν := by simpa using hq
      rw [upTo_unique ((h _).mp hy).1 ((h _).mp hy).2 x.1 x.2]]
    rfl
end Opened

end Refine.Stateless.Code
