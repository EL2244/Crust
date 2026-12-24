import Refine.Rime87.Proof.Coordinator.Revealed
/-! # coordinator.rs: the Sign values -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {K : ℕ}

/-- The word holds the response z, or none. -/
abbrev IsTold (o : Option (alloc.vec.Vec Poly)) (z : Option (Vec 7 Fq)) : Prop := Option.Rel (fun v y => IsVq 7 v.val y) o z
def AreTold (l : List (Option (alloc.vec.Vec Poly))) (z : Fin K → Option (Vec 7 Fq)) : Prop :=
  l.length = K ∧ ∀ k : Fin K, IsTold l[k.val]! (z k)
set_option linter.constructorNameAsVariable false in
theorem mod_q_response (r : pack.Reader) (b : Slice U8) (n : Usize) (hn : n.val = 7) (h : r.at.val ≤ b.val.length) :
    pack.Reader.mod_q r b n ⦃ x r' => r'.refusal = r.refusal ∧ ((∃ v z, x = .Ok v ∧ IsVq 7 v.val z ∧ r'.at.val ≤ b.val.length ∧
      (bytes b.val).drop r.at.val = responseBytes z ++ (bytes b.val).drop r'.at.val) ∨
      (x = .Err r.refusal ∧ ∀ z, ¬ responseBytes z <+: (bytes b.val).drop r.at.val)) ⦄ := by
  have := big
  have l : b.length = b.val.length := rfl
  refine spec_mono (reader_mod_q_spec r b n h (by omega)) ?_
  rintro ⟨x, r'⟩ ⟨e, c⟩
  refine ⟨e, ?_⟩
  rw [hn] at c
  split_ifs at c with c1
  · obtain ⟨a, c⟩ := c
    dsimp only at c
    split_ifs at c with c2
    · obtain ⟨v, rfl, v1, v2, v3⟩ := c
      refine .inl ⟨v, fun i => ((streamOf ((bytes b.val).drop r.at.val)).field 0 23 i : ℕ), rfl,
        ⟨v1, v3, funext fun i => by rw [vq, v2 i i.isLt, Int.cast_natCast]⟩, by omega, ?_⟩
      rw [responseBytes_of _ (by simp; omega) c2, a, ← List.drop_drop, List.take_append_drop]
    · refine .inr ⟨c, fun z ⟨w, hw⟩ => c2 fun i hi => ?_⟩
      rw [← hw, field_response z w ⟨i, hi⟩]; exact ZMod.val_lt _
  · refine .inr ⟨c.1, fun z hz => c1 ?_⟩
    simpa using hz.length_le
theorem codes_flags (r : pack.Reader) (b : Slice U8) (n : Usize) (hn : n.val = K) (hK : K ≤ 256) (h : r.at.val = 0) :
    pack.Reader.codes r b 1#usize n ⦃ x r' => r'.refusal = r.refusal ∧ ((∃ v, ∃ f : Fin K → Bool, x = .Ok v ∧ v.val.length = K ∧
      (∀ k : Fin K, f k = true ↔ v.val[k.val]! = 1#u8) ∧ r'.at.val = (K + 7) / 8 ∧ r'.at.val ≤ b.val.length ∧
        (bytes b.val).take ((K + 7) / 8) = flagBytes f) ∨ (x = .Err r.refusal ∧ ∀ f : Fin K → Bool, ¬ flagBytes f <+: bytes b.val)) ⦄ := by
  have l : b.length = b.val.length := rfl
  refine spec_mono (reader_codes_spec r b _ n (by omega) (.inl rfl) (by omega)) ?_
  rintro ⟨x, r'⟩ ⟨e, c⟩
  refine ⟨e, ?_⟩
  rw [hn, h, show (1#usize).val = 1 from rfl, List.drop_zero] at c
  dsimp only at c
  rw [show (1 * K + 7) / 8 = (K + 7) / 8 by rw [one_mul]] at c
  split_ifs at c with c1 c2
  · obtain ⟨a, v, rfl, hv⟩ := c
    refine .inl ⟨v, _, rfl, by simpa using congrArg List.length hv, fun k => ?_, by omega, by omega,
      (flagBytes_of _ (by simp; omega) c2).symm⟩
    rw [decide_eq_true_eq, UScalar.eq_equiv, ← nats_get, hv, getElem!_pos _ k.val (by simp), List.getElem_map, List.getElem_range]; rfl
  · refine .inr ⟨c.2, fun f ⟨w, hw⟩ => c2 ?_⟩
    rw [← hw, List.take_left' (flagBytes_length f)]; exact flags_lt f
  · refine .inr ⟨c.1, fun f hf => c1 ?_⟩
    simpa using hf.length_le
theorem response_spec (r : pack.Reader) (b : Slice U8) (j : U16) (bit : U8) (picked : Bool) (n : Usize) (hn : n.val = 7)
    (h : r.at.val ≤ b.val.length) (hr : r.refusal = .Party j) : coordinator.response r b j bit picked n ⦃ x r' => r'.refusal = .Party j ∧
      ((∃ o z, x = .Ok o ∧ (IsTold o z ∧ (z.isSome ↔ bit = 1#u8) ∧ (z.isSome → picked)) ∧ r'.at.val ≤ b.val.length ∧
        (bytes b.val).drop r.at.val = told z ++ (bytes b.val).drop r'.at.val) ∨
      (x = .Err (.Party j) ∧ bit = 1#u8 ∧ (picked → ∀ z, ¬ responseBytes z <+: (bytes b.val).drop r.at.val))) ⦄ := by
  unfold coordinator.response
  by_cases c : bit = 1#u8
  swap
  · rw [if_pos (by simpa using c)]
    exact (spec_ok _).2 ⟨hr, .inl ⟨_, none, rfl, ⟨.none, by simp [c], by simp⟩, h, rfl⟩⟩
  rw [if_neg (by simp [c])]
  cases picked
  · exact (spec_ok _).2 ⟨hr, .inr ⟨rfl, c, nofun⟩⟩
  refine spec_bind (mod_q_response r b n hn h) ?_
  rintro ⟨x, r'⟩ ⟨e, ⟨v, z, rfl, a1, a2, a3⟩ | ⟨rfl, a⟩⟩
  · exact try_ok _ _ ((spec_ok _).2 ⟨e.trans hr, .inl ⟨_, some z, rfl, ⟨.some a1, by simp [c], by simp⟩, a2, by rw [told_some, a3]⟩⟩)
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨e.trans hr, .inr ⟨by rw [hr], c, fun _ => a⟩⟩

/-- The strings told for the first n attempts. -/
def toldTo (z : ℕ → Option (Vec 7 Fq)) (n : ℕ) : Bytes := (List.range n).flatMap fun m => told (z m)
theorem toldTo_succ (z : ℕ → Option (Vec 7 Fq)) (n : ℕ) : toldTo z (n + 1) = toldTo z n ++ told (z n) := by
  simp [toldTo, List.range_succ]
theorem toldTo_length {z z' : ℕ → Option (Vec 7 Fq)} : ∀ n, (∀ m < n, (z m).isSome = (z' m).isSome) → (toldTo z n).length = (toldTo z' n).length
  | 0, _ => rfl
  | n + 1, h => by
    have := h n (by omega)
    rw [toldTo_succ, toldTo_succ, List.length_append, List.length_append, toldTo_length n fun m hm => h m (by omega)]
    cases a : z n <;> cases b : z' n <;> simp_all [told_none, told_some]
theorem toldTo_prefix (z : ℕ → Option (Vec 7 Fq)) {n m : ℕ} (h : n ≤ m) : toldTo z n <+: toldTo z m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => rw [toldTo_succ]; exact ih.trans (List.prefix_append _ _)
/-- A list of K values read at a number. -/
def onNat {β : Type} (z : Fin K → Option β) (m : ℕ) : Option β := if h : m < K then z ⟨m, h⟩ else none
theorem toldTo_fin (z : ℕ → Option (Vec 7 Fq)) : ((List.finRange K).flatMap fun k : Fin K => told (z k.val)) = toldTo z K := by
  rw [toldTo, ← List.map_coe_finRange_eq_range, List.flatMap_map]
theorem toldTo_onNat (z : Fin K → Option (Vec 7 Fq)) : ((List.finRange K).flatMap fun k => told (z k)) = toldTo (onNat z) K := by
  rw [← toldTo_fin]; simp [onNat]
/-- The values z have the bits of the list, and a pick where a bit is set. -/
def Marks (bits : List U8) (picks : List (Option rime.steer.Pick)) (m : ℕ) (z : Option (Vec 7 Fq)) : Prop :=
  (z.isSome ↔ bits[m]! = 1#u8) ∧ (z.isSome → (picks[m]!).isSome)
theorem responses_spec (r : pack.Reader) (b : Slice U8) (j : U16) (bits : Slice U8) (picks : Slice (Option rime.steer.Pick)) (n : Usize)
    (hn : n.val = 7) (h : r.at.val ≤ b.val.length) (hr : r.refusal = .Party j) (h1 : bits.val.length = K) (h2 : picks.val.length = K) :
    coordinator.responses r b j bits picks n ⦃ x r' => r'.refusal = .Party j ∧
      ((∃ out, ∃ z : ℕ → Option (Vec 7 Fq), x = .Ok out ∧ Kept (fun m o => IsTold o (z m) ∧ Marks bits.val picks.val m (z m)) K out.val ∧
        r'.at.val ≤ b.val.length ∧ (bytes b.val).drop r.at.val = toldTo z K ++ (bytes b.val).drop r'.at.val) ∨
      (x = .Err (.Party j) ∧ ∀ z, (∀ m < K, Marks bits.val picks.val m (z m)) → (bytes b.val).drop r.at.val ≠ toldTo z K)) ⦄ := by
  let I (i : ℕ) (s : pack.Reader × alloc.vec.Vec (Option (alloc.vec.Vec Poly)) × Bool × Abort) : Prop := s.1.refusal = .Party j ∧
    if s.2.2.1 then ∃ z : ℕ → Option (Vec 7 Fq), Kept (fun m o => IsTold o (z m) ∧ Marks bits.val picks.val m (z m)) i s.2.1.val ∧
      s.1.at.val ≤ b.val.length ∧ (bytes b.val).drop r.at.val = toldTo z i ++ (bytes b.val).drop s.1.at.val
    else s.2.2.2 = .Party j ∧ ∀ z, (∀ m < K, Marks bits.val picks.val m (z m)) → (bytes b.val).drop r.at.val ≠ toldTo z K
  unfold coordinator.responses coordinator.responses_loop
  refine spec_bind (index_loop _ I (I K) _ _ _ (by simp) ⟨hr, (if_pos rfl).mpr ⟨fun _ => none, by simp [Kept], h, rfl⟩⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, out, fine, w⟩ hi e ⟨a, c⟩
    have hi : i.val < K := by simpa [h1] using hi
    unfold coordinator.responses_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    cases fine
    · exact (spec_ok _).2 ⟨_, rfl, a, c⟩
    obtain ⟨z, z1, z2, z3⟩ := (if_pos rfl).mp c
    refine spec_bind (slice_index _ i (by omega)) fun bit hb => spec_bind (slice_index _ i (by omega)) fun o ho =>
      spec_bind (response_spec s b j bit _ n hn z2 a) ?_
    rintro ⟨x, s'⟩ ⟨e', ⟨u, y, rfl, u1, u2, u3⟩ | ⟨rfl, u1, u2⟩⟩
    · refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [z1.1]; scalar_tac)) fun out' h' => (spec_ok _).2
        ⟨_, rfl, e', (if_pos rfl).mpr ⟨Function.update z i.val y, h' ▸ Kept.push ⟨z1.1, fun m hm => ?_⟩ ?_, u2, ?_⟩⟩
      · rw [Function.update_of_ne hm.ne]; exact z1.2 m hm
      · rw [Function.update_self]; exact ⟨u1.1, hb ▸ u1.2.1, ho ▸ u1.2.2⟩
      · rw [toldTo_succ, Function.update_self, List.append_assoc, ← u3, z3]
        exact congrArg (· ++ _) (List.flatMap_congr fun m hm => by rw [Function.update_of_ne (List.mem_range.1 hm).ne])
    · refine (spec_ok _).2 ⟨_, rfl, e', (if_neg nofun).mpr ⟨rfl, fun z' h' q => ?_⟩⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((h' _ hi).1.2 (hb ▸ u1))
      obtain ⟨rest, hrest⟩ := toldTo_prefix z' (show i.val + 1 ≤ K from hi)
      rw [← q, z3, toldTo_succ, hy, told_some, List.append_assoc] at hrest
      refine u2 (ho ▸ (h' _ hi).2 (by simp [hy])) y ⟨rest, (List.append_inj hrest (toldTo_length _ fun m hm => ?_)).2⟩
      exact Bool.eq_iff_iff.2 ((h' m (by omega)).1.trans (z1.2 m hm).2.1.symm)
  · rintro it it' ⟨s, out, fine, w⟩ e c
    unfold coordinator.responses_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h1] using c⟩
  · rintro ⟨s, out, fine, w⟩ ⟨a, c⟩
    cases fine
    · obtain ⟨e, d⟩ := (if_neg nofun).mp c
      exact (spec_ok _).2 ⟨a, .inr ⟨congrArg _ e, d⟩⟩
    · obtain ⟨z, c⟩ := (if_pos rfl).mp c
      exact (spec_ok _).2 ⟨a, .inl ⟨_, z, rfl, c⟩⟩

variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}
/-- The bytes are a Sign value whose answered attempts are wanted and have picks. -/
def Answers (O : Oracles φ κ) (g : Group (G φ κ)) (t : Desk φ κ) (b : Bytes) (z : Fin ρ.K → Option (Vec 7 Fq)) : Prop :=
  b = answerBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome → t.want k ∧ (t.pick O g k).isSome
/-- The bytes are the responses to the wanted attempts. -/
def Responds (t : Desk φ κ) (b : Bytes) (z : Fin ρ.K → Option (Vec 7 Fq)) : Prop :=
  b = responsesBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome = t.want k
theorem cut_isSome {β : Type} (w : Fin K → Bool) (p : Fin K → Option β) (k : Fin K) : (cut w p k).isSome = true ↔ w k ∧ (p k).isSome := by
  unfold cut; split <;> simp [*]
/-- What the call answers gives on the value of member m, for a form F of values. -/
def Reads (x : coordinator.Session) (y : group.Group) (F : Bytes → (Fin K → Option (Vec 7 Fq)) → Prop) (n : ℕ) : Prop :=
  ∀ (m : Usize), m.val < n → ∀ b : Slice U8, coordinator.Session.answers x y m b ⦃ r => if ∃ z, F (bytes b.val) z then
    ∃ out, r = .Ok out ∧ ∀ z, F (bytes b.val) z → AreTold out.val z else r = .Err (.Party x.members.val[m.val]!) ⦄
theorem answers_spec (hr : IsRow y.row ρ) (h : IsDesk O g x t) (s3 : t.stage = 3) : Reads x y (Answers O g t) ρ.t := by
  intro m hm b
  obtain ⟨-, -, -, -, k256, -⟩ := sizes ρ hr.mem
  have lm := parties_len h.members
  have hp : ArePicks g x.picks.deref.val _ _ _ := deref_val x.picks ▸ h.picks.1 s3
  have l : b.length = b.val.length := rfl
  unfold coordinator.Session.answers coordinator.Session.listed
  refine spec_bind (vec_index _ m (by omega)) fun j hj => spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => ?_
  rw [if_pos (by have := h.stage; scalar_tac), ← hj]
  refine spec_bind (codes_flags r b _ hr.attempts k256 r0) ?_
  rintro ⟨u, r2⟩ ⟨e2, ⟨bits, f, rfl, f1, f2, f3, f4, f5⟩ | ⟨rfl, c⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok, if_neg fun ⟨z, e, _⟩ => c _ ⟨_, (e.trans (answerBytes_eq z)).symm⟩, r1]
  have back : ∀ z : Fin ρ.K → _, bytes b.val = answerBytes z → (∀ k, (z k).isSome → t.want k ∧ (t.pick O g k).isSome) →
      (∀ k < ρ.K, Marks bits.val x.picks.deref.val k (onNat z k)) ∧ (bytes b.val).drop r2.at.val = toldTo (onNat z) ρ.K := fun z e hz => by
    rw [answerBytes_eq, toldTo_onNat] at e
    rw [e, List.take_left' (flagBytes_length _)] at f5
    refine ⟨fun k hk => ?_, by rw [e, f3, List.drop_left' (flagBytes_length _)]⟩
    rw [onNat, dif_pos hk]
    exact ⟨congrFun (flagBytes_inj f5) ⟨k, hk⟩ ▸ f2 ⟨k, hk⟩, fun a => (hp.isSome ⟨k, hk⟩).trans ((cut_isSome ..).2 (hz _ a))⟩
  refine try_ok _ _ (spec_bind (vec_index _ m (by omega)) fun j' hj' => ?_)
  obtain rfl : j = j' := hj.trans hj'.symm
  refine spec_bind (responses_spec (K := ρ.K) r2 b j _ _ _ hr.level.l' f4 (e2.trans r1) (by rw [deref_val, f1]) hp.1) ?_
  rw [deref_val bits]
  rintro ⟨u, r4⟩ ⟨e4, ⟨out, z, rfl, z1, z2, z3⟩ | ⟨rfl, c⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok, if_neg fun ⟨z, e, hz⟩ => c _ (back z e hz).1 (back z e hz).2]
  refine try_ok _ _ (spec_bind (reader_done_spec r4 b) fun u hu => ?_)
  split_ifs at hu with c <;> subst hu
  · have e : bytes b.val = answerBytes fun k : Fin ρ.K => z k := by
      rw [answerBytes_eq, toldTo_fin, ← List.take_append_drop ((ρ.K + 7) / 8) (bytes b.val), f5, ← f3, z3,
        List.drop_of_length_le (by simp; omega), List.append_nil]
      congr 2; funext k
      exact Bool.eq_iff_iff.2 ((f2 k).trans (z1.2 k k.isLt).2.1.symm)
    refine try_ok _ _ ((spec_ok _).2 ((if_pos ⟨_, e, fun k a => (cut_isSome ..).1 ((hp.isSome k).symm.trans ((z1.2 k k.isLt).2.2 a))⟩).mpr
      ⟨_, rfl, fun z' e' => ?_⟩))
    obtain rfl := answerBytes_inj (e.symm.trans e'.1)
    exact ⟨z1.1, fun k => (z1.2 k k.isLt).1⟩
  · refine try_err _ _ ?_
    dsimp only
    rw [Sess.residual, spec_ok]
    refine (if_neg fun ⟨z', e, hz⟩ => c ?_).mpr (by rw [e4])
    obtain ⟨b1, b2⟩ := back z' e hz
    have := congrArg List.length (z3.symm.trans b2)
    rw [List.length_append, toldTo_length (z := z) (z' := onNat z') _ fun k hk =>
      Bool.eq_iff_iff.2 ((z1.2 k hk).2.1.trans (b1 k hk).1.symm)] at this
    simp at this; omega
theorem vec_clone (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU8.clone) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem responds_spec (hr : IsRow y.row ρ) (h : IsDesk O g x t) (s4 : t.stage = 4) : Reads x y (Responds t) ρ.t := by
  intro m hm b
  have lm := parties_len h.members
  obtain ⟨hp, picked, w1, w2⟩ := h.picks.2.1 s4
  replace hp : ArePicks g x.picks.deref.val _ _ _ := deref_val x.picks ▸ hp
  have l : b.length = b.val.length := rfl
  have bit (k : Fin ρ.K) : x.wanted.val[k.val]! = 1#u8 ↔ t.want k = true := by
    rw [UScalar.eq_equiv, w2]; cases t.want k <;> simp
  unfold coordinator.Session.answers coordinator.Session.listed
  refine spec_bind (vec_index _ m (by omega)) fun j hj => spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => ?_
  rw [if_neg (by have := h.stage; scalar_tac), ← hj, vec_clone, bind_tc_ok, bind_tc_ok]
  have back : ∀ z : Fin ρ.K → _, Responds t (bytes b.val) z →
      (∀ k < ρ.K, Marks x.wanted.val x.picks.deref.val k (onNat z k)) ∧ (bytes b.val).drop r.at.val = toldTo (onNat z) ρ.K := fun z ⟨e, hz⟩ => by
    refine ⟨fun k hk => ?_, by rw [r0, List.drop_zero, e, ← toldTo_onNat]; rfl⟩
    rw [onNat, dif_pos hk]
    exact ⟨by rw [hz, bit ⟨k, hk⟩], fun a => (hp.isSome ⟨k, hk⟩).trans (picked _ (hz _ ▸ a))⟩
  refine try_ok _ _ (spec_bind (vec_index _ m (by omega)) fun j' hj' => ?_)
  obtain rfl : j = j' := hj.trans hj'.symm
  refine spec_bind (responses_spec (K := ρ.K) r b j _ _ _ hr.level.l' (by omega) r1 (by rw [deref_val, w1]) hp.1) ?_
  rw [deref_val x.wanted]
  rintro ⟨u, r4⟩ ⟨e4, ⟨out, z, rfl, z1, z2, z3⟩ | ⟨rfl, c⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok, if_neg fun ⟨z, e⟩ => c _ (back z e).1 (back z e).2]
  refine try_ok _ _ (spec_bind (reader_done_spec r4 b) fun u hu => ?_)
  split_ifs at hu with c <;> subst hu
  · have e : Responds t (bytes b.val) fun k : Fin ρ.K => z k := by
      refine ⟨?_, fun k => Bool.eq_iff_iff.2 ((z1.2 k k.isLt).2.1.trans (bit k))⟩
      rw [r0, List.drop_zero, List.drop_of_length_le (by simp; omega), List.append_nil] at z3
      exact z3.trans (toldTo_fin z).symm
    refine try_ok _ _ ((spec_ok _).2 ((if_pos ⟨_, e⟩).mpr ⟨_, rfl, fun z' e' => ?_⟩))
    obtain rfl : (fun k : Fin ρ.K => z k) = z' := funext fun k =>
      told_inj _ _ (fun k => (e.2 k).trans (e'.2 k).symm) _ (e.1.symm.trans e'.1) k (List.mem_finRange k)
    exact ⟨z1.1, fun k => (z1.2 k k.isLt).1⟩
  · refine try_err _ _ ?_
    dsimp only
    rw [Sess.residual, spec_ok]
    refine (if_neg fun ⟨z', e⟩ => c ?_).mpr (by rw [e4])
    obtain ⟨b1, b2⟩ := back z' e
    have := congrArg List.length (z3.symm.trans b2)
    rw [List.length_append, toldTo_length (z := z) (z' := onNat z') _ fun k hk =>
      Bool.eq_iff_iff.2 ((z1.2 k hk).2.1.trans (b1 k hk).1.symm)] at this
    simp at this; omega
theorem all_answers_spec {F : Bytes → (Fin ρ.K → Option (Vec 7 Fq)) → Prop} (one : Reads x y F ρ.t) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ρ.t) :
    coordinator.Session.all_answers x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∃ z, F (bytes (v.val[m]!).val) z)
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ out, r = .Ok out ∧
        Kept (fun m a => ∀ z, F (bytes (v.val[m]!).val) z → AreTold a.val z) ρ.t out.val else r = .Err w ⦄ := by
  unfold coordinator.Session.all_answers coordinator.Session.all_answers_loop
  refine spec_bind (try_loop _ _ (fun m => ∃ z, F (bytes (v.val[m]!).val) z) (fun m => .Party x.members.val[m]!)
    (fun i (p : alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec Poly)))) =>
      Kept (fun m a => ∀ z, F (bytes (v.val[m]!).val) z → AreTold a.val z) i p.val) _ _ (by simp [Kept]) ?_ ?_ ?_) ?_
  · intro i it it' s w hi e hs
    have hi : i.val < v.val.length := by simpa using hi
    unfold coordinator.Session.all_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i hi) fun a ha => spec_bind (one i (hv ▸ hi) _) fun r hr => ?_
    rw [deref_val, ha] at hr
    split_ifs at hr with c
    · obtain ⟨p, rfl, hp⟩ := hr
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hs.1]; scalar_tac)) fun s' h' => (spec_ok _).2 (.inl ⟨c, _, rfl, h' ▸ hs.push hp⟩)
    · subst hr; exact (spec_ok _).2 (.inr ⟨c, _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.Session.all_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.Session.all_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    have e : (Slice.len v).val = ρ.t := by simpa using hv
    rw [e] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, w, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, a, (if_pos rfl).mpr ⟨_, rfl, b rfl⟩⟩
end Rime.Mldsa87.MaskedForm.Tie.Coord
