import Refine.MoulinHelpedSealed.ChosenMoves.Files
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Plan
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.FileStart
import Refine.MoulinHelpedSealed.Inner.Keeps
/-! # A batch keeps the names in its task, and the calls on key files read them -/
noncomputable section
namespace Refine.Helped.Shut
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
variable [E : moulin_majority.Ext] {P : Type} (I : prepare.Program P) (s : sealed.party.Prepare P)
theorem layer_keeps (y) : Gives (sealed.party.Prepare.round I s y) fun z => partsOf z.2.inner = partsOf s.inner := by
  unfold sealed.party.Prepare.round
  simp only [core.mem.replace, prepare.Prepare.channel, Std.uncurry_apply_pair, bind_tc_ok]
  refine .any fun _ => .any fun _ => ?_
  split
  swap; · exact .any fun _ => .ret rfl
  refine .any fun ⟨_, _, _⟩ => .any fun _ => Gives.bind (R := fun p => partsOf p = partsOf s.inner) ?_ fun p hp => .any fun _ => ?_
  · split
    · exact .any fun _ => .any fun _ => (round_keeps I _ _).with fun _ _ h => .ret h
    · exact .ret rfl
  split
  swap; · exact .any fun _ => .ret hp
  refine .any fun _ => (round_keeps I _ _).with fun _ _ h => ?_
  repeat' first | exact .ret (h.trans hp) | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem last_keeps (ch m) : Gives (sealed.party.Prepare.last I s ch m) fun z => z.2.inner = s.inner := by
  unfold sealed.party.Prepare.last
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | split | dsimp only
theorem on_keeps (own c x) : Gives (sealed.party.Prepare.start_on I own c x) fun z => ∀ s v, z = .Ok (s, v) →
    ∃ c', sealed.sealed_task c = ok c' ∧ partsOf s.inner = c'.parts := by
  have back {T : Type} (r) {Q : core.result.Result T Abort → Prop} (h : ∀ a, Q (.Err a)) :
      Gives (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) r) Q := by
    intro a e
    cases r with
    | Ok x => exact nomatch x
    | Err x => simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at e; cases Result.ok_injective e; exact h _
  unfold sealed.party.Prepare.start_on
  refine .any fun _ => .any fun _ => Gives.bind (R := fun t => sealed.sealed_task c = ok t) (fun _ e => e) fun t ht => (start_keeps I _ _ _).bind fun r hr => ?_
  rcases r with ⟨p, m⟩ | a
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact .any fun _ => .ret fun _ _ e => by cases e; exact ⟨t, ht, hr _ _ rfl⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact back _ fun _ _ _ e => nomatch e
end Refine.Helped.Shut
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Refine.Helped (Tables slice)
open Refine.Helped.Sign
open Refine.HelpedLayer (of_bind)
variable {G : Setup} {X : Tables} {v : Bytes × Bytes}
theorem named_of {c u} (h : moulin_helped.committee.named c = ok u) : (bytes u.1.val, bytes u.2.val) = ((owned c.parts.val).getD 3 [], (owned c.parts.val).getD 5 []) := by
  have ix {i : Usize} {w} (e : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) c.parts i = ok w) : bytes w.val = (owned c.parts.val).getD i.val [] := by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at e
    split at e
    · simp at e
    · next q => cases Result.ok_injective e; simp [owned, List.getD_eq_getElem?_getD, show c.parts.val[i.val]? = some w from q]
  unfold moulin_helped.committee.named at h
  obtain ⟨_, e₁, h⟩ := of_bind h
  rw [vec_clone, bind_tc_ok] at h
  obtain ⟨_, e₂, h⟩ := of_bind h
  rw [vec_clone, bind_tc_ok] at h
  cases Result.ok_injective h
  exact Prod.ext (ix e₁) (ix e₂)
/-- A round keeps the names, and the last one hands them to the ready batch. -/
theorem round_named {s y r s'} (h : moulin_helped.sealed.Prepare.round (X := X.ext) s y = ok (r, s')) (n : Naming v (.batch s)) :
    Naming v (.batch s') ∧ ∀ z m ph, r = .Ok (.Done (some z) m) → Naming v (.ready z ph) := by
  unfold moulin_helped.sealed.Prepare.round at h
  obtain ⟨⟨z, q⟩, e, h⟩ := of_bind h
  have k : Naming v (.batch q) := by have := Refine.Helped.Shut.layer_keeps (E := X.ext) _ _ _ _ e; simp only [Naming] at n ⊢; rwa [show q.inner.early.task.parts = _ from this]
  rcases z with (_ | ⟨_ | _, _⟩) | _ <;> simp only [Std.uncurry_apply_pair, try_ok, try_err, try_back, bind_tc_ok, sealed.party.Prepare.early, prepare.Prepare.impl.early] at h
  · cases Result.ok_injective h; exact ⟨k, nofun⟩
  · cases Result.ok_injective h; exact ⟨k, nofun⟩
  · obtain ⟨_, -, h⟩ := of_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := of_bind h
    obtain ⟨u, eu, h⟩ := of_bind h
    obtain ⟨⟨_, q'⟩, el, h⟩ := of_bind h
    cases Result.ok_injective h
    have := Refine.Helped.Shut.last_keeps (E := X.ext) _ _ _ _ _ el
    exact ⟨by simp only [Naming] at k ⊢; rwa [show s'.inner = q.inner from this], fun _ _ _ c => by cases c; exact (named_of eu).trans k⟩
  · cases Result.ok_injective h; exact ⟨k, nofun⟩
/-- Each later call keeps the names. -/
theorem feeds_named {N : Sealed.OnBytes.Setting G Unit} {i store} {d : MoulinHelpedSealed.Bench G Unit} {p e y w s} (ep : d.procs p = some e)
    (h : MoulinHelpedSealed.feeds N X i store d p e y = some w) (hs : w.2.procs p = some s) (n : Naming v e.stands) : Naming v s.stands := by
  have aft {β : Type} {r : Result β} {f : β → Option (Sealed.OnBytes.Said G × MoulinHelpedSealed.Bench G Unit)} (u : MoulinHelpedSealed.after r f = some w) : ∃ x, r = .ok x ∧ f x = some w := by
    unfold MoulinHelpedSealed.after at u; split at u
    · next v => exact ⟨_, v.choose_spec, u⟩
    · cases u
  have fin {z : Sealed.OnBytes.Said G} {s' : MoulinHelpedSealed.Seat G} (u : some (z, { d with procs := update d.procs p (some s') }) = some w) : s = s' := by
    cases u; simp only [update_self] at hs; cases hs; rfl
  have no {z : Sealed.OnBytes.Said G} (u : some (z, d) = some w) : Naming v s.stands := by
    cases u; rw [ep] at hs; cases hs; exact n
  have kept {z z' : moulin_helped.deposit.Ready} {ph ph'} (st : e.stands = .ready z ph) (u : z'.named = z.named) : Naming v (.ready z' ph') := by
    rw [st] at n; simp only [Naming] at n ⊢; rwa [u]
  unfold MoulinHelpedSealed.feeds at h
  dsimp only at h
  split at h
  · next st =>
    obtain ⟨⟨r, q⟩, er, h⟩ := aft h
    obtain ⟨a, c⟩ := round_named er (st ▸ n)
    rcases r with (_ | ⟨_ | _, _⟩) | _ <;> cases fin h
    exacts [a, trivial, c _ _ _ rfl, trivial]
  · obtain ⟨_, er, h⟩ := aft h
    cases fin h; trivial
  · obtain ⟨_, er, h⟩ := aft h
    cases fin h; trivial
  · next z ph k y' st =>
    split at h
    swap; · exact no h
    split at h
    swap; · exact no h
    split at h
    · obtain ⟨⟨r, q⟩, er, h⟩ := aft h
      rcases r with ⟨_, _⟩ | _ <;> cases fin h <;> exact kept st (short_kept er).2
    · obtain ⟨⟨r, q⟩, er, h⟩ := aft h
      have : q.named = z.named := by split at er; exacts [(long_kept er).2, (help_kept er).2]
      rcases r with ⟨_, _⟩ | _ <;> cases fin h <;> exact kept st this
  · next z ph k y' st =>
    split at h
    · obtain ⟨⟨r, q, u⟩, er, h⟩ := aft h
      have := (long_round_kept er).2
      rcases r with (_ | _) | a
      · cases fin h; exact kept st this
      · cases fin h; exact kept st this
      · cases a <;> cases fin h <;> exact kept st this
    · obtain ⟨⟨r, q, u⟩, er, h⟩ := aft h
      have := (short_round_kept er).2
      rcases r with (_ | _) | a
      · cases fin h; exact kept st this
      · cases fin h; exact kept st this
      · cases a <;> cases fin h <;> exact kept st this
    · exact no h
  · exact no h
theorem filed_named {r nb sh old z r'} (h : moulin_helped.deposit.Ready.filed (X := X.ext) r nb sh old = ok (z, r')) : r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.filed at h
  repeat' first | (cases Result.ok_injective h; rfl) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [Std.uncurry] at h) | split at h
variable {r : moulin_helped.deposit.Ready} {y old : Slice U8} {x : committee.Share} {sh : committee.Shared}
/-- asked refuses with Task, or gives attempts on which the request is that of the coordinator. -/
theorem asked_cases {k z} (h : moulin_helped.deposit.Ready.asked (X := X.ext) r y sh old k = ok z) : z = .Err .Task ∨ ∃ u, z = .Ok u ∧
    ∃ (nb : Slice U8) (q : _), nb.val.length ≤ y.val.length ∧ moulin_helped.deposit.Ready.file_request (X := X.ext) r nb sh old k = ok q ∧ bytes q.val = bytes y.val := by
  unfold moulin_helped.deposit.Ready.asked at h
  obtain ⟨o, -, h⟩ := of_bind h
  cases o with
  | none => exact .inl (Result.ok_injective h).symm
  | some l =>
  obtain ⟨a, -, h⟩ := of_bind h
  obtain ⟨s, es, h⟩ := of_bind h
  obtain ⟨b, -, h⟩ := of_bind h
  cases b <;> simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, decide_true, decide_false, req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  swap; · exact .inl (Result.ok_injective h).symm
  obtain ⟨s1, e1, h⟩ := of_bind h
  obtain ⟨q, eq, h⟩ := of_bind h
  rw [Refine.Helped.vec_eq, bind_tc_ok] at h
  by_cases c : bytes q.val = bytes y.val <;> simp only [c, decide_true, decide_false, req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  swap; · exact .inl (Result.ok_injective h).symm
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨u, -, h⟩ := of_bind h
  refine .inr ⟨u, (Result.ok_injective h).symm, s1, q, ?_, eq, c⟩
  have l1 : s1.val.length ≤ s.val.length := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at e1
    split at e1
    · cases Result.ok_injective e1; simp
    · simp at e1
  have l2 : s.val.length ≤ y.val.length := by
    unfold hash.Span.of at es
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at es
    split at es
    · cases Result.ok_injective es; simp [List.slice]
    · simp at es
  omega
/-- On more than f + 1 holders, serves passes on the names of the batch alone. -/
theorem serves_names (h : moulin_helped.deposit.Ready.serves (X := X.ext) r sh = ok true) (wide : r.batch.ch.group.f.val + 1 < r.batch.ch.group.old.val.length) :
    (sh.key.bytes = r.batch.key.bytes ∧ sh.key.t.val = r.batch.key.t.val) ∧ ∃ d, committee.Committee.hash (X := X.ext) sh.committee = ok d ∧ (bytes d.val, bytes sh.name.val) = (bytes r.named.1.val, bytes r.named.2.val) := by
  have top := r.batch.ch.group.old.property
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.add_spec (x := r.batch.ch.group.f) (y := 1#usize) (by scalar_tac))
  unfold moulin_helped.deposit.Ready.serves at h
  simp only [fips.PublicKey.impl.bytes, fips.PublicKey.impl.t, bind_tc_ok, arrays_ne, values_ne, deref_val, ei, decide_eq_true_eq] at h
  split at h
  · cases Result.ok_injective h
  rename_i k₁
  split at h
  · cases Result.ok_injective h
  rename_i k₂
  refine ⟨⟨not_not.1 k₁, not_not.1 k₂⟩, ?_⟩
  rw [if_neg (by scalar_tac)] at h
  obtain ⟨d, ed, h⟩ := of_bind h
  have := of_decide_eq_true (Result.ok_injective ((names_eq r sh d).symm.trans h))
  exact ⟨d, ed, Prod.ext this.1 this.2⟩
theorem filed_cases {nb z} (h : moulin_helped.deposit.Ready.filed (X := X.ext) r nb sh old = ok z) :
    z = (.Err .Task, r) ∨ moulin_helped.deposit.Ready.serves (X := X.ext) r sh = ok true := by
  unfold moulin_helped.deposit.Ready.filed at h
  obtain ⟨b, -, h⟩ := of_bind h
  obtain ⟨c, ec, h⟩ := of_bind h
  cases c
  · simp only [req_false, try_err, try_back, bind_tc_ok] at h; exact .inl (Result.ok_injective h).symm
  · split at ec
    · cases Result.ok_injective ec
    · exact .inr ec
theorem filed_long_cases {nb z} (h : moulin_helped.long_file.Ready.filed_long (X := X.ext) r nb sh old = ok z) :
    z = (.Err .Task, r) ∨ moulin_helped.deposit.Ready.serves (X := X.ext) r sh = ok true := by
  unfold moulin_helped.long_file.Ready.filed_long at h
  obtain ⟨i, -, h⟩ := of_bind h
  generalize decide (_ > i) = b at h
  cases b <;> simp only [req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  · exact .inl (Result.ok_injective h).symm
  obtain ⟨c, ec, h⟩ := of_bind h
  cases c
  · simp only [req_false, try_err, try_back, bind_tc_ok] at h; exact .inl (Result.ok_injective h).symm
  · exact .inr ec
theorem own_cases {z} (h : moulin_helped.deposit.Ready.sign_own_file (X := X.ext) r y x old = ok z) : z = (.Err .Task, r) ∨ ∃ u,
    moulin_helped.deposit.Ready.asked (X := X.ext) r y x.public old moulin_helped.deposit.SHORT = ok (.Ok u) ∧
      moulin_helped.deposit.Ready.filed (X := X.ext) r u.deref x.public old = ok z := by
  unfold moulin_helped.deposit.Ready.sign_own_file at h
  obtain ⟨b, -, h⟩ := of_bind h
  obtain ⟨⟨ch, x', c⟩, e, h⟩ := of_bind h
  obtain ⟨rfl, rfl⟩ : ch = r.batch.ch ∧ x' = x := by
    split at e
    · obtain ⟨_, -, e⟩ := of_bind e; cases Result.ok_injective e; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  cases c <;> simp only [Std.uncurry_apply_pair, req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  · exact .inl (Result.ok_injective h).symm
  iterate 3 obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨c, -, h⟩ := of_bind h
  cases c <;> simp only [req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  · exact .inl (Result.ok_injective h).symm
  obtain ⟨u, eu, h⟩ := of_bind h
  obtain rfl | ⟨u, rfl, -⟩ := asked_cases eu <;> simp only [try_ok, try_err, try_back, bind_tc_ok] at h
  exacts [.inl (Result.ok_injective h).symm, .inr ⟨u, eu, h⟩]
theorem own_named {z r'} (h : moulin_helped.deposit.Ready.sign_own_file (X := X.ext) r y x old = ok (z, r')) : r'.named = r.named := by
  obtain e | ⟨_, -, e⟩ := own_cases h
  exacts [by cases e; rfl, filed_named e]
theorem own_long_cases {z} (h : moulin_helped.long_file.Ready.own_long (X := X.ext) r y x old = ok z) : z = (.Err .Task, r) ∨ (∃ u,
    moulin_helped.deposit.Ready.asked (X := X.ext) r y x.public old moulin_helped.deposit.LONG = ok (.Ok u)) ∧
      moulin_helped.deposit.Ready.serves (X := X.ext) r x.public = ok true := by
  unfold moulin_helped.long_file.Ready.own_long at h
  obtain ⟨b, -, h⟩ := of_bind h
  obtain ⟨⟨ch, x', c⟩, e, h⟩ := of_bind h
  obtain ⟨rfl, rfl⟩ : ch = r.batch.ch ∧ x' = x := by
    split at e
    · obtain ⟨_, -, e⟩ := of_bind e; cases Result.ok_injective e; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  cases c <;> simp only [Std.uncurry_apply_pair, req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  · exact .inl (Result.ok_injective h).symm
  iterate 3 obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨c, -, h⟩ := of_bind h
  cases c <;> simp only [req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at h
  · exact .inl (Result.ok_injective h).symm
  obtain ⟨u, eu, h⟩ := of_bind h
  obtain rfl | ⟨u, rfl, -⟩ := asked_cases eu <;> simp only [try_ok, try_err, try_back, bind_tc_ok] at h
  · exact .inl (Result.ok_injective h).symm
  obtain ⟨w, ew, h⟩ := of_bind h
  obtain rfl | e := filed_long_cases ew
  · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok] at h; exact .inl (Result.ok_injective h).symm
  · exact .inr ⟨⟨u, eu⟩, e⟩
/-- A request that passes asked and a share that passes serves fit the batch. -/
theorem fits_of (mx : Usize.max = 2 ^ 64 - 1) {share : committee.Share} {c k u} (ly : y.val.length < 2 ^ 60)
    (wide : r.batch.ch.group.f.val + 1 < r.batch.ch.group.old.val.length) (own : committee.Committee.hash (X := X.ext) share.public.committee = ok c)
    (n : (bytes r.named.1.val, bytes r.named.2.val) = (bytes c.val, bytes share.public.name.val))
    (a : moulin_helped.deposit.Ready.asked (X := X.ext) r y x.public old k = ok (.Ok u)) (s : moulin_helped.deposit.Ready.serves (X := X.ext) r x.public = ok true) :
    Suited X r share x y old (byte k) := by
  obtain ⟨ek, d, ed, e⟩ := serves_names s wide
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (e.trans n)
  obtain e | ⟨_, -, nb, q, ln, eq, ey⟩ := asked_cases a
  · cases e
  unfold moulin_helped.deposit.Ready.file_request at eq
  obtain ⟨v, ev, eq⟩ := of_bind eq
  obtain ⟨m, em, eq⟩ := of_bind eq
  obtain ⟨_, em', lm⟩ := spec_imp_exists (message_spec (X := X) v.deref)
  cases Result.ok_injective (em'.symm.trans em)
  simp only [Std.lift, bind_tc_ok] at eq
  obtain ⟨_, eq', hq⟩ := spec_imp_exists (request_raw mx r.batch nb m.deref (by rw [deref_val, ← bytes_length, lm]; simp) (by omega) (kind_bytes k))
  cases Result.ok_injective (eq'.symm.trans eq)
  refine ⟨ek.1, ek.2, Std.Array.ext _ _ (bytes_inj.1 e₂), by rw [ed, own, Std.Array.ext _ _ (bytes_inj.1 e₁)], bytes nb.val, v, m, ev, em, ?_⟩
  rw [← ey, hq, counted_nats, deref_val, fileRequest, bytes_length]
end Refine.MoulinHelpedSealed.ChosenMoves
