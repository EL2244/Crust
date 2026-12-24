import NistP.Small.Aeneas.Main
import NistP.Small.Aeneas.Small
/-! # The premises of `Answers` are met in turn, and the statements refuse wrong results -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} {K : Kit C} {L : Usize} {c : curve.Curve L}

/-- AsMut and AsRef of Vec return `self`, that is, deref_mut and deref, which Aeneas's library models. -/
def vecMut : core.convert.AsMut (alloc.vec.Vec U64) (Slice U64) := ⟨fun v => .ok (alloc.vec.Vec.deref_mut v)⟩
def vecRef : core.convert.AsRef (alloc.vec.Vec U64) (Slice U64) := ⟨fun v => .ok (alloc.vec.Vec.deref v)⟩

/-- STATUS: a Vec lends its words, and so does a boxed slice, in the models of Aeneas's library. -/
theorem lends_vec (v : alloc.vec.Vec U64) (s : Slice U64) : Lends vecMut vecRef v v.slice ∧ Lends (core.convert.AsMutBox (Slice U64)) ⟨.ok⟩ s s :=
  ⟨⟨_, rfl, fun s' _ => congrArg Result.ok (Slice.val_from s' _)⟩, _, rfl, fun _ _ => rfl⟩

/-- STATUS: storage that forgets what was written does not lend. -/
theorem forgets (s : Slice U64) (h : 0 < s.length) : ¬ Lends (T := Slice U64) ⟨fun s => .ok (s, fun _ => s)⟩ ⟨.ok⟩ s s := by
  rintro ⟨b, e, r⟩
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Result.ok_injective e)
  have a (x : U64) := Result.ok_injective (r (.from (.replicate s.length x) (by simp)) (by simp [Slice.length]))
  have := congrArg Slice.val ((a 0#u64).symm.trans (a 1#u64))
  simp only [Slice.from_val, List.replicate_inj, true_and] at this
  rcases this with z | z
  · omega
  · exact absurd z (by decide)

/-- STATUS: ⦃ ⦄ refuses a panic and a call that does not return. -/
theorem total {α} (p : α → Prop) (e) : ¬ ((Result.fail e : Result α) ⦃ x => p x ⦄) ∧ ¬ ((Result.div : Result α) ⦃ x => p x ⦄) :=
  ⟨fun h => let ⟨_, a, _⟩ := spec_imp_exists h; fail_not_ok a, fun h => let ⟨_, a, _⟩ := spec_imp_exists h; div_not_ok a⟩

theorem made_some {cpu} (h : Makes K L cpu) : ∃ c : curve.Curve L, Made K c := by
  obtain ⟨w, -, -⟩ := spec_imp_exists work_new
  obtain ⟨⟨r, _⟩, -, q⟩ := spec_imp_exists (h (.from (.replicate 40887 0#u64) (by simp only [List.length_replicate]; scalar_tac)) w)
  cases r
  · exact ⟨_, q.2⟩
  · simp only [Slice.length, Slice.from_val, List.length_replicate, lt_self_iff_false] at q

theorem shown_inj {a b : Bytes} (h : shown a = shown b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UInt8.toNat_inj.1 (List.singleton_injective e)) h

theorem halves (s : L.val = C.bytes) {x : Std.Array (Std.Array U8 L) 2#usize} {u v} (hu : u < C.p) (hv : v < C.p)
    (h : shown (half x 0 ++ half x 1) = shown (beBytes C.bytes u ++ beBytes C.bytes v)) : beNat (half x 0) = u ∧ beNat (half x 1) = v := by
  obtain ⟨a, b, e⟩ : ∃ a b, x.val = [a, b] := List.length_eq_two.1 x.property
  obtain ⟨p, q⟩ := List.append_inj (shown_inj h) (by simp [half, e, bl, s])
  rw [p, q]; exact ⟨beNat_beBytes (hu.trans C.p_lt_bytes), beNat_beBytes (hv.trans C.p_lt_bytes)⟩

theorem names (m : Made K c) (a : Answers K c) (w) (d : system.Secret L) (hd : InRange C (bl d.val)) :
    ∃ Q w', curve.Curve.public_key c w d = .ok (.Ok Q, w') ∧ Names C (half Q 0) (half Q 1) ((beNat (bl d.val) : C.S) • C.G) := by
  obtain ⟨⟨r, w'⟩, e, q⟩ := spec_imp_exists (a.public_key w d)
  rw [Answer, if_pos hd] at q
  obtain ⟨u, v, P, q⟩ := q
  cases r
  · obtain ⟨x, y⟩ := halves m.size u.val_lt v.val_lt (List.cons.inj q).2
    exact ⟨_, _, e, by rw [x]; exact u.val_lt, by rw [y]; exact v.val_lt, by simpa [x, y] using P⟩
  · simp [pairOut, refusal] at q

/-- STATUS: on a curve that was made, the public key of d is accepted as a key in a Vec, and what sign returns under d passes verify and verify_prepared. -/
theorem signed_passes (m : Made K c) (a : Answers K c) (d k : system.Secret L) (hd : InRange C (bl d.val)) (h w₀ w₁ w₂ w₃ w₄) (v : alloc.vec.Vec U64) (hv : 28199 ≤ v.slice.length) :
    ∃ Q key w w', curve.Curve.public_key c w₀ d = .ok (.Ok Q, w) ∧ curve.Curve.prepare_key vecMut c w₁ v Q = .ok (.Ok key, w') ∧
      ∀ rs w, curve.Curve.sign c w₂ d k h = .ok (.Ok rs, w) →
        (curve.Curve.verify c w₃ Q h rs ⦃ y => y.1 = .Ok () ⦄) ∧ (curve.Curve.verify_prepared vecRef c w₄ key h rs ⦃ y => y.1 = .Ok () ⦄) := by
  obtain ⟨Q, w, e, N⟩ := names m a w₀ d hd
  obtain ⟨⟨r, w'⟩, e', q⟩ := spec_imp_exists (a.prepare_key _ vecMut vecRef w₁ v _ Q (lends_vec v v.slice).1)
  cases r; swap
  · exact absurd q (not_or.2 ⟨by omega, not_not.2 ⟨_, N⟩⟩)
  refine ⟨Q, _, w, w', e, e', fun rs w s => ?_⟩
  have t := a.sign w₂ d k h
  rw [s, spec_ok, Answer] at t
  split at t; swap
  · simp [pairOut, refusal] at t
  obtain ⟨x, y, hx, hy, S, t⟩ := t
  obtain ⟨ex, ey⟩ := halves m.size (hx.trans C.n_lt_p) (hy.trans C.n_lt_p) (List.cons.inj t).2
  have V : ∃ P, Names C (half Q 0) (half Q 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1) := ⟨_, N, by
    simp only [Valid, InRange, ex, ey]
    exact ⟨⟨(Curve.natCast_S_ne_zero_iff hx).1 S.2.2.1, hx⟩, ⟨(Curve.natCast_S_ne_zero_iff hy).1 S.2.2.2, hy⟩, S.valid⟩⟩
  refine ⟨spec_mono (a.verify w₃ Q h rs) ?_, spec_mono (a.verify_prepared _ vecRef w₄ _ _ _ 1 h rs (.inl ⟨rfl, q.2⟩)) ?_⟩ <;>
    rintro ⟨_ | _, _⟩ z <;> first | rfl | simp [Answer, status, V] at z

/-- STATUS: two parties reach the same secret, one by ecdh and one by a peer kept in a Vec, whatever their seeds. -/
theorem agreed (m : Made K c) (a : Answers K c) (d d' : system.Secret L) (hd : InRange C (bl d.val)) (hd' : InRange C (bl d'.val)) (s s' o o' w₀ w₁ w₂ w₃ w₄)
    (v : alloc.vec.Vec U64) (hv : 10379 ≤ v.slice.length) :
    ∃ Q Q' peer w w' w'' y y', curve.Curve.public_key c w₀ d = .ok (.Ok Q, w) ∧ curve.Curve.public_key c w₁ d' = .ok (.Ok Q', w') ∧
      curve.Curve.prepare_peer vecMut c w₂ v Q s = .ok (.Ok peer, w'') ∧ curve.Curve.ecdh c w₃ o d Q' s' = .ok y ∧
      curve.Curve.ecdh_prepared vecRef vecMut c w₄ o' d' peer = .ok y' ∧ y.1 = .Ok () ∧ y'.1 = .Ok () ∧ bl y.2.2.val = bl y'.2.2.val := by
  obtain ⟨Q, w, e, N⟩ := names m a w₀ d hd
  obtain ⟨Q', w', e', N'⟩ := names m a w₁ d' hd'
  obtain ⟨⟨r, w''⟩, p, q⟩ := spec_imp_exists (a.prepare_peer _ vecMut vecRef w₂ v _ Q s (lends_vec v v.slice).1)
  cases r; swap
  · exact absurd q (not_or.2 ⟨by omega, not_not.2 ⟨_, N⟩⟩)
  obtain ⟨y, f, A⟩ := spec_imp_exists (a.ecdh w₃ o d Q' s')
  obtain ⟨y', f', A'⟩ := spec_imp_exists (a.ecdh_prepared _ vecRef vecMut w₄ o' d' _ _ _ _ 1 (.inl ⟨rfl, by simp [bl], q.2⟩))
  simp only [Answer] at A A'
  rw [if_pos ⟨hd, by simp, _, N'⟩] at A
  rw [if_pos ⟨hd', by simp, _, N⟩] at A'
  obtain ⟨P, u, n, z, A⟩ := A
  obtain ⟨P', u', n', z', A'⟩ := A'
  obtain rfl := n.2.2.point_eq N'.2.2
  obtain rfl := n'.2.2.point_eq N.2.2
  obtain rfl := z.unique ((Curve.ecdh_agree ..).1 z')
  have ok {r : Res Unit} (h : status r = [0]) : r = .Ok () := by cases r <;> first | rfl | simp [status] at h
  exact ⟨Q, Q', _, w, w', w'', y, y', e, e', p, f, f', ok (List.cons.inj A).1, ok (List.cons.inj A').1, shown_inj ((List.cons.inj A).2.trans (List.cons.inj A').2.symm)⟩

/-- STATUS: verify refuses r = 0, and public_key refuses d = 0: a function that accepts these does not meet `Answers`. -/
theorem refuses (a : Answers K c) (w Q h) (rs : curve.Signature L) (z : beNat (half rs 0) = 0) (d : system.Secret L) (zd : beNat (bl d.val) = 0) :
    (curve.Curve.verify c w Q h rs ⦃ y => y.1 = .Err () ⦄) ∧ (curve.Curve.public_key c w d ⦃ y => y.1 = .Err () ⦄) := by
  refine ⟨spec_mono (a.verify w Q h rs) ?_, spec_mono (a.public_key w d) ?_⟩ <;> rintro ⟨_ | _, _⟩ q <;>
    first | rfl | simp [Answer, status, Valid, InRange, z, zd, pairOut, refusal] at q

/-- STATUS: `Answer` leaves no choice: a function that gives another status or output on one input does not meet it. -/
theorem _root_.NistP.Small.Answer.unique {d k h x y r s ok a out out'} (p : Answer C d k h x y r s ok a out) (q : Answer C d k h x y r s ok a out') : out = out' := by
  unfold Answer at p q
  split at p <;> simp only at p q
  · split at p <;> rename_i c <;> simp only [c, if_true, if_false] at q
    · obtain ⟨_, _, a, rfl⟩ := p; obtain ⟨_, _, b, rfl⟩ := q; rw [(a.unique b).1, (a.unique b).2]
    · rw [p, q]
  · split at p <;> rename_i c <;> simp only [c, if_true, if_false, and_self] at q
    · obtain ⟨a, b, ha, hb, S, rfl⟩ := p; obtain ⟨a', b', ha', hb', S', rfl⟩ := q
      have inj {u v : ℕ} (hu : u < C.n) (hv : v < C.n) (e : (u : C.S) = v) : u = v := by rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at e
      have e : (a : C.S) = a' := by
        obtain ⟨_, _, i, j⟩ := S.1; obtain ⟨_, _, i', j'⟩ := S'.1; rw [← j, ← j', (i.unique i').1]
      rw [inj ha ha' e, inj hb hb' (by rw [S.2.1, S'.2.1, e])]
    · rw [p, q]
  · rw [p, q]
  · rw [p, q]
  · split at p <;> rename_i c
    · rw [if_pos c] at q
      obtain ⟨_, _, n, z, rfl⟩ := p; obtain ⟨_, _, n', z', rfl⟩ := q
      obtain rfl := n.2.2.point_eq n'.2.2
      rw [z.unique z']
    · rw [if_neg c] at q; rw [p, q]

/-- STATUS: where a build works, both curves exist that were made and answer. -/
theorem Works.some {cpu} (h : Works cpu) : (∃ c : curve.Curve 48#usize, Made (at384 cpu) c ∧ Answers (at384 cpu) c) ∧ ∃ c : curve.Curve 66#usize, Made (at521 cpu) c ∧ Answers (at521 cpu) c :=
  ⟨(made_some h.1.1).imp fun c m => ⟨m, h.1.2 c m⟩, (made_some h.2.1).imp fun c m => ⟨m, h.2.2 c m⟩⟩

/-- STATUS: for the word 0 (Cpu::only(0) without the bits that it keeps) every build works, with no premise. -/
theorem works_zero : Works 0#u32 := unassisted (by simp)

/-- STATUS: new is with and the method 0; the numbers of the other methods; without routines no code is loaded, as in other.rs. -/
theorem methods : (∀ L words w cpu, curve.Curve.new L words w cpu = curve.Curve.with L words w cpu 0#usize) ∧
    [windows.method.SEVEN, windows.method.SEVEN_FIRST, windows.method.EIGHT, windows.method.SLOPE, windows.method.SIX, windows.method.PAIRED, windows.method.TRIPLED, windows.method.NINE, windows.method.SPLIT, windows.method.ROUNDS].map (·.val) = List.range' 1 10 ∧
    ∀ f : field.Field, f.set = 0#usize → f.bits.val ≤ 521 → field.Field.text f = other.text f.bits 0#usize := by
  refine ⟨fun _ _ _ _ => by unfold curve.Curve.new curve.METHOD; rfl, by simp only [global_simps]; rfl, fun f z b => ?_⟩
  obtain ⟨s, e, q⟩ := spec_imp_exists (show field.Field.text f ⦃ s => s.length = 0 ⦄ by
    unfold field.Field.text routines.AHEAD arch.assembly.text; rw [z]
    step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨j, hj⟩
    have : j.val = 0 := by
      have m : j ∈ a.val := hj ▸ List.getElem_mem _
      simp [ha] at m; simp [m]
    step as ⟨k, hk⟩
    simp [hk, this])
  rw [e, other.text]; congr 1
  exact Slice.ext _ _ (List.eq_nil_of_length_eq_zero q)

theorem text_of {f : field.Field} {w s} (hw : f.bits.val / 521 = w) (w2 : w < 2) (hs : f.set.val = s) (s15 : s < 15) :
    field.Field.text f ⦃ t => t.length = if choiceOf (w == 1) s / 256 ^ 2 % 256 != 0 then choiceOf (w == 1) s / 2 ^ 56 * 128 else 0 ⦄ := by
  have z := (by decide +kernel : ∀ s < 15, ∀ w < 2, let c := choiceOf (w == 1) s; (if c / 256 ^ 2 % 256 != 0 then c / 2 ^ 56 * 128 else 0) = 128 * (c / 2 ^ 56) ∧ c / 2 ^ 56 < 256) s s15 w w2
  unfold field.Field.text arch.assembly.text
  step as ⟨i, e⟩
  refine Param.ahead_spec hw w2 hs s15 i (e.trans hw) _ fun x ex => ?_
  rw [z.1, ← ex]
  have : x.val < 256 := ex ▸ z.2
  step as ⟨n, hn⟩
  simpa using hn

/-- STATUS: the crate asks for as many words of code as the dump lets a run load. -/
theorem text_length (cpu k) : field.Field.text (kit384 cpu k).f ⦃ t => t.length = (kit384 cpu k).D.ahead ⦄ ∧ field.Field.text (kit521 cpu k).f ⦃ t => t.length = (kit521 cpu k).D.ahead ⦄ :=
  ⟨by cases k <;> exact text_of (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (Param.set_val _ _) (Param.set_lt _ _),
    by cases k <;> exact text_of (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (Param.set_val _ _) (Param.set_lt _ _)⟩

end NistP.Small.Aeneas
