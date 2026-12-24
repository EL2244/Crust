import Sylvanite.Proof.Impl.Tokens.Issuer
import Sylvanite.Proof.Impl.Tokens.Spent
import Sylvanite.Gen.Tokens.Origin
/-! The functions of origin.rs. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok

/-- The time at which a challenge stops being accepted, read from the challenge. -/
def Challenge.end (c : Challenge) : ℕ := if c.context = [] then 2 ^ 64 - 1 else beVal (c.context.take 8)

theorem Origin.end_challengeAt (o : Origin) (now back : ℕ) : (o.challengeAt now back).end = o.endAt now back := by
  have : o.endAt now back < 256 ^ 8 := by unfold Origin.endAt; split <;> omega
  unfold Challenge.end Origin.challengeAt
  by_cases h : o.period = 0
  · simp [h, Origin.endAt]
  · have ne : be 8 (o.endAt now back) ≠ [] := by rw [← List.length_pos_iff]; simp
    simp [h, ne, beVal_be _ _ this]

theorem Origin.WF.challengeAt {o : Origin} (h : o.WF) (now back : ℕ) : (o.challengeAt now back).WF := by
  obtain ⟨a, b, c, -, d⟩ := h.names
  refine ⟨a, b, c, ?_, d⟩
  unfold Origin.challengeAt
  by_cases p : o.period = 0 <;> simp [p, h.tag]

end Sylvanite.Tok
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
variable {𝒪 : Bytes → Block} [Hashing 𝒪]

theorem length_keyed (key m : Bytes) : (keyed key m).length = num(digestBytes) := by
  simp [keyed, Hash.bytes, Fips202.bytesOfLane]

theorem mac_keyed (key : Array U8 32#usize) (m : Slice U8) :
    mac.mac key m ⦃ r => bytesV r.val = keyed (bytesV key.val) (bytesV m.val) ⦄ := by
  unfold mac.mac
  step with Hashing.new_spec as ⟨h, hh⟩
  step with Hashing.absorb_word_spec _ _ _ hh as ⟨h1, hh1⟩
  step as ⟨s, hs⟩
  step with Hashing.absorb_spec _ _ _ hh1 as ⟨h2, hh2⟩
  step with Hashing.absorb_spec _ _ _ hh2 as ⟨h3, hh3⟩
  step with Hashing.finish_spec _ _ hh3 as ⟨r, hr⟩
  step as ⟨o, back, ho, hb⟩
  have l : o.length = num(digestBytes) := by simp [Slice.length, ho]
  step with Hashing.squeeze_spec _ _ _ o hr (by omega) as ⟨r1, o1, _, ho1⟩
  rw [l, hs, Array.val_to_slice] at ho1
  have ho1 : bytesV o1.val = keyed (bytesV key.val) (bytesV m.val) := ho1
  have : o1.val.length = num(digestBytes) := by rw [← bytesV_len, ho1, length_keyed]
  rw [hb, Array.from_slice_val _ _ this, ho1]

@[step] theorem challenge_spec (o : origin.Origin) (x) : origin.challenge o x ⦃ c =>
    challengeV c = ⟨(originV o).kind.value, (originV o).issuer, bytesV x.val, (originV o).info⟩ ⦄ := by
  unfold origin.challenge
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  simp [challengeV, originV, kindV, ← hv, ← hw]

omit [Hashing 𝒪] in
@[step] theorem each_extensions_spec (l : Slice (alloc.vec.Vec U8)) :
    origin.each_extensions l ⦃ b => b = true ↔ ∀ x ∈ listV l.val, IsExtensions x ⦄ := by
  unfold origin.each_extensions origin.each_extensions_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => l.length - p.2.val)
    (fun p => p.2.val ≤ l.length ∧ (p.1 = true ↔ ∀ e ∈ l.val.take p.2.val, IsExtensions (bytesV e.val)))
  · rintro ⟨f, i⟩ ⟨a1, a2⟩
    unfold origin.each_extensions_loop.body
    dsimp only at a1 a2 ⊢
    split
    · split
      · have hi : i.val < l.val.length := by scalar_tac
        step as ⟨x, hl⟩
        step as ⟨o, ho⟩
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi, ← hl]
        simp only [List.mem_append, List.mem_singleton, deref_val] at ho ⊢
        grind
      · simp only [WP.spec_ok]
        rw [List.take_of_length_le (by scalar_tac)] at a2
        simp_all [listV]
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      exact absurd (a2.2 fun e he => h _ (List.mem_map_of_mem (List.mem_of_mem_take he))) ‹_›
  · simp

/-- Total on all inputs. -/
theorem origin_ok_spec (o : origin.Origin) : origin.origin_ok o ⦃ b => b = true ↔ (originV o).WF ⦄ := by
  unfold origin.origin_ok
  step as ⟨c, hc⟩
  step as ⟨b, hb⟩
  rw [hc] at hb
  split
  · step as ⟨b1, h1⟩
    rw [deref_val] at h1
    split
    · step as ⟨b2, h2⟩
      rw [deref_val] at h2
      split
      · step as ⟨b3, h3⟩
        rw [deref_val] at h3
        exact ⟨fun h => ⟨hb.1 ‹_›, h1.1 ‹_›, h2.1 ‹_›, by simpa [h3, originV] using h, length_keyed _⟩, fun h => by simpa [h3, originV] using h.once⟩
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; exact fun h => absurd (h2.2 h.keys) ‹_›
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; exact fun h => absurd (h1.2 h.exts) ‹_›
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; exact fun h => absurd (hb.2 h.names) ‹_›

@[step] theorem context_spec (k) (t : U64) : origin.context k t ⦃ c =>
    bytesV c.val = be 8 t.val ++ (keyed (bytesV k.val) (2 :: be 8 t.val)).take 24 ⦄ := by
  unfold origin.context
  step as ⟨time, ht, _⟩
  have hl : time.val.length = 8 := by simpa [bytesV] using congrArg List.length ht
  step as ⟨s, hs⟩
  step with join_spec s time.deref (by simp [hs, hl]; scalar_tac) as ⟨v, hv⟩
  step with mac_keyed as ⟨tag, htag⟩
  step as ⟨s4, h4, h5⟩
  step with join_spec time.deref s4 (by simp [hl]; scalar_tac) as ⟨r, hr⟩
  simp only [deref_val] at *
  have e1 : bytesV time.val = be 8 t.val := by simpa [bytesV] using ht
  have e2 : bytesV v.val = 2 :: be 8 t.val := by rw [hv, hs, ← e1]; rfl
  rw [hr, h4, ← e2, ← htag, ← e1]
  simp [bytesV, List.slice]

@[step] theorem challenge_at_spec (o : origin.Origin) (now back : U64) : origin.challenge_at o now back ⦃ c t =>
    challengeV c = (originV o).challengeAt now.val back.val ∧ t.val = (originV o).endAt now.val back.val ⦄ := by
  unfold origin.challenge_at
  split
  · have : (originV o).period = 0 := by simp [originV, *]
    step as ⟨c, hc⟩
    simp [hc, Origin.challengeAt, Origin.endAt, this, bytesV, U64.rMax]
  · have p : (originV o).period ≠ 0 := by simp only [originV]; scalar_tac
    have p' : 0 < o.period.val := by scalar_tac
    step as ⟨i, hi⟩
    step with lift_sat_sub as ⟨i1, h1⟩
    step with lift_sat_add as ⟨i2, h2⟩
    step as ⟨x, hx⟩
    have : (match x with | none => Result.ok core.num.U64.MAX | some t => Result.ok t) ⦃ t =>
        t.val = (originV o).endAt now.val back.val ⦄ := by
      rw [Origin.endAt, if_neg p]
      simp only [originV, ← hi, ← h1]
      have m : U64.max = 2 ^ 64 - 1 := U64.max_eq
      have q : ∀ a, a ≤ a * o.period.val := fun a => Nat.le_mul_of_pos_right a p'
      have := q (i1.val + 2)
      have := q i2.val
      have e : i2.val = i1.val + 2 ∨ (i2.val = 2 ^ 64 - 1 ∧ 2 ^ 64 - 1 ≤ i1.val + 2) := by
        have : i2.val = min (i1.val + 2) (2 ^ 64 - 1) := by rw [h2, m]
        generalize 2 ^ 64 - 1 = z at this ⊢
        omega
      have : i2.val * o.period.val ≤ (i1.val + 2) * o.period.val := Nat.mul_le_mul_right _ (by omega)
      rcases x with _ | t <;> simp only [WP.spec_ok] at hx ⊢
      · have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [U64.rMax]
        omega
      · rcases e with e | e
        · rw [← e]; omega
        · omega
    step as ⟨t, ht⟩
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    refine ⟨?_, ht⟩
    rw [hc, hv, ht, Origin.challengeAt, if_neg p]; rfl

@[step] theorem live_spec (o : origin.Origin) (i : Usize) (now : U64) (hi : i.val < o.keys.val.length) :
    origin.live o i now ⦃ b => b = true ↔ (entryV o.keys.val[i.val]).kind = (originV o).kind.value ∧
      (entryV o.keys.val[i.val]).ValidAt now.val ⦄ := by
  unfold origin.live
  step as ⟨e, he⟩
  rw [← he]
  split
  · step as ⟨b, hb⟩; simp_all [entryV, originV, kindV]
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => absurd (UScalar.eq_of_val_eq h.1) ‹_›

@[step] theorem named_spec (o : origin.Origin) (i : Usize) (id) (now : U64) (hi : i.val < o.keys.val.length)
    (h : Short o.keys.val) : origin.named o i id now ⦃ b =>
      b = true ↔ (originV o).Names (entryV o.keys.val[i.val]) (bytesV id.val) now.val ⦄ := by
  unfold origin.named
  step as ⟨b, hb⟩
  split
  · step as ⟨e, he⟩
    have := h e (he ▸ List.getElem_mem hi)
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step as ⟨s1, hs1⟩
    step with eq_iff as ⟨r, hr⟩
    simp_all [Origin.Names]
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => absurd (hb.2 ⟨h.1, h.2.1⟩) ‹_›

theorem first_named_spec (o : origin.Origin) (id) (now : U64) (h : Short o.keys.val) :
    origin.first_named o id now ⦃ i =>
      (∀ h : i.val < o.keys.val.length, (originV o).Names (entryV o.keys.val[i.val]) (bytesV id.val) now.val) ∧
      ∀ e ∈ o.keys.val.take i.val, ¬ (originV o).Names (entryV e) (bytesV id.val) now.val ⦄ := by
  unfold origin.first_named origin.first_named_loop
  apply loop.spec_decr_nat (fun (i : Usize) => o.keys.length - i.val)
    (fun i => ∀ e ∈ o.keys.val.take i.val, ¬ (originV o).Names (entryV e) (bytesV id.val) now.val)
  · intro i a
    unfold origin.first_named_loop.body
    dsimp only
    split
    · have hi : i.val < o.keys.val.length := by scalar_tac
      step as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok]; exact ⟨fun _ => hb.1 ‹_›, a⟩
      · step as ⟨i2, hi2⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi]
        simp only [List.mem_append, List.mem_singleton]
        grind
    · simp only [WP.spec_ok]; exact ⟨fun h => by scalar_tac, a⟩
  · simp

theorem first_live_spec (o : origin.Origin) (now : U64) :
    origin.first_live o now ⦃ i => (∀ h : i.val < o.keys.val.length,
      (entryV o.keys.val[i.val]).kind = (originV o).kind.value ∧ (entryV o.keys.val[i.val]).ValidAt now.val) ∧
      ∀ e ∈ o.keys.val.take i.val, ¬ ((entryV e).kind = (originV o).kind.value ∧ (entryV e).ValidAt now.val) ⦄ := by
  unfold origin.first_live origin.first_live_loop
  apply loop.spec_decr_nat (fun (i : Usize) => o.keys.length - i.val)
    (fun i => ∀ e ∈ o.keys.val.take i.val, ¬ ((entryV e).kind = (originV o).kind.value ∧ (entryV e).ValidAt now.val))
  · intro i a
    unfold origin.first_live_loop.body
    dsimp only
    split
    · have hi : i.val < o.keys.val.length := by scalar_tac
      step as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok]; exact ⟨fun _ => hb.1 ‹_›, a⟩
      · step as ⟨i2, hi2⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi]
        simp only [List.mem_append, List.mem_singleton]
        grind
    · simp only [WP.spec_ok]; exact ⟨fun h => by scalar_tac, a⟩
  · simp

/-- The current challenge, a key of the type that is valid now, the time left and the first extensions. -/
theorem offer_spec (o : origin.Origin) (now : U64) : origin.offer o now ⦃ r => match r with
    | .Ok x => challengeV x.challenge = (originV o).challengeAt now.val 0 ∧
      (∃ e ∈ o.keys.val, (entryV e).kind = (originV o).kind.value ∧ (entryV e).ValidAt now.val ∧
        x.token_key = some e.key) ∧
      x.max_age.map (·.val) = (if o.period.val = 0 then none else some ((originV o).endAt now.val 0 - now.val)) ∧
      bytesV x.extensions.val = if o.kind.tagged then (originV o).exts.headD [] else []
    | .Err x => x = .NoKey ∧ ∀ e ∈ (originV o).keys, ¬ (e.kind = (originV o).kind.value ∧ e.ValidAt now.val) ⦄ := by
  unfold origin.offer
  step with first_live_spec as ⟨i, h1, h2⟩
  split
  · rw [List.take_of_length_le (by scalar_tac)] at h2
    simpa [originV, entriesV] using h2
  · have hi : i.val < o.keys.val.length := by scalar_tac
    step as ⟨c, t, hc, ht⟩
    have : (if o.period = 0#u64 then Result.ok none else do
        let i2 ← lift (core.num.U64.saturating_sub t now)
        Result.ok (some i2)) ⦃ a => a.map (·.val) =
        (if o.period.val = 0 then none else some ((originV o).endAt now.val 0 - now.val)) ⦄ := by
      split
      · simp [*]
      · step with lift_sat_sub as ⟨x, hx⟩
        rw [if_neg (by scalar_tac)]; simp [hx, ht]
    step as ⟨a, ha⟩
    have : (if o.kind.tagged = true then
        let i2 := o.extensions.len
        if i2 > 0#usize then do
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) o.extensions 0#usize
          alloc.vec.CloneVec.clone core.clone.CloneU8 v
        else Result.ok (alloc.vec.Vec.new U8) else Result.ok (alloc.vec.Vec.new U8)) ⦃ x =>
        bytesV x.val = if o.kind.tagged then (originV o).exts.headD [] else [] ⦄ := by
      split
      · dsimp only
        split
        · have : 0 < o.extensions.val.length := by scalar_tac
          step as ⟨v, hv⟩
          step as ⟨w, hw⟩
          obtain ⟨y, ys, e⟩ := List.exists_cons_of_length_pos this
          simp_all [originV, listV]
        · have : o.extensions.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
          simp [originV, listV, this, bytesV]
      · simp [bytesV]
    refine WP.spec_bind this fun x hx => ?_
    step as ⟨e, he⟩
    step as ⟨v, hv⟩
    exact ⟨hc, ⟨e, he ▸ List.getElem_mem hi, he ▸ (h1 hi).1, he ▸ (h1 hi).2, by rw [hv]⟩, ha, hx⟩

omit [Hashing 𝒪] in
theorem ct_eq_iff (a b : Slice U8) : bytes.ct_eq a b ⦃ r => r = true ↔ bytesV a.val = bytesV b.val ⦄ :=
  WP.spec_mono (ct_eq_spec a b) fun _ h => by simp [h]

theorem open_end_spec (o : origin.Origin) (d) (now : U64) (h : (originV o).WF) :
    origin.open_end o d now ⦃ r => match r with
      | some t => ∃ back ≤ 1, sha256 ((originV o).challengeAt now.val back).enc = bytesV d.val ∧
        t.val = (originV o).endAt now.val back
      | none => ∀ back ≤ 1, sha256 ((originV o).challengeAt now.val back).enc ≠ bytesV d.val ⦄ := by
  unfold origin.open_end
  step as ⟨c, t, hc, ht⟩
  have := hc ▸ h.challengeAt now.val (0#u64).val
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with ct_eq_iff as ⟨b, hb⟩
  simp only [hs, hs1, Array.val_to_slice, ha, hc] at hb
  split
  · exact (WP.spec_ok _).2 ⟨0, by omega, hb.1 ‹_›, ht⟩
  · step as ⟨c', t', hc', ht'⟩
    have := hc' ▸ h.challengeAt now.val (1#u64).val
    step as ⟨a', ha'⟩
    step as ⟨s', hs'⟩
    step as ⟨s1', hs1'⟩
    step with ct_eq_iff as ⟨b', hb'⟩
    simp only [hs', hs1', Array.val_to_slice, ha', hc'] at hb'
    split
    · exact (WP.spec_ok _).2 ⟨1, le_rfl, hb'.1 ‹_›, ht'⟩
    · refine (WP.spec_ok _).2 fun back hk e => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · exact absurd (hb.2 e) ‹_›
      · exact absurd (hb'.2 e) ‹_›

theorem origin_check_spec (o : origin.Origin) (c : auth.Credential) (now : U64) (h : (originV o).WF) :
    origin.check o c now ⦃ r => match r with
      | .Ok x => (originV o).Admits (tokenV c.token) (bytesV c.extensions.val) now.val x.key.val x.expires.val ∧
        x.info = c.extensions ∧ bytesV x.input.val = (tokenV c.token).input ∧ x.auth = c.token.auth ∧
        x.nonce = c.token.nonce
      | .Err _ => ∀ i t, ¬ (originV o).Admits (tokenV c.token) (bytesV c.extensions.val) now.val i t ⦄ := by
  unfold origin.check
  have sh : Short o.keys.val := short_of_ok h.keys
  split
  · refine (WP.spec_ok _).2 fun i t a => ?_
    have : c.token.kind = o.kind.value := UScalar.eq_of_val_eq a.1
    simp_all
  · have k : (tokenV c.token).kind = (originV o).kind.value := by simp only [tokenV, originV, kindV]; scalar_tac
    step with first_named_spec as ⟨i, h1, h2⟩
    split
    · refine (WP.spec_ok _).2 fun j t ⟨_, _, e, a, b, _⟩ => ?_
      rw [List.take_of_length_le (by scalar_tac)] at h2
      obtain ⟨e', he, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? a)
      exact h2 e' he b
    · have hi : i.val < o.keys.val.length := by scalar_tac
      step as ⟨b, hb⟩
      simp only [deref_val] at hb
      split
      · step with open_end_spec as ⟨r, hr⟩
        rcases r with _ | t
        · exact (WP.spec_ok _).2 fun j t ⟨_, _, e, _, _, back, a, b, _⟩ => hr back a b
        · obtain ⟨back, a1, a2, a3⟩ := hr
          dsimp only
          step as ⟨e, he⟩
          have adm (x : U64) (hx : x.val = min t.val e.not_after.val) : (originV o).Admits (tokenV c.token)
              (bytesV c.extensions.val) now.val i.val x.val :=
            ⟨k, hb.1 ‹_›, entryV e, by simp [originV, entriesV, hi, he], he ▸ h1 hi, back, a1, a2, a3 ▸ hx⟩
          have : origin.earlier t e.not_after ⦃ x => x.val = min t.val e.not_after.val ⦄ := by
            unfold origin.earlier; split <;> simp only [WP.spec_ok] <;> scalar_tac
          step with this as ⟨x, hx⟩
          step as ⟨v, hv⟩
          step as ⟨w, hw⟩
          exact ⟨adm _ hx, hv, hw⟩
      · exact (WP.spec_ok _).2 fun j t a => absurd (hb.2 a.2.1) ‹_›

end Sylvanite.Impl.Tok
