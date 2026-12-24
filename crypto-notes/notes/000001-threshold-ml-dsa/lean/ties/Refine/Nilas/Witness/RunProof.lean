import Refine.Nilas.Witness.RunSteps
import Refine.Nilas.Proof.All
import Nilas.Proof.Correct
import ShortLived.Proof.Ledger
/-! # The proof of the honest run: the model's honest run, carried to the crate call by call -/
noncomputable section
namespace Refine.Nilas.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

/-- A value for each of the parties 1 and 2. -/
def pick {α : Type} (a b : α) : ℕ → α | 1 => a | _ => b
theorem both {Q : ℕ → Prop} (h1 : Q 1) (h2 : Q 2) : ∀ i ∈ [1, 2], Q i := by simp [h1, h2]
theorem worst_le {B : ℕ} (h : 2402 ≤ B) : ShortLived.worst ≤ B * 2 ^ 32 := Nat.mul_le_mul_right (2 ^ 32) h
theorem new_shape {P : Nilas.Params} {f L S offers salt τ o S' ds salt' sum}
    (h : Nilas.Opening.new (IK := Bytes) P f L S offers salt τ = .ok (o, S', ds, salt', sum)) :
    o.S = S ∧ ds.length = offers.length := by
  unfold Nilas.Opening.new at h
  split_ifs at h
  cases h
  exact ⟨rfl, List.length_map _⟩
theorem reveal_shape {P : Nilas.Params} {f a k cms salt ctx M s salt' ds sum}
    (h : Nilas.KeyState.reveal (IK := Bytes) P f a k cms salt ctx M = .ok (s, salt', ds, sum)) : ds.length = cms.length := by
  unfold Nilas.KeyState.reveal at h
  split_ifs at h
  cases h
  exact List.length_map _

theorem passes {O : Oracles} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext} {grp : list.Group}
    {id : ℕ → certificate.Identity}
    (hX : Runs X O) (hE : ExpandsA O) (hg : GroupIs O grp P L 65) (hT : P.T = 2) (hn : 2 ≤ L.n) (hid : ∀ i, Signs O (id i))
    (nd : L.keys.Nodup) (key₁ : L.key 1 = some (bytes (id 1).public.val)) (key₂ : L.key 2 = some (bytes (id 2).public.val))
    (hcap : 0 < P.cap) (hB : 2402 ≤ P.B) (seed lasting fresh : ℕ → Std.Array U8 64#usize) (salt salt' rnd : Std.Array U8 32#usize)
    (ctx M : Slice U8) (hc : ctx.val.length ≤ 255) (hl : ctx.val.length + M.val.length + 2 ^ 14 ≤ Usize.max) :
    @Passes O X grp id seed lasting fresh salt salt' rnd ctx M := by
  obtain ⟨hOf, hOp, hCm, hFi, hVo, hRv, hAn, -, -, hCO, hCF, hCC, hCR, hCA, -, -, hCk, hVs, -⟩ :=
    (claim.2.2.2.2.2.2 O).2.2.2.2 65 P L
  obtain ⟨honestKey, -, honestSession, -⟩ := Nilas.correct_all
  have big := max_ge
  -- Offer
  obtain ⟨x₁, o₁, s₁, p₁, v₁, e₁, g₁, hx₁, b₁⟩ := offer_goes hX hg hOf 1#u8 (seed 1) (lasting 1) le_rfl (le_trans one_le_two hn)
  obtain ⟨x₂, o₂, s₂, p₂, v₂, e₂, g₂, hx₂, b₂⟩ := offer_goes hX hg hOf 2#u8 (seed 2) (lasting 2) one_le_two hn
  have rising : _root_.Nilas.Rising L [1, 2] := ⟨by simp, both ⟨le_rfl, by omega⟩ ⟨one_le_two, hn⟩⟩
  have fit : (terms plainTerms).Fit L := by rw [terms_plain]; exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨o, ds, sum, k, r₁, r₂, m1, m2, m3, m4, hS, hτ, -⟩ := honestKey Bytes P (ans O 65 P.b) (aOf O) L [1, 2] (fun _ => 0)
    (pick s₁ s₂) (pick p₁ p₂) (Rust.fixed 32 salt.val) (terms plainTerms) (pick v₁.1 v₂.1) (pick v₁.2 v₂.2) hT.symm rising fit
    (both g₁ g₂)
  obtain ⟨oS, dl⟩ := new_shape m1
  have low : ∀ (d : Dig) (v : Vec 6 Fq), ∀ i < 1536, field 23 ((List.ofFn d ++ bodyBytes v).drop 64) i < q := fun d v i hi => by
    rw [drop_append_ofFn, ← List.append_nil (bodyBytes v), body_field v [] i hi]; exact ZMod.val_lt _
  have len : ∀ (d : Dig) (v : Vec 6 Fq), (List.ofFn d ++ bodyBytes v).length = 64 + 4416 := fun d v => by
    rw [List.length_append, List.length_ofFn, body_length]
  obtain ⟨co, rq, e₃, ho, b₃⟩ := new_goes hX hg hCO (S := pairSet) (offers := two o₁ o₂) (salt := salt) (τ := plainTerms)
    (by rw [pairSet_val]; exact ⟨hT.symm, rising⟩) fit
    (by rw [pairSet_val, replies_two, b₁, b₂]; exact lengths_two (len ..) (len ..))
    (by rw [pairSet_val, replies_two, b₁, b₂]; exact firstBad_two (low _ _) (low _ _))
    (by rw [pairSet_val, replies_two, b₁, b₂, List.map_cons, List.map_cons, offerOf_bytes, offerOf_bytes]; exact m1)
  -- Open
  simp only [List.append_assoc] at b₃
  have t1 : termsOf (bytes rq.deref.val) = some (terms plainTerms, 17) := by rw [deref_val, b₃, termsOf_plain]
  have t2 : openOf P.T ((bytes rq.deref.val).drop 17) = some ([1, 2], ds, Rust.fixed 32 salt.val, sum) := by
    rw [deref_val, b₃, List.drop_left' (by rw [plain_bytes, List.length_replicate]), hT, openOf_request ds dl]
  have t3 : rq.deref.val.length + 256 ≤ Usize.max := by
    have := congrArg List.length b₃
    simp only [bytes_length, List.length_append, plain_bytes, List.length_replicate, joined_length, dl, List.length_ofFn,
      body_length, byteList, List.length_map, List.length_cons, List.length_nil] at this
    rw [deref_val]; omega
  obtain ⟨y₁, q₁, e₄, hy₁, b₄⟩ := open_goes hX hg hOp hx₁ t3 t1 t2 (m2 1 (by simp))
  obtain ⟨y₂, q₂, e₅, hy₂, b₅⟩ := open_goes hX hg hOp hx₂ t3 t1 t2 (m2 2 (by simp))
  -- Finish
  obtain ⟨ck, fq, e₆, hk, b₆⟩ := key_goes hX hg hCF hE (ops := two q₁ q₂) ho
    (by rw [oS, replies_two, b₄, b₅]; exact lengths_two List.length_ofFn List.length_ofFn)
    (by rw [replies_two, b₄, b₅, List.map_cons, List.map_cons, fix_ofFn, fix_ofFn]; exact m3)
  have t4 : openingsOf P.T (bytes fq.deref.val) = some ([1, 2].map (pick p₁ p₂)) := by
    rw [deref_val, b₆, hT]; exact openings_flat _
  obtain ⟨f₁, h₁, z₁⟩ := m4 1 (by simp)
  obtain ⟨f₂, h₂, z₂⟩ := m4 2 (by simp)
  obtain ⟨w₁, st₁, e₇, hw₁, b₇, p₇⟩ := finish_goes hX hg hFi hy₁ t4 f₁
  obtain ⟨w₂, st₂, e₈, hw₂, b₈, p₈⟩ := finish_goes hX hg hFi hy₂ t4 f₂
  -- Vouch, certificate and check
  obtain ⟨σ₁, i₁, vo₁⟩ := vouch_goes hX hg hVo (rnd := rnd) (hid 1) b₇ (by rw [p₇, h₁.1]; exact key₁)
  obtain ⟨σ₂, i₂, vo₂⟩ := vouch_goes hX hg hVo (rnd := rnd) (hid 2) b₈ (by rw [p₈, h₂.1]; exact key₂)
  obtain ⟨ce, i₃, bc⟩ := certificate_goes hX hg hCC rfl hk hS key₁ key₂ vo₁ vo₂
  rw [hτ, plain_bytes, ← deref_val ce] at bc
  obtain ⟨ky, i₄, ks, kp, kt⟩ := check_goes hX hCk hg.list nd (hg.2.2.2.2.2.2.2.2.2.1.symm.trans hT) hn (x := ce.deref) bc
    (PK.length_encode _) key₁ key₂ (by
      rw [Nilas.KeyState.vouchString, Nilas.Vouch.bytes, hS, hτ, terms_plain, hg.2.2.2.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.2.2.2.1.symm.trans hT]; rfl) vo₁ vo₂
  have takes : ∀ σ : Slice U8, O.verify 0 (bytes ky.pk.val) (Nilas.formatted (bytes ctx.val) (bytes M.val)) (bytes σ.val) =
      true → @certificate.Certified.verify X ky 0#u64 ctx M σ = ok true := fun σ c => by
    obtain ⟨b, e, h⟩ := spec_imp_exists (hVs X ky 0#u64 ctx M σ hX)
    rw [e, h.2 ⟨⟨(congrArg (·.notBefore) kt).le, Nat.zero_le _⟩, hc, c⟩]
  -- Commit
  obtain ⟨a₁, ha₁, -⟩ := _root_.id h₁.2.2.2
  obtain ⟨a₂, ha₂, -⟩ := _root_.id h₂.2.2.2
  obtain ⟨d₁, hd₁⟩ : ∃ d, d = nonceDraw O grp.row (bytes (fresh 1).val) (bytes w₁.share.secret.hedge.val) a₁.kid (r₂ 1).made :=
    ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d, d = nonceDraw O grp.row (bytes (fresh 2).val) (bytes w₂.share.secret.hedge.val) a₂.kid (r₂ 2).made :=
    ⟨_, rfl⟩
  obtain ⟨cm, se, ds', sum', ask, r₃, r₄, r₅, n1, n2, n3, n4, n5, -⟩ := honestSession Bytes P (ans O 65 P.b) (aOf O) k
    (pick s₁ s₂) (pick d₁.1 d₂.1) (pick d₁.2 d₂.2) (Rust.fixed 32 salt'.val) (bytes ctx.val) (bytes M.val) r₂
    (by rw [hS]; exact hT.symm) (by rw [hS]; simp) (by rwa [bytes_length])
    (by rw [hS]; exact both ⟨h₁, by omega, by omega, by omega⟩ ⟨h₂, by omega, by omega, by omega⟩)
  have dl' : ds'.length = 2 := by rw [reveal_shape n2, hS]; rfl
  obtain ⟨c₁, u₁, w₃, g₃, e₉, hw₃, ho₃, hg₃, hc₁, b₉⟩ := commit_goes hX hg hCm (fresh 1) hw₁ ha₁ hd₁ (n1 1 (by simp [hS]))
  obtain ⟨c₂, u₂, w₄, g₄, e₁₀, hw₄, ho₄, hg₄, hc₂, b₁₀⟩ := commit_goes hX hg hCm (fresh 2) hw₂ ha₂ hd₂ (n1 2 (by simp [hS]))
  -- Reveal
  have len' : ∀ (d : Dig) (v : Pad P.b), (List.ofFn d ++ padBytes v).length = 64 + 192 * P.b := fun d v => by
    rw [List.length_append, List.length_ofFn, pad_length]
  obtain ⟨cs, rv, e₁₁, hs, hkid, b₁₁⟩ := session_goes hX hg hCR (cms := two u₁ u₂) (salt := salt') hk hl
    (by rw [hS, replies_two, b₉, b₁₀]; exact lengths_two (len' ..) (len' ..))
    (by rw [replies_two, b₉, b₁₀, List.map_cons, List.map_cons, commitmentOf_bytes, commitmentOf_bytes, ← n2, hS]; rfl)
  have t5 : revealOf P.T P.b (bytes rv.deref.val) = some (Rust.fixed 32 salt'.val, ds', sum', bytes ctx.val, bytes M.val) := by
    rw [deref_val, b₁₁, hT, ← bytes_length ctx.val]; exact revealOf_request ds' dl' _ _ _ _ (by rwa [bytes_length])
  obtain ⟨bd₁, j₁, w₅, g₅, e₁₂, hw₅, ho₅, hg₅, hb₁, b₁₂⟩ := reveal_goes hX hg hRv hw₃ ho₃ hg₃ hc₁ t5 (n3 1 (by simp [hS]))
  obtain ⟨bd₂, j₂, w₆, g₆, e₁₃, hw₆, ho₆, hg₆, hb₂, b₁₃⟩ := reveal_goes hX hg hRv hw₄ ho₄ hg₄ hc₂ t5 (n3 2 (by simp [hS]))
  -- Answer
  obtain ⟨ca, aq, e₁₄, has, hkid', b₁₄⟩ := asked_goes hX hg hCA (ops := two j₁ j₂) hk hs hkid
    (by rw [hS, replies_two, b₁₂, b₁₃]; exact lengths_two List.length_ofFn List.length_ofFn)
    (by rw [replies_two, b₁₂, b₁₃, List.map_cons, List.map_cons, fix_ofFn, fix_ofFn, ← n4, hS]; rfl)
  have t6 : openingsOf P.T (bytes aq.deref.val) = some (k.S.map (pick d₁.2 d₂.2)) := by
    rw [deref_val, b₁₄, hT, hS]; exact openings_flat _
  have room : ∀ r : Nilas.Run Bytes P.b, r.count = 0 → r.ledger = 0 → ∀ ζ,
      r.ledger ζ + ShortLived.worst * (r.count - r.answered) + ShortLived.charge ask.c ζ ≤ P.B * 2 ^ 32 := fun r c0 l0 ζ => by
    have := (ShortLived.chargeBounds (O.h ask.ct) ζ).2
    rw [c0, l0, has.2.2.1, Nat.zero_sub, mul_zero, Pi.zero_apply, zero_add, zero_add]
    exact this.trans (worst_le hB)
  have k₁ := (n5 (1, 0) (by simp [hS, List.zipIdx])).1
  have k₂ := (n5 (2, 1) (by simp [hS, List.zipIdx])).1
  rw [if_pos (room _ z₁.2.1 z₁.2.2.2)] at k₁
  rw [if_pos (room _ z₂.2.1 z₂.2.2.2)] at k₂
  obtain ⟨l₁, w₇, e₁₅, b₁₅⟩ := answer_goes hX hg hAn hw₅ ho₅ hg₅ hb₁ t6 k₁
  obtain ⟨l₂, w₈, e₁₆, b₁₆⟩ := answer_goes hX hg hAn hw₆ ho₆ hg₆ hb₂ t6 k₂
  have same : st₁.bytes.val = st₂.bytes.val := by
    have := b₇.1.trans b₈.1.symm
    simp only [Nilas.formatted, List.cons.injEq, List.cons_append, true_and, List.append_cancel_left_eq] at this
    simpa using congrArg unbytes this
  exact ⟨_, e₁, _, e₂, _, e₃, _, e₄, _, e₅, _, e₆, _, e₇, _, e₈, _, i₁, _, i₂, _, i₃, _, i₄, _, _, e₉, _, _, e₁₀,
    _, e₁₁, _, _, e₁₂, _, _, e₁₃, _, e₁₄, _, _, e₁₅, _, _, e₁₆, b₁₅, b₁₆, same, ks,
    bytes_inj.1 (kp.trans hk.2.2.2.2.2.2.2.2.2.2.1.symm), hkid, hkid', takes, P, L, hg, hg.list, ⟨_, hx₁⟩, ⟨_, hy₁⟩, ⟨_, hw₁⟩,
    ⟨_, hw₃, _, ho₃, _, _, hg₃, hc₁⟩, ⟨_, hw₅, _, ho₅, _, _, hg₅, hb₁⟩, ⟨_, ho⟩, ⟨_, hk⟩, ⟨_, hs⟩, _, has⟩

/-- Two honest parties and an honest coordinator pass all calls of the crate from the list to both answers. -/
theorem honestRun : HonestRun := by
  refine ⟨fun O X id seed lasting fresh salt salt' rnd ctx M hX hE ⟨hid, k₁, k₂⟩ hc hl => ?_, ?_⟩
  · obtain ⟨r, e, h⟩ := spec_imp_exists ((claim.2.2.2.2.2.2 O).2.2.1.2.2 X pairList _ hX (fixed_arr 32#usize _))
    rw [show bytes pairList.val = pairBytes by rw [pairList, Slice.from_val, bytes_unbytes]] at h
    rcases r with grp | k
    · dsimp only at h
      rw [pair_facts.2.2] at h
      obtain ⟨-, ⟨m, hm, row, -⟩, hg⟩ := h
      obtain rfl : ShortLived.rows[0] = m := Option.some.inj hm
      refine ⟨grp, e, passes hX hE (hg (pure 0) (pure 0)) rfl le_rfl hid (two_keys 1951) (by rw [k₁]; rfl) (by rw [k₂]; rfl)
        ?_ ?_ seed lasting fresh salt salt' rnd ctx M hc hl⟩
      · exact lt_of_lt_of_eq (by decide : 0 < 4640) row.2.2.2.2.2.2.2.1.symm
      · exact le_of_le_of_eq (by decide : 2402 ≤ 227400) row.2.2.2.2.2.2.1.symm
    · exact absurd pair_facts.2.1 h.2
  · obtain ⟨O, hs, hH, hA, hE, -⟩ := realExists
    have big := max_ge
    obtain ⟨s, ls⟩ : ∃ s : Bytes, s.length = 3309 := ⟨.replicate 3309 0, List.length_replicate ..⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin 256 → Bytes, ∀ c, z c = .replicate 1952 c := ⟨_, fun _ => rfl⟩
    have fit (c) : bytes (vecOf (z c)).val = .replicate 1952 c :=
      (vecOf_bytes (by rw [hz, List.length_replicate]; omega)).trans (hz c)
    let O' : Oracles := { O with sign := fun _ _ _ _ => some s, verify := fun _ _ _ _ => true }
    refine ⟨O', calls O', fun i => ⟨.MlDsa65, vecOf (z (pick 0 1 i)), vecOf []⟩, calls_run O' ⟨hs.1, fun _ _ _ _ σ c => ?_⟩,
      hH, hA, hE, fun _ => ⟨rfl, fun _ _ => ⟨s, rfl, ls, rfl⟩⟩, fit 0, fit 1⟩
    rw [← Option.some.inj c, ls]; omega

end Refine.Nilas.Witness
