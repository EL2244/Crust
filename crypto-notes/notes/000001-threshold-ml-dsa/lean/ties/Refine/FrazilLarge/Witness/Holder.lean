import Refine.FrazilLarge.Witness.Keys
import Refine.FrazilLarge.Proof.Party
import Refine.FrazilLarge.Proof.Party.Base
/-! # A holder that takes a commitment and answers a List once -/
noncomputable section
namespace Refine.FrazilLarge.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open frazil_large.items (Order Seat Made Nonces Kits)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open Refine.Frazil (nameBytes)
open Holder LargeEngine.Proof
set_option maxRecDepth 100000
variable [W : Fact Words64] {p : Profile}

/-- A batch with one attempt and its coin, and a batch with one kit. -/
def oneAttempt (a : Attempt) (κ : zeroize.Zeroizing seed_engine.k.K) : Held :=
  ⟨same 0#u8, filled 1 (some a) (by omega), filled 1 (some κ) (by omega), .new _⟩
def oneKit (k : Kit) : Held := ⟨same 1#u8, .new _, .new _, filled 1 (some k) (by omega)⟩
theorem attempt_met (h : Listed p) : ∃ (made : Made) (a κ : _), made.digest = same 0#u8 ∧ FitHeld p (oneAttempt a κ) ∧ a.w.val = [] ∧
    bytes a.load.val = zeros 64 ∧ ∀ m, Holding m made { m with store := m.store ++ [oneAttempt a κ] } := by
  let o : Order := ⟨false, 1#usize, false⟩
  have bo : Bounded o := by simp [Bounded, o]
  have s := h.seated.sizes
  have v := h.seated.values
  have r := h.seated.sets_room o
  have l := h.seated.sets_le bo
  have f := foldOf_cases p o
  have := h.seated.bundles_le
  have c : o.count.val = 1 := rfl
  obtain ⟨x, hx⟩ := shaped_met heldSmall.toLaws (a := 8) (n := setsOf p o * 2816 / foldOf p o) (by omega)
    ((Nat.div_le_self ..).trans_lt (by omega))
  obtain ⟨u, hu⟩ := shaped_met heldSmall.toLaws (a := 8) (n := 64 * if foldOf p o = 1 then setsOf p o * valuesOf p else o.count.val) (by omega)
    (by split <;> omega)
  obtain ⟨μ, hμ⟩ := shaped_met heldQ.toLaws (a := 1) (n := o.count.val * bundles p) (by omega) (by rw [c]; omega)
  obtain ⟨w, hw⟩ := shaped_met heldBit.toLaws (a := 8) (n := o.count.val * (p.t.val + 1) * 32) (by omega) (by rw [c]; omega)
  have e := word_val (n := setsOf p o) (by omega)
  obtain ⟨⟨a, κ⟩, -, h1, h2, h3, h4⟩ := spec_imp_exists (((items_holds W.out).1 p p o h h.part bo (word (setsOf p o)) 0#usize e (by simp [o])).1
    ⟨word (foldOf p o), x, u, μ, w⟩ ⟨rfl, by simp [o]⟩ ⟨word_val (by omega), hx, hu, hμ, hw⟩)
  refine ⟨⟨o, ⟨p, a.load⟩, _, .Nonces ⟨word (foldOf p o), x, u, μ, w⟩⟩, a, κ, rfl, ⟨by simp [oneAttempt, filled_val], fun y hy => ?_,
    by simp [oneAttempt]⟩, h1.rest.1, h2, fun m => ⟨_, rfl, rfl, rfl, ?_, ?_⟩⟩
  · rwa [Option.some.inj (filled_mem (h := by omega) hy)]
  · simp only [oneAttempt, filled_val, c]
    exact .cons ⟨a, rfl, e ▸ h1, rfl⟩ .nil
  · simpa [oneAttempt, filled_val, c] using h3
theorem kit_met (h : Listed p) : ∃ (made : Made) (k : _), made.digest = same 1#u8 ∧ FitHeld p (oneKit k) ∧
    ∀ m, Holding m made { m with store := m.store ++ [oneKit k] } := by
  let o : Order := ⟨true, 1#usize, false⟩
  have bo : Bounded o := by simp [Bounded, o]
  have s := h.seated.sizes
  have v := h.seated.values
  have r := h.seated.sets_room o
  have l := h.seated.sets_le bo
  have c : o.count.val = 1 := rfl
  have := Nat.mul_le_mul (show p.terms.slots.val ≤ 17 by omega) l
  obtain ⟨x, hx⟩ := shaped_met heldWide.toLaws (a := 8) (n := p.terms.slots.val * setsOf p o) (by omega) (by omega)
  obtain ⟨u, hu⟩ := shaped_met heldWide.toLaws (a := 8) (n := o.count.val) (by omega) (by omega)
  obtain ⟨w, hw⟩ := shaped_met heldBit.toLaws (a := 8) (n := 128 * setsOf p o * valuesOf p) (by omega) (by rw [Nat.mul_assoc]; omega)
  have e := word_val (n := setsOf p o) (by omega)
  obtain ⟨k, -, hk⟩ := spec_imp_exists (((items_holds W.out).1 p p o h h.part bo (word (setsOf p o)) 0#usize e (by simp [o])).2 ⟨x, u, w⟩ ⟨hx, hu, hw⟩)
  refine ⟨⟨o, ⟨p, same 0#u8⟩, _, .Kits ⟨x, u, w⟩⟩, k, rfl, ⟨by simp [oneKit, filled_val], by simp [oneKit], fun y hy => ?_⟩,
    fun m => ⟨_, rfl, rfl, rfl, rfl, ?_⟩⟩
  · rw [Option.some.inj (filled_mem (h := by omega) hy), hk.lane]; omega
  · simp only [oneKit, filled_val, c]
    exact .cons ⟨k, rfl, e ▸ hk⟩ .nil
theorem load_met (h : Listed p) : ∃ x : Load, x.digest = same 0#u8 ∧ FitLoad p x := by
  obtain ⟨x, hx⟩ := shaped_met heldSmall.toLaws (a := 8) (n := 2816) (by omega) (by omega)
  exact ⟨⟨_, p, x, ⟨filled 2560 0#u32 (by omega)⟩⟩, rfl, h.part, hx, by simp [filled_val], fun y hy => by rw [filled_mem (h := by omega) hy]; decide⟩

/-- The short names of item 0 in both batches, and a List on them for the first T holders. -/
def first : Bytes := List.replicate 10 0
def second : Bytes := List.replicate 8 1 ++ [0, 0]
def listBytes (p : Profile) : Bytes := List.replicate (10 * p.chain.toNat) 0 ++ (first ++ (second ++ setBytes p (List.range p.t.val)))
omit W in
theorem find_append (m : Memory) {x : Bytes} (y : Bytes) (h : x.length = 10) : m.find (x ++ y) = m.find x := by
  rw [Memory.find, Memory.find, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
omit W in
theorem list_take (p : Profile) : (listBytes p).take 10 = first := by
  unfold listBytes
  cases p.chain
  exacts [List.take_left' (l₁ := first) rfl, List.take_left' rfl]
theorem start_eq {s : Signer} (h : Listed s.share.group.profile) (me : s.share.me.val = 0) (m : Memory) (hm : m.lists.length < 64) {A : Approval}
    (hA : A.key = (s.share.group.kid, s.share.group.tr) ∧ bytes A.set.val = setBytes s.share.group.profile (List.range s.share.group.profile.t.val)) :
    m.start s A (listBytes s.share.group.profile) = orElse .Used (do
      let coin ← m.find first
      let κ ← m.coinAt coin
      let kit ← m.find second
      let a ← m.attemptAt coin
      let k ← m.kitAt kit
      guard [coin, kit].Nodup
      let x := starts s (List.range s.share.group.profile.t.val) (bytes A.mu.val) (ident coin.2) κ [⟨.from [coin.2, kit.2] (by simp), a, k⟩]
      let store := (Memory.lent m.store (coin, kit)).modify coin.1 fun h => { h with coins := putAt h.coins coin.2.index.val none }
      pure (x.2, ⟨store, m.lists ++ [x.1], m.loads⟩)) := by
  set p := s.share.group.profile with hp
  have z := h.signers
  have rise : Rising p.terms.n.val (List.range p.t.val) := ⟨List.pairwise_lt_range, fun j hj => (List.mem_range.1 hj).trans_le z.2.1⟩
  have len : (listBytes p).length = 10 * p.chain.toNat + 20 * 1 + setLength p := by simp [listBytes, first, second]; omega
  have n1 : ((listBytes p).length - (10 * p.chain.toNat + setLength p)) / 20 = 1 := by omega
  have d0 : (listBytes p).drop (10 * p.chain.toNat + 20 * 0) = first ++ (second ++ setBytes p (List.range p.t.val)) := List.drop_left' (by simp)
  have d1 : (listBytes p).drop (10 * p.chain.toNat + 20 * 0 + 10) = second ++ setBytes p (List.range p.t.val) := by
    rw [← List.drop_drop, d0]; exact List.drop_left' rfl
  have d2 : (listBytes p).drop (10 * p.chain.toNat + 20 * 1) = setBytes p (List.range p.t.val) := by
    rw [show 10 * p.chain.toNat + 20 * 1 = 10 * p.chain.toNat + 20 * 0 + 10 + 10 by omega, ← List.drop_drop, d1]; exact List.drop_left' rfl
  have f0 : m.find (listBytes p) = m.find first := by
    rw [← List.take_append_drop 10 (listBytes p), list_take, find_append _ _ rfl]
  have sg : signersOf p (setBytes p (List.range p.t.val)) = some (List.range p.t.val) := by
    rw [signersOf, Calls.setOf_setBytes p h.seated rise, if_pos ⟨by simp, by simp, rise.2⟩]
  have yes {c : Prop} {e} (h : c) : test c e = .ok () := if_pos h
  unfold Memory.start
  simp only [← hp, n1, d2, sg, f0, List.range_one, List.mapM_cons, List.mapM_nil, d0, d1, find_append _ _ (show first.length = 10 from rfl),
    find_append _ _ (show second.length = 10 from rfl)]
  rw [yes ⟨le_rfl, by split <;> omega, len⟩, ok_then, orElse, ok_then, yes ⟨hA.1, hA.2, by simp [me]; omega, hm⟩, ok_then]
  congr 1
  rcases m.find first with _ | coin
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases m.coinAt coin with _ | κ
  · rfl
  rcases m.find second with _ | kit
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_cons, List.mapM_nil]
  rcases m.attemptAt coin with _ | a
  · rfl
  rcases m.kitAt kit with _ | k <;> rfl
omit W in
theorem sign_list (s : Signer) (A : Approval) (m : Memory) : m.sign s (some A) (0 :: listBytes p) = (m.answer s (some A) 0 (listBytes p)).map fun x => (x.1, x.2.sweep) := by
  have : m.settle s.share.group.profile 1024 (0 :: listBytes p) = (some (0 :: listBytes p), m) := if_pos (by simp [byteAt])
  simp only [Memory.sign, this]
  exact if_neg (by simp [listBytes, first]; omega)

omit W in
theorem holder : HolderMet := fun w p h few => by
  have := Fact.mk w
  obtain ⟨X, hX⟩ := real_some w
  have z := h.sizes
  obtain ⟨sh, k, rfl, me, fit, hk, on, -⟩ := shares_met h (j := 0) (by omega)
  obtain ⟨r, e0, h0⟩ := spec_imp_exists ((Holder.starts_holds hX).2.1 sh k fit hk)
  rcases r with P₀ | e
  swap; · exact absurd ⟨few, on⟩ h0.2
  obtain ⟨f0, es, -, -, w0, -, l0, -⟩ := h0
  obtain rfl : P₀.signer.share = sh := ((spec_ok _).1 (es ▸ (signers_holds.2.2 hX).1 sh k fit few hk on)).2.1
  set p := P₀.signer.share.group.profile with hp
  obtain ⟨m₁, a, κ, d₁, f₁, wa, la, H₁⟩ := attempt_met h
  obtain ⟨m₂, kit, d₂, f₂, H₂⟩ := kit_met h
  obtain ⟨x, dx, fx⟩ := load_met h
  let loads := filled 1 x (by omega)
  let s : Signer := { P₀.signer with loads }
  let P : Party := { P₀ with signer := s, stock := vec [oneAttempt a κ, oneKit kit] }
  have sP : P.stock.val = [oneAttempt a κ, oneKit kit] := vec_val (by have := @usize_big; simp; omega)
  have mP : memory P = ⟨[oneAttempt a κ, oneKit kit], [], loads⟩ := by simp [memory, sP, show P.lists.val = [] from l0]; rfl
  have g₁ : FitMemory p 0 ⟨[oneAttempt a κ], [], loads⟩ := ⟨⟨by simp, by simpa using f₁⟩, by simp, by simp⟩
  have g₂ : FitMemory p 0 ⟨[oneAttempt a κ, oneKit kit], [], loads⟩ := ⟨⟨by simp, by simpa using ⟨f₁, f₂⟩⟩, by simp, by simp⟩
  have fP : FitParty P := ⟨⟨f0.signer.share, f0.signer.keys, f0.signer.layer, f0.signer.table, f0.signer.readers, by simp [P, s, loads, filled_val],
    fun y hy => filled_mem (h := by omega) hy ▸ fx⟩, mP ▸ me ▸ g₂, by simp [P, w0]⟩
  have lS := h.seated.setLength_le
  let A : Approval := ⟨(s.share.group.kid, s.share.group.tr), vec (unbytes (setBytes p (List.range p.t.val))), same 0#u8⟩
  have hA : A.key = (s.share.group.kid, s.share.group.tr) ∧ bytes A.set.val = setBytes p (List.range p.t.val) :=
    ⟨rfl, by rw [vec_val (by have := @usize_big; simp; omega), bytes_unbytes]⟩
  let b : Slice U8 := .from (unbytes (0 :: listBytes p)) (by have := @usize_big; cases c : p.chain <;> simp [listBytes, first, second, c] <;> omega)
  have hb : bytes b.val = 0 :: listBytes p := by simp [b]
  obtain ⟨v, v8, vl⟩ : ∃ v : Slice U8, (bytes v.val).take 8 = List.replicate 8 0 ∧ v.val.length = 2696 :=
    ⟨(filled 2696 0#u8 (by omega)).deref, by rw [deref_val, filled_val, ← bytes_take, List.take_replicate]; decide,
      by rw [deref_val, filled_val, List.length_replicate]⟩
  have b0 : bytes (same 0#u8).val = List.replicate 64 0 := same_bytes _
  have b1 : bytes (same 1#u8).val = List.replicate 64 1 := same_bytes _
  have pre : (List.replicate 8 0 : Bytes) <+: List.replicate 64 0 := by decide
  have lived : Lived P₀.signer (memory P) ([] ++ (some _).toList ++ (some _).toList) ([] ++ [] ++ []) := mP ▸
    Lived.more (.more (.new loads) (.pass m₁ _ (H₁ _)) (by simp) (me ▸ g₁)) (.pass m₂ _ (H₂ _)) (by simp [d₁, d₂, b0, b1]) (me ▸ g₂)
  refine ⟨X, hX, _, k, P₀, P, A, _, v, b, rfl, e0, f0, ⟨rfl, rfl, fP⟩, lived, by omega, ?_⟩
  refine spec_mono (takes_holds w P v fP) fun ⟨r, P₁⟩ h1 => ?_
  simp only [uncurry'_pair, v8, mP, Store.batch, List.findIdx?_cons, show (oneAttempt a κ).digest = same 0#u8 from rfl, b0, pre, decide_true, if_true,
    Option.bind_some, List.getElem?_cons_zero, Option.map_some, vl] at h1
  rw [if_pos (by simp [oneAttempt, filled_val])] at h1
  obtain ⟨rfl, h', took, w1⟩ := h1
  obtain ⟨y, ey, hy, wy, -⟩ : ∃ y : Attempt, h'.attempts.val[0]? = some (some y) ∧ y = { a with w := y.w, d := y.d } ∧ nats y.w.val = split 14 1536 _ ∧ _ := by
    simpa only [Option.filter, wa, decide_true, if_true] using took.2.2 0 (some a) (by simp [oneAttempt, filled_val])
  have ea : h'.attempts.val = [some y] := by
    obtain ⟨u, eu⟩ := List.length_eq_one_iff.1 (took.2.1.trans (by simp [oneAttempt, filled_val]))
    simpa [eu] using ey
  have eh : h'.digest = same 0#u8 ∧ h'.coins.val = [some κ] ∧ h'.kits.val = [] := by rw [took.1]; simp [oneAttempt, filled_val]
  have s1 : P₁.signer = s := by rw [w1.1]
  have m1 : memory P₁ = ⟨[h', oneKit kit], [], loads⟩ := w1.2.1
  have z0 : word (number (List.take 2 (List.drop 8 first))) = 0#usize := by rw [show number _ = 0 by decide]; rfl
  have z1 : word (number (List.take 2 (List.drop 8 second))) = 0#usize := by rw [show number _ = 0 by decide]; rfl
  have c0 : Memory.find ⟨[h', oneKit kit], [], loads⟩ first = some (0, ⟨same 0#u8, 0#usize⟩) := by
    simp [Memory.find, Store.batch, List.findIdx?_cons, eh.1, z0, show List.take 8 first <+: bytes (same 0#u8).val by rw [b0]; decide]
  have c1 : Memory.find ⟨[h', oneKit kit], [], loads⟩ second = some (1, ⟨same 1#u8, 0#usize⟩) := by
    simp [Memory.find, Store.batch, List.findIdx?_cons, eh.1, z1, oneKit, show ¬ List.take 8 second <+: bytes (same 0#u8).val by rw [b0]; decide,
      show List.take 8 second <+: bytes (same 1#u8).val by rw [b1]; decide]
  have c2 : Memory.attemptAt ⟨[h', oneKit kit], [], loads⟩ (0, ⟨same 0#u8, 0#usize⟩) = some y := by
    have g : y.w.val ≠ [] := fun c => by simpa [c, split] using congrArg List.length wy
    have g' : bytes y.load.val = bytes (same 0#u8).val := by rw [hy, b0]; exact la
    simp [Memory.attemptAt, ea, loadAt, loads, filled_val, List.findIdx?_cons, g, g', dx]
  obtain ⟨o, store, out, e1, lo, ol, none⟩ : ∃ (o : Opened) (store : Store) (out : Bytes), (memory P₁).start s A (listBytes p) = .ok (out, ⟨store, [o], loads⟩) ∧ out.length = 32 ∧
      nameBytes 8 o.label = first ∧ ∀ h ∈ store, counts h = [0, 0] := by
    rw [m1, start_eq (s := s) h me _ (by simp) hA]
    simp only [c0, c1, c2, Option.bind_eq_bind, Option.bind_some, show Memory.coinAt ⟨[h', oneKit kit], [], loads⟩ (0, ⟨same 0#u8, 0#usize⟩) = some (elK κ.val) by
      simp [Memory.coinAt, eh.2.1], show Memory.kitAt ⟨[h', oneKit kit], [], loads⟩ (1, ⟨same 1#u8, 0#usize⟩) = some kit by simp [Memory.kitAt, oneKit, filled_val]]
    rw [show guard (f := Option) _ = some () by simp [guard]]
    refine ⟨_, _, _, rfl, by simp [starts, Opened.padded, kBytes], by simp only [starts, ident, b0]; decide, ?_⟩
    simp [Memory.lent, counts, ea, eh.2.2, oneKit, filled_val]
  refine ⟨rfl, spec_mono ((Holder.signing_holds hX P₁ w1.2.2).2.2 (some A) b (.ok out) (Memory.sweep ⟨store, [o], loads⟩) ?_) fun ⟨r, P₂⟩ ⟨h2, w2⟩ => ?_⟩
  · rw [hb, sign_list, s1, Memory.answer]
    simp only [show (memory P₁).list (listBytes p) = Option.none by simp [m1, Memory.list], show (memory P₁).loads = loads by rw [m1], Option.elim]
    rw [show ({ s with loads := loads } : Signer) = s from rfl, e1]
    rfl
  rcases matches_cases h2 with ⟨_, -, e⟩ | ⟨u, _, rfl, e, hu⟩ <;> cases e
  have s2 : P₂.signer = s := by rw [w2.1, s1]; rfl
  refine ⟨⟨u, rfl, by rw [← bytes_length, show bytes u.val = _ from hu, lo]⟩,
    spec_mono ((Holder.signing_holds hX P₂ w2.2.2).2.2 (some A) b (.error .Order) ⟨[], [], loads⟩ ?_) fun ⟨r, P₃⟩ ⟨h3, w3⟩ => ?_⟩
  · rw [hb, sign_list, w2.2.1, Memory.answer]
    simp only [show (Memory.sweep ⟨store, [o], loads⟩).list (listBytes p) = some (0, o) by simp [Memory.sweep, Memory.list, list_take, ol]]
    simp +contextual [Memory.sweep, Memory.close, Store.sweep, none]
  rcases matches_cases h3 with ⟨_, rfl, e⟩ | ⟨u, _, -, e, -⟩ <;> cases e
  have s3 : P₃.signer = s := by rw [w3.1, s2]
  refine ⟨rfl, spec_mono ((Holder.signing_holds hX P₃ w3.2.2).2.2 (some A) b (.error .Used) (Memory.sweep ⟨[], [], loads⟩) ?_) fun ⟨r, _⟩ ⟨h4, _⟩ => ?_⟩
  · rw [hb, sign_list, w3.2.1, s3, Memory.answer]
    simp only [show Memory.list ⟨[], [], loads⟩ (listBytes p) = Option.none from rfl, Option.elim]
    rw [show ({ s with loads := loads } : Signer) = s from rfl, start_eq (s := s) h me _ (by simp) hA]
    rfl
  rcases matches_cases h4 with ⟨_, rfl, e⟩ | ⟨u, _, -, e, -⟩ <;> cases e
  rfl

end Refine.FrazilLarge.Witness
