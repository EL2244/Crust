import Refine.FrazilLarge.Witness.Holder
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

omit W in
/-- The first part repeats the proof of holder. -/
theorem lived : LogMet := fun w p h few => by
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
  obtain ⟨⟨r, P₁⟩, -, h1⟩ := spec_imp_exists (takes_holds w P v fP)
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
  have sg : (memory P₁).sign s (some A) (0 :: listBytes p) = some (.ok out, Memory.sweep ⟨store, [o], loads⟩) := by
    rw [sign_list, Memory.answer]
    simp only [show (memory P₁).list (listBytes p) = Option.none by simp [m1, Memory.list], show (memory P₁).loads = loads by rw [m1], Option.elim]
    rw [show ({ s with loads := loads } : Signer) = s from rfl, e1]
    rfl
  obtain ⟨⟨r, P₂⟩, -, -, w2⟩ := spec_imp_exists ((Holder.signing_holds hX P₁ w1.2.2).2.2 (some A) b (.ok out) (Memory.sweep ⟨store, [o], loads⟩)
    (by rw [hb, s1]; exact sg))
  have s2 : P₂.signer = s := by rw [w2.1, s1]; rfl
  have fit₁ : FitMemory p P₀.signer.share.me.val (memory P₁) := by have := w1.2.2.memory; rw [s1] at this; exact this
  have fit₂ : FitMemory p P₀.signer.share.me.val (Memory.sweep ⟨store, [o], loads⟩) := by have := w2.2.2.memory; rw [s2, w2.2.1] at this; exact this
  have c₁ : Call P₀.signer (memory P) Option.none [] (memory P₁) := by rw [m1, mP]; exact .take 0 (oneAttempt a κ) _ h' rfl took
  have c₂ : Call P₀.signer (memory P₁) Option.none (events P₀.signer (memory P₁) (some A) (0 :: listBytes p)) (Memory.sweep ⟨store, [o], loads⟩) :=
    .sign (some A) (0 :: listBytes p) (.ok out, Memory.sweep ⟨store, [o], loads⟩) sg
  refine ⟨P₀.signer, _, _, _, rfl, .more (.more lived c₁ (by simp) fit₁) c₂ (by simp) fit₂,
    o.label, o.signers, o.mu, o.positions.map attemptName, o.positions.map kitName, List.mem_append_right _ ?_⟩
  show _ ∈ events s (memory P₁) (some A) (0 :: listBytes p)
  have st : (memory P₁).settle s.share.group.profile 1024 (0 :: listBytes p) = (some (0 :: listBytes p), memory P₁) := if_pos (by simp [byteAt])
  unfold events
  rw [st]
  refine List.mem_append_right _ ?_
  dsimp only
  rw [if_neg (by simp [listBytes, first]; omega)]
  unfold answered
  simp only [show (memory P₁).list (listBytes p) = Option.none by simp [m1, Memory.list], show (memory P₁).loads = loads by rw [m1]]
  rw [show ({ s with loads := loads } : Signer) = s from rfl]
  simp [e1, Except.toOption]

end Refine.FrazilLarge.Witness
