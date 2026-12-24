import Refine.FrazilLarge.Witness.Holder
import Refine.FrazilLarge.Proof.List.Put
/-! # A signer that passes Release and a true showing -/
noncomputable section
namespace Refine.FrazilLarge.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open frazil_large.list (Signer Position)
open frazil_large.party (Party)
open Refine.Frazil (nameBytes Chosen)
open Holder LargeEngine.Proof
open Proof.Dealer (need_run)
set_option maxRecDepth 100000

/-- The pick with zeros in all places. -/
def noPick : view.Picked := ⟨filled 1280 0#u32 (by omega),
  ⟨0#usize, filled 1536 0#u8 (by omega), Array.repeat 48#usize 0#u8, Array.repeat 256#usize 0#i64, Array.repeat 256#usize 0#i64⟩⟩
theorem noPick_fit : (taken noPick).Fit := by
  have e : Common.Negacyclic.mul (0 : Fin 256 → ℤ) (Common.Negacyclic.conj 0) = 0 := by
    funext i; simp [Common.Negacyclic.mul]
  refine ⟨⟨0, ⟨0, bytes (Array.repeat 48#usize 0#u8).val, 0⟩, 0⟩, ?_, ?_, by simp, by simp⟩
  · simp only [taken, takenOf, noPick, filled_val, nats, ints, List.map_replicate, Array.repeat_val, e, Pi.zero_apply, ZMod.val_zero, List.ofFn_const,
      show ∀ n, List.ofFn (0 : Fin n → ℤ) = List.replicate n 0 from fun n => List.ofFn_const n 0]
    rfl
  · unfold MoulinTables.Admitted
    rw [e]
    simp [MoulinCores.sideSquares]
theorem must_some {α β : Type} (e : Abort) (a : α) (f : α → Try β) : must e (some a) >>= f = f a := rfl
/-- Release with one body, at a signer that tests nothing. -/
theorem release_one {s : Signer} {o : Opened} {x : Position} {y : Load} (a : s.share.group.profile.absent = false) (h1 : o.picks ≠ [])
    (h2 : o.told = []) (h3 : o.keys = []) (h4 : s.share.group.profile.terms.f.val < o.rank) (hx : o.positions[0]? = some x)
    (hy : (loadAt s.loads.val (bytes x.attempt.load.val)).bind (s.loads.val[·]?) = some y)
    (fit : ∀ z ∈ o.positions, FitPosition s.share.group.profile z) (hm : x.attempt.mu.val.length = bundles s.share.group.profile)
    (d : 8 ∣ bundles s.share.group.profile) : ∃ o' out,
      (o.release s (List.replicate s.share.group.profile.chain.toNat 1 ++ List.replicate (8 * o.positions.length) 0)).run = some (.ok (o', out)) ∧
      o'.label = o.label ∧ o'.positions = o.positions ∧ (∃ k, o'.keys = [k] ∧ k.length = 32) ∧ out.length = bodyBytes s.share.group.profile := by
  have l : 0 < o.positions.length := (List.getElem?_eq_some_iff.1 hx).1
  have c : (if s.share.group.profile.chain then byteAt (List.replicate s.share.group.profile.chain.toNat 1 ++
      List.replicate (8 * o.positions.length) 0) 0 else 1) = 1 := by cases s.share.group.profile.chain <;> rfl
  simp only [Opened.release, a, c, need_run, Bool.false_eq_true, if_false, Opened.bodies, h3, List.range_one, List.foldlM_cons, List.foldlM_nil]
  rw [if_pos ⟨h1, h2, by simp [if_neg (not_le.2 h4)]⟩, if_pos fun e => absurd e (not_le.2 h4), if_pos ⟨one_ne_zero, l⟩]
  simp only [Opened.body, List.length_nil, hx, hy, must_some]
  have t := fun (u : Opened) (e : u.positions = o.positions) use φ => Lists.terms_length s u use 0 φ (e ▸ l) (e ▸ fit)
  cases e : s.share.group.profile.chain
  · apply Exists.intro; apply Exists.intro
    refine ⟨rfl, ?_⟩
    refine ⟨rfl, rfl, ⟨_, rfl, Lists.short_length ..⟩, ?_⟩
    simp [t, locked, Lists.pack_length, respond, hm, bodyBytes, termsBytes, e]; omega
  · apply Exists.intro; apply Exists.intro
    refine ⟨rfl, ?_⟩
    refine ⟨rfl, rfl, ⟨_, rfl, Lists.short_length ..⟩, ?_⟩
    simp [t, locked, hidden, Lists.pack_length, respond, hm, bodyBytes, termsBytes, e]; omega

theorem release : ReleaseMet := fun w p h few absent => by
  have := Fact.mk w
  obtain ⟨X, hX⟩ := real_some w
  have z := h.sizes
  have z' := h.signers
  have z2 := (z'.2.2 few).2
  have zb := h.seated.bundles_le
  obtain ⟨sh, k, rfl, me, fit, hk, on, -⟩ := shares_met h (j := p.t.val - 1) (by omega)
  obtain ⟨r, -, h0⟩ := spec_imp_exists ((Holder.starts_holds hX).2.1 sh k fit hk)
  rcases r with P₀ | e
  swap; · exact absurd ⟨few, on⟩ h0.2
  obtain ⟨f0, es, -, -, w0, -⟩ := h0
  obtain rfl : P₀.signer.share = sh := ((spec_ok _).1 (es ▸ (signers_holds.2.2 hX).1 sh k fit few hk on)).2.1
  set p := P₀.signer.share.group.profile with hp
  obtain ⟨y, dy, fy⟩ := load_met h
  let loads := filled 1 y (by omega)
  let s : Signer := { P₀.signer with loads }
  let κ : seed_engine.k.K := Array.repeat 4#usize 0#u64
  let a : Attempt := ⟨filled 512 0#u32 (by omega), filled (bundles p) 0#u32 (by omega), filled p.t.val κ (by omega), filled 1536 0#u16 (by omega),
    same 0#u8, same 0#u8⟩
  let pos (i : Usize) : Position := ⟨.from [⟨same 0#u8, i⟩, ⟨same 1#u8, i⟩] (by simp), a,
    ⟨Array.repeat 8#usize 0#u64, 0#usize, Array.repeat 8#usize 0#u64, Array.repeat 16#usize 0#u64⟩⟩
  let L := if p.chain then [pos 0#usize, pos 1#usize] else [pos 0#usize]
  have lL : 1 ≤ L.length ∧ L.length ≤ 2 := by simp only [L]; split <;> simp
  have mL : ∀ x ∈ L, ∃ i : Usize, i.val < 2 ∧ x = pos i := by
    simp only [L]; split <;> simp only [List.forall_mem_cons] <;> simp <;> first | exact ⟨⟨_, by simp, rfl⟩, _, by simp, rfl⟩ | exact ⟨_, by simp, rfl⟩
  have L0 : L[0]? = some (pos 0#usize) := by simp only [L]; split <;> rfl
  have fa : FitAttempt p a := by
    obtain ⟨e, he, e'⟩ := h.seated.turns_pow
    refine ⟨by simp [a, filled_val], ⟨e, he, by simp [a, filled_val, bundles, e'], fun x hx => ?_⟩, by simp [a, filled_val],
      .inr ⟨by simp [a, filled_val], fun x hx => ?_⟩⟩ <;> rw [filled_mem (h := by omega) hx] <;> decide
  have fL : ∀ x ∈ L, FitPosition p x := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mL x hx
    exact ⟨fa, by simp [pos, a, filled_val], by simp [pos]⟩
  have big := usize_big
  let l : list.List := ⟨⟨same 0#u8, 0#usize⟩, ⟨κ⟩, vec L, vec ((List.range p.t.val).map word), word (p.t.val - 1), κ, same 0#u8, same 0#u8,
    filled L.length noPick (by omega), filled (64 * L.length) 0#u8 (by omega), .new _, same 0#u8, Array.repeat 32#usize 0#u8, .new _⟩
  have eL : (opened l).positions = L := vec_val (by omega)
  have eS : (opened l).signers = List.range p.t.val := by
    show nats (LargeEngine.vec _).val = _
    rw [vec_val (by simp; omega), nats, List.map_map]
    exact (List.map_congr_left fun j hj => word_val (by have := List.mem_range.1 hj; omega)).trans (List.map_id _)
  have eR : (opened l).rank = p.t.val - 1 := word_val (by omega)
  have eP : (opened l).picks = List.replicate L.length (taken noPick) := by simp [opened, l, filled_val]
  let g : Held := ⟨same 0#u8, filled 2 none (by omega), filled 2 none (by omega), .new _⟩
  let P : Party := { P₀ with signer := s, stock := filled 1 g (by omega), lists := filled 1 l (by omega) }
  have mP : memory P = ⟨[g], [opened l], loads⟩ := by simp [memory, P, filled_val]; rfl
  have b0 : bytes (same 0#u8).val = List.replicate 64 0 := same_bytes _
  have nm (i : Usize) : attemptName (pos i) = (List.replicate 64 0, i.val) := by simp [attemptName, pos, ident, b0]
  have found : Store.batch [g] (List.replicate 64 0) = some 0 := by simp only [Store.batch, List.findIdx?_cons, g, b0, List.prefix_refl, decide_true, if_true]
  have fP : FitParty P := ⟨⟨f0.signer.share, f0.signer.keys, f0.signer.layer, f0.signer.table, f0.signer.readers, by simp [P, s, loads, filled_val],
    fun x hx => filled_mem (h := by omega) hx ▸ fy⟩, mP ▸ ⟨⟨by simp, by
      simp only [List.forall_mem_singleton]; exact ⟨by simp [g, filled_val], by simp [g, filled_val], by simp [g]⟩⟩, ⟨by simp, by
      simp only [List.forall_mem_singleton]
      refine ⟨⟨⟨eS ▸ ⟨List.pairwise_lt_range, fun j hj => (List.mem_range.1 hj).trans_le z'.2.1⟩, by simp [eS]; rfl, ?_⟩, ?_⟩,
        ⟨eL ▸ lL.1, by rw [eL]; omega, eL ▸ fL⟩, ⟨.inr (by simp [eP, eL]), fun x hx => List.eq_of_mem_replicate (eP ▸ hx) ▸ noPick_fit,
          by rw [eP]; simp [opened, l, filled_val]⟩, .inl ⟨rfl, rfl⟩⟩
      · rw [eS, List.mem_range]; show P₀.signer.share.me.val < _; omega
      · rw [eR, eS]; show _ = List.idxOf P₀.signer.share.me.val _
        have e : p.t.val - 1 < (List.range p.t.val).length := by simp; omega
        simpa [me] using (List.nodup_range.idxOf_getElem _ e).symm⟩, by
      simp only [List.forall_mem_singleton, eL]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mL x hx
      exact ⟨0, by rw [nm]; exact found, g, rfl, by simpa [nm, g, filled_val] using hi⟩⟩, by simp [P, w0]⟩
  obtain ⟨o', out, e1, o1, o2, ⟨key, o3, lk⟩, lo⟩ := release_one (s := s) (o := opened l) (x := pos 0#usize) (y := y) absent
    (by rw [eP]; exact List.ne_nil_of_length_pos (by simp; omega)) rfl rfl (by rw [eR]; show p.terms.f.val < _; omega) (eL ▸ L0)
    (by simp [s, loads, filled_val, loadAt, List.findIdx?_cons, pos, a, dy]) (eL ▸ fL) (by simp [pos, a, filled_val]; rfl) zb.2.2
  have label : nameBytes 8 (opened l).label = first := by simp only [opened, l, ident, b0]; decide
  let B := first ++ (List.replicate p.chain.toNat 1 ++ List.replicate (8 * (opened l).positions.length) 0)
  let b : Slice U8 := .from (unbytes (2 :: B)) (by have := p.chain.toNat_le; simp [B, first, eL]; omega)
  have hb : bytes b.val = 2 :: B := by simp [b]
  refine ⟨X, hX, P, opened l, b, fP, rfl, by rw [mP], by rw [eP]; exact List.ne_nil_of_length_pos (by simp; omega), by rw [eR]; omega, by rw [hb]; rfl, ?_⟩
  let m₁ : Memory := if p.chain then ⟨[g], [o'], loads⟩ else ⟨[g], [], loads⟩
  refine spec_mono ((Holder.signing_holds hX P fP).2.2 none b (.ok out) m₁.sweep ?_) fun ⟨r, P₁⟩ ⟨h1, w1⟩ => ⟨?_, fun c => ?_⟩
  · have st : Memory.settle p 1024 ⟨[g], [opened l], loads⟩ (2 :: B) = (some (2 :: B), ⟨[g], [opened l], loads⟩) := if_pos (by simp [byteAt])
    have ls : Memory.list ⟨[g], [opened l], loads⟩ B = some (0, opened l) := by
      simp [Memory.list, List.findIdx?_cons, label, show B.take 10 = first from List.take_left' rfl]
    rw [hb, mP]
    simp only [Memory.sign, show P.signer.share.group.profile = p from rfl, st]
    rw [if_neg (by simp [B, first])]
    simp only [Memory.answer, ls, show B.drop 10 = _ from List.drop_left' rfl, show (2 : Fin 256).val = 2 from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_pos trivial, show ({ P.signer with loads := loads } : Signer) = s from rfl, e1]
    simp only [m₁, Option.map_some, show s.share.group.profile = p from rfl]
    cases p.chain <;> rfl
  · rcases matches_cases h1 with ⟨_, -, e⟩ | ⟨u, _, rfl, e, hu⟩ <;> cases e
    exact ⟨u, rfl, by rw [← bytes_length, show bytes u.val = _ from hu, lo]⟩
  have eL' : L = [pos 0#usize, pos 1#usize] := if_pos c
  have m1 : memory P₁ = ⟨[g], [o'], loads⟩ := by
    rw [w1.2.1]; simp [m₁, c, Memory.sweep, Store.sweep, o2, eL, eL', nm, g, b0]
  let T : Bytes := 7 :: (first ++ 0 :: key)
  let t : Slice U8 := .from (unbytes T) (by simp [T, first, lk]; omega)
  have ht : bytes t.val = T := by simp [t]
  let g' : Held := { g with attempts := putAt g.attempts 1 (some a) }
  refine ⟨pos 1#usize, by rw [eL, eL']; rfl, t, by rw [ht]; rfl, ?_, spec_mono ((Holder.signing_holds hX P₁ w1.2.2).2.2 none t (.ok []) ⟨[g'], [], loads⟩ ?_)
    fun ⟨r, P₂⟩ ⟨h2, w2⟩ => ⟨?_, ?_⟩⟩
  · simp [Offers, m1, nm, g, filled_val]
  · have ls : Memory.list ⟨[g], [o'], loads⟩ (first ++ 0 :: key) = some (0, o') := by
      simp [Memory.list, List.findIdx?_cons, o1, label, show (first ++ 0 :: key).take 10 = first from List.take_left' rfl]
    have en : Memory.entry P₁.signer.share.group.profile ⟨[g], [o'], loads⟩ T = some (44, ⟨[g'], [], loads⟩) := by
      have e1 : byteAt (first ++ 0 :: key) 10 = 0 := rfl
      have e2 : ((first ++ 0 :: key).drop 11).take 32 = key := List.take_of_length_le lk.le
      simp only [Memory.entry, show byteAt T 0 = 7 from rfl, show T.drop 1 = first ++ 0 :: key from rfl, ls, e1, e2, Option.elim, Memory.show, o3, o2, eL, eL']
      rw [if_neg (by simp [T, first, lk])]
      have e3 : Memory.freed [g] (pos 1#usize) = [g'] := by simp only [Memory.freed, nm, found, Option.elim_some]; rfl
      simp [Memory.sweep, Memory.close, Store.sweep, e3, counts, g', g, filled_val]
    have st : Memory.settle P₁.signer.share.group.profile 1024 ⟨[g], [o'], loads⟩ T = (some [], ⟨[g'], [], loads⟩) := by
      rw [Memory.settle, if_neg (show ¬ byteAt T 0 < 4 from (by decide : ¬ 7 < 4)), en, Option.elim_some, List.drop_of_length_le (by simp [T, first, lk])]
      exact if_pos (by decide)
    rw [ht, m1]
    simp only [Memory.sign, st]
  · rcases matches_cases h2 with ⟨_, -, e⟩ | ⟨u, _, rfl, e, hu⟩ <;> cases e
    exact ⟨u, rfl, by simpa [bytes] using (show bytes u.val = [] from hu)⟩
  · exact ⟨g', by rw [w2.2.1]; simp, by rw [nm]; exact b0, by simp [nm, g', g, filled_val]⟩

end Refine.FrazilLarge.Witness
