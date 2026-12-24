import Refine.PingoHelped.Witness.AheadDesk
import Refine.PingoHelped.Witness.Signs
import Refine.PingoHelped.Proof.Ahead.Desk
/-! # Helpers ahead: the engine for the powers can pass, and the coordinator can sign -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Fips204 (real ml65)
open Ahead (Holder Powers stepPowers startPowers)
open List (range ofFn)
set_option maxRecDepth 20000

/-- On zeros up to the sum and then on its own kept value, the engine for the powers goes through its 32 rounds and passes. -/
theorem aheadPowers {Γ : Family} (R : Rig Γ) (pid : Bytes) (lam : F) (z : List F) : ∃ e m μ,
    Relation.ReflTransGen (fun a b => ∃ x y, stepPowers R a x = .ok (.inl (b, y))) (startPowers R pid lam z).1 e ∧ stepPowers R e m = .ok (.inr μ) := by
  have go (n : ℕ) (hn : n ≤ 31) : ∃ e, Relation.ReflTransGen (fun a b => ∃ x y, stepPowers R a x = .ok (.inl (b, y))) (startPowers R pid lam z).1 e ∧
      e.round = n + 1 := by
    induction n with
    | zero => exact ⟨_, .refl, rfl⟩
    | succ n ih =>
      obtain ⟨e, h, r⟩ := ih (by omega)
      have g := getAll_put (.replicate (Ahead.got e.z.length e.round / 32) 0)
      rw [List.length_replicate] at g
      obtain ⟨y, e1, e2⟩ : ∃ y, stepPowers R e ((List.replicate (Ahead.got e.z.length e.round / 32) 0).flatMap putF) = .ok (.inl y) ∧ y.1.round = e.round + 1 := by
        unfold stepPowers
        rw [g]
        show ∃ y, (if e.round = 32 then _ else _) = _ ∧ _
        rw [if_neg (by omega)]
        dsimp only
        split
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, by split <;> rfl⟩
      exact ⟨y.1, h.tail ⟨_, y.2, e1⟩, by omega⟩
  obtain ⟨e, h, r⟩ := go 31 le_rfl
  refine ⟨e, [-e.kept[0]!].flatMap putF, e.μ, h, ?_⟩
  unfold stepPowers
  rw [show Ahead.got e.z.length e.round / 32 = [-e.kept[0]!].length by rw [r, Ahead.got, if_neg (by omega)]; rfl, getAll_put]
  show (if e.round = 32 then _ else _) = _
  rw [if_pos r, if_pos (by simp)]; rfl

/-- Calls that meet the premises of a holder meet Turned on each call whose rotations end and are not void. -/
theorem aheadTurned [glaze_helped.Ext] {Γ : Family} (H : Holder Γ) (key O live D) (y : Ahead.Asked) (w : List latent.Twist) (m : MeetsRest key O live)
    (l : w.length = Γ.row.active) (h : ∀ c ∈ y.call, ∀ a : ℕ, ∀ t ∈ w[a]?, O.twist D.tr c.2.1.b c.2.1.k H.K.active[a]! = some t ∧ O.void t = false) :
    Ahead.Turned H O D y w := fun c hc => ⟨l, fun a _ t ht tr b k i e1 e2 e3 e4 => by
  have g := m.twist tr b k i
  rw [e1, e2, e3, e4, (h c hc a t ht).1] at g
  obtain ⟨r, e, rfl, -, -, g⟩ := spec_imp_exists g
  exact ⟨e, g (h c hc a r ht).2⟩⟩

/-- Replies can give each vector. -/
theorem any_unlocked (H : Holder triangle) (D b vw) (y : Common.Vec 5 Fq) :
    ∃ m : List Bytes, m.length = 3 ∧ (∀ r ∈ m, r.length = 3872) ∧ H.unlocked m D b vw = .ok y := by
  obtain ⟨k, ek⟩ := pair_eats H.τ 3 3
  generalize hx : (List.replicate 3 (0 : F)).flatMap putF ++ List.replicate (32 * 3) 0 = x at ek
  have lx : x.length = 192 := by rw [← hx]; simp [putF_length]
  have one (z : Common.Vec 5 Fq) : ∃ r : Bytes, r.length = 3872 ∧ Ahead.front r (do
      let keys ← Ahead.pair H.τ 3 3
      let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
      need (∀ x ∈ v, x < Common.q) .Malformed
      pure (keys, fun i : Fin (5 * 256) => (v[i.val]! : Fq))) = .ok (k, z) := by
    have lt : ∀ x ∈ List.ofFn fun i => (z i).val, x < Common.q := fun x hx => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _
    have back : (fun i : Fin (5 * 256) => (((List.ofFn fun i => (z i).val)[i.val]! : ℕ) : Fq)) = z := funext fun i => by
      rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]; exact ZMod.natCast_zmod_val _
    have len : (List.ofFn fun i => (z i).val).length = 1280 := List.length_ofFn.trans (by norm_num)
    generalize (List.ofFn fun i => (z i).val) = u at lt back len
    have bl : (putBits (.replicate 1280 23) u).length = 3680 := (Pingo.Rl.bits_length ..).trans (by norm_num)
    have bb := Pingo.Rl.bits_back 1280 23 u len fun x hx => (lt x hx).trans (by norm_num [Common.q])
    generalize putBits (.replicate 1280 23) u = w at bl bb
    generalize List.replicate 1280 23 = ws at bb ⊢
    obtain ⟨t, e⟩ := (ek.bind (f := fun keys => do
      let v ← orElse .Malformed (getBits ws (← take 3680))
      need (∀ x ∈ v, x < Common.q) .Malformed
      pure (keys, fun i : Fin (5 * 256) => (v[i.val]! : Fq))) ((Eats.take bl).bind1 ((Eats.orElse bb).bind0 ((Eats.need lt).bind0 (.pure _))))).ends'
    exact ⟨x ++ w, by rw [List.length_append, lx, bl], by rw [Ahead.front, e, back]; rfl⟩
  let L : Common.Vec 5 Fq := ∑ a ∈ Finset.range 3, vector (Ahead.lockOf H.τ vw H.K.active[a]!
    (D.prime[(b / H.Z.blocks + 1) * H.Z.ofSeries triangle - 3 + a]! + ([k, k, k].map (·.1[a]!)).sum)
    (D.binary.getD (2 + b / H.Z.blocks * (1 + 3) + a) 0 + ([k, k, k].map (·.2.getD a 0)).sum)) 0
  obtain ⟨r, l, e⟩ := one (y + L)
  obtain ⟨r', l', e'⟩ := one 0
  have c : ∀ u ∈ [r, r', r'], u.length = 3872 := by simp [l, l']
  refine ⟨[r, r', r'], rfl, c, ?_⟩
  unfold Holder.unlocked
  dsimp only
  rw [if_neg (not_not.2 ⟨rfl, c⟩), show triangle.row.active = 3 from rfl]
  simp only [List.mapM_cons, List.mapM_nil, e, e']
  show Except.ok (y + L + (0 + (0 + 0)) - L) = _
  simp

/-- The premises of answered hold together, and there the translated call gives a signature on some replies. -/
theorem aheadSigns (hw : Words64) (coin : Bool) (B') (hB' : glaze_helped.ahead.fold.Basis.new true ⦃ B' ⦄) :
    ∃ (Γ : Family) (H : Holder Γ) (co D s y x σ A u : _),
    H.Z.coin = coin ∧ Ahead.IsDesk B' co H D ∧ y.block.pid = D.pid ∧ y.call.isSome ∧ D.prime ≠ [] ∧ Ahead.IsAsked H s y ∧ Verifies co.group.val A u ∧
    glaze_helped.ahead.coordinator.Coordinator.answered co s x = ok (.Ok (some σ)) := by
  let _ := calls
  obtain ⟨pk, lp, t1⟩ : ∃ pk : Bytes, pk.length = ml65.pkLen ∧ (Fips204.pkDecode ml65 pk).2 = .replicate _ (.replicate _ 0) := by
    have := Fips204.pk_trip (p := ml65) (.replicate 32 0) (.replicate _ (.replicate _ 0)) List.length_replicate (fun i j => by simp)
    exact ⟨_, this.1, congrArg Prod.snd this.2⟩
  have n : ml65.pkLen = 1952 := by decide
  obtain ⟨key, σ, h, -, -, ep, ef, -⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (4 : Fin 5) false 0
    (by norm_num) .Triangle nofun sides { public₁ with t1 := same 6 zero32, pk := vecOf pk } (same 5 zero32)
  have h' := formed_key h rfl 3#u8 (by decide)
  obtain ⟨τ, π, hπ⟩ := exists_field h.parts
  obtain ⟨B, hB, -, all⟩ := Ahead.coordinates hw
  obtain ⟨b, eb, hb⟩ := spec_imp_exists hB
  have hb' : B' b := by rw [eb, spec_ok] at hB'; exact hB'
  let H : Holder triangle := ⟨{ signer (Γ := triangle) (.refl (Fin 5)) (4 : Fin 5) σ false 0 with online := false }, τ, π, hπ, ⟨coin, 1, 1, 1⟩⟩
  obtain ⟨co, D, hd0, eg, ne, ed, -⟩ := desk_of (B := fun x => B x ∧ B' x) H h' rfl rfl ⟨hb, hb'⟩
  have hd : Ahead.IsDesk B co H D := ⟨hd0.group, ⟨hd0.sizes.1, fun c => (hd0.sizes.2 c).1⟩, hd0.names, hd0.engines, hd0.sums, hd0.kept⟩
  have hd' : Ahead.IsDesk B' co H D := ⟨hd0.group, ⟨hd0.sizes.1, fun c => (hd0.sizes.2 c).2⟩, hd0.names, hd0.engines, hd0.sums, hd0.kept⟩
  have pkb : bytes key.group.val.public.pk.val = pk := by rw [ep]; exact vecOf_bytes pk (by omega)
  have hv : Verifies key.group.val rows₀ (flat key.group.val.fraction.val) := ⟨by rw [ep]; rfl,
    by have := congrArg List.length pkb; rw [bytes, List.length_map] at this; exact this.trans lp, by rw [ep]; exact matrix_is,
    by rw [pkb, t1, ep]; exact red0 6 le_rfl,
    ⟨by rw [ef]; show 5 ≤ (same 5 zero32).val.length; rw [same_val _ (by norm_num), List.length_replicate], ef ▸ (red0 5 (by norm_num)).1, rfl⟩⟩
  let ct := real.h (.replicate 832 0) 48
  have lc : ct.length = 48 := List.length_ofFn
  let pick : Pingo.Pick := ⟨(0#usize, 0#usize), none, same 6 zero32, .from (unbytes (ct ++ .replicate 16 0)) (by simp [lc]), .repeat _ 0#i64⟩
  have ec : (bytes pick.c_tilde.val).take 48 = ct := by simp [pick, lc]
  have w : Mldsa.vi pick.w1.val 6 = .replicate _ (.replicate _ 0) := (red0 6 le_rfl).2
  have z64 := zeros_bytes 64#usize
  let s : glaze_helped.ahead.coordinator.Session := ⟨⟨zeros _, 0#usize, vecOf (.replicate 192 0), vecOf (.replicate 1920 0)⟩, zeros _, zeros _, .new _,
    some (pick, ⟨0#usize, 0#usize, zeros _, zeros _, .repeat _ 0#i64, same 3 0#u16⟩, .new _), .new _, zeros _, .ZERO, .new _, zeros _, .new _⟩
  let Y : Ahead.Asked := ⟨⟨.replicate 64 0, 0, .replicate 192 0, .replicate 1920 0⟩, .replicate 64 0, .replicate 64 0, [],
    some (pick, ⟨0, 0, .replicate 64 0, .replicate 48 0, 0, [0, 0, 0]⟩, []), [], .replicate 64 0, 0, [], .replicate 64 0, []⟩
  have hs : Ahead.IsAsked H s Y := ⟨⟨z64, rfl, vecOf_bytes _ (by simp), vecOf_bytes _ (by simp), Nat.one_pos, List.length_replicate, List.length_replicate⟩,
    z64, z64, rfl, .some ⟨rfl, ⟨rfl, rfl, z64, zeros_bytes _, by rw [IntsAre, Array.repeat_val, ints, List.map_replicate]; exact (List.ofFn_const _ _).symm,
      by rw [same_val _ (by norm_num)]; rfl, by simp, rfl, by simp⟩, rfl,
      ⟨rfl, by show (same 6 zero32).val.length = _; rw [same_val _ (by norm_num), List.length_replicate], by simp [pick], by simp [pick], by
        dsimp only
        rw [ec, w, encode_zero, ← List.replicate_add]
        exact ⟨rfl, full_weight⟩⟩, rfl, Nat.one_pos, by simp⟩, .nil, z64, zero_is, .nil, z64, nofun, rfl⟩
  let c := Common.sampleInBall (shake ((bytes pick.c_tilde.val).take 48))
  let o := JointTest.offsetVec (pick.offset.1.val, .ofNat 8 pick.offset.2.val)
  let y : Common.Vec 5 Fq := Common.scale c (flat key.group.val.fraction.val) - Common.modq o
  obtain ⟨r, r1, r2, r3⟩ := any_unlocked H D 0 (.replicate 64 0) y
  let x : Slice (alloc.vec.Vec U8) := .from (r.map vecOf) (fits _ (by simp [r1]))
  have hx : owned x.val = r := by
    show List.map _ (Slice.from _ _).val = r
    rw [Slice.from_val, List.map_map]
    exact (List.map_congr_left fun b hb => vecOf_bytes b ((r2 b hb).le.trans (by decide))).trans (List.map_id _)
  have hv' : Verifies co.group.val rows₀ (flat key.group.val.fraction.val) := eg ▸ ⟨hv.format, hv.pk, hv.matrix, hv.t1, hv.fraction⟩
  have g := ((((all triangle co H D x hd).2.2.2.2.2.2.2 s Y hs).2.2.2.2 ne).2.2 rows₀ _ hv').2 _ rfl ed.symm
  dsimp only at g
  rw [hx, show H.unlocked r D Y.block.b Y.view = _ from r3, show co.group.val.public = key.group.val.public by rw [eg]; rfl] at g
  obtain ⟨_ | _, e, g⟩ := spec_imp_exists g
  swap; exact g.elim
  rename_i a
  have g := g.1
  have z : polys (Common.modq o + y - Common.scale c (flat key.group.val.fraction.val)) = .replicate _ (.replicate _ 0) := by
    have : Common.modq o + y - Common.scale c (flat key.group.val.fraction.val) = 0 := by simp only [y]; abel
    rw [this]; ext i hi k hk; simp [polys]
  have k := some_at_zero rows₀ (.ofFn c) (bytes key.group.val.public.pk.val) ((bytes pick.c_tilde.val).take 48) (by rw [pkb, t1])
  rw [← z, ← w] at k
  have k : (a.map Glaze.text).isSome := g ▸ k
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 (by simpa using k : a.isSome)
  exact ⟨triangle, H, co, D, s, Y, x, v, _, _, rfl, hd', ed.symm, rfl, ne, hs, hv', e⟩

end Refine.PingoHelped.Witness
