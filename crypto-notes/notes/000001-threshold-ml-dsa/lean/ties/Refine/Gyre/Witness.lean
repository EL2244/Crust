import Fips204.Witness.Main
import Refine.Gyre.Proof.Code
import Refine.Gyre.Proof.Task
import Refine.Gyre.Statement.Bound
/-! # The premises of the claims can be met -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical

/-- A call that returns a value with the property, where there is one. -/
def give {α : Type} (P : α → Prop) : Result α := if h : ∃ x, P x then .ok h.choose else .fail .panic
theorem give_spec {α : Type} {P : α → Prop} (h : ∃ x, P x) : give P ⦃ P ⦄ := by
  rw [give, dif_pos h]; exact (spec_ok _).2 h.choose_spec
/-- The calls that answer by the oracles `O`. -/
@[reducible] def calls (O : Party.Oracles) : Ext where
  ext_KEM_BYTES := .ok 1568#usize
  hash_digest k b := give fun r => bytes r.val = O.digest k.val (bytes b.val)
  hash_view v k b := give fun r => bytes r.val = O.view (bytes v.val) k.val (bytes b.val)
  hash_challenge v := give fun r => ExtIs r (O.challenge (bytes v.val))
  hash_link_kem_seed l := give fun r => bytes r.val.val = O.linkKemSeed (bytes l.val)
  hash_link_coins l d := give fun r => bytes r.val = O.linkCoins (bytes l.val) (bytes d.val)
  hash_batch_seed l v t := give fun r => bytes r.val = O.batchSeed (bytes l.val) (bytes v.val) (bytes t.val)
  hash_nonce l v t := give fun r => bytes r.val = O.nonce (bytes l.val) (bytes v.val) (bytes t.val)
  hash_spare_seed l v t := give fun r => bytes r.val = O.spareSeed (bytes l.val) (bytes v.val) (bytes t.val)
  hash_hedge_seed l v t := give fun r => bytes r.val = O.hedgeSeed (bytes l.val) (bytes v.val) (bytes t.val)
  hash_hedge s n := give fun r => bytes r.val = O.hedge (bytes s.val) n.val
  hash_session_seed s d i := give fun r => bytes r.val = O.sessionSeed (bytes s.val) (bytes d.val) i.val
  hash_give_pad k c s v i l := give fun r =>
    Streams r 1280 (O.givePad (bytes k.val) (bytes s.val) i.val l.val (bytes v.val) (bytes c.val))
  hash_sign_coins k d f y := give fun r => bytes r.val = O.signCoins (bytes k.val) (bytes d.val) (bytes f.val) (bytes y.val)
  hash_dealt_key k s i l := give fun r => bytes r.val = O.dealtKey (bytes k.val) (bytes s.val) i.val l.val
  hash_key_name k s i l := give fun r => bytes r.val = O.keyName (bytes k.val) (bytes s.val) i.val l.val
  hash_spare_coins k s i l := give fun r => bytes r.val = O.spareCoins (bytes k.val) (bytes s.val) i.val l.val
  hash_pad_half k s i l := give fun r => bytes r.val = O.padHalf (bytes k.val) (bytes s.val) i.val l.val
  hash_tag_key k s i l := give fun r => bytes r.val = O.tagKey (bytes k.val) (bytes s.val) i.val l.val
  hash_key_mask k c s i l n := give fun r =>
    bytes r.val = O.keyMask false (bytes k.val) (bytes s.val) i.val l.val (bytes n.val) (bytes c.val)
  hash_spare_mask k c s i l n := give fun r =>
    bytes r.val = O.keyMask true (bytes k.val) (bytes s.val) i.val l.val (bytes n.val) (bytes c.val)
  hash_tag k s i l y := give fun r => bytes r.val = O.tag (bytes k.val) (bytes s.val) i.val l.val (bytes y.val)
  hash_points k s i l n := give fun r => Streams r n.val (O.points (bytes k.val) (bytes s.val) i.val l.val)
  hash_pads k s i l y b n := give fun r => Streams r n.val (O.pads (bytes k.val) (bytes s.val) i.val l.val (bytes y.val) b.val)
  hash_link_seed _ _ _ v := .ok ⟨v⟩
  ext_kem_key s := give fun r => bytes r.val = O.kemKey (bytes s.val) ∧ r.val.length = 1568
  ext_valid_key k := .ok (decide (O.validKey (bytes k.val)))
  ext_encapsulate k c := give fun r => r.map (fun a => (bytes a.1.val, bytes a.2.val.val)) =
    O.encapsulate (bytes k.val) (bytes c.val) ∧ ∀ a ∈ r, a.1.val.length = 1568
  ext_decapsulate s c := give fun r => r.map (bytes ·.val.val) = O.decapsulate (bytes s.val) (bytes c.val)

theorem stream (n : ℕ) (hn : n ≤ Usize.max) (f : ℕ → Fq) : ∃ r : field.Shares, Streams r n f := held_values _ (by simpa)
theorem long (v : Fin 64 → Fin 256) : ∃ r : Array U8 64#usize, bytes r.val = List.ofFn v := held_array _ _ (by simp)
theorem short (v : Fin 64 → Fin 256) : ∃ r : Array U8 32#usize, bytes r.val = (List.ofFn v).take 32 := held_array _ _ (by simp)
theorem formatted_eq {ctx : Bytes} (h : ctx.length ≤ 255) (m : Bytes) :
    Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ m = Party.formatted ctx m := by
  simp [Fips204.integerToBytes, Party.formatted, Party.byte]
/-- Under each table there are calls that answer by the oracles. -/
theorem answers {κ : Party.Fixed} (h : Stock κ) (g : Party.Table) :
    Answers (X := calls (Party.oracles κ g)) (Party.oracles κ g) := by
  have big := @usize_big
  refine @Answers.mk (calls _) _ (fun _ _ => give_spec (long _)) (fun _ _ _ => give_spec (long _)) (fun v => give_spec ?_)
    (fun _ => give_spec ?_) (fun _ _ => give_spec (short _)) (fun _ _ _ => give_spec (long _)) (fun _ _ _ => give_spec (long _))
    (fun _ _ _ => give_spec (long _)) (fun _ _ _ => give_spec (long _)) (fun _ _ => give_spec (long _))
    (fun _ _ _ => give_spec (short _)) (fun _ _ _ _ _ _ => give_spec (stream _ (by omega) _)) (fun _ _ _ _ => give_spec (short _))
    (fun _ _ _ _ => give_spec (short _)) (fun _ _ _ _ => give_spec (long _)) (fun _ _ _ _ => give_spec (short _))
    (fun _ _ _ _ => give_spec (short _)) (fun _ _ _ _ => give_spec (short _)) (fun _ _ _ _ _ _ => give_spec (short _))
    (fun _ _ _ _ _ _ => give_spec (short _)) (fun _ _ _ _ _ => give_spec (short _))
    (fun _ _ _ _ n _ => give_spec (stream _ (by scalar_tac) _)) (fun _ _ _ _ _ _ n _ => give_spec (stream _ (by scalar_tac) _)) rfl
    (fun s => give_spec ?_) (fun _ => (spec_ok _).2 decide_eq_true_iff) (fun k c => give_spec ?_) (fun s c => give_spec ?_)
    (fun vk ctx m σ => ?_) fun sk ctx m rnd => ?_
  · obtain ⟨w, e⟩ := held_values (List.ofFn ((Party.oracles κ g).challenge (bytes v.val))) (by rw [List.length_ofFn]; omega)
    exact ⟨.from w.val (by rw [e.length, List.length_ofFn]; rfl), by simpa [ExtIs] using e⟩
  · exact (long _).elim fun a e => ⟨⟨a⟩, e⟩
  · obtain ⟨v, e⟩ := held_vec (κ.kemKey (bytes s.val)) (by rw [h.key]; omega)
    exact ⟨v, e, by rw [← bytes_length, e, h.key]⟩
  · show ∃ r : Option _, _ = κ.encapsulate _ _ ∧ _
    rcases e : κ.encapsulate (bytes k.val) (bytes c.val) with _ | ⟨ct, key⟩
    · exact ⟨none, rfl, nofun⟩
    obtain ⟨l1, l2⟩ := h.wraps _ _ _ e
    obtain ⟨v, ev⟩ := held_vec ct (by dsimp only at l1; omega)
    obtain ⟨a, ea⟩ := held_array 32#usize key l2
    exact ⟨some (v, ⟨a⟩), by simp [ev, ea], fun y hy => by obtain rfl := Option.some.inj hy; rw [← bytes_length, ev]; exact l1⟩
  · show ∃ r : Option _, _ = κ.decapsulate _ _
    rcases e : κ.decapsulate (bytes s.val) (bytes c.val) with _ | key
    · exact ⟨none, rfl⟩
    obtain ⟨a, ea⟩ := held_array 32#usize key (h.opens _ _ _ e)
    exact ⟨some ⟨a⟩, by simp [ea]⟩
  · show _ ∧ κ.verify .. ↔ _
    rw [h.verify, Fips204.verify]
    by_cases hc : ctx.length ≤ 255
    · rw [if_neg (by omega), formatted_eq hc]
      cases Fips204.verifyInternal _ _ _ vk (Party.formatted ctx m) σ <;> simp [hc]
    · simp [hc, not_le.1 hc]
  · show (if _ then κ.sign .. else _) = _
    rw [h.sign, Fips204.sign]
    by_cases hc : ctx.length ≤ 255
    · rw [if_pos hc, if_neg (show ¬ ctx.length > 255 by omega), formatted_eq hc]
      cases Fips204.signInternal _ _ _ sk (Party.formatted ctx m) rnd <;> rfl
    · simp [hc, not_le.1 hc]
theorem signs_length {κ : Party.Fixed} (h : Stock κ) (sk m rnd : Bytes) : (κ.sign sk m rnd).length = 4627 := by
  haveI : Ext := calls (Party.oracles κ fun _ => default)
  rw [h.sign]
  have z : (Party.zeros 4627).length = 4627 := List.length_replicate
  split; swap
  · exact z
  rcases e : Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used sk m rnd with _ | σ
  · exact z
  rw [Fips204.signInternal, Fips204.signMu] at e
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, u⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨j, e1⟩ := attempts_some _ _ e1
  have : ct.length = 64 := by
    unfold Fips204.attempt at e1
    obtain ⟨c, -, e1⟩ := Option.bind_eq_some_iff.1 e1
    dsimp only at e1
    split_ifs at e1
    · cases e1
    · cases e1
    · rw [← (Prod.mk.inj (Option.some.inj (Option.some.inj e1))).1]; exact List.length_ofFn
  obtain rfl := Option.some.inj e
  simp only [Option.getD_some, Fips204.sigEncode, List.length_append, Fips204.hintBitPack_length, List.length_flatMap,
    Fips204.bitPack_length, List.map_const', List.sum_replicate, Vector.length_toList, this]
  decide
/-- Such functions exist, with the sizes that the bound asks for, so a family of calls answers by all tables. -/
theorem family : ∃ κ, Stock κ ∧ Party.Bridge.Sizes κ ∧ ∃ X : Party.Table → Ext, ∀ g, Answers (X := X g) (Party.oracles κ g) :=
  have h : Stock ⟨fun _ => Party.zeros 1568, fun _ => True, fun _ _ => some (Party.zeros 1568, Party.zeros 32),
      fun _ _ => some (Party.zeros 32), _, _, _⟩ :=
    ⟨fun _ => List.length_replicate, fun _ _ _ e => by cases e; exact ⟨List.length_replicate, List.length_replicate⟩,
      fun _ _ _ e => by cases e; exact List.length_replicate, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  ⟨_, h, ⟨fun _ => ⟨List.length_replicate, trivial⟩, fun _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate⟩,
    fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩, fun _ => (h.sizes _).1, fun _ m r _ => signs_length h _ m r⟩, _, answers h⟩
/-- Three identity keys have a valid signature on each message, and three KEM keys are valid. No proof here evaluates ML-DSA-87, so this
is a premise. `Witness.Run` asks it of four texts alone. -/
def Able (κ : Party.Fixed) : Prop := ∃ vk ek : Fin 3 → Bytes, vk.Injective ∧ ek.Injective ∧ ∀ i, (vk i).length = 2592 ∧
  (ek i).length = 1568 ∧ κ.validKey (ek i) ∧ ∀ m, ∃ σ : Bytes, σ.length = 4627 ∧ κ.verify (vk i) m σ
/-- Then a key generation at 3 of 3 is valid, and a Rust task holds it. -/
theorem valid_task [Ext] {κ : Party.Fixed} (h : Able κ) (g : Party.Table) :
    ∃ x m, TaskIs x m ∧ m.Valid (Party.oracles κ g) ∧ m.kind = .keygen := by
  obtain ⟨vk, ek, h1, h2, h⟩ := h
  choose l1 l2 l3 σ l4 l5 using h
  let O := Party.oracles κ g
  let c₀ : Party.Committee := ⟨1, 3, Party.zeros 32, Party.zeros 64, Party.zeros 64, [vk 0, vk 1, vk 2], []⟩
  let s (i : Fin 3) := σ i (Party.formatted (Party.text "gyre/link") (O.digest 3 (c₀.purpose O ++ ek i)))
  let c : Party.Committee := { c₀ with links := [ek 0 ++ s 0, ek 1 ++ s 1, ek 2 ++ s 2] }
  have key (i : Fin 3) : (ek i ++ s i).take Party.kemBytes = ek i ∧ (ek i ++ s i).drop Party.kemBytes = s i :=
    ⟨List.take_left' (l2 i), List.drop_left' (l2 i)⟩
  have entry (i : Fin 3) (e1 : c.keys.getD i [] = vk i) (e2 : c.links.getD i [] = ek i ++ s i) :
      (c.keys.getD (i + 1 - 1) []).length = 2592 ∧ (c.links.getD (i + 1 - 1) []).length = Party.kemBytes + Party.sigBytes ∧
      O.validKey (c.linkKey (i + 1)) ∧
      c.signed O (i + 1) "gyre/link" (O.digest 3 (c.purpose O ++ c.linkKey (i + 1))) ((c.links.getD (i + 1 - 1) []).drop Party.kemBytes) := by
    simp only [Party.Committee.signed, Party.Committee.linkKey, Nat.add_sub_cancel, e1, e2, key i]
    exact ⟨l1 i, by rw [List.length_append, l2, l4], l3 i, by decide, l5 i _⟩
  have hc : c.Valid O := by
    refine ⟨le_rfl, le_rfl, le_rfl, (by decide : 3 ≤ 128), rfl, ?_, ?_, fun i hi => ?_⟩
    · simp [c, c₀, h1.eq_iff]
    · show [(ek 0 ++ s 0).take _, (ek 1 ++ s 1).take _, (ek 2 ++ s 2).take _].Nodup
      simp [key, h2.eq_iff]
    · have : i ∈ [1, 2, 3] := hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl
      exacts [entry 0 rfl rfl, entry 1 rfl rfl, entry 2 rfl rfl]
  have hv : Party.Task.Valid O ⟨.keygen, c, none, 0, 0, false, none⟩ :=
    ⟨hc, by simp, nofun, by simp, nofun, fun _ => ⟨rfl, rfl⟩, nofun⟩
  obtain ⟨x, hx, -⟩ := held_task _ hv ⟨rfl, rfl, rfl⟩ nofun (by simp) none .none
  exact ⟨x, _, hx, hv, rfl⟩
/-- ExpandA ends on the seed of the first published key of ML-DSA-65. -/
theorem ends : ∃ rho, Ends rho := by
  obtain ⟨pk, sk, e, -⟩ := Fips204.Witness.keyGens.2.1
  simp only [Fips204.keyGen, Fips204.keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨A, e, -⟩ := e
  generalize hs : Fips204.part _ 0 32 = s at e
  have l : s.length = 32 := by rw [← hs, Fips204.part, List.length_take, List.length_drop, Fips204.h_length]; rfl
  obtain ⟨rho, rfl⟩ : ∃ rho : Rho, List.ofFn rho = s := ⟨fun i => s.getD i 0, List.ext_getElem (by rw [List.length_ofFn, l]) fun i _ h => by
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h]⟩
  exact ⟨rho, Option.isSome_iff_exists.2 ⟨A, Fips204.expandA_keeps _ _ _ (by unfold Fips204.Bound.Le; decide) _ e⟩⟩
/-- Each share whose key expands, and each identity, has a Rust value. -/
theorem held [Ext] (rho : Rho) (h : Ends rho) (t : Vec 6 Fq) (s1 : Vec 5 Fq) :
    (∃ x m, ShareIs x m ∧ m.sharing.rho = rho ∧ m.sharing.t = t ∧ m.s1 = s1) ∧
    ∀ me : Party.Identity, me.vk.length = 2592 → me.sk.length = 4896 → me.coins.length = 32 → ∃ x, identity x me.fresh = me :=
  have z : (Party.zeros 64).length = 64 := List.length_replicate
  ⟨(held_share ⟨⟨rho, t, _⟩, _, 1, false, s1, _⟩ h z z (by decide : 1 < 2 ^ 32) z).elim fun x hx => ⟨x, _, hx, rfl, rfl, rfl⟩,
    fun me h1 h2 h3 => held_identity me (by omega) (by omega) h3⟩
/-- So some seed has a Rust key and a Rust share for all values of `t` and `s₁`. -/
theorem keyed [Ext] : ∃ rho, ∀ t s1, ∃ x m, ShareIs x m ∧ KeyIs x.sharing.key rho t ∧ m.s1 = s1 :=
  ends.imp fun rho h t s1 => let ⟨x, m, a, b, c, d⟩ := (held rho h t s1).1; ⟨x, m, a, b ▸ c ▸ a.sharing.1, d⟩
end Refine.Gyre.Witness
