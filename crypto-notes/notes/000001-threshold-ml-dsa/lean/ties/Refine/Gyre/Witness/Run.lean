import Refine.Gyre.Witness
import Refine.Gyre.Witness.Zero
import Refine.Gyre.Proof.Run
import Refine.Gyre.Proof.Task
import Gyre.Party.Proof.Lists
import Gyre.Party.Witness.HonestWin
/-! # Witnesses: honest runs of the code at 3 of 4 store a key and reach a signature -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Common gyre Rust Classical Polynomial
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Witness
open _root_.Gyre.Circuit (keyPrepare keyFinish)

/-- Four distinct keys of ML-DSA-87 sign the four texts of the runs. `Witness.Signed` meets this by runs in the kernel. -/
def Signers (vk sk : ℕ → Bytes) : Prop := ((upTo 4).map vk).Nodup ∧ ∀ i ∈ upTo 4,
  (∃ ξ, Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ξ = some (vk i, sk i)) ∧ ∀ p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/certificate"],
    (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used (sk i) (formatted (text p) (zeros 64)) (zeros 32)).isSome
/-- ML-DSA-87, and a key encapsulation with one secret. -/
def stock : Fixed := ⟨fun s => (s ++ zeros 1568).take 1568, fun _ => True, fun _ _ => some (zeros 1568, zeros 32), fun _ _ => some (zeros 32),
  fun s => (Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used s).getD (zeros 2592, zeros 4896), fun sk m rnd => if sk.length = Fips204.ml87.skLen then
    (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used sk m rnd).getD (zeros 4627) else zeros 4627,
  fun vk m σ => Fips204.verifyInternal Fips204.ml87 Fips204.real Mldsa.used vk m σ = some true⟩
theorem key_length (s : Bytes) : (stock.kemKey s).length = 1568 := by simp only [stock, zeros, List.length_take, List.length_append, List.length_replicate]; omega
theorem stock_ok : Stock stock := ⟨key_length, by rintro _ _ _ ⟨⟩; exact ⟨List.length_replicate, List.length_replicate⟩,
  by rintro _ _ _ ⟨⟩; exact List.length_replicate, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩
theorem signMu_length [gyre.Ext] {sk mu rnd σ : Bytes} (e : Fips204.signMu Fips204.ml87 Fips204.real Mldsa.used sk mu rnd = some σ) : σ.length = 4627 := by
  rw [Fips204.signMu] at e
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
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
  simp only [Fips204.sigEncode, List.length_append, Fips204.hintBitPack_length, List.length_flatMap,
    Fips204.bitPack_length, List.map_const', List.sum_replicate, Vector.length_toList, this]
  decide
theorem signed_length (sk m rnd : Bytes) : (stock.sign sk m rnd).length = 4627 := by
  simp only [stock]; split_ifs
  · cases e : Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used sk m rnd with
    | none => exact List.length_replicate
    | some σ => exact @signMu_length (calls (oracles stock (table 0))) _ _ _ _ e
  · exact List.length_replicate
/-- These functions meet the premises of the tie and of the claim on bytes together. -/
theorem joint (𝒜 : Adversary) (h : Bridge.Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) : Stock stock ∧
    (∀ s, (stock.keygen s).1.length < 2 ^ 32 ∧ (stock.keygen s).2.length < 2 ^ 32) ∧
    ∃ enc₀, Bridge.Premises setup stock enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := by
  have keys (s) : (stock.keygen s).1.length = 2592 ∧ (stock.keygen s).2.length = 4896 := by
    simp only [stock]
    cases e : Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used s with
    | none => exact ⟨List.length_replicate, List.length_replicate⟩
    | some k => exact ((Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used k.1 k.2).1 s e).imp_right (·.1)
  obtain ⟨e, he⟩ := Bridge.encodes setup stock
  refine ⟨stock_ok, fun s => by have := keys s; omega, e, he, Party.Witness.ok false, coded, by decide, by decide,
    ⟨fun _ => ⟨key_length _, trivial⟩, fun _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate⟩,
      fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩, fun s => (keys _).1, fun _ _ _ _ => signed_length ..⟩, h, by norm_num, ?_, ?_, le_rfl⟩
  · show 2 ^ 128 + 256 * (4 + 2) ^ 2 * (2 ^ 60 + 2 ^ 40) ≤ 2 ^ 250; norm_num
  · show (4 + 140) * (2 ^ 44 + 2 ^ 40) ≤ 2 ^ 250; norm_num
variable (τ : ℕ → Fq) {vk sk : ℕ → Bytes}
abbrev field : Oracles := oracles stock (table τ)
theorem blank (l : Label) (h : l = .digest ∨ l = .signCoins) (b : Bytes) : (table τ).at l b = default := by
  unfold Table.at; split_ifs
  · rcases h with rfl | rfl <;> rfl
  · rfl
theorem digest_zero (k b) : (field τ).digest k b = zeros 64 := by
  simp only [oracles, blank τ _ (.inl rfl)]; exact List.ofFn_const ..
theorem coins_zero (a b c d) : (field τ).signCoins a b c d = zeros 32 := by
  simp only [oracles, blank τ _ (.inr rfl)]; exact congrArg (List.take 32) (List.ofFn_const 64 0)
theorem sound' : Party.Sound (field τ) := have a := answers stock_ok (table τ)
  { Party.Witness.sound τ with kem := fun s _ => ⟨trivial, key_length s⟩, sig := fun _ _ _ _ => (@sign_length (calls _) _ a ..).le }
def who (vk sk : ℕ → Bytes) (i : ℕ) : Identity := if i ∈ upTo 4 then ⟨vk i, sk i, zeros 32, []⟩ else ⟨[], [], zeros 32, []⟩
theorem signs_text (h : Signers vk sk) {i} (hi : i ∈ upTo 4) {p} (hp : p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/certificate"]) (r : Bytes) :
    (field τ).verify (vk i) (text p) (zeros 64) (Identity.sign (field τ) { who vk sk i with fresh := r } p (zeros 64)) := by
  obtain ⟨⟨ξ, e⟩, s⟩ := h.2 i hi
  obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (s p hp)
  obtain ⟨c1, c2⟩ := Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used (vk i) (sk i)
  obtain ⟨-, l, pr⟩ := c1 ξ e
  have few : (text p).length ≤ 255 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide
  rw [Identity.sign, coins_zero]
  simp only [who, if_pos hi, oracles, if_pos few, stock, if_pos l, eσ, Option.getD_some]
  exact ⟨few, (c2 l pr _ _ [] [] σ).2.1 eσ⟩
def ek (i : ℕ) : Bytes := stock.kemKey (List.replicate 64 (byte i))
theorem ek_length (i) : (ek i).length = kemBytes := key_length _
def board (vk sk : ℕ → Bytes) : Committee := ⟨1, 3, zeros 32, zeros 64, zeros 64, (upTo 4).map vk,
  (upTo 4).map fun i => ek i ++ (who vk sk i).sign (field τ) "gyre/link" (zeros 64)⟩
theorem board_key {i} (hi : i ∈ upTo 4) : (board τ vk sk).keys.getD (i - 1) [] = vk i ∧ (board τ vk sk).linkKey i = ek i ∧
    (board τ vk sk).links.getD (i - 1) [] = ek i ++ (who vk sk i).sign (field τ) "gyre/link" (zeros 64) :=
  have l : (board τ vk sk).links.getD (i - 1) [] = ek i ++ (who vk sk i).sign (field τ) "gyre/link" (zeros 64) :=
    Party.Witness.getD_upTo (fun i => ek i ++ (who vk sk i).sign (field τ) "gyre/link" (zeros 64)) hi _
  ⟨Party.Witness.getD_upTo _ hi _, by rw [Committee.linkKey, l, List.take_left' (ek_length i)], l⟩
theorem sign_len (me : Identity) (p w) : (me.sign (field τ) p w).length = 4627 :=
  @identity_sign_length (calls _) _ (answers stock_ok (table τ)) ..
theorem board_valid (h : Signers vk sk) : (board τ vk sk).Valid (field τ) := by
  refine ⟨le_rfl, le_rfl, (by decide : 3 ≤ 4), (by decide : 4 ≤ 128), rfl, h.1, (List.nodup_range' ..).map_on fun i hi j hj e => byte_inj hi hj ?_, fun i hi => ?_⟩
  · rw [(board_key τ hi).2.1, (board_key τ hj).2.1] at e
    exact (List.cons.inj (show byte i :: _ = byte j :: _ from e)).1
  obtain ⟨k1, k2, k3⟩ := board_key τ (vk := vk) (sk := sk) hi
  obtain ⟨ξ, e⟩ := (h.2 i hi).1
  refine ⟨k1 ▸ ((Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used _ _).1 ξ e).1,
    by rw [k3, List.length_append, sign_len, ek_length], trivial, ?_⟩
  rw [Committee.signed, k1, k3, List.drop_left' (ek_length i), digest_zero]
  exact signs_text τ h hi (by simp) (who vk sk i).fresh
theorem works' (h : Signers vk sk) {x : Task} (e : x.who = board τ vk sk) {i} (hi : i ∈ upTo 4) {p}
    (hp : p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/certificate"]) (k b) : Works (field τ) x (who vk sk) link fresh i p ((field τ).digest k b) := fun _ => by
  rw [digest_zero]
  exact ⟨by rw [Committee.signed, e, (board_key τ hi).1]; exact signs_text τ h hi hp _, sign_len ..⟩
theorem zero_same : ∀ (P : Engine.Plan Fq) (V : Bytes), Zero (field τ) V P ↔ Zero (world τ) V P
  | .sum v k, _ => zero_same (k v) _
  | .coin _, _ => or_congr_right (zero_same _ _)
  | .echo _, _ | .show .., _ | .tell .., _ | .lock _, _ | .ask _, _ | .store .., _ | .stop, _ => Iff.rfl
theorem committed' (h : Signers vk sk) {x : Task} (e : x.who = board τ vk sk) (v : x.Valid (field τ)) :
    Committed (field τ) x (who vk sk) link fresh := by
  refine ⟨v, ⟨.refl _, by rw [e]; simp [board, Committee.all, upTo]⟩, fun i hi => ?_, fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate, rfl⟩, fun i hi => works' τ h e (by rwa [e] at hi) (by simp) _ _⟩
  rw [e] at hi ⊢
  exact ⟨by rw [(board_key τ hi).1, who, if_pos (show i ∈ upTo 4 from hi)], by rw [(board_key τ hi).2.1]; exact congrArg stock.kemKey (kemSeed_eq τ hi)⟩
theorem held_who (h : Signers vk sk) (i : ℕ) : ∃ a, identity a [] = who vk sk i := by
  have := held_identity (who vk sk i) ?_ ?_ (by unfold who; split_ifs <;> exact List.length_replicate)
  · rwa [show (who vk sk i).fresh = [] by unfold who; split_ifs <;> rfl] at this
  all_goals
    unfold who; split_ifs with hi
    · obtain ⟨ξ, e⟩ := (h.2 i hi).1
      have := (Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used _ _).1 ξ e
      first | exact this.1.trans_lt (by decide) | exact this.2.1.trans_lt (by decide)
    · decide
/-- A member of the code after its join and deliveries that returned, with new shares taken between them. -/
inductive Reached [gyre.Ext] (id : task.Identity) : member.Member → Prop
  | join task i link fresh x hello : member.Member.join id task i link .Nothing fresh = .ok (some (x, hello)) → Reached id x
  | step x b r x' : Reached id x → member.Member.step x (some id) b = .ok (r, x') → Reached id x'
  | take x s x' : Reached id x → online.Member.take_share x .Nothing = .ok (s, x') → Reached id x'
theorem reached [gyre.Ext] (hW : Words64) {O R dec asm} (S : Simulates O R) (me : ℕ → task.Identity) (i : ℕ) : ∀ n c (xs : ℕ → Member),
    (xs i).Lists (Run.ids me i) → (∃ x, Reached (me i) x ∧ R true x (xs i)) → ∃ x, Reached (me i) x ∧ R true x ((drive O H E Ends dec asm (Run.ids me) n c xs).2.2 i)
  | 0, _, _, _, h => h
  | n + 1, c, xs, hl, ⟨x, h1, h2⟩ => by
    have hl' : Member.Lists { xs i with stored := none } (Run.ids me i) := hl
    have next : ((Party.round O H E Ends dec asm (Run.ids me) c xs).2.2 i).Lists (Run.ids me i) := by
      rcases round_member (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := asm) (Run.ids me) c xs i with e | ⟨b, -, e⟩ <;> rw [e]
      exacts [hl, hl'.step _ _]
    have : ∃ x, Reached (me i) x ∧ R true x ((Party.round O H E Ends dec asm (Run.ids me) c xs).2.2 i) := by
      rcases round_member (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := asm) (Run.ids me) c xs i with e | ⟨b, hb, e⟩
      · exact ⟨x, h1, e ▸ h2⟩
      · obtain ⟨s, rfl⟩ := held_slice b (by have := links_max hW; omega)
        obtain ⟨⟨t, x₁⟩, e₁, -, r₁⟩ := WP.spec_imp_exists (S.take true x _ none none h2 .none)
        obtain ⟨⟨o, x₂⟩, e₂, -, r₂⟩ := WP.spec_imp_exists (S.step true x₁ _ (some (me i)) s r₁ nofun)
        rw [Option.map_some, stepOwn_some (show Member.Lists ((xs i).takeShare none).2 (identity (me i) []) from hl)] at r₂
        exact ⟨x₂, .step _ _ _ _ (.take _ _ _ h1 e₁) e₂, e ▸ r₂⟩
    rw [drive]; split
    · next c' xs' e => rw [e] at this next; exact reached hW S me i n c' xs' next this
    · exact this
attribute [local irreducible] keyPrepare keyFinish in
/-- Four members of the code join, answer the coordinator of the specification, and give their callers shares of one key. -/
theorem stores_once (hW : Words64) (hM : ∀ [gyre.Ext] O, Answers O → Members O) (h : Signers vk sk) :
    ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧ ∃ g : Sharing, ∀ i ∈ [1, 2, 3, 4], ∃ id x a σ x', Reached id x ∧
      online.Member.take_share x .Nothing = .ok (some (a, σ), x') ∧ SharingIs a.sharing g ∧ a.party.val = i := by
  obtain ⟨rho, hE⟩ := ends
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  let k : Circuit.KeyDraw := (0, 0, rho)
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let τ (t : ℕ) : Fq := Circuit.nth (Ψ (κ₀, k)).1 (t - 2944)
  let x : Task := ⟨.keygen, board τ vk sk, none, 0, 0, false, none⟩
  have v : x.Valid (field τ) := ⟨board_valid τ h, by simp [x], by simp [x], by simp [x], by simp [x], fun _ => ⟨rfl, rfl⟩, nofun⟩
  let X₀ := calls (field τ)
  have hA : Answers (field τ) := answers stock_ok (table τ)
  obtain ⟨R, S⟩ := hM _ hA
  choose me eme using held_who h
  obtain ⟨task, ht, -⟩ := held_task x v ⟨List.length_replicate, List.length_replicate, List.length_replicate⟩ nofun (by simp [x]) none .none
  obtain ⟨c, xs, st, hl, q⟩ := generates (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) x _ link fresh _ (sound' τ) keeps rfl
    (committed' τ h rfl v)
  obtain ⟨b1, b2, b3⟩ := start_batch (sound' τ) st
  replace hl : c.batch.listed = upTo 4 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, -, q⟩ := (q fun i hi => works' τ h rfl (hl ▸ hi) (by simp) _ _).resolve_left fun e =>
    not_zero τ _ _ (.inr (not_coin (shape_keygen E _).1)) ((zero_same τ _ _).1 e)
  have e' : (fun t : Fin 11544 => Party.clear (field τ) x link fresh c.batch (2944 + t)) = (Ψ (κ₀, k)).1 := funext fun t => by
    refine (clear_eq τ x (t := 2944 + t) hl b2 b1 (by omega) (by omega)).trans ?_
    simp only [τ, Nat.add_sub_cancel_left, Circuit.nth, dif_pos t.2]
  obtain ⟨μ, hk, hr⟩ : ∃ μ, (keyPrepare (Ψ (κ₀, k)).1).run.2 = some μ ∧ (keyFinish E μ).run.2.1 = rho := ⟨_, hk, by rw [hf E k]⟩
  rw [e', hk] at q
  dsimp only at q
  rw [if_pos (hr.symm ▸ hE), hl] at q
  obtain ⟨-, g, -, -, ⟨P, -, hP⟩, -⟩ := q
  refine ⟨X₀, _, hA, g, fun i hi => ?_⟩
  obtain ⟨u, rfl⟩ := held_u32 i (by have := (mem_upTo.1 (show i ∈ upTo 4 from hi)).2; omega)
  obtain ⟨lk, el⟩ := held_array 64#usize (link u.val) (List.length_ofFn ..)
  obtain ⟨fr, ef⟩ := held_array 64#usize (fresh u.val) (List.length_ofFn ..)
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (S.join (me u.val) task x u lk none none fr ht .none)
  rw [eme, el, ef, joinOwn_none] at hr
  have first : ∃ y, join (field τ) (who vk sk u.val) x u.val (link u.val) none (fresh u.val) = some y ∧ xs u.val = y.1 := start_member st hi
  obtain ⟨y, ey, ex⟩ := first
  rw [ey] at hr
  cases hr with
  | some p =>
  obtain ⟨z, z1, z2⟩ := reached hW (dec := decoder) (asm := assemble) S me u.val n c xs
    (by rw [ex, Run.ids, eme]; exact lists_join ey) ⟨_, .join _ _ _ _ _ _ er, ex ▸ p.1⟩
  rw [show Run.ids me = who vk sk from funext eme] at z2
  obtain ⟨⟨s, z'⟩, es, hs, -⟩ := WP.spec_imp_exists (S.take true z _ none none z2 .none)
  obtain ⟨w, ew, e⟩ := Option.map_eq_some_iff.1 (hP _ hi)
  generalize (drive (field τ) H E Ends decoder assemble (who vk sk) n c xs).2.2 u.val = Y at hs ew
  replace hs : Option.Rel (fun a b => ShareIs a.1 b.1 ∧ bytes a.2.val = b.2) s Y.stored := hs
  rw [ew] at hs
  cases hs with
  | some p => exact ⟨_, z, _, _, z', z1, es, by have := p.1.sharing; rwa [e] at this, by have := p.1.party; rwa [e] at this⟩
/-- The task signs under the key of the draw `k`, and members 1 to 4 hold, under that key, their points of one sharing of its `s₁` of
degree 1. Their links decapsulate and their hellos verify. These are premises of `Run.Signs`. -/
def Shared (O : Oracles) (k : Circuit.KeyDraw) (me : ℕ → task.Identity) (task : task.Task) (link fresh : ℕ → Array U8 64#usize)
    (held : ℕ → Option gyre.task.Share) : Prop := ∃ (x : Task) (g : Sharing) (P : Fin 1280 → Fq[X]),
  TaskIs task x ∧ x.kind = .sign ∧ x.sharing = some g ∧ g.rho = k.2.2 ∧ g.t = image (E k.2.2) k.key ∧ Party.Sound O ∧
  Committed O x (Run.ids me) (Run.seeds link) (Run.seeds fresh) [1, 2, 3, 4] ∧
  (∀ j, (P j).natDegree = 1 ∧ (P j).eval 0 = modq k.key.1 j) ∧
  ∀ i ∈ [1, 2, 3, 4], ∃ a ∈ held i, ShareIs a ⟨g, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), Run.seeds link i⟩
attribute [local irreducible] Circuit.finish Circuit.prepare
/-- Four parties that share any short key lock a batch of the code with short masks, take an approved message and sign it. The
signature passes Verify of FIPS 204 if SampleInBall ends on its `c~`. -/
theorem signs_once (hS : ∀ [gyre.Ext] O, Answers O → Run.Signs O) (h : Signers vk sk) {k : Circuit.KeyDraw} (hE : Ends k.2.2) (ctx m : Slice U8)
    (hc : ctx.val.length ≤ 255) (hm : m.val.length < 2 ^ 31) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh held, task.committee.t.val = 3 ∧ task.committee.keys.val.length = 4 ∧
      (task.form = .Short ∧ Shared O k me task link fresh held) ∧ (∃ a ∈ task.sharing, KeyIs a.key k.2.2 (image (E k.2.2) k.key)) ∧ ∃ (σ : Sig) (n n' : ℕ),
      let pk := PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key); let M := formatted (bytes ctx.val) (bytes m.val)
      σ.ct = take 48 (H (take 64 (H (take 64 (H pk.encode) ++ M)) ++ w1Encode 0)) ∧
      Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk M σ) = 1 ∧
      ∃ s ∈ Run.start me task link fresh held [1, 2, 3, 4], ∃ y ∈ Run.drive me n s, y.1 = .Ready ∧ ∃ z ∈ Run.ask y.2 ctx m, z.1 = true ∧
        ∃ e ∈ Run.drive me n' z.2, (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome → ∃ b k, e.1 = .Signature b k ∧
          Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk.encode M (bytes b.val) = some true := by
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  let rho := k.2.2
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let g : Sharing := ⟨rho, image (E rho) k.key, zeros 64⟩
  obtain ⟨τ', r, σ, h1, h2, hct⟩ := signs_zero H (E rho) k (muOf H E g (formatted (bytes ctx.val) (bytes m.val)))
  let τ (t : ℕ) : Fq := Circuit.nth τ' (t - 2944)
  let x : Task := ⟨.sign, board τ vk sk, some g, 1, 1, false, none⟩
  have v : x.Valid (field τ) := ⟨board_valid τ h, by simp [x], by simp [x], by simp [x], by simp [x], nofun, fun _ => by simp [x]⟩
  have hC := committed' τ h rfl v
  let P (j : Fin 1280) : Fq[X] := X + C (k.material.s1 j)
  let X₀ := calls (field τ)
  have hA : Answers (field τ) := answers stock_ok (table τ)
  have z64 : (zeros 64).length = 64 := List.length_replicate
  choose me eme using held_who h
  choose lk elk using fun i => held_array 64#usize (link i) (List.length_ofFn ..)
  choose fr efr using fun i => held_array 64#usize (fresh i) (List.length_ofFn ..)
  obtain ⟨g', eg⟩ := held_sharing g hE z64
  obtain ⟨task, ht, et⟩ := held_task x v ⟨List.length_replicate, z64, List.length_replicate⟩ nofun (by simp [x]) (some g') (.some eg)
  have sh : ∀ i, i ∈ upTo 4 → ∃ a, ShareIs a ⟨g, x.who.name (field τ), i, false, fun j => (P j).eval (i : Fq), link i⟩ := fun i hi =>
    held_share _ hE z64 ((sound' τ).long.1 ..) (by have := (mem_upTo.1 hi).2; dsimp only; omega) (List.length_ofFn ..)
  choose held eh using sh
  obtain ⟨dec, hs⟩ := hS (field τ) hA
  have hs := hs me task x lk fr (fun i => if hi : i ∈ upTo 4 then some (held i hi) else none) (upTo 4) g (Ψ (κ₀, k)).1 k.material P ctx m
  dsimp only at hs
  rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr] at hs
  obtain ⟨c', xs, st, hl, s, es, q⟩ := hs ht (sound' τ) rfl rfl hC (fun i hi => by rw [dif_pos hi]; exact .some (eh i hi)) hc hm hk (hf E k)
    fun j => ⟨(natDegree_X_add_C _).le, by simp [P]⟩
  obtain ⟨b1, b2, b3⟩ := start_batch (sound' τ) st
  replace hl : c'.batch.listed = upTo 4 := hl
  have len : c'.batch.len = 46690 := by
    rw [b3, hl]
    show (2944 + 1 * 137077) ⌈/⌉ ((if Kind.sign = .sign then 4 else 3) - 1) + 16 = 46690
    simp [Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨n, -, y, ey, y1, z, ez, z1, z2⟩ := (q fun i hi => works' τ h rfl (hl ▸ hi) (by simp) _ _).resolve_left fun e =>
    not_zero τ _ _ (.inr (not_coin (shape_sign H x _ _ _ _ (by simp [x]) _).1)) ((zero_same τ _ _).1 e)
  have g1 : Gives (x.suite.prepare (E g.rho) τ') (some r) := (show Gives (Circuit.prepare _ τ') (some r) from h1)
  have g2 : Gives (x.suite.finish H (E g.rho) g.t k.material.s1 r (muOf H E g (formatted (bytes ctx.val) (bytes m.val)))) (some σ) :=
    (show Gives (Circuit.finish H _ _ (modq k.key.1) r _) (some σ) from h2)
  obtain ⟨w, hw⟩ := signed_some H E g2
  have one := ready_one (τ := Party.clear (field τ) x link fresh c'.batch) (fun i => by
    have hi : i.val < 137077 := i.2
    refine (clear_eq τ x (t := 2944 + i) hl b2 b1 (by omega) (by omega)).trans ?_
    simp only [τ, Nat.add_sub_cancel_left, Circuit.nth, dif_pos hi]
    rfl) g1
  rw [show x.attempts = 1 from rfl, one] at z1 z2
  obtain ⟨n', -, e, ee, z2⟩ := z2 (List.cons_ne_nil _ _)
  rw [show List.findSome? (signed H E x.suite g k.material.s1 (formatted (bytes ctx.val) (bytes m.val))) [r] = some (σ, w) from first_one hw] at z2
  obtain ⟨acc, ⟨t, -, ev⟩, ok⟩ := z2
  have short : task.form = .Short := by have := ht.wide; revert this; cases task.form <;> simp [x]
  have shared : Shared (field τ) k me task lk fr fun i => if hi : i ∈ upTo 4 then some (held i hi) else none := by
    unfold Shared
    rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr]
    exact ⟨x, g, P, ht, rfl, rfl, rfl, rfl, sound' τ, hC, fun j => ⟨natDegree_X_add_C _, by simp [P, Circuit.KeyDraw.material]⟩,
      fun i hi => ⟨held i hi, dif_pos (show i ∈ upTo 4 from hi), eh i hi⟩⟩
  refine ⟨X₀, _, hA, me, task, lk, fr, _, (congrArg (·.T) ht.who).symm, by simpa [committee, strings, x, board, upTo] using (congrArg (·.keys.length) ht.who).symm,
    ⟨short, shared⟩, ⟨g', et, eg.1⟩, σ, n, n', hct, acc, s, es, y, ey, by revert y1; cases y.1 <;> simp [EventIs], z, ez, z1.2 (List.cons_ne_nil _ _), e, ee, fun hb => ?_⟩
  obtain ⟨b, eb, vb⟩ := ok hb
  rw [Option.mem_def.1 eb] at ev
  revert ev; cases e.1 <;> simp only [EventIs, Option.elim_some, false_imp_iff]
  exact fun ev => ⟨_, _, rfl, ev.1 ▸ vb⟩
end Refine.Gyre.Witness
