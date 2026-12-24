import Gyre.Party.Many.Witness.Named
import Gyre.Party.Many.Witness.Plot
import Gyre.Party.Many.Witness.Tapes
import Gyre.Party.Many.Witness.World
/-! # A toy world in which a key is made at 3 of 4, moves to a record at 5 of 6 and signs there -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
open Gyre.Party.Witness (toy decoder dealt)

/-- The table of the toy world with two records, with a tape for each record. The seeds and keys of a dealer repeat the byte of its link seed, and this byte picks
the points that it deals. -/
def tables (τ : (ℕ → Fq) × (ℕ → Fq)) : Table
  | (.batchSeed, b) | (.sessionSeed, b) | (.dealtKey, b) => fun _ => b.1.getD 0 0
  | (.points, b) => fun r => let a := (b.1.getD 0 0).val; if a ≤ 4 then dealt τ.1 a r else dealt τ.2 (a - 4) r
  | x => table x
/-- The parties, seeds and records of `cast` under this table. -/
abbrev signer (τ : (ℕ → Fq) × (ℕ → Fq)) (w : Bool) : Cast := { cast w with g := tables τ }
variable {τ : (ℕ → Fq) × (ℕ → Fq)} {w : Bool} {name : Bytes}
abbrev field (τ : (ℕ → Fq) × (ℕ → Fq)) : Oracles := oracles toy (tables τ)

theorem field_sound : Sound (field τ) := Party.Witness.sound_oracles _
  (fun s h => ⟨trivial, by simp only [toy, zeros, h, List.length_append, List.length_replicate]⟩) (fun _ _ _ => (List.length_replicate ..).le) _
theorem field_works {x me link fresh} (i : ℕ) (purpose : String) (h : (text purpose).length ≤ 255) (what : Bytes) :
    Works (field τ) x me link fresh i purpose what := fun _ =>
  ⟨⟨h, trivial⟩, by simp only [Identity.sign, oracles, if_pos h, toy, zeros, List.length_replicate]⟩
theorem field_digest : (field τ).digest = world.digest := rfl
theorem field_purpose (c : Committee) : c.purpose (field τ) = c.purpose world := by simp only [Committee.purpose, field_digest]
theorem field_name (c : Committee) : c.name (field τ) = c.name world := by simp only [Committee.name, field_purpose, field_digest]
theorem field_lucky (V : Bytes) (l : V.length = 64) : (field τ).challenge V ≠ 0 := fun e => by
  have := congrFun e 0
  simp [oracles, Table.at, l, tables, table, Party.Witness.table, Circuit.nth] at this
theorem field_valid {c : Committee} (h : c.Valid world) : c.Valid (field τ) :=
  let ⟨a, b, c, d, e, f, g, h⟩ := h
  ⟨a, b, c, d, e, f, g, fun i hi => ⟨(h i hi).1, (h i hi).2.1, trivial, (h i hi).2.2.2.1, trivial⟩⟩
theorem committed₁ {x : Task} (h : x.who = first) (v : x.Valid (field τ)) :
    Committed (field τ) x (signer τ w).me (fun i => (signer τ w).link ((signer τ w).slot₁ i)) Cast.fresh (upTo 4) := by
  refine ⟨v, ⟨h ▸ .refl _, by rw [h]; decide⟩, fun i hi => ?_, fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i _ => field_works i _ (by decide) _⟩
  have := mem_upTo.1 hi
  refine ⟨h ▸ vk₁ (w := w) hi [], Eq.trans (b := world.kemKey (world.linkKemSeed ((cast w).link ((cast w).slot₁ i)))) rfl ?_⟩
  rw [h, slot₁ hi, key_eq (by omega), Party.Witness.linkKey_eq hi, show i - 1 + 1 = i by omega]
theorem key₂ {j : ℕ} (hj : j ∈ upTo 5) : (field τ).kemKey ((field τ).linkKemSeed ((signer τ w).link ((signer τ w).slot₂ j))) = (second name).linkKey j := by
  have := mem_upTo.1 hj
  refine Eq.trans (b := world.kemKey (world.linkKemSeed ((cast w).link ((cast w).slot₂ j)))) rfl ?_
  rw [slot₂ hj, key_eq (by omega), linkKey₂ (mem_upTo.2 (by omega)), if_neg (by omega)]
theorem committed₂ {x : Task} (h : x.who = second name) (v : x.Valid (field τ)) :
    Committed (field τ) x (signer τ w).you (signer τ w).link₂ Cast.fresh (upTo 5) :=
  ⟨v, ⟨h ▸ (show (upTo 5).Sublist (upTo 6) by decide), by rw [h]; exact le_rfl⟩, fun _ hi => h ▸ ⟨vk₂ (w := w) hi [], key₂ hi⟩,
    fun _ _ _ _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i _ => field_works i _ (by decide) _⟩
theorem name_eq {p} {c : Committee} (h : Formed p c) : c.name world = List.replicate 64 (c.label.getD 0 0) := by
  have len : (c.all.flatMap c.linkKey).length ≤ 128 * kemBytes := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ kemBytes fun x hx => ?_).trans ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact List.length_take_le ..
    · simpa [Committee.all, upTo] using h.2.2.2.2.2.1
  rw [Committee.name, purpose_eq h, digest_eq (by simp only [List.length_append, List.length_replicate, kemBytes] at len ⊢; omega), if_neg (by decide)]
  rfl
theorem names (h : name.length = 64) : first.name world ≠ (second name).name world := fun e => by
  rw [name_eq (formed_first (w := false)), name_eq (formed_second (w := false) h)] at e
  exact absurd (List.cons.inj (show (0 : Fin 256) :: _ = 1 :: _ from e)).1 (by decide)
theorem field_sid {x : Task} (h : x.who = first) {b B} (hb : b.length < 2 ^ 62) (e : batchOf (field τ) x b = some B) :
    B.sid = List.replicate 64 ((x.name world).getD 0 0) := by
  obtain ⟨rest, e, len⟩ := batch_sid e
  have l : (x.name world).length = 64 := sound.long.1 ..
  rw [h, show first.T + first.f = 4 from rfl] at len
  rw [e, field_digest, show x.name (field τ) = x.name world from rfl,
    digest_eq (by rw [List.length_append, l]; simp only [helloHead] at len; omega), if_neg (by decide), List.getD_append _ _ _ _ (by omega)]
/-- All formatted messages have one digest. -/
theorem pass {ctx m : Bytes} (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31) (ap : ℕ → Bytes × Bytes)
    (h : ∀ j, (ap j).1.length ≤ 255 ∧ (ap j).2.length < 2 ^ 31) : (signer τ w).Pass ap (formatted ctx m) := fun j => by
  have one {a b : Bytes} (ha : a.length ≤ 255) (hb : b.length < 2 ^ 31) : world.digest 20 (formatted a b) = List.replicate 64 0 := by
    rw [digest_eq (by simp only [formatted, List.length_append, List.length_cons]; omega), if_neg (by decide)]; rfl
  exact ⟨(h j).1, (h j).2, (one (h j).1 (h j).2).trans (one hc hm).symm⟩

/-! ## Tapes -/
theorem points_eq {x : Task} {link fresh : ℕ → Bytes} {B : Batch} {i : ℕ} {a : Fin 256} (hl : link i = List.replicate 64 a) (hf : (fresh i).length = 64)
    (hs : B.sid.length = 64) (l : ℕ) {r : ℕ} (hr : r < 2 ^ 25) : (field τ).points ((field τ).dealtKey (seedOf (field τ) x link fresh B i) B.sid i l) B.sid i l r =
      if a.val ≤ 4 then dealt τ.1 a.val r else dealt τ.2 (a.val - 4) r := by
  have ln : (x.name (field τ)).length = 64 := field_sound.long.1 ..
  have e1 : (field τ).batchSeed (link i) (fresh i) (x.name (field τ)) = List.replicate 64 a := by
    generalize x.name (field τ) = n at ln
    rw [hl]
    simp only [oracles, Table.at]
    rw [dif_pos (by simp [hf, ln])]
    exact List.ofFn_const ..
  have e2 : seedOf (field τ) x link fresh B i = List.replicate 32 a := by
    rw [seedOf, e1]
    simp only [oracles, Table.at]
    rw [dif_pos (by simp [hs, length_word])]
    exact congrArg (List.take 32) (List.ofFn_const 64 a)
  have e3 : (field τ).dealtKey (List.replicate 32 a) B.sid i l = List.replicate 32 a := by
    simp only [oracles, Table.at]
    rw [dif_pos (by simp [hs, length_word])]
    exact congrArg (List.take 32) (List.ofFn_const 64 a)
  rw [e2, e3]
  simp only [oracles, Table.at]
  rw [dif_pos (by simp [hs, length_word]), Circuit.nth, dif_pos hr]
  rfl
theorem dealt_sum (τ : ℕ → Fq) (t : ℕ) : ([1, 2, 3].map fun i : ℕ => (i : Fq) ^ (t % 3) * dealt τ i (t / 3)).sum = τ t := by
  have two : (2 : Fq) * 2⁻¹ = 1 := mul_inv_cancel₀ (by decide)
  have e : τ t = τ (3 * (t / 3) + t % 3) := by rw [Nat.div_add_mod]
  rw [e]
  generalize t / 3 = r
  obtain h | h | h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  all_goals simp [h, dealt]
  · linear_combination (τ (3 * r + 2) - 3 * τ (3 * r + 1)) * two
  · linear_combination 2 * (τ (3 * r + 2) - 3 * τ (3 * r + 1)) * two
  · linear_combination 5 * (τ (3 * r + 2) - 3 * τ (3 * r + 1)) * two
/-- A batch of the first record extracts the first tape, and a batch of the five honest members of the second record the second one. -/
theorem clear₁ (x : Task) {B : Batch} (hl : B.listed = upTo 4) (hf : B.f = 1) (hs : B.sid.length = 64) (few : B.len ≤ 2 ^ 25) {t : ℕ} (ht : t / 3 < B.len) :
    clear (field τ) x (fun i => (signer τ w).link ((signer τ w).slot₁ i)) Cast.fresh B t = τ.1 t := by
  have nd : B.listed.Nodup := hl ▸ List.nodup_range' ..
  rw [clear_const (pts := dealt τ.1) nd (fun i hi => by have := mem_upTo.1 (hl ▸ hi); omega) (fun i => seeded_ne nd (by rw [hl]; decide))
    (fun i hi l r hr => ?_) (by rwa [hl, hf]), hl, hf, ← dealt_sum τ.1 t]
  · show ([1, 2, 3, 4].map fun i : ℕ => (i : Fq) ^ (t % 3) * dealt τ.1 i (t / 3)).sum = _
    simp [show dealt τ.1 4 (t / 3) = 0 from rfl]
  rw [hl] at hi
  have := mem_upTo.1 hi
  rw [points_eq (a := byte i) (by
    show (cast w).link ((cast w).slot₁ i) = _
    rw [slot₁ hi, link_eq (by omega), show i - 1 + 1 = i by omega]) List.length_ofFn hs l (by omega), val_byte (by omega), if_pos this.2]
theorem clear₂ (x : Task) {B : Batch} (hl : B.listed = upTo 5) (hf : B.f = 2) (hs : B.sid.length = 64) (few : B.len ≤ 2 ^ 25) {t : ℕ} (ht : t / 3 < B.len) :
    clear (field τ) x (signer τ w).link₂ Cast.fresh B t = τ.2 t := by
  have nd : B.listed.Nodup := hl ▸ List.nodup_range' ..
  rw [clear_const (pts := dealt τ.2) nd (fun i hi => by have := mem_upTo.1 (hl ▸ hi); omega) (fun i => seeded_ne nd (by rw [hl]; decide))
    (fun i hi l r hr => ?_) (by rwa [hl, hf]), hl, hf, ← dealt_sum τ.2 t]
  · show ([1, 2, 3, 4, 5].map fun i : ℕ => (i : Fq) ^ (t % 3) * dealt τ.2 i (t / 3)).sum = _
    simp [show dealt τ.2 4 (t / 3) = 0 from rfl, show dealt τ.2 5 (t / 3) = 0 from rfl]
  rw [hl] at hi
  have := mem_upTo.1 hi
  rw [points_eq (a := byte (i + 3 + 1)) (by
    show (cast w).link ((cast w).slot₂ i) = _
    rw [slot₂ hi, link_eq (by omega)]) List.length_ofFn hs l (by omega), val_byte (by omega), if_neg (by omega), show i + 3 + 1 - 4 = i by omega]

/-! ## The runs -/
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop}
attribute [local irreducible] Circuit.keyPrepare Circuit.keyFinish in
/-- The four members of the first record make the key that the first tape holds, and store their shares. -/
theorem makes_key {k : Circuit.KeyDraw} (hE : Ends k.2.2) (hk : (Circuit.keyPrepare fun t => τ.1 (2944 + t)).run.2 = some k.material) (w : Bool) : let W := signer τ w
    ∃ old P, (old.rho = k.2.2 ∧ old.t = image (E k.2.2) k.key ∧ old.name.length = 64 ∧ ∀ t, (P t).natDegree ≤ 1 ∧ (P t).eval 0 = modq k.key.1 t) ∧
    ∃ c xs, ∃ n ≤ 27, start W.O (W.x₁ w) W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (fun _ => none) W.here₁ = some (c, xs) ∧
      ∀ i ∈ W.here₁, ((W.run H E Ends n c xs).2.2 i).stored.map (·.1) = some (W.share w old P i) := by
  intro W
  have v : (W.x₁ w).Valid (field τ) := ⟨field_valid valid_first, by simp [Cast.x₁, Job.task], nofun, by simp [Cast.x₁, Job.task], nofun, fun _ => ⟨rfl, rfl⟩, nofun⟩
  obtain ⟨c, xs, st, hl, h⟩ := generates (O := field τ) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := fun _ _ _ _ => none) (W.x₁ w) W.me _ _ _
    field_sound Party.Witness.keeps rfl (committed₁ rfl v)
  obtain ⟨b1, b2, b3⟩ := Party.Witness.start_batch field_sound st
  replace hl : c.batch.listed = upTo 4 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, hn, h⟩ := (h fun i _ => field_works i _ (by decide) _).resolve_left fun z =>
    absurd (zero_same (O := field τ) (O' := Party.Witness.world 0) rfl rfl _ _ z)
      (Party.Witness.not_zero _ _ _ (.inr (Party.Witness.not_coin (shape_keygen E _).1)))
  have e' : (fun t : Fin 11544 => clear (field τ) (W.x₁ w) (fun i => W.link (W.slot₁ i)) Cast.fresh c.batch (2944 + t)) = fun t : Fin 11544 => τ.1 (2944 + t.val) :=
    funext fun t => clear₁ _ hl b2 b1 (by omega) (by omega)
  have hf := Circuit.Main.generates.2 E k
  obtain ⟨μ, hμ, e1, e2, e3⟩ : ∃ μ, (Circuit.keyPrepare fun t => τ.1 (2944 + t)).run.2 = some μ ∧ (Circuit.keyFinish E μ).run.2.1 = k.2.2 ∧
    (Circuit.keyFinish E μ).run.2.2 = image (E k.2.2) k.key ∧ μ.s1 = modq k.key.1 := ⟨_, hk, by rw [hf], by rw [hf], rfl⟩
  rw [e', hμ] at h
  dsimp only at h
  rw [if_pos (e1.symm ▸ hE), hl] at h
  obtain ⟨-, s, h1, h2, ⟨P, low, hP⟩, -⟩ := h
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 (hP 1 (by decide))
  have nm := stored_named (O := field τ) field_sound.long.1 rfl st (i := 1) (by decide : 1 ∈ upTo 4) y hy
  rw [ey] at nm
  exact ⟨s, P, ⟨h1.trans e1, h2.trans e2, nm, fun t => ⟨(low t).1, e3 ▸ (low t).2⟩⟩, c, xs, n, hn, st, hP⟩
/-- They hand the key on. Each honest member of the second record takes a share of the same secret from its parcel, under a new name. -/
theorem moves_on (Ends : Rho → Prop) (w : Bool) (s : Sharing) (P : Fin 1280 → Fq[X]) (hs : s.name.length = 64) (hP : ∀ t, (P t).natDegree ≤ 1) : let W := signer τ w
    ∃ new : Sharing, ∃ Q : Fin 1280 → Fq[X], (new.name ≠ s.name ∧ new.rho = s.rho ∧ new.t = s.t ∧ ∀ t, (Q t).natDegree ≤ 2 ∧ (Q t).eval 0 = (P t).eval 0) ∧
    ∃ c xs, start W.O (W.x₂ w s) W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (fun i => some (W.share w s P i)) W.here₁ = some (c, xs) ∧
    (W.run H E Ends 4 c xs).1 = .gifts ∧ ∀ j ∈ W.here₂, ∃ b, (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels ∧
      128 ≤ b.length ∧ b.length < 2 ^ 62 ∧ made W.O (b.take 64) (cut b 64 64) s.rho s.t = new ∧
      ∃ y, receive W.O W.dec (identity W.κ W.ids (W.a₂ j) (List.ofFn (0 : Seed))) (W.x₂ w s) j (W.link (W.slot₂ j)) none b = .ok y ∧
        y.1.s1 = fun t => (Q t).eval (j : Fq) := by
  intro W
  have v : (W.x₂ w s).Valid (field τ) := ⟨field_valid valid_first, by simp [Cast.x₂, Job.task], by rintro _ ⟨⟩; exact ⟨field_valid (valid_second _), rfl⟩,
    by simp [Cast.x₂, Job.task], by rintro _ ⟨⟩ _ ⟨⟩; rfl, nofun, nofun⟩
  obtain ⟨c, xs, st, -, h⟩ := reshares (O := field τ) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := fun _ _ _ _ => none) (W.x₂ w s) W.me _ _ _ s
    (second s.name) P field_sound rfl rfl rfl (committed₁ rfl v) hP fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩
  obtain ⟨h1, -, h2, ⟨Q, hQ, h3⟩, -⟩ := h (fun i _ => field_works i _ (by decide) _) fun i _ => field_works i _ (by decide) _
  have some (j) (hj : j ∈ upTo 5) : ∃ b, (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels := by
    have := mem_upTo.1 hj
    have hj' : j ∈ (second s.name).all := mem_upTo.2 (by show 0 < j ∧ j ≤ 6; omega)
    rw [← h2] at hj'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj'
    exact ⟨a.2, ha⟩
  have each := fun j (hj : j ∈ upTo 5) b (hb : (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels) v => received good rfl rfl
    (h3 (j, b) hb (identity W.κ W.ids (W.a₂ j) v) (W.link (W.slot₂ j)) (vk₂ (w := w) hj v) (key₂ hj) (by rintro _ _ _ ⟨⟩; rfl))
  refine ⟨made (field τ) c.batch.sid (W.run H E Ends 4 c xs).2.1.view s.rho s.t, Q, ⟨?_, rfl, rfl, fun t => (hQ t).2⟩, c, xs, st, h1, fun j hj => ?_⟩
  swap
  · obtain ⟨b, hb⟩ := some j hj
    have got := each j hj b hb
    exact ⟨b, hb, (got []).2.1, (got []).2.2.1, (got []).2.2.2.symm, _, (got _).1, rfl⟩
  obtain ⟨b, hb⟩ := some 1 (by decide)
  have got := each 1 (by decide) b hb
  obtain ⟨u, hu, short⟩ := lead_short (Party.Witness.start_lead st)
  have sid := field_sid (x := W.x₂ w s) rfl (short.trans_lt (by show 1 + (3 + 1) * (1 + (1632 + 4627)) < _; norm_num)) hu
  rw [show (W.x₂ w s).name world = _ from name₂ (w := w) hs] at sid
  have lv : (W.run H E Ends 4 c xs).2.1.view.length ≤ b.length := by
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb
    rw [← (Prod.mk.inj e).2, Lead.giftHead]
    simp only [List.length_append]; omega
  have lk : (keyName (field τ) s.rho s.t).length = 64 := field_sound.long.1 ..
  have : b.length < 2 ^ 62 := (got []).2.2.1
  intro e
  simp only [made] at e
  rw [field_digest, digest_eq (by simp only [List.length_append, sid, lk, List.length_replicate]; omega), if_neg (by decide), sid] at e
  have e := congrArg (·.getD 0 0) e
  exact absurd (add_eq_left.1 e) (by decide)
theorem seated_same {c here a} (h : (cast w).Seated c here a) : (signer τ w).Seated c here a :=
  ⟨h.formed, field_valid h.valid, h.fit, h.nodup, h.some, h.honest, h.all⟩
variable (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
attribute [local irreducible] Circuit.keyPrepare Circuit.keyFinish in
/-- For either width, each hash, each key on whose seed ExpandA ends and each message, some pair of tapes gives all that the run needs. -/
theorem plot (ha : ∀ pk ct z w, (assemble pk ct z w).isSome) (w : Bool) (k : Circuit.KeyDraw) (hE : Ends k.2.2) (M : Bytes) :
    ∃ τ old new P Q σ b, (signer τ w).Plot w H E Ends assemble k old new P Q M σ b := by
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  obtain ⟨τ₂, h₂⟩ := tape_signs H E w k M
  let τ : (ℕ → Fq) × (ℕ → Fq) := (fun t => Circuit.nth (Ψ (κ₀, k)).1 (t - 2944), fun t => τ₂ (t - 2944))
  have hk : (Circuit.keyPrepare fun t => τ.1 (2944 + t)).run.2 = some k.material := by
    rw [show (fun t : Fin 11544 => τ.1 (2944 + t)) = (Ψ (κ₀, k)).1 from funext fun t => by
      simp only [τ, Nat.add_sub_cancel_left, Circuit.nth, dif_pos t.2], hΨ, h₀]; rfl
  obtain ⟨old, P, ⟨o1, o2, o3, o4⟩, makes⟩ := makes_key H E hE hk w
  obtain ⟨new, Q, ⟨n1, n2, n3, n4⟩, moves⟩ := moves_on (τ := τ) H E Ends w old P o3 fun t => (o4 t).1
  have g := good_cast H E (Ends := fun _ => True) (fun _ => trivial) w
  let x := (signer τ w).x₃ w old new
  obtain ⟨r, σ, w1, hr, hσ⟩ := h₂ x new rfl (n2.trans o1) (n3.trans o2)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ha (PK.of (new.rho, E new.rho) new.t).encode σ.ct σ.z w1)
  have v : x.Valid (field τ) := ⟨field_valid (valid_second _), by simp [x, Cast.x₃, Job.task], nofun, by simp [x, Cast.x₃, Job.task], nofun, nofun,
    fun _ => ⟨le_rfl, (by decide : 1 ≤ 64), le_rfl, (by decide : 1 ≤ 8)⟩⟩
  exact ⟨τ, old, new, P, Q, σ, b, {
    first := seated_same g.first
    second := seated_same (g.second old o3).1
    parents := ⟨g.parent₁, (field_name first).symm⟩
    apart := ⟨by rw [field_purpose, field_purpose]; exact purposes o3, by rw [field_name, field_name]; exact names o3, n1⟩
    outside := (g.outside :)
    room := ⟨(by decide : 4 + 5 ≤ 16), show 2 * 4 + 5 ≤ 2 ^ 40 by norm_num, (by decide : 4 ≤ 128), (by decide : 5 ≤ 5 + 2)⟩
    one := fun u B hu e => (field_sid rfl hu e).trans (by erw [name₁]; rfl)
    key := ⟨o1, o2, o1 ▸ hE, fun t => ⟨(o4 t).1, (o4 t).2, (n4 t).1, (n4 t).2.trans (o4 t).2⟩⟩
    makes, moves
    sound := field_sound
    keeps := Party.Witness.keeps
    lucky := field_lucky
    committed := committed₂ rfl v
    headed := fun _ _ i _ => field_works i _ (by decide) _
    tape := ⟨fun i => τ₂ i, r, w1, fun u B _ e hl i => by
      obtain ⟨b1, b2, b3⟩ := Party.Witness.batch_form field_sound e
      have := suite_len x; have hi : i.val < x.suite.len := i.2
      have len : B.len = (2944 + 1 * x.suite.len + 3 - 1) / 3 + 16 := by
        rw [b3, hl, ← Nat.ceilDiv_eq_add_pred_div]
        show (2944 + 1 * x.suite.len) ⌈/⌉ ((if Kind.sign = .sign then 5 else 5) - 2) + 16 = _
        rw [ite_self]
      exact (clear₂ x hl b2 b1 (by omega) (by omega)).trans (congrArg τ₂ (Nat.add_sub_cancel_left ..)), hr, hσ, hb⟩
    premises := fun _ h => premises w Party.Witness.sizes (by norm_num : 16 ≤ 2 ^ 40) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) }⟩
/-- The second record has one foreign key, five honest members and the threshold five, and the first one has four honest members. -/
theorem counts (old : Sharing) : foreign (signer τ w).κ (signer τ w).ids ((signer τ w).c₂ old) = 1 ∧ ((signer τ w).c₂ old).T = 5 ∧
    (signer τ w).here₂ = [1, 2, 3, 4, 5] ∧ (signer τ w).here₁.length = 4 := ⟨foreign_second _, rfl, rfl, rfl⟩
end Gyre.Party.Many.Witness
