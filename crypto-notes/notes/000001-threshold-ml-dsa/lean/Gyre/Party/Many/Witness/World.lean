import Gyre.Party.Many.Witness.Premises
import Gyre.Party.Many.Witness.Cast
import Gyre.Party.Many.Proof.ReceiveBytes
import Gyre.Party.Proof.HonestMove
/-! # A toy world with two records: a key is made at 3 of 4 and moves to a record at 5 of 6 -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
open Gyre.Party.Witness (toy decoder)

/-! ## Facts for all oracles -/
section
variable {O : Oracles}
theorem length_heads (b : Bytes) (i n keep size : ℕ) : (heads b i n keep size).length ≤ n * keep := by
  induction n with
  | zero => simp [heads]
  | succ n ih =>
    unfold heads at *
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, Nat.succ_mul]
    exact Nat.add_le_add ih (List.length_take_le ..)
/-- The name of a batch is the digest of the task's name and of parts of the first message. -/
theorem batch_sid {x b B} (h : batchOf O x b = some B) : ∃ rest : Bytes, B.sid = O.digest 13 (x.name O ++ rest) ∧
    rest.length ≤ 3 * b.length + (x.who.T + x.who.f) * helloHead := by
  simp only [batchOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l, -, o, ho, h⟩ := h
  split_ifs at h with c
  cases h
  have len : o.length ≤ b.length := by
    simp only [objections] at ho
    split_ifs at ho
    cases ho
    simp only [List.length_map, List.length_range]
    exact (Nat.div_le_self ..).trans (Nat.sub_le ..)
  refine ⟨_, by simp only [List.append_assoc]; rfl, ?_⟩
  have h1 := length_heads b (1 + l.length) l.length helloHead (helloHead + sigBytes)
  have h2 := length_heads b (1 + l.length * (1 + (helloHead + sigBytes))) o.length 2 (2 + sigBytes)
  have h3 := Nat.mul_le_mul_right helloHead c.2.1
  have h4 := List.length_take_le' (1 + l.length) b
  simp only [List.length_append]
  omega
/-- Under a book with no objection, the first message of the coordinator is short. -/
theorem lead_short {x a b d hs c} (e : lead O x ⟨a, b, d, []⟩ hs = some c) : ∃ u : Bytes, batchOf O x u = some c.batch ∧
    u.length ≤ 1 + (x.who.T + x.who.f) * (1 + (helloHead + sigBytes)) := by
  simp only [lead, Option.bind_eq_bind] at e
  split_ifs at e
  swap; · simp at e
  obtain ⟨B, h, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  refine ⟨_, h, ?_⟩
  generalize hL : List.take (x.who.T + x.who.f) _ = L
  have few : L.length ≤ x.who.T + x.who.f := hL ▸ List.length_take_le ..
  have one : ∀ i ∈ L, ((hs.getD (i - 1) none).getD []).length = helloHead + sigBytes := fun i hi => by
    rw [← hL] at hi
    have := (List.mem_filter.1 (List.mem_of_mem_take hi)).2
    simp only [decide_eq_true_eq] at this
    obtain ⟨-, -, -, y, hy, l, -⟩ := this
    rw [Option.mem_def.1 hy]; exact l
  have := Nat.mul_le_mul_right (1 + (helloHead + sigBytes)) few
  rw [List.filter_nil, List.flatten_nil, List.append_nil, List.length_append, length_putParties, length_flat one]
  rw [Nat.mul_add L.length] at this; omega
/-- If the specification of a newcomer leaves it one result, a share, then it takes that share at a good decoder. -/
theorem received {dec : Decoder} (good : dec.Good) {you x j l b y next old} (hn : x.target = some next) (ho : x.sharing = some old)
    (h : ∀ z, Receives O you x j l none b z ↔ z = .ok y) : receive O dec you x j l none b = .ok y ∧ 128 ≤ b.length ∧ b.length < 2 ^ 62 ∧
      y.1.sharing = made O (b.take 64) (cut b 64 64) old.rho old.t := by
  have r := (h _).2 rfl
  cases e : gifts O you x j l none b with
  | error a => simp only [Receives, e] at r; cases r
  | ok g =>
    have e' := e
    rw [gifts_eq you hn ho] at e'
    split at e'; · cases e'
    rename_i ok
    obtain ⟨⟨⟨-, v1, v2, v3, -⟩, -, v, -⟩, -⟩ := not_not.1 ok
    have few := (v next hn).1.2.2.2.1
    rcases p : parties b 128 x.who.all with _ | givers <;> rw [p] at e'
    · cases e'
    rw [Option.elim_some] at e'
    split at e'; · cases e'
    rename_i len
    cases e'
    obtain ⟨-, -, p1, p2, p3⟩ := parties_some p
    have dc := good x.who.f _ ((p2.imp ne_of_lt).sublist (opening_sub (O := O) (x := x) (n := next.keys.length) (j := j) (link := l) (b := b)))
      (fun a ha => ⟨(p3 _ (mem_opening.1 ha).1).2.1, unwrap_length (mem_opening.1 ha).2⟩) (by omega)
    have got : receive O dec you x j l none b = .ok y := (h _).1 (by
      simp only [Receives, receive, e, hn, ho, bind, Except.bind]
      refine ⟨_, dc, ?_⟩
      cases dec x.who.f 1280 _ <;> rfl)
    have size : givers.length * (1 + giftSize next.keys.length) ≤ 256 * 2 ^ 20 :=
      Nat.mul_le_mul p1.le (by simp only [giftSize, sigBytes, kemBytes, packedLen]; omega)
    refine ⟨got, by omega, by omega, ?_⟩
    simp only [Receives, e, hn, ho] at r
    obtain ⟨_ | d, -, r⟩ := r <;> cases r
    rfl
theorem seated {c : Committee} {i : ℕ} {v : Bytes} (nd : c.keys.Nodup) (hi : i ∈ c.all) (e : c.keys.getD (i - 1) [] = v) :
    c.keys.idxOf v + 1 = i ∧ v ∈ c.keys := by
  have := mem_upTo.1 hi
  rw [List.getD_eq_getElem _ _ (by omega)] at e
  subst e
  exact ⟨by rw [nd.idxOf_getElem]; omega, List.getElem_mem _⟩
end

/-! ## The world -/
/-- The table of the toy world for one record, with digests that copy the first byte of their input. The digest of a task adds one to the first byte of
the name of its sharing. -/
def table : Table
  | (.digest, b) => fun _ => if b.1.getD 0 0 = 7 then b.1.getD 69 0 + 1 else b.1.getD 1 0
  | x => Party.Witness.table (fun _ => Engine.Witness.low) x
abbrev world : Oracles := oracles toy table
/-- The first record lists the parties 0 to 3 with the slots 0 to 3. -/
abbrev first : Committee := Party.Witness.committee
/-- The second lists the parties 3 to 7 with the slots 4 to 8, and one key that is not honest. -/
def second (name : Bytes) : Committee := ⟨2, 5, List.replicate 32 1, name, first.name world,
  (upTo 6).map fun j => List.replicate 2592 (byte (if j = 6 then 200 else j + 3)),
  (upTo 6).map fun j => List.replicate 64 (byte (if j = 6 then 200 else j + 4)) ++ zeros 1504 ++ zeros sigBytes⟩
/-- Each identity seed and each of the sixteen link seeds repeats one byte. The KEM has one fixed secret, and each signature verifies. -/
def ids : Fin 33 → Seed := fun j _ => byte (j + 1)
abbrev cast (w : Bool) : Cast := ⟨setup w, toy, 16, table, ids, fun a _ => byte (a + 1), decoder, first, fun s => second s.name,
  upTo 4, upTo 5, fun i => Fin.ofNat 33 (i - 1), fun j => Fin.ofNat 33 (j + 2), List.replicate 64 1⟩
variable {w : Bool} {name : Bytes} {i j k n : ℕ}

theorem sound : Sound world := Party.Witness.sound_oracles _
  (fun s h => ⟨trivial, by simp only [toy, zeros, h, List.length_append, List.length_replicate]⟩) (fun _ _ _ => (List.length_replicate ..).le) _
theorem works {x me link fresh} (i : ℕ) (purpose : String) (h : (text purpose).length ≤ 255) (what : Bytes) :
    Works world x me link fresh i purpose what := fun _ =>
  ⟨⟨h, trivial⟩, by simp only [Identity.sign, oracles, if_pos h, toy, zeros, List.length_replicate]⟩
theorem sign_eq {purpose : String} (h : (text purpose).length ≤ 255) (me : Identity) (what) : me.sign world purpose what = zeros sigBytes := by
  simp only [Identity.sign, oracles, if_pos h, toy]
theorem digest_eq {b : Bytes} (h : b.length + 1 < 2 ^ 64) :
    world.digest k b = List.replicate 64 (if byte k = 7 then b.getD 68 0 + 1 else b.getD 0 0) := by
  simp only [oracles, Table.at]
  rw [dif_pos (show (byte k :: b).length < _ from h)]
  simp only [table, List.getD_cons_zero, List.getD_cons_succ, List.ofFn_const]
theorem seed_eq (x : Fin 256) : world.linkKemSeed (List.replicate 64 x) = List.replicate 64 x := by
  simp only [oracles, Table.at, List.length_replicate, Nat.reducePow, Nat.reduceLT, dif_pos, table, Party.Witness.table]
  exact List.ext_getElem (by simp) fun k h1 h2 => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
theorem link_eq (h : k < 16) : (cast w).link k = List.replicate 64 (byte (k + 1)) := by
  rw [Cast.link, Circuit.nth, dif_pos (show k < (cast w).K from h)]
  exact List.ofFn_const ..
theorem key_eq (h : k < 16) : world.kemKey (world.linkKemSeed ((cast w).link k)) = List.replicate 64 (byte (k + 1)) ++ zeros 1504 := by
  rw [link_eq h, seed_eq]; rfl
theorem vk_eq (j : Fin 33) (v) : (identity (p := setup w) toy ids j v).vk = List.replicate 2592 (byte (j + 1)) := by
  show List.replicate 2592 (((List.ofFn fun _ : Fin 64 => byte (j + 1)).take 32).headD 0) = _
  rw [List.ofFn_const]; rfl
theorem bytes_inj {a b m : ℕ} {u v : Bytes} (ha : a < 256) (hb : b < 256)
    (e : List.replicate (m + 1) (byte a) ++ u = List.replicate (m + 1) (byte b) ++ v) : a = b := by
  have := congrArg Fin.val (List.cons.inj (show byte a :: _ = byte b :: _ from e)).1
  rwa [val_byte ha, val_byte hb] at this
theorem keys_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : List.replicate 2592 (byte a) = List.replicate 2592 (byte b)) : a = b :=
  bytes_inj (m := 2591) (u := []) (v := []) ha hb (by rw [List.append_nil, List.append_nil]; exact e)
theorem slot₁ (h : i ∈ upTo 4) : (cast w).slot₁ i = i - 1 := by
  have := mem_upTo.1 h
  obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals rfl
theorem slot₂ (h : j ∈ upTo 5) : (cast w).slot₂ j = j + 3 := by
  have := mem_upTo.1 h
  obtain rfl | rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  all_goals rfl
theorem honest (h : k < 8) : Fin.ofNat 33 k ∉ (setup w).C := by simp; omega
theorem vk₁ (h : i ∈ upTo 4) (v) : first.keys.getD (i - 1) [] = (identity (p := setup w) toy ids ((cast w).a₁ i) v).vk := by
  have := mem_upTo.1 h
  rw [vk_eq, first, Party.Witness.committee, Party.Witness.getD_upTo _ h]
  exact congrArg (fun n => List.replicate 2592 (byte n)) (show i = (i - 1) % 33 + 1 by omega)
theorem vk₂ (h : j ∈ upTo 5) (v) : (second name).keys.getD (j - 1) [] = (identity (p := setup w) toy ids ((cast w).a₂ j) v).vk := by
  have := mem_upTo.1 h
  rw [vk_eq, second, Party.Witness.getD_upTo _ (n := 6) (mem_upTo.2 (by omega)), if_neg (by omega)]
  exact congrArg (fun n => List.replicate 2592 (byte n)) (show j + 3 = (j + 2) % 33 + 1 by omega)
theorem linkKey₂ (h : j ∈ upTo 6) : (second name).linkKey j = List.replicate 64 (byte (if j = 6 then 200 else j + 4)) ++ zeros 1504 := by
  rw [Committee.linkKey, second, Party.Witness.getD_upTo _ h, List.take_left' (by simp only [zeros, List.length_append, List.length_replicate])]
theorem formed_first : Formed (setup w) first := ⟨List.length_replicate, List.length_replicate, List.length_replicate, by decide, by decide, by decide,
  fun k hk => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk; exact List.length_replicate, (by decide : 4 ≤ 25), (by decide : 1 ≤ 12)⟩
theorem formed_second (h : name.length = 64) : Formed (setup w) (second name) := ⟨List.length_replicate, h, sound.long.1 .., (by decide : 2 < 256), (by decide : 5 < 256), (by decide : 6 ≤ 128),
  fun k hk => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk; exact List.length_replicate, (by decide : 6 ≤ 25), (by decide : 2 ≤ 12)⟩
theorem valid_first : first.Valid world :=
  let ⟨a, b, c, d, e, f, g, h⟩ := Party.Witness.valid 0
  ⟨a, b, c, d, e, f, g, fun i hi => ⟨(h i hi).1, (h i hi).2.1, trivial, (h i hi).2.2.2.1, trivial⟩⟩
theorem valid_second (name) : (second name).Valid world := by
  refine ⟨one_le_two, le_rfl, (by decide : 5 ≤ 6), (by decide : 6 ≤ 128), rfl, (List.nodup_range' ..).map_on fun i hi j hj e => ?_,
    (List.nodup_range' ..).map_on fun i hi j hj e => ?_, fun i hi => ⟨?_, ?_, trivial, by decide, trivial⟩⟩
  · have := mem_upTo.1 (show i ∈ upTo 6 from hi); have := mem_upTo.1 (show j ∈ upTo 6 from hj)
    have := keys_inj (by split <;> omega) (by split <;> omega) e
    split_ifs at this <;> omega
  · have := mem_upTo.1 (show i ∈ upTo 6 from hi); have := mem_upTo.1 (show j ∈ upTo 6 from hj)
    rw [linkKey₂ hi, linkKey₂ hj] at e
    have := bytes_inj (by split <;> omega) (by split <;> omega) e
    split_ifs at this <;> omega
  · rw [second, Party.Witness.getD_upTo _ (n := 6) hi, List.length_replicate]
  · rw [second, Party.Witness.getD_upTo _ (n := 6) hi]; simp only [zeros, List.length_append, List.length_replicate]
/-- All keys of the first record are honest, and one key of the second is not. -/
theorem foreign_first : foreign (p := setup w) toy ids first = 0 := List.countP_eq_zero.2 fun k hk e => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
  have := mem_upTo.1 hi
  exact of_decide_eq_true e _ (honest (k := i - 1) (by omega)) ((vk₁ (w := w) hi []).symm.trans
    (Party.Witness.getD_upTo (fun i => List.replicate 2592 (byte i)) hi _))
theorem foreign_second (name) : foreign (p := setup w) toy ids (second name) = 1 := by
  rw [foreign, second, List.countP_map, List.countP_congr (q := (· = 6)) fun j hj => ?_]; · rfl
  have := mem_upTo.1 hj
  simp only [Function.comp, decide_eq_true_eq]
  refine ⟨fun e => by_contra fun ne => e _ (honest (k := j + 2) (by omega)) ?_, fun e l hl x => ?_⟩
  · exact (vk₂ (w := w) (name := name) (mem_upTo.2 (by omega)) []).symm.trans
      (Party.Witness.getD_upTo (fun j => List.replicate 2592 (byte (if j = 6 then 200 else j + 3))) hj _)
  · have lt : l.val < 8 := by simpa using hl
    rw [vk_eq, if_pos e] at x
    have := keys_inj (by omega) (by omega) x
    omega
theorem purpose_eq {p} {c : Committee} (h : Formed p c) : c.purpose world = List.replicate 64 (c.label.getD 0 0) := by
  obtain ⟨h1, h2, h3, -, -, h4, h5, -⟩ := h
  have len : c.keys.flatten.length = 2592 * c.keys.length := by simpa using length_flatMap_const id _ c.keys h5
  rw [Committee.purpose, digest_eq (by simp only [List.length_append, h1, h2, h3, len, List.length_cons, List.length_nil]; omega), if_neg (by decide)]
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by omega)]
theorem purposes (h : name.length = 64) : first.purpose world ≠ (second name).purpose world := fun e => by
  rw [purpose_eq (formed_first (w := false)), purpose_eq (formed_second (w := false) h)] at e
  exact absurd (List.cons.inj (show (0 : Fin 256) :: _ = 1 :: _ from e)).1 (by decide)
/-- The records list the signed link keys that their honest members give. -/
theorem link_first (h : i ∈ upTo 4) (me u) : linkRecord world me ((cast w).link ((cast w).slot₁ i)) u = first.links.getD (i - 1) [] := by
  have := mem_upTo.1 h
  rw [slot₁ h, linkRecord, key_eq (by omega), first, Party.Witness.committee, Party.Witness.getD_upTo _ h, show i - 1 + 1 = i by omega]
  exact congrArg _ (sign_eq (by decide) ..)
theorem link_second (h : j ∈ upTo 5) (me u) : linkRecord world me ((cast w).link ((cast w).slot₂ j)) u = (second name).links.getD (j - 1) [] := by
  have := mem_upTo.1 h
  rw [slot₂ h, linkRecord, key_eq (by omega), second, Party.Witness.getD_upTo _ (n := 6) (mem_upTo.2 (by omega)), if_neg (by omega)]
  exact congrArg _ (sign_eq (by decide) ..)
theorem committed {x : Task} (h : x.who = first) (v : x.Valid world) :
    Committed world x (cast w).me (fun i => (cast w).link ((cast w).slot₁ i)) Cast.fresh (upTo 4) := by
  refine ⟨v, ⟨h ▸ .refl _, by rw [h]; decide⟩, fun i hi => ?_, fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i _ => works i _ (by decide) _⟩
  have := mem_upTo.1 hi
  rw [h, slot₁ hi, key_eq (by omega), Party.Witness.linkKey_eq hi, show i - 1 + 1 = i by omega]
  exact ⟨vk₁ hi [], rfl⟩
/-- The name of a batch repeats the first byte of the name of its task. -/
theorem sid_eq {x : Task} (h : x.who = first) {b B} (hb : b.length < 2 ^ 62) (e : batchOf world x b = some B) :
    B.sid = List.replicate 64 ((x.name world).getD 0 0) := by
  obtain ⟨rest, e, len⟩ := batch_sid e
  have l : (x.name world).length = 64 := sound.long.1 ..
  rw [h, show first.T + first.f = 4 from rfl] at len
  rw [e, digest_eq (by rw [List.length_append, l]; simp only [helloHead] at len; omega), if_neg (by decide), List.getD_append _ _ _ _ (by omega)]
theorem name₁ : ((cast w).x₁ w).name world = List.replicate 64 1 := by
  have l : (first.name world).length = 64 := sound.long.1 ..
  refine (digest_eq (k := 7) (b := [byte 0, byte 0, byte 0, byte w.toNat] ++ first.name world ++ [] ++ []) (by simp [l])).trans ?_
  rw [if_pos (by decide), List.getD_eq_default _ _ (by simp [l])]; rfl
theorem name₂ {s : Sharing} (h : s.name.length = 64) : ((cast w).x₂ w s).name world = List.replicate 64 (s.name.getD 0 0 + 1) := by
  have l (c : Committee) : (c.name world).length = 64 := sound.long.1 ..
  have l' : (keyName world s.rho s.t).length = 64 := sound.long.1 ..
  refine (digest_eq (k := 7) (b := [byte 2, byte 0, byte 0, byte w.toNat] ++ first.name world ++ (s.name ++ keyName world s.rho s.t) ++
    (second s.name).name world) (by simp [l, l', h])).trans ?_
  rw [if_pos (by decide), List.getD_append _ _ _ _ (by simp [l, l', h]), List.getD_append_right _ _ _ _ (by simp [l]),
    List.getD_append _ _ _ _ (by simp [l, h])]
  simp [l]
theorem zero_same {O O' : Oracles} (h : O.view = O'.view) (h' : O.challenge = O'.challenge) : ∀ (P : Engine.Plan Fq) (V : Bytes), Zero O V P → Zero O' V P
  | .sum v k, _, z => zero_same h h' (k v) _ (h ▸ z)
  | .coin _, _, z => z.imp (h' ▸ id) fun z => zero_same h h' _ _ (h ▸ h' ▸ z)
  | .echo _, _, z | .show .., _, z | .tell .., _, z | .lock _, _, z | .ask _, _, z | .store .., _, z | .stop, _, z => z
theorem clear_same (x link fresh B) : clear world x link fresh B = clear (Party.Witness.world fun _ => Engine.Witness.low) x Party.Witness.link Party.Witness.fresh B := by
  have key (k k' sid i l) : world.dealtKey k sid i l = (Party.Witness.world fun _ => Engine.Witness.low).dealtKey k' sid i l := by
    simp only [oracles, Table.at, table, Party.Witness.table]
    split_ifs <;> rfl
  refine congrArg (tape _ · _) (List.map_congr_left fun i _ => congrArg (through _ · _ _) (List.map_congr_left fun l _ => ?_))
  rw [key]; rfl

attribute [local irreducible] Circuit.keyPrepare Circuit.keyFinish in
theorem material {κ o k} (e : (Circuit.keyPrepare κ).run = (o, some k)) : ∃ k' : Circuit.KeyDraw, k'.material = k := by
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := Circuit.Main.generates
  have hκ := hΨ (Ψ.symm (κ, (0, 0, 0))).1 (Ψ.symm (κ, (0, 0, 0))).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply, e] at hκ
  obtain ⟨_, -, h4⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj hκ).2.symm
  exact ⟨_, h4⟩

variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop}
/-- The four members of the first record make a key of the standard's distribution and store their shares. -/
theorem key_run (hE : ∀ rho, Ends rho) (w : Bool) : let W := cast w
    ∃ c xs, ∃ n ≤ 27, ∃ s P, start W.O (W.x₁ w) W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (fun _ => none) W.here₁ = some (c, xs) ∧
    (∃ k : Circuit.KeyDraw, s.rho = k.2.2 ∧ s.t = image (E k.2.2) k.key ∧ ∀ t, (P t).eval 0 = modq k.key.1 t) ∧ Ends s.rho ∧ (∀ t, (P t).natDegree ≤ W.c₁.f) ∧
    ∀ i ∈ W.here₁, ((W.run H E Ends n c xs).2.2 i).stored.map (·.1) = some (W.share w s P i) := by
  intro W
  have v : (W.x₁ w).Valid world := ⟨valid_first, by simp [Cast.x₁, Job.task], nofun, by simp [Cast.x₁, Job.task], nofun, fun _ => ⟨rfl, rfl⟩, nofun⟩
  obtain ⟨c, xs, st, hl, h⟩ := generates (O := world) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := fun _ _ _ _ => none) (W.x₁ w) W.me _ _ _
    sound Party.Witness.keeps rfl (committed rfl v)
  obtain ⟨b1, b2, b3⟩ := Party.Witness.start_batch sound st
  replace hl : c.batch.listed = upTo 4 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, hn, h⟩ := (h fun i _ => works i _ (by decide) _).resolve_left fun z =>
    absurd (zero_same (O := world) (O' := Party.Witness.world fun _ => Engine.Witness.low) rfl rfl _ _ z)
      (Party.Witness.not_zero _ _ _ (.inr (Party.Witness.not_coin (shape_keygen E _).1)))
  obtain ⟨o, k, e, -⟩ := Engine.Witness.key_fits
  have e' : (fun t : Fin 11544 => clear world (W.x₁ w) (fun i => W.link (W.slot₁ i)) Cast.fresh c.batch (2944 + t)) = fun _ => Engine.Witness.low :=
    funext fun t => by rw [clear_same]; exact Party.Witness.clear_eq _ _ hl b2 b1 (by omega) (by omega)
  rw [e', e] at h
  dsimp only at h
  rw [if_pos (hE _), hl] at h
  obtain ⟨-, s, h1, h2, ⟨P, low, hP⟩, -⟩ := h
  obtain ⟨k', rfl⟩ := material e
  have hk' := Circuit.Main.generates.2 E k'
  exact ⟨c, xs, n, hn, s, P, st, ⟨k', h1.trans (congrArg Prod.fst hk'), h2.trans (congrArg Prod.snd hk'), fun t => (low t).2⟩, hE _, fun t => (low t).1, hP⟩
/-- They hand the key on. Each honest member of the second record takes a share of the same secret from its parcel, under a new name. -/
theorem move_run (Ends : Rho → Prop) (w : Bool) (s : Sharing) (P : Fin 1280 → Fq[X]) (hs : s.name.length = 64) (hP : ∀ t, (P t).natDegree ≤ 1) : let W := cast w
    ∃ c xs, start W.O (W.x₂ w s) W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (fun i => some (W.share w s P i)) W.here₁ = some (c, xs) ∧
    (W.run H E Ends 4 c xs).1 = .gifts ∧ ∃ new : Sharing, ∃ Q : Fin 1280 → Fq[X], new.name ≠ s.name ∧
      (∀ t, (Q t).natDegree ≤ 2 ∧ (Q t).eval 0 = (P t).eval 0) ∧ ∀ j ∈ W.here₂, ∃ b, (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels ∧
      128 ≤ b.length ∧ b.length < 2 ^ 62 ∧ made W.O (b.take 64) (cut b 64 64) s.rho s.t = new ∧
      ∀ v, ∃ σ, receive W.O W.dec (identity W.κ W.ids (W.a₂ j) v) (W.x₂ w s) j (W.link (W.slot₂ j)) none b =
        .ok (⟨new, (second s.name).name world, j, w, fun t => (Q t).eval (j : Fq), W.link (W.slot₂ j)⟩, σ) := by
  intro W
  have v : (W.x₂ w s).Valid world := ⟨valid_first, by simp [Cast.x₂, Job.task], by rintro _ ⟨⟩; exact ⟨valid_second _, rfl⟩, by simp [Cast.x₂, Job.task],
    by rintro _ ⟨⟩ _ ⟨⟩; rfl, nofun, nofun⟩
  obtain ⟨c, xs, st, -, h⟩ := reshares (O := world) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := fun _ _ _ _ => none) (W.x₂ w s) W.me _ _ _ s
    (second s.name) P sound rfl rfl rfl (committed rfl v) hP fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩
  obtain ⟨h1, -, h2, ⟨Q, hQ, h3⟩, -⟩ := h (fun i _ => works i _ (by decide) _) fun i _ => works i _ (by decide) _
  have some (j) (hj : j ∈ upTo 5) : ∃ b, (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels := by
    have := mem_upTo.1 hj
    have hj' : j ∈ (second s.name).all := mem_upTo.2 (by show 0 < j ∧ j ≤ 6; omega)
    rw [← h2] at hj'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj'
    exact ⟨a.2, ha⟩
  have each := fun j (hj : j ∈ upTo 5) b (hb : (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels) v => received good rfl rfl
    (h3 (j, b) hb (identity W.κ W.ids (W.a₂ j) v) (W.link (W.slot₂ j)) (vk₂ (w := w) hj v) (by
      have := mem_upTo.1 hj
      rw [slot₂ hj, key_eq (by omega), linkKey₂ (mem_upTo.2 (by omega)), if_neg (by omega)]) (by rintro _ _ _ ⟨⟩; rfl))
  refine ⟨c, xs, st, h1, made world c.batch.sid (W.run H E Ends 4 c xs).2.1.view s.rho s.t, Q, ?_, fun t => (hQ t).2, fun j hj => ?_⟩
  swap
  · obtain ⟨b, hb⟩ := some j hj
    have got := each j hj b hb
    exact ⟨b, hb, (got []).2.1, (got []).2.2.1, (got []).2.2.2.symm, fun v => ⟨_, (got v).1⟩⟩
  obtain ⟨b, hb⟩ := some 1 (by decide)
  have got := each 1 (by decide) b hb
  obtain ⟨u, hu, short⟩ := lead_short (Party.Witness.start_lead st)
  have sid := sid_eq (x := W.x₂ w s) rfl (short.trans_lt (by show 1 + (3 + 1) * (1 + (1632 + 4627)) < _; norm_num)) hu
  rw [name₂ hs] at sid
  have lv : (W.run H E Ends 4 c xs).2.1.view.length ≤ b.length := by
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb
    rw [← (Prod.mk.inj e).2, Lead.giftHead]
    simp only [List.length_append]; omega
  have lk : (keyName world s.rho s.t).length = 64 := sound.long.1 ..
  have : b.length < 2 ^ 62 := (got []).2.2.1
  intro e
  simp only [made] at e
  rw [digest_eq (by simp only [List.length_append, sid, lk, List.length_replicate]; omega), if_neg (by decide), sid] at e
  have e := congrArg (·.getD 0 0) e
  exact absurd (add_eq_left.1 e) (by decide)
/-- The world meets all that a run with two records needs, for either width. -/
theorem good_cast (hE : ∀ rho, Ends rho) (w : Bool) : (cast w).Good w H E Ends where
  first := ⟨formed_first, valid_first, foreign_first.trans_le (Nat.zero_le _), List.nodup_range' .., nofun, fun i hi =>
    ⟨honest (by have := mem_upTo.1 hi; omega), seated valid_first.2.2.2.2.2.1 hi (vk₁ hi [])⟩, fun l hl h => by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 h
      have := mem_upTo.1 hi; have lt : l.val < 8 := by simpa using hl
      have := keys_inj (by omega) (by omega) (e.trans (vk_eq _ _))
      exact ⟨i, hi, Fin.ext (show (i - 1) % 33 = _ by omega)⟩⟩
  parent₁ := rfl
  second s hs := ⟨⟨formed_second hs, valid_second _, (foreign_second _).trans_le one_le_two, List.nodup_range' .., nofun, fun j hj =>
    have := mem_upTo.1 (show j ∈ upTo 5 from hj)
    ⟨honest (by omega), seated (valid_second _).2.2.2.2.2.1 (mem_upTo.2 (by show 0 < j ∧ j ≤ 6; omega)) (vk₂ hj [])⟩, fun l hl h => by
      obtain ⟨j, hj, e⟩ := List.mem_map.1 h
      have := mem_upTo.1 hj; have lt : l.val < 8 := by simpa using hl
      have := keys_inj (by split <;> omega) (by omega) (e.trans (vk_eq _ _))
      split_ifs at this; · omega
      exact ⟨j, mem_upTo.2 (by omega), Fin.ext (show (j + 2) % 33 = _ by omega)⟩⟩, rfl, purposes hs⟩
  outside := ⟨2, (by decide : 2 ∈ upTo 5), fun h => by
    obtain ⟨i, hi, e⟩ := List.mem_map.1 h
    have := mem_upTo.1 hi
    have := keys_inj (b := 5) (by omega) (by omega) (e.trans (vk_eq _ _))
    omega⟩
  slots := (by decide : 4 + 5 ≤ 16)
  procs := show 2 * 4 ≤ 2 ^ 40 by norm_num
  few := (by decide : 4 ≤ 128 ∧ 5 ≤ 128)
  one b B hb e := (sid_eq rfl hb e).trans (by erw [name₁]; rfl)
  key := key_run H E hE w
  move s P hs hP :=
    let ⟨c, xs, h1, h2, new, Q, h3, hQ, h4⟩ := move_run H E Ends w s P hs hP
    ⟨c, xs, h1, h2, new, Q, h3, hQ, fun j hj => let ⟨b, a1, a2, a3, a4, a5⟩ := h4 j hj; ⟨b, a1, a2, a3, a4, _, (a5 _).choose_spec, rfl⟩⟩
  premises _ h := premises w Party.Witness.sizes (by norm_num : 16 ≤ 2 ^ 40) h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Gyre.Party.Many.Witness
