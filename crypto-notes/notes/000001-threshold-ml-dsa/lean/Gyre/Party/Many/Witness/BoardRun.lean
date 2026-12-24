import Gyre.Party.Many.Witness.Board
import Gyre.Party.Many.Witness.Named
import Gyre.Party.Many.Witness.Tapes
/-! # The three batches in the world of `Board`: a chosen key is made, moves and signs -/
noncomputable section
namespace Gyre.Party.Many.Witness.Board
open Common Classical Polynomial Finset
open Gyre.Circuit (keyPrepare keyFinish KeyDraw)
variable {κ : Fixed} {sd : ℕ → Bytes} {dec : Decoder} {pts : ℕ → ℕ → Fq} {w : Bool} {name : Bytes} {i j k n : ℕ}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}

/-- No challenge of the run is zero if no view has a challenge of zero. -/
theorem no_zero {O : Oracles} (hO : Sound O) (h : ∀ V : Bytes, V.length = 64 → O.challenge V ≠ 0) :
    ∀ (P : Engine.Plan Fq) (V : Bytes), (V.length = 64 ∨ ∀ f, P ≠ .coin f) → ¬ Zero O V P
  | .sum v k, _, _ => no_zero hO h (k v) _ (.inl (hO.long.2.1 ..))
  | .coin f, V, l => fun z => z.elim (h V (l.resolve_right fun c => c f rfl)) (no_zero hO h _ _ (.inl (hO.long.2.1 ..)))
  | .echo _, _, _ | .show .., _, _ | .tell .., _, _ | .lock _, _, _ | .ask _, _, _ | .store .., _, _ | .stop, _, _ => id

/-! ## Tapes -/
/-- The value that dealer `i` of three deals in row `r`, so that the row gives two values of `τ`. -/
def deal (τ : ℕ → Fq) (i r : ℕ) : Fq := if i = 1 then 2 * τ (2 * r) - τ (2 * r + 1) else if i = 2 then τ (2 * r + 1) - τ (2 * r) else 0
/-- The dealers of the first record give the tape `τ₁`, and those of the second give `τ₂`. -/
def points (τ₁ τ₂ : ℕ → Fq) (n : ℕ) : ℕ → Fq := if n ≤ 3 then deal τ₁ n else deal τ₂ (n - 3)
theorem points_eq {x link fresh} {B : Batch} {l r} (hl : link i = List.replicate 64 (byte n)) (hf : (fresh i).length = 64) (hs : B.sid.length = 64)
    (hn : n < 256) (hr : r < 2 ^ 25) : let O := world κ pts
    O.points (O.dealtKey (seedOf O x link fresh B i) B.sid i l) B.sid i l r = pts n r := by
  intro O
  have lx : (x.name O).length = 64 := List.length_ofFn
  have e1 : O.batchSeed (link i) (fresh i) (x.name O) = List.replicate 64 (byte n) := by
    generalize x.name O = y at lx
    rw [hl]
    simp only [O, oracles, Table.at]
    rw [dif_pos (by simp [hf, lx])]
    exact List.ofFn_const ..
  have e2 : O.sessionSeed (List.replicate 64 (byte n)) B.sid i = List.replicate 32 (byte n) := by
    simp only [O, oracles, Table.at]
    rw [dif_pos (by simp [hs, length_word])]
    exact congrArg (List.take 32) (List.ofFn_const 64 _)
  have e3 : O.dealtKey (List.replicate 32 (byte n)) B.sid i l = List.replicate 32 (byte n) := by
    simp only [O, oracles, Table.at]
    rw [dif_pos (by simp [hs, length_word])]
    exact congrArg (List.take 32) (List.ofFn_const 64 _)
  rw [seedOf, e1, e2, e3]
  simp only [O, oracles, Table.at]
  rw [dif_pos (by simp [hs, length_word]), Circuit.nth, dif_pos hr]
  exact congrArg (pts · r) (val_byte hn)
/-- A batch of three dealers extracts the chosen values. -/
theorem clear_eq {x link} {B : Batch} {τ : ℕ → Fq} (o : ℕ) (ho : o ≤ 3) (hk : ∀ i ∈ upTo 3, link i = List.replicate 64 (byte (i + o)) ∧ pts (i + o) = deal τ i)
    (hl : B.listed = upTo 3) (hf : B.f = 1) (hs : B.sid.length = 64) (few : B.len ≤ 2 ^ 25) {t : ℕ} (ht : t / 2 < B.len) :
    clear (world κ pts) x link Cast.fresh B t = τ t := by
  have nd : B.listed.Nodup := hl ▸ List.nodup_range' ..
  have two : B.listed.length - B.f = 2 := by rw [hl, hf]; rfl
  rw [clear_const (pts := deal τ) nd (fun i hi => by have := mem_upTo.1 (hl ▸ hi); omega) (fun i hi => seeded_ne nd (by omega) hi)
    (fun i hi l r hr => by
      have := mem_upTo.1 (hl ▸ hi)
      rw [points_eq (hk i (hl ▸ hi)).1 List.length_ofFn hs (by omega) (by omega), (hk i (hl ▸ hi)).2]) (two ▸ ht), two, hl,
    show upTo 3 = [1, 2, 3] from rfl]
  have e : τ t = τ (2 * (t / 2) + t % 2) := by rw [Nat.div_add_mod]
  rw [e]
  generalize t / 2 = r
  obtain h | h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  all_goals simp [h, deal]
  all_goals ring

/-! ## The batches -/
theorem Keyring.committed₁ (h : Keyring κ sd) {x : Task} (e : x.who = first κ sd) (v : x.Valid (world κ pts)) : let W := cast κ sd dec pts w
    Committed W.O x W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (upTo 3) := by
  refine ⟨v, ⟨e ▸ .refl _, by rw [e]; exact le_rfl⟩, fun i hi => ?_, fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i hi => ?_⟩
  all_goals have := mem_upTo.1 hi
  · rw [e, link₁_eq hi, (key₁ hi).1, (key₁ hi).2.1]
    exact ⟨by rw [Cast.me]; erw [h.vk_eq (by omega)]; rw [show i - 1 + 1 = i by omega], congrArg (flat κ).kemKey (seed_eq _)⟩
  · exact h.works₁ e hi (by simp) (by decide) _
theorem Keyring.committed₂ (h : Keyring κ sd) {x : Task} (e : x.who = second κ sd name) (v : x.Valid (world κ pts)) : let W := cast κ sd dec pts w
    Committed W.O x W.you W.link₂ Cast.fresh (upTo 3) := by
  refine ⟨v, ⟨e ▸ (by decide : (upTo 3).Sublist (upTo 4)), by rw [e]; exact le_rfl⟩, fun i hi => ?_,
    fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i hi => h.works₂ e hi (by simp) (by decide) _⟩
  have := mem_upTo.1 hi
  have four : i ∈ upTo 4 := mem_upTo.2 (by omega)
  rw [e, Cast.link₂, link₂_eq hi, (key₂ four).1, (key₂ four).2.1]
  exact ⟨(h.vk_eq (by omega) _).symm, congrArg (flat κ).kemKey (seed_eq _)⟩
/-- The name of a batch repeats the first byte of the name of its task. -/
theorem sid_eq {x : Task} (h : x.who = first κ sd) {b B} (hb : b.length < 2 ^ 62) (e : batchOf (world κ pts) x b = some B) :
    B.sid = List.replicate 64 ((x.name (world κ pts)).getD 0 0) := by
  obtain ⟨rest, e, len⟩ := batch_sid e
  have l : (x.name (world κ pts)).length = 64 := List.length_ofFn
  rw [h, show (first κ sd).T + (first κ sd).f = 4 from rfl] at len
  rw [e, digest_eq (by rw [List.length_append, l]; simp only [helloHead] at len; omega), if_neg (by decide), if_pos (by decide),
    List.getD_append _ _ _ _ (by omega)]
theorem name₁ : ((cast κ sd dec pts w).x₁ w).name (world κ pts) = List.replicate 64 1 := by
  have l : ((first κ sd).name (world κ pts)).length = 64 := List.length_ofFn
  refine (digest_eq (k := 7) (b := [byte 0, byte 0, byte 0, byte w.toNat] ++ (first κ sd).name (world κ pts) ++ [] ++ []) (by simp [l])).trans ?_
  rw [if_pos (by decide), List.getD_eq_default _ _ (by simp [l])]; rfl
theorem name₂ {s : Sharing} (h : s.name.length = 64) :
    ((cast κ sd dec pts w).x₂ w s).name (world κ pts) = List.replicate 64 (s.name.getD 0 0 + 1) := by
  have l (c : Committee) : (c.name (world κ pts)).length = 64 := List.length_ofFn
  have l' : (keyName (world κ pts) s.rho s.t).length = 64 := List.length_ofFn
  refine (digest_eq (k := 7) (b := [byte 2, byte 0, byte 0, byte w.toNat] ++ (first κ sd).name (world κ pts) ++ (s.name ++ keyName (world κ pts) s.rho s.t) ++
    (second κ sd s.name).name (world κ pts)) (by simp [l, l', h])).trans ?_
  rw [if_pos (by decide), List.getD_append _ _ _ _ (by simp [l, l', h]), List.getD_append_right _ _ _ _ (by simp [l]),
    List.getD_append _ _ _ _ (by simp [l, h])]
  simp [l]
attribute [local irreducible] keyPrepare keyFinish in
/-- The three members of the first record make the key of the chosen tape and store their shares. -/
theorem Keyring.key_run (h : Keyring κ sd) (keeps : Keeps dec) {k : KeyDraw} (hE : Ends k.2.2) {τ : Circuit.KeyTape Fq}
    (hk : (keyPrepare τ).run.2 = some k.material) (hp : ∀ i ∈ upTo 3, pts i = deal (fun t => Circuit.nth τ (t - 2944)) i) : let W := cast κ sd dec pts w
    ∃ c xs, ∃ n ≤ 27, ∃ s P, start W.O (W.x₁ w) W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (fun _ => none) W.here₁ = some (c, xs) ∧
    s.rho = k.2.2 ∧ s.t = image (E k.2.2) k.key ∧ s.name.length = 64 ∧ (∀ t, (P t).natDegree ≤ 1 ∧ (P t).eval 0 = modq k.key.1 t) ∧
    ∀ i ∈ W.here₁, ((W.run H E Ends n c xs).2.2 i).stored.map (·.1) = some (W.share w s P i) := by
  intro W
  have v : (W.x₁ w).Valid W.O := ⟨h.valid₁, by simp [Cast.x₁, Job.task], nofun, by simp [Cast.x₁, Job.task], nofun, fun _ => ⟨rfl, rfl⟩, nofun⟩
  obtain ⟨c, xs, st, hl, q⟩ := generates (O := W.O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := fun _ _ _ _ => none) (W.x₁ w) W.me _ _ _
    h.sound keeps rfl (h.committed₁ rfl v)
  obtain ⟨b1, b2, b3⟩ := Party.Witness.start_batch h.sound st
  replace hl : c.batch.listed = upTo 3 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, hn, q⟩ := (q fun i hi => h.works₁ rfl (hl ▸ hi) (by simp) (by decide) _).resolve_left
    (no_zero h.sound lucky _ _ (.inr (Party.Witness.not_coin (shape_keygen E _).1)))
  have e' : (fun t : Fin 11544 => clear W.O (W.x₁ w) (fun i => W.link (W.slot₁ i)) Cast.fresh c.batch (2944 + t)) = τ := funext fun t => by
    refine (clear_eq 0 (by omega) (fun i hi => ⟨link₁_eq hi, hp i hi⟩) hl b2 b1 (by omega) (by omega)).trans ?_
    simp only [Nat.add_sub_cancel_left, Circuit.nth, dif_pos t.2]
  have hf := Circuit.Main.generates.2 E k
  obtain ⟨μ, hμ, e1, e2, e3⟩ : ∃ μ, (keyPrepare τ).run.2 = some μ ∧ (keyFinish E μ).run.2.1 = k.2.2 ∧
    (keyFinish E μ).run.2.2 = image (E k.2.2) k.key ∧ μ.s1 = modq k.key.1 := ⟨_, hk, by rw [hf], by rw [hf], rfl⟩
  rw [e', hμ] at q
  dsimp only at q
  rw [if_pos (e1.symm ▸ hE), hl] at q
  obtain ⟨-, s, h1, h2, ⟨P, low, hP⟩, -⟩ := q
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 (hP 1 (by decide))
  have nm := stored_named (O := W.O) h.sound.long.1 rfl st (i := 1) (by decide : 1 ∈ upTo 3) y hy
  rw [ey] at nm
  exact ⟨c, xs, n, hn, s, P, st, h1.trans e1, h2.trans e2, nm, fun t => ⟨(low t).1, e3 ▸ (low t).2⟩, hP⟩
/-- They hand the key on. Each honest member of the second record takes a share of the same secret from its parcel, under a new name. -/
theorem Keyring.move_run (h : Keyring κ sd) (good : dec.Good) (s : Sharing) (P : Fin 1280 → Fq[X]) (hs : s.name.length = 64) (hP : ∀ t, (P t).natDegree ≤ 1) :
    let W := cast κ sd dec pts w
    ∃ c xs, start W.O (W.x₂ w s) W.me (fun i => W.link (W.slot₁ i)) Cast.fresh (fun i => some (W.share w s P i)) W.here₁ = some (c, xs) ∧
    (W.run H E Ends 4 c xs).1 = .gifts ∧ ∃ nm : Bytes, ∃ Q : Fin 1280 → Fq[X], nm ≠ s.name ∧
      (∀ t, (Q t).natDegree ≤ 1 ∧ (Q t).eval 0 = (P t).eval 0) ∧ ∀ j ∈ W.here₂, ∃ b, (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels ∧
      128 ≤ b.length ∧ b.length < 2 ^ 62 ∧ made W.O (b.take 64) (cut b 64 64) s.rho s.t = ⟨s.rho, s.t, nm⟩ ∧
      ∃ y, receive W.O W.dec (identity W.κ W.ids (W.a₂ j) (List.ofFn (0 : Seed))) (W.x₂ w s) j (W.link (W.slot₂ j)) none b = .ok y ∧
        y.1.s1 = fun t => (Q t).eval (j : Fq) := by
  intro W
  have v : (W.x₂ w s).Valid W.O := ⟨h.valid₁, by simp [Cast.x₂, Job.task], by rintro _ ⟨⟩; exact ⟨h.valid₂ _, (name_eq (h.formed₁ (w := w))).symm⟩,
    by simp [Cast.x₂, Job.task], by rintro _ ⟨⟩ _ ⟨⟩; rfl, nofun, nofun⟩
  obtain ⟨c, xs, st, hl, q⟩ := reshares (O := W.O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := fun _ _ _ _ => none) (W.x₂ w s) W.me _ _ _ s
    (second κ sd s.name) P h.sound rfl rfl rfl (h.committed₁ rfl v) hP fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩
  replace hl : c.batch.listed = upTo 3 := hl
  obtain ⟨h1, -, h2, ⟨Q, hQ, h3⟩, -⟩ := q (fun i hi => h.works₁ rfl (hl ▸ hi) (by simp) (by decide) _) fun i hi => h.works₁ rfl (hl ▸ hi) (by simp) (by decide) _
  have some (j) (hj : j ∈ upTo 3) : ∃ b, (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels := by
    have := mem_upTo.1 hj
    have hj' : j ∈ (second κ sd s.name).all := mem_upTo.2 (by show 0 < j ∧ j ≤ 4; omega)
    rw [← h2] at hj'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj'
    exact ⟨a.2, ha⟩
  have each := fun j (hj : j ∈ upTo 3) b (hb : (j, b) ∈ (W.run H E Ends 4 c xs).2.1.parcels) v =>
    have := mem_upTo.1 hj
    have four : j ∈ upTo 4 := mem_upTo.2 (by omega)
    received good rfl rfl (h3 (j, b) hb (identity W.κ W.ids (W.a₂ j) v) (W.link (W.slot₂ j)) ((key₂ four).1.trans (h.vk_eq (by omega) _).symm)
      (by rw [link₂_eq hj, (key₂ four).2.1]; exact congrArg (flat κ).kemKey (seed_eq _)) (by rintro _ _ _ ⟨⟩; rfl))
  refine ⟨c, xs, st, h1, (made W.O c.batch.sid (W.run H E Ends 4 c xs).2.1.view s.rho s.t).name, Q, ?_, fun t => (hQ t).2, fun j hj => ?_⟩
  swap
  · obtain ⟨b, hb⟩ := some j hj
    have got := each j hj b hb (List.ofFn (0 : Seed))
    exact ⟨b, hb, got.2.1, got.2.2.1, got.2.2.2.symm, _, got.1, rfl⟩
  obtain ⟨b, hb⟩ := some 1 (by decide)
  have got := each 1 (by decide) b hb
  obtain ⟨u, hu, short⟩ := lead_short (Party.Witness.start_lead st)
  have sid := sid_eq (x := W.x₂ w s) rfl (short.trans_lt (by show 1 + (3 + 1) * (1 + (1632 + 4627)) < _; norm_num)) hu
  rw [name₂ hs] at sid
  have lv : (W.run H E Ends 4 c xs).2.1.view.length ≤ b.length := by
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb
    rw [← (Prod.mk.inj e).2, Lead.giftHead]
    simp only [List.length_append]; omega
  have lk : (keyName W.O s.rho s.t).length = 64 := List.length_ofFn
  have : b.length < 2 ^ 62 := (got []).2.2.1
  intro e
  simp only [made] at e
  erw [digest_eq (by simp only [List.length_append, sid, lk, List.length_replicate]; omega), if_neg (by decide), if_pos (by decide), sid] at e
  have e := congrArg (·.getD 0 0) e
  exact absurd (add_eq_left.1 e) (by decide)
theorem coded (w : Bool) : Coded w (setup w) :=
  ⟨le_rfl, by
    have : (setup w).C = Ici (4 : Fin 132) := by ext j; simp [Fin.le_def]
    rw [this, Fin.card_Ici]; exact le_rfl, (Witness.coded w).2.2.1,
    fun T f c n x m => by simp only [Option.elim_some, Nat.unpair_pair]⟩
attribute [local irreducible] keyPrepare keyFinish in
/-- For either width, each key on whose seed ExpandA ends and each message that some tape signs, some points give all that the run needs. -/
theorem Keyring.plot (h : Keyring κ sd) (good : dec.Good) (keeps : Keeps dec) (w : Bool) {k : KeyDraw} (hE : Ends k.2.2) {M : Bytes} {φ : Sharing → Bytes → Prop}
    (signs : ∃ τ : ℕ → Fq, ∀ (x : Task) (s : Sharing), x.wide = w → s.rho = k.2.2 → s.t = image (E k.2.2) k.key → ∃ r σ w1 b,
      (x.suite.prepare (E s.rho) fun i => τ i).run.2 = some r ∧ signed H E x.suite s k.material.s1 M r = some (σ, w1) ∧
      assemble (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w1 = some b ∧ φ s b) :
    ∃ pts old new P Q σ b, (cast κ sd dec pts w).Plot w H E Ends assemble k old new P Q M σ b ∧ φ new b := by
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  obtain ⟨τ, hτ⟩ := signs
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let pts := points (fun t => Circuit.nth (Ψ (κ₀, k)).1 (t - 2944)) fun t => τ (t - 2944)
  obtain ⟨c, xs, n, hn, old, P, st, o1, o2, o3, o4, stored⟩ := h.key_run (H := H) (E := E) (w := w) (pts := pts) keeps hE hk
    fun i hi => if_pos (mem_upTo.1 hi).2
  obtain ⟨c', xs', st', gifts, nm, Q, ne, hQ, each⟩ := h.move_run (H := H) (E := E) (Ends := Ends) (w := w) (pts := pts) good old P o3 fun t => (o4 t).1
  let new : Sharing := ⟨old.rho, old.t, nm⟩
  let x := (cast κ sd dec pts w).x₃ w old new
  obtain ⟨r, σ, w1, b, hr, hσ, hb, hφ⟩ := hτ x new rfl o1 o2
  have v : x.Valid (world κ pts) := ⟨h.valid₂ _, by simp [x, Cast.x₃, Job.task], nofun, by simp [x, Cast.x₃, Job.task], nofun, nofun,
    fun _ => ⟨le_rfl, (by decide : 1 ≤ 64), le_rfl, (by decide : 1 ≤ 8)⟩⟩
  have apart : (List.replicate 64 (1 : Fin 256)) ≠ List.replicate 64 2 := by decide
  exact ⟨pts, old, new, P, Q, σ, b, {
    first := h.seated₁
    second := h.seated₂ o3
    parents := ⟨rfl, (name_eq (h.formed₁ (w := w))).symm⟩
    apart := ⟨fun e => apart ((purpose_eq (h.formed₁ (w := w))).symm.trans (e.trans (purpose_eq (h.formed₂ (w := w) o3)))),
      fun e => apart ((name_eq (h.formed₁ (w := w))).symm.trans (e.trans (name_eq (h.formed₂ (w := w) o3)))), ne⟩
    outside := ⟨3, (by decide : 3 ∈ upTo 3), fun m => by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      have := mem_upTo.1 hi
      have := h.apart i (mem_upTo.2 (by omega)) 4 (by decide) (e.trans (h.vk_eq (w := w) (k := 3) (by omega) []))
      omega⟩
    room := ⟨show 3 + 3 ≤ 2 ^ 30 by norm_num, show 2 * 3 + 3 ≤ 2 ^ 40 by norm_num, (by decide : 3 ≤ 128), (by decide : 3 ≤ 3 + 1)⟩
    one := fun u B hu e => (sid_eq rfl hu e).trans (by erw [name₁]; rfl)
    key := ⟨o1, o2, o1 ▸ hE, fun t => ⟨(o4 t).1, (o4 t).2, (hQ t).1, (hQ t).2.trans (o4 t).2⟩⟩
    makes := ⟨c, xs, n, hn, st, stored⟩
    moves := ⟨c', xs', st', gifts, each⟩
    sound := h.sound
    keeps
    lucky := lucky
    committed := h.committed₂ rfl v
    headed := fun _ hl i hi => h.works₂ rfl (show i ∈ (cast κ sd dec pts w).here₂ from hl ▸ hi) (by simp) (by decide) _
    tape := ⟨fun i => τ i, r, w1, fun u B _ e hl i => by
      obtain ⟨b1, b2, b3⟩ := Party.Witness.batch_form h.sound e
      have := suite_len x; have hi : i.val < x.suite.len := i.2
      have len : B.len = (2944 + 1 * x.suite.len + 2 - 1) / 2 + 16 := by
        rw [b3, hl, ← Nat.ceilDiv_eq_add_pred_div]
        show (2944 + 1 * x.suite.len) ⌈/⌉ ((if Kind.sign = .sign then 3 else 3) - 1) + 16 = _
        rw [ite_self]
      exact (clear_eq (τ := fun t => τ (t - 2944)) 3 le_rfl (fun j hj => ⟨link₂_eq hj, if_neg (by have := mem_upTo.1 hj; omega)⟩) hl b2 b1
        (by omega) (by omega)).trans (congrArg τ (Nat.add_sub_cancel_left ..)), hr, hσ, hb⟩
    premises := fun 𝒜 a => by
      obtain ⟨e, he⟩ := encodes (setup w) (flat κ) (2 ^ 30)
      refine ⟨e, he, coded w, (by decide : 132 ≤ 2 ^ 20), le_rfl, (by norm_num : 2 ^ 30 ≤ 2 ^ 40), h.sizes, good, a, by norm_num, ?_, ?_, le_rfl⟩
      · show 2 ^ 128 + (2 ^ 23 + 32 * 132) * (2 ^ 100 + 2 ^ 40) ≤ 2 ^ 250; norm_num
      · show 300 * (2 ^ 100 + 2 ^ 40) ≤ 2 ^ 250; norm_num }, hφ⟩
/-- All approvals have one digest. -/
theorem pass (M : Bytes) (ap : ℕ → Bytes × Bytes) (h : ∀ j, (ap j).1.length ≤ 255 ∧ (ap j).2.length < 2 ^ 31) : (cast κ sd dec pts w).Pass ap M :=
  fun j => ⟨(h j).1, (h j).2, (digest_zero (by decide) _).trans (digest_zero (by decide) _).symm⟩
/-- The second record has one foreign key, three honest members and the threshold three, and the first one has three honest members. -/
theorem Keyring.counts (h : Keyring κ sd) (old : Sharing) : let W := cast κ sd dec pts w
    foreign W.κ W.ids (W.c₂ old) = 1 ∧ (W.c₂ old).T = 3 ∧ W.here₂ = [1, 2, 3] ∧ W.here₁.length = 3 := ⟨h.foreign₂ _, rfl, rfl, rfl⟩
end Gyre.Party.Many.Witness.Board
