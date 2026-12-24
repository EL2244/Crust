import Refine.Rime.Witness.GatedSession
import Refine.Rime.Proof.Gated.Forms
/-! # Bound sessions: whole honest runs on the translated code, from key generation with locks to a signature -/
noncomputable section
namespace Rime.Tie.Gated.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Finset
open Common hiding fixed
open Tie.Witness Tie.Witness.Whole
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
variable [Form]
set_option linter.unusedSectionVars false
section
variable {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (fresh : Key)
/-- Each lock is the head of the one stream, which is not zero. -/
def lock : Seed := stream.cut 0 48
omit [Form] in
theorem lock_ne : lock ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
theorem one_stream (y : Bytes) (h : y.length ≠ 104) : (oracles toy).shake256 y = stream := if_neg h
theorem lock_eq (ps V) : lockAt (oracles toy) ps V = lock := by
  show ((oracles toy).shake256 (frame "rime/keygen/open" [B.bytes ps, B.bytes V])).cut 0 48 = _
  rw [one_stream toy _ (by simp [frame, padded, ascii, le64])]; rfl
theorem view_eq (V k es) : Tie.hk (oracles toy) (.view V k es []) = stream.cut 0 64 := by
  show ((oracles toy).shake256 (frame "rime/keygen/view" [B.bytes V, le16 k, digs es, []])).cut 0 64 = _
  rw [one_stream toy _ (by simp [frame, padded, ascii, le64, le16]; omega)]
def locked (j : Fin ρ.n) : List Seed :=
  (e₄ toy fresh j).elim [] (fun op => [BoundSessions.unlock op ((above (G := G (fns ρ) (caps toy)) j).map fun _ => lock)]) ++
    (BoundSessions.dealers (G := G (fns ρ) (caps toy)) j).map fun _ => lock
theorem locked_length (j) : (locked toy fresh j).length = BoundSessions.fourLength (G := G (fns ρ) (caps toy)) j := by
  simp only [locked, e₄, openingAt, BoundSessions.fourLength]; split <;> simp [Nat.add_comm]
theorem unlocked : BoundSessions.openingOf (G := G (fns ρ) (caps toy)) (locked toy fresh) = e₄ toy fresh := funext fun m => by
  rw [BoundSessions.openingOf, e₄, openingAt]; split
  · rfl
  rename_i deals
  have : ((above (G := G (fns ρ) (caps toy)) m).map fun l => (locked toy fresh l).getD
      ((if dealtBy (G := G (fns ρ) (caps toy)) l = [] then 0 else 1) + (BoundSessions.dealers l).idxOf m) 0) = (above m).map fun _ => lock := List.map_congr_left fun l hl => by
    have k := List.idxOf_lt_length_of_mem (show m ∈ BoundSessions.dealers (G := G (fns ρ) (caps toy)) l from
      List.mem_filter.2 ⟨(mem_below ..).2 ((mem_above ..).1 hl), by simpa using deals⟩)
    simp only [locked, e₄, openingAt]; split <;> simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, k, Nat.add_comm 1]
  rw [this, locked, e₄, openingAt, if_neg deals]
  exact congrArg some (fold_twice id _ _)
def up (i j : Fin ρ.n) : Dig × Dig := if i < j then (giveAt (oracles toy) i (drawOf toy fresh i) (vw₂ toy fresh) (e₂ toy fresh) j,
  upAt (oracles toy) i (drawOf toy fresh i) (vw₂ toy fresh) (e₂ toy fresh) j) else 0
def s₁ (i : Fin ρ.n) : Run (fns ρ) (caps toy) := .one (drawOf toy fresh i) (roleOf toy fresh i) (e₁ toy fresh i)
def s₂ (i : Fin ρ.n) : Run (fns ρ) (caps toy) := .two (drawOf toy fresh i) (roleOf toy fresh i) (vw₁ toy fresh) (e₁ toy fresh) (e₂ toy fresh i, 0)
def s₃ (i : Fin ρ.n) : Run (fns ρ) (caps toy) := .three (drawOf toy fresh i) (roleOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh)
  (e₁ toy fresh) (coins toy fresh).1 (coins toy fresh).2 (up toy fresh i) (e₃ toy fresh i)
def s₄ (i : Fin ρ.n) : Run (fns ρ) (caps toy) := .four (drawOf toy fresh i) (roleOf toy fresh i) (vw₂ toy fresh) (vw₃ toy fresh)
  (coins toy fresh).1 (coins toy fresh).2 (e₃ toy fresh) (links toy fresh i) (got toy fresh i) (locked toy fresh i)
theorem step₁ (i) : run (oracles toy) () (BoundSessions.Model.round tests (description toy) (seedOf i) i (s₁ toy fresh i) (.one (e₁ toy fresh))) =
    some (.two (e₂ toy fresh i, 0), some (s₂ toy fresh i)) := by
  rw [s₁, run_one _ _ _ _ _ _ _ _ (shaped₁ toy fresh), if_pos ⟨rfl, blame₁ toy fresh⟩]; rfl
theorem step₂ (i) : run (oracles toy) () (BoundSessions.Model.round tests (description toy) (seedOf i) i (s₂ toy fresh i) (.two fun j => (e₂ toy fresh j, 0))) =
    some (.three (e₃ toy fresh i) ((above (G := G (fns ρ) (caps toy)) i).map (parcel toy fresh i)), some (s₃ toy fresh i)) := by
  rw [s₂, run_two, if_pos ⟨rfl, blame₂ toy fresh⟩, piecesAt]
  simp only [Tie.run_piece, piece_at]
  rw [show ∀ l : List (PieceSet (G (fns ρ) (caps toy))), l.mapM (fun _ => some ((0 : Fin 64), (0 : Pair))) = some (l.map fun _ => (0, 0)) from
    fun l => by induction l <;> simp [*]]; rfl
theorem step₃ (i) : run (oracles toy) () (BoundSessions.Model.round tests (description toy) (seedOf i) i (s₃ toy fresh i)
    (.three (e₃ toy fresh) (parcel toy fresh · i))) = some (.four (locked toy fresh i), some (s₄ toy fresh i)) := by
  have plain := Whole.step₃ toy fresh i
  rw [r₃, Tie.run_three _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fits₃ toy fresh i)] at plain
  split at plain
  swap; · cases plain
  rw [s₃, run_three _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fits₃ toy fresh i), if_pos ‹_›]
  simp only [lockedAt, lock_eq]
  rw [show (fun j => if j < i then Tie.hk (oracles toy) (.give (downAt (oracles toy) i (drawOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh)
    (parcel toy fresh · i) j)) else (up toy fresh i j).1) = links toy fresh i from funext fun j => by unfold links up upper; split_ifs <;> rfl]
  rfl
theorem last_eq : lastView (oracles toy) (vw₃ toy fresh) (locked toy fresh) = vw₄ toy fresh := (view_eq ..).trans (view_eq ..).symm
theorem step₄ (hρ : ρ ∈ served) (i) : run (oracles toy) () (BoundSessions.Model.round tests (description toy) (seedOf i) i (s₄ toy fresh i)
    (.four (locked toy fresh))) = some (.certification (vw₄ toy fresh) (publics toy fresh) ((record toy fresh).certifications i), none) := by
  rw [s₄, run_four _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ (locked_length toy fresh), unlocked, last_eq, if_pos ⟨rfl, blame₄ toy fresh hρ⟩, Tie.run_load]
  erw [if_pos (loads toy (publics_ids toy fresh) (publics_img toy fresh hρ) _ _).1]; rfl
end
section
variable [rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p d} {R : Links φ κ} (K : Keys O p d R) (Y : Relays O p d R)
include K in
theorem replies {s : Fin ρ.n → Key} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {q : Fin ρ.n → Text} {r : Fin ρ.n → Reply φ κ}
    (ha : ∀ j, R.locked j (s j) (a j) (a' j)) (hq : ∀ j, IsReply j (a' j) (bytes (q j).val) (r j)) {out : Fin ρ.n → _}
    (ho : ∀ j, run O () (BoundSessions.Model.round tests p (s j) j (a' j) (r j)) = some (out j)) :
    ∃ next : Fin ρ.n → keygen.Next, ∀ j, keygen.KeyGen.reply (a j) (q j).deref = ok (.Ok (next j)) ∧ match next j, out j with
      | .Round b c, (e, some b') => bytes c.val = messageBytes e ∧ R.locked j (s j) b b'
      | .Certified c, (e, none) => bytes c.val = messageBytes e
      | _, _ => False := by
  have := fun j => spec_imp_exists (K.reply j (s j) (a j) (a' j) (q j).deref (ha j))
  choose z er hr using this
  have := fun j => gives ((hr j).2 (r j) (by rw [deref_val]; exact hq j)) (ho j)
  choose next en hn using this
  exact ⟨next, fun j => ⟨en j ▸ er j, hn j⟩⟩
include K in
theorem rounds {s : Fin ρ.n → Key} {y y'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m q : Fin ρ.n → Text} {r : Fin ρ.n → Reply φ κ}
    (st : Whole.Step (keygen.Relay.round y) m q y') (ha : ∀ j, R.locked j (s j) (a j) (a' j)) (hq : ∀ j, IsReply j (a' j) (bytes (q j).val) (r j))
    {e : Fin ρ.n → _} {b' : Fin ρ.n → _} (ho : ∀ j, run O () (BoundSessions.Model.round tests p (s j) j (a' j) (r j)) = some (e j, some (b' j))) :
    ∃ (b : Fin ρ.n → _) (c : Fin ρ.n → Text), Round y y' m a (fun j => .Round (b j) (c j)) ∧ (∀ j, bytes (c j).val = messageBytes (e j)) ∧
      ∀ j, R.locked j (s j) (b j) (b' j) := by
  obtain ⟨next, h⟩ := replies K ha hq ho
  have (j : Fin ρ.n) : ∃ b c, next j = .Round b c ∧ bytes c.val = messageBytes (e j) ∧ R.locked j (s j) b (b' j) := by
    have := (h j).2; revert this; cases next j
    exacts [fun h => ⟨_, _, rfl, h⟩, False.elim]
  choose b c en hc hb using this
  exact ⟨b, c, ⟨q, st, fun j => (h j).1.trans (by rw [en])⟩, hc, hb⟩
include Y in
theorem early_step (small : ρ.n ≤ 5) {y t t'} {m : Fin ρ.n → Text} (h : Heard φ κ) (hy : R.relay y t) (four : ¬ t matches .four ..)
    (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t') :
    ∃ q y', Whole.Step (keygen.Relay.round y) m q y' ∧ R.relay y' t' ∧ ∀ j, bytes (q j).val = Tie.replyBytes j (h.reply j) := by
  obtain ⟨v, hv, l⟩ := slice_of small m
  obtain ⟨⟨r, y'⟩, e, h₁⟩ := spec_imp_exists (Y.round y t v hy)
  have tk (j) : t.Takes j h (entry v.val (parties (G φ κ)) j) := by rw [hv]; erw [entry_of]; exact hm j
  simp only [uncurry'] at h₁
  rw [if_neg (by cases t <;> first | (simp [l]; done) | (cases h <;> cases hc))] at h₁
  have h₂ : match t.close O p h with
      | .error w => Refuses r w ∧ R.relay y' t
      | .ok t' => Gives r (fun out => Each out.val (parties _) fun i => Tie.replyBytes i (h.reply i)) ∧ R.relay y' t' := by
    cases t <;> first | exact h₁.2 h tk | exact absurd rfl four
  rw [hc] at h₂
  obtain ⟨⟨w, rfl, hw⟩, hy'⟩ := h₂
  obtain ⟨q, eq, hq⟩ := texts_of hw
  exact ⟨q, y', ⟨v, w, hv, e, eq⟩, hy', hq⟩
end
theorem made [rime.Ext] {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) {d R} (K : Keys (oracles toy) (description toy) d R)
    (Y : Relays (oracles toy) (description toy) d R) : ∃ data, Made d (fun j : Fin ρ.n => arr 32#usize (seedOf j)) data ∧
      bytes data.val = recordBytes (description toy) (record toy 0) := by
  let f := arr 32#usize (0 : Key)
  have ks (k : Key) : key (arr 32#usize k) = k := fixed_arr 32#usize k
  have := fun j => spec_imp_exists (K.start j (arr 32#usize (seedOf j)) f (by rw [ks]; exact lists toy j))
  choose r e₀ h₀ using this
  have := fun j => gives (h₀ j) (by rw [ks, ks]; exact run_round1 ..)
  choose z ez h₀ using this
  simp only [ks] at h₀
  obtain ⟨r', ey, y₀, rfl, hy₀⟩ := spec_imp_exists Y.new
  obtain ⟨q₁, y₁, t₁, hy₁, hq₁⟩ := early_step Y toy.small (m := fun j => (z j).2) (.one (e₁ toy 0)) hy₀ nofun
    (fun j => ⟨shaped₁ toy 0 j, (h₀ j).1.symm⟩) (by rw [Board.close, blame₁]; rfl)
  obtain ⟨a₂, m₂, u₁, hm₂, ha₂⟩ := rounds K t₁ (r := fun _ => .one (e₁ toy 0)) (a' := s₁ toy 0) (fun j => (h₀ j).2) (fun j => ⟨⟨rfl, shaped₁ toy 0⟩, (hq₁ j).symm⟩) (step₁ toy 0)
  obtain ⟨q₂, y₂, t₂, hy₂, hq₂⟩ := early_step Y toy.small (.two fun j => (e₂ toy 0 j, 0)) hy₁ nofun (fun j => (hm₂ j).symm)
    (by rw [Board.close]; erw [blame₂]; rfl)
  obtain ⟨a₃, m₃, u₂, hm₃, ha₃⟩ := rounds K t₂ (r := fun _ => .two fun j => (e₂ toy 0 j, 0)) ha₂ (fun j => ⟨rfl, (hq₂ j).symm⟩) (step₂ toy 0)
  obtain ⟨q₃, y₃, t₃, hy₃, hq₃⟩ := early_step Y toy.small (t' := .four (vw₂ toy 0) (vw₃ toy 0) (coins toy 0).1 (coins toy 0).2 (e₃ toy 0)) (.three (e₃ toy 0) (parcel toy 0)) hy₂ nofun
    (fun j => ⟨shaped₃ toy 0 j, fun l _ => Whole.parcel_length toy 0 j l, (hm₃ j).symm⟩) rfl
  obtain ⟨a₄, m₄, u₃, hm₄, ha₄⟩ := rounds K t₃ (r := fun j => .three (e₃ toy 0) (parcel toy 0 · j)) ha₃ (fun j => ⟨fits₃ toy 0 j, (hq₃ j).symm⟩) (step₃ toy 0)
  obtain ⟨v₄, hv₄, l₄⟩ := slice_of toy.small m₄
  obtain ⟨⟨r₄, y₄⟩, e₄', h₄⟩ := spec_imp_exists (Y.round y₃ _ v₄ hy₃)
  simp only [uncurry'] at h₄
  rw [if_neg (by simp [l₄])] at h₄
  have h₄ := h₄.2 (locked toy 0) fun j => ⟨locked_length toy 0 j, by rw [hv₄]; erw [entry_of]; exact (hm₄ j).symm⟩
  rw [show closeFour _ _ _ _ _ _ (locked toy 0) = .ok (.five (vw₄ toy 0) (publics toy 0)) by
    rw [closeFour, unlocked, blame₄ toy 0 hρ, ← last_eq]; rfl] at h₄
  obtain ⟨⟨w₄, rfl, hw₄⟩, hy₄⟩ := h₄
  obtain ⟨q₄, eq₄, hq₄⟩ := texts_of hw₄
  obtain ⟨next, hn⟩ := replies K ha₄ (r := fun _ => .four (locked toy 0)) (fun j => ⟨⟨rfl, locked_length toy 0⟩, (hq₄ j).symm⟩) (step₄ toy 0 hρ)
  have (j : Fin ρ.n) : ∃ c, next j = .Certified c ∧ bytes c.val = certBytes ((record toy 0).certifications j) := by
    have := (hn j).2; revert this; cases next j
    exacts [False.elim, fun h => ⟨_, rfl, h⟩]
  choose c en hc using this
  obtain ⟨u, hu, l⟩ := slice_of toy.small c
  obtain ⟨r, e₅, h₅⟩ := spec_imp_exists (Y.finish y₄ _ u hy₄)
  dsimp only at h₅
  rw [if_neg (not_not.2 l)] at h₅
  obtain ⟨data, rfl, hd⟩ := h₅.2 (record toy 0).certifications fun j => by
    rw [hu]; erw [entry_of]; exact ⟨box_length toy 0 j, (hc j).symm, rfl⟩
  exact ⟨data, ⟨f, _, a₂, a₃, a₄, _, m₂, m₃, m₄, c, y₀, y₁, y₂, y₃, y₄, u, fun j => (e₀ j).trans (by rw [ez]), ey, u₁, u₂, u₃,
    ⟨q₄, ⟨v₄, w₄, hv₄, e₄', eq₄⟩, fun j => (hn j).1.trans (by rw [en])⟩, hu, e₅⟩, hd⟩
theorem signs_at (h : Refines) (md : Form.mode ≠ .wanted) {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) : Whole.Signs ρ := by
  let X := outside (fns ρ) (oracles toy)
  have hX : Computes (fns ρ) (oracles toy) := outside_computes ..
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ρ) (caps toy)) (description toy)) (by
    have := toy.small
    have a : ((attempts ρ).elim [] le16).length ≤ 2 := by rw [attempt_length]; split <;> omega
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, R, K, Y, Sg, Co⟩ := (h _ ρ hρ _ _ hX).2.2.2 _ d (names toy) hd
  obtain ⟨data, mk, hdata⟩ := made toy hρ K Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy 0) := by rw [deref_val, hdata]; exact isRecord toy 0
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (K.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := gives (hy _ rec') (checks toy 0)
  have (j : Fin ρ.n) : ∃ x s, session.Signer.recover (arr 32#usize (seedOf j)) d data.deref = ok (.Ok x) ∧ s.i = j ∧
      (∀ S, shareOf s.E s.i S = 0) ∧ R.signer x (group toy 0) s := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf j)) data.deref)
    have k : key (arr 32#usize (seedOf j)) = seedOf j := fixed_arr 32#usize _
    obtain ⟨s, hs, hi, hz⟩ := recovers toy 0 hρ j
    have h := (h _ rec').2 j (by rw [k]; exact lists toy j)
    rw [k] at h
    obtain ⟨x, rfl, hx, -⟩ := gives h hs
    exact ⟨x, s, e, hi, hz, hx⟩
  choose x s ex hi hs hx using this
  have gy := (spec_ok _).1 (K.shows y _ hy').2.1
  exact ⟨hρ, X, _, _, _, _, d, hX, names toy, hd, _, data, y, x, mk, ey, ex, fun S => ⟨mem S, list_mem S,
    usual toy hρ (Co y _ hy') (fun j st => Sg _ _ _ st (hx j)) hi hs S gy md, paired toy hρ (Co y _ hy') (fun j st => Sg _ _ _ st (hx j)) hi hs S gy⟩⟩
omit [Form] in
/-- The runs with bound sessions, in which each lock, tag and gate is not zero: suite 1 at 2 of 3 and 3 of 4, suite 5 at 2 of 2, suite 2 at 2 of 3, and the
three suites with three attempts. -/
def Runs : Prop := @Whole.Signs { mode := .plain, bound := true } (rowFew 14) ∧ @Whole.Signs { mode := .plain, bound := true } rowThree ∧
  @Whole.Signs { mode := .plain, bound := true } rowGauss ∧ @Whole.Signs { mode := .flags, bound := true } (rowFew 6) ∧
  @Whole.Signs { mode := .plain, fewer := true, bound := true } (rowFew 3) ∧
  @Whole.Signs { mode := .flags, fewer := true, bound := true } (rowFew 3) ∧
  @Whole.Signs { mode := .plain, fewer := true, bound := true } { rowGauss with K := 3 }
omit [Form] in
theorem runs (h : ∀ [Form], Form.bound = true → Form.mode ≠ .wanted → Refines) : Runs :=
  have at' (F : Form) (b : Form.bound = true) (m : Form.mode ≠ .wanted) := @signs_at F (h b m) m
  ⟨at' _ rfl Mode.noConfusion (toyFew 14) (List.mem_append_left _ (.tail _ (.head _))),
    at' _ rfl Mode.noConfusion toyThree (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    at' _ rfl Mode.noConfusion toyGauss (List.mem_append_right _ (.head _)), at' _ rfl Mode.noConfusion (toyFew 6) (.tail _ (.head _)),
    at' _ rfl Mode.noConfusion (toyFew 3) (@lower_served { mode := .plain, fewer := true, bound := true } (rowFew 14)
      (List.mem_append_left _ (.tail _ (.head _))) 3 (by decide) (by decide) nofun),
    at' _ rfl Mode.noConfusion (toyFew 3) (@lower_served { mode := .flags, fewer := true, bound := true } (rowFew 6)
      (.tail _ (.head _)) 3 (by decide) (by decide) nofun),
    at' _ rfl Mode.noConfusion (toyGaussAt 3) (@lower_served { mode := .plain, fewer := true, bound := true } rowGauss
      (List.mem_append_right _ (.head _)) 3 (by decide) (by decide) nofun)⟩
end Rime.Tie.Gated.Witness
