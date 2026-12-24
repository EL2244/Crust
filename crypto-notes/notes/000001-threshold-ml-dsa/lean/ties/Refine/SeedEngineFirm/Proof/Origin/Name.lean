import Refine.SeedEngineFirm.Proof.Origin
/-! # An origin names a wire -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)
namespace Origin
variable {P Q : Plan} {w v : ℕ}

theorem le_cut {n a b} {x y : Bytes} (h : le n a ++ x = le n b ++ y) (ha : a < 256 ^ n) (hb : b < 256 ^ n) : a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have := congrArg number h1
  rw [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact ⟨this, h2⟩
theorem family_inj {y z : Family} (h : familyCode y = familyCode z) : y = z := by
  cases y <;> cases z <;> simp only [familyCode, Prod.mk.injEq, ← UScalar.eq_equiv] at h <;> simp_all
theorem ring_inj {a b : Batch.Ring} (h : ringCode a = ringCode b) : a = b := by
  cases a <;> cases b <;> simp only [ringCode, Prod.mk.injEq, ← UScalar.eq_equiv] at h <;> simp_all
theorem stream_inj {a b : Use} (h : streamCode a = streamCode b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [streamCode] at h
/-- The units of firm plans. -/
def Single (u : program.Unit) : Prop := u = .Word ∨ u = .String ∨ u = .Short ∨ ∃ b, u = .Number b
theorem Single.plain {u} (h : Single u) : u ≠ .Up ∧ u ≠ .Down ∧ u ≠ .Small := by rcases h with rfl | rfl | rfl | ⟨_, rfl⟩ <;> simp
theorem unit_inj {ring : Batch.Ring} {u u'} (h : FitsUnit ring u) (h' : FitsUnit ring u') (s : Single u) (s' : Single u') : u = u' := by
  have num {n u u'} (h : Numbered n u) (h' : Numbered n u') : u = u' := by
    obtain ⟨b, rfl, e⟩ := h; obtain ⟨b', rfl, e'⟩ := h'; rw [UScalar.eq_of_val_eq (e.trans e'.symm)]
  have := s.plain
  have := s'.plain
  cases ring <;> simp only [FitsUnit] at h h'
  case Z n => exact num (by tauto) (by tauto)
  case L n => exact num h h'
  case P => exact (h.resolve_right (by tauto)).trans (h'.resolve_right (by tauto)).symm
  all_goals exact h.trans h'.symm
/-- What a firm plan gives on a wire that is drawn at place a of region r. -/
structure Small (P : Plan) (w : ℕ) (r a : Usize) : Prop where
  inside : r.val < P.regions.val.length
  slot : (region P r.val).slot.val < 256 ^ 1
  count : (node P w).count.val < 256 ^ 4
  family : let y := familyCode (region P r.val).family; y.1 < 256 ^ 4 ∧ y.2.1 < 256 ^ 1 ∧ y.2.2 < 256 ^ 1
  ring : let y := ringCode (node P w).ring; y.1 < 256 ^ 1 ∧ y.2 < 256 ^ 1
  place : (region P r.val).start.val < 256 ^ 8 ∧ a.val < 256 ^ 8
  unit : FitsUnit (node P w).ring (region P r.val).unit ∧ Single (region P r.val).unit
theorem slots_le (F : FirmOk P) : P.terms.slots.val < 32 := by obtain ⟨-, -, _, -, -, -, _⟩ := F.terms; omega
theorem small (F : FirmOk P) (hw : w < P.nodes.val.length) {r a} (e : (node P w).op = .Drawn r a) : Small P w r a := by
  obtain ⟨-, -, hc, -, ok⟩ := F.nodes w hw
  rw [e] at ok
  obtain ⟨hr, ha, -, -, fit⟩ := ok
  have m : region P r.val ∈ P.regions.val := region_eq hr ▸ List.getElem_mem hr
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := F.draw.1.regions _ m
  have := slots_le F
  have := cap_eq
  refine ⟨hr, by omega, by omega, ?_, ?_, ⟨by omega, by omega⟩, fit, F.draw.2 _ m⟩
  · cases c : (region P r.val).family with
    | All => simp [familyCode]
    | Known j U => have := h4 _ _ c; exact ⟨U.hBounds, by simp [familyCode], by simp only [familyCode]; omega⟩
    | One U => exact ⟨U.hBounds, by simp [familyCode]⟩
  · have := F.rings.1
    have k := F.rings.2 _ (node_eq hw ▸ List.getElem_mem hw)
    rcases k with (k | k | k | k) | (k | k) | ⟨n, -, ⟨k, _⟩ | ⟨k, _⟩⟩ <;> rw [k] <;> simp only [ringCode] <;> omega
theorem drawn_form {k} (h : drawnOrigin P k w ≠ []) : w < P.nodes.val.length ∧ ∃ r a, (node P w).op = .Drawn r a ∧ ∀ x,
    let G := region P r.val; let y := familyCode G.family; let n := node P w
    drawnOrigin P k w ++ x = le 1 k ++ (le 1 G.slot.val ++ (le 4 n.count.val ++ (le 4 y.1 ++ (le 1 y.2.1 ++ (le 1 y.2.2 ++ (le 1 (streamCode G.stream) ++
      (le 1 (ringCode n.ring).1 ++ (le 1 (ringCode n.ring).2 ++ (le 8 G.start.val ++ (le 8 a.val ++ x)))))))))) := by
  unfold drawnOrigin at h ⊢
  dsimp only at h ⊢
  split at h
  · next r a e =>
    split at h
    · next c => exact ⟨c.1, r, a, e, fun x => by simp only [if_pos c, originHead, List.append_assoc]⟩
    · exact absurd rfl h
  · exact absurd rfl h
theorem stream_lt (u : Use) : streamCode u < 256 ^ 1 := by cases u <;> simp [streamCode]
theorem drawn_same (F : FirmOk P) (F' : FirmOk Q) {k k' x y} (hk : k < 256 ^ 1) (hk' : k' < 256 ^ 1) (h : drawnOrigin P k w ≠ [])
    (h' : drawnOrigin Q k' v ≠ []) (e : drawnOrigin P k w ++ x = drawnOrigin Q k' v ++ y) : k = k' ∧ x = y ∧ OnePlace P Q w v := by
  obtain ⟨hw, r, a, o, f⟩ := drawn_form h
  obtain ⟨hv, s, b, o', f'⟩ := drawn_form h'
  have S := small F hw o
  have T := small F' hv o'
  rw [f x, f' y] at e
  obtain ⟨e0, e⟩ := le_cut e hk hk'
  obtain ⟨e1, e⟩ := le_cut e S.slot T.slot
  obtain ⟨e2, e⟩ := le_cut e S.count T.count
  obtain ⟨e3, e⟩ := le_cut e S.family.1 T.family.1
  obtain ⟨e4, e⟩ := le_cut e S.family.2.1 T.family.2.1
  obtain ⟨e5, e⟩ := le_cut e S.family.2.2 T.family.2.2
  obtain ⟨e6, e⟩ := le_cut e (stream_lt _) (stream_lt _)
  obtain ⟨e7, e⟩ := le_cut e S.ring.1 T.ring.1
  obtain ⟨e8, e⟩ := le_cut e S.ring.2 T.ring.2
  obtain ⟨e9, e⟩ := le_cut e S.place.1 T.place.1
  obtain ⟨e10, rest⟩ := le_cut e S.place.2 T.place.2
  obtain rfl := UScalar.eq_of_val_eq e10
  have ring := ring_inj (Prod.ext e7 e8)
  exact ⟨e0, rest, r, s, a, o, o', stream_inj e6, family_inj (Prod.ext e3 (Prod.ext e4 e5)), unit_inj S.unit.1 (ring ▸ T.unit.1) S.unit.2 T.unit.2,
    UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e9, ring, UScalar.eq_of_val_eq e2⟩
theorem forms (h : origin P w ≠ []) : w < P.nodes.val.length ∧ (origin P w = drawnOrigin P 0 w ∨
    (∃ a, (node P w).op = .Low a ∧ origin P w = drawnOrigin P 1 a.val) ∨ ∃ U, (node P w).op = .OfSet U ∧ ∀ x, origin P w ++ x =
      le 1 2 ++ (le 1 (node P w).slot.val ++ (le 4 (node P w).count.val ++ (le 4 U.val ++ x)))) := by
  unfold origin at h ⊢
  dsimp only at h ⊢
  split at h
  swap
  · exact absurd rfl h
  next c =>
  refine ⟨c, ?_⟩
  simp only [if_pos c]
  split
  · next U e => exact .inr (.inr ⟨U, e, fun x => by simp only [originHead, List.append_assoc]⟩)
  · next a e => exact .inr (.inl ⟨a, e, rfl⟩)
  · exact .inl rfl
theorem not_set {k x y} (h : drawnOrigin P k w ≠ []) (hk : k < 2) : drawnOrigin P k w ++ x ≠ le 1 2 ++ y := fun e => by
  obtain ⟨-, _, _, -, f⟩ := drawn_form h
  have := (le_cut ((f x).symm.trans e) (by omega) (by omega)).1
  omega
theorem names (F : FirmOk P) (F' : FirmOk Q) {x y} (h : origin P w ≠ []) (h' : origin Q v ≠ []) (e : origin P w ++ x = origin Q v ++ y) :
    x = y ∧ OneOrigin P Q w v := by
  obtain ⟨hw, c | ⟨a, o, c⟩ | ⟨U, o, c⟩⟩ := forms h <;> obtain ⟨hv, d | ⟨b, o', d⟩ | ⟨V, o', d⟩⟩ := forms h' <;>
    rw [c, d] at e
  · exact (drawn_same F F' (by omega) (by omega) (c ▸ h) (d ▸ h') e).2.imp_right .inl
  · exact absurd (drawn_same F F' (by omega) (by omega) (c ▸ h) (d ▸ h') e).1 (by omega)
  · exact absurd e (not_set (c ▸ h) (by omega))
  · exact absurd (drawn_same F F' (by omega) (by omega) (c ▸ h) (d ▸ h') e).1 (by omega)
  · exact (drawn_same F F' (by omega) (by omega) (c ▸ h) (d ▸ h') e).2.imp_right fun k => .inr (.inl ⟨a, b, o, o', k⟩)
  · exact absurd e (not_set (c ▸ h) (by omega))
  · exact absurd e.symm (not_set (d ▸ h') (by omega))
  · exact absurd e.symm (not_set (d ▸ h') (by omega))
  · obtain ⟨-, -, c1, s1, -⟩ := F.nodes w hw
    obtain ⟨-, -, c2, s2, -⟩ := F'.nodes v hv
    have := slots_le F
    have := slots_le F'
    have := cap_eq
    obtain ⟨-, e⟩ := le_cut e (by omega) (by omega)
    obtain ⟨e1, e⟩ := le_cut e (by omega) (by omega)
    obtain ⟨e2, e⟩ := le_cut e (by omega) (by omega)
    obtain ⟨e3, rest⟩ := le_cut e U.hBounds V.hBounds
    obtain rfl := UScalar.eq_of_val_eq e3
    exact ⟨rest, .inr (.inr ⟨U, o, o', UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e2⟩)⟩
theorem drawn_there (F : FirmOk P) (hw : w < P.nodes.val.length) (h : IsDrawn P w) (k) : drawnOrigin P k w ≠ [] := by
  obtain ⟨r, a, e⟩ := h
  have S := small F hw e
  simp only [drawnOrigin, e]
  rw [if_pos ⟨hw, S.inside, S.unit.2.plain⟩]
  exact fun c => by simpa using congrArg List.length c
theorem there (F : FirmOk P) (hw : w < P.nodes.val.length) (h : IsDrawn P (lowOf P w) ∨ ∃ U, (node P w).op = .OfSet U) : origin P w ≠ [] := by
  have ok := (F.nodes w hw).2.2.2.2
  simp only [origin, if_pos hw, lowOf] at h ⊢
  split
  · exact fun c => by simpa [originHead] using congrArg List.length c
  · next a e =>
    rw [e] at h ok
    exact drawn_there F (ok.2.1.trans hw) (h.resolve_right nofun) _
  · next e1 e2 =>
    refine drawn_there F hw ?_ _
    split at h
    · next e => exact absurd e (e2 _)
    · exact h.resolve_right fun ⟨U, e⟩ => e1 U e
theorem total_same {G H : Region} {n m : Node} (e1 : G.stream = H.stream) (e2 : G.family = H.family) (e3 : G.unit = H.unit) (e4 : G.start = H.start)
    (e5 : n.ring = m.ring) (e6 : n.count = m.count) (aes k rid a h form u) : total aes k rid G n a h form u = total aes k rid H m a h form u := by
  simp only [total, overSets, cellAt, e1, e2, e3, e4, e5, e6]
theorem held_same (F : FirmOk P) (F' : FirmOk Q) (hw : w < P.nodes.val.length) (hv : v < Q.nodes.val.length)
    (ring : (node P w).ring = (node Q v).ring) (b : P.run = false) (b' : Q.run = false) (t : P.terms = Q.terms) (p : preparers P = preparers Q) :
    heldBits P w = heldBits Q v := by
  have plain {P w} (F : FirmOk P) (hw : w < P.nodes.val.length) : ¬ FromSmall P w := fun ⟨r, a, e, u⟩ => (small F hw e).unit.2.plain.2.2 u
  have bits {P w n} (F : FirmOk P) (hw : w < P.nodes.val.length) (b : P.run = false) (e : (node P w).ring = .Z n) : checkBits P = 22 := by
    have B : BatchOk P := by simpa [b] using F.mode
    have k := F.rings.2 _ (node_eq hw ▸ List.getElem_mem hw)
    rw [e] at k
    have : checkBits P = firmBits P := by rw [checkBits, F.kind.2.2.2.1]; rfl
    obtain ⟨m, h1, ⟨-, h2⟩ | ⟨⟨⟩, -⟩⟩ := (k.resolve_left (by simp [PlainRing])).resolve_left (by simp [ShortRing])
    have := B.alone.2.2.2
    omega
  have folds : P.parties.folds = Q.parties.folds := by
    rw [Bool.eq_iff_iff, F.senders.2.2.2.2.2, F'.senders.2.2.2.2.2, t, show P.parties.preparers = Q.parties.preparers from UScalar.eq_of_val_eq p]
  unfold heldBits
  rw [← ring]
  split
  · next n e => simp only [plain F hw, plain F' hv, if_false, held, folds, bits F hw b e, bits F' hv b' (ring ▸ e)]
  all_goals rfl
theorem points (F : FirmOk P) (F' : FirmOk Q) (hw : w < P.nodes.val.length) (hv : v < Q.nodes.val.length) (h : OnePlace P Q w v)
    (b : P.run = false) (b' : Q.run = false) (t : P.terms = Q.terms) (p : preparers P = preparers Q) (aes k names) :
    (allDrawn aes P k names).points w = (allDrawn aes Q k names).points v ∧ (allDrawn aes P k names).values w = (allDrawn aes Q k names).values v := by
  obtain ⟨r, s, a, o, o', e1, e2, e3, e4, e5, e6, e7⟩ := h
  have first {P w r a} (F : FirmOk P) (hw : w < P.nodes.val.length) (b : P.run = false) (e : (node P w).op = .Drawn r a) :
      (region P r.val).«name».1.val = 0 := by
    have B : BatchOk P := by simpa [b] using F.mode
    have hr := (small F hw e).inside
    exact (B.draw.2.regions _ (region_eq hr ▸ List.getElem_mem hr)).1
  simp only [allDrawn, drawnOn, o, o', first F hw b o, first F' hv b' o', if_true, true_and, total_same e1 e2 e3 e5 e6 e7, e2, e4, t,
    held_same F F' hw hv e6 b b' t p, and_self]

end Origin
theorem originsName_holds : OriginsName := fun _ _ _ _ F F' => ⟨Origin.there F, fun _ _ => Origin.names F F',
  fun hw hv => Origin.points F F' hw hv⟩

end Refine.SeedEngineFirm.Proof
