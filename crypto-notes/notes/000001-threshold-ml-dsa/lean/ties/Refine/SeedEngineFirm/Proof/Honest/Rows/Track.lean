import Refine.SeedEngineFirm.Proof.Honest.Rows.Seen
/-! # Claims in work, handed values and entries as functions of the last memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {P Q : Plan} {t : Test} {x x' : Mem} {d j : ℕ} {views views' : List Bytes}

section
variable {R T : Type} [CommRing R] {C : Field R T} {cs : List (Check.Parts R)}
omit [CommRing R] in
theorem mapIdx_still {β : Type} (f : ℕ → ((ℕ → Vec) → Check.Parts R) → β) : (still cs).mapIdx f = cs.mapIdx fun s c => f s fun _ => c :=
  List.ext_getElem (by simp [still]) fun _ _ _ => by simp [still]
omit [CommRing R] in
theorem still_at {β : Type} (s : ℕ) (b : β) (f : ((ℕ → Vec) → Check.Parts R) → β) : (still cs)[s]?.elim b f = cs[s]?.elim b fun c => f fun _ => c := by
  rw [still, List.getElem?_map]; cases cs[s]? <;> rfl
theorem values_still (e : P.terms = Q.terms ∧ P.parties = Q.parties) (l) : Slots.values C P t (still cs) x' l j = Slots.values C Q t (still cs) x l j := by
  simp only [Slots.values, mapIdx_still, e.1, e.2]
theorem left_still (s) : Slots.left C (still cs) x' s = Slots.left C (still cs) x s := by simp only [Slots.left, still_at]
theorem terms_still (e : P.terms = Q.terms ∧ P.parties = Q.parties) (a : ∀ a ∈ t.lasts.val, shownAt P x' a.place.val = shownAt Q x a.place.val ∧
    x'.points a.blind.val = x.points a.blind.val) (b : ∀ a, some a ∈ t.rows.val ++ t.gap.val → x'.points a.val = x.points a.val) (gap) :
    Slots.terms C P t (still cs) x' j gap = Slots.terms C Q t (still cs) x j gap := by
  have o (u) (hu : u ∈ t.lasts.val) : Slots.opened C P x' u = Slots.opened C Q x u := by rw [Slots.opened, (a u hu).1, Slots.opened]
  have bl (l : List (Option Wire)) (hl : l ⊆ t.rows.val ++ t.gap.val) (part) : Slots.blinded C P x' j l part = Slots.blinded C Q x j l part :=
    congrArg _ (List.ext_getElem (by simp) fun i h _ => by
      simp only [List.getElem_mapIdx, preparers, e.1, e.2]
      exact elim_congr fun u hu => by rw [Slots.head, b u (hl (hu ▸ List.getElem_mem _)), Slots.head])
  have r : Slots.rowsAt C P t (still cs) x' = Slots.rowsAt C Q t (still cs) x := funext fun s => by
    simp only [Slots.rowsAt, Slots.right, Slots.claimed, still_at]
    rw [List.map_congr_left fun u hu => by rw [o u (List.mem_of_mem_filter hu)]]
  simp only [Slots.terms, bl _ (List.subset_append_left ..), bl _ (List.subset_append_right ..), r, preparers, e.1, e.2]
  rw [List.map_congr_left fun u hu => by rw [o u hu, Slots.head, (a u hu).2, left_still (x := x)]]
  rfl
end

/-- The claims of a party after l levels, in the ring of the test. -/
def Aft (P : Plan) (t : Test) (x : Mem) (τ : ℕ → Tape) (l : ℕ) : Option Spread := match t.ring with
  | .K => (afterOf fieldK P t x false τ l).map (.k <| still ·)
  | .F => (afterOf fieldF P t x false τ l).map (.f <| still ·)
  | .L n => (afterOf (fieldL (deg P) n.val) P t x false τ l).map (.l n.val <| still ·)
  | _ => (afterOf fieldP P t x false τ l).map (.p <| still ·)
theorem aft_zero (h : Sees P P t x x) (τ) : Aft P t x τ 0 = Spread.first P t x (τ 0) := by
  have key {R T : Type} [CommRing R] (C : Field R T) (mk : Claims R → Spread) :
      (afterOf C P t x false τ 0).map (mk <| still ·) = (Slots.first C P t x false (τ 0) 0).map (mk ·.1) := by
    rw [show (fun a : Claims R × ℕ => mk a.1) = mk ∘ (·.1) from rfl, ← Option.map_map, first_seen h, Option.map_map]; rfl
  unfold Aft Spread.first
  split <;> simp only [*]
theorem aft_succ {τ l σ σ'} (h : Aft P t x τ l = some σ) (e : σ.fold P t x l (τ (l + 1)) = some (some σ')) : Aft P t x τ (l + 1) = some σ' := by
  have key {R T : Type} [CommRing R] (C : Field R T) (mk : Claims R → Spread) (h : (afterOf C P t x false τ l).map (mk <| still ·) = some σ)
      (f : ∀ u, (mk u).fold P t x l (τ (l + 1)) = (Slots.fold C P t u x l (τ (l + 1)) 0).map (·.1.map mk)) :
      (afterOf C P t x false τ (l + 1)).map (mk <| still ·) = some σ' := by
    obtain ⟨cs, q, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [f, show (fun a : Option (Claims R) × ℕ => a.1.map mk) = Option.map mk ∘ (·.1) from rfl, ← Option.map_map, fold_still] at e
    rw [afterOf, q, Option.bind_some]
    generalize foldOf C _ _ _ _ _ = o at e ⊢
    rcases o with _ | _ | _ <;> simp_all
  unfold Aft at h ⊢
  split at h <;> exact key _ _ h fun _ => rfl
theorem aft_seen (h : Sees Q P t x x') {τ τ' : ℕ → Tape} (l) (e : ∀ i ≤ l, τ' i = τ i)
    (k : ∀ i < l, keptAt P x' (nats t.levels.val)[i]! = keptAt Q x (nats t.levels.val)[i]!) : Aft P t x' τ' l = Aft Q t x τ l := by
  unfold Aft
  simp only [after_seen h false l e k, show deg P = deg Q by rw [deg, h.terms.1, deg]]
theorem aft_still {τ l σ} (h : Aft P t x τ l = some σ) : (∃ cs, σ = .k (still cs)) ∨ (∃ cs, σ = .f (still cs)) ∨ (∃ cs, σ = .p (still cs)) ∨
    ∃ n cs, σ = .l n (still cs) := by
  unfold Aft at h
  split at h <;> obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr (.inr ⟨_, _, rfl⟩)), .inr (.inr (.inl ⟨_, rfl⟩))]

/-- All that the first claims read is there. -/
def Lined (P : Plan) (t : Test) (x : Mem) : Prop := (∀ a ∈ t.lasts.val, (x.points a.mask.val).There) ∧ ∀ i ∈ order t,
  (∀ w ∈ rowWires (line P i), (x.points w).There) ∧ ∀ u ∈ (line P i).public, (x.publics u.val).There
theorem lined_of (h : Slots.RowsThere P t x) : Lined P t x := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨a, b, c, -, e⟩ := h.2 i hi
  refine ⟨fun w hw => ?_, fun u hu => (c u hu).1⟩
  simp only [rowWires, nats, List.mem_append, List.map_append, List.mem_map, List.mem_flatMap, Option.mem_toList] at hw a
  rcases hw with hw | (⟨u, hu, rfl⟩ | hw) | ⟨u, ⟨z, hz, hu⟩, rfl⟩
  exacts [a w (.inl hw), b u hu, a w (.inr hw), by
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [(e z hz).1, List.mem_singleton.1 hu ▸ (e z hz).2]]
/-- The coins of a test from the digests. -/
def coinsIn (views : List Bytes) (c : ℕ) (t : Test) (i : ℕ) : Tape := coinsOf views[t.weighed.val + i]! c t.ring
/-- σ are the claims of ring i of check c after l levels. -/
def Trk (P : Plan) (x : Mem) (views : List Bytes) (c i l : ℕ) (σ : Spread) : Prop := let t := testAt P c i
  IsRing P (c, i) ∧ Lined P t x ∧ (∀ a < l, Slots.KeptThere P t x a) ∧ l ≤ t.levels.val.length ∧ t.weighed.val + l < views.length ∧
    Aft P t x (coinsIn views c t) l = some σ
/-- The value v for place p comes from such claims. -/
def Handing (P : Plan) (x : Mem) (views : List Bytes) (j p : ℕ) (v : Vec) : Prop := ∃ c i l σ, let t := testAt P c i
  Trk P x views c i l σ ∧ ((l < t.levels.val.length ∧ p = (nats t.levels.val)[l]! ∧ v = σ.values P t x l j) ∨
    ∃ a ∈ t.lasts.val, p = a.place.val ∧ l = t.blocks.val.length ∧ v = σ.left P x a.slot.val)
/-- The entry b of check c under the words w. -/
def Entry (P : Plan) (x : Mem) (views : List Bytes) (j c : ℕ) (w : List Vec) (b : Bytes) : Prop := ∃ v : List Vec, ∃ salt : Bytes,
  b = (List.zipWith wholeBytes (ringsOf P c) v).flatten ++ salt ∧ salt.length = 32 ∧ v.length = (ringsOf P c).length ∧
  ∀ i < (ringsOf P c).length, let t := testAt P c i
    Slots.BlindsThere P t x ∧ ∃ σ, Trk P x views c i t.blocks.val.length σ ∧ v[i]! = σ.total P t x j .none w[i]!
theorem line_wires (F : FirmOk P) (r : P.run = true) {i} (hi : i < P.lines.val.length) : (line P i).form.products.val = [] ∧
    (∀ w ∈ rowWires (line P i), w < P.nodes.val.length) ∧ ∀ u ∈ (line P i).public, u.val < P.publics.val.length :=
  let ⟨_, a, b⟩ := (online_of F r).lines _ (line_mem hi); ⟨a, fun w hw => (b w hw).1, fun _ => Safe.line_public F (line_mem hi)⟩
theorem test_wires (F : FirmOk P) {z} (R : IsRing P z) : let t := testAt P z.1 z.2
    (∀ a ∈ t.lasts.val, a.blind.val < P.nodes.val.length) ∧ ∀ a, some a ∈ t.rows.val ++ t.gap.val → a.val < P.nodes.val.length := by
  have T := R.test F
  have le := (Safe.tally_ok F R.1).ranges.2.2.1
  exact ⟨fun a ha => (T.inside a.blind (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩)))).2.trans_le le,
    fun a ha => (T.inside a (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, ha, rfl⟩))).2.trans_le le⟩
theorem view_at (v : views <+: views') {i} (hi : i < views.length) : views'[i]! = views[i]! := Safe.pre v hi
section
variable (F : FirmOk Q) (r : Q.run = true) (D : Older Q P d) (le : Le Q x x')
include F r D le
theorem sees_of {z} (R : IsRing Q z) (h : Lined Q (testAt Q z.1 z.2) x) : Sees Q P (testAt Q z.1 z.2) x x' ∧ Lined P (testAt Q z.1 z.2) x' := by
  obtain ⟨f1, -, f3, -⟩ := Safe.test_facts (R.test F)
  refine ⟨⟨⟨D.fixed.1, D.fixed.2.1⟩, fun i hi => ?_, fun a ha => le.1 _ (f3 a ha) (h.1 a ha)⟩, fun a ha => le.point (f3 a ha) (h.1 a ha), fun i hi => ?_⟩
  all_goals obtain ⟨a, b, c⟩ := line_wires F r (f1 i hi)
  · exact ⟨D.line i (f1 i hi), a, fun w hw => le.1 w (b w hw) ((h.2 i hi).1 w hw), fun u hu => D.slot _ (b _ (row_part hu)),
      fun u hu => le.2 _ (c u hu) ((h.2 i hi).2 u hu)⟩
  · obtain ⟨u, e⟩ := D.line i (f1 i hi)
    rw [e]
    exact ⟨fun w hw => le.point (b w hw) ((h.2 i hi).1 w hw), fun u hu => le.shown (c u hu) ((h.2 i hi).2 u hu)⟩
omit r in
theorem kept_seen {p} (hp : p < Q.steps.val.length) (h : (keptAt Q x p).There) : keptAt P x' p = keptAt Q x p := by
  unfold keptAt at h ⊢
  rw [(D.step p hp).1]
  exact elim_congr fun o ho => le.1 _ ((place_wires F.toFramed hp).2.1 o ho).1.1 (by rwa [show (step Q p).out = some o from ho] at h)
omit r in
theorem shown_seen {p} (hp : p < Q.steps.val.length) (h : (shownAt Q x p).There) : shownAt P x' p = shownAt Q x p := by
  unfold shownAt at h ⊢
  rw [(D.step p hp).1]
  exact elim_congr fun o ho => le.2 _ ((place_wires F.toFramed hp).2.2 o ho).1 (by rwa [show (step Q p).public = some o from ho] at h)
variable (v : views <+: views')
include v
theorem Trk.mono {c i l σ} (h : Trk Q x views c i l σ) : Trk P x' views' c i l σ := by
  obtain ⟨R, a, b, c', e, f⟩ := h
  have lt {a} (ha : a < l) := (whole_place F r R (p := (nats (testAt Q c i).levels.val)[a]!) (List.mem_append_left _ (bang_mem (by simp; omega)))).1
  have k (a) (ha : a < l) := kept_seen F D le (lt ha) (b a ha)
  have S := sees_of F r D le R a
  unfold Trk
  rw [D.test R.1]
  exact ⟨D.ring R, S.2, fun a ha => (show (keptAt P x' _).There from k a ha ▸ b a ha), c', e.trans_le v.length_le,
    (aft_seen S.1 l (fun u hu => by rw [coinsIn, view_at v ((Nat.add_le_add_left hu _).trans_lt e), coinsIn]) k).trans f⟩
theorem Handing.mono {p u} (h : Handing Q x views j p u) : Handing P x' views' j p u := by
  obtain ⟨c, i, l, σ, T, h⟩ := h
  have e := And.intro D.fixed.1 D.fixed.2.1
  refine ⟨c, i, l, σ, T.mono F r D le v, ?_⟩
  rw [D.test T.1.1]
  refine h.imp (fun ⟨a, b, q⟩ => ⟨a, b, q.trans ?_⟩) fun ⟨a, b, c', d', q⟩ => ⟨a, b, c', d', q.trans ?_⟩ <;>
    rcases aft_still T.2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp only [Spread.values, Spread.left, D.deg_eq, values_still (x := x) (x' := x') e, left_still (x := x) (x' := x')]
theorem Entry.mono {c w b} (hc : c < (tallies Q).length) (h : Entry Q x views j c w b) : Entry P x' views' j c w b := by
  obtain ⟨u, salt, e1, e2, e3, h⟩ := h
  refine ⟨u, salt, by rwa [D.rings hc], e2, by rwa [D.rings hc], fun i hi => ?_⟩
  rw [D.rings hc] at hi
  obtain ⟨B, σ, T, q⟩ := h i hi
  obtain ⟨w1, w2⟩ := test_wires F T.1
  have pl (a) (ha : a ∈ (testAt Q c i).lasts.val) := shown_seen F D le
    (whole_place F r T.1 (List.mem_append_right _ (List.mem_map_of_mem (f := (·.place.val)) ha))).1 (B.1 a ha).1
  have b1 (a) (ha : a ∈ (testAt Q c i).lasts.val) := And.intro (pl a ha) (le.1 _ (w1 a ha) (B.1 a ha).2)
  have b2 (a) (ha) := le.1 _ (w2 a ha) (B.2 a ha)
  have T' := T.mono F r D le v
  rw [D.test hc]
  refine ⟨⟨fun a ha => ⟨(b1 a ha).1 ▸ (B.1 a ha).1, (b1 a ha).2 ▸ (B.1 a ha).2⟩, fun a ha => b2 a ha ▸ B.2 a ha⟩, σ, T', q.trans ?_⟩
  rcases aft_still T.2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp only [Spread.total, Spread.totalIn, D.deg_eq, D.prep, D.fixed.1, terms_still ⟨D.fixed.1, D.fixed.2.1⟩ b1 b2]
end

end Refine.SeedEngineFirm.Honest.Rows
