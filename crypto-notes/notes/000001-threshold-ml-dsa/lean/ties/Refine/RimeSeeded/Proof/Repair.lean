import Refine.RimeSeeded.Proof.Share
import Refine.RimeSeeded.Proof.Confirm
import Refine.RimeSeeded.Proof.KeygenDraws
/-! # repair.rs -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {row : params.Row}

theorem repairable_spec {g : group.Group} (hr : IsRow g.row ρ) (j : U16) : repair.repairable g j ⦃ r =>
    (∃ q : Party (G φ κ), IsParty j q) ∧ r = .Ok () ∨ (∀ q : Party (G φ κ), j.val ≠ number q) ∧ r = .Err .Refused ⦄ := by
  have := hr.n
  unfold repair.repairable
  rw [hr.seeded, bind_tc_ok, if_pos rfl]
  split_ifs with a b
  · exact (spec_ok _).2 (.inl ⟨⟨⟨j.val - 1, by show _ < ρ.n; scalar_tac⟩, by show j.val = j.val - 1 + 1; scalar_tac⟩, rfl⟩)
  all_goals refine (spec_ok _).2 (.inr ⟨fun q e => ?_, rfl⟩); have : q.val < ρ.n := q.isLt; unfold number at e; scalar_tac
theorem party_eq {j : U16} {q q' : Party (G φ κ)} (h : IsParty j q) (h' : j.val = number q') : q' = q :=
  Fin.ext (by have : j.val = q.val + 1 := h; unfold number at h'; omega)
theorem OnRecord.ok {α : Type} {p : Description (G φ κ)} {b : Bytes} {x : α} {next} (h : OnRecord p b (.Ok x : Res α) next) : ∃ y, next y := by
  by_contra n
  by_cases c : headBytes p <+: b
  · obtain ⟨_, e, -⟩ := h.2.1 c fun y a => n ⟨y, h.2.2 y a⟩; cases e
  · obtain ⟨_, e, -⟩ := h.1 c; cases e
theorem le_number' : ∀ x : Bytes, Rust.le x.length (Rust.number x) = x
  | [] => rfl
  | a :: x => by
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * Rust.number x) / 256 = Rust.number x by omega, le_number' x]
    exact congrArg (· :: x) (Fin.ext (by simp [Fin.ofNat]))
/-- The pad of the parcel from j to q. -/
def padAt (O : Oracles (ρ := ρ.toRow) φ κ) (k : Key) (gid : Dig) (j q : Party (G φ κ)) (ct : B 1568) : Fin (G φ κ).width → Key :=
  hk O (.pad (hk O (.wrap k gid (number j) (number q) ct)))

/-! ## The seeds that a new device has found -/
/-- The last seed of the list for the piece C. -/
def latest (l : List (PieceSet (G φ κ) × Key)) (C : PieceSet (G φ κ)) : Option Key := (l.reverse.find? (·.1 = C)).map (·.2)
theorem latest_snoc (l : List (PieceSet (G φ κ) × Key)) (x) (D) : latest (l ++ [x]) D = if x.1 = D then some x.2 else latest l D := by
  unfold latest; rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases c : x.1 = D <;> simp [c]
def Found (q : Party (G φ κ)) (l : List (PieceSet (G φ κ) × Key)) (x : Slice U8 × Slice Bool) : Prop :=
  x.1.val.length = 32 * (held q).length ∧ x.2.val.length = (held q).length ∧ ∀ k (hk : k < (held q).length),
    x.2.val[k]! = (latest l (held q)[k]).isSome ∧ ∀ y ∈ latest l (held q)[k], ((bytes x.1.val).drop (32 * k)).take 32 = y.bytes
/-- The seeds of a parcel, and those of a list that pass their identifiers. -/
def opened (O : Oracles (ρ := ρ.toRow) φ κ) (gid dk : Dig) (q : Party (G φ κ)) (b : Party (G φ κ) × Parcel (G φ κ)) : List (PieceSet (G φ κ) × Key) :=
  (common b.1 q).zip (hide b.2.2 (padAt O (φ.dec dk b.2.1) gid b.1 q b.2.1))
def passing (O : Oracles (ρ := ρ.toRow) φ κ) (P : Public (G φ κ)) (l : List (PieceSet (G φ κ) × Key)) : List (PieceSet (G φ κ) × Key) :=
  l.filter fun x => decide (P.id x.1 = some (hk O (.pieceKey x.2 P.sid x.1)).2)
theorem passed_map (f : PieceSet (G φ κ) × Key → Bool) : ∀ l : List (PieceSet (G φ κ) × Key), passed l (l.map f) = l.filter f
  | [] => rfl
  | a :: l => by
    have := passed_map f l
    unfold Estimates.Repair.passed at this ⊢
    cases c : f a <;> simp [List.filter_cons, c, this]
theorem parcelOf_some {q : Party (G φ κ)} {b : Bytes} {x} (h : parcelOf q b = some x) : x.2.2.length = (common x.1 q).length := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hj
  rw [decide_eq_true_eq] at this
  simp only [keys_eq, chunks_length, List.length_drop]; omega
theorem restored_eq (s : Key) (g : Group (G φ κ)) (P : Public (G φ κ)) (q : Party (G φ κ)) (l : List Bytes) : restored O s g P q l =
    (held q).mapM (latest (passing O P ((l.filterMap (parcelOf q)).flatMap (opened O g.gid (hk O (.mend s g.gid (.kem (number q)))) q)))) := by
  unfold restored Estimates.Repair.offered Estimates.Repair.tested Estimates.Repair.repairKem
  simp only [run_bind, run_map, run_H, Option.map_some, Option.bind_some]
  rw [List.filter_eq_self.2 fun x hx => by obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 hx; exact decide_eq_true (parcelOf_some hb),
    run_mapM_some O () _ _ (opened O g.gid (hk O (.mend s g.gid (.kem (number q)))) q) fun _ _ => rfl, Option.map_some, Option.bind_some,
    run_mapM_some O () _ _ (fun x => decide (P.id x.1 = some (hk O (.pieceKey x.2 P.sid x.1)).2)) fun _ _ => by
      rw [run_bind, run_seedId]; rfl, Option.bind_some, run_pure, Option.bind_some, passed_map, ← List.flatMap_def]
  rfl
theorem Found.all {q : Party (G φ κ)} {l x} (h : Found q l x) : ((held q).mapM (latest l)).elim (¬ ∀ k < (held q).length, x.2.val[k]! = true)
    fun y => (∀ k < (held q).length, x.2.val[k]! = true) ∧ bytes x.1.val = flat y ∧ y.length = (held q).length := by
  by_cases c : ∀ C ∈ held q, (latest l C).isSome
  · have e : (held q).mapM (latest l) = some ((held q).map fun C => (latest l C).getD 0) := by
      generalize held q = L at c
      induction L with
      | nil => rfl
      | cons a L ih =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c a (.head _))
        simp [List.mapM_cons, hy, ih fun C hC => c C (.tail _ hC)]
    rw [e]
    refine ⟨fun k hk => by rw [(h.2.2 k hk).1]; exact c _ (List.getElem_mem hk), ?_, by simp⟩
    rw [← flatMap_chunks (m := 32) (n := (held q).length) (bytes x.1.val) (by rw [Rust.bytes_length, h.1]), flat]
    congr 1
    refine List.ext_getElem (by simp [chunks_length, h.1]) fun k h1 h2 => ?_
    have hk : k < (held q).length := by simpa using h2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c _ (List.getElem_mem hk))
    have := chunks_get (m := 32) (bytes x.1.val) k (by simpa [chunks_length] using h1)
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at this
    rw [this, List.getElem_map, hy, ← fix_of_take _ le_rfl, (h.2.2 k hk).2 y hy, fix_B]; rfl
  · have e : (held q).mapM (latest l) = none := by
      generalize held q = L at c
      induction L with
      | nil => simp at c
      | cons a L ih =>
        cases hy : latest l a with
        | none => simp [List.mapM_cons, hy]
        | some y => simp [List.mapM_cons, hy, ih fun u => c fun C hC => (List.mem_cons.1 hC).elim (fun e => by simp [e, hy]) (u C)]
    rw [e]
    refine fun u => c fun C hC => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
    rw [← (h.2.2 k hk).1]; exact u k hk

variable [X : rime.Ext] (hX : Computes φ O)
include hX
theorem repair_at (s : Array U8 32#usize) (gid : Array U8 64#usize) (a b : U16) (ek : Slice U8) (h : ek.val.length ≤ 1568) :
    repair.repair s gid a b ek ⦃ r => bytes r.val = first (O.shake256 (frame "rime/keygen/repair"
      [(key s).bytes, (dig gid).bytes, le16 a.val, le16 b.val, bytes ek.val])) 64 ⦄ := by
  have := big
  unfold repair.repair
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_frame "repair" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (word_frame a3 _ (by simp at l1 l2; omega)) fun f ⟨a4, l4⟩ => ?_
  refine spec_bind (part_frame a4 _ (by simp at l1 l2; omega)) fun f ⟨a5, _⟩ => spec_mono (secret_frame hX a5 _) fun m hm => ?_
  rw [hm, to_slice_val, to_slice_val, ← key_bytes, ← dig_bytes]; rfl
theorem device_key (s : Array U8 32#usize) (gid : Array U8 64#usize) {b : U16} {q : Party (G φ κ)} (hb : IsParty b q) :
    repair.repair s gid 0#u16 b (Array.to_slice (Std.Array.empty U8)) ⦃ r => dig r = hk O (.mend (key s) (dig gid) (.kem (number q))) ⦄ :=
  spec_mono (repair_at hX s gid _ b _ (by simp [Std.Array.empty])) fun r hr => dig_of (by rw [hr, hb]; rfl)
theorem wrap_spec (k : Array U8 32#usize) (gid : Array U8 64#usize) {a b : U16} {i j : Party (G φ κ)} (ha : IsParty a i) (hb : IsParty b j)
    (ct : Slice U8) {c : B 1568} (hc : bytes ct.val = c.bytes) (x : Slice U8) {l : List Key} (h : bytes x.val = flat l) (hl : l.length ≤ (G φ κ).width) :
    repair.wrap k gid a b ct x ⦃ r => bytes r.val = flat (hide l (padAt O (key k) (dig gid) i j c)) ⦄ := by
  have := big; have lc := of_bytes hc
  unfold repair.wrap
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (hk_frame "wrap" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (word_frame a3 _ (by simp at l1 l2; omega)) fun f ⟨a4, l4⟩ => ?_
  refine spec_bind (part_frame a4 _ (by simp at l1 l2 lc; omega)) fun f ⟨a5, _⟩ => spec_bind (secret_frame hX a5 _) fun ps hp => ?_
  have ep : dig ps = hk O (.wrap (key k) (dig gid) (number i) (number j) c) :=
    dig_of (by
      rw [hp, to_slice_val, to_slice_val, ← key_bytes, ← dig_bytes, ha, hb, hc, Keygen.hk_input]
      simp only [Estimates.Repair.Encoding.input, Estimates.Repair.Encoding.read]; rfl)
  have := Keygen.padded_spec hX ps x h hl
  rw [ep] at this
  unfold keygen.padded at this
  simpa only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, index_full, padAt] using this
omit X hX in
theorem words_eq (v w : alloc.vec.Vec U16) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16 v w = ok (decide (v.val = w.val)) := by
  have all : ∀ l l' : List U16, l.length = l'.length →
      List.allM (fun x : U16 × U16 => match x with | (a, b) => core.cmp.PartialEqU16.eq a b) (l.zip l') = ok (decide (l = l')) := by
    intro l
    induction l with
    | nil => rintro (_ | _) h <;> simp_all <;> rfl
    | cons a l ih =>
      rintro (_ | ⟨b, l'⟩) h
      · simp at h
      have ih := ih l' (by simpa using h)
      by_cases c : a = b <;> simp_all [List.allM] <;> rfl
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact all _ _ ‹_›
  · rw [decide_eq_false fun e => ‹¬ _› (congrArg List.length e)]
theorem intact_spec (x : session.Signer) (h : Room x.share.seeds.val.length) {v} (hv : sets.held x.g.row.t x.g.row.n x.share.i = ok v) :
    repair.Signer.intact x ⦃ b => b = true ↔ Intact O x ⦄ := by
  have := big
  unfold Room at h
  unfold repair.Signer.intact
  simp only [lift, bind_tc_ok, index_full]
  refine spec_bind (hk_frame "mac" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by rw [deref_val]; simp at l1 l2; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_bind (public_frame hX a4 _) fun m hm => spec_bind (same_spec _ _) fun c hc => ?_
  have e : dig m = hk O (.mac (key x.seed) (dig x.g.gid) x.share.i.val (bytes x.share.seeds.val)) :=
    dig_of (by rw [hm, to_slice_val, to_slice_val, deref_val, ← key_bytes, ← dig_bytes]; rfl)
  simp only [hv, words_eq, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rw [Bool.and_eq_true, hc, decide_eq_true_eq, decide_eq_true_eq, to_slice_val, to_slice_val, dig_inj, e, Intact, eq_comm, hv]
  exact and_congr_right fun _ => ⟨fun u => congrArg ok (alloc.vec.Vec.ext _ _ u.symm), fun u => by rw [Result.ok_injective u]⟩
theorem guarded_spec (x : session.Signer) (gid j ek m) (h : Room x.share.seeds.val.length)
    (e : repair.Signer.repair_parcel x gid j ek = ok (.Ok m)) : Intact O x := by
  have on {α β : Type} {u : Result α} {f : α → Result β} {r : β} (h : (u >>= f) = ok r) : ∃ a, u = ok a ∧ f a = ok r := by
    have stuck {y : Result β} (e : y = ok r) : y ⦃ _ => True ⦄ := e ▸ (spec_ok _).2 trivial
    induction u using Result.cases with
    | ret a => exact ⟨a, rfl, (bind_tc_ok a f).symm.trans h⟩
    | vis i k =>
      obtain ⟨e⟩ := i
      have : (Result.vis (.fail e) k : Result α) = fail e := by
        show _ = Result.vis (.fail e) PEmpty.elim
        congr 1; funext x; exact x.elim
      rw [this, bind_tc_fail] at h
      exact ((spec_fail e).1 (stuck h)).elim
    | div => exact (spec_div.1 (stuck ((bind_tc_div f).symm.trans h))).elim
  have back {b} (e : repair.Signer.intact x = ok b) : b = true ↔ Intact O x := by
    have e' := e
    unfold repair.Signer.intact at e'
    simp only [lift, bind_tc_ok, index_full] at e'
    iterate 7 obtain ⟨_, -, e'⟩ := on e'
    obtain ⟨v, hv, -⟩ := on e'
    have := intact_spec hX x h hv
    rwa [e, spec_ok] at this
  unfold repair.Signer.repair_parcel at e
  obtain ⟨r, -, e⟩ := on e
  obtain ⟨cf, ec, e⟩ := on e
  cases r with
  | Err w =>
    obtain rfl : cf = .Break (.Err w) := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ec.symm
    simp only [Sess.residual] at e
    cases Result.ok_injective e
  | Ok w =>
    obtain rfl : cf = .Continue w := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ec.symm
    simp only [lift, bind_tc_ok] at e
    obtain ⟨c1, -, e⟩ := on e
    split at e; swap; · cases Result.ok_injective e
    obtain ⟨c2, -, e⟩ := on e
    split at e; swap; · cases Result.ok_injective e
    split at e; · cases Result.ok_injective e
    obtain ⟨_, -, e⟩ := on e
    obtain ⟨_, -, e⟩ := on e
    obtain ⟨_, -, e⟩ := on e
    obtain ⟨c3, -, e⟩ := on e
    obtain ⟨b, eb, e⟩ := on e
    split at e; swap; · cases Result.ok_injective e
    rename_i c
    exact (back eb).1 (Bool.and_eq_true_iff.1 c).2
/-- The parcel of a signer that holds the seeds f. -/
def helpAt (O : Oracles (ρ := ρ.toRow) φ κ) (s : Key) (gid : Dig) (i q : Party (G φ κ)) (f : PieceSet (G φ κ) → Key) (ek : B 1568) :
    Parcel (G φ κ) :=
  let e := φ.enc ek (hk O (.mend s gid (.coin (number i) (number q) ek)))
  (e.1, hide ((common i q).map f) (padAt O e.2 gid i q e.1))
section
variable (x : session.Signer) {i : Party (G φ κ)} {f : PieceSet (G φ κ) → Key} (hr : IsRow x.g.row ρ) (hi : IsParty x.share.i i)
  (hh : ArePieces x.share.held.val (held i)) (hs : bytes x.share.seeds.val = flat ((held i).map f))
include hr hi hh hs
theorem parcel_spec {j : U16} {q : Party (G φ κ)} (hq : IsParty j q) (ek : Slice U8) (le : ek.length = 1568) (val : φ.valid (fixed 1568 ek.val)) :
    repair.Signer.parcel x j ek ⦃ m =>
      bytes m.val = le16 (number i) ++ parcelBytes (helpAt O (key x.seed) (dig x.g.gid) i q f (fixed 1568 ek.val)) ⦄ := by
  have := big
  have ai : x.share.i.val = number i := hi
  unfold repair.Signer.parcel
  simp only [lift, wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (repair_at hX _ _ _ j ek le.le) fun coins hc => ?_
  rw [index_full, bind_tc_ok]
  refine spec_bind (cut_spec _ _ _ (by simp)) fun w hw => ?_
  have ew : key w = hk O (.mend (key x.seed) (dig x.g.gid) (.coin (number i) (number q) (fixed 1568 ek.val))) := key_of (by
    rw [hw, bytes_take, bytes_drop, to_slice_val, hc, ai, hq, ← bytes_fixed ek.val le, Keygen.hk_input]
    simp only [Estimates.Repair.Encoding.input, Estimates.Repair.Encoding.read, Estimates.Repair.Encoding.mendParts]
    exact cut_take _ (by decide))
  refine spec_bind (hX.enc ek w le val) ?_
  rintro ⟨ct, k⟩ ⟨e1, e2⟩
  rw [ew] at e1 e2
  have lc := common_le hr.mem i q
  refine spec_bind (common_row hr hi hq) fun v hv => spec_bind (seeds_of_spec hr.mem hh hs _ (L := common i q)
    (by rw [deref_val]; exact hv) (fun C hC => (List.mem_filter.1 hC).1) lc) fun z hz => ?_
  refine spec_bind (wrap_spec hX k _ hi hq _ (by rw [deref_val]; exact e1) _ (by rw [deref_val]; exact hz)
    (by rw [List.length_map]; exact (List.length_filter_le ..).trans (secretLength_le i))) fun y hy => ?_
  have l1 := of_bytes e1; have l2 := of_bytes hy
  rw [flat_length] at l2
  have l3 : (hide ((common i q).map f) (padAt O (key k) (dig x.g.gid) i q (φ.enc (fixed 1568 ek.val)
    (hk O (.mend (key x.seed) (dig x.g.gid) (.coin (number i) (number q) (fixed 1568 ek.val))))).1)).length ≤ 84 := by simp [hide]; omega
  refine spec_bind (pack_join_spec _ _ (by simp at l1 ⊢; omega)) fun u hu => spec_bind (pack_join_spec _ _ (by simp [hu] at l1 ⊢; omega)) fun o ho =>
    (spec_ok _).2 ?_
  rw [ho, deref_val, hu, bytes_append, bytes_append, to_slice_val, u16_to_le, deref_val, deref_val, e1, hy, e2, ai, ← le16_eq,
    List.append_assoc]; rfl
theorem help_spec (gid j) (ek : Slice U8) (hL : Lengths ∨ ek.length = 1568) : repair.Signer.repair_parcel x gid j ek ⦃ r =>
    if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ dig x.g.gid ∨ ek.length ≠ 1568 ∨ j.val = number i ∨ ¬ φ.valid (fixed 1568 ek.val)
    then Refuses r .refused else if ¬ Intact O x then Refuses r .nobody else ∀ q : Party (G φ κ), j.val = number q →
      Gives r fun m => bytes m.val = le16 (number i) ++ parcelBytes (helpAt O (key x.seed) (dig x.g.gid) i q f (fixed 1568 ek.val)) ⦄ := by
  have := big
  unfold repair.Signer.repair_parcel
  have no {α : Type} {c : Prop} [Decidable c] {Q : Res α → Prop} (hc : c) : ok (.Err .Refused : Res α) ⦃ r => if c then Refuses r .refused else Q r ⦄ :=
    (spec_ok _).2 (by rw [if_pos hc]; exact ⟨_, rfl, rfl⟩)
  refine spec_bind (repairable_spec (φ := φ) (κ := κ) hr j) ?_
  rintro _ (⟨⟨q, hq⟩, rfl⟩ | ⟨n, rfl⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual]
    exact no (.inl n)
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have eb : b = true ↔ dig gid = dig x.g.gid := by rw [hb, decide_eq_true_eq, to_slice_val, to_slice_val, dig_inj]
  refine spec_ite (fun c1 => ?_) fun c1 => no (.inr (.inl (mt eb.2 c1)))
  by_cases le : ek.length = 1568
  swap
  · refine spec_bind (hL.resolve_right le ek le) fun v hv => ?_
    rw [hv, if_neg Bool.false_ne_true]
    exact no (.inr (.inr (.inl le)))
  refine spec_bind (hX.valid ek le) fun v hv => ?_
  have ai : x.share.i.val = number i := hi
  refine spec_ite (fun c2 => spec_ite (fun c3 => no (.inr (.inr (.inr (.inl (c3 ▸ ai)))))) fun c3 => ?_)
    fun c2 => no (.inr (.inr (.inr (.inr (hv ▸ c2)))))
  have val : φ.valid (fixed 1568 ek.val) := hv ▸ c2
  simp only [if_neg (show ¬ ((∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ dig x.g.gid ∨ ek.length ≠ 1568 ∨ j.val = number i ∨
      ¬ φ.valid (fixed 1568 ek.val)) from fun u => u.elim (fun u => u q hq) fun u => u.elim (fun u => u (eb.1 c1)) fun u =>
        u.elim (fun u => u le) fun u => u.elim (fun u => c3 (UScalar.eq_of_val_eq (u.trans ai.symm))) fun u => u val)]
  obtain ⟨m, em, hm⟩ := spec_imp_exists (parcel_spec hX x hr hi hh hs hq ek le val)
  simp only [core.hint.black_box, bind_tc_ok, em]
  have ls := of_bytes hs; have lh := held_le hr.mem i
  rw [flat_length, List.length_map] at ls
  refine spec_bind (same_spec _ _) fun c hc => spec_bind (intact_spec hX x (by unfold Room; omega) (held_eq hr hi hh)) fun t ht => ?_
  obtain rfl : c = true := by rw [hc]; exact decide_eq_true rfl
  refine spec_ite (fun d => spec_bind (to_vec_spec _) fun o ho => (spec_ok _).2 ?_) fun d => (spec_ok _).2 ?_
  · rw [if_neg (not_not.2 (ht.1 (by simpa using d)))]
    exact fun q' e => ⟨_, rfl, by beta_reduce; rw [ho, deref_val, hm, party_eq hq e]⟩
  · rw [if_pos fun u => d (by simpa using ht.2 u)]
    exact ⟨_, rfl, rfl⟩
end
theorem give_spec {p : Description (G φ κ)} (x g a s gid j) (ek : Slice U8) (hL : Lengths ∨ ek.length = 1568) (h : IsSigner O p x g a)
    (hs : key x.seed = s ∧ Intact O x) : repair.Signer.repair_parcel x gid j ek ⦃ r =>
    if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ g.gid ∨ ek.length ≠ 1568 ∨ j.val = number a.i then Refuses r .refused else
      ∀ q : Party (G φ κ), j.val = number q → Matches r (run O () (Estimates.Repair.Plain.give s g.gid q a (fixed 1568 ek.val))) .refused
        fun m y => bytes m.val = le16 (number a.i) ++ parcelBytes y ⦄ := by
  refine spec_mono (help_spec hX x h.1.row h.2.i h.2.held h.2.seeds gid j ek hL) fun r hr => ?_
  rw [h.1.gid, hs.1] at hr
  have model (q) : run O () (Estimates.Repair.Plain.give s g.gid q a (fixed 1568 ek.val)) = if φ.valid (fixed 1568 ek.val) then
      some (helpAt O s g.gid a.i q a.seed (fixed 1568 ek.val)) else none := by
    unfold Estimates.Repair.Plain.give
    rw [run_bind, run_test, Rime.Tie.ite_bind]
    by_cases c : φ.valid (fixed 1568 ek.val) = true
    · rw [if_pos c, if_pos c]; rfl
    · rw [if_neg c, if_neg c]
  split
  · rename_i c
    rwa [if_pos (c.imp_right fun c => c.imp_right fun c => c.imp_right .inl)] at hr
  rename_i c
  intro q e
  rw [model]
  by_cases v : φ.valid (fixed 1568 ek.val) = true
  · rw [if_neg fun u => c (u.imp_right fun u => u.imp_right fun u => u.imp_right fun u => u.resolve_right (not_not.2 v)),
      if_neg (not_not.2 hs.2)] at hr
    rw [if_pos v]; exact hr q e
  · rw [if_pos (.inr (.inr (.inr (.inr v))))] at hr
    rw [if_neg v]; exact hr
theorem faulty_spec {p : Description (G φ κ)} (x g a s) (z : alloc.vec.Vec U8) (mac gid j) (ek : Slice U8) (hL : Lengths ∨ ek.length = 1568)
    (h : IsSigner O p x g a) (lz : z.val.length = x.share.seeds.val.length) :
    let y := { x with seed := s, mac := mac, share := { x.share with seeds := z } }
    ¬ Intact O y → repair.Signer.repair_parcel y gid j ek ⦃ r => Refuses r (if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ g.gid ∨
      ek.length ≠ 1568 ∨ j.val = number a.i ∨ ¬ φ.valid (fixed 1568 ek.val) then .refused else .nobody) ⦄ := by
  intro y n
  have ls := of_bytes h.2.seeds
  rw [flat_length, List.length_map, ← lz, ← Rust.bytes_length] at ls
  have hs : bytes y.share.seeds.val = flat ((held a.i).map (seedAt a.i (keys (bytes z.val)))) := by
    rw [map_seedAt (by rw [keys_eq, chunks_length, ls]; omega), keys_eq, flat, flatMap_chunks _ ls]
  refine spec_mono (help_spec hX y h.1.row h.2.i h.2.held hs gid j ek hL) fun r hr => ?_
  rw [show dig y.g.gid = g.gid from h.1.gid] at hr
  split at hr
  · rwa [if_pos ‹_›]
  · rwa [if_neg ‹_›]
section
variable {p : Description (G φ κ)} {g : group.Group} {gid : Dig} {P : Public (G φ κ)} (h : HoldsKey O p g gid P) {b : U16} {q : Party (G φ κ)}
  (hb : IsParty b q) (dz : Array U8 64#usize) (sets : Slice U16) (hs : ArePieces sets.val (held q))
include h hb hs
theorem open_spec (v : Slice U8) (found : Slice U8) (marks : Slice Bool) {l} (hf : Found q (passing O P l) (found, marks)) :
    repair.open g dz b sets v found marks ⦃ Found q (passing O P (l ++ ((parcelOf q (bytes v.val)).elim [] (opened O gid (dig dz) q)))) ⦄ := by
  have hr := h.group.row; have := big; have := hr.sizes; have hn := hr.n
  have b1 : b.val = q.val + 1 := hb
  have skip (e : ∀ j : Party (G φ κ), ¬ (j ≠ q ∧ (bytes v.val).take 2 = le16 (number j) ∧ (bytes v.val).length = 1570 + 32 * (common j q).length)) :
      ok (found, marks) ⦃ Found q (passing O P (l ++ ((parcelOf q (bytes v.val)).elim [] (opened O gid (dig dz) q)))) ⦄ := by
    rw [parcelOf, List.find?_eq_none.2 fun j _ => by simpa using e j]
    exact (spec_ok _).2 (by simpa using hf)
  have kem := kem_len
  unfold repair.open
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun t ht => ?_
  refine spec_ite (fun c => skip fun j e => by have := e.2.2; simp at this ht; scalar_tac) fun c => ?_
  have lv : 1570 ≤ v.val.length := by simp at ht; scalar_tac
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  simp only [lift, bind_tc_ok]
  have two : bytes (Array.make 2#usize [x0, x1]).val = (bytes v.val).take 2 := by
    rw [← bytes_take, h0, h1]; congr 1
    exact List.ext_getElem (by simp; omega) fun k a b => by have : k < 2 := by simpa using a
                                                            interval_cases k <;> simp
  have ej := u16_from_le (Array.make 2#usize [x0, x1])
  rw [two] at ej
  generalize core.num.U16.from_le_bytes _ = j at ej
  have named (k : Party (G φ κ)) : (bytes v.val).take 2 = le16 (number k) ↔ j.val = number k := by
    have : number k < 2 ^ 16 := by have : k.val < ρ.n := k.isLt; unfold number; omega
    refine ⟨fun e => by rw [ej, e, le16_eq, number_le]; omega, fun e => ?_⟩
    rw [← e, ej, le16_eq, ← two]
    exact (le_number' _).symm
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun t' ht' => ?_
  step as ⟨ct, c1, c2⟩
  refine spec_ite (fun c => skip fun k e => by have := (named k).1 e.2.1; unfold number at this; scalar_tac) fun d1 =>
    spec_ite (fun c => skip fun k e => by have u := (named k).1 e.2.1; have : k.val < ρ.n := k.isLt; rw [number] at u; clear named skip e; scalar_tac) fun d2 =>
    spec_ite (fun c => skip fun k e => e.1 (party_eq hb (c ▸ (named k).1 e.2.1))) fun d3 => ?_
  obtain ⟨i, hi⟩ : ∃ i : Party (G φ κ), IsParty j i := ⟨⟨j.val - 1, by show _ < ρ.n; scalar_tac⟩, by show j.val = j.val - 1 + 1; scalar_tac⟩
  have lc := common_le hr.mem i q
  refine spec_bind (common_row hr hi hb) fun list hl => ?_
  have ll := hl.length
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun t1 ht1 => ?_
  step as ⟨t2, ht2⟩
  step as ⟨t3, ht3⟩
  refine spec_ite (fun c => skip fun k e => by
    have := e.2.2; rw [party_eq hi ((named k).1 e.2.1)] at this; simp at this ht1 c; scalar_tac) fun c => ?_
  have lv' : v.val.length = 1570 + 32 * (common i q).length := by simp at ht1 c; scalar_tac
  have ne : i ≠ q := fun e => d3 (UScalar.eq_of_val_eq (by rw [hi, b1, e]))
  have mine : parcelOf q (bytes v.val) = some (i, fix 1568 ((bytes v.val).drop 2), keys ((bytes v.val).drop 1570)) := by
    have := (find_finRange (fun j : Party (G φ κ) => j ≠ q ∧ (bytes v.val).take 2 = le16 (number j) ∧ (bytes v.val).length = 1570 + 32 * (common j q).length) i).2
      ⟨⟨ne, (named i).2 hi, by simpa using lv'⟩, fun k hk e => hk.ne (party_eq hi ((named k).1 e.2.1))⟩
    rw [parcelOf, parties]
    refine (congrArg (Option.map _) (Eq.trans (congrArg (List.find? · _) (funext fun j => decide_eq_decide.2 Iff.rfl)) this)).trans rfl
  have ec : bytes ct.val = B.bytes (fix 1568 ((bytes v.val).drop 2)) := by
    rw [bytes_fix _ (by simp; omega), c1, List.slice, bytes_take, bytes_drop, ht', kem]; rfl
  refine spec_bind (hX.dec dz ct (by simp at ht'; scalar_tac)) fun w hw => ?_
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun t4 ht4 => ?_
  step as ⟨s, s1, s2⟩
  have lk : (keys ((bytes v.val).drop 1570)).length = (common i q).length := by simp only [keys_eq, chunks_length, List.length_drop, Rust.bytes_length]; omega
  have wd : (common i q).length ≤ (G φ κ).width := (List.length_filter_le ..).trans (secretLength_le i)
  refine spec_bind (wrap_spec hX w _ hi hb ct ec s (l := keys ((bytes v.val).drop 1570)) (by
    rw [s1, bytes_drop, ht4, kem, keys_eq, flat, flatMap_chunks (n := (common i q).length) _ (by simp; omega)]; rfl) (lk ▸ wd)) fun x hx => ?_
  rw [mine, Option.elim_some, opened, hw, h.gid, show fixed 1568 ct.val = fix 1568 ((bytes v.val).drop 2) by rw [fixed, ec, fix_B]] at *
  generalize hZ : hide _ _ = Z at hx ⊢
  have lz : Z.length = (common i q).length := by rw [← hZ, ← lk]; simp [hide]; omega
  have lx := of_bytes hx
  rw [flat_length] at lx
  have lh := held_le hr.mem q; have ls := hs.length
  unfold repair.open_loop
  refine index_loop _ (fun m (y : Slice U8 × Slice Bool × alloc.vec.Vec U8) => y.2.2 = x ∧
    Found q (passing O P (l ++ ((common i q).zip Z).take m)) (y.1, y.2.1)) _ _ _ _ (by simp) ⟨rfl, by simpa using hf⟩ ?_ ?_
  · rintro m it it' ⟨fd, mk, x'⟩ hm e ⟨e', k⟩
    obtain rfl : x = x' := e'.symm
    have hm : m.val < (common i q).length := by simpa [ll] using hm
    unfold repair.open_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨u1, hu1⟩
    step as ⟨u2, hu2⟩
    step as ⟨u3, hu3⟩
    step as ⟨y, y1, y2⟩
    have ey : bytes y.val = (Z[m.val]).bytes := by
      rw [y1, List.slice, bytes_take, bytes_drop, hx, hu3, hu2, hu1, Nat.add_sub_cancel_left]; exact part_flatMap _ (by omega)
    refine spec_bind (vec_index _ m (by omega)) fun c hc => spec_bind (index_spec _ c) fun a ha => ?_
    have sc := hc ▸ hl.get hm
    rw [hs.idxOf sc] at ha
    have mem : (common i q)[m.val] ∈ held q := (mem_held q _).2 (by simpa using (List.mem_filter.1 (List.getElem_mem hm)).2)
    have la := List.idxOf_lt_length_of_mem mem
    rw [if_pos (by scalar_tac)]
    refine spec_bind (vec_index _ m (by omega)) fun c' hc' => spec_bind (seed_id_spec hX hr y _ ey (d := P.sid) (by rw [to_slice_val, ← dig_bytes, h.sid])
      (hc' ▸ hl.get hm)) fun z hz => spec_bind (vec_index _ m (by omega)) fun c'' hc'' => spec_bind (group_seed_id h (hc'' ▸ hl.get hm))
      fun n ⟨o, ho, en⟩ => spec_bind (same_spec _ n) fun r hr' => ?_
    have er : r = true ↔ P.id (common i q)[m.val] = some (hk O (.pieceKey Z[m.val] P.sid (common i q)[m.val])).2 := by
      rw [hr', decide_eq_true_eq, ← Rust.bytes_inj, to_slice_val, ← dig_bytes, hz, en, inj_B, ho, Option.some.injEq, eq_comm]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_zip, ← List.append_assoc, passing, List.filter_append, ← passing,
      List.filter_cons, List.filter_nil]
    split
    swap
    · rw [if_neg (by simpa using mt er.2 ‹_›), List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, rfl, k⟩
    rw [if_pos (decide_eq_true (er.1 ‹_›))]
    obtain ⟨k1, k2, k3⟩ := k
    dsimp only at k1 k2 k3
    step as ⟨w1, hw1⟩
    step as ⟨w2, hw2⟩
    step as ⟨w3, hw3⟩
    step as ⟨s6, back, g1, g2, g3⟩
    step as ⟨s7, g4⟩
    step as ⟨s8, g5⟩
    have ly : y.val.length = 32 := (of_bytes ey).trans (length_B _)
    have ef : (back s7).val = fd.val.take (32 * a.val) ++ y.val ++ fd.val.drop (32 * a.val + 32) := by
      rw [g3, g4, Slice.setSlice!_val, setSlice_fit _ _ _ (by omega), hw1, ly]
    refine ⟨_, rfl, rfl, by dsimp only; rw [ef]; simp; omega, by dsimp only; rw [g5]; simpa using k2, fun t ht => ?_⟩
    dsimp only
    rw [latest_snoc, g5, Slice.set_val_eq, get_set _ _ _ _ (by omega), ef, ← bytes_drop, ← bytes_take]
    by_cases c : t = a.val
    · have : (common i q)[m.val] = (held q)[t] := by simp only [c, ha, List.getElem_idxOf]
      rw [if_pos c, if_pos this, c, List.append_assoc, List.drop_left' (by simp; omega), List.take_left' ly]
      exact ⟨rfl, fun _ u => Option.some.inj u ▸ ey⟩
    · have : (common i q)[m.val] ≠ (held q)[t] := fun u => c (by rw [ha, u, (held_nodup q).idxOf_getElem])
      rw [if_neg c, if_neg this]
      refine ⟨(k3 t ht).1, fun z hz => ?_⟩
      rw [← (k3 t ht).2 z hz, ← bytes_drop, ← bytes_take]
      refine congrArg bytes (List.ext_getElem? fun n => ?_)
      by_cases n32 : n < 32
      · simp only [List.getElem?_take, if_pos n32, List.getElem?_drop, List.getElem?_append, List.length_append, List.length_take, ly]
        rw [min_eq_left (by omega)]
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      · simp only [List.getElem?_take, if_neg n32]
  · rintro it it' ⟨fd, mk, x'⟩ e ⟨-, k⟩
    unfold repair.open_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at k⟩
theorem open_all_spec (v : Slice (alloc.vec.Vec U8)) (found : Slice U8) (marks : Slice Bool) (hf : Found q [] (found, marks)) :
    repair.open_all g dz b sets v found marks ⦃ Found q (passing O P (((owned v.val).filterMap (parcelOf q)).flatMap (opened O gid (dig dz) q))) ⦄ := by
  unfold repair.open_all repair.open_all_loop
  refine index_loop _ (fun m => Found q (passing O P ((((owned v.val).take m).filterMap (parcelOf q)).flatMap (opened O gid (dig dz) q))))
    _ _ _ _ (by simp) hf ?_ ?_
  · rintro m it it' ⟨fd, mk⟩ hm e k
    have hm : m.val < v.val.length := by simpa using hm
    unfold repair.open_all_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v m hm) fun w hw => spec_bind (open_spec hX h hb dz sets hs _ fd mk k) ?_
    rintro ⟨fd', mk'⟩ k'
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [owned] using hm), List.filterMap_append, List.flatMap_append]
    rw [deref_val, hw, ← owned_get, getElem!_pos _ _ (by simpa [owned] using hm)] at k'
    convert k' using 3
    generalize (owned v.val)[m.val]'(by simpa [owned] using hm) = z
    cases c : parcelOf q z <;> simp [c]
  · rintro it it' ⟨fd, mk⟩ e k
    unfold repair.open_all_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at k⟩
end
variable {p : Description (G φ κ)} (hρ : ρ ∈ Estimates.rows) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p)
include hρ hp hd
theorem request_spec (s b j) : confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ r' => (∀ e, r = .Err e → r' = .Err e) ∧
    ∀ x g, r = .Ok x → IsGroup O p x g → ((∀ q : Party (G φ κ), j.val ≠ number q) → Refuses r' .refused) ∧ ∀ q : Party (G φ κ), j.val = number q →
      Matches r' (run O () (repairKem (key s) g.gid q)) .nobody fun z y => dig z.1 = g.gid ∧ bytes z.2.val = B.bytes (n := 1568) y.1 ⦄ ⦄ := by
  have cnf : confirm.check_confirmed d b ⦃ r => ∀ x, r = .Ok x → IsRow x.row ρ ⦄ := by
    refine spec_mono (confirmed_spec hX hρ hp d hd b) ?_
    rintro _ ⟨k1, k2⟩ x rfl
    by_contra n
    obtain ⟨_, e, -⟩ := k1 fun data rest l e => by
      obtain ⟨y, a⟩ := OnRecord.ok (k2 data rest l e)
      revert a; cases run O () (Seeded.check p y) with
      | none => rintro ⟨_, e, -⟩; cases e
      | some g =>
        rw [Option.elim_some]; split
        · rintro ⟨_, e, -⟩; cases e
        · generalize unnamed _ _ = o; cases o <;> rintro ⟨_, e, a⟩ <;> cases e
          exact n a.row
    cases e
  obtain ⟨r, e, hr⟩ := spec_imp_exists cnf
  rw [e, spec_ok]
  unfold repair.repair_key
  rw [e, bind_tc_ok]
  cases r with
  | Err w =>
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ u => by cases u; rfl, fun _ _ u => by cases u⟩
  | Ok x =>
    refine try_ok _ _ (spec_bind (repairable_spec (φ := φ) (κ := κ) (hr x rfl) j) ?_)
    rintro _ (⟨⟨q, hq⟩, rfl⟩ | ⟨n, rfl⟩)
    · refine try_ok _ _ ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (device_key hX s x.gid hq) fun w hw => spec_bind (hX.ek w) fun v hv => (spec_ok _).2 ⟨fun _ u => (by cases u), ?_⟩
      rintro _ g ⟨⟩ hg
      refine ⟨fun n => absurd hq (n q), fun q' e => ?_⟩
      rw [party_eq hq e, Estimates.Repair.repairKem, run_map, run_H, ← hg.gid, ← hw]
      exact ⟨_, rfl, rfl, hv⟩
    · refine try_err _ _ ?_
      simp only [Sess.residual]
      exact (spec_ok _).2 ⟨fun _ u => (by cases u), fun _ _ _ _ => ⟨fun _ => ⟨_, rfl, rfl⟩, fun q e => absurd e (n q)⟩⟩
/-- A call that begins with the check of its recovery data. -/
theorem on_checked {α : Type} (b : Slice U8) {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) group.Checked → Result (Res α)}
    (he : ∀ e, f (.Break (.Err e)) = ok (.Err e)) {Q : Res α → RecoveryData (G φ κ) → Group (G φ κ) → Prop}
    (h : ∀ x y, IsRecord p (bytes b.val) y → (∀ j, Certified O p y j) → IsChecked O p x y →
      f (.Continue x) ⦃ r => Q r y (groupOf O (gidAt O p y) y.publicValues) ⦄) :
    (group.check_for d b >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ r => OnRecord p (bytes b.val) r fun y =>
      (run O () (Seeded.check p y)).elim (Refuses r .nobody) (Q r y) ⦄ := by
  refine onRecord_of (fun c => ?_) (fun c c' => ?_) fun y hy => ?_ <;> refine spec_bind (check_for_spec hX hρ hp d hd b) fun r ⟨k1, k2, k3⟩ => ?_
  · rw [k1 c]; exact try_err _ _ (by rw [he]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
  · rw [k2 c c']; exact try_err _ _ (by rw [he]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
  · have k := k3 y hy
    simp only [run_check O () p y hy]
    split at k
    · obtain ⟨x, rfl, k⟩ := k
      simp only [if_pos ‹∀ j, Certified O p y j›]
      exact try_ok _ _ (h x y hy ‹_› k)
    · simp only [if_neg ‹¬ ∀ j, Certified O p y j›, k]
      exact try_err _ _ (by rw [he]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
theorem reload_spec (s b j) (c : Slice U8) : repair.Signer.recover_repaired s d b j c ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Seeded.check p y)).elim (Refuses r .nobody) fun g =>
      if ∀ q : Party (G φ κ), j.val ≠ number q then Refuses r .refused else ∀ q : Party (G φ κ), j.val = number q →
      if c.length ≠ 32 * secretLength q + 64 then Refuses r .malformed else
      (run O () (reopen p (key s) q y (boxOf (bytes c.val)))).elim (Refuses r .nobody) fun x =>
        Matches r (run O () (load y.publicValues q (keys x.2))) (loadBlame O y.publicValues q (keys x.2))
          fun z a => IsSigner O p z g a ∧ key z.seed = key s ∧ Intact O z ⦄ := by
  have := big
  unfold repair.Signer.recover_repaired
  refine on_checked hX hρ hp d hd b Sess.residual fun x y hy cert k => ?_
  have hr := k.key.group.row
  refine spec_bind (repairable_spec (φ := φ) (κ := κ) hr j) ?_
  rintro _ (⟨⟨q, hq⟩, rfl⟩ | ⟨n, rfl⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 (by rw [if_pos n]; exact ⟨_, rfl, rfl⟩)
  have sole {r : Res session.Signer} {Q : Party (G φ κ) → Prop} (u : Q q) :
      (if ∀ q : Party (G φ κ), j.val ≠ number q then Refuses r .refused else ∀ q : Party (G φ κ), j.val = number q → Q q) := by
    rw [if_neg fun n => n q hq]; exact fun q' e => party_eq hq e ▸ u
  have lh : secretLength q ≤ 84 := held_le hρ q
  refine try_ok _ _ (spec_bind (secret_len_row hr q) fun n hn => ?_)
  step as ⟨t, ht⟩
  refine spec_ite (fun u => (spec_ok _).2 (sole (by rw [if_pos (by scalar_tac)]; exact ⟨_, rfl, rfl⟩))) fun u => ?_
  have lc : c.val.length = 32 * secretLength q + 64 := by scalar_tac
  have lb : (boxOf (bytes c.val)).1.length = 32 * secretLength q := by simp [boxOf, lc]
  have model : run O () (reopen p (key s) q y (boxOf (bytes c.val))) = (run O () (unbox (key s) (gidAt O p y) (number q) (boxOf (bytes c.val)))).map
      (groupOf O (gidAt O p y) y.publicValues, ·) := by
    unfold Estimates.Repair.reopen
    rw [run_bind, run_check O () p y hy, if_pos cert, Option.bind_some, run_bind, run_test, if_pos lb, Option.bind_some, run_bind]
    show (run O () (unbox (key s) (gidAt O p y) (number q) (boxOf (bytes c.val)))).bind _ = _
    cases run O () (unbox (key s) (gidAt O p y) (number q) (boxOf (bytes c.val))) <;> rfl
  have eb : bytes c.val = boxBytes (boxOf (bytes c.val)) := by
    rw [boxBytes, boxOf, bytes_fix_self _ (by simp [lc]), List.take_append_drop]
  refine spec_bind (open_box_at hX s _ hq c eb (lb ▸ Nat.mul_le_mul_left _ (secretLength_le q)) hρ) fun r hr' => ?_
  rw [k.key.gid] at hr'
  cases e : run O () (unbox (key s) (gidAt O p y) (number q) (boxOf (bytes c.val))) with
  | none =>
    rw [e] at hr'; obtain ⟨w, rfl, hw⟩ := hr'
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 (sole (by rw [if_neg (not_not.2 lc), model, e]; exact ⟨_, rfl, hw⟩))
  | some z =>
    rw [e] at hr'; obtain ⟨w, rfl, hw⟩ := hr'
    have lz : z.length = 32 * secretLength q := by
      rw [run_unbox] at e; split at e <;> cases e
      rw [unmasked, xorBytes_length, lb, length_B]; exact min_eq_left (Nat.mul_le_mul_left _ (secretLength_le q))
    refine try_ok _ _ (spec_bind (load_spec hX k.key hq _ (l := keys z) (by rw [deref_val, hw, keys_eq, flat, flatMap_chunks _ lz])
      (by rw [keys_eq, chunks_length, lz]; omega)) fun r hr' => ?_)
    cases r with
    | Err w =>
      refine try_err _ _ ?_
      simp only [Sess.residual]
      refine (spec_ok _).2 (sole ?_)
      rw [if_neg (not_not.2 lc), model, e, Option.map_some, Option.elim_some]
      revert hr'; cases run O () (load ..) <;> rintro ⟨_, ⟨⟩, u⟩
      exact ⟨_, rfl, u⟩
    | Ok w =>
      refine try_ok _ _ ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (cut_spec _ _ _ (by simp)) fun v hv => spec_bind (mac_of_box c eb) fun t' ht' => (spec_ok _).2 (sole ?_)
      rw [if_neg (not_not.2 lc), model, e, Option.map_some, Option.elim_some]
      have mz : hk O (.mac (key s) (gidAt O p y) (number q) z) = (boxOf (bytes c.val)).2 := by
        rw [run_unbox] at e; split at e <;> cases e; assumption
      have ev : key v = key s := congrArg (fixed 32) (hv.trans (by simp))
      revert hr'; cases el : run O () (load ..) <;> rintro ⟨_, ⟨⟩, u⟩
      obtain ⟨wi, ws⟩ := u.secret hρ lz el
      exact ⟨_, rfl, ⟨k.key.group, u⟩, ev, by dsimp only; rw [ht', ev, k.key.gid, wi, ws, mz], held_eq hr u.i u.held⟩
theorem take_spec (s b gid j) (v : Slice (alloc.vec.Vec U8)) : repair.Signer.take_parcels s d b gid j v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Seeded.check p y)).elim (Refuses r .nobody) fun g =>
      if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ g.gid ∨ ρ.n < v.length then Refuses r .refused else
      ∀ q : Party (G φ κ), j.val = number q → (restored O (key s) g y.publicValues q (owned v.val)).elim (Refuses r .refused) fun x =>
        Matches r (run O () (Estimates.Repair.Plain.rebox (key s) g.gid q y.publicValues x)) (loadBlame O y.publicValues q x)
          fun m z => bytes m.val = boxBytes z ⦄ := by
  have := big
  unfold repair.Signer.take_parcels
  refine on_checked hX hρ hp d hd b Sess.residual fun x y hy cert k => ?_
  have hr := k.key.group.row; have hn := hr.n
  refine spec_bind (repairable_spec (φ := φ) (κ := κ) hr j) ?_
  have no {c : Prop} [Decidable c] {Q : Res (alloc.vec.Vec U8) → Prop} (hc : c) :
      ok (.Err .Refused) ⦃ r => if c then Refuses r .refused else Q r ⦄ := (spec_ok _).2 (by rw [if_pos hc]; exact ⟨_, rfl, rfl⟩)
  rintro _ (⟨⟨q, hq⟩, rfl⟩ | ⟨n, rfl⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual]
    exact no (.inl n)
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun e he => ?_
  have eb : e = true ↔ dig gid = gidAt O p y := by rw [he, decide_eq_true_eq, to_slice_val, to_slice_val, dig_inj, k.key.gid]
  refine spec_ite (fun c1 => spec_ite (fun c2 => no (.inr (.inr (by scalar_tac)))) fun c2 => ?_) fun c1 => no (.inr (.inl (mt eb.2 c1)))
  have sole {r : Res (alloc.vec.Vec U8)} {Q : Party (G φ κ) → Prop} (u : Q q) :
      (if (∀ q : Party (G φ κ), j.val ≠ number q) ∨ dig gid ≠ (groupOf O (gidAt O p y) y.publicValues).gid ∨ ρ.n < v.length then Refuses r .refused
      else ∀ q : Party (G φ κ), j.val = number q → Q q) := by
    rw [if_neg fun n => n.elim (fun n => n q hq) fun n => n.elim (fun n => n (eb.1 c1)) fun n => c2 (by scalar_tac)]
    exact fun q' e => party_eq hq e ▸ u
  have lh := held_le hρ q
  refine spec_bind (device_key hX s _ hq) fun dz hz => spec_bind (held_row hr hq) fun sets hs => ?_
  have ls := hs.length
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun f hf => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun m hm => ?_
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (open_all_spec hX k.key hq dz _ (by rw [deref_val]; exact hs) v _ _ ⟨(by simp [hf.1]; scalar_tac : f.val.length = _),
    (by simp [hm.1, ls] : m.val.length = _), fun t ht => ⟨?_, nofun⟩⟩) ?_
  · show m.val[t]! = false
    rw [hm.1, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
  rintro ⟨fd, mk⟩ found
  have all := found.all
  rw [hz, k.key.gid] at all
  have model := restored_eq (O := O) (key s) (groupOf O (gidAt O p y) y.publicValues) y.publicValues q (owned v.val)
  have marks : repair.all (alloc.vec.Vec.deref ⟨mk⟩) ⦃ r => r = true ↔ ∀ t < (held q).length, mk.val[t]! = true ⦄ := by
    unfold repair.all repair.all_loop
    refine spec_mono (all_loop _ (fun t => mk.val[t]! = true) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ?_
    · intro t it it' z _ ht e
      unfold repair.all_loop.body
      simp only [e, bind_tc_ok]
      exact spec_bind (slice_index _ t (by simpa using ht)) fun u hu => (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hu, deref_val]; rfl⟩
    · intro it it' z e
      unfold repair.all_loop.body
      simp [e]
    · have : mk.val.length = (held q).length := found.2.1
      simp [this]
  refine spec_bind marks fun r hr' => ?_
  rw [show (groupOf O (gidAt O p y) y.publicValues).gid = gidAt O p y from rfl] at model
  rw [← model] at all
  cases e : restored O (key s) (groupOf O (gidAt O p y) y.publicValues) y.publicValues q (owned v.val) with
  | none =>
    rw [e] at all
    rw [if_neg (mt hr'.1 all)]
    exact (spec_ok _).2 (sole (by rw [e]; exact ⟨_, rfl, rfl⟩))
  | some z =>
  rw [e] at all
  obtain ⟨a1, a2, a3⟩ := all
  have a2 : bytes (alloc.vec.Vec.deref ⟨fd⟩).val = flat z := by rw [deref_val]; exact a2
  have wide : (flat z).length ≤ 32 * (G φ κ).width := by rw [flat_length, a3]; exact Nat.mul_le_mul_left _ (secretLength_le q)
  rw [if_pos (hr'.2 a1)]
  refine spec_bind (close_box_at hX s _ hq _ (by rw [of_bytes a2]; exact wide) hρ) fun box hb => ?_
  rw [a2, k.key.gid] at hb
  dsimp only at hb
  generalize hm : hk O (.mac (key s) (gidAt O p y) (number q) (flat z)) = mac at hb
  have back : run O () (unbox (key s) (gidAt O p y) (number q) (xorBytes (flat z) (hk O (.box (key s) mac)).bytes, mac)) = some (flat z) := by
    have : unmasked O (key s) (xorBytes (flat z) (hk O (.box (key s) mac)).bytes, mac) = flat z := xorBytes_twice _ _ (by rwa [length_B])
    rw [run_unbox, this, if_pos hm]
  have rebox : run O () (Estimates.Repair.Plain.rebox (key s) (gidAt O p y) q y.publicValues z) =
      (run O () (load y.publicValues q z)).map fun _ => (xorBytes (flat z) (hk O (.box (key s) mac)).bytes, mac) := by
    unfold Estimates.Repair.Plain.rebox
    simp only [run_bind, run_H, Option.bind_some, hm, back, keys_flat, run_discard]
    cases run O () (load ..) <;> rfl
  refine spec_bind (open_box_at hX s _ hq _ (by rw [deref_val]; exact hb) (by rw [xorBytes_length]; exact (min_le_left ..).trans wide) hρ) fun r hr'' => ?_
  rw [k.key.gid, back] at hr''
  obtain ⟨w, rfl, hw⟩ := hr''
  refine try_ok _ _ (spec_bind (load_spec hX k.key hq _ (l := z) (by rw [deref_val, hw]) a3) fun r hl => ?_)
  cases r with
  | Err w =>
    refine try_err _ _ ?_
    simp only [Sess.residual]
    refine (spec_ok _).2 (sole ?_)
    rw [e, Option.elim_some, show (groupOf O (gidAt O p y) y.publicValues).gid = gidAt O p y from rfl, rebox]
    revert hl; cases run O () (load ..) <;> rintro ⟨_, ⟨⟩, u⟩
    exact ⟨_, rfl, u⟩
  | Ok w =>
    refine try_ok _ _ ((spec_ok _).2 (sole ?_))
    rw [e, Option.elim_some, show (groupOf O (gidAt O p y) y.publicValues).gid = gidAt O p y from rfl, rebox]
    revert hl; cases run O () (load ..) <;> rintro ⟨_, ⟨⟩, u⟩
    exact ⟨_, rfl, hb⟩
end Rime.Tie.Seeded
