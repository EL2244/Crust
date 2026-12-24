import Refine.MoulinHelped.Proof.Coordinator.Keep
import Refine.MoulinHelped.Proof.Coordinator.Reply
import Refine.MoulinHelped.Proof.Rounding.Test
open MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The audit in round 4 -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {t : MoulinHelped.Task G} {l : Link G} {m : Party G → ByteBlame.Parts G} {h : ByteBlame.RoundLog G} {r : Broadcast G} {g : group.Group} {a : rounding.Audit}
  {cuts : Slice wire.Cut} {j : Party G}

theorem pieceAt (hc : CutsAre l cuts.val m) {n : ℕ} (hn : n < l.fields.length) {i : Usize} (e : i.val = 2 * n) {ls} (hl : ls ⊆ partyList l.task) :
    Audit.PieceAt cuts l.task i ls fun j => entryOf (m j) n := fun _ hj => have ⟨q, hm⟩ := hc.at (hl hj); ⟨q, hm.entry_spec hn e⟩
theorem any_zip {α β : Type} {A : List α} {O : List β} {n : ℕ} (ha : A.length = n) (ho : O.length = n) (P : α → β → Prop) [∀ a b, Decidable (P a b)] (da db) :
    ((A.zip O).any fun y => P y.1 y.2) = true ↔ ∃ k < n, P (A.getD k da) (O.getD k db) := by
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_iff_getElem, List.length_zip, ha, ho, min_self]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, p⟩
    exact ⟨k, hk, by simpa [ha, ho, hk] using p⟩
  · rintro ⟨k, hk, p⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by simpa [ha, ho, hk] using p⟩
theorem lookup_zip {β : Type} : ∀ {A : List ℕ} {O : List β}, A.Nodup → ∀ {k} (d), k < A.length → k < O.length →
    (A.zip O).lookup (A.getD k 0) = some (O.getD k d)
  | _ :: _, _ :: _, _, 0, _, _, _ => by simp
  | a :: A, o :: O, nd, k + 1, d, h1, h2 => by
    have h1' : k < A.length := by simpa using h1
    have : A.getD k 0 ≠ a := fun e => (List.nodup_cons.1 nd).1 (by rw [← e, List.getD_eq_getElem _ _ h1']; exact List.getElem_mem _)
    rw [List.zip_cons_cons, List.getD_cons_succ, List.lookup_cons, show (A.getD k 0 == a) = false by simpa using this,
      lookup_zip (List.nodup_cons.1 nd).2 d h1' (by simpa using h2)]; rfl
/-- What the audit reads: the messages of round 4 and those of round 1. -/
structure Auditing (t : MoulinHelped.Task G) (l : Link G) (m : Party G → ByteBlame.Parts G) (h : ByteBlame.RoundLog G) (r : Broadcast G) : Prop where
  (batch : Road.Batch t) (sound : Sound t) (task : l.task = t) (n : l.n = 3) (attempts : l.attempts = 0) (audited : l.audited = r.audited)
  (card : #r.audited = t.audits) (parted : ∀ j ∈ t.partyList, Parted l j (m j))
  first : ∃ e, h[0]? = some e ∧ e.1.task = t ∧ e.1.n = 0 ∧ e.1.attempts = 0 ∧ ∀ j ∈ t.partyList, Parted e.1 j (e.2.1 j)
namespace Auditing
variable (A : Auditing t l m h r)
include A
theorem fields : l.fields = t.rounds.getD 3 [] := by rw [Link.fields, if_pos A.attempts, A.task, A.n]
omit A in
theorem rounder (hj : j ∈ t.rounders) : j ∈ t.partyList := holders_olds t (List.mem_of_mem_take (rounders_sort t ▸ (mem_sort (· ≤ ·)).2 hj))
theorem seeds (hj : j ∈ t.rounders) : entryOf (m j) 1 = (m j).octets.flatten ∧ (m j).octets.length = t.audits ∧ ∀ x ∈ (m j).octets, x.length = 64 := by
  obtain ⟨-, -, -, ⟨p1, -, p3⟩, -⟩ := places A.batch
  rw [← A.fields] at p1 p3
  have P := A.parted j (rounder hj)
  obtain ⟨e1, e2⟩ := P.octets p1 fun k hk f hf => p3 f (by rwa [show k = 0 by omega] at hf)
  have := P.blocks p1 e1 ((mem_sort _).2 hj)
  simp only [A.n, A.task, Nat.reduceEqDiff, if_false, or_self] at this
  exact ⟨e2, this⟩
theorem block (hj : j ∈ t.rounders) (k : ℕ) : blockAt 64 k (entryOf (m j) 1) = (m j).octets.getD k [] := by
  rw [(A.seeds hj).1]; exact flatten_block (A.seeds hj).2.2 k
theorem size (hj : j ∈ t.rounders) : (entryOf (m j) 1).length = 64 * t.audits := by
  obtain ⟨e, l1, l2⟩ := A.seeds hj
  rw [e, List.length_flatten, List.map_congr_left l2, List.map_const', List.sum_replicate, l1, smul_eq_mul, Nat.mul_comm]
theorem opening (hj : j ∈ t.rounders) : ∃ e, h[0]? = some e ∧ entryOf (e.2.1 j) 0 = nonceOf h j ∧ (entryOf (e.2.1 j) 1).length = 192 * t.candidates ∧
    ∀ c, blockAt 192 c (entryOf (e.2.1 j) 1) = (h.octets 0 j).getD c [] := by
  obtain ⟨e, he, et, en, ez, P⟩ := A.first
  have fs : e.1.fields = [.nonces, .octets (t.rounders.sort (· ≤ ·))] := by rw [Link.fields, if_pos ez, et, en]; exact (places A.batch).1
  have P := P j (rounder hj)
  have f1 : e.1.fields[1]? = some (.octets (t.rounders.sort (· ≤ ·))) := by rw [fs]; rfl
  obtain ⟨e1, e2⟩ := P.octets f1 fun k hk f hf => by rw [show k = 0 by omega, fs] at hf; cases hf; nofun
  have b := P.blocks f1 e1 ((mem_sort _).2 hj)
  simp only [en, et, if_true, true_or] at b
  refine ⟨e, he, ?_, ?_, fun c => ?_⟩
  · rw [← head_listed (m := e.2.1) P (show e.1.fields[0]? = some .nonces by rw [fs]; rfl) (List.mem_append_left _ (et ▸ rounder hj)) (.inl rfl), nonceOf, he]
    show _ = (e.2.1 j)[0]?.elim [] (·.2.headD [])
    cases (e.2.1 j)[0]? <;> rfl
  · rw [e2, List.length_flatten, List.map_congr_left b.2, List.map_const', List.sum_replicate, b.1, smul_eq_mul, Nat.mul_comm]
  · rw [e2, RoundLog.octets, he]; exact flatten_block b.2 c
theorem column_at {n : ℕ} {v : List (alloc.vec.Vec U8)} (hv : owned v = column t h 0 fun _ => n) (hj : j ∈ t.rounders) {e} (he : h[0]? = some e) :
    ∃ q : placeOf t j < v.length, bytes v[placeOf t j].val = entryOf (e.2.1 j) n := by
  rw [column, he] at hv
  exact Rows.at (ps := v) (φ := fun j => entryOf (e.2.1 j) n) (by rw [Rows, batch_parties A.batch]; exact hv) (List.mem_append_left _ (rounder hj))
theorem false_seeds (hg : GroupIs g t) (ha : AuditIs a t r) {nonces seeds : Slice (alloc.vec.Vec U8)} (h1 : owned nonces.val = column t h 0 fun _ => 0)
    (h2 : owned seeds.val = column t h 0 fun _ => 1) (hc : CutsAre l cuts.val m) :
    rounding.Audit.false_seeds (X := X.ext) a g nonces seeds cuts ⦃ v => nats v.val = placesOf t (falseSeeds X l h m) ⦄ := by
  obtain ⟨e, he, -⟩ := A.first
  have f1 := (places A.batch).2.2.2.1.1
  rw [← A.fields] at f1
  have ps := pieceAt hc (List.getElem?_eq_some_iff.1 f1).1 (i := 2#usize) rfl (ls := t.rounders.sort (· ≤ ·))
    fun j hj => A.task ▸ List.mem_append_left _ (rounder ((mem_sort _).1 hj))
  have op (j) (hj : j ∈ t.rounders) : entryOf (e.2.1 j) 0 = nonceOf h j ∧ (entryOf (e.2.1 j) 1).length = 192 * t.candidates ∧
      ∀ c, blockAt 192 c (entryOf (e.2.1 j) 1) = (h.octets 0 j).getD c [] := by
    obtain ⟨e', he', x⟩ := A.opening hj
    obtain rfl : e' = e := by simpa [he] using he'.symm
    exact x
  refine spec_mono (Audit.false_seeds_spec X hg (batch_new A.batch) ha (nonce := fun j => entryOf (e.2.1 j) 0) (com := fun j => entryOf (e.2.1 j) 1)
    (fun j hj => A.column_at h1 hj he) (fun j hj => have ⟨q, x⟩ := A.column_at h2 hj he; ⟨q, x, (op j hj).2.1⟩) (A.task ▸ ps) fun j hj => A.size hj) fun v hv => ?_
  rw [hv, falseSeeds, A.task]
  refine congrArg _ (List.filter_congr fun j hj => Bool.eq_iff_iff.2 ?_)
  have hj := (mem_sort _).1 hj
  rw [decide_eq_true_eq, seedsTold, A.audited, any_zip (by rw [length_sort, A.card]) (A.seeds hj).2.1
    (fun c x => seedCom X t h j c x ≠ (h.octets 0 j).getD c []) 0 []]
  simp only [A.block hj, (op j hj).1, (op j hj).2.2, seedCom]
theorem passes (hg : GroupIs g t) (ha : AuditIs a t r) {d : rounding.Dithers} (hd : Audit.DithersAre d t l.sid l.ditherSalt) (hnu : l.ditherSalt ≠ [])
    {opened : Slice field.Fq} (ho : HoldsQ opened.val (2816 * t.candidates) (ofQ ((typed t h).roundingSum t))) (hc : CutsAre l cuts.val m) :
    rounding.Audit.passes (X := X.ext) a g d opened cuts ⦃ v => v = true ↔ Audited X l h r m ⦄ := by
  obtain ⟨-, -, -, ⟨f1, f2, -⟩, -⟩ := places A.batch
  rw [← A.fields] at f1 f2
  have ok : RoundOk l := roundOk_session (A.task ▸ A.sound) A.attempts (.inl (A.task ▸ batch_new A.batch))
  have p1 := pieceAt hc (List.getElem?_eq_some_iff.1 f1).1 (i := 2#usize) rfl (ls := t.rounders.sort (· ≤ ·))
    fun j hj => A.task ▸ List.mem_append_left _ (rounder ((mem_sort _).1 hj))
  have kp (j) (hj : j ∈ t.holders) : j ∈ t.partyList := mem_olds.2 (Task.holders_subset t hj)
  have p2 := pieceAt hc (List.getElem?_eq_some_iff.1 f2).1 (i := 4#usize) rfl (ls := t.holders.sort (· ≤ ·))
    fun j hj => A.task ▸ List.mem_append_left _ (kp j ((mem_sort _).1 hj))
  unfold Audited
  rw [A.task] at p1 p2 ⊢
  refine Audit.passes_spec X hg (batch_new A.batch) ha hd _ _ (Audit.tab_q.2 ho) le_rfl p1 (fun j hj => A.size hj) (fun j hj k hk => ?_) p2 fun j hj => ?_
  · dsimp only
    rw [if_pos ((mem_sort _).2 hj), seedsTold, A.audited, lookup_zip (sort_nodup _ _) [] (by rwa [length_sort, A.card]) (by rwa [(A.seeds hj).2.1]),
      A.block hj, Option.map_some, ditherAt, if_neg hnu, A.task]
    refine congrArg some (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [Audit.dithersOf, ditherOf, drawGa, after, Link.dither] <;> rw [nth, dif_pos (by omega)] <;> rfl
  · have P := A.parted j (kp j hj)
    have hs : j ∈ (Field.toCoordinator (t.holders.sort (· ≤ ·)) [(false, 40), (true, 40)]).senders l.task := (mem_sort _).2 hj
    obtain ⟨⟨z, ez⟩, -⟩ := P.entry_values f2 hs rfl
    dsimp only
    rw [P.told ok f2 rfl hs, ez, Byte.unpack_pack]
    exact ⟨(Byte.pack_cut _ _).symm, funext fun k => by simp [cut, valueForm, Form.span, span]; omega⟩
end Auditing
end Refine.Helped.Coordinator
