import Refine.PingoHelped.Witness.Keys
import Refine.Pingo.Proof.Rounds
/-! # The translated rounds 4 and 5 give values -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo Refine.Pingo.Witness.Keys
open List (ofFn range replicate)
open pingo (Keys)
open Refine.Pingo.Witness (Eats)

/-- An entry of round 3 on the stream f, with a contribution of zeros. -/
def entryOn (x : Plan) (f : Flow) : Bytes :=
  read f 0 64 ++ xor (putBits (replicate x.steps 10) (replicate x.steps 0) ++ putBits (replicate 1536 23) (replicate 1536 0)) (read f 64 x.part)
theorem inner_length (x : Plan) : (putBits (replicate x.steps 10) (replicate x.steps 0) ++ putBits (replicate 1536 23) (replicate 1536 0)).length = x.part := by
  rw [List.length_append, Rl.bits_length, Rl.bits_length, (Kg.steps_le x).2]; rfl
theorem entry_length (x f) : (entryOn x f).length = 64 + x.part := by
  rw [entryOn, List.length_append, Rd.lr, Refine.Pingo.xor, List.length_zipWith, Rd.lr, inner_length, min_self]
theorem opens_on (s : Run) (hl : s.listed = (range s.N).flatMap fun j => entryOn s.k.x (s.sealing j (replicate 64 0))) :
    ∃ y, (s.certify crypto ((range s.N).flatMap fun _ => replicate 64 0)).run = some (.ok y) := by
  have z (n b : ℕ) (h : 0 < b) : ∀ v ∈ replicate n 0, v < b := fun v hv => List.eq_of_mem_replicate hv ▸ h
  have g1 := Rl.bits_back s.k.x.steps 10 _ List.length_replicate (z s.k.x.steps _ (by norm_num))
  have g2 := Rl.bits_back 1536 23 _ List.length_replicate (z 1536 _ (by norm_num))
  have q := z 1536 Common.q (by norm_num [Common.q])
  have l1 : (putBits (replicate s.k.x.steps 10) (replicate s.k.x.steps 0)).length = s.k.x.steps * 10 / 8 := (Rl.bits_length ..).trans (Kg.steps_le _).2
  have l2 : (putBits (replicate 1536 23) (replicate 1536 0)).length = 4416 := Rl.bits_length ..
  have lo := inner_length s.k.x
  have e (j) (hj : j < s.N) : slice s.listed (64 + s.k.x.part) j = entryOn s.k.x (s.sealing j (replicate 64 0)) := by
    rw [hl, Rl.slice_flat _ _ _ j (by simpa using hj) fun _ _ => entry_length .., List.getElem_range]
  unfold entryOn at e
  have m := Eats.mapM (f := Kg.opened s) (range s.N) (fun _ => replicate 64 0) (fun _ => (replicate s.k.x.steps 0, replicate 1536 0)) fun j hj => by
    have hj : j < s.N := by simpa using hj
    unfold Kg.opened Kg.inner
    generalize getBits (replicate 1536 23) = G' at *
    generalize putBits (replicate 1536 23) (replicate 1536 0) = B at *
    generalize replicate 1536 0 = w at *
    refine (Eats.take List.length_replicate).bind1 ((Eats.need ?_).bind0 ?_)
    · rw [e j hj]; exact (List.take_left' (Rd.lr ..)).symm
    · rw [e j hj, List.drop_left' (Rd.lr ..), Rd.xor_twice _ _ (by rw [lo, Rd.lr])]
      exact Eats.within ((Eats.take l1).bind ((Eats.orElse g1).bind0
        (((Eats.take l2).bind1 ((Eats.orElse g2).bind0 ((Eats.need q).bind0 (f := fun _ => pure w) (.pure w)))).bind1 (.pure _))))
  have := m []
  rw [List.append_nil] at this
  unfold Run.certify
  rw [run_bind]
  erw [this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_orElse]
  exact ⟨_, rfl⟩
theorem opened_on (s : Run) (l : Bytes) (h : l.length = (64 + s.k.x.part) * s.N) (o : slice l (64 + s.k.x.part) s.k.i = s.own ++ s.part) :
    (s.open l).run = some (.ok (({ s with listed := l }, s.sd), [])) := by
  have := (Eats.take h) []
  rw [List.append_nil] at this
  unfold Run.open
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos o]
  rfl

theorem folds {σ ι : Type} {f : σ → ι → P σ} (m : ι → Bytes) (h : ∀ a i, ∃ b, Eats (f a i) (m i) b) (l : List ι) :
    ∀ a, ∃ b, Eats (l.foldlM f a) (l.flatMap m) b := by
  induction l with
  | nil => exact fun a => ⟨a, .pure a⟩
  | cons i l ih => exact fun a => (h a i).elim fun b e => (ih b).imp fun _ e' => by rw [List.foldlM_cons, List.flatMap_cons]; exact e.bind e'
/-- Parcels of zeros under their tags. -/
theorem compares (s : Run) (hi : s.k.i < s.N) (ho : s.own.length = 64) : ∃ m y, (s.compare crypto m).run = some (.ok y) ∧
    m.length ≤ 64 * s.N + s.N * (1600 + 32 * s.k.held.length) := by
  let listed := (range s.N).flatMap fun _ => s.own
  have ll : listed.length = 64 * s.N := by rw [Rl.flat_length _ 64 _ fun _ _ => ho, List.length_range]
  let sealed (j : ℕ) : Bytes := replicate (32 * (s.k.held.filter (s.k.x.dealer · = j)).length) 0
  let one (j : ℕ) : Bytes := replicate 1568 0 ++ (sealed j ++ hashed "pingo/key-tag"
    (Refine.Pingo.Run.keyed s.did j s.k.i (slice listed 64 j) (replicate 1568 0, bytes secret.val.val) ++ sealed j) 32)
  refine ⟨listed ++ s.others.flatMap one, ?_⟩
  rw [exists_and_right]
  constructor
  · unfold Run.compare
    rw [run_bind, Eats.take ll]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_need, if_pos (Rl.slice_flat (fun _ => s.own) 64 (range s.N) s.k.i (by simpa using hi) fun _ _ => ho)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, ← List.append_nil (s.others.flatMap one)]
    generalize e : List.foldlM (m := P) _ _ _ = z
    obtain ⟨b, hb⟩ : ∃ b, Eats z (s.others.flatMap one) b := e ▸ folds one (fun a j => ⟨_, (Eats.take List.length_replicate).bind
      ((Eats.take List.length_replicate).bind ((Eats.orElse (e := .Malformed) (v := bytes secret.val.val) rfl).bind ((Eats.take (Rl.hashed_length ..)).bind1 (Eats.need rfl).last)))⟩) _ _
    rw [hb]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_done, if_pos rfl]
    exact ⟨_, rfl⟩
  · rw [List.length_append, ll, List.length_flatMap]
    refine Nat.add_le_add_left ((List.sum_le_card_nsmul _ (1600 + 32 * s.k.held.length) fun n hn => ?_).trans ?_) _
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
      have := List.length_filter_le (fun H => decide (s.k.x.dealer H = j)) s.k.held
      simp only [one, sealed, List.length_append, List.length_replicate, Rl.hashed_length]; omega
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans List.length_range.le)

/-- For each plan on a row of Table 1 of specs/glaze-helped.md, the translated reply gives a message in round 2 after start, and a message
in round 4 and the three strings in round 5 on some values. -/
theorem reached (hw : Words64) : ∃ (_ : Keys) (C : Crypto), Obeys C ∧ ∀ x : Plan, x.Online →
    (∃ seed served desc fresh k o m k' o', keygen.KeyGen.start seed served 0#usize desc fresh = ok (.Ok (k, o)) ∧
      keygen.KeyGen.reply k m = ok (.Ok (.Send k' o')) ∧ IsPlan k.s.plan x) ∧
    ∃ (k3 k4 : keygen.KeyGen) (s3 s4 : Run) (x3 x4 : Slice U8), s3.k.x = x ∧ s4.k.x = x ∧
      IsRun k3 s3 ∧ s3.round = 3 ∧ (∃ k o, keygen.KeyGen.reply k3 x3 = ok (.Ok (.Send k o))) ∧
      IsRun k4 s4 ∧ s4.round = 4 ∧ ∃ a b c, keygen.KeyGen.reply k4 x4 = ok (.Ok (.Certify a b c)) := by
  rw [← Kg.stands_eq]
  refine ⟨Refine.Pingo.Witness.Keys.calls, crypto, obeys, fun x ho => ?_⟩
  let _ := Refine.Pingo.Witness.Keys.calls
  have hv : x.Valid := .inl ho
  obtain ⟨d, hd⟩ := slice_of (descOf x) (desc_length hv)
  let z : Digest := .repeat _ 0#u8
  obtain ⟨served, sv⟩ := Refine.Pingo.Witness.Keys.digest_of (Refine.Pingo.didOf (descOf x)) (Refine.Pingo.Rl.hashed_length ..)
  obtain ⟨⟨s, out⟩, hy, rfl, r1⟩ := begins hv (bytes z.val) (bytes z.val)
  have b := Kg.start_runs obeys hw z served 0#usize d z
  rw [hd, sv, show (0#usize).val = 0 from rfl, at_end hy] at b
  obtain ⟨⟨k, o⟩, ek, h, -⟩ := gives b
  have h : Kg.Stands k s := h
  have hN : s.N ≤ 25 := h.toFixed.n.2
  have pe := Kg.part_le s.k.x
  have big : (64 + s.k.x.part) * s.N ≤ 8000 * 25 := Nat.mul_le_mul (by omega) hN
  have ol : s.own.length = 64 := by rw [← h.own, bytes_length]; simp
  refine ⟨?_, ?_⟩
  · obtain ⟨m, y, e, lm⟩ := compares s h.i.2 ol
    have := h.toFixed.lens.2.2.2
    have : s.N * (1600 + 32 * s.k.held.length) ≤ 25 * (1600 + 32 * 2 ^ 25) := Nat.mul_le_mul hN (by omega)
    obtain ⟨v, hm⟩ := vec_of hw m (by omega)
    have r := Kg.reply_runs obeys hw h ho.1 v.deref
    have r1 : s.round = 1 := r1
    rw [deref_val, hm, Run.reply, if_pos (by omega), run_map, if_pos r1, e] at r
    obtain ⟨n, en, q⟩ := gives r
    cases n with
    | Send a b => exact ⟨z, served, d, z, k, o, _, a, b, ek, en, h.setup.1.plan.1⟩
    | Certify => exact q.elim
  obtain ⟨v3, hv3⟩ := vec_of hw (replicate (64 * s.N) 0) (by rw [List.length_replicate]; omega)
  obtain ⟨p, hp⟩ := vec_of hw (replicate s.k.x.part 0) (by rw [List.length_replicate]; omega)
  generalize hP : replicate s.k.x.part (0 : Fin 256) = pt at hp
  have pl : pt.length = s.k.x.part := by rw [← hP, List.length_replicate]
  let s3 : Run := { s with
    round := 3, listed := replicate (64 * s.N) 0, k := { s.k with sid := bytes k.sid.val, salt := bytes k.salt.val }, part := pt,
    sd := bytes k.sd.val.val, rho := bytes k.rho.val }
  let k3 : keygen.KeyGen := { k with round := 3#u8, listed := v3, part := ⟨p⟩ }
  have h3 : Kg.Stands k3 s3 := ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨rfl, show 1 ≤ 3 by decide, show 3 ≤ 4 by decide⟩,
    fun _ => ⟨hv3, by rw [if_neg (show ¬ s3.round = 4 from (by decide : ¬ (3 : ℕ) = 4))]; exact List.length_replicate, rfl⟩,
    by rw [if_neg (show ¬ s3.round ≤ 2 from (by decide : ¬ (3 : ℕ) ≤ 2))]; exact ⟨⟨hp, rfl⟩, rfl, rfl⟩⟩
  have el (a : ℕ) (_ : a ∈ range s.N) : (s.own ++ pt).length = 64 + s.k.x.part := by rw [List.length_append, ol, pl]
  have ll : ((range s.N).flatMap fun _ => s.own ++ pt).length = (64 + s.k.x.part) * s.N := by rw [Rl.flat_length _ _ _ el, List.length_range]
  obtain ⟨x3, hx3⟩ := slice_of ((range s.N).flatMap fun _ => s.own ++ pt) (by omega)
  have o3 := opened_on s3 _ ll (Rl.slice_flat (fun _ => s.own ++ pt) _ (range s.N) s.k.i (by simpa using h.i.2) el)
  have r3 := Kg.reply_runs obeys hw h3 ho.1 x3
  rw [hx3, Run.reply, if_pos (show s3.round < 4 from (by decide : (3 : ℕ) < 4)), run_map,
    if_neg (show ¬ s3.round = 1 from (by decide : ¬ (3 : ℕ) = 1)), if_neg (show ¬ s3.round = 2 from (by decide : ¬ (3 : ℕ) = 2)), o3] at r3
  obtain ⟨n3, e3, q3⟩ := gives r3
  have l4 : ((range s.N).flatMap fun j => entryOn s.k.x (s3.sealing j (replicate 64 0))).length = (64 + s.k.x.part) * s.N := by
    rw [Rl.flat_length _ _ _ fun _ _ => entry_length .., List.length_range]
  obtain ⟨v4, hv4⟩ := vec_of hw ((range s.N).flatMap fun j => entryOn s.k.x (s3.sealing j (replicate 64 0))) (by omega)
  let s4 : Run := { s3 with round := 4, listed := (range s.N).flatMap fun j => entryOn s.k.x (s3.sealing j (replicate 64 0)) }
  let k4 : keygen.KeyGen := { k3 with round := 4#u8, listed := v4 }
  have h4 : Kg.Stands k4 s4 := ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨rfl, show 1 ≤ 4 by decide, show 4 ≤ 4 by decide⟩,
    fun _ => ⟨hv4, by rw [if_pos (show s4.round = 4 from rfl)]; exact l4, rfl⟩,
    by rw [if_neg (show ¬ s4.round ≤ 2 from (by decide : ¬ (4 : ℕ) ≤ 2))]; exact ⟨⟨hp, rfl⟩, rfl, rfl⟩⟩
  obtain ⟨y4, o4⟩ := opens_on s4 rfl
  obtain ⟨x4, hx4⟩ := slice_of ((range s.N).flatMap fun _ => replicate 64 0) (by
    rw [Rl.flat_length _ 64 _ fun _ _ => List.length_replicate, List.length_range]; omega)
  have r4 := Kg.reply_runs obeys hw h4 ho.1 x4
  rw [hx4, Run.reply, if_neg (show ¬ s4.round < 4 from (by decide : ¬ (4 : ℕ) < 4)), run_map, show s.N = s4.N from rfl, o4] at r4
  obtain ⟨n4, e4, q4⟩ := gives r4
  refine ⟨k3, k4, s3, s4, x3, x4, rfl, rfl, h3, rfl, ?_, h4, rfl, ?_⟩
  · cases n3 with
    | Send a b => exact ⟨a, b, e3⟩
    | Certify => exact q3.elim
  · cases n4 with
    | Send => exact q4.elim
    | Certify a b c => exact ⟨a, b, c, e4⟩

/-- The premises of Reloads hold together on each valid plan. -/
theorem reloads_met (x : Plan) (hv : x.Valid) : ∃ (C : Crypto) (s : Run) (desc msg rest record stored sig cert : Bytes), s.k.x = x ∧
    (setup C desc []).run = some (.ok ((s.k.x, s.keys), [])) ∧ s.did = didOf desc ∧ s.k.i < s.N ∧ s.k.sid.length = 64 ∧ s.k.salt.length = 64 ∧
    s.rho.length = 32 ∧ (∀ H ∈ s.k.held, (s.k.seed H).length = 32) ∧ (s.certify C msg).run = some (.ok ((record, stored, sig), rest)) ∧
    cert.length = 4627 * s.N ∧ ∀ j < s.N, C.verify (identityOf s.keys j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j) := by
  let k : Keyed := ⟨x, replicate 64 0, replicate 64 0, [], 0, fun _ => replicate 32 0⟩
  let s0 : Run := ⟨didOf (descOf x), allKeys x, [], [], 4, k, [], [], [], replicate 32 0, [], []⟩
  let s : Run := { s0 with listed := (range s0.N).flatMap fun j => entryOn x (s0.sealing j (replicate 64 0)) }
  obtain ⟨⟨⟨a, b, c⟩, r⟩, e⟩ := opens_on s rfl
  have := hv.small.row
  exact ⟨crypto, s, descOf x, _, r, a, b, c, certOn x, rfl, at_end (set_up hv), rfl, (by show 0 < x.row.N; omega), List.length_replicate,
    List.length_replicate, List.length_replicate, fun _ _ => List.length_replicate, e, List.length_replicate, fun _ _ => rfl⟩

end Refine.PingoHelped.Witness
