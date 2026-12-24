import Refine.MoulinMajorityFull.Proof.BatchCoordinatorCarried
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeOpen
import Refine.MoulinMajorityFull.Proof.KeyShareReport
import Refine.MoulinMajorityFull.Proof.TaskWrite
open Common Refine.MoulinMajorityFull.Online MoulinMajority
open _root_.Rust moulin_majority_full.coordinator.channel moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}

theorem log_new_any {a : alloc.sync.Arc quorum.Quorum} (k : task.Task) (cls : Usize) (seats : k.parties = a.val.old) (tries : k.attempts.val = t.attempts)
    (kind : k.kind = kindOf t) (hc : cls.val = Draw.classNo (G.params t.committee)) (size : k.k.val = max t.slots 1 ∧ k.w.val = t.signers.card)
    (c32 : G.params t.committee = .c32) : replay.Log.new k a cls ⦃ A => LogIs a.val t A { parts := (MoulinMajorityFull.asked k).parts } ⦄ :=
  (spec_ok _).2 ⟨rfl, rfl, seats, tries, kind, hc, .nil, rfl, rfl, fun h => by simp at h, by simp, nofun, size, .nil, nofun, rfl, c32⟩
variable [X : MoulinMajority.Rust.Ext]
omit X in
theorem signers_card {S : Finset (Party G)} {key K k w} (z : k ≠ 0) (le : w ≤ S.card) : (Task.batch S key ⟨K, k, w⟩ : MoulinMajority.Task G).signers.card = w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  show ((S.sort (· ≤ ·)).take w).toFinset.card = w
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, Finset.length_sort]; omega
def batchParts (X : Tables) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (roster called : Bytes) : List Bytes :=
  [version, MoulinMajority.le 1 (if K.slots = 0 then 2 else 4), MoulinMajority.le 1 K.attempts, roster, counted ((Task.batch S key K : MoulinMajority.Task G).partyList.map G.point), called] ++
    (if K.slots = 0 then [] else [MoulinMajority.le 1 K.slots ++ MoulinMajority.le 1 K.signerCount]) ++ [X.keyHash key.rho key.t]
theorem batch_of_spec {k : Kit G} {S key K} {d nu dr : Bytes} {x : Approvals.Report} {report roster seats : Slice U8} {vk k' w' : U8}
    (ok' : Sited k t i) (hw : System.Platform.numBits = 64) (laid : Laid G key.committee d) (ne : (G.members key.committee).Nonempty)
    (on : reportOn X.toTables (bytes roster.val) (bytes report.val) = some x) (ht : t = .batch S key K)
    (deal : ¬ (4 < K.attempts ∧ 2 ^ 24 < dealBytes t i)) (er : bytes roster.val = d) (es : nats seats.val = t.partyList.map G.point)
    (ek : vk.val = K.attempts) (e1 : k'.val = max K.slots 1) (e2 : w'.val = t.signers.card) (hnu : nu.length = 64) (hdr : dr.length = 64)
    (xr : x.rho = key.rho := by rfl) (xT : x.t = key.t := by rfl) :
    coordinator.Coordinator.batch_of report roster seats vk (Array.make 2#usize [k', w']) (Array.make 2#usize [arr 64#usize (fix 64 nu), arr 64#usize (fix 64 dr)])
      ⦃ o => ∃ B y, o = some (B, y) ∧ bytes y.val = encode (batchParts X.toTables S key K x.committee x.name) ∧ CoordinatorIs (coordinatorRels X.toTables) B
        { t := t, job := .batch { l := { bareLink t 0 i with parts := batchParts X.toTables S key K x.committee x.name }, key := key, nu := nu, dr := dr },
          log := some { parts := batchParts X.toTables S key K x.committee x.name } } ⦄ := by
  subst ht
  obtain ⟨K, k₀, w₀⟩ := K
  set t : MoulinMajority.Task G := .batch S key ⟨K, k₀, w₀⟩ with ht
  dsimp only at ek e1 deal
  have big := Out.wide hw
  obtain ⟨fits, eT, eN, eC⟩ := laid.fits ok'.ok.1 ne
  obtain ⟨-, sne, many, k4, k32, kd, shape⟩ := ok'.batch.1
  replace k4 : 4 ≤ K := k4
  replace k32 : K ≤ 32 := k32
  replace kd : 4 ∣ K := kd
  replace many : G.threshold key.committee ≤ S.card := many
  have len := ok'.few
  have card : t.partyList.length = S.card := Finset.length_sort _
  have sl : seats.val.length = S.card := by rw [← nats_length, es, List.length_map, card]
  have tf : t.f = (G.threshold key.committee - 1) / 2 := rfl
  have t3 : 3 ≤ G.threshold key.committee := eT ▸ fits.three
  have c32 : G.params key.committee = .c32 := ((ok'.ok.1.2 key.committee).2.2.resolve_left ne.ne_empty).2.2
  have i0 (x y : U8) : Array.index_usize (Array.make 2#usize [x, y]) 0#usize = ok x := rfl
  have i1 (x y : U8) : Array.index_usize (Array.make 2#usize [x, y]) 1#usize = ok y := rfl
  unfold coordinator.Coordinator.batch_of
  simp only [i0, i1, bind_tc_ok]
  refine spec_bind (committee_read_spec roster) fun o ho => ?_
  rw [er, if_pos fits] at ho
  obtain ⟨ro, rfl, ero⟩ := Option.map_eq_some_iff.1 ho
  have ero : bytes ro.val = d := ero ▸ er
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, Std.lift]
  refine spec_bind (batch_attempts_spec _) fun b hb => ?_
  rw [if_pos (hb.2 (by rw [show (UScalar.cast .Usize vk).val = K by rw [← ek]; scalar_tac]; omega))]
  refine spec_bind (report_on_spec ro _) fun o ho => ?_
  rw [ero, ← er, on] at ho
  cases ho with | @some p _ hp => ?_
  simp only [bind_tc_ok]
  have kind : (if k' > 1#u8 then ok task.Kind.Packed else ok .Batch : Result task.Kind) = ok (kindOf t) := by
    show _ = ok (if k₀ = 0 then _ else _)
    rcases shape with u | u
    · rw [if_neg (by scalar_tac), if_pos u.1]
    · rw [if_pos (by scalar_tac), if_neg (by omega)]
  rw [kind, bind_tc_ok, least_set]
  refine spec_bind (committee_t_spec (ero ▸ fits)) fun tt et => spec_bind (committee_f_spec (ero ▸ fits)) fun f ef => ?_
  rw [ero, eT] at et ef
  have ck : (UScalar.cast .Usize k').val = k'.val := by scalar_tac
  have cw : (UScalar.cast .Usize w').val = w'.val := by scalar_tac
  have tle : G.threshold key.committee ≤ 128 := by have := fits.le; have := fits.most; omega
  refine spec_bind (Packed.packs_spec _ _ _ _ _ (by have := k'.hBounds; scalar_tac)) fun b eb => ?_
  have col {α : Type} {p q : Prop} [Decidable p] [Decidable q] (T N : α) (h : p → q) : (if p then if q then T else N else T) = T := by
    split_ifs with a b <;> first | rfl | exact absurd (h a) b
  rw [kind_eq, bind_tc_ok, show coordinator.Coordinator.batch_of_loop0 = coordinator.Coordinator.batch_of_loop1 from rfl, col _ _ fun u => by
    have z : k₀ ≠ 0 := fun z => by rw [show kindOf t = .Batch from if_pos z] at u; cases u
    obtain ⟨k2, a1, a2, a3⟩ := shape.resolve_left fun u => z u.1
    rw [eb, decide_eq_true_eq, ck, cw, e1, e2, signers_card z a3, ef, et, show seats.len.val = S.card from sl, max_eq_left (by omega)]
    exact ⟨k2, a1, a2, a3⟩]
  refine bind_at (fun s : alloc.vec.Vec U8 => s.val = seats.val) (by step as ⟨s, hs⟩; rw [hs]) fun sv esv => ?_
  refine spec_bind (key_hash_spec hp.key) fun kh ekh => ?_
  have nsv : nats sv.val = t.partyList.map G.point := by rw [esv, es]
  have head : ∃ n, CommitteeHead ro t.f n := by
    have ln : 2 ≤ ro.val.length := by rw [← bytes_length, ero, fits.length]; omega
    have e0 := eT
    rw [← ero] at e0
    rcases e : ro.val with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> rw [e] at ln e0 <;> first | (simp at ln; done) | skip
    have y0 : y.val = G.threshold key.committee := e0
    exact ⟨z.val, y, z, by simp [e], by simp [e], by omega, by rw [y0]; rfl, rfl⟩
  have small : Small t := by simp only [Small, ByteBlame.Road.batch_news ok'.batch, List.append_nil]; omega
  have hp' (z : t.slots ≠ 0) : k'.val = t.slots ∧ min w'.val t.partyList.length = t.signers.card ∧ 2 * t.f + 1 ≤ t.signers.card := by
    obtain ⟨k2, -, a2, a3⟩ := shape.resolve_left fun u => z u.1
    replace a2 : G.threshold key.committee ≤ w₀ := a2
    have : t.signers.card = w₀ := signers_card (k := k₀) z a3
    exact ⟨by show _ = k₀; omega, by omega, by omega⟩
  refine bind_at (· = vk) ?_ ?_
  · unfold coordinator.Coordinator.batch_of_loop1
    refine loop.spec_decr_nat (fun _ => 0) (· = vk) _ _ _ ?_ rfl
    rintro _ rfl
    unfold coordinator.Coordinator.batch_of_loop1.body
    split_ifs with c
    · refine bind_at (fun b => b = decide (dealBytes t i ≤ 2 ^ 24)) ?_ fun b eb => ?_
      · rcases shape with ⟨rfl, rfl⟩ | u
        · exact carried_spec ok'.ok.1 ok'.batch.1 small hw rfl nsv head ek ok'.least
        · have z : t.slots ≠ 0 := by show k₀ ≠ 0; omega
          exact carried_packed_spec ⟨ok'.ok.1, ok'.batch.1, z⟩ hw (mem_olds.1 (List.mem_of_mem_head? ok'.least)) rfl nsv head ek (hp' z)
      · rw [if_pos (by rw [eb, decide_eq_true_eq]; by_contra n; exact deal ⟨by scalar_tac, not_le.1 n⟩)]; simp
    · simp
  intro vk' e'
  subst vk'
  refine spec_bind (quorum_of_spec (t := t) _ ro none rfl nsv head ⟨rfl, rfl⟩ hp') fun cr hc => ?_
  have crewed : QuorumFits (⟨cr⟩ : alloc.sync.Arc quorum.Quorum).val t := ⟨hc, ok'.ok.1, ok'.batch, hw⟩
  simp only [alloc.sync.Arc.new, task_clone, plain, bind_tc_ok]
  refine spec_bind (task_write_spec _ (by dsimp only; rw [esv]; omega)) fun y ey => spec_bind (committee_class_spec (ero ▸ fits)) fun cl ecl => ?_
  refine spec_bind (log_new_any (t := t) _ cl ?_ ek rfl ?_ ⟨e1, e2⟩ c32) fun lg hlg => ?_
  · have : nats sv.val = nats cr.old.val := nsv.trans hc.old.symm
    exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) this)
  · rw [ecl, ero, fits.cls]; show _ = Draw.classNo (G.params key.committee); rw [c32]; rfl
  have parts' : (MoulinMajorityFull.asked ⟨kindOf t, vk, p.committee, sv, some p.name, none, some kh, k', w'⟩).parts = batchParts X.toTables S key ⟨K, k₀, w₀⟩ x.committee x.name := by
    by_cases z : k₀ = 0
    · simp [MoulinMajorityFull.asked, Asked.parts, batchParts, kindNo, kindOf, ht, z, hp.committee, hp.called, ekh, nsv, le_one, xr, xT, ← ek]
      exact (ofNat_byte vk).symm
    · obtain ⟨a, b, -⟩ := hp' z
      obtain ⟨-, -, -, a3⟩ := shape.resolve_left fun u => z u.1
      replace a : k₀ = k'.val := a.symm
      have b : w₀ = w'.val := (signers_card z a3).symm.trans e2.symm
      simp [MoulinMajorityFull.asked, Asked.parts, batchParts, kindNo, kindOf, ht, z, hp.committee, hp.called, ekh, nsv, le_one, xr, xT, ← ek]
      rw [a, b]; exact ⟨(ofNat_byte _).symm, (ofNat_byte _).symm, (ofNat_byte _).symm⟩
  rw [parts'] at ey hlg
  simp only [coordinator.Coordinator.of, plain, Course.new, Flag.new, bind_tc_ok]
  refine spec_bind (new_spec (ρ := coordinatorRels X.toTables) crewed _ (.Batch _ ro p.key _) (job := .batch { l := { bareLink t 0 i with parts := _ }, key := key, nu := nu, dr := dr })
    rfl ⟨S, ⟨K, k₀, w₀⟩, i, by rw [parts'], ok'.least, rfl, ek, nsv, ero ▸ laid, xr ▸ xT ▸ hp.key, by simp [Array.make]; exact (bytes_arr 64#usize _).trans (ofFn_fix _ _ hnu),
      by simp [Array.make]; exact (bytes_arr 64#usize _).trans (ofFn_fix _ _ hdr), c32⟩ _ (.some hlg) (by simp)) fun B hB => ?_
  exact (spec_ok _).2 ⟨B, y, rfl, ey, by have := hB.2 _ t crewed (.inl rfl); rwa [← hB.1] at this⟩
end Refine.MoulinMajorityFull.Coordinator
