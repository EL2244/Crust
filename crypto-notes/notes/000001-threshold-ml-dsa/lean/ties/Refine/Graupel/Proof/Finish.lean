import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Pick
import Refine.Graupel.Proof.Calls
import Refine.Graupel.Proof.OpenCoin
/-! # The last reply of preprocessing -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

theorem step_bodies (hs : s.secrets = C.p) {rid t kept} (h : s.run r = .bound rid)
    (hb : s.batch rid = some (.committed t kept)) (x : Bodies) : C.step s r (.bodies x) =
      if ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 C.p.id = some v.2
      then (.done, (s.put r .idle).store rid (.ready t (C.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)))
      else (.dropped, (s.put r .idle).store rid .dropped) := by
  obtain ⟨p, run, batch⟩ := s
  cases hs
  dsimp only at h hb
  simp only [Setting.step, _root_.Graupel.step, h, hb]
  split
  · simp only [value_map, value_hash]
  · rfl

/-- On shaped bodies, the model's test is that each kept attempt lists the party's own commitment. -/
theorem bodies_test {t : Task} {kept : ByAttempt (Kept C.E × Digest)} {x : Bodies} (hs : Shaped t x) (hk : On t.Has kept) :
    (∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 C.p.id = some v.2) ↔
      ∀ a, (x a).2 C.p.id = (kept a).map (·.2) := by
  constructor
  · intro h a
    rcases e : kept a with _ | v
    · have : ¬ t.Has a := fun ha => by simpa [e] using (hk a).2 ha
      have := (h a).1 C.p.id; simp only [Option.map_none]
      rcases e' : (x a).2 C.p.id with _ | w
      · rfl
      · exact absurd (this.1 (by simp [e'])).2 ‹_›
    · simpa [e] using (h a).2
  · intro h a
    refine ⟨(hs a).1, ?_⟩
    rcases e : kept a with _ | v
    · exact (hs a).2 fun ha => by simpa [e] using (hk a).2 ha
    · simpa [e] using h a

theorem finish_loop_spec (sg : party.Signer) (reply : Slice U8) (n : Usize) (t : Task) (bodies : Bodies)
    (h : C.HoldsTask sg.task t) (hs : Shaped t bodies) (hr : bytes reply.val = bodiesBytes t bodies)
    (hn : n.val = 7 * (t.extra + 1)) :
    party.NoncesCommitted.finish_loop ⟨0#usize, n⟩ sg reply (alloc.vec.Vec.with_capacity session.Prepared n) true ⦃ y =>
      y.1 = sg ∧ y.2.2 = true ∧ y.2.1.val.length = n.val ∧
      ∀ a : Attempt, t.Has a → ∃ p ∈ y.2.1.val[a.val]?, HoldsPrepared p bodies a ⦄ := by
  have h56 : n.val ≤ 56 := by have := t.extra.2; omega
  unfold party.NoncesCommitted.finish_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec session.Prepared × Bool) => x.2 = true ∧ x.1.val.length = i ∧
    ∀ j < i, ∃ p ∈ x.1.val[j]?, HoldsPrepared p bodies (.ofNat 56 j)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨pub, rd⟩ hi hnx ⟨hrd, hlen, hall⟩
    dsimp only at hrd hlen hall
    simp only [party.NoncesCommitted.finish_loop.body, hnx, bind_tc_ok]
    have ha : t.Has (.ofNat 56 i.val) := by
      show (Fin.ofNat 56 i.val).val < 7 * (t.extra + 1); simp only [Fin.val_ofNat]; omega
    step with prepared_read_spec C sg.task reply i t bodies (.ofNat 56 i.val) h hs hr ha
      (by simp only [Fin.val_ofNat]; omega) as ⟨out, p, hq, hp⟩
    subst hrd hq
    simp only [if_true, core.result.Result.is_ok, bind_tc_ok]
    step*
    refine ⟨(public1, true), rfl, rfl, by simp [public1_post, hlen], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨q, hq, hq'⟩ := hall j hj
      exact ⟨q, by rw [public1_post, List.getElem?_append_left (by omega)]; exact hq, hq'⟩
    · exact ⟨out, by simp [public1_post, hlen], hp⟩
  · rintro it it' ⟨pub, rd⟩ hnx ⟨hrd, hlen, hall⟩
    simp only [party.NoncesCommitted.finish_loop.body, hnx, bind_tc_ok]
    refine ⟨_, rfl, rfl, hrd, hlen, fun a ha => ?_⟩
    obtain ⟨q, hq, hq'⟩ := hall a.val (by simp only [Task.Has] at ha; omega)
    refine ⟨q, hq, ?_⟩
    have : (Fin.ofNat 56 a.val : Attempt) = a := Fin.ext (by simp)
    rwa [this] at hq'

theorem finish_loop_malformed (sg : party.Signer) (reply : Slice U8) (n : Usize) (t : Task) (h : C.HoldsTask sg.task t)
    (hr : reply.length ≠ 7 * (t.extra + 1) * (64 * #t.signers + 2688)) (hn : 0 < n.val) :
    party.NoncesCommitted.finish_loop ⟨0#usize, n⟩ sg reply (alloc.vec.Vec.with_capacity session.Prepared n) true ⦃ y =>
      y.2.2 = false ⦄ := by
  unfold party.NoncesCommitted.finish_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec session.Prepared × Bool) => 0 < i → x.2 = false) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨pub, rd⟩ hi hnx -
    simp only [party.NoncesCommitted.finish_loop.body, hnx, bind_tc_ok]
    step with prepared_read_malformed C sg.task reply i t h hr as ⟨out, hout⟩
    subst hout
    cases rd <;> simp [core.result.Result.is_ok]
  · rintro it it' ⟨pub, rd⟩ hnx hI
    simp only [party.NoncesCommitted.finish_loop.body, hnx, bind_tc_ok]
    exact ⟨_, rfl, hI hn⟩

/-- The party's own entries in the reply: its commitment at each attempt of the batch. -/
theorem own_piece {t : Task} {bodies : Bodies} {kept : ByAttempt (Kept C.E × Digest)} (x cm : List U8)
    (hsh : Shaped t bodies) (hx : bytes x = bodiesBytes t bodies) (hin : C.p.id ∈ t.signers) (hk : On t.Has kept)
    (hcm : bytes cm = row ((entries kept).map (·.2))) :
    (((x.take (64 * (7 * (t.extra + 1)) * #t.signers)).drop (64 * (7 * (t.extra + 1)) * place t.signers C.p.id)).take
      (64 * (7 * (t.extra + 1))) = cm ↔ ∀ a, (bodies a).2 C.p.id = (kept a).map (·.2)) := by
  have hI : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ ({a | t.Has a} : Finset Attempt)) (bodies a).2 := fun a j => by
    simpa using (hsh a).1 j
  have hcard := card_has t
  have hbp := byParty_party hI hin
  rw [hcard] at hbp
  have hpre : bytes (x.take (64 * (7 * (t.extra + 1)) * #t.signers)) = byParty fun a => (bodies a).2 := by
    rw [bytes_take, hx, bodiesBytes, List.take_append_of_le_length (by rw [byParty_length hI, hcard])]
    rw [List.take_of_length_le (by rw [byParty_length hI, hcard])]
  rw [← bytes_inj, bytes_take, bytes_drop, hpre, hbp, hcm, ← entries_map]
  have h1 : On t.Has (fun a => (bodies a).2 C.p.id) := fun a => by simpa [hin] using (hsh a).1 C.p.id
  have h2 : On t.Has (fun a => (kept a).map (·.2)) := fun a => by simpa using hk a
  constructor
  · intro e
    have h1' : On (· ∈ ({a | t.Has a} : Finset Attempt)) (fun a => (bodies a).2 C.p.id) := fun a => by simpa using h1 a
    have h2' : On (· ∈ ({a | t.Has a} : Finset Attempt)) (fun a => (kept a).map (·.2)) := fun a => by simpa using h2 a
    exact congrFun (entries_inj h1' h2' (row_inj (by norm_num) e))
  · intro e; rw [show (fun a => (bodies a).2 C.p.id) = fun a => (kept a).map (·.2) from funext e]

theorem finishes' (hs : s.secrets = C.p) : C.Finishes s r := by
  intro st x t kept hrun hb hst
  rw [hb] at hst
  obtain ⟨string, hsg, hk, hown, hkeep, hcm⟩ := hst
  have hl := hsg.1.length
  refine ⟨fun bodies hsh hx => ?_, fun hx => ?_⟩
  · rw [step_bodies C s r hs hrun hb bodies]
    have e := bodies_test C hsh hk
    unfold party.NoncesCommitted.finish
    step with finish_loop_spec C st.signer x (alloc.vec.Vec.len st.own) t bodies hsg.1 hsh hx (by simp [hown]) as
      ⟨sg, pub, rd, hy1, hy2, hylen, hpub⟩
    subst hy1 hy2
    simp only [if_true]
    have hxlen : x.val.length = 7 * (t.extra + 1) * (64 * #t.signers + 2688) := by
      rw [← bytes_length, hx, bodiesBytes_length hsh]
    have hnA : (alloc.vec.Vec.len st.own).val = 7 * (t.extra + 1) := by simp [hown]
    have hcs := card_le t.signers
    have hex := t.extra.2
    have hbig := usize_big
    have hprod : 64 * (7 * (t.extra + 1)) * #t.signers ≤ 64 * 56 * 128 := Nat.mul_le_mul (by omega) hcs
    step as ⟨i3, hi3⟩
    · simp only [commit.COMMITMENT, hnA]; scalar_tac
    step as ⟨listed, hlisted⟩
    · simp only [hi3, commit.COMMITMENT, hnA, alloc.vec.Vec.len_val, hl]; scalar_tac
    have hlv : listed.val = 64 * (7 * (t.extra + 1)) * #t.signers := by
      simp only [hlisted, hi3, commit.COMMITMENT, hnA, alloc.vec.Vec.len_val, hl]; scalar_tac
    step as ⟨s1, hs1, hs1len⟩
    have hs1v : s1.val = x.val.take (64 * (7 * (t.extra + 1)) * #t.signers) := by rw [hs1, hlv]; simp [List.slice]
    have hcl := check_list_own C st.signer s1 (alloc.vec.Vec.deref st.commitments) t string (64 * (7 * (t.extra + 1)))
      hsg (by
        have hk' : On (· ∈ ({a | t.Has a} : Finset Attempt)) kept := fun a => by simpa using hk a
        rw [Slice.length, Rust.deref_val, ← bytes_length, hcm, row_length, List.length_map, entries_length hk',
          card_has]) (by omega)
    step with hcl as ⟨rc, hrc⟩
    have hs1l : s1.length = 64 * (7 * (t.extra + 1)) * #t.signers := by
      rw [hs1len, hlv]
    have key := own_piece C x.val (alloc.vec.Vec.deref st.commitments).val hsh hx hsg.2.1 hk (by rw [Rust.deref_val]; exact hcm)
    rw [← hs1v] at key
    simp only [hs1l, ne_eq, not_true_eq_false, if_false] at hrc
    by_cases hc : ∀ a, (bodies a).2 C.p.id = (kept a).map (·.2)
    · simp only [if_pos (e.2 hc), key.2 hc, if_true] at hrc ⊢
      subst hrc
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with offsets_new_spec C st.signer.key hsg.2.2.2.2.1 as ⟨off, hoff⟩
      step with hash_view_bodies_spec C st.batch (alloc.vec.Vec.deref st.signer.task.signers) x t bodies
        hsg.1.nonempty hsh (by rw [Rust.deref_val]; exact hsg.1.2.1) hx as ⟨view, hview⟩
      step*
      simp only [State.store, State.put, Function.update_self, Setting.Ready]
      have left : ¬ ∀ a, (kept a).map (·.1) = none := fun h => by
        have := (hk 0).2 (by simp only [Task.Has, Fin.val_zero]; omega)
        simp [Option.map_eq_none_iff.1 (h 0)] at this
      refine ⟨string, _, ?_, fun a ha h _ => by simpa [Option.map_eq_none_iff.1 h] using (hk a).2 ha, (if_neg left).symm⟩
      refine ⟨hsg, hoff, hview, hsh, hown, ?_, fun a v hv => ?_, by rw [hylen, hnA], fun a ha => ?_⟩
      · rw [used_post, hnA]
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < 7 * (t.extra + 1) := by simpa using h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Option.isNone_map]
        have := (hk (Fin.ofNat 56 j)).2 (by simp only [Task.Has, Fin.val_ofNat]; omega)
        rw [← Option.not_isSome, this]; rfl
      · obtain ⟨w, hw, rfl⟩ := Option.mem_map.1 hv
        exact ⟨(hk a).1 (by simp [Option.mem_def.1 hw]), hkeep a w hw⟩
      · obtain ⟨p, hp, hp1, hp2, hp3⟩ := hpub a ha
        exact ⟨p, hp, hp1, hp2, hp3⟩
    · simp only [if_neg (mt e.1 hc), (not_congr key).2 hc, if_false] at hrc ⊢
      subst hrc
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · unfold party.NoncesCommitted.finish
    step with finish_loop_malformed C st.signer x (alloc.vec.Vec.len st.own) t hsg.1 hx (by simp [hown]) as
      ⟨sg, pub, rd, hrd⟩
    subst hrd
    simp
end Refine.Graupel
