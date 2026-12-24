import Gyre.Async.Quantum.Proof.Hashed.DoomGround
import Gyre.Async.Quantum.Proof.Hashed.DoomSyn
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Dealing Gyre.Async.Luck.Deal Classical
namespace Hold
section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c : Ctx K A P} {σ : State P A} {s : Sid P A} {O : Opn P A} [Keep.Inj O] {b i : ℕ} {X : Stmts P A} {H : Header P A}
theorem positions_sub {l} (h : l ∈ positionsU c s X i H) : l ∈ s.members := by
  have := List.mem_of_mem_take h
  split_ifs at this
  · exact List.mem_of_mem_erase this
  · exact (List.mem_filter.1 this).1
theorem positions_nodup : (positionsU c s X i H).Nodup := by
  refine List.Nodup.sublist (List.take_sublist ..) ?_
  split_ifs
  · exact members_nodup.erase i
  · exact members_nodup.filter _
theorem positions_len (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members)
    (hc : countedAt .none s b X i = some H) : (positionsU c s X i H).length = s.f + 1 := by
  have hs := sized hr
  rw [positionsU, List.length_take, min_eq_left]
  split_ifs
  · rw [List.length_erase_of_mem hi]
    change s.f + 1 ≤ s.m - 1
    omega
  · obtain ⟨a, hnd, hat, ha⟩ := counts_spec hm (countedAt_spec hc).2
    refine (honest_of_quorum hr hnd (fun j hj => members_positions (ha j hj).1) hat).trans_le
      (List.subperm_of_subset (hnd.filter _) fun j hj => ?_).length_le
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    obtain ⟨hm, z, hz, rfl, say, hon, rfl, hsay⟩ := ha j h1
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.or_eq_true, Stmt.goodOn, Stmt.doneOn]
    exact ⟨h2, z, hz, rfl, by simpa [hon] using hsay⟩
theorem positions_pass (hG : c.Good) (h : Dealing.Inv c σ) (hd : DealOk c σ s b (O.sts X)) (hr : c.committeeOk s.committee = true)
    (hi : i ∈ s.members) (hc : countedAt .none s b (O.sts X) i = some (O.hd H)) {l} (hl : l ∈ positionsU c s X i H) :
    ∃ key item, c.pass s i (O.hd H) l key item = true := by
  have hi1 := (members_bounds hi).1
  have hl := List.mem_of_mem_take hl
  split_ifs at hl with hon
  · obtain ⟨⟨keys, sh, hH⟩, -⟩ := dealt_honest h (counted_dealt h hd hr hi1 hc hon)
    exact ⟨_, _, honest_pass hG hH (List.mem_of_mem_erase hl) (members_nodup.mem_erase_iff.1 hl).1⟩
  · simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hl
    obtain ⟨-, hh, z, hz, rfl, hsay⟩ := hl
    rw [← Keep.goodOn_stmt (O := O), ← Keep.doneOn_stmt (O := O)] at hsay
    obtain ⟨hsid, y, hy, hyp, hinv⟩ := honest_stmt h (hd.2.1 (z.1, O.stmt z.2) (List.mem_map_of_mem hz)) hh
    simp only [Bool.or_eq_true, Stmt.goodOn, Stmt.doneOn, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsay
    obtain ⟨say, hon', e, hgd⟩ : ∃ say, (O.stmt z.2).on i = some say ∧ say.hd = O.hd H ∧ (say.good = true ∨ say.done = true) :=
      hsay.elim (fun ⟨y, a, b, k⟩ => ⟨y, a, b, .inl k⟩) fun ⟨y, a, b, k⟩ => ⟨y, a, b, .inr k⟩
    obtain ⟨key, item, hg⟩ := (hinv i say hi1 hon').2 hgd
    rw [hsid, e] at hg
    obtain ⟨-, j', sh, hj', hor⟩ := h.facts y hy _ hg
    obtain e' : z.1 = j' := party_inj (committeeOk_spec hr).1 hyp (h.facts y hy _ hj').1
    rcases hor with ⟨k, -⟩ | hp
    · exact absurd (k ▸ e' ▸ hh) hon
    · exact ⟨key, item, e' ▸ hp⟩
theorem lookup_counted {d : ℕ × Header P A} (hd : d ∈ counted .none s b X) : (counted .none s b X).lookup d.1 = some d.2 := by
  have key : ∀ D : List (ℕ × Header P A), (∀ z ∈ D, z.1 = d.1 → z.2 = d.2) → d ∈ D → D.lookup d.1 = some d.2 := by
    intro D
    induction D with
    | nil => exact fun _ h => nomatch h
    | cons z D ih =>
      intro h1 h2
      simp only [List.lookup]
      cases e : d.1 == z.1
      · refine ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) ((List.mem_cons.1 h2).resolve_left ?_)
        rintro rfl
        simp at e
      · exact congrArg some (h1 z List.mem_cons_self (beq_iff_eq.1 e).symm)
  exact key _ (fun z hz e => Option.some.inj ((e ▸ (counted_mem hz).2).symm.trans (counted_mem hd).2)) hd
theorem prev_eq (h : Dealing.Inv c σ) (one : σ.OneDecision) {Ds : List (Stmts P A)} (hb : b < Ds.length)
    (hh : ∀ n Y, Ds[n]? = some Y → σ.Had (.held (.deal s (n + 1) Y))) (hd : DealOk c σ s (b + 1) X)
    (hr : c.committeeOk s.committee = true) (hi : 1 ≤ i) (hc : countedAt .none s (b + 1) X i = some H) :
    H.prev = (c.shapes .none s Ds).take b := by
  obtain ⟨js, -, hlt, hjs⟩ := counted_goods h hd hr hi hc
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (by omega : 0 < js.length)
  obtain ⟨z, hz, -, -, key, item, hg⟩ := hjs j hj
  obtain ⟨ds, h1, h2⟩ := (h.facts z hz _ hg).1
  have len : ds.length = b := by
    have := (countedAt_spec hc).1
    rw [Header.b, h2, shapes_length] at this
    omega
  rw [h2, ← Syn.shapes_take]
  congr 1
  refine List.ext_getElem (by rw [List.length_take]; omega) fun n k1 k2 => ?_
  have := one _ _ ⟨z, hz, h1 n _ (List.getElem?_eq_getElem k1)⟩ (hh n _ (List.getElem?_eq_getElem (by omega))) rfl
  rw [List.getElem_take]
  exact (Entry.deal.inj this).2.2
theorem key_neg (m : Mv K A P) (l) (k : List A) : m.key s b i l (m.neg.key s b i l k) = k := by
  have e : m.neg.neg = m := by cases m; simp [Mv.neg]
  have := m.neg.neg_key s b i l k
  rwa [e] at this
end General
end Hold
open Gyre.Async.Hashed.Doom.Hold
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem held (lifting : Lifting L) (grounded : Grounded L) : Held L := by
  intro S h fine B O s Ds w h3 hh hj
  obtain ⟨I, kin, inj, -, tag, -⟩ := grounded S h
  have : Keep.Inj O := ⟨inj, fun s st j k => (Opening.openVec_invol (Ground.tabled S) s st j k).injective, Function.injective_id⟩
  have hG : S.cN.Good := I.good
  have hR : S.cN.Reachable .none (S.N S.last) := I.run
  have inv := Dealing.inv_reach hG hR
  obtain ⟨hr, hm⟩ : S.cN.committeeOk s.committee = true ∧ s.t ≤ s.m := by
    obtain ⟨j, sh, x, hx, hj⟩ := hj
    exact ⟨(inv.facts x hx _ hj).2.1, (inv.facts x hx _ hj).2.2.2.2⟩
  have hs := sized hr
  have hn : s.n ≤ 128 := (moves_of_ok (p := S.q) rfl hr).1
  have one {b d} (hd : d ∈ counted .none s (b + 1) (Ds.getD b [])) : b < Ds.length ∧
      (S.N S.last).Had (.echoed (.deal s (b + 1) (O.sts (Ds.getD b [])))) ∧ DealOk S.cN (S.N S.last) s (b + 1) (O.sts (Ds.getD b [])) ∧
      countedAt .none s (b + 1) (O.sts (Ds.getD b [])) d.1 = some (O.hd d.2) := by
    have hb : b < Ds.length := by
      by_contra hb
      rw [List.getD_eq_default _ _ (by omega)] at hd
      simp [counted, countedAt] at hd
    obtain ⟨x, hx, hy⟩ := hh b (Ds.getD b []) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl)
    exact ⟨hb, ⟨x, hx, ((Basic.loc_reachF _ _ (Coupling.from_of_reach hR) x hx).1 _ hy).1⟩, (inv.facts x hx _ hy s _ _ rfl).1,
      by rw [Keep.countedAt_sts, (counted_mem hd).2]; rfl⟩
  have pass {b d} (hd : d ∈ counted .none s (b + 1) (Ds.getD b [])) {l} (hl : l ∈ positionsU B.c s (Ds.getD b []) d.1 d.2) :
      ∃ key item, S.cN.pass s d.1 (O.hd d.2) l key item = true :=
    positions_pass hG inv (one hd).2.2.1 hr (counted_mem hd).1 (one hd).2.2.2 hl
  refine ⟨⟨hn, by omega, h3, fun b d hd l hl => ⟨positions_sub hl, ?_⟩⟩, Syn.twin_of O kin hr hm tag (fun b i v => ?_) fun b d hd v hv x => ?_⟩
  · obtain ⟨key, item, hp⟩ := pass hd hl
    obtain ⟨-, -, hk, -, root⟩ := pass_spec hp
    let m := mv S.q S.t
    refine ⟨m.neg.key s (d.2.prev.length + 1) d.1 l key, item, List.map_injective_iff.2 (Mv.leaf_injective (m := m)) ?_⟩
    refine Eq.trans ?_ (Alg.mkRoot_key (rel (lifting S h).blind) d.1 d.2.prev d.2.N l ((Alg.key_length ..).trans hk) item).symm
    rw [key_neg (mv S.q S.t), ← Ground.leaf_eq h h.ok.dims]
    exact (Keep.rootOf_hd (O := O) rfl d.2 l).symm.trans root
  · unfold Base.pts
    dsimp only
    cases (counted .none s (b - 1 + 1) (Ds.getD (b - 1) [])).lookup i with
    | none => exact isPoly_const s.f 0
    | some Hd => exact (interp_isPoly _ _ _).mono (by rw [positionsU, List.length_take]; omega)
  · obtain ⟨hb, he, hdo, hc⟩ := one hd
    obtain ⟨hi, hc'⟩ := counted_mem hd
    have hS := counted_sound hG inv hdo hr (members_bounds hi).1 hc
      (fine s _ _ he (d.1, O.hd d.2) (by rw [Keep.counted_sts]; exact List.mem_map_of_mem hd))
    rw [← prev_eq inv (S.cN.always_oneDecision hG _ hR) (Ds := Ds.map O.sts) (by simpa using hb) (fun n Y e => by
      obtain ⟨X, e1, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ e)
      exact hh n X e1) hdo hr (members_bounds hi).1 hc] at hv
    have e : B.c.boundPt = S.cN.boundPt := by rw [kin]; rfl
    simp only [Base.pts, Nat.add_sub_cancel, lookup_counted hd, Option.map_some, Option.getD_some, family, e]
    rw [interp_congr _ (v' := fun l => S.cN.truePt s l d.1 (O.hd d.2) v) fun l hl => ?_]
    · exact (interp_of_isPoly S.cN.I Hold.positions_nodup (fun l hl => le_N hr (members_bounds (positions_sub hl)).2) (truePt_isPoly _ v)
        (by rw [positions_len (c := B.c) hr hm hi hc']; omega) x).symm
    · obtain ⟨key, item, hp⟩ := pass hd hl
      exact hS.1 l (passer_of_pass hG hr hm hp).1 v hv
end Gyre.Async.Hashed.Doom
