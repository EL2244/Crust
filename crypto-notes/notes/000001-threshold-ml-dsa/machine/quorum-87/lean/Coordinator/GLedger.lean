import Coordinator.GPost
import Coordinator.LFollowB
/-! The record of the coordinator on the records of the replies. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

/-- The plan on which place j reads reply n, and what the record keeps of it. -/
theorem bk_plan (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 20) (r : Read o x n) (a : Hears x.c.R n j) : ∃ p : Plan, Hon.Small p ∧ p.Fits (x.got o n j) ∧
    (p.roots = false ∧ (x.c.bare n).roots = false) ∧ p.rc = (if n - 1 < 18 then x.c.R.places else x.c.R.S).length ∧ let q := x.c.bare n
    (q.sum = p.sum ∧ q.word = p.word ∧ q.rc = p.rc ∧ q.gS = 0 ∧ q.gW = (0, 0) ∧ q.key = 0) ∧
    ∀ i, q.ent i = p.ent i ∧ q.plain i = (0, 0) ∧ q.kept i = (0, 0) ∧ q.sym i = (0, 0) ∧ ¬ q.tag i := by
  have pk := g.par.2.2.1
  have nr : ∀ i n rc, (runPlan x.c.R i n rc).roots = false := fun _ _ _ => decide_eq_false fun z => z.2.2 pk
  unfold Lot.bare
  by_cases l : n ≤ 18
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [if_pos l, if_pos (by omega)]
    exact ⟨_, small_run g.ok .., run_fits g (by omega) r a, ⟨nr .., nr (x.c.R.S.headD 0) _ 0⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, if_neg fun z => z.2.1 pk, if_neg fun z => z.2.1 pk, rfl, id⟩⟩
  have s := (g.speaks _ j).1 a.1
  rw [if_pos (by omega)] at s
  rw [if_neg l, if_neg (show ¬ n - 1 < 18 by omega)]
  rcases (show n = 19 ∨ n = 20 by omega) with rfl | rfl
  · exact ⟨_, (spread_fits g r s).1, (spread_fits g r s).2, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨ite_self _, rfl, rfl, rfl, id⟩⟩
  · have f := echo_fits g r s (P := (x.C.start o x.c.U j).2) ⟨g.hd, g.start (speaks_places a.1)⟩
    exact ⟨_, f.1, f.2, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i => ⟨congrArg (on · _ i) (ps_at g g.hd).1.symm, rfl, rfl, rfl, id⟩⟩
theorem bk_first (g : Ctx o x) (j : Place) : ∃ D, note o x.c {} ((x.run o 1).2.2.2 j) = some D ∧ D.ns = (x.ledger o n).ns ∧ D.rid = (x.rs o 2).rid ∧
    D.ths 2 = (x.rs o 2).th := by
  have kp : ∀ j, keyPlaces x.c.R j = [] := fun j => by unfold keyPlaces; rw [g.par.2.1]
  have rl : (x.run o 1).2.2 = coordinatorFirst o x.c.U x.c.hd x.C.name (x.msg o 1) := rfl
  simp only [coordinatorFirst, show x.c.U.par x.c.hd = x.c.R from rfl, kp, List.map_nil, List.flatten_nil, List.append_nil, g.name] at rl
  rw [show x.rs o 2 = _ from congrArg (·.1) rl, rl, Mixed.ledger]
  dsimp only
  generalize hn : x.c.R.places.map (fun i => yAt (x.msg o 1 i) 0) = ns
  generalize hr : x.c.R.places.map (fun _ => (o.ro (.key [] (.rcpt (.cts []) []))).y) = rc
  have l1 : ns.length = x.c.R.places.length := hn ▸ List.length_map _
  have l2 : rc.length = x.c.R.places.length := hr ▸ List.length_map _
  have e1 : (tab x.c.R.places.length fun k => yAt (flatY ns ++ flatY rc) (64 * k)) = ns := by
    conv => rhs; rw [← Hon.tab_getD ns (fun _ => 0), l1]
    refine List.map_congr_left fun k hk => ?_
    simpa using yAt_flat ns [] (flatY rc) (k := k) (by rw [l1]; exact List.mem_range.1 hk)
  have e2 : (tab x.c.R.places.length fun k => yAt (flatY ns ++ flatY rc) (64 * x.c.R.places.length + 64 * k)) = rc := by
    conv => rhs; rw [← Hon.tab_getD rc (fun _ => 0), l2]
    refine List.map_congr_left fun k hk => ?_
    have := yAt_flat rc (flatY ns) [] (k := k) (by rw [l2]; exact List.mem_range.1 hk)
    rwa [List.append_nil, len_flatY, l1] at this
  unfold L.note
  dsimp only
  rw [if_pos rfl, if_neg (by rw [List.length_append, len_flatY, len_flatY]; omega), e1, e2]
  exact ⟨_, rfl, rfl, rfl, upd_at (fun _ _ => 0 : Nat → Y) 2 _⟩
theorem bk_fit (g : Ctx o x) (e : x.Test o 20) (a : j ∈ x.c.R.S) : FitAll ptQ x.c.R.f x.c.R.S (fun i => ((x.got o 20 j).1.x.com.ents i).q) 0 x.c.lens.2 := by
  obtain ⟨q, -⟩ := post_parts g (.inr rfl) a
  have e : ∀ j ∈ x.c.R.S, (x.text o 20 j).m.ent = syms x.c.R.f (valV x.c.R.S (fun j => (x.text o 19 j).m.ent) (3840, 65536)) j := by
    unfold Mixed.Test at e; exact (if_pos rfl).mp ((if_neg (by decide)).mp e)
  obtain ⟨w, fw, -⟩ := syms_fit (G := x.c.R.S) (f := x.c.R.f) (valV x.c.R.S (fun j => (x.text o 19 j).m.ent) (3840, 65536))
  exact (fitVec_open (grp_S g.ok) (fitVec_congr (e' := (x.got o 20 j).1.x.com.ents) fw fun i m => by rw [q]; exact (if_pos ⟨rfl, m⟩).trans (e i m)) x.c.lens).1.2
theorem bk_walk (g : Ctx o x) (h : n ≤ 21) (rd : ∀ m, 2 ≤ m → m < n → Read o x m ∧ x.Test o m) {xs : List Bytes}
    (k : ∀ (m : Nat) r, xs[m]? = some r → ∃ j, Hears x.c.R (m + 1) j ∧ Noted x.c m ((x.run o (m + 1)).2.2.2 j) r) (l : xs.length + 1 = n) :
    ∀ m, m + 2 ≤ n → ∃ D, ledgerAt o x.c (xs.take (m + 1)) = some D ∧ D.round = m + 2 ∧ D.ns = (x.ledger o n).ns ∧ D.rid = (x.rs o 2).rid ∧
      (∀ u, 2 ≤ u → u ≤ m + 2 → D.ths u = (x.rs o u).th) ∧ (m + 2 = 21 → D.ok = true) := by
  intro m
  induction m with
  | zero =>
    intro u
    obtain ⟨j, -, e⟩ := k 0 _ (List.getElem?_eq_getElem (by omega))
    obtain ⟨D, a, b, c, d⟩ := bk_first (n := n) g j
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), show xs[0] = _ from (if_pos rfl).mp e]
    exact ⟨D, a, (note_frame a).1, b, c, fun u v w => by obtain rfl : u = 2 := by omega
                                                         exact d, nofun⟩
  | succ m ih =>
    intro u
    obtain ⟨D, a, b, c, d, e, -⟩ := ih (by omega)
    obtain ⟨j, he, nt⟩ := k (m + 1) _ (List.getElem?_eq_getElem (by omega))
    obtain ⟨v, w, rc, c1, c2, c3, c4⟩ := (if_neg (Nat.succ_ne_zero m)).mp nt
    obtain ⟨r, t⟩ := rd (m + 2) (by omega) (by omega)
    obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := bk_plan g ⟨by omega, by omega⟩ r he
    obtain ⟨D', n1, n2, -, n3⟩ := fo_note (o := o) (c := x.c) (B := D) (g := x.got o (m + 2) j) ⟨by omega, by omega⟩ (by
      rw [b]; exact fo_read p1 (by rw [g.reply (by omega) p3.1]; exact read_wire p1 p2) c1 c2 c3 (p4 ▸ c4) p3 p5 p6)
    obtain ⟨f1, -, f2, f3⟩ := note_frame n1
    rw [b] at n2 n3 f1 f2 f3
    refine ⟨D', by rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ledgerAt, List.foldl_append, ← ledgerAt, a]; exact n1, f1,
      (f3 (by omega)).2.trans c, (f3 (by omega)).1.trans d, fun u y z => ?_, fun z => ?_⟩
    · by_cases q : u = m + 2 + 1
      · rw [q, n2, e _ (by omega) (Nat.le_refl _)]; exact (g.bound (by omega) he.1 0).1
      · rw [f2 u q, e u y (by omega)]
    · obtain rfl : m = 18 := by omega
      exact (n3 rfl (bk_fit g t ((g.speaks 20 j).1 he.1))).1
theorem booked (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 21) (rd : ∀ m, 2 ≤ m → m < n → Read o x m ∧ x.Test o m) : x.Booked o n := by
  obtain ⟨j, a⟩ : ∃ j, j ∈ x.c.R.S := List.exists_mem_of_length_pos (by have := g.ok.S_len; omega)
  refine ⟨fun m l => ?_, fun xs l k => ?_⟩
  · have he : Hears x.c.R (m + 1) j := by
      rw [g.hears, g.speaks]; split
      · exact a
      · exact List.mem_append_left _ a
    by_cases z : m = 0
    · exact ⟨j, _, he, (if_pos z).mpr rfl⟩
    obtain ⟨p, p1, p2, p3, p4, -⟩ := bk_plan g ⟨by omega, by omega⟩ (rd (m + 1) (by omega) l).1 he
    have ok := (fits_ok p1 p2).1
    refine ⟨j, _, he, (if_neg z).mpr ⟨_, encR (x.got o (m + 1) j).1.x.prv (x.got o (m + 1) j).1.tags ++ (x.got o (m + 1) j).2.1, flatY (x.got o (m + 1) j).2.2,
      ⟨ok.1, ok.2.1, ok.2.2, by rw [p2.2.2.2.1]; decide⟩, ?_, rfl, ?_⟩⟩
    · rw [g.reply (by omega) p3.1, Plan.wire, p3.1, if_neg Bool.false_ne_true, List.append_assoc (encC _)]
    · rw [len_flatY, p2.2.2.2.2.2.2.2.2, p4]; rfl
  obtain ⟨D, b, c, d, e, f, u⟩ := bk_walk g h.2 rd k l (n - 2) (by omega)
  rw [show n - 2 + 2 = n by omega] at c f u
  rw [List.take_of_length_le (by omega)] at b
  have f : ∀ m, 2 ≤ m → m ≤ n → D.ths m = (x.ledger o n).ths m := f
  have e : D.rid = (x.ledger o n).rid := e
  have c : D.round = (x.ledger o n).round := c
  have r : (x.ledger o n).round = n := rfl
  generalize x.ledger o n = B at *
  have nc : x.c.nonce D = x.c.nonce B := by unfold Lot.nonce; rw [d]
  have bd : ∀ m, 2 ≤ m → m < n → ∀ i, Bound o x.c D i m = Bound o x.c B i m := fun m v w i => by
    unfold Bound; rw [f m v (by omega), f (m + 1) (by omega) w]
  refine ⟨D, b, u, e, f, by unfold Unformed; dsimp only; rw [c, nc, f B.round (by omega) (by omega)], by unfold tell bindsOf; rw [c, nc, e], ?_, ?_, fun Z v => ⟨?_, fun w => ?_⟩⟩
  · funext i y s z t
    unfold Unloaded
    rw [c]
    exact propext (and_congr_right fun q => by rw [f 20 (by omega) (by omega), bd 19 (by omega) (by omega)])
  · funext t s y z
    unfold listed19
    rw [c]
    by_cases q : B.round = 19
    · rw [f 19 (by omega) (by omega)]
    · exact (if_pos fun z => q z.1).trans (if_pos fun z => q z.1).symm
  · unfold Rerun.sealedBy Rerun.text Rerun.view
    rw [f _ (by omega) v, e]
  · unfold Rerun.step
    rw [bd _ (by omega) w, e]
end Threshold.Moulin.Out.G
