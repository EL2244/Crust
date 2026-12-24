import HostLayer.OwnFilesQuietLosses
import LedgerRules.StreamingNoSync
/-! LOST with the empty ask: a deposit is mined and credited (kernel); 3 E empty blocks follow; the note is swept from the chain, not from a pruned node. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {mde : Mode} {w : World c} {z B : c.Blk} {y : Acct × c.Note × Nat}
variable (mde w z B y) in
def Old (k : Nat) : Prop := fair mde w = true ∧ 2 ≤ w.t ∧ ∃ n t, w.nodes[t]? = some n ∧ t ∈ n.path ∧ n.exec.all (·.epoch == 0) = true ∧
  n.chain = replicate k z ++ [B] ∧ y ∈ held w n ∧ y.2.2 ≤ t
theorem run_snoc {ms m v} (r : run E (World.start c) ms = some w) (s : step E w m = some v) : run E (World.start c) (ms ++ [m]) = some v := by
  unfold run at r ⊢; simp [foldlM_append, r, s]
theorem old_step (mk : ∀ ch, c.mkBlk ch [] = z) (nil : c.txs z = []) (sv : win mde E w .survive = false) {k} (lt : k + 2 < 2 ^ 24) (h : Old mde w z B y k) :
    ∃ t v, step E w (.mine t []) = some v ∧ Old mde v z B y (k + 1) := by
  obtain ⟨fr, t2, n, t, hn, b, e, a, hy, yt⟩ := h
  have m : (n, t) ∈ w.nodes.zipIdx := mem_zipIdx_iff_getElem?.2 hn
  have tl : t < w.nodes.length := (List.getElem?_eq_some_iff.1 hn).1
  simp only [win, Game.classI, Game.ever, fr, Bool.false_eq_true, ite_false, Bool.or_true, Bool.true_and] at sv
  have := any_eq_false.1 sv _ m
  simp only [winAt, Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isNone_eq_false_iff] at this
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this.1
  obtain ⟨n', ks, tb, st, a', mx, hk, f, eu⟩ := tryMine_iff.1 hu
  cases hn.symm.trans a'
  obtain ⟨tb', ss, x⟩ := extend_iff.2 ⟨n, tb, st, hn, f, eu⟩
  refine ⟨t, _, step_mine hn mx hk, ?_⟩
  obtain ⟨S, nd, tt⟩ := addBlock_eq (E := E) (tip := t) (b := c.mkBlk n.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (held := (ks.flatMap fun k => (c.claims k.pack).2).filter w.log.contains) hk
  obtain ⟨_, _, _, _, _, ev⟩ := addBlock_ev (E := E) (w := w) (tip := t) (b := c.mkBlk n.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (hd := (ks.flatMap fun k => (c.claims k.pack).2).filter w.log.contains) (vs := [])
  rw [x] at nd
  generalize addBlock E w t _ _ _ _ true = v at S nd tt ev ⊢
  cases hk
  have ex : u.exec = n.exec := by rw [eu]; simp [child, linkOn, Link.exec, nil, mk]
  have pa : u.path = w.nodes.length :: n.path := by rw [eu]; rfl
  have ce : u.chain = replicate (k + 1) z ++ [B] := by rw [eu, replicate_succ, cons_append, ← a, ← mk n.chain]; rfl
  have ln : u.chain.length = k + 2 := by simp [ce]
  have so : ∀ z, seedsOn v z = seedsOn w z := fun z => by simp only [seedsOn, plansOf, World.planL, S.plans]
  have su : seedsOn w u = seedsOn w n := by simp only [seedsOn, ex]
  refine ⟨?_, by omega, u, w.nodes.length, by simp [nd], by simp [pa], ex ▸ e, ce, ?_, by omega⟩
  · simp only [fair, fair0, taped, ev, nd, so, all_cons, any_cons, all_append, Option.map_some, Option.toList_some, all_nil, su, Bool.and_eq_true, Bool.or_eq_true,
      Bool.false_or, Bool.true_and, Bool.and_true, decide_eq_true_eq] at fr ⊢
    exact ⟨⟨fr.1.1, fr.1.2.imp id fun z => ⟨z.1, z.2, all_eq_true.1 z.2 n (mem_of_getElem? hn)⟩⟩, fr.2, by omega⟩
  · simp only [held, after, mem_filter, S.credits, S.bad, ex, pa, Bool.and_eq_true, contains_cons, Bool.or_eq_true] at hy ⊢
    exact ⟨hy.1, ⟨hy.2.1.1, .inr hy.2.1.2⟩, hy.2.2⟩
/-- asks are empty and unanswered, and the pruned sweep fails -/
theorem empty_lost {G n t q} (i : Inv E w G) (fr : fair mde w = true) (hn : w.nodes[t]? = some n) (p : t ∈ n.path) (e : n.exec.all (·.epoch == 0) = true)
    (hy : y ∈ held w n) (yt : y.2.2 ≤ t) (ep : 0 < tagEpoch c n) (sw : sweep E w y.1 y.2.1 t 0 = true) (ak : ∀ a b d e f g h, c.ask a b d e f g h = some (q, c.disk0))
    (wn : c.want q = []) (dc : c.docAsk q = .nil) (sv : ∀ ch co, (c.serve ch q co).1 = []) (cn : ∀ {K}, can E K (.cons .nil (.ws [])) = true)
    (no : ∀ (v : World c) dk, w.t ≤ v.t → ¬ Sweeps E v n y.1 y.2.1 dk v.t (some [])) : win mde E w .sync = true ∧ win mde E w .syncList = true := by
  have s0 : ∀ τ, served E w n q τ = [] := fun _ => by simp [served, wn, sv, runSteps]
  have : ∀ md, (∀ x ∈ md, x ≤ 2) → synced E w md y.1 y.2.1 y.2.2 t n = false := fun md l => by
    refine any_eq_false.2 fun mo mm => Bool.eq_false_iff.1 (any_eq_false.2 fun x mx => ?_)
    dsimp only
    have z : x.epoch = 0 := beq_iff_eq.1 (all_eq_true.1 e x (mem_filter.1 mx).1)
    rw [z, if_neg (by omega)]
    intro u
    have u := all_eq_true.1 u t (mem_filter.2 ⟨p, decide_eq_true yt⟩)
    obtain ⟨v, s1, i1, S1⟩ := session_of (mode := mo) (lo := 0) (hi := tagEpoch c n) (birth := true) (d := 0) i hn (held_credited hy) (Nat.zero_le _) (ak ..)
      (by rw [dc, wn]; exact cn) (l mo mm) (by simp [wn]) (by rw [dc]; exact Nat.zero_le _) (by rw [s0]; exact Nat.zero_le _)
    rw [s0] at S1
    simp only [hn, Option.all_some, s1, beq_self_eq_true, ite_true, Option.bind_eq_bind, Option.bind_some, S1.disk, Bool.or_eq_true, decide_eq_true_eq] at u
    obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 (u.resolve_left (by omega))
    exact no v _ (S1.t ▸ Nat.le_add_right ..)
      ((sweep_iff i1 (S1.nodes ▸ hn) (i.credit _ (mem_filter.1 hy).1).1 (by rw [credited, S1.credits]; exact held_credited hy) (Nat.le_of_eq S1.count.symm)).1 (guard_some.1 u)).2
  constructor <;> refine Bool.and_eq_true_iff.2 ⟨fr, any_eq_true.2 ⟨(n, t), mem_zipIdx_iff_getElem?.2 hn, any_eq_true.2 ⟨y, hy, ?_⟩⟩⟩ <;> rw [sw, this _ (by decide)] <;> simp
end
namespace ChainCircuits.Late
open Safe
open Boxed (ord)
def desc : Term → List Term
  | t@(.h 8 (.cons _ (.cons x _))) => [t, x] | t@(.h _ (.cons x _)) => t :: desc x | t => [t]
def born {c : Core Term} : List (Move c) := Boxed.depositMoves ++ [.prove 0 0 0 0 0 [], .mine 0 [0], .credit (0, 1) (.out 0 0) 0 1]
def began (P : Par) (c : Core Term) (fb : c.Blk → Blk Term) (fn : c.Note → Note Term) : Bool := (run (Boxed.env Term.lt) (World.start c) born).any fun w =>
  fair .fresh w && fair .any w && 2 ≤ w.t && (w.nodes[1]?).any fun n => n.path.contains 1 && n.exec.all (·.epoch == 0) && n.chain.length == 1 &&
    n.chain.any fun B => (held w n).any fun y => y.2.2 ≤ 1 && hid P (desc ((fb B).leaves.getLastD .nil)) (fb B) y.1 (fn y.2.1)
variable {P : Par} {Hs : Hist} {mde : Mode}
def beganN (P : Par) (Hs : Hist) : Bool := began P { Fast.fastN P Hs true with ask := fun _ _ _ _ _ _ _ => @noAsk ⟨true⟩ _ } id id
theorem emptyQ [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (kp : Hs.kept ≤ 3) (lg : 3 * P.E + 2 < 2 ^ 24)
    (s : beganN P Hs = true) :
    ¬ QuietG (@nodeN ⟨true⟩ P Hs true none) mde .sync ∧ ¬ QuietG (@nodeN ⟨true⟩ P Hs true none) mde .syncList := by
  letI : Stream := ⟨true⟩
  obtain ⟨law, du, -, pl⟩ := h.law _ ord; have hP := h.ok
  unfold beganN at s; unfold Fast.fastN at s; rw [Fast.srt_eq, Fast.Rf_eq _ P Hs law] at s
  replace s : began P (nodeN P Hs true none Term symOps) id id = true := s
  simp only [began, Option.any_eq_true, Bool.and_eq_true, any_eq_true, decide_eq_true_eq, beq_iff_eq, contains_iff_mem] at s
  obtain ⟨w0, r0, ⟨⟨f1, f2⟩, t0⟩, n0, h0, ⟨⟨a1, a2⟩, a3⟩, B, mB, y, hy, y1, hd⟩ := s
  have ev : EnvOk _ (Boxed.env Term.lt) := envOk_sym ord
  have go : ∀ j, j ≤ 3 * P.E → ∃ ms w, any ms noisy = false ∧ run (Boxed.env Term.lt) (World.start (nodeN P Hs true none Term symOps)) ms = some w ∧ Old mde w [] B y j := fun j => by
    induction j with
    | zero => exact fun _ => ⟨_, w0, rfl, r0, by cases mde <;> assumption, t0, n0, 1, h0, a1, a2, by
        obtain ⟨_, e⟩ := length_eq_one_iff.1 a3; rw [e] at mB ⊢; cases mem_singleton.1 mB; rfl, hy, y1⟩
    | succ j ih =>
      intro l
      obtain ⟨ms, w, qt, r, a⟩ := ih (by omega)
      obtain ⟨t, v, s, a⟩ := old_step (Variants.QuietNodeProfiles.mk_nil (low := fun _ => 0)) rfl (QuietNodeDuties.games h mde .survive (by decide) nofun _ _ _ ms w ord r) (by omega) a
      exact ⟨ms ++ [.mine t []], v, q_app qt, run_snoc r s, a⟩
  obtain ⟨ms, w, qt, r, fr, t2, n, t, hn, p, e, ce, hy, yt⟩ := go _ (Nat.le_refl _)
  have i := run_inv r; have pe := P.E_pos; have := hP.lag
  have ln : n.chain.length = 3 * P.E + 1 := (congrArg length ce).trans ((length_append ..).trans (congrArg (· + 1) length_replicate))
  have ep : 0 < tagEpoch _ n := Nat.div_pos (show P.E ≤ n.chain.length - (P.lag + 1) by omega) pe
  have sw := Variants.swept (N := .plain law.toSound (by rw [h.live.vt]; rfl)) (Variants.lvN.prof none) law (du _) ev h.live.n h.live.win ⟨nc_sym _ _, ev.num, hP⟩ i fr
    (subset_append_left _ _) hn hy (subset_append_right _ _)
  have old : (recent _ n).length ≤ 3 * P.E := by
    refine Nat.le_trans (length_take_le ..) ?_
    show n.chain.length - ((n.chain.length - 1) / P.E + 1 - Hs.kept) * P.E ≤ _
    rw [ln, Nat.add_sub_cancel, Nat.mul_div_cancel _ pe]
    have := Nat.mul_le_mul_right P.E (show 1 ≤ 3 + 1 - Hs.kept by omega); omega
  have := empty_lost (q := ([] : List (Nat × Term))) i fr hn p e hy yt ep sw (fun _ _ _ _ _ _ _ => rfl) rfl (by exact congrArg (dl fun j : Nat => (.n j : Doc Term)) mergeSort_nil) (fun _ _ => rfl) rfl
    fun v dk l => no_sweep hP law.toSound pl (Variants.node_chain (Variants.lvN.prof none) i hn) ce old hd (by omega)
  exact ⟨fun k => Bool.eq_false_iff.1 (k _ _ _ ms w ord qt r) this.1, fun k => Bool.eq_false_iff.1 (k _ _ _ ms w ord qt r) this.2⟩
end ChainCircuits.Late
end LedgerRules
