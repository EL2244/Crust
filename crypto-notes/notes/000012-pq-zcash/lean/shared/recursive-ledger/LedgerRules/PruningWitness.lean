import LedgerRules.JoinedClauses
import LedgerRules.LiveStandard
/-! Pruning. The binary epoch trees under the default window; a block that is sent twice, at the standard dials; a slot that stores no set. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam PrunedWindows
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {K : Nat} {vs : List (View W)} {as : List (Anc W)}
/-- With the binary epoch trees, the pruned validator accepts exactly what the unpruned rule accepts. -/
theorem gap_accepts (hP : P.Ok) (law : ChainCircuits.Sound o P (hGap P false K)) {s} (h : Spec o P (hGap P false K) vs as s) {b ms} :
    (∃ s', apply o P (hGap P false K) s b ms = .ok s') ↔ Unpruned o P (hGap P false K) vs as b ms := by
  have i := PrunedWindows.run_inv o false hP h.run
  have key := fun (a : vs.length + 1 < 2 ^ P.dH ∧ (b.leaves ++ ms).length ≤ P.room ∧ (!P.one || b.all Pack.one) = true) k s' =>
    have f : ∀ g ∈ (b.view o P ms).pairs, P.fit false vs.length g := (fits_of hP h.anc a.1 a.2.1 k).2.2
    step_winOf o false hP (allFit_snoc false i.fit f) f (s' := s')
  constructor
  · rintro ⟨s', a⟩
    obtain ⟨a, k, hs, st, _⟩ := (h.apply_iff hP law).1 a
    exact ⟨a, k, ((key a k hs).1 (i.st ▸ st)).2⟩
  · rintro ⟨a, k, u⟩
    exact ⟨_, (h.apply_iff hP law).2 ⟨a, k, _, i.st ▸ (key a k _).2 ⟨rfl, u⟩, rfl⟩⟩
namespace Replay
/-- a bundle of one action that shows x and y, under the anchor of height 0 with the word w -/
def body (x y z w : W) : Body W × Nat × W :=
  ({ n := 1, As := [z], vbal := 0, branch := 1, till := 0, coin := 0, lane := z, memo := [], x := 0, pairs := [(x, y)], fee := 0, cmF := z }, 0, w)
/-- the clauses of the rule that do not read the sets -/
def Rest (o : Ops W) (P : Par) (Hs : Hist) (vs : List (View W)) (as : List (Anc W)) (b : Blk W) : Prop :=
  (vs.length + 1 < 2 ^ P.dH ∧ (b.leaves ++ []).length ≤ P.room ∧ (!P.one || b.all Pack.one) = true) ∧ ∀ y ∈ b.flatten, BodyOk o P Hs as vs.length y
theorem rest {x y z : W} {an} (n : [z, x, y].Nodup) (e : as[0]? = some an) (l : vs.length ≤ 8191) (a : 8191 ≤ Hs.exp 0)
    (p : P.dH = 32 ∧ P.room = 65536 ∧ P.maxN = 4095 ∧ P.C = 4 ∧ P.branch = 1) : Rest o P Hs vs as [[body x y z (an.word o P)]] := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := p
  refine ⟨⟨by rw [p1]; omega, by rw [p2]; simp [Blk.leaves, Body.leaves, body], by simp [Pack.one]⟩, forall_mem_singleton.2
    ⟨⟨by simp [body], by rw [p3]; simp [body], rfl, by simp [body, Par.cells, p4]⟩, n, .inl (by simp [body]), p5.symm, .inl rfl, Nat.zero_le _, ⟨an, e, rfl⟩, Nat.le_trans l a, rfl⟩⟩
theorem again {x y z w : W} {ms} : ¬ Unpruned o P Hs (Blk.view o P [[body x y z w]] ms :: vs) as [[body x y z w]] [] := fun u =>
  u.2.2.1 (0, x, y) (.head _) (0, x) (.head _) ((mem_setOf P false).2 ⟨(0, 0, x, y), .head _, by simp [ChainCircuits.pick]⟩)
def w (i : UInt64) : W4 := ⟨i, 0, 0, 0⟩
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4)
local notation "oK" => opsQuadK net chid pk Kp
/-- At the standard dials, with any number of reads and fewer than 64 signature checks. A block of one action, without witnesses, passes the native checks, and n empty blocks follow.
    Sent again, the block is refused. In the first two epochs it passes every clause that does not read the sets; after them the validator holds no word. -/
theorem refused (R r n) (l : n + 2 < 2 ^ 32) : let F := famQ net chid pk Kp 4 (dials4 R r); let H := (dial4 R r 0).h .stdFour
    ∃ b s, let ch := replicate n ([], []) ++ [(b, [])]; ChainS oK .stdFour H F.sch ch s ∧ (b.view oK .stdFour).pairs ≠ [] ∧
      (¬ ∃ s', applyS oK .stdFour H F.sch s (b, []) = .ok s') ∧
      (n + 1 < 2 * 4096 → Rest oK (F.at' (n + 1)) ((dial4 R r (n + 1)).h (F.at' (n + 1))) (viewsM oK .stdFour ch) (archS oK .stdFour H F.sch ch).ancs b) ∧
      (2 * 4096 ≤ n + 1 → words s.hs.1 = 0) := by
  intro F H
  have c0 : ChainS oK .stdFour H F.sch [] _ := .nil
  obtain ⟨an, e⟩ : ∃ an, (archS oK .stdFour H F.sch []).ancs[0]? = some an := ⟨_, rfl⟩
  let b : Blk W4 := [[body (w 1) (w 2) (w 3) (an.word oK .stdFour)]]
  have r0 := rest (o := oK) (P := F.at' 0) (Hs := (dial4 R r 0).h (F.at' 0)) (vs := []) (x := w 1) (y := w 2) (z := w 3) (by decide) e (by decide)
    (show 8191 ≤ (0 + 2) * 4096 - 1 - 0 by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s, a⟩ := ((chain_accepts net chid pk Kp 4 (dials4 R r) c0).1 (b, [])).2 ⟨r0.1, r0.2, fun _ _ _ _ => nofun, pairwise_singleton ..⟩
  have run : ∀ k ≤ n, ∃ s, ChainS oK .stdFour H F.sch (replicate k ([], []) ++ [(b, [])]) s := fun k m => by
    induction k with
    | zero => exact ⟨s, c0.cons a⟩
    | succ k ih =>
      obtain ⟨_, c⟩ := ih (by omega)
      obtain ⟨_, a⟩ := ((chain_accepts net chid pk Kp 4 (dials4 R r) c).1 ([], [])).2
        ⟨⟨show _ < 2 ^ 32 by simp [viewsM]; omega, Nat.zero_le _, Bool.or_true _⟩, nofun, nofun, .nil⟩
      exact ⟨_, c.cons a⟩
  obtain ⟨s, c⟩ := run n (Nat.le_refl _)
  obtain ⟨_, -, t, p⟩ := ChainS.suffix (l := replicate n ([], []) ++ [(b, [])]) (ch := []) (by rw [append_nil]; exact c)
  have e1 : (archS oK .stdFour H F.sch (replicate n ([], []) ++ [(b, [])])).ancs[0]? = some an := by
    rw [append_nil] at p; rw [← p, getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  have k := chain_accepts net chid pk Kp 4 (dials4 R r) c
  refine ⟨b, s, c, nofun, fun a => ?_, fun l => rest (P := F.at' (n + 1)) (by decide) e1 (by simp [viewsM]; omega) (show 8191 ≤ (0 + 2) * 4096 - 1 - 0 by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩, fun l => ?_⟩
  · have u := (k.1 (b, [])).1 a
    rw [viewsM, reverse_append] at u
    exact again u
  · have z : ∀ Q j, 0 < j → setOf Q false (viewsM oK .stdFour (replicate n ([], []) ++ [(b, [])])) j = [] := fun Q j p => eq_nil_iff_forall_not_mem.2 fun y m => by
      obtain ⟨a, m, q⟩ := (mem_setOf Q false).1 m
      rw [viewsM, reverse_append] at m
      rcases mem_append.1 m with m | m
      · cases mem_singleton.1 m; simp [ChainCircuits.pick, Nat.ne_of_lt p] at q
      · obtain ⟨_, m, u⟩ := mem_flatten.1 m; obtain ⟨v, mv, rfl⟩ := mem_map.1 m; obtain ⟨_, u, -⟩ := mem_map.1 u
        obtain ⟨_, mb, e⟩ := mem_map.1 (fst_mem_of_mem_zipIdx mv); rw [← e, eq_of_mem_replicate (mem_reverse.1 mb)] at u; cases u
    have t : 2 ≤ (viewsM oK .stdFour (replicate n ([], []) ++ [(b, [])])).length / 4096 := by simp [viewsM]; omega
    rw [k.2.1]
    show length (if _ then setOf _ _ _ (_ / 4096 - 1) else []) + length (setOf _ _ _ (_ / 4096)) + length (setOf _ _ _ (_ / 4096 + 1)) = 0
    rw [z _ _ (by omega), z _ _ (by omega), z _ _ (by omega), ite_self]; rfl
/-- a slot that stores no set, and whose history check never passes -/
def noSets (K : Nat) : Hist := { hGap .stdFour false K with step := fun _ s _ _ => .ok s, chk := fun A _ _ _ _ => [(.p0, .isT (A.cB true) (A.cB false))] }
def noSets_sound : ChainCircuits.Sound oK .stdFour (noSets K) :=
  let N := hGap_sound oK false stdFour_ok K (opsQuad_ord net chid pk Kp) (opsQuad_num net chid pk Kp) nofun
  ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun _ _ _ _ => pairwise_of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h.2⟩
/-- That slot meets the premises of ChainS.spec and Spec.apply_iff, and the native checks take the block twice, against the unpruned rule. -/
theorem noSets_accepts : Sched.Ok oK .stdFour (noSets K) (fun _ => (.stdFour, noSets K)) ∧
    ∃ b s, Chain oK .stdFour (noSets K) [b, b] s ∧ ¬ Unpruned oK .stdFour (noSets K) (views oK .stdFour [b]) (arch oK .stdFour (noSets K) [b]).ancs b [] := by
  have law := noSets_sound (K := K) net chid pk Kp
  have c0 : Chain oK .stdFour (noSets K) [] _ := .nil
  obtain ⟨an, e⟩ : ∃ an, (arch oK .stdFour (noSets K) []).ancs[0]? = some an := ⟨_, rfl⟩
  let b : Blk W4 := [[body (w 1) (w 2) (w 3) (an.word oK .stdFour)]]
  have go : ∀ {ch s}, Chain oK .stdFour (noSets K) ch s → ch.length ≤ 1 → (arch oK .stdFour (noSets K) ch).ancs[0]? = some an →
      ∃ s', apply oK .stdFour (noSets K) s b = .ok s' := fun {ch s} c l e =>
    have r := rest (o := oK) (P := .stdFour) (Hs := noSets K) (vs := views oK .stdFour ch) (x := w 1) (y := w 2) (z := w 3) (by decide) e (by simp [views]; omega)
      (show 8191 ≤ (0 + 2) * 4096 - 1 - 0 by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, ((c.spec stdFour_ok law).apply_iff stdFour_ok law).2 ⟨r.1, r.2, _, rfl, rfl⟩⟩
  obtain ⟨s1, a1⟩ := go c0 (by decide) e
  obtain ⟨s2, a2⟩ := go (c0.cons a1) (Nat.le_refl _) (by rw [arch_cons c0.arch.1 a1]; exact (getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e)
  exact ⟨const_ok stdFour_ok law, b, s2, (c0.cons a1).cons a2, again⟩
end Replay
end LedgerRules.Safe
#print axioms LedgerRules.Safe.gap_accepts
#print axioms LedgerRules.Safe.Replay.refused
#print axioms LedgerRules.Safe.Replay.noSets_accepts
