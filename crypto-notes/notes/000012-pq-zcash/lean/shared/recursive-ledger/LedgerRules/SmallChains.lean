import LedgerRules.SessionEnd
import LedgerRules.QuadSlotBytes
import LedgerRules.RankedMergeNode
/-! Small chains that meet the hypotheses of words_state_bound, Reach.le, safeK and scanK. -/
set_option maxRecDepth 100000
namespace LedgerRules.SmallChains
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PrunedWindows LedgerRules.ReadSession
/-- epochs of 4 blocks, lag 1 -/
def P : Par := { C := 2, lgE := 2, L := 0, lag := 1, dI := 3, dH := 8, maxN := 3, room := 8 }
theorem ok : P.Ok := by constructor <;> first | (intro _; rfl) | decide
/-! The one-word window: one action a block. -/
def vs (n : Nat) : List (View Term) := (List.range n).map fun t : Nat => ⟨[(0, .num (2 * t), .num (2 * t + 1))], .num 0⟩
theorem runs : ∀ n ≤ 7, ∃ s, Run symOps P (hGap P false 8) (vs n) s
  | 0, _ => ⟨_, .nil⟩
  | n + 1, h =>
    have k : ∀ n : Nat, n < 7 → let v : View Term := ⟨[(0, .num (2 * n), .num (2 * n + 1))], .num 0⟩
      Fits P (hGap P false 8) (vs n).length v ∧ (shown v.pairs).Nodup ∧ ∀ d ∈ shown v.pairs, d ∉ shown (acts (vs n)) := by unfold Fits; decide
    have ⟨_, r⟩ := runs n (by omega); have ⟨a, b, c⟩ := k n h; have ⟨s, e⟩ := win_live symOps false ok r a b c
    ⟨s, by rw [vs, List.range_succ, List.map_append]; exact .snoc r a e⟩
/-- after 7 blocks the state holds (2E - 1) words, so the bound is met with equality -/
theorem window_full : ∃ s, Inv symOps P false (vs 7) s ∧ (∀ v ∈ vs 7, v.pairs.length ≤ 1) ∧ words s = (2 * P.E - 1) * 1 :=
  have ⟨s, r⟩ := runs 7 (by decide); have i := run_inv symOps false ok r
  ⟨s, i, by decide, by rw [i.st]; decide⟩
/-- stamps of ranks 0, 0, 1, 2 merge under the cap 3, and their weight is 2 ^ 3 -/
theorem merges : Merge.Reach 3 [0, 2, 0, 1] ∧ Merge.wt [0, 2, 0, 1] = 2 ^ 3 := ⟨Merge.kraft 3 3 _ rfl (by decide), by decide⟩
/-! The read session, with a toy hash and the order of bytes. Notes 0, 1, 2 are received at heights 1, 5, 5; at height 9 one body spends 0 and 1 with change 3. -/
def o : Ops W4 := { opsQuad 1 .z .z with
  H := fun t xs => ⟨.ofNat (xs.foldl (fun a w => (a * a + 1000003 * w.toNat + 7) % 9999999999999999961) (t + 2)), 0, 0, 1⟩ }
def r (a b : Nat) : W4 := ⟨.ofNat a, .ofNat b, 1, 0⟩
def k : Keys (Fin 4) := ⟨(r 0 ·), (r 1 ·), fun _ => true, fun _ => [3], fun c => (c.getLast?.map fun B => [0, 1, 2].filter fun n : Fin 4 => r 0 n ∈ B.lv).getD [],
  fun h n a => a == [h, r 0 n], fun c n => (c.getLast?.map fun B => [(B.hd o P).2.2, r 0 n]).getD []⟩
def nf (n x : Nat) := (nfAt o P (r 1 n) x, nfAt o P (r 1 n) (x + 1))
def blk (t : Nat) : Bk :=
  let b (ps : List (W4 × W4)) (f : W4) : Blk W4 := [[(⟨⟨2, [r 9 t], 0, 0, 0, 0, .z, []⟩, .ofNat (P.x t), ps, 0, f⟩, t, .z)]]
  ⟨match t with
    | 1 => b [(r 0 0, r 7 0), (r 2 0, r 3 0)] (r 8 1) | 2 => b [(r 2 1, r 3 1), (r 2 2, r 3 2)] (r 8 2) | 5 => b [(r 0 1, r 7 1), (r 0 2, r 7 2)] (r 8 5)
    | 9 => b [nf 0 (P.x t), nf 1 (P.x t)] (r 0 3) | _ => [], [], [r 5 t], r 6 t⟩
def c : List Bk := (List.range 10).map blk
theorem fit : Fit o P 1 c := ⟨by decide +kernel, fun e => by
  have := setFrom_le (P := P) false 0 (vsK o P c) e; have : (acts (vsK o P c)).length = 8 := by decide +kernel
  rw [filesK, setOf_eq]; omega, by decide⟩
theorem led : Led o P k c :=
  have h : ∀ n, ∀ a ∈ c.zipIdx, ∀ y ∈ a.1.txs, shows o P k n a.2 y = true → ∀ b ∈ c.zipIdx,
    (k.cm n ∈ b.1.lv → b.2 < a.2) ∧ ∀ z ∈ b.1.txs, shows o P k n b.2 z = true → a.2 = b.2 ∧ y = z := by decide +kernel
  have m {t B} (e : c[t]? = some B) : (B, t) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.2 e
  ⟨fun ⟨_, a, b, s⟩ ⟨_, u, _, l⟩ => (h _ _ (m a) _ b s _ (m u)).1 l, fun _ ⟨_, a, b, s⟩ ⟨_, u, v, l⟩ => (h _ _ (m a) _ b s _ (m u)).2 _ v l⟩
abbrev env := envK o P false 1 2 0 k c false (1, 0)
abbrev srv := srvK o P false 1 2 0 k c
def nc (D : List (Safe.Call W4)) : Bool := D.all fun a => o.H a.1 a.2 != zero o && D.all fun b => o.H a.1 a.2 != o.H b.1 b.2 || a == b
theorem nc_of {D} (h : nc D = true) : Safe.NC o.H (zero o) D := by
  simp only [nc, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨fun a p b q e => ((h a p).2 b q).resolve_left (· e), fun a p => (h a p).1⟩
theorem clean : Clean o P 1 k c (session env srv {}).F :=
  have h : ((session env srv {}).F.all fun | .found n t _ => c[t]?.any fun B => k.cm n ∈ B.lv ∧ n ∈ k.rc (c.take (t + 1)) | _ => true) = true := by decide +kernel
  ⟨nc_of (by decide +kernel), nc_of (by decide +kernel), fun _ _ _ m =>
    have ⟨B, a, b⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 h _ m); ⟨B, a, rfl, of_decide_eq_true b⟩⟩
/-- the hypotheses of safeK, on a session that credits all four notes and marks the two that are spent -/
theorem safe_met : P.Ok ∧ Gap.Ord o.lt ∧ Split o P false ∧ Fit o P 1 c ∧ Safe.NumInj o ∧ Led o P k c ∧ Clean o P 1 k c (session env srv {}).F ∧
    (∀ n : Fin 4, ∃ t < 10, (n, t) ∈ creds (session env srv {}).F) ∧ ∀ n : Fin 4, marked env (session env srv {}).F n = decide (n < 2) :=
  ⟨ok, opsQuad_ord 1 .z .z QuadByteHash.p12, split_plain _ _, fit, opsQuad_num 1 .z .z QuadByteHash.p12, led, clean, by decide +kernel, by decide +kernel⟩
/-- the further hypotheses of scanK, with the honest server, for a wallet restored from its seed and for one that keeps the facts of that session -/
theorem scan_met : srv.True env (worldK o P k c) ∧ ∀ s ∈ [{}, session env srv {}],
    Reach True env (worldK o P k c) s ∧ Move env (worldK o P k c) env (worldK o P k c) 10 s.F ∧ Clean o P 1 k c (load env s).F :=
  have d : ∀ t < 10, ∀ B ∈ c[t]?, ∀ n, k.dOk (B.hd o P).2.2 n (k.dEv (c.take (t + 1)) n) = true := by decide +kernel
  have t : srv.True env (worldK o P k c) := srvK_true ok safe_met.2.1 safe_met.2.2.1 fit (opsQuad_ends 1 .z .z QuadByteHash.p12) (by decide +kernel)
    fun n t B e _ => d t (List.getElem?_eq_some_iff.1 e).1 B e n
  have l (D) {g F G} (s : F ⊆ G) (n : Safe.NC o.H (zero o) (D ++ List.flatMap g G)) : Safe.NC o.H (zero o) (D ++ List.flatMap g F) :=
    have s : ∀ a ∈ D ++ F.flatMap g, a ∈ D ++ G.flatMap g := fun _ m => List.mem_append.2 ((List.mem_append.1 m).imp_right fun m =>
      have ⟨f, u, v⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨f, s u, v⟩)
    ⟨fun a p b q => n.inj a (s a p) b (s b q), fun a p => n.nz a (s a p)⟩
  have cl {F} (s : F ⊆ (session env srv {}).F) : Clean o P 1 k c F := ⟨l _ s clean.core, l _ s clean.file, fun n t x m => clean.disc n t x (s m)⟩
  have mv {F} (a : ∀ f ∈ F, env.ok f = true) : Move env (worldK o P k c) env (worldK o P k c) 10 F :=
    moveK rfl (by decide) (fun _ _ _ j e => absurd (List.getElem?_eq_some_iff.1 e).1 (Nat.not_lt.2 j)) a
  have r : Reach True env (worldK o P k c) {} := .restore (worldK_ok led)
  have a := (session_safe (v := env) rfl (worldK_ok led) srv {}).1
  ⟨t, List.forall_mem_cons.2 ⟨⟨r, mv nofun, cl (List.Subset.trans (load_F rfl).1 nofun)⟩, List.forall_mem_singleton.2
    ⟨.run r (mv nofun) (worldK_ok led) rfl (fun _ => t.disc) (.inl rfl) (allT ok safe_met.2.1 safe_met.2.2.1 fit safe_met.2.2.2.2.1 a clean), mv a, cl (load_F rfl).1⟩⟩⟩
end LedgerRules.SmallChains
