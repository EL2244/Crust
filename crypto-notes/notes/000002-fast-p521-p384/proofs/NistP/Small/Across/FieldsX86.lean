import NistP.Small.Across.Cuts
import NistP.Small.Across.Places
import NistP.Small.Served.X86
/-! # The fields of x86-64 -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86 Aeneas.Join
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env}

theorem assembly86 {C : Curve} {R : C.S} {X : Format C.p} {D : Dump} {f free wide} (fr : free = if (X86.field f).ifma then [109, 129] else [109, 119, 129]) (s : sound D) (k : kinds X86.secrets X86.publics D) (u : unchosen D) (cl : closed D)
    (serves : ∀ v < 16, ∀ i ∈ D.numbers, Serves env X86.machine sysV (X86.call X86.machine (X86.field f)) C (D.paced v) R X i)
    (signs : ∀ v ∈ pacesOf 2, Serves env X86.machine sysV (X86.call X86.machine (X86.field f)) C (D.paced v) R X 2)
    (digested : ∀ v ∈ pacesOf 2, ∀ n ≤ D.form.size, Serves env X86.machine sysV (X86.call X86.machine (X86.field f)) C (D.paced v) R X (100 + n))
    {R' d} (hl : Loaded env X86.machine) (P : X86.Planned env X86.machine C R' X (X86.field f) d) (secret : ((X86.field f).each X86.secrets).all (X86.caseOk X86.machine (X86.field f) X.le d D))
    (digests : ((X86.field f).every (List.range (D.form.size + 1))).all (X86.digestOk X86.machine (X86.field f) X.le d D))
    (left : ∀ v < 16, ∀ i ∈ X86.publics, X86.Leaves env X86.machine C R' X (X86.field f) (D.paced v) i)
    (cleans : ∀ v ∈ pacesOf 2, Cleans env X86.machine sysV (X86.call X86.machine (X86.field f) (wipeRun (D.paced v))) wide) :
    Assembly env X86.machine [sysV] (entry86 f) stack86 (call86 f) C D R X free where
  some := by simp
  form r := ⟨(if (X86.field f).ifma then [] else [119]) ++ (if X86.routed r then [] else [169]), if (X86.field f).ifma then [] else [119], free ++ (if X86.routed r then [] else [169]), by
    have e : (r.consts.filter fun e => e.1 != 109 && e.1 != 129 && ((X86.field f).ifma || e.1 != 119) && (X86.routed r || e.1 != 169)) = r.consts.filter (!(free ++ if X86.routed r then [] else [169]).contains ·.1) := by
      subst fr
      cases (X86.field f).ifma <;> cases X86.routed r <;> refine List.filter_congr fun e _ => ?_ <;> rw [Bool.eq_iff_iff] <;> simp <;> tauto
    rw [← e]
    cases o : r.opens <;> simp only [call86, X86.call, entry86, o, if_true, if_false, Bool.false_eq_true, Bool.and_false, show (default : Run).opens = false from rfl],
    List.subset_append_left .., by subst fr; cases (X86.field f).ifma <;> cases X86.routed r <;> simp, by
      unfold call86; split <;> simp only [X86.call, X86.depth, X86.margin, stack86]; split_ifs <;> omega⟩
  deep r v e s := by
    have z : ((r.consts.filter fun e => e.1 != 109 && e.1 != 129 && ((X86.field f).ifma || e.1 != 119) && (X86.routed r || e.1 != 169)).lookup 169).getD 0 = 0 := e ▸ unchosen_elim u (by simp [Dump.paced])
    replace s : (!r.secret || (decode (r.prog.getLastD 0)).n < 2) = true := s
    simp only [Bool.or_eq_true, decide_eq_true_eq] at s
    unfold call86; split <;> [rfl; skip]
    rename_i o
    simp only [X86.call, stack86, X86.depth, z, show ∀ l, Run.opens { r with consts := l } = r.opens from fun _ => rfl, o]
    split_ifs <;> simp_all
  sound := s
  serves := List.forall_mem_singleton.2 fun v i hi hv => by
    rw [Serves, call86_run cl v hi, ← Serves]
    by_cases lt : i < 100
    · rcases (kinds_elim k v hi lt).2 with rfl | e
      exacts [signs v (low_le hv), serves v (low_lt e hv) i hi]
    · obtain ⟨n, hn, rfl⟩ := digest_of hi lt
      exact digested v (low_le hv) n hn
  told := List.forall_mem_singleton.2 fun v i hi hv => by
    rw [call86_run cl v hi]
    by_cases lt : i < 100
    · obtain ⟨a, b⟩ := kinds_elim k v hi lt
      rw [Dump.runOf, if_pos lt]
      rcases b with rfl | e
      · obtain ⟨vs, c, d⟩ := X86.Field.each_paired secret (low_le hv) (by decide)
        exact secret_told hl P d c (a.resolve_right fun q => absurd q.1 (by decide)).2
      rcases a with ⟨m, h⟩ | ⟨m, h⟩
      · obtain ⟨vs, a, b⟩ := X86.Field.each_elim secret (low_lt e hv) m
        exact secret_told hl P b a h
      · obtain ⟨-, y, a, -⟩ := left v (low_lt e hv) i m
        exact .of_settled86 a h
    · obtain ⟨n, hn, rfl⟩ := digest_of hi lt
      obtain ⟨vs, a, b⟩ := X86.Field.every_elim digests (low_le hv) (List.mem_range.2 (Nat.lt_succ_of_le hn))
      simp only [Dump.runOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left]
      exact digest_told hl P b a
  cleans := List.forall_mem_singleton.2 fun v hv => call86_wipe ▸ ⟨⟨_, cleans v (low_le hv)⟩, let ⟨_, _, _, a, o, r, _⟩ := cleans v (low_le hv); .sysV (.of_valid a o rfl) o r⟩

end NistP.Small.Across
