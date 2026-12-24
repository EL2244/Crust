import Aggregate.Proof.LazyShown
import Refine.Digest.Statement.OnDemand
import Refine.Digest.Proof.Shown

/-! # The code's scheme is made entry by entry -/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std Finset aggregate_digest _root_.Digest Common Classical
open Aggregate (moduleDigest ProofSystem Shown)
open Aggregate.Lazy Aggregate.Lazy.Proof

variable {Addr : Type} [Fintype Addr]

theorem entries_lawful : (entries Addr).Lawful := by
  refine ⟨bind_uniform_pair fun (c : Fin 2048 → Fin 256) (z : Addr → AddressCoins) =>
    PMF.pure (keyOf c, fun α => programmed (keyOf c) false (z α)), fun a T => funext fun β => streamDraws.injective ?_⟩
  refine (congrFun (tableOf_shift a T) β).trans ((congrFun ((streams_lawful Digest.Main.moduleAgrees).2 a _) β).trans ?_)
  by_cases h : β = a
  · exact (if_pos h).trans ((streamDraws.apply_symm_apply _).symm.trans (congrArg streamDraws (if_pos h).symm))
  · exact (if_neg h).trans (congrArg streamDraws (if_neg h).symm)

/-- A test on tables of bytes has the same advantage against the code's world as against the model's. -/
theorem gap_bytes (test : (Addr → StreamBytes) → Aggregate.Closed Prop) :
    (codeDigest Addr).gap test = (moduleDigest Addr).gap fun T => test fun α => streamDraws.symm (T α) := by
  have real := chance_draw (world_law (Addr := Addr)) fun T => test fun α => streamDraws.symm (T α)
  have ideal := chance_draw (μ := PMF.uniformOfFintype (Addr → StreamBytes)) (ν := PMF.uniformOfFintype (Addr → Stream))
    (f := tableOf) (g := id) ((uniform_map_equiv tables).trans (PMF.map_id _).symm)
    fun T => test fun α => streamDraws.symm (T α)
  have back (T : Addr → StreamBytes) : test T = test fun α => streamDraws.symm (tableOf T α) :=
    congrArg test (funext fun α => (streamDraws.symm_apply_apply _).symm)
  refine congrArg abs (congrArg₂ (· - ·) (Eq.trans ?_ real) (Eq.trans ?_ ideal))
  · exact congrArg (fun k => Aggregate.chance (Prog.draw (codeDigest Addr).world k)) (funext fun w => back w.2)
  · exact congrArg (fun k => Aggregate.chance (Prog.draw (PMF.uniformOfFintype (Addr → StreamBytes)) k)) (funext back)

theorem entries_hide (test : Prog Addr (fun _ => StreamBytes) Prop) : gap (entries Addr).make test ≤ lweOnBytes test := by
  refine (gap_on entries_lawful test).symm.trans_le ((gap_bytes _).trans_le (le_of_eq_of_le ?_ (module_hides _)))
  refine Eq.trans (congrArg _ (funext fun T => ?_)) (gap_on (streams_lawful Digest.Main.moduleAgrees) _)
  exact (Proof.via_via (fun β => streamDraws.symm <$> call (R := fun _ => Stream) β) (fun β => .ret (T β)) test).symm

theorem samples_calls (test : Prog Addr (fun _ => StreamBytes) Prop) (m r) (h : test.Calls (fun _ => true) m) :
    (toSamples test r).Calls (fun _ => true) (2 * m) :=
  (moduleBounds (Digest.Main.familyHides _) Digest.Main.moduleAgrees 0 Fips204.real .least).2.1 r _ m
    (Aggregate.calls_mono (calls_via (c := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h) (one_mul _).le)

theorem entrywise : Entrywise Addr :=
  ⟨entries_lawful, fun a β c z => (congrFun (entries_lawful.2 a fun _ => programmed (keyOf c) false z) β).symm.trans
    (congrFun (marks c (fun _ => z) a) β), samples_calls⟩

theorem boundsOnDemand : BoundsOnDemand Addr :=
  fun _ _ _ _ _ B => ⟨bounds B entries_lawful entries_hide, atTables B entries_lawful entries_hide⟩

omit [Fintype Addr] in
theorem matricesAt_congr {T T' : Addr → StreamBytes} {s : Finset Addr} (h : ∀ α ∈ s, T α = T' α) :
    matricesAt T s = matricesAt T' s := by
  have all (l : List Addr) (h : ∀ α ∈ l, T α = T' α) : l.mapM (readAt T) = l.mapM (readAt T') := by
    induction l with
    | nil => rw [List.mapM_nil, List.mapM_nil]
    | cons α l ih =>
      rw [List.mapM_cons, List.mapM_cons, ih fun β hβ => h β (List.mem_cons_of_mem _ hβ), readAt, readAt,
        h α List.mem_cons_self]
  rw [matricesAt_eq, matricesAt_eq, all _ fun α hα => h α (mem_toList.1 hα)]

theorem codeShown_local (b) (S : ProofSystem Shown) :
    Local (F := codeShown b S) fun o => o.1.map fun e => addressOf (Rust.bytes e.1.val) := by
  intro T T' o h
  have hm : ∀ e ∈ o.1, T (addressOf (Rust.bytes e.1.val)) = T' (addressOf (Rust.bytes e.1.val)) :=
    fun e he => h _ (List.mem_map_of_mem he)
  refine ⟨fun _ => congrArg (·, ofWords (words o.2)) (List.map_congr_left fun e he => ?_),
    fun _ => and_congr_right' (and_congr_right' (forall₂_congr fun e he => by rw [hm e he])), fun K w e _ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    simp only [Aggregate.matrices, tableOf, hm p hp]
  · have e : matricesAt T ((codeShown b S).cover o e) = matricesAt T' ((codeShown b S).cover o e) :=
      matricesAt_congr fun α hα => h α (by
        simpa only [List.map_map, Function.comp_def] using (@List.mem_toFinset _ (_) _ _).1 hα)
    simp only [Aggregate.Form.decoded, codeDigest, e]

theorem shownOnDemand : ShownOnDemand := by
  intro b U n ε S B hrel hE hn names aim test uf
  have hL := codeShown_local b S
  have h := ((atTables B entries_lawful entries_hide n ε hL hn hE).1 addressOf fun _ _ => rfl).2 ⊤ binds
    (codeShown_faithful b S hrel)
  simp only [Aggregate.wide_top, add_zero] at h
  refine ⟨(h.2 fun _ _ _ _ => rfl).trans_eq ?_, h.1, fun t hR u => ?_⟩
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]; rfl
  · have c := fun good => (same B entries_lawful hL (aim u) (· = u) good u).2 t 4096 hR
    exact ⟨fun good r => samples_calls _ _ r (c good).1, (c ⊤).2.1⟩

theorem onDemand : OnDemand := ⟨shownOnDemand, fun _ _ => ⟨entrywise, boundsOnDemand⟩⟩

end Refine.Digest
