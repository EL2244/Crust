import RobustTables.Proof.Batches.Over.Collect.Keeps

/-! # A party takes a result: both sides agree -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open Collect
open MoulinCores (coupled_binds)

theorem simCollect_of (vo : ValuesOut) : SimCollect := by
  intro p F Y C C' E X N ε J g key c υ ω x sh hx
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨j, n⟩ | _ | _ <;> try exact hx.elim
  rintro ⟨s, ⟨m, sim⟩, f⟩ ⟨r, G, W, V⟩ R
  have idle : Coupled (fun (a : Prop × Left Y E) (b : Prop × Right Y E) => Dead c a.2.2.2 ∨ (a.1 = b.1 ∧ Rel X g key c υ ω a.2 b.2)) 1 0
      (.pure (False, s, (m, sim), f)) (.pure (False, r, G, W, V)) := Coupled.pure (.inr ⟨rfl, R⟩)
  have cp := R.copied
  have st := R.twin.stand j n
  show Coupled _ 1 0 ((runL X g (turn X N true ports key υ (.collect j n) s) ((m, sim), f)).map _)
    ((runR N g key (r.move X (.collect j n)) (G, W, V)).map _)
  dsimp only at cp st
  rw [turn, Copy.move, show r.home.runs j n = s.runs j n by rw [cp.runs]]
  rcases e : s.runs j n with _ | ⟨rid, o⟩
  · simpa only [Option.elim_none, runL_pure, runR_pure, PMF.pure_map] using idle
  dsimp only [Option.elim_some]
  have h' : (r.home.front.stage j (Y.lot rid o.crew) = .locked ∧ r.home.under j (Y.lot rid o.crew) = n) ↔
      s.front.stage j (Y.lot rid o.crew) = .locked ∧ s.under j (Y.lot rid o.crew) = n := by rw [cp.stage, cp.under]
  by_cases h : s.front.stage j (Y.lot rid o.crew) = .locked ∧ s.under j (Y.lot rid o.crew) = n
  swap
  · simpa only [if_neg h, if_neg (mt h'.1 h), runL_pure, runR_pure, PMF.pure_map] using idle
  rw [if_pos h, if_pos (h'.2 h), runL_bind, runR_bind, runL_ask, runR_engine, engOn, eng_result, eng_result, PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
  rcases a : f.stand j n with _ | _ | _ | _ | out <;> rcases b : r.func.stand j n with _ | _ | _ | _ | out' <;> rw [a, b] at st <;>
    first | exact st.elim | skip
  all_goals try (dsimp only; simpa only [runL_pure, runR_pure, PMF.pure_map] using idle)
  obtain ⟨B, y, got, rec, req, fst, ft, res⟩ := passed R e a
  obtain ⟨rc, -, hj, hk⟩ := R.noted.runs j n rid o e
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (R.stocked.recorded rid o rc)
  obtain ⟨G', run, gain, all⟩ := run_names (N := N) (key := key) (X := X) (rid := rid) g r o W V G
    (fun i z u => (R.stocked.made z).2 ⟨rid, o.crew, i, R.stocked.recorded rid o rc, u⟩)
    fun i => ((R.stocked.values rid o.crew v hv).2 B.req.prog i).2.2.2.2
  have stg : G'.stage = G.stage := by rw [gain.same]
  have may : G'.MayLock C j (Y.lot rid o.crew) := by
    refine ⟨(congrArg (j ∈ · \ C) (J.names.lots rid o.crew ft.2.1).1).mpr hj, stg ▸ (R.fronts.stage j _).1 (.inr h.1), ?_, fun z hz => ?_⟩
    · obtain ⟨k, hn, -⟩ := R.fronts.dealer.1 (by_contra fun q => hk (R.fronts.dealer.2.1 q).2)
      rw [gain.key, show G.names none = _ from hn]; nofun
    · obtain ⟨i, u⟩ := ((J.names.lots rid o.crew ft.2.1).2 z).1 hz
      exact all i z u
  have sp : G'.spoiled = ∅ := by rw [gain.same]; exact R.fronts.spoiled
  let S := (Y.firm.leaves (Y.lot rid o.crew) j).toFinset
  have lock := fixed_lock (key := key) (N := N) (C' := C') g.right j S G' W V _ may (leaves_nodup J _ j) fun _ => List.mem_toFinset.2
  have form := fixed_forming (key := key) g.left j S (learn Y (s.mine j) rid o.crew out) (o.leaves Y rid j) (request_nodup J.names o rid j) fun i hi => by
    obtain ⟨⟨x, -, rfl⟩, mem⟩ := mem_request.1 hi
    exact List.mem_toFinset.2 (mem_leaves.2 ⟨((J.names.lots rid o.crew ft.2.1).2 _).2 ⟨x, .inl rfl⟩, mem⟩)
  dsimp only
  rw [if_pos rfl, runL_bind, runL_map, runL_party, form, runR_bind, run, PMF.pure_bind, runR_bind, runR_relay]
  have lock' {β : Type} (k : Relay Y E β) := (PMF.bind_map _ Prod.snd (runR N g key k)).symm.trans
    ((congrArg (PMF.bind · (runR N g key k)) lock).trans (PMF.bind_map ..))
  erw [lock']
  simp only [runL_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  refine coupled_binds _ fun σ _ => ?_
  rw [runR_bind, runR_relay, Firm.move, fixed_pure, PMF.pure_bind, runR_pure, PMF.pure_map]
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  dsimp only
  rw [Front.note, if_pos ⟨(stage_put ..).trans (if_pos ⟨rfl, rfl⟩), show _ ∉ G'.spoiled by rw [sp]; exact id⟩]
  have fin := rel_collect vo J sh R e h.1 a gain all (saltAt S σ) (insert (Y.lot rid o.crew) G'.live)
    (fun i => foldl_rows (fun i => (i, saltAt S σ i, remade g.left j key.1.2 i
      (claimed {j} (learn Y (s.mine j) rid o.crew out (some (.attempt i))) i 0 0 (g.left.keys i) j))) (·.1) (·.2) (fun _ => rfl) i _ _) fun _ => rfl
  simpa only [Front.move, Home.forms, update_self, update_idem] using fin

end RobustTables.Batch.Over
