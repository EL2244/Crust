import Refine.Serac.Proof.Joined.Hands
import Refine.Serac.Proof.Joined.Plans
import Refine.Serac.Proof.Joined.KitsPlan
import Refine.Serac.Proof.Joined.SimWide
import Refine.Serac.Proof.Kits
import Refine.Serac.Proof.Programs
import Refine.NunatakCores.Proof.Batch.Safe.Pass
/-! # Pools of kits meet no halt (a read or a give out of place) -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (run.Run keys.Keys)
open seed_engine.program (Plan Wire Public)
open Refine.SeedEngine.Batch (Ring node IsWire IsShown Party)
open Refine.SeedEngine.Batch.Build (Keeps)
open Refine.SeedEngine.Batch.Proof.Safe (Free free_of)
open Refine.NunatakCores (Serves Wired Output)
open Refine.NunatakCores.Proof (grows_of_keeps forall₂_out)
open Refine.NunatakCores.Prep.Sound (disclosed_there)
open nunatak_cores.circuit (Builder)
open Turn
variable {aes : Cipher} {r : run.Run} {x : Party} {c : Builder} {k : ℕ} {l : kits.Slot}

theorem Alive.stays {P w} (K : Keeps c.program P) (h : Alive c w) (F : Batch.FlowOk P) : Free P w.val ∧ w.val < P.own_wires.val :=
  ⟨free_of (h.stands K F), K.fixed.2.2 ▸ h.1.1⟩

/-! ## The turns -/
theorem early_there (s : Sim aes r x) (K : Keeps c.program x.plan) {w n} (h : Early c w (.Z n) k) (d : x.done = 1) :
    IsWire x.plan w.val (.Z n) k ∧ (x.mem.points w.val).There :=
  have i := (grows_of_keeps K).wired h.2
  ⟨i.1, past_there s.ok (h.1.stays K s.ok.good.1.2.1).1 (by simp [i.1.2.1]) (by rw [i.2.1, d]; omega)⟩
theorem cover_goes (s : Sim aes r x) (K : Keeps c.program x.plan) (h : KitSlot k l c) (d : x.done = 1) :
    Goes aes (Kits.cover (Batch.deg x.plan) (held x.plan 41) l) r x fun _ _ => True := by
  have g := grows_of_keeps K
  obtain ⟨i, t⟩ := early_there s K h.mask.2 d
  obtain ⟨h0, hc⟩ := wire_small s.ok.plain i
  have c1 := g.given h.covered
  unfold Kits.cover
  refine .after (point_finds s.runs i) (fun ⟨_, c'⟩ ⟨e, v⟩ => ?_) s
  obtain rfl : k = c' := e.symm
  refine .after (ring_finds v t h0 hc) (fun ϱ lϱ => .after (Finds.foldlM (·.length = k) lϱ fun a y hy la => ?_) (fun a la => ?_) s) s
  · obtain ⟨b, e, o, rd⟩ := h.lifted y.1 (List.fst_mem_of_mem_zipIdx hy)
    obtain ⟨i, t⟩ := early_there s K e d
    obtain ⟨j, u⟩ := disclosed_there s.ok (g.opened o) (by rw [shown_grows g o.choose_spec.1.1, rd, d])
    exact (lϱ ▸ lifted_finds s.runs s.ok.plain i t j u (by simp)).bind fun z lz => .pure (by simp [plusTimes, la, lz, lϱ])
  · exact (giveRing_goes s ⟨la ▸ c1.1.1, c1.2, s.ok.until (by rw [c1.1.2.1, d])⟩ rfl).mono fun _ _ _ _ => trivial
theorem digits_goes (s : Sim aes r x) (K : Keeps c.program x.plan) (h : KitSlot k l c) (d : x.done = 2) :
    Goes aes (Kits.digits l) r x fun _ _ => True := by
  have g := grows_of_keeps K
  obtain ⟨j, u⟩ := disclosed_there s.ok (g.opened h.opened.1) (by rw [shown_grows g h.opened.1.choose_spec.1.1, d]; exact h.opened.2)
  obtain ⟨h0, hc⟩ := wire_small s.ok.plain (g.given h.covered).1.1
  unfold Kits.digits
  refine .after (told_finds s.runs j) (fun ⟨_, c'⟩ ⟨e, v⟩ => ?_) s
  obtain rfl : k = c' := e.symm
  refine .after (numbers_finds v u h0 hc) (fun e le => (Goes.forM (fun _ _ => True) s (fun _ _ _ _ _ => trivial) fun y hy r' z s' la => ?_).mono
    fun _ _ _ _ => trivial) s
  obtain ⟨a, b, e⟩ := h.bits y.1 (List.fst_mem_of_mem_zipIdx hy)
  have q := shown_grows g a
  refine (reveal_goes s' ⟨?_, ?_, s'.ok.until ?_⟩).mono fun _ _ _ _ => trivial <;> rw [la.plan]
  · simpa [le.1] using g.isShown a
  · rw [q]; exact b
  · rw [q, e, la.done, d]
theorem kitsTurn_goes {p S A count L} (s : Sim aes r x) (K : Keeps c.program x.plan) (h : KitsBuilt p S A count L c) (sv : Serves x.plan.terms p.cores) :
    Goes aes (Kits.turn p L) r x fun _ _ => True := by
  have e : NunatakCores.deg p.cores = Batch.deg x.plan := by rw [Batch.deg, degreeOf, NunatakCores.deg, sv.1, sv.2.2]
  unfold Kits.turn
  refine .after .done (fun _ q => .after .plan (fun _ q' => ?_) s) s
  subst q q'
  refine (Goes.forM (fun _ _ => True) s (fun _ _ _ _ _ => trivial) fun y hy r' z s' la => ?_).mono fun _ _ _ _ => trivial
  obtain ⟨i, a⟩ := forall₂_out (Q := fun y => ∃ i, KitSlot i y c) h.slots (fun _ _ a => ⟨_, a⟩) y hy
  rw [done_eq s.runs, plan_eq s.runs, e, ← la.done, ← la.plan]
  split
  · exact cover_goes s' (la.plan ▸ K) a ‹_›
  split
  · exact digits_goes s' (la.plan ▸ K) a ‹_›
  · exact .pure s' trivial

/-! ## The pass -/
theorem early_kept (s : Past r x) (K : Keeps c.program x.plan) {w ring} (h : Early c w ring k) (o : ring ≠ .Bit) :
    IsWire x.plan w.val ring k ∧ (x.mem.points w.val).There ∧ 0 < k ∧ k < 2 ^ 32 :=
  have i := (grows_of_keeps K).wired h.2
  ⟨i.1, s.lasting (.inr s.passed) _ (h.1.stays K s.good.1.2.1).2 (h.1.stays K s.good.1.2.1).1 (i.1.2.1 ▸ o) (by rw [i.2.1]; omega), wire_small s.good.1.1.plain i.1⟩
theorem kitsMade_finds {p S A count L} (s : Past r x) (K : Keeps c.program x.plan) (h : KitsBuilt p S A count L c) (sv : Serves x.plan.terms p.cores) :
    Finds (Kits.made p L) r fun y => y.1.length = count.val ∧ ∀ κ ∈ y.1, κ.signers = S.val := by
  have hp := s.good.1.1.plain
  have e : NunatakCores.deg p.cores = Batch.deg x.plan := by rw [Batch.deg, degreeOf, NunatakCores.deg, sv.1, sv.2.2]
  obtain ⟨fin, out⟩ := s.extra.final (.inr s.passed)
  unfold Kits.made
  refine Finds.plan.bind fun _ q => ?_
  subst q
  rw [h.sets.1, h.sets.2]
  refine .need (by rw [plan_eq s.runs]; exact ⟨hp.terms, sv⟩) ((Finds.mapM (S := fun _ _ => True) fun y hy => ?_).bind fun _ _ =>
    (Finds.mapM (S := fun _ _ => True) fun y hy => ?_).bind fun _ _ => .pure (by simp))
  · obtain ⟨i1, i2⟩ := List.mem_zipIdx' hy
    have a := (List.forall₂_iff_get.1 h.slots).2 y.2 (h.slots.length_eq ▸ i1) i1
    simp only [List.get_eq_getElem, filled, List.getElem_range, ← i2] at a
    obtain ⟨i, t, h0, hc⟩ := early_kept s K a.mask.1 (by simp)
    refine read_finds (point_finds s.runs i) fun _ v => (primes_finds v t h0 hc).bind fun m lm => ?_
    refine (Finds.mapM (S := fun _ (z : List SeedEngine.K) => z.length = inSlot p count.val y.2) fun w hw => ?_).bind fun _ lp =>
      .need ⟨lm, forall₂_out lp fun _ _ a => a⟩ (.pure trivial)
    obtain ⟨al, o⟩ := a.products w hw
    have o := (grows_of_keeps K).output o
    have t := out _ (al.stays K s.good.1.2.1).2 (al.stays K s.good.1.2.1).1 o.2.1 (fin ▸ o.2.2.trans (NunatakCores.Prep.Sound.latest_le hp))
    exact e ▸ read_finds (point_finds s.runs o.1) fun _ v => planes_finds v t hc
  · have a : KitPair y.2 y.1 c := by
      have := h.first
      split at this
      · exact (List.forall₂_zip this.flip hy :)
      · rw [List.forall₂_nil_left_iff.1 this] at hy; cases hy
    obtain ⟨i, t, h0, hc⟩ := early_kept s K a.1 (by simp)
    obtain ⟨j, u, -, hc'⟩ := early_kept s K a.2 (by simp)
    unfold Kits.pairs
    refine read_finds (point_finds s.runs i) fun _ v => (primes_finds v t h0 hc).bind fun m lm => ?_
    exact read_finds (point_finds s.runs j) fun _ v => (overK_finds v u hc').bind fun m' lm' => .need ⟨lm, lm'⟩ (.pure trivial)

/-! ## The batch -/
variable [X : serac.Ext]
theorem plansKits : PlansKits := fun W _ _ S A count hp hv =>
  (kits_plan W S A count hp hv).imp fun _ a => ⟨a.1, fun y q => (a.2 y q).1.plain⟩
def KitsRun (aes : Cipher) (sh : key.Share) (k : keys.Keys) (o : order.Order) (B : party.Running) : Prop :=
  let p := sh.group.profile
  ∃ b x c A count, B = .Kits b ∧ o.task = .Kits count ∧ Row p ∧ Either k ∧ Kits.Shaped p b.layout ∧ Between aes b.run x ∧ Keeps c.program x.plan ∧
    KitsBuilt p o.signers A count b.layout c ∧ Serves x.plan.terms p.cores
theorem kitsKind : Kind 2 := fun W aes A L => ⟨KitsRun aes, {
  starts := fun P b s q o places at' fresh F e kind _ => by
    obtain ⟨count, ht⟩ : ∃ n, o.task = .Kits n := by revert kind; cases o.task <;> simp [kindOf]
    have hp := F.share.group.row
    obtain ⟨small, -, -, all⟩ := admitted_facts e
    have hv := F.keys.1.fit.valid
    obtain ⟨l, e1, g⟩ := kits_plan W o.signers q.preparers count hp hv
    obtain ⟨y, e2, g2⟩ := joins_ok W (aes := aes) P.share F.keys.1 s q small (l := l) fun a h => ⟨(g a h).1, (g a h).2.1, (g a h).2.2.2.1⟩
    obtain ⟨st, e3, g3⟩ := spec_imp_exists ((kitsStarts_holds W _ o.signers count hp).2 P.share P.keys s q l y rfl hv e1 e2)
    obtain ⟨_, -, rfl, sh⟩ := spec_imp_exists ((kitsStarts_holds W _ o.signers count hp).1 _ _ l hv e1).1
    unfold begin
    simp only [ht, e3]
    cases y with
    | Err _ => subst g3; exact ⟨_, map_ok' _ _, fun _ h => nomatch h⟩
    | Ok a =>
      subst g3
      refine ⟨_, map_ok' _ _, fun _ h => ?_⟩
      cases h
      obtain ⟨x, q, bt⟩ := g2 a rfl
      obtain ⟨-, -, t, -, ⟨sv, -⟩, c, kb, K⟩ := g _ q
      exact ⟨_, x, c, _, count, rfl, ht, hp, F.keys.1, sh _ q all, bt, K, kb, t ▸ sv⟩
  flows := fun sh k o B b ⟨b', x, c, _, count, e, ht, hp, hk, sd, bt, K, kb, sv⟩ => by
    subst e
    obtain ⟨a, e, g⟩ := pass_ok W bt b fun s y pt _ e _ _ _ => kitsMade_finds pt (e ▸ K) kb (e ▸ sv)
    refine ⟨bt.engaged, sd, fun wet => ⟨(round_ok W A L hk bt b wet fun s y sm t => kitsTurn_goes sm (t.1 ▸ K) kb (t.1 ▸ sv)).imp fun _ a => a.1,
      hands_ok W A L hk bt b wet fun s y sm t _ => (kitsTurn_goes sm (t.1 ▸ K) kb (t.1 ▸ sv)).engaged⟩,
      ⟨a, e⟩, fun y q => ?_⟩
    have m := (kitsSteps_holds W sh b' b hp sd).2.2 a e
    rw [q, spec_ok] at m
    cases a with
    | error _ => exact m.elim
    | ok v =>
      obtain ⟨e1, all, tw, fit⟩ := m
      obtain ⟨dg, len, sg⟩ := g v rfl
      refine ⟨⟨by rw [all.length_eq, len, ht]; rfl, tw.1, fun κ hκ => ⟨fit κ hκ, ?_⟩⟩, e1.trans dg⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hκ
      have := (List.forall₂_iff_get.1 all).2 i hi (all.length_eq ▸ hi)
      exact UScalar.eq_of_val_eq (this.1.trans (sg _ (List.get_mem ..)))
  steps := fun P o B b out B' ⟨b', x, c, a', count, e, ht, hp, hk, sd, bt, K, kb, sv⟩ wet q => by
    subst e
    obtain ⟨a, e, g⟩ := round_ok W A L hk bt b wet fun s y sm t => kitsTurn_goes sm (t.1 ▸ K) kb (t.1 ▸ sv)
    obtain ⟨⟨o', b''⟩, e2, rfl, rfl⟩ := spec_imp_exists ((kitsSteps_holds W P.share b' b hp sd).2.1 _ a e)
    simp only [stepOf, e2, map_ok'] at q
    obtain ⟨q1, rfl⟩ := Prod.mk.inj (Result.ok_injective q)
    obtain ⟨y, z, z', t, la, -, gv, bt'⟩ := g out q1
    have ep : z'.plan = x.plan := gv.1.trans (la.plan.trans t.1)
    exact ⟨_, z', c, a', count, rfl, ht, hp, hk, sd, bt', ep ▸ K, kb, ep ▸ sv⟩ }⟩

end Refine.Serac.Proof.Joined
