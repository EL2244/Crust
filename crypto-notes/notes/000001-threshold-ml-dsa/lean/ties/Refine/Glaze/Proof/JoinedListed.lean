import Refine.Glaze.Statement.Listed
import Refine.Glaze.Proof.AtRows
import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.Centred
/-! # The join on the numbered rows -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem installed_at (hw : Words64) (p : fips.Public) (f) (e : p.format = f)
    (A : Vector (Vector Fips204.Rq (par (setOf f)).l) (par (setOf f)).k) (hA : Mldsa.IsMatrix p.a A)
    (ht : (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x)) {r d l b kept x} (hr : IsListed r)
    (hd : params.derive r = .ok d) (hb : b.length < 2 ^ 61) (hx : centred.install p l r.number b kept = .ok (.Ok x)) :
    SteersAs x.table (Steering.keyOf f A (p.t0.val.map ip) r.dev2.val d.cell.val (some (Centred.decode (bytes b.val)))) := by
  subst e
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.finds.1 r.number)
  have run := Centred.installs hw p A (fun dev cell a c => ⟨hA, ht, a, c⟩) l r.number b kept o hb eo
  obtain rfl : o = some r := (ho r).2 ⟨hr, rfl⟩
  have run := run.dspec
  rw [hx, dspec_ok] at run
  obtain ⟨y, -, this⟩ := run
  rcases y with y | ⟨bd, pd⟩
  · exact this.elim
  obtain ⟨_, ⟨⟩, d', e, -, -, -, -, -, -, s⟩ := this
  obtain rfl : d = d' := by rw [hd] at e; simpa only [ok.injEq] using e
  exact s

theorem joinedListed : JoinedListed := by
  intro _ g A L file K Z hw m O
  have f : Formed g A L := ⟨of_ok (P := fun d => Derives g.row d ∧ Sized g.row d) (Wide.rowsHold.1 _ m.row) m.derived, m.key,
    m.samplers, m.proof, m.perBlock⟩
  refine ⟨atRow_with f, fun hk hin hz => joined_with hw f hk hin hz ?_⟩
  have s := m.steering
  cases file with
  | none =>
    have := of_ok (steers_at _ _ m.key.1.format A _ _ m.key.1.matrix m.key.2 f.table.1 f.table.2) s.1
    exact this
  | some b =>
    obtain ⟨hb, l, kept, x, hx, e, -⟩ := s
    exact e ▸ installed_at hw _ _ m.key.1.format A m.key.1.matrix m.key.2 m.row m.derived hb hx

theorem named_at (hw : Words64) (p : fips.Public) (f) (e : p.format = f)
    (A : Vector (Vector Fips204.Rq (par (setOf f)).l) (par (setOf f)).k) (hA : Mldsa.IsMatrix p.a A)
    (ht : (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x)) {r d l b kept x} (hr : IsListed r)
    (hd : params.derive r = .ok d) (hb : b.length < 2 ^ 61) (hx : centred.install p l r.number b kept = .ok (.Ok x)) :
    r.dev0.val ≠ 0 ∧ b.length = 619072 ∧
      bytes x.«name».val = Centred.steeringName r d (Centred.basis (bytes p.rho.val) (bytes b.val)) (bytes x.passed.pd.val) := by
  subst e
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.finds.1 r.number)
  have run := Centred.installs hw p A (fun dev cell a c => ⟨hA, ht, a, c⟩) l r.number b kept o hb eo
  obtain rfl : o = some r := (ho r).2 ⟨hr, rfl⟩
  have run := run.dspec
  rw [hx, dspec_ok] at run
  obtain ⟨y, ey, this⟩ := run
  rcases y with y | ⟨bd, pd⟩
  · exact this.elim
  obtain ⟨_, ⟨⟩, d', e, -, -, nm, -, -, epd, -⟩ := this
  obtain rfl : d = d' := by rw [hd] at e; simpa only [ok.injEq] using e
  simp only [Centred.install, Option.mem_def] at ey
  split_ifs at ey with c1 c2
  · cases ey
  · cases ey
  have bd' : bd = Centred.basis (bytes p.rho.val) (bytes b.val) := by
    split at ey
    · cases ey; rfl
    · obtain ⟨z, -, ez⟩ := Option.map_eq_some_iff.1 ey
      cases z <;> cases ez; rfl
  exact ⟨fun c => c2 (.inl c), by simpa using c1, by rw [epd, ← bd']; exact nm⟩

theorem tagged : Tagged := by
  intro _ g A L b hw m
  obtain ⟨hb, l, kept, x, hx, -⟩ := m.steering
  obtain ⟨h1, h2, -⟩ := named_at hw _ _ m.key.1.format A m.key.1.matrix m.key.2 m.row m.derived hb hx
  refine ⟨h1, h2, fun _ _ _ hx => ?_⟩
  rw [← m.key.1.rho]
  exact (named_at hw _ _ m.key.1.format A m.key.1.matrix m.key.2 m.row m.derived hb hx).2.2

end Refine.Glaze
