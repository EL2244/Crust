import NistP.Small.Settle
import NistP.Small.Check.Settle
import NistP.Small.Served.X86
/-! # Calls of machine_x86_64.S on public data, with all that they leave in the memory -/
namespace NistP.Small.X86
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {F : Field} {t : List (Option Fn)} {d : Done} {D : Dump} {vs : List ℕ} {v i : ℕ}

theorem Planned.wide (hl : Loaded env p) {rs l} (h : wideUnits p F C.p C.n t rs l = some d) (ok : d.ok) (f : p.forSecrets (call p F { prog := [], consts := [], secret := true }).entry) (s : Sound C R X F t)
    (hr : ∀ r ∈ rs, r.Ok X (ideal C R) env p) : Planned env p C R X F d :=
  ⟨plan_sound hl h ok hr fun G g j tr _ _ i e => firstTest_sound (fun f r => s G g j.2 tr f r i) e, fun r h => by simpa only [call, h, Bool.not_true, Bool.false_and] using f⟩

omit rt in
theorem _root_.NistP.Small.Settled.performs {A g f} (h : Settled env p A g f) (s : g.secret = false) (lt : i < 100) : Performs env p A g i f :=
  let ⟨c, v, o, r, _⟩ := h
  ⟨c, .inr ⟨v, fun q => nomatch s ▸ q.1⟩, o, r, by omega⟩

omit rt in
theorem _root_.NistP.Small.Settled.call {A g f} (h : Settled env p A g f) {spec : List W → List W → Prop} (s : ∀ x, spec x (f x)) : PublicCall env p A g spec :=
  let ⟨c, v, o, r, _⟩ := h
  ⟨c, v.toR.mono (fun _ => id) fun x _ _ e => e ▸ s x, o, r⟩

theorem leavesOk_sound (hl : Loaded env p) {G g x} (hp : ∀ i x, G.pre i x) (k : d.Good X (ideal C R) G env p) (h : leavesOk p d g x) :
    Settled env p sysV g (x.2.eval G) ∧ ∀ i args k, .app i args k ∈ x.2.body → Means X (ideal C R) (G.fn i) k (d.means i) :=
  let ⟨_, h⟩ := foundOk_elim h
  Done.leaves_sound hl hp k h

/-- The run on public data keeps the promise of its program, and leaves nothing but words that are made of what it was given. -/
def Leaves (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop :=
  (D.run i).secret = false ∧ ∃ f, Settled env p sysV (call p F (D.run i)) f ∧ ∀ x, Promise C D X i x (f x) ∧ Computes C D R X i x (f x)

theorem Leaves.keeps (h : Leaves env p C R X F D i) : Keeps env p C X F D i :=
  let ⟨s, _, a, b⟩ := h
  (if_neg (by simp [s])).mpr (a.call fun x => (b x).1)

theorem Leaves.serves (h : Leaves env p C R X F D i) (lt : i < 100) : Serves env p sysV (call p F) C D R X i :=
  let ⟨s, f, a, b⟩ := h
  ⟨f, by rw [Dump.runOf, if_pos lt]; exact a.performs s lt, fun x => (b x).2⟩

theorem settledOk_sound (hl : Loaded env p) (P : Planned env p C R X F d) (ok : (D.paced v).Ok C R) (h : settledOk p F X.le d D (vs, i)) (hv : v ∈ vs) (lt : i < 100) :
    Leaves env p C R X F (D.paced v) i := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  unfold settledOk at h
  obtain ⟨f, h⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  have k := h.2 w hw
  rw [Dump.run_paced, ← e, ← Dump.run_paced] at k
  obtain ⟨a, M⟩ := leavesOk_sound hl hp g k
  have j := (judged_paced v ..).trans h.1.2
  exact ⟨by rw [Dump.run_paced]; exact h.1.1, _, a, fun x => ⟨judged_sound ok j M x, judged_computes lt j M x⟩⟩

theorem settledWriterOk_sound (hl : Loaded env p) (P : Planned env p C R X F d) (ok : D.Ok C R) (h : settledWriterOk p F X.le d D (vs, i)) :
    Prep.Stepped (fun l f => ∀ v ∈ vs, Settled env p sysV (call p F (writerRun (D.paced v) l)) f) C R X D (state D) (inState D) i := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  unfold settledWriterOk at h
  obtain ⟨l, h⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨hi, ne⟩, has⟩, w⟩, c1⟩, c2⟩ := h
  refine ⟨_, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x m => ⟨rfl, ?_⟩),
    fun x ι h a b ha hb e0 e1 e3 => ⟨fun ys r => onCurve_sound c2 r h ha hb e0 e1 e3, fun ys P r hP hF => writer_sound ok hi c1 r h ha hb e0 e1 e3 hP hF⟩⟩
  obtain ⟨f, e⟩ := has x m
  obtain ⟨a, b, z, -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 (show (x.1, f) ∈ plainFns l by simp [z])
  obtain ⟨e1, rfl⟩ := Prod.mk.inj ey
  have r (v l) : writerRun (D.paced v) l = { writerRun D l with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by unfold writerRun; rw [show state (D.paced v) = state D from rfl]
  have k (v) (hv : v ∈ vs) : leavesOk p d (call p F (writerRun (D.paced v) x.1)) y.2 := by
    obtain ⟨u, hu, k⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
    rw [r, k, ← r, ← e1]; exact w y hy u hu
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ ne
  rw [e]
  exact ⟨y.2.2.eval G, fun v hv => (leavesOk_sound hl hp g (k v hv)).1, fun z => ⟨_, G, z, fun _ _ => rfl, (leavesOk_sound hl hp g (k v hv)).2, rfl, rfl⟩⟩

theorem serves_paired (hl : Loaded env p) (P : Planned env p C R X F d) (a : (F.each secrets).all (caseOk p F X.le d D)) : ∀ v ∈ pacesOf 2, Serves env p sysV (call p F) C (D.paced v) R X 2 := fun _ hv =>
  let ⟨_, m, k⟩ := Field.each_paired a hv (by decide)
  caseOk_serves hl P k m (by omega)

theorem serves_digests (hl : Loaded env p) (P : Planned env p C R X F d) (c : (F.every (List.range (D.form.size + 1))).all (digestOk p F X.le d D)) :
    ∀ v ∈ pacesOf 2, ∀ n ≤ D.form.size, Serves env p sysV (call p F) C (D.paced v) R X (100 + n) := fun _ hv _ hn =>
  let ⟨_, m, k⟩ := Field.every_elim c hv (List.mem_range.2 (Nat.lt_succ_of_le hn))
  digestOk_serves hl P k m

theorem serves_all (hl : Loaded env p) (P : Planned env p C R X F d) (a : (F.each secrets).all (caseOk p F X.le d D)) (b : ∀ v < 16, ∀ i ∈ publics, Leaves env p C R X F (D.paced v) i)
    (c : (F.every (List.range (D.form.size + 1))).all (digestOk p F X.le d D)) : ∀ v < 16, ∀ i ∈ D.numbers, Serves env p sysV (call p F) C (D.paced v) R X i := by
  intro v hv i hi
  rcases List.mem_append.1 hi with h | h
  · have lt := List.mem_range.1 h
    by_cases z : i ∈ secrets
    · obtain ⟨vs, m, k⟩ := Field.each_elim a hv z
      exact caseOk_serves hl P k m (by omega)
    · exact (b v hv i ((by decide : ∀ i < 19, i ∉ secrets → i ∈ publics) i lt z)).serves (by omega)
  · obtain ⟨n, hn, rfl⟩ := List.mem_range'.1 h
    obtain ⟨vs, m, k⟩ := Field.every_elim c (v := v) (List.mem_append_left _ (List.mem_range.2 (by omega))) (List.mem_range.2 hn)
    exact (Nat.one_mul n).symm ▸ digestOk_serves hl P k m

variable (h : Prep.Stepped (fun l f => ∀ v ∈ vs, Settled env p sysV (call p F (writerRun (D.paced v) l)) f) C R X D (state D) (inState D) i)
include h

theorem built_stepped : Prep.Stepped (fun l f => ∀ v ∈ vs, Performs env p sysV (call p F (writerRun (D.paced v) l)) 0 f) C R X D (state D) (inState D) i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, a.imp fun _ _ ⟨w, f, s, l⟩ => ⟨w, f, fun v hv => (s v hv).performs rfl (by decide), l⟩, b⟩

theorem built_writes : Writes env p C R X F D vs i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, a.imp fun _ _ ⟨w, _, s, l⟩ => ⟨w, fun v hv => (s v hv).call l⟩, b⟩

end NistP.Small.X86
