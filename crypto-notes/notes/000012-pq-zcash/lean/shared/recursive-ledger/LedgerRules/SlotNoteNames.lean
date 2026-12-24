import LedgerRules.PrivacyNoteNames
import LedgerRules.SlotNaturality
import LedgerRules.CoalitionKnowledgeLemmas
/-! Names of notes along a plain run. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p : KP P Hs accts roles} {h k : Nat} {u v : KW p}
theorem upto_from (I : KW p → Prop) (st : ∀ j u m v e, At p j u m v e → I u → I v) (a : Upto p k u) (i : I u) :
    ∀ d v, k + d ≤ p.ms.length → Upto p (k + d) v → I v
  | 0, _, _, b => a.eq b ▸ i
  | d + 1, _, l, b => let ⟨x, m, v, e, t⟩ := at_of (k := k + d) l; t.post.eq b ▸ st _ x m v e t (upto_from I st a i d x (by omega) t.pre)
theorem Upto.below (a : Upto p k u) : Le u p.w := let ⟨_, r⟩ := a.top; (run_ok (run_inv a) r).1.le
theorem seal_K (a : Upto p k u) {n} (m : n ∈ u.nodes) {y} (q : y ∈ n.exec) : ∀ s ∈ y.mv.outs ++ y.mv.chg, Der (· ∈ u.K) s.1 := by
  obtain ⟨_, ls, w⟩ := (run_inv a).wch m
  obtain ⟨l, ml, q⟩ := w.mem_exec.1 q
  obtain ⟨t, mt, rfl⟩ := mem_map.1 q
  obtain ⟨z, mz, rfl⟩ := mem_map.1 mt
  obtain ⟨b, mb, mz'⟩ := mem_flatten.1 mz
  have : DQ (Der (· ∈ u.K)) (dl dPack l.blk) := fun x e => .base (chain_K a n m _ (w.chain_eq ▸ mem_map_of_mem ml) x e)
  exact seals closedV (dq_pack.1 (dq_dl.1 this b mb) z mz').1
variable (g : ∀ e ∈ p.w.ev, pe e = true)
include g
theorem note_up (a : Upto p k u) {i n} (e : noteAt u i = some n) : noteAt p.w i = some n := by
  cases i with
  | got => exact pre_get a.below.got e
  | chg r f =>
    obtain ⟨x, s, t⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, y⟩ := a.below.closed r x s (LedgerRules.ite_some t).1
    exact Option.bind_eq_some_iff.2 ⟨_, y, t⟩
  | out r i =>
    obtain ⟨x, s, t⟩ := Option.bind_eq_some_iff.1 e
    cases c : x.closed
    · obtain ⟨_, z⟩ := a.top
      obtain ⟨y, q, rfl | ⟨_, _, _, o, _⟩⟩ := grew_run z g s c
      · exact Option.bind_eq_some_iff.2 ⟨_, q, t⟩
      · have : y.outs = x.outs := o.trans ((map_congr_left fun z _ => Option.map_id').trans (map_id' _))
        exact Option.bind_eq_some_iff.2 ⟨_, q, this ▸ t⟩
    · obtain ⟨_, _, y⟩ := a.below.closed r x s c
      exact Option.bind_eq_some_iff.2 ⟨_, y, t⟩
theorem ref_ok (a : Upto p k u) : ∀ y ∈ u.names, ∀ ρ, y.ref = some ρ → ∃ n : Note Term, noteAt p.w ρ = some n ∧ n.cm (symOps p.lt) = y.nid := by
  refine upto_ind (fun u => ∀ y ∈ u.names, ∀ ρ, y.ref = some ρ → ∃ n : Note Term, noteAt p.w ρ = some n ∧ n.cm (symOps p.lt) = y.nid)
    nofun (fun _ u _ v _ b i => ?_) a
  obtain ⟨xs, e, o, _⟩ := b.grow.names
  rw [e]
  refine nameS_ok (fun y x s t q ρ e => ?_) _ _ (fun x m ρ e => let ⟨n, s, t⟩ := (o x m).ref ρ e; ⟨n, note_up g b.post s, t⟩) i
  cases z : y.ref with
  | none => exact q ▸ t ρ (by simpa [z] using e)
  | some => exact s ρ (by simpa [z] using e)
/-- a delivered note is no honest plan's, and its class is its own number -/
theorem deliver_at {b tip y} {n : Note Term} (a : At p k u (.deliver b n tip) v (.deliver b y tip)) : n.cm (symOps p.lt) ∈ nids v ∧
    ¬ Hsrc v (n.cm (symOps p.lt)) ∧ y.cls = v.names.findIdx (·.nid == n.cm (symOps p.lt)) ∧
    Hnote v (n.cm (symOps p.lt)) ∧ ∀ n' : Note Term, Hnote v (n'.cm (symOps p.lt)) → n'.pk = n.pk → n'.rcm = n.rcm → n'.psi = n.psi → n' = n := by
  obtain ⟨xs, e, _, _, d⟩ := a.grow.names
  obtain ⟨ys, rfl, ev⟩ := d _ _ _ rfl
  replace e : v.names = ((u.nameS ys).nameS [_]).names := e.trans foldl_append
  cases ev.symm.trans a.ev.2.1
  have o := nids_one (w := u.nameS ys) ⟨n.cm (symOps p.lt), some n, none, some (.got u.got.length)⟩
  have m : n.cm (symOps p.lt) ∈ nids v := by unfold nids; rw [e]; exact o.2.1
  have l : v.names.findIdx (·.nid == n.cm (symOps p.lt)) < v.names.length :=
    let ⟨z, s, t⟩ := mem_map.1 m; findIdx_lt_length.2 ⟨z, s, beq_iff_eq.2 t⟩
  have z1 := beq_iff_eq.1 (findIdx_getElem (w := l))
  have z2 := o.2.2.2 _ (e ▸ getElem_mem l) z1
  obtain ⟨n', z3⟩ := Option.isSome_iff_exists.1 (z2.1 rfl)
  obtain ⟨ρ, z4⟩ := Option.isSome_iff_exists.1 (z2.2 rfl)
  have q := a.pe g
  have sv1 : (sv (c := designH P Hs Term (symOps p.lt)) n).1 = n.cm (symOps p.lt) := rfl
  simp only [pe, nm, nmS, sv1, getElem?_eq_getElem l, Option.bind_some, z3, z4, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at q ⊢
  refine ⟨m, fun s => (by have := s.2 _ (getElem_mem l) z1; rw [q.1.2] at this; cases this), ?_⟩
  generalize x : findIdx? _ _ = j at q ⊢
  cases j with
  | none =>
    refine ⟨rfl, ⟨m, fun y my q => (o.2.2.2 y (e ▸ my) q).imp (· rfl) (· rfl)⟩, fun n2 ⟨s, t⟩ e1 e2 e3 => Classical.byContradiction fun ne => ?_⟩
    obtain ⟨z, mz, ez⟩ := mem_map.1 s
    obtain ⟨n3, e4⟩ := Option.isSome_iff_exists.1 (t z mz ez).1
    have nm := (run_inv a.post).name
    cases cm_inj (p := p) (((nm z mz).nid _ e4).trans ez)
    cases cm_inj (p := p) (((nm _ (getElem_mem l)).nid _ z3).trans z1)
    refine Bool.false_ne_true ((findIdx?_eq_none_iff.1 x z mz).symm.trans (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 fun q => ne (cm_inj (p := p) (ez.symm.trans q)), (t z mz ez).2⟩, ?_⟩))
    rw [e4]; exact beq_iff_eq.2 (show hT DomainTagNumber.dig [n2.rcm, n2.psi] = hT DomainTagNumber.dig [n.rcm, n.psi] by rw [e2, e3])
  | some j =>
    obtain ⟨lj, x, _⟩ := findIdx?_eq_some_iff_getElem.1 x
    have q2 := q.2
    rw [Option.getD_some, getElem?_eq_getElem lj, Option.bind_some] at q2
    obtain ⟨_, s, t⟩ := ref_ok g a.post _ (getElem_mem lj) _ q2
    obtain ⟨_, s', t'⟩ := ref_ok g a.post _ (getElem_mem l) _ z4
    cases s.symm.trans s'
    exact absurd (t.symm.trans (t'.trans z1)) (bne_iff_ne.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 x).1).1)
end LedgerRules.Criterion.PlanWorlds
