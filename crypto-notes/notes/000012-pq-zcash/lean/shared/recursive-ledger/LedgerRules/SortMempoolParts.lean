import LedgerRules.PoolPackNodeChecks
import LedgerRules.SortGrid
/-! The mempool view of the node, whole or partial, on honest runs. -/
namespace LedgerRules.Pool
/-- L0 and the row of parts, read on the run followed by a lone send of each wallet proof inside a shown pack -/
def parts (g : CoreLeakView.Dial) (τ : List Ev → List Nat) (L0 : Leak) : Leak := fun C x => let y := ex τ C x; .cons (L0 C y) (.list (y.map fun e => rowD (rowE g C y e)))
end LedgerRules.Pool
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim Pool List PaymentKeys
variable {g : CoreLeakView.Dial} {τ : List Ev → List Nat}
theorem lv_leaf {c : Core Term} {E keep u a b d i f h j} : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → .prove u a b d i f h j ∈ w.ev → lvs keep w.ev u ⊆ [u]
  | [], _, r => by cases r; exact nofun
  | m :: ms, w, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨v, ru, s⟩ := bind_some r
    obtain ⟨e, _, ev, _, t⟩ := TwoOrders.step_said s
    rw [ev]; intro q; have ih := fun n => lv_leaf (keep := keep) ms ru ((mem_cons.1 q).resolve_left n)
    cases e with
    | prove => simp only [lvs]; split; subst_vars; split <;> simp; next n => exact ih fun e => by cases e; exact n rfl
    | agg =>
      have k := t.kind; cases m <;> cases k; cases t
      rw [lvs, if_neg (Nat.ne_of_lt (pv_lt ms ru _ _ _ _ _ _ _ _ ((mem_cons.1 q).resolve_left nofun)))]; exact ih nofun
    | _ => exact ih nofun
theorem run_send (x u l) : let s := CoreLeakView.run g (x ++ [.send u l]); s.t.nodes = (CoreLeakView.run g x).t.nodes ∧ CoreLeakView.ents s = CoreLeakView.ents (CoreLeakView.run g x) := by
  simp only [CoreLeakView.run, foldl_append, foldl_cons, foldl_nil, CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> exact ⟨rfl, rfl⟩
theorem add_sends {l} : ∀ (T : List Nat) x, (inPool g x = true → inPool g (x ++ T.map (.send · l)) = true) ∧ leaves g (x ++ T.map (.send · l)) = leaves g x
  | [], _ => by simp
  | u :: T, x => by
    have ih := add_sends (l := l) T (x ++ [.send u l]); have r := run_send (g := g) x u l
    rw [append_assoc] at ih
    refine ⟨fun h => ih.1 ?_, ih.2.trans (by unfold Pool.leaves keepK; rw [r.2, reverse_append]; rfl)⟩
    simp only [inPool, inPas, pasv, noHk, zipIdx_append, all_append, Bool.and_eq_true, reverse_append] at h ⊢
    refine ⟨⟨⟨⟨⟨h.1.1.1.1, rfl⟩, h.1.1.1.2, rfl⟩, by unfold noTwin; rw [r.1]; exact h.1.1.2⟩, all_eq_true.2 fun y m => ?_, by simp [h.1.1.2, Ev.req, setOk]⟩, h.2⟩
    have := all_eq_true.1 h.1.2 y m
    rwa [take_append_of_le_length (Nat.le_of_lt (by simpa using snd_lt_of_mem_zipIdx m))]
theorem ex_in {D accts roles} (li : Lists g roles τ) (p : Play D accts roles) (h : inPool g p.x = true) : cls g roles (inPool g) (ex τ roles p.x) = true := by
  have a := add_sends (g := g) (l := roles) (τ p.x) p.x
  refine Bool.and_eq_true_iff.2 ⟨a.1 h, all_eq_true.2 fun e m => ?_⟩
  cases e with
  | send v l =>
    refine Bool.or_eq_true_iff.2 ((Bool.eq_false_or_eq_true (l.any roles.contains)).symm.imp (by intro q; rw [q]; rfl) fun s => all_eq_true.2 fun u q => ?_)
    rw [ex, a.2] at q
    have c : roles.any roles.contains = true := let ⟨y, _, k⟩ := any_eq_true.1 s; any_eq_true.2 ⟨y, contains_iff_mem.1 k, k⟩
    refine any_eq_true.2 ⟨.send u roles, mem_append_right _ (mem_map_of_mem ?_), by simp only [sendE, beq_self_eq_true, c, Bool.and_self]⟩
    rcases mem_append.1 m with m | m
    · exact (li _ _).2 (mem_flatMap.2 ⟨_, m, by simp only [s, ite_true]; exact q⟩)
    · obtain ⟨_, n, e⟩ := mem_map.1 m; cases e
      obtain ⟨e, _, k⟩ := mem_flatMap.1 ((li _ _).1 n)
      (repeat' split at k) <;> try cases k
      obtain ⟨_, _, _, _, _, _, _, k⟩ := lvs_pv k; rw [Pool.leaves] at q; simp only [Play.x, reverse_reverse] at k q
      cases mem_singleton.1 (lv_leaf p.ms.reverse (by rw [reverse_reverse]; exact p.ok) k q); exact n
  | _ => rfl
theorem parts_inv {L0 C x y} (h : LeakEq (parts g τ L0 C x) (parts g τ L0 C y)) : (ex τ C x).length = (ex τ C y).length ∧ Rows g C (ex τ C x) (ex τ C y) ∧
    ∃ ρ, Bij ρ ∧ DM ρ (L0 C (ex τ C x)) (L0 C (ex τ C y)) := by
  obtain ⟨ρ, b, m⟩ := dm_iso h; obtain ⟨m, r⟩ := Priv.TallyMatch.dm_cons.1 m
  exact ⟨by simpa using (lr_all2 (dm_list r)).1, rows_eq r, ρ, b, m⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges.PoolPartsShown LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) [Lives P two R] (em : Bool) (mde : Mode) (a : List Acct) (C : List Role)
/-- the sorting core with parts, and the node -/
def Pools (P : Par) (two : Bool) (R : Nat) (em : Bool) (mde : Mode) (B : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop :=
  AllAt (designPS P two R none) mde B L a C ∧ AllAt (node P (hGap P two R) em none) mde (cook em B) L a C
include d
theorem to_node {B L} (s : ∀ x, B x = true → inPool (dialOf P two R) x = true) (h : AllAt (designPS P two R none) mde B L a C) : Pools P two R em mde B L a C :=
  have m := HonestNode.sim (em := em) (R := R) d.ok d.vt d.lag
  have n : ∀ {D} {p : Play D a C}, p.good mde B = true → HonestTransfer.hon p.x = true := fun g =>
    Bool.and_eq_true_iff.2 ((twins_Q R d.ok d.vt d.lag d.win mde).cls _ (s _ (Bool.and_eq_true_iff.1 g).2)).2.symm
  ⟨h, ⟨HonestNode.priv_S m n h.1.1, HonestNode.count_S m n h.1.2⟩, HonestNode.whole_S m n h.2⟩
/-- each part also shown alone: the design's leak and the row of places -/
theorem pool_rooted (adm : List Ev → Bool) : let g := dialOf P two R
    Pools P two R em mde (fun x => (adm x && inPool g x) && Pool.rooted g C x) (Pool.leakP g) a C :=
  to_node d R em mde a C (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1.2) (pool_view d R mde adm a C)
variable {τ} (li : Pool.Lists (dialOf P two R) C τ)
include li
theorem part_of {B L0} (s : ∀ x, B x = true → inPool (dialOf P two R) x = true) (k : let g := dialOf P two R; ∀ x y, B x = true → B y = true →
    LeakEq (Pool.parts g τ L0 C x) (Pool.parts g τ L0 C y) → HK g C (Pool.ex τ C x) (Pool.ex τ C y)) : Pools P two R em mde B (Pool.parts (dialOf P two R) τ L0) a C :=
  to_node d R em mde a C s (HonestTransfer.part li (HonestTransfer.sim d.ok d.vt d.lag) (rerun_K d.ok d.vt d.lag R) (dial_ok d.ok d.vt R) (twins_Q R d.ok d.vt d.lag d.win mde)
    (fun p h => ⟨s _ h, HonestTransfer.ex_in li p (s _ h)⟩) (fun x y u v l => ⟨(HonestTransfer.parts_inv l).1, k x y u v l, (HonestTransfer.parts_inv l).2.1⟩) d.vt)
/-- Any view of the pool, all of inPool: both privacy clauses, Count and whole runs under the design's leak of the run in which each shown part is also sent alone,
    in any order τ (so two runs are covered if their leaks agree in some orders; τ = Pool.tl g C is one) -/
theorem pool_partial (adm : List Ev → Bool) : let g := dialOf P two R
    Pools P two R em mde (fun x => adm x && inPool g x) (Pool.parts g τ (leakK g)) a C :=
  part_of d R em mde a C li (fun _ h => (Bool.and_eq_true_iff.1 h).2) fun _ _ _ _ l => (HonestTransfer.leak_inv ⟨rfl, rfl, fun _ => rfl⟩ l).1
/-- the same under L0 of that run, when its anchors follow a rule F (first anchors too) -/
theorem pool_partial_base (f F dc) : let g := dialOf P two R
    Pools P two R em mde (fun x => inPool g x && corBase g dc (Pool.ex τ C x) && policy f F g dc C (Pool.ex τ C x)) (Pool.parts g τ (leakBaseD dc)) a C := by
  intro g; have an := @Bool.and_eq_true_iff
  refine part_of d R em mde a C li (fun _ h => (an.1 (an.1 h).1).1) fun x y u v l => ?_
  obtain ⟨n, _, _, b, m⟩ := HonestTransfer.parts_inv l; obtain ⟨_, B, h⟩ := dm_unnumber b m
  have pv := fun {x} h => ((twins_Q R d.ok d.vt d.lag d.win mde).cls _ ((HonestTransfer.add_sends (l := C) (τ x) x).1 h)).2.2
  simp only [policy, Bool.and_eq_true] at u v
  have z : ∀ {x}, noAsk g C x = true → (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} n => by
    refine List.eq_replicate_iff.2 ⟨?_, List.forall_mem_map.2 fun z u => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 n z u)⟩
    have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
  exact hk_of_R ⟨rfl, rfl, fun _ => rfl⟩ (cor_ex u.1.2 _).1 (cor_ex v.1.2 _).1 (hbit_pasv (pv u.1.1) (pv v.1.1) n) B (dm_ruled u.2.2 v.2.2 h) u.2.1.2 v.2.1.2
    (cor_ex u.1.2 _).2 (cor_ex v.1.2 _).2 (by rw [z u.2.1.1, z v.2.1.1, n])
end LedgerRules.Sort
#print axioms LedgerRules.Sort.pool_rooted
#print axioms LedgerRules.Sort.pool_partial
#print axioms LedgerRules.Sort.pool_partial_base
