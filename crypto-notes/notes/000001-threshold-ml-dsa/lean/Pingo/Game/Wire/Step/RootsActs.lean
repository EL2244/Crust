import Pingo.Game.Wire.Step.RootsAmid
import Pingo.Game.Wire.Tables
import Pingo.Game.Wire.Real
import Pingo.Game.Wire.Frame.Order

/-! # Pingo: the calls of the vault in step 3 -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}
open Ctx

/-- What holds inside step 3, after the calls for the turns `K` and the attempts `V`. -/
structure Rooting (X : Ctx Γ) (h : Ghost Γ) (c : Config (scheme Γ)) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (pid : Dig) (d : Desk Γ)
    (K : Set (Place Γ)) (V : Serial → Serial → Prop) (v : Vault Γ) (w : Ideal Γ) (s : Mir Γ) (L : Rec Γ) : Prop where
  amid : Amid X h c n Y j (.started pid) s L
  owner : h.owner pid j = some n
  layout : s.ledger.layout pid = some Y
  desk : s.book.desk (Y.S j) = d
  ideal : w = s.ideal
  made : ∀ x, s.ledger.Has x → Ledger.about s.ledger x = some (pid, j) →
    (∃ t ∈ K, x = .kappa pid t j) ∨ ∃ b k, V b k ∧ x = .leaf pid b k j
  vault : ∀ b k, v.att b k = s.truth.att pid b k j
/-- Masked values of `κ` and digests of leaves stay. -/
structure Onward (s s' : Mir Γ) : Prop where
  kappa : ∀ p n j κ, s.ledger.got (.kappa p n j) = some κ → s'.ledger.got (.kappa p n j) = some κ
  leaf : ∀ p b k j, s.ledger.Has (.leaf p b k j) → s'.ledger.Has (.leaf p b k j) ∧ s'.book.leaf p b k j = s.book.leaf p b k j
theorem Onward.refl (s : Mir Γ) : Onward s s := ⟨fun _ _ _ _ => id, fun _ _ _ _ e => ⟨e, rfl⟩⟩
theorem Onward.trans {s s' s'' : Mir Γ} (a : Onward s s') (b : Onward s' s'') : Onward s s'' :=
  ⟨fun _ _ _ _ e => b.kappa _ _ _ _ (a.kappa _ _ _ _ e), fun _ _ _ _ e =>
    ⟨(b.leaf _ _ _ _ (a.leaf _ _ _ _ e).1).1, (b.leaf _ _ _ _ (a.leaf _ _ _ _ e).1).2.trans (a.leaf _ _ _ _ e).2⟩⟩
theorem Onward.leaves {s s' : Mir Γ} (a : Onward s s') {Y j pid b x} (l : Leaves s Y j pid b x) : Leaves s' Y j pid b x :=
  ⟨l.1, fun k hk => ⟨(a.leaf _ _ _ _ (l.2 k hk).1).1, (l.2 k hk).2.trans (a.leaf _ _ _ _ (l.2 k hk).1).2.symm⟩⟩
theorem Quiet.onward {C} {s s' : Mir Γ} {L L'} (q : Quiet C s L s' L') : Onward s s' :=
  ⟨fun _ _ _ _ e => (q.got id).trans e, fun _ _ _ _ e => ⟨(q.has id).2 e, by rw [q.book]⟩⟩
theorem tree_pub (g : Table Γ) (pid b i leaf) (d p : ℕ) : ∃ a l, Pub g (tree (nodeOf (Γ := Γ) pid b i) leaf d p) a l := by
  induction d generalizing p with
  | zero => exact ⟨_, _, .pure _⟩
  | succ d ih =>
    obtain ⟨_, _, u⟩ := ih (2 * p); obtain ⟨_, _, u'⟩ := ih (2 * p + 1)
    exact ⟨_, _, u.bind (u'.bind (.dig _))⟩

namespace Rooting
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {pid : Dig} {d : Desk Γ}
  {K K' : Set (Place Γ)} {V V' : Serial → Serial → Prop} {v v' : Vault Γ} {w : Ideal Γ} {s s' : Mir Γ} {L L' : Rec Γ}
  {y : Option (In Γ)} {u : Stage Γ} {msg : Bytes} (R : Rooting X h c n Y j pid d K V v w s L)
include R
theorem mono (k : K ⊆ K') (e : ∀ b k, V b k → V' b k) : Rooting X h c n Y j pid d K' V' v w s L :=
  { R with made := fun x a b => (R.made x a b).imp (fun ⟨t, m, r⟩ => ⟨t, k m, r⟩) fun ⟨b, k, m, r⟩ => ⟨b, k, e b k m, r⟩ }
theorem held : X.Held h s L := ⟨R.amid.fine, R.amid.tabs, R.amid.names⟩
/-- An allowed call of step 3, and quiet changes after it. -/
theorem add (hu : Unmoved) {x : Inner Γ} {a att leaf} (E : rootCall x) (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick x)
    (new : (∃ p, x = .coins p) ∨ (∃ t ∈ K', x = .kappa pid t j) ∨ ∃ b k, V' b k ∧ x = .leaf pid b k j) (t : TrueCoins s x a)
    (k : K ⊆ K') (e : ∀ b k, V b k → V' b k) (kept : ∀ p b k j, ∀ u ∈ s.truth.att p b k j, u ∈ att p b k j)
    (far : ∀ p b k j', (p, j') ≠ (pid, j) → att p b k j' = s.truth.att p b k j')
    (same : ∀ p b k j, s.ledger.Has (.leaf p b k j) → leaf p b k j = s.book.leaf p b k j) (vault : ∀ b k, v'.att b k = att pid b k j)
    (q : Quiet X.C (s.add x a att leaf) L s' L') (f : ¬ s'.truth.bad) (T : Tabs X.g X.C X.p.key s' L') :
    Rooting X h c n Y j pid d K' V' v' w s' L' ∧ Onward s s' := by
  have at' : ∀ y ∈ Ledger.about s.ledger x, y = (pid, j) := by
    rcases new with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rintro _ ⟨⟩ <;> rfl
  refine ⟨⟨⟨(R.amid.toApart.add E ok R.owner R.layout at' t kept far same).quiet hu q, f, T⟩, R.owner,
    (congrFun q.layout pid).trans ((congrFun E.layout pid).trans R.layout), (congrFun q.desk_eq _).trans R.desk, R.ideal.trans q.ideal.symm,
    fun z hz az => ?_, fun b k => by rw [vault, q.att]; rfl⟩, Onward.trans ⟨fun _ _ _ _ => kappa_kept ok, fun _ _ _ _ e => ⟨e.cons, same _ _ _ _ e⟩⟩ q.onward⟩
  have nt : ¬ tries z := fun t => by cases z <;> first | exact t | cases az
  rw [q.about] at az
  rcases Ledger.has_cons.1 ((q.has nt).1 hz) with rfl | hz
  · rcases new with ⟨_, rfl⟩ | new
    · cases az
    · exact new
  · exact (R.mono k e).made z hz (E.about _ ▸ az)
theorem quiet (hu : Unmoved) (q : Quiet X.C s L s' L') (H : X.Held h s' L') : Rooting X h c n Y j pid d K V v w s' L' := by
  refine ⟨⟨R.amid.toApart.quiet hu q, H.fine, H.tabs⟩, R.owner, q.layout ▸ R.layout, (congrFun q.desk_eq _).trans R.desk,
    R.ideal.trans q.ideal.symm, fun z hz az => ?_, q.att ▸ R.vault⟩
  have nt : ¬ tries z := fun t => by cases z <;> first | exact t | cases az
  exact R.made z ((q.has nt).1 hz) (q.about ▸ az)
theorem kappa (hu : Unmoved) {t : Place Γ} (new : t ∉ K) (uses : Y.Uses t) (busy : Γ.Active t j) :
    X.Runs Y j y u msg (act (.kappa pid t)) v w s L fun κ v' w' s' L' =>
      Rooting X h c n Y j pid d (insert t K) V v' w' s' L' ∧ Onward s s' ∧ s'.ledger.got (.kappa pid t j) = some κ := by
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.kappa pid t j) := by
    refine ⟨fun e => ?_, Y, R.layout, R.amid.honest, uses, busy⟩
    rcases R.made _ e rfl with ⟨_, m, e⟩ | ⟨_, _, _, e⟩ <;> cases e
    exact new m
  refine Runs.act_sure (X.real_kappa ..) (Tri.inner_sure ok trivial rfl ⟨by rw [R.layout, R.ideal]; rfl, ?_⟩)
  have T := tabs_add (a := (s.ledger.layout pid).elim 0 fun L t' => (X.part (L.S j) (L.team t)).kappa t' +
    value (without j (piecesAt s.truth.tapes L (.kappa pid t (L.S j) t')))) (x := .kappa pid t j) trivial R.amid.tabs nofun
  obtain ⟨a, b⟩ := R.add (K' := insert t K) hu (x := .kappa pid t j) trivial ok (.inr (.inl ⟨t, .inl rfl, rfl⟩)) nofun (Set.subset_insert ..)
    (fun _ _ => id) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) R.vault .refl R.amid.fine T
  exact ⟨a, b, Ledger.got_hit⟩
theorem tree (hc : Calls) (hu : Unmoved) (b leaf e p) : X.Runs Y j y u msg (tree (nodeOf pid b (Y.S j)) leaf e p) v w s L
    fun _ v' w' s' L' => Rooting X h c n Y j pid d K V v' w' s' L' ∧ Onward s s' :=
  let ⟨_, _, pub⟩ := tree_pub X.g pid b (Y.S j) leaf e p
  Runs.pub hc hu pub R.held (.inl R.amid.shut) fun _ _ H q _ => ⟨R.quiet hu q H, q.onward⟩
theorem leaf (hu : Unmoved) {b k : Serial} (new : ¬ V b k) (hb : b < Y.blocks) (busy : Γ.Active b j) (hk : k < Y.size) :
    X.Runs Y j y u msg (act (.leaf pid b k)) v w s L fun x v' w' s' L' =>
      Rooting X h c n Y j pid d K (fun b' k' => V b' k' ∨ (b', k') = (b, k)) v' w' s' L' ∧ Onward s s' ∧
      s'.ledger.Has (.leaf pid b k j) ∧ x = s'.book.leaf pid b k j := by
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.leaf pid b k j) := by
    refine ⟨fun e => ?_, Y, R.layout, R.amid.honest, hb, busy, hk⟩
    rcases R.made _ e rfl with ⟨_, m, e⟩ | ⟨_, _, m, e⟩ <;> cases e
    exact new m
  have none : s.truth.att pid b k j = none := by_contra fun e => ok.1 ((R.amid.tabs.att ..).1 e)
  let p : PMF (Secret Γ) := Γ.draws.fix.bind fun a => (Common.unif Salt).map fun salt => { leaf := a.1, salt, held := a.2 }
  have e : M.run X.g (M.inner X.C X.p.key X.part (.leaf pid b k j)) s L = p.map fun x =>
      (((), { s with truth := s.truth.put pid b k j x, ledger := ⟨.leaf pid b k j, ()⟩ :: s.ledger }), L) := by
    rw [M.run_straight _ _ ok trivial, Game.truth, hashed_seq, hashed_sample, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [comp, hashed_seq, hashed_sample, hashed_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp]
    rfl
  have e' : X.real (Y.S j) (v.answer X.p.key.1.2 (X.part (Y.S j)) Y j (.leaf pid b k)) w = p.bind fun x => .pure
      ((X.g (.other (.digest (.leaf pid b k (Y.S j) x.salt (maskedLeaf w.tapes Y pid b j x)))), v.put b k x), w) := by
    rw [X.real_leaf, PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_map]; rfl
  refine Runs.act ?_
  rw [e']
  refine Both.shared e fun x _ => Both.of_tri (Tri.bind (Tri.again (P := onLeaf pid b k (Y.S j)) R.amid.tabs.once fun s₂ A => Tri.get_seq ?_)
    fun _ => .seq .get fun _ => .seq (.option (.draw _) fun _ => .mint _) fun _ => inferInstance)
  have q := A.quiet L
  have here : s₂.truth.att pid b k j = some x := by rw [q.att]; exact if_pos rfl
  have tapes : s₂.truth.tapes = w.tapes := by rw [q.tapes, R.ideal]; rfl
  dsimp only
  rw [here]
  refine Tri.bind (Tri.mint A.fine (Tri.change_seq (Tri.pure ⟨by rw [tapes]; rfl, ?_⟩)))
  have T := R.amid.tabs.on_leaf (z := .leaf pid b k (Y.S j) x.salt (maskedLeaf s₂.truth.tapes Y pid b j x)) R.amid.names.legal ok R.layout
    (by rfl) (by rfl) (by rfl) A (by rw [q.tapes]; rfl)
  have hv b' k' : (v.put b k x).att b' k' = (s.truth.put pid b k j x).att pid b' k' j := by
    simp only [Vault.put, Truth.put, update_apply, Prod.mk.injEq, true_and, and_true, ← R.vault]
    split_ifs <;> simp_all [update_apply]
  let f : Dig → Serial → Serial → Place Γ → Dig := fun p b' k' l => if (p, b', k', l) = (pid, b, k, j) then
    X.g (.other (.digest (.leaf pid b k (Y.S j) x.salt (maskedLeaf s₂.truth.tapes Y pid b j x)))) else s₂.book.leaf p b' k' l
  obtain ⟨a, o⟩ := R.add (s' := { s₂ with book := { s₂.book with leaf := f } }) (leaf := f) (K' := K) (V' := fun b' k' => V b' k' ∨ (b', k') = (b, k)) (v' := v.put b k x) hu (x := .leaf pid b k j) (a := ())
    (att := (s.truth.put pid b k j x).att) trivial ok (.inr (.inr ⟨b, k, .inr rfl, rfl⟩)) nofun subset_rfl (fun _ _ => .inl)
    (fun p b' k' j' u hu => (if_neg fun e => by cases e; cases none.symm.trans hu).trans hu)
    (fun p b' k' j' e => if_neg fun e' => by cases e'; exact e rfl)
    (fun p b' k' j' e => (if_neg fun e' => by cases e'; exact ok.1 e).trans (by rw [q.book])) hv
    ⟨List.suffix_cons _ _, q.table, congrArg (fun B : Book Γ => { B with leaf := f }) q.book, q.ledger, q.reads, q.foul, q.truth⟩ A.fine T
  exact ⟨a, o, (q.has id).2 (Ledger.has_cons.2 (.inl rfl)), (if_pos rfl).symm⟩
end Rooting
end Pingo.Game
