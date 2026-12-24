import DigestLedgerStamps.BranchUpgrades
import DigestLedgerStamps.EvidenceExists
import DigestLedgerStamps.StampValidator
import LedgerRules.NativeAcceptance
/-! The pruned validator and the validator on stamps across upgrades. Each height t has its own environment Cs t: circuits, kind, depth of the note tree, prices and subsidy. The hash keys, the commitments' matrix and the number c of shard digits stay. As in UReach, the rule on anchors enters only as "h and t have one depth". A branch with pruning off is a stretch with no items (native_upgrades). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf ClearedLeafRows
variable {C C' : CEnv} {Cs : Nat → CEnv} {c : Nat}
theorem Same.eR (h : Same C C') : ∀ f i L, R C.G f i L = R C'.G f i L
  | 0, _, _ => by simp only [R, hL, h.eH]
  | f+1, i, L => by simp only [R, hL, oct, hN, h.eH, h.eR f]
theorem Same.eZl (h : Same C C') : Zl C.G = Zl C'.G := by simp only [Zl, hL, h.eH]
theorem SI.tr (h : Same C C') {x L} (I : SI C c x L) : SI C' c x L :=
  have e : RR C c = RR C' c := funext (h.eR _ _); ⟨I.win, I.le, e ▸ I.root, e ▸ I.kept⟩

variable (Cs c) in
/-- QReach, with the environment of the current height in each step -/
inductive QUReach : CLed → CQ → List Qy → Prop → Prop
  | init : QUReach {} (fun _ => { root := Zl (Cs 0).G }) [] (Zl (Cs 0).G = Z)
  | tx {s q l B} (t : CTx) (E : Nat → CE) : QUReach s q l B → (Cs t.h).depth = (Cs s.ctx.length).depth → Passes (Cs s.ctx.length) c s q t E →
      QUReach (capply (Cs s.ctx.length) s (.tx t)) (fun a => { q a with win := (q a).win ++ (logOf c a t.nfs).map (·, s.ctx.length) })
        (l ++ evQ (Cs s.ctx.length) s (.tx t)) (B ∨ QEsc (Cs s.ctx.length) c s.filed t (s.c t.h) E 0 t.cells)
  | openOnly {s q l B} (a b) : QUReach s q l B → CCore (Cs s.ctx.length) s (.openOnly a b) →
      QUReach (capply (Cs s.ctx.length) s (.openOnly a b)) q (l ++ evQ (Cs s.ctx.length) s (.openOnly a b)) B
  | item {s q l B} (it : CItem) : QUReach s q l B → ItemOK (Cs s.ctx.length) c s.ctx.length (q it.s) it →
      QUReach s (fun a => if a = it.s then { q a with F := (q a).F + it.n, root := it.rt' } else q a) l
        (B ∨ ItemEsc (Cs s.ctx.length) c (logOf c it.s s.filed) (q it.s) it)
  | close {s q l B} (m x lay b cl) : QUReach s q l B → CCore (Cs s.ctx.length) s (.close m x lay b cl) →
      QUReach (capply (Cs s.ctx.length) s (.close m x lay b cl)) (fun a => (q a).close s.ctx.length) (l ++ evQ (Cs s.ctx.length) s (.close m x lay b cl)) B
/-- A chain of one branch is a chain of every schedule that starts with that branch and has not yet left it. -/
theorem QUReach.of {s q l B} (r : QReach C c s q l B) (e : ∀ t ≤ s.ctx.length, Cs t = C) : QUReach Cs c s q l B := by
  induction r with
  | init => rw [← e 0 (Nat.zero_le _)]; exact .init
  | @tx s _ _ _ t E _ a b ih =>
    have k := e s.ctx.length (Nat.le_refl _)
    have := QUReach.tx t E (ih e) (by rw [k, e t.h (by have := a.2.2.2.1; show t.h ≤ s.ctx.length; omega)]) (by rw [k]; exact ⟨a, b⟩)
    rwa [k] at this
  | @openOnly s _ _ _ a b _ x ih =>
    have k := e s.ctx.length (Nat.le_refl _)
    have := QUReach.openOnly a b (ih e) (by rw [k]; exact x)
    rwa [k] at this
  | @item s _ _ _ it _ a ih =>
    have k := e s.ctx.length (Nat.le_refl _)
    have := QUReach.item it (ih e) (by rw [k]; exact a)
    rwa [k] at this
  | @close s _ _ _ m x lay b cl _ a ih =>
    simp only [capply, List.length_append, List.length_singleton] at e
    have k := e s.ctx.length (by omega)
    have := QUReach.close m x lay b cl (ih fun t h => e t (by omega)) (by rw [k]; exact a)
    rwa [k] at this

section
variable (h : ∀ t, Same C (Cs t)) (ok : ∀ t, (Cs t).ok) (hc : c ≤ 68) {s : CLed} {q : CQ} {l : List Qy} {B : Prop}
include h ok hc
theorem qrefine_upgrades (r : QUReach Cs c s q l B) (n : ¬ B) : UReach Cs s l ∧ Z ∉ s.filed ∧ ∀ a, SI C c (q a) (logOf c a s.filed) := by
  induction r with
  | init => exact ⟨.init, by simp, fun a => ((qrefine (ok 0) hc .init n).2.2 a).tr (h 0).symm⟩
  | @tx s _ _ _ t E _ d p ih =>
    rw [not_or] at n
    obtain ⟨i1, i2, i3⟩ := ih n.1
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b⟩ := p
    obtain ⟨r1, r2⟩ := qcells_sound (ok _) hc (fun a => (i3 a).tr (h _)) _ _ a6 n.2 b.2
    refine ⟨.step _ i1 ⟨a1, a2, a3, a4, a5, r1⟩ ⟨b.1, fun x m => ⟨(b.2 x m).1, r2 x m⟩⟩ (by rintro _ ⟨⟩; exact d),
      fun z => (List.mem_append.1 z).elim i2 fun z => (b.2 _ z).1 rfl, fun a => ?_⟩
    have := file_sound (i3 a) (logOf c a t.nfs)
    simp only [logOf, capply, List.filter_append] at this ⊢; exact this _
  | openOnly a b _ x ih => exact ⟨.step _ (ih n).1 x trivial nofun, (ih n).2⟩
  | item it _ a ih =>
    rw [not_or] at n
    obtain ⟨i1, i2, i3⟩ := ih n.1
    refine ⟨i1, i2, fun b => ?_⟩
    dsimp only; split
    · next e => subst e; exact (item_sound hc ((i3 _).tr (h _)) (fun z => i2 (List.mem_filter.1 z).1) a n.2).tr (h _).symm
    · exact i3 b
  | close m x lay b cl _ a ih => exact ⟨.step _ (ih n).1 a trivial nofun, (ih n).2.1, fun a => close_sound ((ih n).2.2 a)⟩
/-- Nothing is filed twice, across upgrades. -/
theorem no_double_filing_upgrades (r : QUReach Cs c s q l B) : B ∨ s.filed.Nodup :=
  or_iff_not_imp_left.2 fun n => u_nodup (qrefine_upgrades h ok hc r n).1
/-- No two accepted actions open one leaf, and an action with value opens a leaf of the note tree, across upgrades. -/
theorem spent_once_upgrades (r : QUReach Cs c s q l B) : B ∨ CR C.G l ∨ (∃ u, tdQ u ∈ l ∧ ev C.G (tdQ u) = Z) ∨
    ((s.acts.map (lamO C)).Nodup ∧ ∀ o ∈ s.acts, o.2.val = 0 ∨ lamO C o ∈ s.leaves) :=
  or_iff_not_imp_left.2 fun n => spent_once_u h ok (qrefine_upgrades h ok hc r n).1
theorem exact_upgrades (r : QUReach Cs c s q l B) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    B ∨ CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨ Exact C s (l ++ x) :=
  or_iff_not_imp_left.2 fun n => upgrades h ok (qrefine_upgrades h ok hc r n).1 x wx
theorem paths_upgrades (r : QUReach Cs c s q l B) : B ∨ (s.filed.Nodup ∧ ∀ nf, nf ≠ Z → nf ∉ s.filed →
    (∃ u, X C.G c (85 - c) (q (shd c nf)).root nf u) ∧ (∀ k ∈ (q (shd c nf)).kept, ∃ u, X C.G c (85 - c) k.1 nf u) ∧ nf ∉ (q (shd c nf)).win.map (·.1)) :=
  or_iff_not_imp_left.2 fun n => have ⟨a, _, I⟩ := qrefine_upgrades h ok hc r n; ⟨u_nodup a, paths_of hc (u_nodup a) I⟩
theorem item_upgrades (r : QUReach Cs c s q l B) (n : ¬ B) (a : List Nat) (full : (((q a).win.drop ((q a).F - (q a).base)).take 256).length = 256)
    (old : ∀ k ∈ ((q a).win.drop ((q a).F - (q a).base)).take 256, k.2 + 192 ≤ s.ctx.length) :
    RR (Cs s.ctx.length) c ((logOf c a s.filed).take ((q a).F + 16)) = Z ∨ ∃ u, ItemOK (Cs s.ctx.length) c s.ctx.length (q a)
      ⟨a, 16, RR (Cs s.ctx.length) c ((logOf c a s.filed).take ((q a).F + 16)), c, 85 - c, 16, u⟩ :=
  have ⟨R, nz, I⟩ := qrefine_upgrades h ok hc r n; item_of hc (u_nodup R) nz ((I a).tr (h _)) full old
omit h ok hc in
theorem QUReach.held (r : QUReach Cs c s q l B) : ∀ a, Held s.ctx.length (q a) := by
  induction r with
  | init => intro _ _ _ h; cases h
  | tx _ _ _ _ _ ih => exact ih
  | openOnly _ _ _ _ ih => exact ih
  | item it _ _ ih => intro a; dsimp only; split <;> exact ih a
  | close _ _ _ _ _ _ _ ih => intro a; simp only [capply, List.length_append, List.length_singleton]; exact (ih a).close
theorem evidence_upgrades (r : QUReach Cs c s q l B) (n : ¬ B) {t} (a : CCore (Cs s.ctx.length) s (.tx t)) (f : CFresh s (.tx t)) :
    ∃ E, Passes (Cs s.ctx.length) c s q t E ∧ ∀ j, (E j).Raw :=
  have ⟨R, _, I⟩ := qrefine_upgrades h ok hc r n; evidence_of hc (u_nodup R) (fun a => (I a).tr (h _)) r.held a f
end

theorem esc_z {f t k} : ∀ i l, QEsc C c f t k (fun _ => ceZ C) i l → ∃ y, CollL C.G c y [] u00
  | _, [], z => z.elim
  | i, _ :: l, z => by
    rcases z with ⟨_, ⟨⟩, -⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | z | z | z
    exacts [⟨_, z⟩, ⟨_, z⟩, esc_z _ l z]
/-- A chain that is valid with the unpruned set is accepted with no items, for every c. Its bad events concern the empty trie alone. -/
theorem native_upgrades (h : ∀ t, Same C (Cs t)) {s l} (r : UReach Cs s l) : ∃ q B, QUReach Cs c s q l B ∧
    (B → Zl C.G = Z ∨ ∃ t y, CollL (Cs t).G c y [] u00) ∧ ∀ a, NoItems C s.ctx.length (q a) (logOf c a s.filed) := by
  induction r with
  | init => exact ⟨_, _, .init, fun z => .inl ((h 0).eZl.trans z), fun _ => ⟨⟨rfl, (h 0).eZl.symm, rfl⟩, rfl, fun _ _ h => by cases h⟩⟩
  | @step s _ e _ k f d ih =>
    obtain ⟨q, B, R, b, I⟩ := ih
    cases e with
    | openOnly x y => exact ⟨_, _, .openOnly x y R k, b, I⟩
    | tx t =>
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
      refine ⟨_, _, .tx t (fun _ => ceZ (Cs s.ctx.length)) R (d t rfl)
        ⟨⟨k1, k2, k3, k4, k5, cells_q (fun a => (h _).eZl ▸ (I a).kept _ k2 (by omega) k3) _ _ k6⟩,
          f.1, fun x m => ⟨(f.2 x m).1, fun z => (f.2 x m).2 (List.mem_filter.1 ((I _).win ▸ z)).1⟩⟩,
        (·.elim b fun z => .inr ⟨_, esc_z _ _ z⟩), fun a => ⟨(I a).z, ?_, (I a).kept⟩⟩
      simp [(I a).win, logOf, capply, Function.comp_def]
    | close m x lay p cl =>
      refine ⟨_, _, .close m x lay p cl R k, b, fun a => ?_⟩
      simp only [capply, List.length_append, List.length_singleton]; exact (I a).close

variable (Cs c) in
/-- PReach, with the environment of the current height in each step -/
inductive PUReach : CLed → CQ → List Qy → Prop → Prop → Prop
  | init : PUReach {} (fun _ => { root := Zl (Cs 0).G }) [] (Zl (Cs 0).G = Z) False
  | tx {s q l B M} (t : CTx) (E : Nat → CE) (v pf) : PUReach s q l B M → (Cs t.h).depth = (Cs s.ctx.length).depth → Stamp (Cs s.ctx.length) v pf →
      (t.cells ≠ [] ∧ t.h % 8 = 0 ∧ s.ctx.length ≤ t.h + 64 ∧ t.h + 11 ≤ s.ctx.length ∧
        (t.cells.length ≤ 2048 ∧ t.h < 2 ^ 64 ∧ t.phi (Cs s.ctx.length) (s.c t.h).2 < 2 ^ 51 ∧ t.pub.natAbs < 2 ^ 51) ∧
        PCells (Cs s.ctx.length) c v pf q t (s.c t.h) E 0 t.cells) →
      (t.nfs.Nodup ∧ ∀ x ∈ t.nfs, x ≠ Z ∧ x ∉ (q (shd c x)).win.map (·.1)) →
      PUReach (capply (Cs s.ctx.length) s (.tx t)) (fun a => { q a with win := (q a).win ++ (logOf c a t.nfs).map (·, s.ctx.length) })
        (l ++ evQ (Cs s.ctx.length) s (.tx t)) (B ∨ QEsc (Cs s.ctx.length) c s.filed t (s.c t.h) E 0 t.cells) (M ∨ MapEsc (Cs s.ctx.length) v pf)
  | openOnly {s q l B M} (a b) : PUReach s q l B M → CCore (Cs s.ctx.length) s (.openOnly a b) →
      PUReach (capply (Cs s.ctx.length) s (.openOnly a b)) q (l ++ evQ (Cs s.ctx.length) s (.openOnly a b)) B M
  | item {s q l B M} (it : CItem) (v pf) : PUReach s q l B M → Stamp (Cs s.ctx.length) v pf → PItem (Cs s.ctx.length) c v pf s.ctx.length (q it.s) it →
      PUReach s (fun a => if a = it.s then { q a with F := (q a).F + it.n, root := it.rt' } else q a) l
        (B ∨ ItemEsc (Cs s.ctx.length) c (logOf c it.s s.filed) (q it.s) it) (M ∨ MapEsc (Cs s.ctx.length) v pf)
  | close {s q l B M} (m x lay b cl) : PUReach s q l B M → CCore (Cs s.ctx.length) s (.close m x lay b cl) →
      PUReach (capply (Cs s.ctx.length) s (.close m x lay b cl)) (fun a => (q a).close s.ctx.length) (l ++ evQ (Cs s.ctx.length) s (.close m x lay b cl)) B M
theorem pu_qu (ok : ∀ t, (Cs t).ok) {s q l B M} (r : PUReach Cs c s q l B M) (n : ¬ M) : QUReach Cs c s q l B := by
  induction r with
  | init => exact .init
  | tx t E v pf _ d S a b ih =>
    rw [not_or] at n; exact .tx t E (ih n.1) d ⟨⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, pcells (ok _) S n.2 _ _ a.2.2.2.2.2⟩, b⟩
  | openOnly a b _ x ih => exact .openOnly a b (ih n) x
  | item it v pf _ S a ih => rw [not_or] at n; exact .item it (ih n.1) (pitem (ok _) S n.2 a)
  | close m x lay b cl _ a ih => exact .close m x lay b cl (ih n) a
/-- The conclusion of built_all across upgrades -/
theorem built_upgrades (h : ∀ t, Same C (Cs t)) (ok : ∀ t, (Cs t).ok) (hc : c ≤ 68) {s q l B M} (r : PUReach Cs c s q l B M)
    (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    M ∨ B ∨ CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨ (Exact C s (l ++ x) ∧ s.filed.Nodup ∧ ∀ nf, nf ≠ Z → nf ∉ s.filed →
      (∃ u, X C.G c (85 - c) (q (shd c nf)).root nf u) ∧ (∀ k ∈ (q (shd c nf)).kept, ∃ u, X C.G c (85 - c) k.1 nf u) ∧ nf ∉ (q (shd c nf)).win.map (·.1)) :=
  or_iff_not_imp_left.2 fun m => or_iff_not_imp_left.2 fun n => (((exact_upgrades h ok hc (pu_qu ok r m) x wx).resolve_left n).imp_right <| Or.imp_right fun e =>
    ⟨e, (paths_upgrades h ok hc (pu_qu ok r m)).resolve_left n⟩)
end Link
#print axioms Link.no_double_filing_upgrades
#print axioms Link.spent_once_upgrades
#print axioms Link.exact_upgrades
#print axioms Link.item_upgrades
#print axioms Link.evidence_upgrades
#print axioms Link.native_upgrades
#print axioms Link.built_upgrades
