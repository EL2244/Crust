import HostLayer.CachedCore
import LedgerRules.SafeTry
import LedgerRules.WalletDerivability
/-! The proofs kept on a disk do not matter to a host that proves every claimed fact afresh. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {G : Ghost c}
def Fresh (k : c.Pack) (st : Steps c) : Prop := (∀ s ∈ st, ∃ f x, s = .own f x) ∧ ∀ f ∈ (c.claims k).1, ∃ x, .own f x ∈ st
/-- on a closed plan, prove writes its own witnesses for all that the pack claims -/
def Cover (c : Core W) : Prop := ∀ p0 ps od pl, c.join p0 ps od = some pl →
  ∀ ks ch sg fee dp co r, c.prove ks c.disk0 ch pl sg [] fee dp co = some r → Fresh r.1 r.2.1
theorem own_run {Kn ss} (tab : Tab c) : ∀ (st : Steps c) (t : Tab c), (∀ s ∈ st, ∃ f x, s = .own f x) →
    runSteps E w Kn ss (t ++ tab) st = (runSteps E w Kn ss t st).map (· ++ tab)
  | [], _, _ => rfl
  | s :: r, t, h => by
    obtain ⟨f, x, rfl⟩ := h s (.head _)
    have := own_run (Kn := Kn) (ss := ss) tab r ((f, x) :: t) fun s m => h s (.tail _ m)
    rw [cons_append] at this
    simp only [runSteps, this, guard]
    split; rotate_left; rfl
    cases c.R f x; rfl
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    split <;> rfl
theorem own_has {Kn ss f} : ∀ (st : Steps c) (t u : Tab c), (∀ s ∈ st, ∃ f x, s = .own f x) → runSteps E w Kn ss t st = some u →
    ((∃ x, .own f x ∈ st) ∨ ∃ x, (f, x) ∈ t) → ∃ x, (f, x) ∈ u
  | [], _, _, _, e, h => by cases e; rcases h with ⟨_, h⟩ | h; cases h; exact h
  | s :: r, t, u, h, e, q => by
    obtain ⟨g, x, rfl⟩ := h s (.head _)
    rw [runSteps] at e
    obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e
    refine own_has r _ u (fun s m => h s (.tail _ m)) e ?_
    rcases q with ⟨y, q⟩ | ⟨y, q⟩
    · rcases mem_cons.1 q with q | q
      · cases q; exact .inr ⟨_, .head _⟩
      · exact .inl ⟨y, q⟩
    · exact .inr ⟨y, .tail _ q⟩
theorem restrict_app {u tab : Tab c} : ∀ {fs}, (∀ f ∈ fs, ∃ x, (f, x) ∈ u) → restrict (u ++ tab) fs = restrict u fs
  | [], _ => rfl
  | f :: r, h => by
    have a := restrict_app (u := u) (tab := tab) fun g m => h g (.tail _ m)
    have b : look (u ++ tab) f = look u f := by
      obtain ⟨x, m⟩ := h f (.head _)
      simp only [look, find?_append]
      cases e : u.find? (·.1 == f) with
      | none => exact absurd (find?_eq_none.1 e _ m) (by simp)
      | some => rfl
    simp only [restrict, mapM_cons] at a ⊢; rw [a, b]
theorem fresh_run {Kn ss k st} (h : Fresh k st) (tab : Tab c) :
    (runSteps E w Kn ss tab st).bind (restrict · (c.claims k).1) = (runSteps E w Kn ss [] st).bind (restrict · (c.claims k).1) := by
  have := own_run (E := E) (w := w) (Kn := Kn) (ss := ss) tab st [] h.1
  rw [nil_append] at this; rw [this]
  cases e : runSteps E w Kn ss [] st with
  | none => rfl
  | some u => exact restrict_app fun f m => own_has st [] u h.1 e (.inl (h.2 f m))
/-- disks a and b give the same answers above n -/
structure Alike (E : Env W) (n : Node c) (p : Nat) (a b : c.Disk) : Prop where
  acc : ∀ bx x, (c.accept (keys c E p) a n.chain bx x).1 = (c.accept (keys c E p) b n.chain bx x).1
  part : ∀ q co, (c.part (keys c E p) a n.chain q co).map (fun r => (r.1, r.2.1)) = (c.part (keys c E p) b n.chain q co).map fun r => (r.1, r.2.1)
  prove : ∀ pl ss fee dp co, (c.prove (keys c E p) a n.chain pl ss [] fee dp co).map (fun r => (r.1, r.2.1)) =
    (c.prove (keys c E p) b n.chain pl ss [] fee dp co).map fun r => (r.1, r.2.1)
theorem Alike.symm {n p} {a b : c.Disk} (h : Alike E n p a b) : Alike E n p b a :=
  ⟨fun _ _ => (h.acc ..).symm, fun _ _ => (h.part ..).symm, fun _ _ _ _ _ => (h.prove ..).symm⟩
theorem of_map {α β γ δ} {a : Option (α × β × γ)} {b : Option (α × β × δ)} (h : a.map (fun r => (r.1, r.2.1)) = b.map fun r => (r.1, r.2.1))
    {x y z} (e : a = some (x, y, z)) : ∃ z', b = some (x, y, z') := by
  subst e; cases b with | none => cases h | some r => obtain ⟨_, _, z⟩ := r; cases h; exact ⟨z, rfl⟩
theorem proves_disk (cv : Cover c) {n p p0 ps od pl ss f dp co k cl} {a b : c.Disk × Tab c} (j : c.join p0 ps od = some pl)
    (h : Alike E n p a.1 b.1) (h0 : Alike E n p a.1 c.disk0) : Proves E w n p pl ss a f dp co k cl → Proves E w n p pl ss b f dp co k cl := by
  rintro ⟨st, d, tb, e, r, s⟩
  obtain ⟨d', e'⟩ := of_map (h.prove ..) e
  obtain ⟨d0, e0⟩ := of_map (h0.prove ..) e
  have F : Fresh k st := cv _ _ _ _ j _ _ _ _ _ _ _ e0
  have := (fresh_run (E := E) (w := w) (Kn := none) (ss := ss) F b.2).trans (fresh_run F a.2).symm
  rw [r, Option.bind_some, s] at this
  obtain ⟨tb', x, y⟩ := Option.bind_eq_some_iff.1 this
  exact ⟨st, d', tb', e', x, y⟩
theorem sweeps_disk (cv : Cover c) {n a m τ} {x y : c.Disk × Tab c} (h : Alike E n a.1 x.1 y.1) (h0 : Alike E n a.1 x.1 c.disk0) :
    Sweeps E w n a m x τ none → Sweeps E w n a m y τ none := by
  rintro ⟨pl, pt, d1, pl', D, ss, k, cl, tb, st, e, j, dv, pr, ft, _, z⟩
  obtain ⟨d', e'⟩ := of_map (h.part ..) e
  exact ⟨pl, pt, d', pl', D, ss, k, cl, tb, st, e', j, dv, proves_disk cv j h h0 pr, ft, nofun, z⟩
theorem Alike.rfl' {n p} {a : c.Disk} : Alike E n p a a := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
/-- a sweep from disk d is a sweep from the empty disk -/
theorem sweep_disk (cv : Cover c) (i : Inv E w G) {a m d} {t : Nat} {n} (hn : w.nodes[t]? = some n) (ha : a ∈ E.accts)
    (hc : credited w n a m = true) (hd : d ≤ (w.disks.filter (·.1 == a.1)).length) (h : Alike E n a.1 (diskOf w a.1 d).1 c.disk0) :
    sweep E w a m t d = sweep E w a m t 0 := by
  rw [Bool.eq_iff_iff, sweep_iff i hn ha hc hd, sweep_iff i hn ha hc (Nat.zero_le _), h.acc]
  exact and_congr .rfl ⟨sweeps_disk cv h h, sweeps_disk cv h.symm .rfl'⟩
/-- a plan proved from disk d is mined as from the empty disk -/
theorem prove_disk (cv : Cover c) (i : Inv E w G) {r d t f dp : Nat} {n an na} (hn : w.nodes[t]? = some n) (ha : n.path[dp]? = some an)
    (hna : w.nodes[an]? = some na) (h : ∀ p, Alike E n p (diskOf w p d).1 c.disk0) :
    ((step E w (.prove r d t f dp [])).bind fun w' => tryMine E w' t [w.packs.length]) =
    ((step E w (.prove r 0 t f dp [])).bind fun w' => tryMine E w' t [w.packs.length]) := Option.ext fun b => by
  rw [prove_mine hn ha hna, prove_mine hn ha hna]
  have j : ∀ x, w.plan? r = some x → x.txid.isSome = true → ∃ p0 ps od, c.join p0 ps od = some x.plan := fun x e s => by
    obtain ⟨_, _, _, po⟩ := i.plan r x e; obtain ⟨id, s⟩ := Option.isSome_iff_exists.1 s
    obtain ⟨_, _, _, q, _⟩ := po.join (po.press id s).1; exact ⟨_, _, _, q⟩
  constructor <;> rintro ⟨x, k, cl, tb, st, e, s, pr, z⟩ <;> obtain ⟨_, _, _, q⟩ := j x e s
  · exact ⟨x, k, cl, tb, st, e, s, proves_disk cv q (h _) (h _) pr, z⟩
  · exact ⟨x, k, cl, tb, st, e, s, proves_disk cv q (h _).symm .rfl' pr, z⟩
theorem mapM_len {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → r.length = l.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by obtain ⟨_, _, _, q, rfl⟩ := mapM_cons_some h; rw [length_cons, length_cons, mapM_len q]
open LedgerRules.ChainCircuits in
theorem cover_K {o : Ops W} {P Hs low ar} : Cover (coreAt o P Hs low ar) := by
  intro p0 ps od pl j ks ch sg fee dp co r e
  obtain ⟨p, e3, rfl⟩ := Option.map_eq_some_iff.1 (LedgerRules.ite_some j).2
  replace e := Option.map_eq_some_iff.1 e; obtain ⟨⟨k, st⟩, e, rfl⟩ := e
  replace e := Option.bind_eq_some_iff.1 e; obtain ⟨an, _, e⟩ := e
  replace e := bind_some e; obtain ⟨ws, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨_, _, e⟩ := e
  replace e := bind_some e; obtain ⟨_, _, e⟩ := e
  cases e
  have l := mapM_len e1
  obtain ⟨_, _, e3⟩ := bind_some e3; obtain ⟨_, _, e3⟩ := bind_some e3
  have l2 : ws.length = (p.shut o).q.hd.As.length := by
    cases e3; simp [Plan.shut, mkCells_len] at l ⊢; exact l
  constructor
  · intro s m; obtain ⟨y, _, m⟩ := mem_flatMap.1 m
    rcases mem_cons.1 m with rfl | m; exact ⟨_, _, rfl⟩; cases mem_singleton.1 m; exact ⟨_, _, rfl⟩
  · intro f m
    change f ∈ Pack.facts o P _ at m
    simp only [Pack.facts, flatMap_cons, flatMap_nil, append_nil, Body.facts] at m
    obtain ⟨k, lt, m⟩ := mem_flatMap.1 m
    have lt : k < ws.length := l2 ▸ mem_range.1 lt
    have z : (ws[k], k) ∈ ws.zipIdx := mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem lt)
    rcases mem_append.1 m with m | m <;> split at m <;> first | cases m; done | cases mem_singleton.1 m
    · exact ⟨_, mem_flatMap.2 ⟨_, z, .head _⟩⟩
    · exact ⟨_, mem_flatMap.2 ⟨_, z, .tail _ (.head _)⟩⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.cover_K
#print axioms LedgerRules.HostCore.prove_disk
