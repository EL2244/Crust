import GyreHelped.Links.Witness.PlaySteps
import GyreHelped.Links.Proof.Follow.FactsInv
/-! # A process on real links beside a process of the ideal game, with no corrupt party -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (offNode Can Fix stream_honest)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {ω : Table p L} {k : ℕ} {α β : Type} {O : Fix p L}

theorem can_bind_inv {q : Act p L Empty (fun _ => Unit) α} {f : α → Act p L Empty (fun _ => Unit) β} {b : β} (h : Can O (q >>= f) b) :
    ∃ a, Can O q a ∧ Can O (f a) b := by
  induction q with
  | ret a => exact ⟨a, rfl, h⟩
  | draw l k ih => obtain ⟨x, hx, h⟩ := h; obtain ⟨a, h1, h2⟩ := ih x h; exact ⟨a, ⟨x, hx, h1⟩, h2⟩
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    · exact ih _ h
/-- What one step of the ideal game does to a process. -/
inductive Did (mk : Marks p k) (j : Fin p.M) (said : Log p) (w : Engine.Proc p k) : Plan k Fq α → Engine.Proc p k → Prop
  | same (c b) : Did mk j said w c { w with halted := b }
  | deal (a b f nm) : w.halted = false → Did mk j said w (.deal a b f)
      { w with view := w.view ++ [.dealt], dealNamed := w.dealNamed ++ [nm], counts := w.counts ++ [⟨a, b⟩] }
  | take (f nm got) : w.halted = false → Did mk j said w (.take f)
      { w with view := w.view ++ [.taken], takeNamed := w.takeNamed ++ [nm], got := w.got ++ [got] }
  | shown (v f) (o : List (List Fq)) : w.halted = false → o.length = v.length →
      Did mk j said w (.show v f) { w with view := w.view ++ [.shown (o.map lanesOf)] }
  | pass (f) : w.halted = false → Did mk j said w (.echo f) { w with view := w.view ++ [.echoed] }
  | lists (v f Ls) : w.halted = false → Opens j v Ls → Did mk j said w (.list v f) { w with view := w.view ++ [.listed (polysOf p.M v.length Ls)] }
  | toss (t f) : w.halted = false → Did mk j said w (.coin t f) { w with view := w.view ++ [.coin offNode] }
  | sealed (v f Ls g) : w.halted = false → Opens j v Ls → mk.sealOf = some g → (j, g w.view (Ls j)) ∈ said →
      Did mk j said w (.sealed v f) { w with view := w.view ++ [.sealed (polysOf p.M v.length Ls)] }
theorem did_of_can (hO : ∀ z, O (.coin z) = offNode) {mk : Marks p k} (hm : ∀ V v, mk.ownSend V v = v) {j} (hj : j ∉ p.Ch) {cv sent}
    {c : Plan k Fq α} {mv w said y} (h : Can O (stepPlan mk j cv sent c mv w said) y) : Did mk j said w c y.2.1 := by
  unfold stepPlan at h
  dsimp only at h
  split at h
  · cases h; exact .same _ w.halted
  have hh : w.halted = false := by simpa using ‹¬ w.halted = true›
  split at h
  · cases h; exact .deal _ _ _ _ hh
  · cases h; exact .take _ _ _ hh
  · cases h; exact .same _ w.halted
  · cases h; dsimp only; split; exacts [.shown _ _ _ hh ‹_›, .same _ true]
  · cases h; exact .same _ w.halted
  · cases h; dsimp only; split; exacts [.pass _ hh, .same _ w.halted]
  · cases h; exact .same _ w.halted
  · cases h; dsimp only; split; exacts [.lists _ _ _ hh ‹_›, .same _ true]
  · cases h; rw [hO]; exact .toss _ _ hh
  · cases h; split; exacts [.same _ w.halted, .same _ true]
  · cases h; dsimp only; split
    · split
      · next e h => exact .sealed _ _ _ _ hh (by simpa only [hm, Engine.Witness.zip_fst_snd] using h.1) e (h.2 j hj)
      · exact .same _ true
    · exact .same _ true
  · cases h; exact .same _ w.halted

/-- The ideal process with other named streams, no nonces, and not stopped. -/
abbrev swap (w : Engine.Proc p k) (dn tn : List (Role p → ℕ → Fq)) : Engine.Proc p k :=
  { w with dealNamed := dn, takeNamed := tn, nonces := none, halted := false }
/-- The process `x` stands where `w` does, and has read the streams of `ω`. -/
structure Alike (ω : Table p L) (d : Dealing p) (w : Engine.Proc p k) (x : Proc p L k) : Prop where
  core : ∃ dn tn, x.core = swap w dn tn ∧ dn.length = w.dealNamed.length ∧ tn.length = w.takeNamed.length
  streams : TrueStreams ω x d
theorem good (hC : p.Ch = ∅ ∧ p.Cs = ∅) (y : Role p) : ¬ y.Bad := by cases y <;> simp [Role.Bad, hC.1, hC.2]
section Plans
variable (hC : p.Ch = ∅ ∧ p.Cs = ∅) {d : Dealing p}
include hC
theorem stream_swap (w : Engine.Proc p k) (dn tn ns b) :
    ({ w with dealNamed := dn, takeNamed := tn, nonces := ns, halted := b } : Engine.Proc p k).stream ω = w.stream ω := by
  funext d i a b; rw [stream_honest hC, stream_honest hC]
theorem held_swap (w : Engine.Proc p k) (dn tn ns b) :
    ({ w with dealNamed := dn, takeNamed := tn, nonces := ns, halted := b } : Engine.Proc p k).held ω = w.held ω := by
  funext d V i; unfold Engine.Proc.held Engine.Proc.streams; rw [stream_swap hC]
omit hC in
theorem counted_swap {w : Engine.Proc p k} (c : Engine.Counted w) {dn tn} (h1 : dn.length = w.dealNamed.length)
    (h2 : tn.length = w.takeNamed.length) : Engine.Counted (swap w dn tn) :=
  ⟨c.got, h2.trans c.takeNamed, h1 ▸ c.dealNamed, c.counts, fun e => ⟨h1.trans (c.deals e).1, (c.deals e).2⟩⟩
variable (E : Rho → Mat) (sl : Key.Slots L)
theorem key_plan (ok : p.Ok) {w : Engine.Proc p 1} {x : Proc p L 1} (h : Alike ω (.inr ()) w x) (hr : x.rid = none)
    (own : x.core.dealNamed ≠ [] → (∀ i ∈ holderOf x.core.party, x.key = ω.key x.core.run i) ∧
      ∀ a, x.core.party = .inl a → x.blind = ω.blind x.core.run a) (c : Engine.Counted w) {V} (hV : takesIn V ≤ takesIn w.view) :
    x.keyAt E sl V = w.keyAt E sl ω V ∧ ∀ j, w.party = .inl j → keyBatch1 x.table x.core j V = keyBatch1 ω w j V := by
  obtain ⟨dn, tn, e, h1, h2⟩ := h.core
  have c' : Engine.Counted x.core := e ▸ counted_swap c h1 h2
  have hV' : takesIn V ≤ takesIn x.core.view := by rw [e]; exact hV
  have f : x.face.core = { w with dealNamed := dn.map mask, takeNamed := tn.map mask, nonces := none, halted := false } := by
    simp only [Proc.face, e]
  have hd (hl : w.party.isLeft) (i) : x.core.held x.table (.inr ()) V i = w.held ω (.inr ()) V i :=
    (held_tie x x.core.nonces V i h.streams (by rw [e]; exact hl) (good hC _) c' hV').trans
      (by rw [show x.ideal x.core.nonces = x.face.core from rfl, f, held_swap hC])
  refine ⟨?_, fun j hj => by simp only [keyBatch1, hd (by simp [hj])]⟩
  unfold Proc.keyAt Engine.Proc.keyAt Engine.Proc.keyPlan
  rw [forms_tie sl V h.streams hr (good hC _) c' hV' (fun A => (ok.2.2.2.2.2.2.2.2.1 A).1) own,
    show x.face.core.forms sl ω V = w.forms sl ω V by rw [f]; unfold Engine.Proc.forms; rw [stream_swap hC],
    show x.core.party = w.party by rw [e]]
  split
  · rename_i j hj; simp only [hd (by simp [hj])]
  · rfl
theorem sign_plan {w : Engine.Proc p p.κ} {dn tn key blind ν rid kid dg made ns}
    (h : TrueStreams ω (⟨swap w dn tn, key, blind, ν, rid, kid, dg, made⟩ : Proc p L p.κ) (.inl (w.task, ns)))
    (h1 : dn.length = w.dealNamed.length) (h2 : tn.length = w.takeNamed.length) (hn : w.nonces = some ns) (hl : w.party.isLeft)
    (c : Engine.Counted w) : Proc.signAt E (⟨swap w dn tn, key, blind, ν, rid, kid, dg, made⟩ : Proc p L p.κ) w.view =
      w.signAt E ω w.view := by
  refine (signAt_tie E _ ns _ h hl (good hC _) (counted_swap c h1 h2) le_rfl).trans ?_
  unfold Engine.Proc.signAt Engine.Proc.signPlan
  have : Engine.Proc.held ω (Proc.ideal ⟨swap w dn tn, key, blind, ν, rid, kid, dg, made⟩ (some ns)) = w.held ω :=
    held_swap (ω := ω) hC w (dn.map mask) (tn.map mask) (some ns) false
  simp only [Proc.face, hn, this]
end Plans
/-- The plan of key generation reads its view through the count of takes alone. -/
theorem keyAt_snoc (E : Rho → Mat) (sl : Key.Slots L) (w : Engine.Proc p 1) (V) :
    w.keyAt E sl ω (V ++ [.echoed]) = (w.keyAt E sl ω V).after .echoed := by
  have : takesIn (V ++ [.echoed]) = takesIn V := by simp [takesIn_snoc]
  unfold Engine.Proc.keyAt
  rw [Plan.run_append, show w.keyPlan E sl ω (V ++ [.echoed]) = w.keyPlan E sl ω V by
    unfold Engine.Proc.keyPlan Engine.Proc.forms Engine.Proc.held; simp only [this]]
  rfl
end GyreHelped.Links.Witness
