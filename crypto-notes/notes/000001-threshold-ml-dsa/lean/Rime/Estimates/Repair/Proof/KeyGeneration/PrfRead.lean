import Rime.Estimates.Repair.Proof.KeyGeneration.KemClosed
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfNine
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} (C' : PieceSet G) (ld : Party G)
theorem key_unique {s : Box' T} {sid sid' P x x'} (k : KeyCanon C' s sid P x) (k' : KeyCanon C' s sid' P x') :
    sid' = sid ∧ x' = x := by
  obtain ⟨-, -, ⟨y, hy, rfl⟩, -, ⟨ms, hms, rfl⟩, -⟩ := k
  obtain ⟨-, -, ⟨y', hy', rfl⟩, -, ⟨ms', hms', rfl⟩, -⟩ := k'
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  obtain rfl : ms = ms' := Option.some.inj (hms.symm.trans hms')
  exact ⟨rfl, rfl⟩
theorem TabRel.key_read {s : Box' T} (v : Valid s) {U U' : Tab (Below T)} (r : TabRel C' ld s U U') {sid P x}
    (kc : KeyCanon C' s sid P x) (h : U (.inr (.hid (.key sid P) x)) = none) (val : Below T (.inr (.hid (.key sid P) x))) :
    TabRel C' ld s (wr U (.inr (.hid (.key sid P) x)) (some val)) (wr U' (.inr (spareKey P)) (some val)) := by
  have dk := dead_key C' v kc
  have mk : Moved C' ld s (.inr (.hid (.key sid P) x)) := kc
  have hP : P ≠ ∅ := by obtain ⟨-, -, -, ⟨a, j, -, -, rfl⟩, -⟩ := kc; exact Finset.insert_ne_empty _ _
  have xne : x ≠ [] := by obtain ⟨-, ⟨m, hm⟩, -⟩ := kc; rintro rfl; simp at hm
  have sne : (.inr (.hid (.key sid P) x) : Ora T ⊕ Cell G) ≠ .inr (spareKey P) := fun q => xne (by cases q; rfl)
  have spne : (.inr sparePiece : Ora T ⊕ Cell G) ≠ .inr (spareKey P) := fun q => hP (by cases q; rfl)
  refine ⟨fun w hw => ?_, fun w hw hm hs => ?_, fun sid' P' x' kc' => ?_, fun P' hP' hn => ?_, fun sid' x' pc => ?_,
    fun hn => ?_, fun st => ?_, fun y hy t ht g hg => ?_⟩
  · have n1 : w ≠ .inr (.hid (.key sid P) x) := fun e => hw (e ▸ dk)
    have n2 : w ≠ .inr (spareKey P) := fun e => hw (e ▸ .inr rfl)
    rw [wr_ne n1, wr_ne n2]; exact r.off w hw
  · have n1 : w ≠ .inr (.hid (.key sid P) x) := fun e => hm (e ▸ mk)
    have n2 : w ≠ .inr (spareKey P) := fun e => hs _ e
    rw [wr_ne n1, wr_ne n2]; exact r.quiet w hw hm hs
  · by_cases hPP : P' = P
    · subst hPP
      obtain ⟨h1, h2⟩ := key_unique C' kc kc'
      subst h1; subst h2
      have e1 : wr U' (.inr (spareKey P')) (some val) (.inr (spareKey P')) = some val := wr_self ..
      have e2 : wr U (.inr (.hid (.key sid' P') x')) (some val) (.inr (.hid (.key sid' P') x')) = some val := wr_self ..
      have e3 : wr U' (.inr (spareKey P')) (some val) (.inr (.hid (.key sid' P') x')) = U' (.inr (.hid (.key sid' P') x')) :=
        wr_ne sne _
      exact ⟨e1.trans e2.symm, e3.trans (r.keys sid' P' x' kc').2⟩
    · have n2 : (.inr (spareKey P') : Ora T ⊕ Cell G) ≠ .inr (spareKey P) := fun e => hPP (by cases e; rfl)
      have n3 : (.inr (.hid (.key sid' P') x') : Ora T ⊕ Cell G) ≠ .inr (.hid (.key sid P) x) := fun e => hPP (by cases e; rfl)
      have n4 : (.inr (.hid (.key sid' P') x') : Ora T ⊕ Cell G) ≠ .inr (spareKey P) := fun e => hPP (by cases e; rfl)
      have e1 : wr U' (.inr (spareKey P)) (some val) (.inr (spareKey P')) = U' (.inr (spareKey P')) := wr_ne n2 _
      have e2 : wr U (.inr (.hid (.key sid P) x)) (some val) (.inr (.hid (.key sid' P') x')) = U (.inr (.hid (.key sid' P') x')) :=
        wr_ne n3 _
      have e3 : wr U' (.inr (spareKey P)) (some val) (.inr (.hid (.key sid' P') x')) = U' (.inr (.hid (.key sid' P') x')) :=
        wr_ne n4 _
      exact ⟨e1.trans ((r.keys sid' P' x' kc').1.trans e2.symm), e3.trans (r.keys sid' P' x' kc').2⟩
  · have n2 : (.inr (spareKey P') : Ora T ⊕ Cell G) ≠ .inr (spareKey P) := fun e => hn sid x (by cases e; exact kc)
    rw [wr_ne n2]; exact r.spares P' hP' hn
  · have n1 : (.inr (.hid (.piece sid' C') x') : Ora T ⊕ Cell G) ≠ .inr (.hid (.key sid P) x) := fun e => by cases e
    have n2 : (.inr (.hid (.piece sid' C') x') : Ora T ⊕ Cell G) ≠ .inr (spareKey P) := fun e => by cases e
    have e1 : wr U' (.inr (spareKey P)) (some val) (.inr sparePiece) = U' (.inr sparePiece) := wr_ne spne _
    have e2 : wr U (.inr (.hid (.key sid P) x)) (some val) (.inr (.hid (.piece sid' C') x')) = U (.inr (.hid (.piece sid' C') x')) :=
      wr_ne n1 _
    have e3 : wr U' (.inr (spareKey P)) (some val) (.inr (.hid (.piece sid' C') x')) = U' (.inr (.hid (.piece sid' C') x')) :=
      wr_ne n2 _
    exact ⟨e1.trans ((r.piece sid' x' pc).1.trans (by rw [e2])), by rw [e3, e2]; exact (r.piece sid' x' pc).2⟩
  · rw [wr_ne spne]; exact r.nopiece hn
  · have n1 : (.inr (.hid st []) : Ora T ⊕ Cell G) ≠ .inr (.hid (.key sid P) x) := fun e => xne (by cases e; rfl)
    rw [wr_ne n1]; exact r.left st
  · exact r.rho y hy t ht g fun w u e => hg w u (by
      by_cases q : w = .inr (.hid (.key sid P) x)
      · subst q; rw [h] at e; cases e
      · rw [wr_ne q]; exact e)
theorem loc_key {s : Box' T} (v : Valid s) {U U' : Tab (Below T)} (r : TabRel C' ld s U U') {sid P x} (kc : KeyCanon C' s sid P x) :
    Cpl (lazyT (lawBelow T) (call (.inr (.hid (.key sid P) x))) U) (lazyT (lawBelow T) (spare C' ld s (.inr (.hid (.key sid P) x))) U')
      fun a b => a.1 = b.1 ∧ TabRel C' ld s a.2 b.2 := by
  rw [show spare C' ld s (.inr (.hid (.key sid P) x)) = cell (spareKey P) from if_pos kc]
  obtain ⟨e1, -⟩ := r.keys sid P x kc
  cases h : U (.inr (.hid (.key sid P) x)) with
  | some val =>
    rw [h] at e1
    change Cpl (lazyT _ (.ask _ Prog.ret) U) (lazyT _ (.ask _ Prog.ret) U') _
    rw [lazyT_ask_some _ h, lazyT_ask_some _ e1]
    exact .pure ⟨rfl, r⟩
  | none =>
    rw [h] at e1
    change Cpl (lazyT _ (.ask _ Prog.ret) U) (lazyT _ (.ask _ Prog.ret) U') _
    rw [lazyT_ask_none _ h, lazyT_ask_none _ e1]
    exact Cpl.same (lawBelow T (.inr (.hid (.key sid P) x))) fun val => .pure ⟨rfl, r.key_read C' ld v kc h val⟩
theorem Cpl.avg_right {γ δ : Type} {p : PMF α} {q : PMF γ} {f : γ → PMF δ} {Rel : α → δ → Prop} (h : ∀ c, Cpl p (f c) Rel) :
    Cpl p (q.bind f) Rel := by
  have := Cpl.same q (f := fun _ => p) h; rwa [PMF.bind_const] at this
theorem piece_unique {s : Box' T} {sid sid' x x'} (k : PieceCanon ld s sid x) (k' : PieceCanon ld s sid' x') :
    sid' = sid ∧ x' = x := by
  obtain ⟨-, ⟨y, hy, rfl⟩, ms, hms, rfl⟩ := k
  obtain ⟨-, ⟨y', hy', rfl⟩, ms', hms', rfl⟩ := k'
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  obtain rfl : ms = ms' := Option.some.inj (hms.symm.trans hms')
  exact ⟨rfl, rfl⟩
theorem TabRel.piece_read {s : Box' T} (v : Valid s) {U U' : Tab (Below T)} (r : TabRel C' ld s U U') {sid x}
    (pc : PieceCanon ld s sid x) (h : U (.inr (.hid (.piece sid C') x)) = none) (k k' : Key) (d : Dig) :
    TabRel C' ld s (wr U (.inr (.hid (.piece sid C') x)) (some ((k, d) : Key × Dig)))
      (wr (wr U' (.inr sparePiece) (some k)) (.inr (.hid (.piece sid C') x)) (some ((k', d) : Key × Dig))) := by
  have dp := dead_piece C' ld v pc
  have mp : Moved C' ld s (.inr (.hid (.piece sid C') x)) := ⟨rfl, pc⟩
  have xne : x ≠ [] := by obtain ⟨-, -, -, -, rfl⟩ := pc; simp
  have pne : (.inr sparePiece : Ora T ⊕ Cell G) ≠ .inr (.hid (.piece sid C') x) := fun q => by cases q
  refine ⟨fun w hw => ?_, fun w hw hm hs => ?_, fun sid' P' x' kc' => ?_, fun P' hP' hn => ?_, fun sid' x' pc' => ?_,
    fun hn => (hn sid x pc).elim, fun st => ?_, fun y hy t ht g hg => ?_⟩
  · have n1 : w ≠ .inr (.hid (.piece sid C') x) := fun e => hw (e ▸ dp)
    have n2 : w ≠ .inr sparePiece := fun e => hw (e ▸ .inr rfl)
    rw [wr_ne n1, wr_ne n1, wr_ne n2]; exact r.off w hw
  · have n1 : w ≠ .inr (.hid (.piece sid C') x) := fun e => hm (e ▸ mp)
    have n2 : w ≠ .inr sparePiece := fun e => hs _ e
    rw [wr_ne n1, wr_ne n1, wr_ne n2]; exact r.quiet w hw hm hs
  · have hP : P' ≠ ∅ := by obtain ⟨-, -, -, ⟨a, j, -, -, rfl⟩, -⟩ := kc'; exact Finset.insert_ne_empty _ _
    have n1 : (.inr (spareKey P') : Ora T ⊕ Cell G) ≠ .inr (.hid (.piece sid C') x) := fun e => by cases e
    have n2 : (.inr (spareKey P') : Ora T ⊕ Cell G) ≠ .inr sparePiece := fun e => hP (by cases e; rfl)
    have n3 : (.inr (.hid (.key sid' P') x') : Ora T ⊕ Cell G) ≠ .inr (.hid (.piece sid C') x) := fun e => by cases e
    have n4 : (.inr (.hid (.key sid' P') x') : Ora T ⊕ Cell G) ≠ .inr sparePiece := fun e => hP (by cases e; rfl)
    have e1 : wr (wr U' (.inr sparePiece) (some k)) (.inr (.hid (.piece sid C') x)) (some ((k', d) : Key × Dig))
        (.inr (spareKey P')) = U' (.inr (spareKey P')) := (wr_ne n1 _).trans (wr_ne n2 _)
    have e2 : wr U (.inr (.hid (.piece sid C') x)) (some ((k, d) : Key × Dig)) (.inr (.hid (.key sid' P') x')) =
        U (.inr (.hid (.key sid' P') x')) := wr_ne n3 _
    have e3 : wr (wr U' (.inr sparePiece) (some k)) (.inr (.hid (.piece sid C') x)) (some ((k', d) : Key × Dig))
        (.inr (.hid (.key sid' P') x')) = U' (.inr (.hid (.key sid' P') x')) := (wr_ne n3 _).trans (wr_ne n4 _)
    exact ⟨e1.trans ((r.keys sid' P' x' kc').1.trans e2.symm), e3.trans (r.keys sid' P' x' kc').2⟩
  · have n1 : (.inr (spareKey P') : Ora T ⊕ Cell G) ≠ .inr (.hid (.piece sid C') x) := fun e => by cases e
    have n2 : (.inr (spareKey P') : Ora T ⊕ Cell G) ≠ .inr sparePiece := fun e => hP' (by cases e; rfl)
    rw [wr_ne n1, wr_ne n2]; exact r.spares P' hP' hn
  · obtain ⟨h1, h2⟩ := piece_unique ld pc pc'
    subst h1; subst h2
    have e1 : wr (wr U' (.inr sparePiece) (some k)) (.inr (.hid (.piece sid' C') x')) (some ((k', d) : Key × Dig))
        (.inr sparePiece) = some k := (wr_ne pne _).trans (wr_self ..)
    have e2 : wr U (.inr (.hid (.piece sid' C') x')) (some ((k, d) : Key × Dig)) (.inr (.hid (.piece sid' C') x')) =
        some ((k, d) : Key × Dig) := wr_self ..
    have e3 : wr (wr U' (.inr sparePiece) (some k)) (.inr (.hid (.piece sid' C') x')) (some ((k', d) : Key × Dig))
        (.inr (.hid (.piece sid' C') x')) = some ((k', d) : Key × Dig) := wr_self ..
    exact ⟨e1.trans (by rw [e2]; rfl), by rw [e3, e2]; rfl⟩
  · have n1 : (.inr (.hid st []) : Ora T ⊕ Cell G) ≠ .inr (.hid (.piece sid C') x) := fun e => xne (by cases e; rfl)
    rw [wr_ne n1]; exact r.left st
  · exact r.rho y hy t ht g fun w u e => hg w u (by
      by_cases q : w = .inr (.hid (.piece sid C') x)
      · subst q; rw [h] at e; cases e
      · rw [wr_ne q]; exact e)
theorem loc_piece {s : Box' T} (v : Valid s) {U U' : Tab (Below T)} (r : TabRel C' ld s U U') {sid x} (pc : PieceCanon ld s sid x) :
    Cpl (lazyT (lawBelow T) (call (.inr (.hid (.piece sid C') x))) U)
      (lazyT (lawBelow T) (spare C' ld s (.inr (.hid (.piece sid C') x))) U') fun a b => a.1 = b.1 ∧ TabRel C' ld s a.2 b.2 := by
  rw [show spare C' ld s (.inr (.hid (.piece sid C') x)) = (do
    let k ← cell (sparePiece (G := G)); let w ← cell (.hid (.piece sid C') x); pure (k, w.2)) from if_pos ⟨rfl, pc⟩]
  obtain ⟨e1, e2⟩ := r.piece sid x pc
  change Cpl (lazyT (lawBelow T) (.ask (.inr (.hid (.piece sid C') x)) Prog.ret) U) (lazyT (lawBelow T) (.ask (.inr sparePiece)
    fun (k : Key) => .ask (.inr (.hid (.piece sid C') x)) fun (w : Key × Dig) => Prog.ret ((k, w.2) : Key × Dig)) U') _
  cases h : U (.inr (.hid (.piece sid C') x)) with
  | some val =>
    rw [h] at e1 e2
    cases h' : U' (.inr (.hid (.piece sid C') x)) with
    | none => rw [h'] at e2; cases e2
    | some w =>
      rw [h'] at e2
      simp only [Option.map_some, Option.some.injEq] at e1 e2
      have r1 : lazyT (lawBelow T) (.ask (.inr (.hid (.piece sid C') x)) Prog.ret) U = .pure (val, U) := lazyT_ask_some _ h
      have r2 : lazyT (lawBelow T) (.ask (.inr sparePiece) fun (k : Key) => .ask (.inr (.hid (.piece sid C') x))
          fun (w : Key × Dig) => Prog.ret ((k, w.2) : Key × Dig)) U' = .pure (((val.1, w.2) : Key × Dig), U') :=
        (lazyT_ask_some _ e1).trans ((lazyT_ask_some _ h').trans rfl)
      rw [r1, r2]
      exact .pure ⟨Prod.ext rfl e2.symm, r⟩
  | none =>
    rw [h] at e1 e2
    have e1' : U' (.inr sparePiece) = none := e1
    have h' : U' (.inr (.hid (.piece sid C') x)) = none := by
      cases q : U' (.inr (.hid (.piece sid C') x)) with
      | none => rfl
      | some w => rw [q] at e2; cases e2
    have ne : (.inr (.hid (.piece sid C') x) : Ora T ⊕ Cell G) ≠ .inr sparePiece := fun q => by cases q
    have r1 : lazyT (lawBelow T) (.ask (.inr (.hid (.piece sid C') x)) Prog.ret) U =
        (unif (Key × Dig)).bind fun w => .pure (w, wr U (.inr (.hid (.piece sid C') x)) (some w)) := lazyT_ask_none _ h
    have r2 : lazyT (lawBelow T) (.ask (.inr sparePiece) fun (k : Key) => .ask (.inr (.hid (.piece sid C') x))
        fun (w : Key × Dig) => Prog.ret ((k, w.2) : Key × Dig)) U' =
        (unif Key).bind fun k => (unif (Key × Dig)).bind fun w =>
          .pure (((k, w.2) : Key × Dig), wr (wr U' (.inr sparePiece) (some k)) (.inr (.hid (.piece sid C') x)) (some w)) :=
      (lazyT_ask_none _ e1').trans (congrArg _ (funext fun k => lazyT_ask_none _ ((wr_ne ne _).trans h')))
    rw [r1, r2, unif_pair Key Dig, PMF.bind_bind]
    refine Cpl.same (unif Key) fun k => ?_
    rw [PMF.bind_map, PMF.bind_bind]
    refine Cpl.avg_right fun k' => ?_
    rw [PMF.bind_map]
    exact Cpl.same (unif Dig) fun d => .pure ⟨rfl, r.piece_read C' ld v pc h k k' d⟩
end Rime.Estimates.Repair.Still.Keygen.Prf
