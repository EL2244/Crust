import GyreHelped.Links.Proof.Follow.Face
/-! # What a step of key generation keeps of `Rel` -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}

theorem heard_move (c : Core p) (mv : Engine.Move p L) (I) :
    eval X.g ((move (κ := κ) mv).serve (low X.H X.E X.sl X.ω) I) = X.ideal mv I := by
  rw [move, serve_call]; rfl
theorem heard_done (c : Core p) (mv : Engine.Move p L) (I) :
    eval X.g ((done (move (κ := κ) mv)).serve (low X.H X.E X.sl X.ω) I) = ((), (X.ideal mv I).2) := by
  rw [done, serve_map, eval_map, heard_move c]

theorem batchProc_le (F : Facts X) (h : Rel X w s t) (le : w.c.Le w'.c) {x} (hx : x ∈ s.batches) :
    w'.c.batchProc x = w.c.batchProc x := by
  unfold Core.batchProc
  cases e : x.rid with
  | none => rfl
  | some rid =>
    obtain ⟨ns, h1, -⟩ := (h.batch x hx).joined rid e
    simp only [Option.bind_some, h1, le.get _ _ h1]
theorem batchTie_mono (le : w.c.Le w'.c) (ext : Extends w.I w'.I) {x} (h : BatchTie X w x) : BatchTie X w' x := by
  refine ⟨?_, h.made, h.unjoined, fun rid e => ?_⟩
  · obtain ⟨k, h1, h2⟩ := h.kid; exact ⟨k, le.kids _ _ h1, h2⟩
  · obtain ⟨ns, h1, h2, h3, h4⟩ := h.joined rid e
    exact ⟨ns, le.get _ _ h1, le.get _ _ h2, h3, fun a j b => ext.said.subset (h4 a j b)⟩
theorem takeTie_mono (le : w.c.Le w'.c) {y lb} (h : TakeTie X w y lb) : TakeTie X w' y lb := { h with label := le.label h.label }
/-- A process of the ideal game is the one that its party and run find. -/
theorem keyProc_of_mem (F : Facts X) {I} (hI : Reached X.H X.E X.sl X.ω I) {x} (hx : x ∈ I.keys) : I.keyProc x.party x.run = some x := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  exact ((F.basic I hI).1.keys n x hn).2.1
theorem lastEcho_at (F : Facts X) (hI : Reached X.H X.E X.sl X.ω w.I) (hI' : Reached X.H X.E X.sl X.ω w'.I) (le : w.c.Le w'.c)
    (ext : Extends w.I w'.I) {j r V kid x o y} (h : LastEcho X w j r V kid x o) (hy : y ∈ w'.I.keys) (e1 : y.party = .inl j)
    (e2 : y.run = r) : LastEcho X w' j r V kid y o := by
  obtain ⟨x', h', -⟩ := F.lastMono w w' j r V kid x o hI le ext h
  have := keyProc_of_mem F hI' hy
  rw [e1, e2, h'.1] at this
  exact Option.some.inj this ▸ h'
theorem keyTie_mono (F : Facts X) (hI : Reached X.H X.E X.sl X.ω w.I) (hI' : Reached X.H X.E X.sl X.ω w'.I) (le : w.c.Le w'.c)
    (ext : Extends w.I w'.I) (up : ∀ r a, w.b.ends r a matches .linked .. → w'.b.ends r a matches .linked ..) {x}
    (hx : x.face.core ∈ w'.I.keys) (h : KeyTie X w x) : KeyTie X w' x := by
  refine ⟨h.rid, up _ _ h.linked, le.get _ _ h.dg, h.streams, h.own, h.made, fun a j b => ?_, fun kid e => ?_, fun a => ?_⟩
  · obtain ⟨h1, h2⟩ := h.said a j b
    exact ⟨fun k e => ⟨ext.said.subset (h1 k e).1, (h1 k e).2⟩, fun v k e => ext.said.subset (h2 v k e)⟩
  · obtain ⟨j, V, o, h1, h2⟩ := h.kid kid e
    exact ⟨j, V, o, h1, lastEcho_at F hI hI' le ext h2 hx h1 rfl⟩
  · obtain ⟨k, h1, h2⟩ := h.passed a; exact ⟨k, le.kids _ _ h1, h2⟩

/-- A move that changes the processes of key generation, the runs that count and the log alone. -/
theorem rel_keys (F : Facts X) (h : Rel X w s t) {ks : List (Proc p L 1)} {born said}
    (wire : Wire X w') (le : w.c.Le w'.c) (starts : w'.c.starts = w.c.starts) (nonces : w'.c.nonces = w.c.nonces)
    (hI : w'.I = { w.I with keys := ks.map (·.face.core), born, said }) (reached : Reached X.H X.E X.sl X.ω w'.I)
    (ext : Extends w.I w'.I) (coins : Coins X w'.I) (cap : ks.length ≤ X.cap.n) (key : ∀ x ∈ ks, KeyTie X w' x)
    (kids : ∀ r k, w'.c.kids r = some k → w.c.kids r = some k ∨ ∃ j ∈ p.first, ∃ x o, LastEcho X w' j r k.2 k.1 x o)
    (made : ∀ r a b z, .tag r a b z ∈ w'.b.made → .tag r a b z ∈ w.b.made ∨ ∃ j, j ∉ p.Ch ∧ a = party (.inl j) ∧ Vouches X w' r j b z)
    (dealt : ∀ i r x, s.keyProc (.inr i) r = some x → x.core.dealNamed ≠ [] →
      ∃ y ∈ ({ s with keys := ks } : State p L).keyProc (.inr i) r, y.core.dealNamed ≠ []) :
    Rel X w' { s with keys := ks, born } { t with keys := ks.map Proc.face, born } := by
  have sh := h.shadow
  refine ⟨wire, ⟨sh.batches, rfl, sh.takes, sh.accepted, rfl, sh.spent, sh.nonces, sh.msg1, sh.e2, sh.v3, sh.chain⟩, reached, coins,
    ?_, by rw [hI], by rw [hI], by rw [hI]; exact h.spent, by rw [hI]; exact h.nonces, by rw [hI]; exact h.accepted, ?_,
    by rw [starts]; exact h.starts, by rw [nonces]; exact h.issued, ⟨h.caps.1, cap, h.caps.2.2⟩,
    fun x hx => batchTie_mono le ext (h.batch x hx), key, fun r k e => ?_, fun e he => ?_, h.storedOnce, fun r a b z e => ?_,
    fun y hy lb hl g l => ?_, fun a m e => ?_, h.begun, ⟨h.order.1, by rw [hI]; exact h.order.2⟩, fun e he => ?_⟩
  · rw [hI]; exact h.batches.trans (List.map_congr_left fun x hx => (batchProc_le F h le hx).symm)
  · rw [hI]; exact h.takes.imp fun _ _ e => ⟨e.1, takeTie_mono le e.2.1, e.2.2⟩
  · rcases kids r k e with e | e
    · obtain ⟨j, hj, x, o, l⟩ := h.kids r k e
      obtain ⟨x', l', -⟩ := F.lastMono w w' _ _ _ _ _ _ h.reached le ext l
      exact ⟨j, hj, x', o, l'⟩
    · exact e
  · obtain ⟨h1, V, h2⟩ := h.stored e he
    exact ⟨F.stored _ _ h.reached reached ext _ _ _ h1, V, le.kids _ _ h2⟩
  · rcases made r a b z e with e | e
    · obtain ⟨j, h1, h2, h3⟩ := h.made r a b z e
      exact ⟨j, h1, h2, F.vouchMono w w' _ _ _ _ h.reached le ext h3⟩
    · exact e
  · have : w.c.label y.lab = some lb := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have k := (List.forall₂_iff_get.1 h.takes).2 i hi ((List.forall₂_iff_get.1 h.takes).1 ▸ hi)
      have := le.label k.2.1.label
      rw [Option.mem_def] at hl
      simp only [List.get_eq_getElem] at this k
      rw [hl] at this; rw [k.2.1.label, ← Option.some.inj this]
    rw [hI]; exact h.rounds y hy lb this g l
  · obtain ⟨lb, h1, h2⟩ := h.chain a m e
    exact ⟨lb, le.label h1, le.get _ _ h2⟩
  · obtain ⟨x, h1, h2⟩ := h.dealt e he
    exact dealt _ _ x h1 h2
end GyreHelped.Links.Keygen
