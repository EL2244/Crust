import GyreHelped.Links.Witness.Signs.RoundMoves
import GyreHelped.Engine.Witness.Relay.Rounds
/-! # The coordinator ends the hand-off and the three rounds on real links

From linked parties whose batch has passed, the coordinator `coord` has the group handed off and runs the three rounds. The signers
take the label on the MACs that the senders sent, the masks and pads cancel, and each signer records the attempt's true view. If the view
passes the test, the sum of the locks gives every seed, and the coordinator removes `G` and forms the attempt's signature (`coord_runs`).
Masks, pads, seeds, values of `G`, MACs, nonces and digests are whatever the table gives. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open Gyre.Online (cOf ctOf muOf)
open GyreHelped.Layer (Share KeyShare packE packMask highOfPacked lockOf)
open Parts (shareOfVals)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p}
  {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L}

/-- The coordinator makes a bounded number of moves, none of them a call of the keyed oracle. -/
theorem coord_tame (pk kid rid P T level senders l msg) :
    Tame (coord H E r pk kid rid P T level senders l msg : Prg p L κ _) (p.M + 6 * p.N + 4) := by
  refine .mono (m := p.N * 1 + (p.M * 1 + (p.N * 1 + (1 + (p.N * 1 + (p.N * 1 + (p.N * 1 + (1 + (1 + (1 + (p.N * 1 + 0))))))))))) ?_
    (by omega)
  unfold coord
  refine .bind (.each fun _ => .play rfl) fun _ => .bind (.forEach _ _ fun _ => .play rfl) fun _ => ?_
  refine .bind (.forEach _ _ fun _ => .play rfl) fun _ => .bind (.hashOf _) fun _ => ?_
  iterate 3 refine .bind (.forEach _ _ fun _ => .play rfl) fun _ => ?_
  iterate 3 refine .bind (.hashOf _) fun _ => ?_
  exact .bind (.forEach _ _ fun _ => .play rfl) fun _ => .pure _ 0

theorem took_takeOf {s : State p L} {lab} {rq : Request p} {P : Pub p} {l d j} (hg : rq.groups = [0]) (hd : P l = (false, d))
    (h : ∀ y ∈ s.takes, y = takeOf C σ r lab rq P y.i) (hj : takeOf C σ r lab rq P j ∈ s.takes) :
    s.took (j, r, lab, 0, l) = some (takeOf C σ r lab rq P j, d) := by
  obtain ⟨y, hy⟩ : ∃ y, s.takes.find? (fun y => y.i = j ∧ y.run = r ∧ y.lab = lab) = some y :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hj, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
  have e := h y (List.mem_of_find?_eq_some hy)
  rw [(of_decide_eq_true (List.find?_some (p := fun y : Take p L => decide (y.i = j ∧ y.run = r ∧ y.lab = lab)) hy)).1] at e
  unfold State.took
  erw [hy, e]
  simp [takeOf, hg, hd]

section Tail
variable (H E r) (pk : Rho × Vec 6 Fq) (D : Vec 6 Fq) (T : Finset (Fin p.N)) (l : Fin p.κ) (msg : Bytes) (own : Share L p.N) (lab : Digest)
/-- The coordinator from round 3 on. -/
def from3 (e : Fin 308 → Fq) (y : Vec 5 Fq × Vec 6 Fq) : Prg p L κ Sig := do
  let mu := muOf H (.of (pk.1, E pk.1) pk.2) msg
  let w1 := highOfPacked D e
  let r3 ← forEach T (fun j => play (.round3 (j, r, lab, 0, l) y.1 y.2)) none
  let locks := own.2.2.2.2 + ∑ j ∈ T, ((r3 j).getD 0).2
  let d ← hashOf (.replies (← hashOf (.reply (← hashOf (.attempt lab 0 l msg)) e)) y.1 y.2)
  let G ← forEach T (fun j => play (.oracle (.lock d j (locks j)))) 0
  pure (GyreHelped.Witness.signatureOf (E pk.1) pk.2 (ctOf H mu w1) (cOf H mu w1) (w1, y) (own.2.2.2.1 + ∑ j ∈ T, (((r3 j).getD 0).1 - G j)))
/-- The coordinator from round 2 on. -/
def from2 (e : Fin 308 → Fq) : Prg p L κ Sig := do
  let r2 ← forEach T (fun j => play (.round2 (j, r, lab, 0, l) e)) none
  let y := (own.1, own.2.1) + ∑ j ∈ T, (r2 j).getD 0
  from3 r H E pk D T l msg own lab e (y.1, y.2 - 16 • scale (cOf H (muOf H (.of (pk.1, E pk.1) pk.2) msg) (highOfPacked D e)) pk.2)
/-- The coordinator from round 1 on. -/
def from1 : Prg p L κ Sig := do
  let r1 ← forEach T (fun j => play (.round1 (j, r, lab, 0, l) msg)) none
  from2 r H E pk D T l msg own lab (own.2.2.1 + ∑ j ∈ T, (r1 j).getD 0)
end Tail

/-- **The three rounds**, from takes whose shares add up with the coordinator's to the attempt's values and tags. -/
theorem rounds_run (hm : C.Meets σ r) {B : Wires p L κ} (tied : ∀ a, C.Tied σ r B a) {kid lab : Digest} {kf : Fin p.N → KeyShare L p.N}
    {rho : Rho} {k : Pair} {K : Fin p.N → Fin L.ℓ → L.F} {T : Finset (Fin p.N)} {l : Fin p.κ} {d : Vec 6 Fq} {tk : Fin p.N → Take p L}
    {s₃ : State p L} (htk : ∀ j, (tk j).run = r ∧ (tk j).lab = lab ∧ (tk j).rq.signers = T)
    (took : ∀ j ∈ T, s₃.took (j, r, lab, 0, l) = some (tk j, Bare.lowD d))
    (key₃ : ∀ j, s₃.holderKey E sl j r = some (kid, kf j, rho, image (E rho) k))
    (hK : ∀ j, ((s₃.keyProc (keyDealer j) r).map (·.key)).getD 0 = K j) (z₄ : ∀ x, s₃.msg1 x = none ∧ s₃.e2 x = none ∧ s₃.v3 x = none)
    (hw : ∑ j ∈ T, Layer.weight T j • (kf j).1 = modq k.1)
    (hσ : ∀ i a, ∑ j ∈ T, Layer.weight T j • (kf j).2 i a = Layer.sigma L (E rho) k (K i) a)
    {xi : Vec 5 Fq} {X : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} {m : Vec 5 ℤ} (hb : ∀ i, -292 ≤ m i ∧ m i ≤ 283) {own : Share L p.N}
    (tot' : own + ∑ j ∈ T, (tk j).share (j, r, lab, 0, l) = shareOfVals L T xi X (digits d w1) (modq m) K) (msg : Bytes) :
    let mu := muOf H (.of (rho, E rho) (image (E rho) k)) msg
    let c := cOf H mu w1
    let v : Gyre.Online.View := (w1, xi + 8 • scale c (modq k.1), X - 16 • scale c (modq k.2))
    ∃ z s₆, Runs C B cap H E sl (from1 r H E (rho, image (E rho) k) (Bare.lowD d) T l msg own lab) s₃ z s₆ ∧
      s₆ = { s₃ with msg1 := s₆.msg1, e2 := s₆.e2, v3 := s₆.v3, chain := s₆.chain } ∧
      (∀ j ∈ T, s₆.msg1 (j, r, lab, 0, l) = some msg ∧ s₆.e2 (j, r, lab, 0, l) = some (packE (digits d w1)) ∧
        s₆.v3 (j, r, lab, 0, l) = some v.2) ∧
      (Passes d (image (E rho) k) c v → z = Gyre.Online.signature (E rho) (image (E rho) k) (ctOf H mu w1) c v m) ∧
      ∀ φ, Spares φ (Passes d (image (E rho) k) c v) →
        Never C cap H E sl φ (from1 r H E (rho, image (E rho) k) (Bare.lowD d) T l msg own lab) (s₃, B) := by
  intro mu c v
  set A := E rho
  let x (j : Fin p.N) : Attempt p := (j, r, lab, 0, l)
  have xne {i j : Fin p.N} (e : i ≠ j) : x i ≠ x j := fun q => e (congrArg Prod.fst q)
  let sh (j : Fin p.N) : Share L p.N := (tk j).share (x j)
  replace tot' : own + ∑ j ∈ T, sh j = _ := tot'
  have t1 : own.1 + ∑ j ∈ T, (sh j).1 = xi := by simpa [Prod.fst_sum, shareOfVals] using congrArg (·.1) tot'
  have t2 : own.2.1 + ∑ j ∈ T, (sh j).2.1 = X := by simpa [Prod.fst_sum, Prod.snd_sum, shareOfVals] using congrArg (·.2.1) tot'
  have t3 : own.2.2.1 + ∑ j ∈ T, (sh j).2.2.1 = packE (digits d w1) := by
    simpa [Prod.fst_sum, Prod.snd_sum, shareOfVals] using congrArg (·.2.2.1) tot'
  have t4 : own.2.2.2.1 + ∑ j ∈ T, (sh j).2.2.2.1 = packMask (modq m) := by
    simpa [Prod.fst_sum, Prod.snd_sum, shareOfVals] using congrArg (·.2.2.2.1) tot'
  have t5 (i) (hi : i ∈ T) : ∑ j ∈ T \ ∅, (sh j).2.2.2.2 i = Layer.dot L (K i) (L.pack (packE (digits d w1), xi, X)) - own.2.2.2.2 i := by
    rw [sdiff_empty, eq_sub_iff_add_eq']
    simpa [Prod.snd_sum, shareOfVals, hi] using congrArg (·.2.2.2.2 i) tot'
  have hhigh : highOfPacked (Bare.lowD d) (packE (digits d w1)) = w1 := by
    rw [← (Bare.readsLow d).2.2.2.2.2.1, Layer.highOfPacked_packE]
  -- round 1
  let g₁ := C.digest (.attempt lab 0 l msg)
  let q₁ : Fin p.N → Fin 308 → Fq := padOf T fun a b => C.value σ r (.inr a) (.inr b) (.pad1 g₁)
  obtain ⟨s₄, d₄, e₄, a₄⟩ := runs_forEach (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (T := T)
    (f := fun j => play (.round1 (x j) msg)) (v := fun j => some ((sh j).2.2.1 + q₁ j)) none
    (fun s' => s' = { s₃ with msg1 := s'.msg1, chain := s'.chain }) (fun s' j => s'.msg1 (x j) = none)
    (fun s' j => s'.msg1 (x j) = some msg ∧ s'.chain (x j) = g₁) (fun j hj s' a1 a2 => by
      have := round1_runs (cap := cap) (H := H) (E := E) (sl := sl) (s := s') (y := tk j) (j := j) (lab := lab) (l := l) (msg := msg) hm
        (tied _) (by rw [a1]; exact took j hj) (htk j).1 (htk j).2.1 a2
      rw [(htk j).2.2] at this
      exact ⟨_, this, by rw [a1], ⟨update_self .., update_self ..⟩,
        fun i hi => ⟨(update_of_ne (xne hi) ..).trans, fun q => ⟨(update_of_ne (xne hi) ..).trans q.1, (update_of_ne (xne hi) ..).trans q.2⟩⟩⟩)
    (s := s₃) rfl fun j _ => (z₄ _).1
  have r1 : own.2.2.1 + ∑ j ∈ T, (if j ∈ T then some ((sh j).2.2.1 + q₁ j) else none).getD 0 = packE (digits d w1) := by
    rw [sum_congr rfl fun j hj => by rw [if_pos hj, Option.getD_some], sum_add_distrib, sum_padOf, add_zero, t3]
  -- round 2
  let g₂ := C.digest (.reply g₁ (packE (digits d w1)))
  let q₂ : Fin p.N → Vec 5 Fq × Vec 6 Fq := padOf T fun a b => C.value σ r (.inr a) (.inr b) (.pad2 g₂)
  let o₂ (j : Fin p.N) : Vec 5 Fq × Vec 6 Fq := ((sh j).1 + 8 • scale c (Layer.weight T j • (kf j).1),
    (sh j).2.1 + 16 • A.app (scale c (Layer.weight T j • (kf j).1))) + q₂ j
  obtain ⟨s₅, d₅, e₅, a₅⟩ := runs_forEach (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (T := T)
    (f := fun j => play (.round2 (x j) (packE (digits d w1)))) (v := fun j => some (o₂ j)) none
    (fun s' => s' = { s₄ with e2 := s'.e2, chain := s'.chain }) (fun s' j => s'.e2 (x j) = none ∧ s'.chain (x j) = g₁)
    (fun s' j => s'.e2 (x j) = some (packE (digits d w1)) ∧ s'.chain (x j) = g₂) (fun j hj s' a1 a2 => by
      have := round2_runs (cap := cap) (H := H) (e := packE (digits d w1)) (y := tk j) (j := j) (lab := lab) (l := l) hm (tied _) (s := s')
        (by rw [a1, e₄]; exact took j hj) (htk j).1
        (by rw [a1]; exact (a₄ j hj).1) (by rw [a1, e₄]; exact key₃ j) a2.1
      rw [hhigh, a2.2, (htk j).2.2] at this
      exact ⟨_, this, by rw [a1], ⟨update_self .., update_self ..⟩, fun i hi =>
        ⟨fun q => ⟨(update_of_ne (xne hi) ..).trans q.1, (update_of_ne (xne hi) ..).trans q.2⟩,
          fun q => ⟨(update_of_ne (xne hi) ..).trans q.1, (update_of_ne (xne hi) ..).trans q.2⟩⟩⟩)
    (s := s₄) rfl fun j hj => ⟨by rw [e₄]; exact (z₄ _).2.1, (a₄ j hj).2⟩
  have r2 : (own.1, own.2.1) + ∑ j ∈ T, (if j ∈ T then some (o₂ j) else none).getD 0 =
      (xi + 8 • scale c (modq k.1), X + 16 • A.app (scale c (modq k.1))) := by
    rw [sum_congr rfl fun j hj => show _ = ((sh j).1, (sh j).2.1) +
        (8 • scale c (Layer.weight T j • (kf j).1), 16 • A.app (scale c (Layer.weight T j • (kf j).1))) + q₂ j by rw [if_pos hj]; rfl,
      sum_add_distrib, sum_padOf, add_zero, sum_add_distrib, Layer.sum_keyAt, hw, ← add_assoc, ← t1, ← t2]
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  -- round 3
  let g₃ := C.digest (.replies g₂ v.2.1 v.2.2)
  let q₃ : Fin p.N → Layer.Third L p.N := padOf T fun a b => C.value σ r (.inr a) (.inr b) (.pad3 g₃)
  let seed (j : Fin p.N) : L.F := C.value σ r (.inr j) (.inr j) (.draw g₃)
  let G (j : Fin p.N) (g : L.F) : Fin 640 → Fq := C.plain (.lock g₃ j g)
  let o₃ (j : Fin p.N) : Layer.Third L p.N := ((sh j).2.2.2.1 + G j (seed j),
    lockOf L T j (sh j) (kf j) (K j) (seed j) c (image A k) (L.pack (packE (digits d w1), v.2))) + q₃ j
  let r3 (j : Fin p.N) : Option (Layer.Third L p.N) := if j ∈ T then (if Passes d (image A k) c v then some (o₃ j) else none) else none
  obtain ⟨s₆, d₆, e₆, a₆⟩ := runs_forEach (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (T := T)
    (f := fun j => play (.round3 (x j) v.2.1 v.2.2)) (v := fun j => if Passes d (image A k) c v then some (o₃ j) else none) none
    (fun s' => s' = { s₅ with v3 := s'.v3 }) (fun s' j => s'.v3 (x j) = none) (fun s' j => s'.v3 (x j) = some v.2) (fun j hj s' a1 a2 => by
      have := round3_runs (cap := cap) (H := H) (psi := v.2.1) (psi' := v.2.2) (y := tk j) (j := j) (lab := lab) (l := l) hm (tied _) (s := s')
        (by rw [a1, e₅, e₄]; exact took j hj) (htk j).1
        (by rw [a1, e₅]; exact (a₄ j hj).1) (by rw [a1]; exact (a₅ j hj).1) (by rw [a1, e₅, e₄]; exact key₃ j) a2
      rw [hhigh, (htk j).2.2, show s'.chain (j, r, lab, 0, l) = g₂ by rw [a1]; exact (a₅ j hj).2, ← (Bare.readsLow d).2.2.2.2.2.2,
        show ((s'.keyProc (keyDealer j) r).map (·.key)).getD 0 = K j by rw [a1, e₅, e₄]; exact hK j] at this
      exact ⟨_, this, by rw [a1], update_self .., fun i hi => ⟨(update_of_ne (xne hi) ..).trans, (update_of_ne (xne hi) ..).trans⟩⟩)
    (s := s₅) rfl fun j _ => by rw [e₅, e₄]; exact (z₄ _).2.2
  let locks := own.2.2.2.2 + ∑ j ∈ T, ((r3 j).getD 0).2
  obtain ⟨s₇, d₇, e₇, -⟩ := runs_forEach (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (T := T)
    (f := fun j => play (.oracle (.lock g₃ j (locks j)))) (v := fun j => G j (locks j)) 0 (fun s' => s' = s₆) (fun _ _ => True)
    (fun _ _ => True) (fun j _ s' a1 _ => ⟨s', rfl, a1, trivial, fun _ _ => ⟨id, id⟩⟩) (s := s₆) rfl fun _ _ => trivial
  rw [e₇] at d₇
  refine ⟨GyreHelped.Witness.signatureOf A (image A k) (ctOf H mu w1) c v
      (own.2.2.2.1 + ∑ j ∈ T, (((r3 j).getD 0).1 - if j ∈ T then G j (locks j) else 0)), s₆, ?_, by rw [e₆, e₅, e₄],
    fun j hj => ⟨by rw [e₆, e₅]; exact (a₄ j hj).1, by rw [e₆]; exact (a₅ j hj).1, a₆ j hj⟩, fun ok => ?_, fun φ hφ => ?_⟩
  rotate_left 2
  · refine d₄.never (d₄.quiet fun j _ => never_play (hφ.round1 ..)) ((congrArg (fun e => Never C cap H E sl φ
      (from2 r H E (rho, image A k) (Bare.lowD d) T l msg own lab e) (s₄, B)) r1).mpr
      (d₅.never (d₅.quiet fun j _ => never_play (hφ.round2 ..)) ?_))
    refine (congrArg (fun y : Vec 5 Fq × Vec 6 Fq => Never C cap H E sl φ (from3 r H E (rho, image A k) (Bare.lowD d) T l msg own lab
      (packE (digits d w1)) (y.1, y.2 - 16 • scale (cOf H mu (highOfPacked (Bare.lowD d) (packE (digits d w1)))) (image A k))) (s₅, B)) r2).mpr ?_
    unfold from3
    dsimp only
    rw [hhigh, ← Layer.round2_eq, add_sub_cancel_right]
    exact d₆.never (d₆.quiet fun j _ => never_play (hφ.round3 ..)) (Runs.never (a := g₁) rfl (hφ.hash ..) (Runs.never (a := g₂) rfl (hφ.hash ..)
      (Runs.never (a := g₃) rfl (hφ.hash ..) (d₇.never (d₇.quiet fun j _ => never_play (hφ.early _ _ rfl)) trivial))))
  · refine d₄.bind ((congrArg (fun e => Runs C B cap H E sl (from2 r H E (rho, image A k) (Bare.lowD d) T l msg own lab e) s₄ _ s₆) r1).mpr
      (d₅.bind ?_))
    refine (congrArg (fun y : Vec 5 Fq × Vec 6 Fq => Runs C B cap H E sl (from3 r H E (rho, image A k) (Bare.lowD d) T l msg own lab
      (packE (digits d w1)) (y.1, y.2 - 16 • scale (cOf H mu (highOfPacked (Bare.lowD d) (packE (digits d w1)))) (image A k))) s₅ _ s₆) r2).mpr ?_
    unfold from3
    dsimp only
    rw [hhigh, ← Layer.round2_eq, add_sub_cancel_right]
    exact d₆.bind (Runs.bind (a := g₁) rfl (Runs.bind (a := g₂) rfl (Runs.bind (a := g₃) rfl (d₇.bind rfl))))
  have e3 (j) (hj : j ∈ T) : (r3 j).getD 0 = o₃ j := by simp only [r3, if_pos hj, if_pos ok, Option.getD_some]
  have opened (i) (hi : i ∈ T) : locks i = seed i := by
    have h1 := congrFun (Layer.lock_sum_honest L (S := T) (C := ∅) A k (share := sh) (key := kf) K seed c
      (L.pack (packE (digits d w1), v.2)) (fun i _ a => hσ i a) t5) i
    have h2 := congrFun (congrArg Prod.snd (show ∑ j ∈ T, q₃ j = 0 from sum_padOf ..)) i
    simp only [sdiff_empty, hi, if_true, notMem_empty, if_false, inter_empty, sum_empty, zero_add, Finset.sum_apply] at h1
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_zero, Pi.zero_apply] at h2
    show (own.2.2.2.2 + ∑ j ∈ T, ((r3 j).getD 0).2) i = _
    rw [sum_congr rfl fun j hj => by rw [e3 j hj]]
    simp only [o₃, Prod.snd_add, Pi.add_apply, Finset.sum_apply, sum_add_distrib]
    erw [h1, h2, sub_self]
    simp [Layer.dot]
  rw [← GyreHelped.Witness.signatureOf_modq _ _ _ _ _ _ hb]
  refine congrArg (GyreHelped.Witness.signatureOf A (image A k) (ctOf H mu w1) c v) ?_
  rw [sum_congr rfl fun j hj => show _ = (sh j).2.2.2.1 + (q₃ j).1 by
    rw [if_pos hj, opened j hj, e3 j hj]
    simp only [o₃, Prod.fst_add]
    abel, sum_add_distrib, ← Prod.fst_sum (f := q₃), show ∑ j ∈ T, q₃ j = 0 from sum_padOf .., ← t4]
  simp

/-- **The hand-off and the rounds.** Each sender spends the group, each signer takes one label and records the message and the
attempt's true view; if the view passes the test, the coordinator ends in the attempt's signature; and each move gets the reply of an
honest run. -/
theorem coord_runs (hm : C.Meets σ r) (hN : p.N ≤ cap) {kid rid : Digest} {outs keys kf} {rho : Rho} {k : Pair}
    {K} {u : Both p L κ} (h : Primed C σ r E sl kid rid outs keys kf (rho, image (E rho) k) K u) {T : Finset (Fin p.N)} {level : ℕ}
    {senders : Finset (Fin p.M)} (hT : #T = p.T) (hl : level ∈ p.levels) (h1 : p.D₀ + p.h + level - 1 < #senders)
    (h2 : p.M + p.h < 2 * #senders) (hne : T.Nonempty) {P : Pub p} (hP : ∀ b ∈ senders, pubOf (outs b) = P) {l : Fin p.κ} {d : Vec 6 Fq}
    (hd : P l = (false, Bare.lowD d)) (hw : ∑ j ∈ T, Layer.weight T j • (kf j).1 = modq k.1)
    (hσ : ∀ i a, ∑ j ∈ T, Layer.weight T j • (kf j).2 i a = Layer.sigma L (E rho) k (K i) a)
    {xi : Vec 5 Fq} {X : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} {m : Vec 5 ℤ} (hb : ∀ i, -292 ≤ m i ∧ m i ≤ 283)
    (tot : Deal.handoffHeld senders (fun b => shareOfVals L T (outs b).xi (outs b).x (outs b).e (fun i => ((outs b).m i).value)
      fun i e => sl.elt ((keys b).levels level i e)) l = shareOfVals L T xi X (digits d w1) (modq m) K) (msg : Bytes) :
    let mu := muOf H (.of (rho, E rho) (image (E rho) k)) msg
    let c := cOf H mu w1
    let v : Gyre.Online.View := (w1, xi + 8 • scale c (modq k.1), X - 16 • scale c (modq k.2))
    let y := exec (step C cap H E sl) (coord H E r (rho, image (E rho) k) kid rid P T level senders l msg) u
    y.2.1 = { u.1 with
        spent := y.2.1.spent, nonces := y.2.1.nonces, takes := y.2.1.takes, msg1 := y.2.1.msg1, e2 := y.2.1.e2
        v3 := y.2.1.v3, chain := y.2.1.chain } ∧
      y.2.1.Signed r msg ∧ (∀ b ∈ senders, (b.val, 0) ∈ y.2.1.spent) ∧
      (∃ lab, (lab, 0, l) ∈ y.2.1.lanes r ∧ ∀ j ∈ T, (∃ y', y.2.1.took (j, r, lab, 0, l) = some (y', Bare.lowD d)) ∧
        y.2.1.msg1 (j, r, lab, 0, l) = some msg ∧ y.2.1.e2 (j, r, lab, 0, l) = some (packE (digits d w1)) ∧
        y.2.1.v3 (j, r, lab, 0, l) = some v.2) ∧
      (Passes d (image (E rho) k) c v → y.1 = Gyre.Online.signature (E rho) (image (E rho) k) (ctOf H mu w1) c v m) ∧
      ∀ φ, Spares φ (Passes d (image (E rho) k) c v) →
        Never C cap H E sl φ (coord H E r (rho, image (E rho) k) kid rid P T level senders l msg) u := by
  intro mu c v
  obtain ⟨s, B⟩ := u
  set A := E rho
  obtain ⟨z₁, z₂, z₃, z₄⟩ : Unsigned s := h.rest
  have tied : ∀ a, C.Tied σ r B a := h.tied
  have holder : ∀ i, s.holderKey E sl i r = some (kid, kf i, rho, image A k) := h.holder
  let ν (i : Fin p.N) := C.nonce r (.inr i) (.inr 0)
  let rq : Request p := ⟨[0], T, ν, level, senders⟩
  have hR : rq.Rules := ⟨by simp [rq], by simp [rq], hT, hl, h1, h2⟩
  let lab := C.digest (.label kid rid rq [P])
  let hand (b : Fin p.M) (j : Fin p.N) : Share L p.N := C.value σ r (.inl b) (.inr j) (.handoff lab 0)
  let pt (b : Fin p.M) : Share L p.N := shareOfVals L T (outs b).xi (outs b).x (outs b).e (fun i => ((outs b).m i).value)
    fun i e => sl.elt ((keys b).levels level i e)
  let sent (b : Fin p.M) : List (Share L p.N) × (Fin p.N → Key) := if b ∈ senders then ([Deal.handoffSent T (pt b) (hand b)],
    fun j => if j ∈ T then C.mac σ r (.inl b) (.inr j) (.label lab) else 0) else ([], 0)
  let tk := takeOf C σ r lab rq P
  let x (j : Fin p.N) : Attempt p := (j, r, lab, 0, l)
  let sh (j : Fin p.N) : Share L p.N := (tk j).share (x j)
  let own : Share L p.N := Deal.handoffHeld senders (fun b => (sent b).1.headD 0) l
  have tot' : own + ∑ j ∈ T, sh j = shareOfVals L T xi X (digits d w1) (modq m) K := by
    rw [← tot]
    show Deal.handoffHeld _ _ _ + ∑ j ∈ T, Deal.handoffHeld senders (fun a => if a ∈ senders then hand a j else 0) l = _
    unfold Deal.handoffHeld
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    simp only [sent, if_pos hb, List.headD_cons, Deal.handoffSent, ← smul_sum, ← smul_add, sub_add_cancel]
    rfl
  -- nonces
  obtain ⟨s₁, d₁, e₁, -, -, a₁⟩ := runs_each (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl)
    (f := fun i => play (.nonce i r)) (v := fun i => some (i.val, ν i))
    (fun n s' => s' = { s with nonces := s'.nonces } ∧ s'.nonces.length = n ∧ (∀ e ∈ s'.nonces, e.1.val < n) ∧
      ∀ i : Fin p.N, i.val < n → (i, r, ν i, true) ∈ s'.nonces) (fun i s' ⟨a1, a2, a3, a4⟩ => by
      refine ⟨_, a2 ▸ nonce_runs (tied _) (by rw [a1]; exact (holder i).symm ▸ rfl) (by have := i.2; omega)
        (fun e he q => by have := a3 e he; rw [q] at this; omega), by rw [a1], by simp [a2], fun e he => ?_, fun j hj => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · have := a3 e he; omega
        · rw [List.mem_singleton.1 he]; exact Nat.lt_succ_self _
      · by_cases q : j = i
        · subst q; simp [ν]
        · exact List.mem_append_left _ (a4 j (by have : j.val ≠ i.val := fun e => q (Fin.ext e); omega)))
    (s := s) ⟨rfl, by simp [z₂], by simp [z₂], by simp⟩
  -- the hand-off
  obtain ⟨s₂, d₂, e₂, a₂⟩ := runs_forEach (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (T := senders)
    (f := fun b => play (.handoff b.val rq)) (v := fun b => ([Deal.handoffSent T (pt b) (hand b)],
      fun j => if j ∈ T then C.mac σ r (.inl b) (.inr j) (.label lab) else 0)) ([], 0) (fun s' => s' = { s₁ with spent := s'.spent })
    (fun s' b => (b.val, 0) ∉ s'.spent) (fun s' b => (b.val, 0) ∈ s'.spent) (fun b hb s' a1 a2 => by
      obtain ⟨y, y1, y2, y3, y4, h0, o, y5, y6⟩ := h.batch b
      have := handoff_runs (cap := cap) (H := H) (s := s') (rq := rq) hm (tied _) (by rw [a1, e₁]; exact y1) y2 y3 y4 h0 y5
        (by rw [a1, e₁]; exact h.helper b) hR hb rfl a2 (y6 ▸ hP b hb)
      rw [y6] at this
      refine ⟨_, this, by rw [a1], by simp, fun i hi => ⟨fun q => ?_, List.mem_append_left _⟩⟩
      simpa [q] using fun e => hi (Fin.ext e)) (s := s₁) rfl fun b _ => by rw [e₁]; simp [z₁]
  -- the takes
  obtain ⟨s₃, d₃, ⟨e₃, b₃⟩, a₃⟩ := runs_forEach (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (T := T)
    (f := fun i => play (.accept i r rid rq [P] (∑ b ∈ senders, (sent b).2 i))) (v := fun _ => true) false
    (fun s' => s' = { s₂ with nonces := s'.nonces, takes := s'.takes } ∧ ∀ y ∈ s'.takes, y = tk y.i)
    (fun s' i => (i, r, ν i, true) ∈ s'.nonces) (fun s' i => tk i ∈ s'.takes) (fun i hi s' ⟨a1, a3⟩ a2 => by
      obtain ⟨ns, b1, b2⟩ := accept_runs (cap := cap) (H := H) (s := s') (rq := rq) (rid := rid) (P := P) hm (tied _)
        (by rw [a1, e₂, e₁]; exact holder i) a2 hR hi rfl
      rw [show ∑ b ∈ senders, (sent b).2 i = ∑ b ∈ senders, C.mac σ r (.inl b) (.inr i) (.label lab) from
        sum_congr rfl fun b hb => by simp only [sent, if_pos hb, if_pos hi]]
      exact ⟨_, b1, ⟨by rw [a1], fun y hy => (List.mem_append.1 hy).elim (a3 y) fun q => by rw [List.mem_singleton.1 q]; rfl⟩, by simp [tk, lab],
        fun j hj => ⟨fun q => b2 _ q hj, List.mem_append_left _⟩⟩) (s := s₂) ⟨rfl, by rw [e₂, e₁]; simp [z₃]⟩
    fun i _ => by rw [e₂]; exact a₁ i i.2
  have took (j) (hj : j ∈ T) : s₃.took (x j) = some (tk j, Bare.lowD d) := took_takeOf rfl hd b₃ (a₃ j hj)
  have key₃ (j) : s₃.holderKey E sl j r = some (kid, kf j, rho, image A k) := by rw [e₃, e₂, e₁]; exact holder j
  obtain ⟨z, s₆, d₆, e₆, a₆, b₆, n₆⟩ := rounds_run (cap := cap) (H := H) hm tied (tk := tk) (lab := lab) (T := T) (fun _ => ⟨rfl, rfl, rfl⟩) took key₃
    (fun j => by rw [e₃, e₂, e₁]; exact h.own j) (fun x => by rw [e₃, e₂, e₁]; exact z₄ x) hw hσ hb tot' msg
  have run : Runs C B cap H E sl (coord H E r (rho, image A k) kid rid P T level senders l msg) s z s₆ := by
    rw [← show (P l).2 = Bare.lowD d by rw [hd]] at d₆
    exact d₁.bind (d₂.bind (d₃.bind (Runs.bind (a := lab) rfl d₆)))
  intro y
  rw [show y = _ from run]
  obtain ⟨i, hi⟩ := hne
  have took₆ (j) (hj : j ∈ T) : s₆.took (x j) = some (tk j, Bare.lowD d) := by rw [e₆]; exact took j hj
  have mem : tk i ∈ s₆.takes := by rw [e₆]; exact a₃ i hi
  refine ⟨by rw [e₆, e₃, e₂, e₁], ⟨tk i, mem, rfl, 0, l, fun j hj => (a₆ j (mem_sdiff.1 hj).1).1⟩,
    fun b hb => by rw [e₆, e₃]; exact a₂ b hb, ⟨lab, mem_biUnion.2 ⟨tk i, ?_, mem_image.2 ⟨(0, l), mem_filter.2 ⟨?_, ?_⟩, rfl⟩⟩,
      fun j hj => ⟨⟨_, took₆ j hj⟩, a₆ j hj⟩⟩, b₆, fun φ hφ => ?_⟩
  rotate_left 3
  · replace n₆ := n₆ φ hφ
    rw [← show (P l).2 = Bare.lowD d by rw [hd]] at n₆
    exact d₁.never (never_each (χ := fun i y => y = some (i.val, ν i)) (fun i => never_play (hφ.nonce ..))
      fun i => congrFun (congrArg Prod.fst d₁) i) (d₂.never (d₂.quiet fun b _ => never_play (hφ.handoff ..))
      (d₃.never (d₃.quiet fun i _ => never_play (hφ.accept ..)) (Runs.never (a := lab) rfl (hφ.hash ..) n₆)))
  · exact List.mem_toFinset.2 (List.mem_filter.2 ⟨mem, decide_eq_true rfl⟩)
  · simp [tk, takeOf, rq]
  · exact (congrArg Option.isSome (took₆ i hi) :)
end GyreHelped.Links.Witness
