import LedgerRules.QuadSlotPrivacy
import LedgerRules.SlotNaturality
import LedgerRules.BuiltSlotDials
/-! The built history slot (hQuad, hash not split) for the passive chain: dials d and m, naturality of the archive. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.BuiltQuadSlot
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.PassiveSlot List
variable [Dm]
variable {W W' : Type} [DecidableEq W] [DecidableEq W'] {o : Ops W} {o' : Ops W'} {f : W → W'} {P : Par} {two : Bool} {K : Nat}
theorem hx_pub : PubLaw o P (hx P two K) := hQuad_pub ..
variable (h : OH o o' f)
include h
theorem stepQd_nat (s t v) : (hx P two K).step o' (mapWinCh f s) t (mapV f v) = ((hx P two K).step o s t v).map (mapWinCh f) := by
  simp only [hx, hQuad, mapWinCh, mapV, fold_nat h]
  cases v.pairs.foldlM (Win.file P two t) s.1 with
  | error => rfl
  | ok w =>
    have k : ∀ c a b (l : List _), linkQuad (val o') (f c) a b (l.map f) = f (linkQuad (val o) c a b l) := fun c a b l =>
      ((h.H ..).trans (by simp only [map_cons]; erw [h.num]; rfl)).symm
    simp only [Except.map, mapWinCh, Ch.step, Win.roll, mapWin, getD_nat h, sort_nat h, topQuad_nat h.H h.num, k]
    congr 2 <;> (repeat' split) <;> rfl
theorem rootQuad_nat (s) : (hx P two K).root o' (mapWinCh f s) = f ((hx P two K).root o s) := getD_nat h _
section
variable {H : Hist} (mp : H.S W → H.S W') (sn : ∀ s t v, H.step o' (mp s) t (mapV f v) = (H.step o s t v).map mp) (rt : ∀ s, H.root o' (mp s) = f (H.root o s))
include sn rt
theorem applyG_nat (s : St W (H.S W)) (b : Blk W) (ms : List W) :
    apply o' P H (mapSt f mp s) (mapBlk f b) (ms.map f) = (apply o P H s b ms).map (mapSt f mp) := by
  have st := sn s.hs s.n (b.view o P ms)
  have one : (mapBlk f b).all Pack.one = b.all Pack.one := by
    simp only [mapBlk, List.all_map]; congr 1; funext k
    simp only [Function.comp, Pack.one, List.all_map, List.head?_map]; congr 1; funext y
    cases k.head? with
    | none => rfl
    | some z => show (_ && _) = (_ && _); simp only [mapE, beq_map h]
  have ck : (mapBlk f b).flatten.flatMap ((mapSt f mp s).cks P H.exp) = b.flatten.flatMap (s.cks P H.exp) := by
    simp only [mapBlk, ← List.map_flatten, List.flatMap_map, cks_nat h]
  have sp := sp_nat h (P := P) mp s
  have len : ((mapBlk f b).leaves ++ ms.map f).length = (b.leaves ++ ms).length := by simp [leaves_nat h]
  have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
  have bm : ∀ {α β γ : Type} (x : Except Ck α) (k : α → Except Ck γ) (k0 : α → Except Ck β) (g : β → γ),
      (∀ a, k a = (k0 a).map g) → (x >>= k) = (x >>= k0).map g := fun x _ _ _ e => by cases x; rfl; exact e _
  unfold apply; rw [len, one, ck, sp, view_nat h]
  refine bm _ _ _ _ fun _ => bm _ _ _ _ fun _ => bm _ _ _ _ fun _ => ?_
  dsimp only [mapSt]; rw [st]
  cases H.step o s.hs s.n (b.view o P ms); rfl
  simp only [Except.map, bind, Except.bind, pure, Except.pure, mapV, mapSt, push_nat h, froot_nat h, rt, fn, id] at an ⊢
  simp only [an, push_nat h, List.map_cons, List.filter_map, Prod.map, id]
  congr 2; split <;> simp [mapFr, List.filterMap_map, List.map_filterMap, List.getLast?_map]
  cases s.spf.getLast? with | none => rfl | some z => cases z <;> rfl
theorem archG_nat (z : mp H.init = H.init) (ch : List (Blk W)) : arch o' P H (ch.map (mapBlk f)) =
    ⟨mapSt f mp (arch o P H ch).st, (arch o P H ch).leaves.map (·.map f), (arch o P H ch).views.map (mapV f), (arch o P H ch).ancs.map (mapAn f)⟩ := by
  have nw : ∀ d, (Fr.new d : ChainCircuits.Fr W') = mapFr f (Fr.new d) := fun d => by simp [Fr.new, mapFr]
  induction ch with
  | nil =>
    have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
    have e : (Fr.new (P.lgE + 1) ++ [some (f (zero o))] : ChainCircuits.Fr W') = mapFr f (Fr.new (P.lgE + 1) ++ [some (zero o)]) := by simp [Fr.new, mapFr]
    have r := rt H.init; rw [z] at r
    simp only [fn, id] at an
    simp only [arch, List.map_nil, List.foldr_nil, Arch.init, genesis, r, z, mapSt, mapAn, zero_nat h, e, List.map_cons, Prod.map, id]
    rw [nw P.dH, an, push_nat h]
  | cons b r ih =>
    have a := applyG_nat (P := P) h mp sn rt (arch o P H r).st b []
    have v := view_nat h (P := P) b []
    have sp := sp_nat h (P := P) mp (arch o P H r).st
    simp only [arch, List.map_cons, List.foldr_cons, List.map_nil] at ih a v sp ⊢
    rw [ih]; generalize List.foldr _ _ r = A at a sp ⊢
    unfold Arch.push; dsimp only; erw [a, sp]
    cases apply o P H A.st b [] with
    | error e => rfl
    | ok s => simp only [Except.map, v, leaves_nat h, List.map_append, List.map_cons, List.map_nil, List.append_nil, mapAn, ← froot_nat h, ← rt]; rfl
end
theorem archQuad_nat (ch : List (Blk W)) : (arch o' P (hx P two K) (ch.map (mapBlk f))).ancs = (arch o P (hx P two K) ch).ancs.map (mapAn f) :=
  congrArg Arch.ancs (archG_nat (H := hx P two K) h (mapWinCh f) (stepQd_nat h) (rootQuad_nat h) rfl ch)
omit h in
theorem stepQd_ex (hP : P.Ok) {t} {v : View W} (k : ∀ g ∈ v.pairs, P.fit two t g) {s : Win W × Ch W} {w : Win W} (e : s.1 = w.strip) :
    (∃ s', (hx P two K).step o s t v = .ok s') ↔ ∃ w', Win.step o P two w t v = .ok w' := by
  obtain ⟨_, c⟩ := s; cases e
  exact ⟨fun ⟨s', a⟩ => let ⟨w', b, _⟩ := (stepQd o hP k w c).1 s' a; ⟨w', b⟩, fun ⟨w', b⟩ => (stepQd o hP k w c).2 w' b⟩
end LedgerRules.BuiltQuadSlot
