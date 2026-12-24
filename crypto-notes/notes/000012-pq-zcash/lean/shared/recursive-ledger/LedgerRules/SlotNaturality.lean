import LedgerRules.SlotRequirements
/-! Any slot: naturality of the node, width of archived views. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Criterion List
variable {W W' : Type} [DecidableEq W] [DecidableEq W'] {o : Ops W} {o' : Ops W'} {f : W → W'} {P : Par} {H : Hist} {Ok : OrdC}
theorem Law1.apply_nat (L : Law1 P H Ok) (h : OH o o' f) (s : St W (H.S W)) (b : Blk W) (ms : List W) :
    apply o' P H (mapSt f (L.map f) s) (mapBlk f b) (ms.map f) = (apply o P H s b ms).map (mapSt f (L.map f)) := by
  have one : (mapBlk f b).all Pack.one = b.all Pack.one := by
    simp only [mapBlk, List.all_map]; congr 1; funext k
    simp only [Function.comp, Pack.one, List.all_map, List.head?_map]; congr 1; funext y
    cases k.head? with
    | none => rfl
    | some z => show (_ && _) = (_ && _); simp only [mapE, beq_map h]
  have ck : (mapBlk f b).flatten.flatMap ((mapSt f (L.map f) s).cks P H.exp) = b.flatten.flatMap (s.cks P H.exp) := by
    simp only [mapBlk, ← List.map_flatten, List.flatMap_map, cks_nat h]
  have sp := sp_nat h (P := P) (L.map f) s
  have st := L.step_nat h s.hs s.n (b.view o P ms)
  have len : ((mapBlk f b).leaves ++ ms.map f).length = (b.leaves ++ ms).length := by simp [leaves_nat h]
  have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
  have bm : ∀ {α β γ : Type} (x : Except Ck α) (k : α → Except Ck γ) (k0 : α → Except Ck β) (g : β → γ),
      (∀ a, k a = (k0 a).map g) → (x >>= k) = (x >>= k0).map g := fun x _ _ _ e => by cases x; rfl; exact e _
  unfold apply; rw [len, one, ck, sp, view_nat h]
  refine bm _ _ _ _ fun _ => bm _ _ _ _ fun _ => bm _ _ _ _ fun _ => ?_
  dsimp only [mapSt]; rw [st]
  cases H.step o s.hs s.n (b.view o P ms); rfl
  simp only [Except.map, bind, Except.bind, pure, Except.pure, mapV, mapSt, push_nat h, froot_nat h, L.root_nat h, fn, id] at an ⊢
  simp only [an, push_nat h, List.map_cons, List.filter_map, Prod.map, id]
  congr 2; split <;> simp [mapFr, List.filterMap_map, List.map_filterMap, List.getLast?_map]
  cases s.spf.getLast? with | none => rfl | some z => cases z <;> rfl
theorem Law1.genesis_nat (L : Law1 P H Ok) (h : OH o o' f) : genesis o' P H = mapSt f (L.map f) (genesis o P H) := by
  have nw : ∀ d, (Fr.new d : ChainCircuits.Fr W') = mapFr f (Fr.new d) := fun d => by simp [Fr.new, mapFr]
  have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
  have e : (Fr.new (P.lgE + 1) ++ [some (f (zero o))] : ChainCircuits.Fr W') = mapFr f (Fr.new (P.lgE + 1) ++ [some (zero o)]) := by simp [Fr.new, mapFr]
  have r := L.root_nat h H.init
  rw [L.map_init] at r
  simp only [fn, id] at an
  simp only [genesis, mapSt, zero_nat h, e, r, List.map_cons, List.map_nil, Prod.map, id, L.map_init]
  rw [nw P.dH, an, push_nat h]
theorem Law1.arch_nat (L : Law1 P H Ok) (h : OH o o' f) (ch : List (Blk W)) : arch o' P H (ch.map (mapBlk f)) =
    ⟨mapSt f (L.map f) (arch o P H ch).st, (arch o P H ch).leaves.map (·.map f), (arch o P H ch).views.map (mapV f), (arch o P H ch).ancs.map (mapAn f)⟩ := by
  have nw : ∀ d, (Fr.new d : ChainCircuits.Fr W') = mapFr f (Fr.new d) := fun d => by simp [Fr.new, mapFr]
  induction ch with
  | nil =>
    have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
    have e : (Fr.new (P.lgE + 1) ++ [some (f (zero o))] : ChainCircuits.Fr W') = mapFr f (Fr.new (P.lgE + 1) ++ [some (zero o)]) := by simp [Fr.new, mapFr]
    have r := L.root_nat h H.init; rw [L.map_init] at r
    simp only [fn, id] at an
    simp only [arch, List.map_nil, List.foldr_nil, Arch.init, genesis, r, L.map_init, mapSt, mapAn, zero_nat h, e, List.map_cons, Prod.map, id]
    rw [nw P.dH, an, push_nat h]
  | cons b r ih =>
    have a := L.apply_nat h (arch o P H r).st b []
    have v := view_nat h (P := P) b []
    have sp := sp_nat h (P := P) (L.map f) (arch o P H r).st
    simp only [arch, List.map_cons, List.foldr_cons, List.map_nil] at ih a v sp ⊢
    rw [ih]; generalize List.foldr _ _ r = A at a sp ⊢
    unfold Arch.push; dsimp only; erw [a, sp]
    cases apply o P H A.st b [] with
    | error e => rfl
    | ok s => simp only [Except.map, v, leaves_nat h, List.map_append, List.map_cons, List.map_nil, List.append_nil, mapAn, ← froot_nat h, ← L.root_nat h]; rfl
theorem arch_wide (hP : P.Ok) : ∀ ch : List (Blk W), ∀ v ∈ (arch o P H ch).views, v.pairs.length ≤ P.room
  | [] => nofun
  | b :: ch => by
    show ∀ v ∈ ((arch o P H ch).push o P H b).views, _
    unfold Arch.push; split
    · exact arch_wide hP ch
    · next e =>
      refine all_app (arch_wide hP ch) (all_one (Nat.le_trans ?_ ((apply_iff hP).1 e).1.2.1))
      simp only [Blk.view, Blk.leaves, Body.leaves, append_nil, length_flatMap, length_map, length_append]
      induction b.flatten with | nil => exact Nat.le_refl _ | cons a r ih => simp only [map_cons, sum_cons]; omega
/-- the part of the law that reads no class of orders -/
class HL (P : Par) (Hs : Hist) : Type 1 where law : PLaw P Hs fun _ => False
@[reducible] def Law1.weak {Hs} (L : PLaw P Hs Ok) : HL P Hs := ⟨{ L with build_re := fun _ _ _ _ z => z.elim }⟩
abbrev mapS (P : Par) (Hs : Hist) [HL P Hs] {A B : Type} (f : A → B) := (HL.law (P := P) (Hs := Hs)).map f
/-- Rerun for plays whose orders lie in a class (ObliviousO and PrivOnO are in SlotPrivacyNotions) -/
def RerunO (D : Design) (ok : (Term → Term → Bool) → Prop) : Prop := ∀ accts roles (p : Play D accts roles) (lt : Term → Term → Bool),
  noDisk p.x = true → StrictTotal lt → ok p.lt → ok lt →
  (∀ a b, Term.known (p.seen 1).words a = true → Term.known (p.seen 1).words b = true → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.ms.map Move.input = p.ms.map Move.input ∧
    (∀ mde, fair mde q.w = fair mde p.w) ∧ q.w.view.tail = p.w.view.tail ∧
    ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l)
end LedgerRules.PassiveSlot
