import LedgerRules.OrderTransport
import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Documents, txid, claimed facts and postF of the core commute with maps of words; objects with related documents lift to pairs. -/
set_option linter.unusedSimpArgs false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {A B : Type} (f : A → B)
theorem dmap_dl {γ} (g : γ → Doc A) (l) : dmap f (dl g l) = dl (fun x => dmap f (g x)) l := by simp [dl, dmap_list, Function.comp_def]
theorem dl_map {γ δ} (g : γ → Doc A) (k : δ → γ) (l) : dl g (List.map k l) = dl (fun x => g (k x)) l := by simp [dl, Function.comp_def]
theorem dmap_ws (l) : dmap f (.ws l) = .ws (l.map f) := by simp [Doc.ws, dmap_list, Function.comp_def, dmap]
theorem dmap_dn (x) : dmap f (dn x) = dn x := rfl
theorem dmap_db (x) : dmap f (db x) = db x := rfl
local macro "nat" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [dmap_dl, dl_map, dmap_ws, dmap_dn, dmap_db, dmap_list,
  Doc.tup, Doc.bag, dmap, List.map_cons, List.map_nil, List.map_id, id, Prod.map_fst, Prod.map_snd, $l,*])
theorem n_path (p) : dPath (mapP (fn f) p) = dmap f (dPath p) := by nat [dPath, mapP]
theorem n_row (r : Row A U Bool) : dRow (r.map (fn f)) = dmap f (dRow r) := by nat [dRow, Row.map, n_path]
theorem n_link (r : ChainCircuits.Link A U Bool) : dLink (r.map (fn f)) = dmap f (dLink r) := by nat [dLink, ChainCircuits.Link.map]
theorem n_pos (r : Pos A U Bool) : dPos (r.map (fn f)) = dmap f (dPos r) := by nat [dPos, Pos.map, n_path, n_row]
theorem n_vw (r : VWit A U Bool) : dVW (r.map (fn f)) = dmap f (dVW r) := by nat [dVW, VWit.map, n_pos, n_row, n_link]
theorem n_lw (r : LWit A U Bool) : dLW (r.map (fn f)) = dmap f (dLW r) := by nat [dLW, LWit.map, n_path]
theorem n_wit (x) : dWit (mapW f x) = dmap f (dWit x) := by cases x <;> nat [dWit, mapW, n_lw, n_vw, n_row, SWit.map]
theorem n_fact (x) : dFact (mapF f x) = dmap f (dFact x) := by cases x <;> nat [dFact, mapF, VPub.map, SPub.map, mapG]
theorem n_facts (l) : dl dFact (List.map (mapF f) l) = dmap f (dl dFact l) := by nat [n_fact]
theorem n_ent (y) : dEnt (mapE f y) = dmap f (dEnt y) := by nat [dEnt, dBody, dHd, mapE, mapB]
theorem n_pack (k) : dPack (List.map (mapE f) k) = dmap f (dPack k) := by
  simp only [dPack, Doc.bag, dmap, dmap_list, List.map_map]; congr 3; funext y; exact n_ent f y
theorem n_blk (b) : dl dPack (mapBlk f b) = dmap f (dl dPack b) := by nat [mapBlk, n_pack]
def mapO (x : A × LWit A U Bool) : B × LWit B U Bool := (f x.1, x.2.map (fn f))
def dOp (x : A × LWit A U Bool) : Doc A := .cons (.w x.1) (dLW x.2)
theorem n_op (x) : dOp (mapO f x) = dmap f (dOp x) := by nat [dOp, mapO, n_lw]
theorem dmap_inj (i : ∀ a b, f a = f b → a = b) : ∀ d d', dmap f d = dmap f d' → d = d' := by
  intro d; induction d <;> intro d' <;> cases d' <;> simp only [dmap, Doc.w.injEq, Doc.n.injEq, Doc.cons.injEq, Doc.set.injEq, reduceCtorEq, imp_self]
  · exact i _ _
  · next a b _ _ => exact And.imp (a _) (b _)
  · next a _ => exact a _
theorem mapF_inj (i : ∀ a b, f a = f b → a = b) {x y} (e : mapF f x = mapF f y) : x = y :=
  (Laws.fact _ _).1 (dmap_inj f i _ _ (by rw [← n_fact, e, n_fact]))

section
variable {S} (u : BiU S)
include u
theorem lift2 {F : Type → Type} (mp : ∀ {A B : Type}, (A → B) → F A → F B) (doc : ∀ {A : Type}, F A → Doc A)
    (nat : ∀ {A B : Type} (f : A → B) x, doc (mp f x) = dmap f (doc x)) (inj : Laws.Inj (doc (A := Term)))
    {x x'} (h : PR (C2 S) (doc x) (doc x')) : ∃ y : F (W2 S), x = mp W2.l y ∧ x' = mp W2.r y :=
  let ⟨y, a, b⟩ := lift_doc u mp doc nat (fun a b => (inj a b).1) h; ⟨y, a, (inj _ _).1 b⟩
theorem lift_fact {x x'} (h : PR (C2 S) (dFact x) (dFact x')) : ∃ y : Fact (W2 S), x = mapF W2.l y ∧ x' = mapF W2.r y :=
  lift2 u mapF dFact n_fact Laws.fact h
theorem lift_wit {x x'} (h : PR (C2 S) (dWit x) (dWit x')) : ∃ y : Wit (W2 S), x = mapW W2.l y ∧ x' = mapW W2.r y :=
  lift2 u mapW dWit n_wit Laws.wit h
theorem lift_facts {x x'} (h : PR (C2 S) (dl dFact x) (dl dFact x')) : ∃ y : List (Fact (W2 S)), x = y.map (mapF W2.l) ∧ x' = y.map (mapF W2.r) :=
  lift2 u (F := fun A => List (Fact A)) (fun f => List.map (mapF f)) (dl dFact) n_facts (Laws.dl_iff Laws.fact) h
theorem lift_op {x x'} (h : PR (C2 S) (dOp x) (dOp x')) : ∃ y, x = mapO (W2.l (S := S)) y ∧ x' = mapO W2.r y :=
  lift2 u (F := fun A => A × LWit A U Bool) mapO dOp n_op (fun (_, _) (_, _) => by simp [dOp, Laws.lw _ _]) h
theorem lift_pack {x x'} (h : PR (C2 S) (dPack x) (dPack x')) : ∃ y : Pack (W2 S), x = y.map (mapE W2.l) ∧ x' = y.map (mapE W2.r) :=
  lift2 u (F := Pack) (fun f => List.map (mapE f)) dPack n_pack Laws.pack h
theorem lift_blk {x x'} (h : PR (C2 S) (dl dPack x) (dl dPack x')) : ∃ y : Blk (W2 S), x = mapBlk W2.l y ∧ x' = mapBlk W2.r y :=
  lift2 u (F := Blk) mapBlk (dl dPack) n_blk (Laws.dl_iff Laws.pack) h
theorem lift_ent {x d} (h : PR (C2 S) (dEnt x) d) : ∃ y, x = mapE (W2.l (S := S)) y ∧ d = dEnt (mapE W2.r y) :=
  lift_doc u (F := fun A => Body A × Nat × A) mapE dEnt n_ent (fun a b => (Laws.ent a b).1) h
end

variable {f} [DecidableEq A] [DecidableEq B] {o : Ops A} {o' : Ops B} (h : OH o o' f) {P : Par}
theorem chunks_map {γ δ} (g : γ → δ) (C) : ∀ c l, chunks C c (List.map g l) = (chunks C c l).map (·.map g)
  | 0, _ => rfl | c + 1, l => by simp only [chunks, List.map_cons, ← List.map_take, ← List.map_drop, chunks_map g C c]
include h
theorem tree_nat (t l) : tree o' t (List.map f l) = f (tree o t l) := by simp only [tree, List.length_map, root_nat h]
theorem m_nat (b : Body A) : (mapB f b).m o' P = f (b.m o P) := by
  have me : memoRoot o' (b.memo.map f) = f (memoRoot o b.memo) := by
    simp only [memoRoot, List.length_map, chunks_map, ← tree_nat h, List.map_map]; congr 2; funext l; exact (h.H ..).symm
  have u := fun c x => (h.hom.u P c x).symm
  simp only [Hd.m, mapB, h.H, List.map_cons, List.map_nil, List.length_map, me, tree_nat h, ← h.num, u]
  rw [show ∀ a b c d, f ((val o).pk a b c d) = (val o').pk a b c d from fun _ _ _ _ => h.num _, show ∀ a b, f ((val o).n2 a b) = (val o').n2 a b from fun _ _ => h.num _]
  rfl
theorem facts_nat (y : Body A × Nat × A) : (mapE f y).1.facts o' P (mapE f y).2.2 = (y.1.facts o P y.2.2).map (mapF f) := by
  have g : ∀ k, (y.1.As.map f).getD k (zero o') = f (y.1.As.getD k (zero o)) := fun k => zero_nat h ▸ getD_hom ..
  have v : ∀ k, (mapB f y.1).vpub o' P (f y.2.2) k = (y.1.vpub o P y.2.2 k).map (fn f) := fun k => by
    simp only [Body.vpub, VPub.map, mapB, Hd.prev, Hd.u, List.length_map, g, id, List.map_map, apply_ite f, ← zero_nat h, h.H, h.num,
      List.map_cons, List.map_nil, List.getElem?_map]
    congr 2; funext i; dsimp only [Function.comp]; cases y.1.pairs[k * P.C + i]? <;> simp [mapG, zero_nat h, Prod.map]
  have s : ∀ k, (mapB f y.1).spub o' P k = (y.1.spub o P k).map (fn f) := fun k => by
    simp only [Hd.spub, m_nat h, SPub.map]; simp only [mapB, Hd.prev, List.length_map, g, id]
  simp only [Body.facts, mapE, v, s, List.map_flatMap, List.map_append, apply_ite (List.map (mapF f)), List.map_cons, List.map_nil, mapF]
  simp only [mapB, List.length_map]
theorem pfacts_nat (k : Pack A) : Pack.facts o' P (k.map (mapE f)) = (k.facts o P).map (mapF f) := by
  simp only [Pack.facts, List.flatMap_map, List.map_flatMap, facts_nat h]
theorem postF_nat (x ps) : postF o' P (mapO f x) (List.map (mapF f) ps) = (postF o P x ps).map (mapF f) := by
  rcases ps with _ | ⟨y, _ | _⟩ <;> (try cases y) <;> try rfl
  next y =>
  have := unlift_nat (P := P) h [x.2] x.1
  simp only [postF, mapO, mapF, List.map_cons, List.map_nil] at this ⊢
  rw [this]
  by_cases e : unlift o P x.1 [x.2] = some y.anc
  · simp [e, VPub.map, mapF]
  · rw [ite_eq_right e, ite_eq_right]; rfl
    exact fun q => let ⟨a, p, q⟩ := Option.map_eq_some_iff.1 q; e (h.inj _ _ q ▸ p)
end DevicePrivacy.LedgerRules.Criterion
