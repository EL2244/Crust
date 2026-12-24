import LedgerRules.NodeAggregation
import LedgerRules.NodeOrderWithEnds
/-! Game agg in the tower view: a merged pool pack shows one fresh word a leaf and one anchor word, so the size clause holds up to 15 leaves. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List PrivateDiskNode
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Slot o P Hs} {mde : Mode} {E : Env W} {Q : W → Prop} {em : Bool} {low : W → U}
  {w : World (cQ o P em Hs low none)} {G : Ghost (cQ o P em Hs low none)}
theorem dups_le : ∀ n {r l : List W}, r.length ≤ n → l ⊆ r → l.eraseDups.length ≤ n
  | _, _, [], _, _ => by simp
  | 0, r, a :: _, h, s => by have := length_pos_of_mem (s (.head _)); omega
  | n + 1, r, a :: l, h, s => by
    rw [eraseDups_cons]
    exact Nat.succ_le_succ (dups_le n (r := r.erase a) (by rw [length_erase_of_mem (s (.head _))]; omega) fun x m =>
      (mem_erase_of_ne (by simpa using (mem_filter.1 m).2)).2 (s (.tail _ (mem_filter.1 m).1)))
variable (o P) in
/-- every part is a leaf of one body of the pack -/
def Leafy (k : Pack W × List (Piece W)) : Prop := ∀ y ∈ k.2, ∃ a u, ∃ b ∈ k.1, y = ⟨0, a, u, [b.1.m o P], []⟩ ∧ a < 2 ^ 64
theorem leafy_agg {ch op ks co k st} (e : (cQ o P em Hs low none).agg ch op ks co = some (k, st)) (h : ∀ k ∈ ks, Leafy o P k) : Leafy o P k := by
  obtain ⟨r, _, q⟩ := Option.map_eq_some_iff.1 e
  rw [← (Prod.mk.inj q).1]
  intro y m
  obtain ⟨y, m1, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
  obtain ⟨m1, lv⟩ := mem_filter.1 m1
  obtain ⟨k, g, m⟩ := mem_flatMap.1 m1
  obtain ⟨a, u, b, _, rfl, l⟩ := h k ((PoolPackProfiles.mem_ite_or g).elim (·) mem_of_mem_take) y m
  simp only [any_cons, any_nil, Bool.or_false] at lv
  obtain ⟨_, m2, e2⟩ := mem_map.1 (mem_sortOn.1 (contains_iff_mem.1 lv))
  obtain ⟨b', m3, rfl⟩ := mem_map.1 m2
  refine ⟨a, u, b', m3, ?_, l⟩
  simp only [filter_cons, lv, filter_nil, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, append_nil]
  rw [← e2]; exact congrArg (Piece.mk _ _ _ _) mergeSort_nil
theorem leafy_hon (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w G) {k} (h : Hon E w k) (m : some k ∈ w.packs) : Leafy o P k.pack := by
  induction h with
  | plan a =>
    obtain ⟨x, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
    obtain ⟨_, ch, j, an, ws, fee, _, ha, _, q⟩ := PrivateDiskNode.pack_bodyS i m a e
    rw [q]
    exact forall_mem_singleton.2 ⟨_, _, _, .head _, rfl, ((archOk hP law ch).spec.anc.opn j an ha).1 ▸ arch_n hP law ha⟩
  | agg mk _ _ e _ _ ih => exact leafy_agg e (forall_mem_map.2 fun k g => ih k g (mk k g))
theorem count_parts {k : Pack W} {l : List (Piece W)} (h : Leafy o P (k, l)) :
    (Doc.list (l.map Piece.doc)).size = 5 * l.length ∧ (Doc.list (l.map Piece.doc)).words.length = 2 * l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons y r ih =>
    have ih := ih fun y m => h y (.tail _ m)
    obtain ⟨a, u, b, _, rfl, l⟩ := h y (.head _)
    have e : (Piece.doc ⟨0, a, u, [b.1.m o P], []⟩).size = 5 := by rw [Piece.doc]; sz; rw [size_nat l]; rfl
    have e' : (Piece.doc ⟨0, a, u, [b.1.m o P], []⟩).words.length = 2 := rfl
    rw [map_cons, Doc.list, Doc.size, Doc.words, length_append, e, e', length_cons]; omega
theorem deep [f : Flo P Hs] (hP : P.Ok) : 24 ≤ P.dH := by
  have := Nat.le_trans f.life (Nat.mul_le_mul_left _ (show _ ≤ 2 ^ (P.dH - P.lgE) from
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _))))
  rw [Par.E, ← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide)] at this
  have := hP.d.1; omega
theorem slim_leafy (kn : Knows o E Q) {k : Pack W × List (Piece W)} {a} (lf : Leafy o P k) (on : ∀ y ∈ k.1, y.2 = a) (h : a.1 < 2 ^ 64) (g : DQ Q (dPack k.1))
    (d : 24 ≤ P.dH) (s : k.2.length ≤ 15) : slim (c := cQ o P em Hs low none) E ((cQ o P em Hs low none).docPack k) ((k.1.map (·.1)).map dBody) = true := by
  have := count_S (o := o) (P := P) (k := k.1) fun y m => on y m ▸ h
  have := count_parts (k := k.1) (l := k.2) lf
  have e1 : ((cQ o P em Hs low none).docPack k).words = (dPackS o P k.1).words ++ (Doc.list (k.2.map Piece.doc)).words := rfl
  have e2 : ((cQ o P em Hs low none).docPack k).size = max 1 (dPackS o P k.1).size + (Doc.list (k.2.map Piece.doc)).size := rfl
  have e3 : (cQ o P em Hs low none).bound = (4 * P.dH + 16, 8) := rfl
  have nw := new_S (P := P) kn on g
  have := dups_le 16 (r := a.2 :: k.2.map (·.word)) (l := ((cQ o P em Hs low none).docPack k).words.filter (!E.knows (((k.1.map (·.1)).map dBody).flatMap (·.words)) ·))
    (by simp; omega) fun x m => by
      obtain ⟨m, u⟩ := mem_filter.1 m
      have z : ∀ x ∈ (dPackS o P k.1).words, E.knows (((k.1.map (·.1)).map dBody).flatMap (·.words)) x = true ∨ x ∈ a.2 :: k.2.map (·.word) :=
        fun x m => (nw x m).imp_right fun e => by rw [e]; exact .head _
      refine Or.resolve_left (((PoolPackProfiles.dq_prof (c := coreV o P em Hs low (arch o P Hs)) (cap := none)).2 ⟨z, fun y my => ?_⟩) x m) (by simpa using u)
      obtain ⟨_, _, b, mb, e, _⟩ := lf y my
      refine PoolPackProfiles.dq_piece.2 ⟨.inr (.tail _ (mem_map_of_mem my)), ?_⟩
      rw [e]
      exact ⟨forall_mem_singleton.2 (dq_dl.1 z b mb _ (.head _)), nofun⟩
  simp only [slim, Bool.and_eq_true, decide_eq_true_eq, e2, e3]
  rw [e1, length_append] at *; omega
/-- the game whose size clause is waived for merged packs of more than 15 leaves -/
abbrev upTo15 (E : Env W) (k : Pack W × List (Piece W)) (all : List (Doc W)) : Bool :=
  slim (c := cQ o P em Hs low none) E ((cQ o P em Hs low none).docPack k) all || 15 < k.2.length
theorem no_aggGap [Flo P Hs] (ev : EnvOk o E) (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {ms} (r : run E (World.start _) ms = some w) (c : Cx o P (aggAll w (lvV.prof none) N.sc)) :
    wonAgg (c := cQ o P em Hs low none) (upTo15 (o := o) (P := P) (em := em) (Hs := Hs) (low := low) E) mde E w = false :=
  have i := run_inv r; have lf := fun k m h => leafy_hon c.ok N.toSound i ((i.pack k m).hon h) m
  no_aggN ev law vp pl kp kn r (fun _ _ _ _ _ _ _ _ p _ _ mu mv hu hv ⟨_, _, _, a1, _⟩ ⟨_, _, _, a2, _⟩ ⟨_, _, _, a3, _⟩ on h g =>
    Bool.or_eq_true_iff.2 ((Nat.lt_or_ge 15 p.pack.2.length).symm.imp (slim_leafy kn (leafy_agg a3 (forall_mem_cons.2 ⟨leafy_agg a1 (forall_mem_singleton.2 (lf _ mu hu)),
      forall_mem_singleton.2 (leafy_agg a2 (forall_mem_singleton.2 (lf _ mv hv)))⟩)) on h g (deep (Hs := Hs) c.ok)) decide_eq_true)) c
end LedgerRules.ChainCircuits.Variants.PartlessAgg
namespace LedgerRules.ChainCircuits.Nd
open Safe
variable {P : Par} {two em : Bool} {d m R : Nat}
/-- agg is met up to 15 leaves in the merged pack; past that every clause but size -/
def Agg15 (P : Par) (Hs : Hist) (em : Bool) (mde : Mode) : Prop := ∀ lt a b ms w, StrictTotal lt →
  run (symEnv a b lt) (World.start (node P Hs em none Term (symOps lt))) ms = some w →
  wonAgg (c := node P Hs em none Term (symOps lt)) (fun k all => slim (c := node P Hs em none Term (symOps lt)) (symEnv a b lt)
    ((node P Hs em none Term (symOps lt)).docPack k) all || 15 < k.2.length) mde (symEnv a b lt) w = false
theorem aggGap [Flo P (hGap P two R)] (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) : Agg15 P (hGap P two R) em mde :=
  fun lt _ _ _ _ t r => have ev := envOk_sym t
  Variants.PartlessAgg.no_aggGap (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [nv]; rfl)) ev (hGap_law _ two hP R (ord_of ev.ord) ev.num hl)
    (virtPub_empty nv) (hGap_pub two R) (Nat.le_add_right _ _) knows_sym r ⟨nc_sym lt _, ev.num, hP⟩
theorem aggGap_Q [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (mde) :
    Agg15 P (hQuad P two false d m R) em mde ∧ Agg15 P (hQuad P two false d m R).ended em mde :=
  have kp := fun lt (t : StrictTotal lt) => (hQuad_sync (R := R) (d := d) (m := m) h.ok (ord_of t) (hQuad_start h.start).1 (split_plain (symOps lt) P) h.wid.2).kept.1
  ⟨fun lt _ _ _ _ t r => have ev := envOk_sym t; have ho := ord_of ev.ord; have sp := split_plain (symOps lt) P; have ⟨hl, hm, hw, _⟩ := hQuad_start h.start
    Variants.PartlessAgg.no_aggGap (N := slotQuad h ev sp (nc_sym lt [])) ev (hQuad_law _ h.ok hl d m R ho ev.num sp hm hw) (virtPub_empty h.live.vt) (hQuad_pub ..)
      (kp lt t) knows_sym r ⟨nc_sym lt _, ev.num, h.ok⟩,
   fun lt _ _ _ _ t r => have ev := envOk_sym t; have ⟨law, _, _, pl⟩ := duties_end h t
    Variants.PartlessAgg.no_aggGap (N := .plain law.toSound (by rw [h.live.vt]; rfl)) ev law (virtPub_empty h.live.vt) pl (kp lt t) knows_sym r ⟨nc_sym lt _, ev.num, h.ok⟩⟩
end LedgerRules.ChainCircuits.Nd
#print axioms LedgerRules.ChainCircuits.Nd.aggGap
#print axioms LedgerRules.ChainCircuits.Nd.aggGap_Q
