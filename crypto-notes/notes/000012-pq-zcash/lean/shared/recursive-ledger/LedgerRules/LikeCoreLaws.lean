import LedgerRules.LikeElevenGames
/-! The liveness laws for the recursive design, the wire order and the tower profile; those of the merging profile, profile W, are in ProfileBoxLaws. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extK extS extW extKw)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U}
theorem runS_own {F V Op : Type} [DecidableEq F] {R postF} {post : Op → List (F × V) → Option (F × V)} {ok : W × W → Bool} {r} :
    ∀ (T tab : List (F × V)), (∀ y ∈ T, ∃ s, R y.1 y.2 = some s ∧ s.all ok = true) →
      runS R postF post ok tab (T.map (fun y => .own y.1 y.2) ++ r) = runS R postF post ok (T.reverse ++ tab) r
  | [], _, _ => rfl
  | y :: T, tab, h => by
    obtain ⟨s, a, b⟩ := h y (.head _)
    simp only [map_cons, cons_append, runS, a, Option.bind_some, b, if_true, runS_own T _ fun z m => h z (.tail _ m), reverse_cons,
      append_assoc, nil_append]
theorem appK {s b s'} (h : apply o P Hs s b = .ok s') : (core o P Hs low).apply s b = some (s', List.flatMap (Pack.facts o P) b, []) :=
  congrArg (fun r : Except Ck _ => r.toOption.map fun s => (s, b.flatMap (Pack.facts o P), ([] : List (W × W)))) h
theorem againK {s b r s1 s2} (a : (core o P Hs low).apply s b = some r) (h : apply o P Hs s1 b = .ok s2) :
    (core o P Hs low).apply s1 b = some (s2, r.2) := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a; exact appK h
theorem signK (sd q) : sign o P box (fun _ => SReq.plain) sd q =
    (sign o P box (fun _ => SReq.plain) sd q).map fun r => (r.1, r.2.map fun s => (s.1, q.msg o P)) := by
  unfold sign; split; split <;> rfl; rfl
def lvK : Lv (extK o P Hs low (arch o P Hs)) where
  pk := id
  emb := .v
  embW := id
  keys _ := []
  like := Safe.X.likeK (Safe.X.arch_faithful o P Hs)
  ar := rfl
  txs _ := rfl
  mk1 _ _ _ := ⟨mergeSort_singleton _, rfl⟩
  mk0 _ := ⟨mergeSort_nil, fun _ _ h => (congrArg _ mergeSort_nil).trans (appK (low := low) h)⟩
  again := againK (low := low)
  agg h := let ⟨y, a, e⟩ := Option.map_eq_some_iff.1 h; ⟨y, (map_id _).symm ▸ a, e ▸ (mergeSort_perm _ _).subset⟩
  inv h := let ⟨y, a, e⟩ := Option.map_eq_some_iff.1 h; e ▸ ⟨y.2, a, fun _ _ => id⟩
  wit _ _ _ := Subset.refl _
  sign := signK
  few _ := ⟨fun _ => rfl, nofun⟩
  goes := fun hP _ ch p _ _ _ an ws fee dp _ _ _ _ _ (tab : List (Fact W × Wit W)) ok h ⟨_, _, e⟩ ⟨x, eb⟩ pv hR nd sg _ ap => by
    subst eb
    have fc := h.facts (Hs := Hs) hP e x fee (ch.length - dp) (an.word o P)
    refine ⟨_, _, (tabOf o P (p.body o P Hs x fee ws) (an.word o P) ws).reverse ++ tab, _, congrArg (Option.map _) pv, rfl, ?_, fun g m => ?_, (congrArg _ (mergeSort_singleton _)).trans (appK (low := low) ap),
      fun _ m => (mem_append.1 m).resolve_right nofun, fun lk q j y m => ?_⟩
    · refine (congrArg _ (append_nil _).symm).trans (runS_own (F := Fact W) _ _ fun y m => ?_)
      obtain ⟨k, z, mz, rfl | rfl⟩ := (mem_tabOf o P).1 m
      · exact ⟨_, (hR k z mz).1, rfl⟩
      · exact ⟨_, (hR k z mz).2, (Bool.and_true _).trans sg⟩
    · obtain ⟨y, my, rfl⟩ := mem_map.1 ((Perm.of_eq fc).subset m)
      exact mem_map_of_mem (mem_append_left _ (mem_reverse.2 my))
    · have t := (mem_tabOf o P (b := p.body o P Hs x fee ws) (anc := an.word o P)).2 ⟨j, y, m, .inl rfl⟩
      exact (q _ (mem_append_left _ ((Perm.of_eq fc).symm.subset (mem_map_of_mem t)))).trans
        (look_of_fun (c := core o P Hs low) tab (mem_reverse.2 t) fun z mz => h.own hP e x fee nd m z (mem_reverse.1 mz))
def lvS : Lv (extS o P Hs low (arch o P Hs)) :=
  have one : ∀ (l) (k : Pack W), (extS o P Hs low (arch o P Hs)).mkBlk l [k] = [k] := fun _ _ => mergeSort_singleton _
  { pk := id, emb := .v, embW := id, keys _ := [], like := Safe.X.likeS (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 l _ k := ⟨one l k, rfl⟩
    mk0 _ := ⟨mergeSort_nil, fun _ _ h => (congrArg _ mergeSort_nil).trans (appK (low := low) h)⟩
    inv h := let ⟨y, a, e⟩ := Option.map_eq_some_iff.1 h; e ▸ ⟨y.2, a, fun _ _ => id⟩
    again := againK (low := low), wit _ _ _ := Subset.refl _, sign := signK, few _ := ⟨fun _ => rfl, nofun⟩
    agg h := let ⟨y, a, e⟩ := Option.map_eq_some_iff.1 h; ⟨y, (map_id _).symm ▸ a, e ▸ (mergeSort_perm _ _).subset⟩
    goes := fun hP _ _ _ _ _ _ _ _ _ _ _ _ _ ss co tab ok h e eb pv hR nd sg fk ap =>
      let ⟨k, st, tb, fs, a, b, c, d, u, v⟩ := (lvK (low := low)).goes hP ss co tab ok h e eb pv hR nd sg fk ap
      ⟨k, st, tb, fs, a, b, c, d, u, v⟩ }
/-- what a pack shows of its parts changes nothing -/
def Lv.prof {X : Safe.X.Ext o P Hs} (L : Lv X) (cap) : Lv (X.prof cap) :=
  { pk k := L.pk k.1, emb := L.emb, embW := L.embW, keys := L.keys, like := L.like.prof cap, ar := L.ar, txs k := L.txs k.1
    mk1 a b k := L.mk1 a b k.1, mk0 := L.mk0, again := L.again, wit := L.wit, sign := L.sign, few := L.few
    agg h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, b, c⟩ := L.agg a; ⟨y, (congrArg _ (map_map ..).symm).trans b, e ▸ c⟩
    inv h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; e ▸ L.inv a
    goes := fun hP _ _ _ _ _ _ _ _ _ _ _ _ _ ss co tab ok h e eb pv hR nd sg fk ap =>
      let ⟨_, st, tb, fs, a, r⟩ := L.goes hP ss co tab ok h e eb pv hR nd sg fk ap
      ⟨_, st, tb, fs, congrArg (Option.map _) a, r⟩ }
variable {two : Bool} (hP : P.Ok) (nv : P.vt.on = false) (hl : two = true → P.lag = 0) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (R : Nat)
include hP nv hl hN hw
theorem meets_S (mde) [Flo P (hGap P two R)] : ∀ g ∈ eleven, LedgerRules.Solo (designS P two R) mde g := meets_like hP nv hl hN hw (Safe.X.kindS P two R) (fun _ => lvS) mde
theorem meets_P (cap mde) [Flo P (hGap P two R)] : ∀ g ∈ eleven, LedgerRules.Solo (designP P two R cap) mde g :=
  meets_like hP nv hl hN hw ((Safe.X.kindK P two R).prof cap) (fun _ => lvK.prof cap) mde
end LedgerRules.ChainCircuits.Variants
#print axioms LedgerRules.ChainCircuits.Variants.meets_S
#print axioms LedgerRules.ChainCircuits.Variants.meets_P
