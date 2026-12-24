import Refine.MoulinUnaided.Proof.Program.Outputs
import Refine.MoulinUnaided.Witness.Programs
import Refine.MoulinUnaided.Proof.Program.Tested
import Refine.MoulinUnaided.Proof.ToolsCode
import MoulinUnaided.Proof.Placing.RunCount
/-! # The programs meet the premises of the claims on sessions -/
noncomputable section
namespace Refine.MoulinUnaided.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Wire Finset Prog
open _root_.MoulinUnaided.Layout (Kind Lab View steps placing Placing)
open _root_.Moulin.Engine (Rounds Results Setup)
variable {G : Setup} {k : Kind} {h : Holder} {β ω T : Type} {read : List (Moulin.Engine.Form × Fp) → ω}

/-- Rounds are short, and outputs meet Q. -/
def Fine (Q : Results → Prop) : Rounds G (Option Results) → Prop
  | .done o => ∀ x ∈ o, Q x
  | .step _ _ v next => v.length ≤ 2 ^ 24 ∧ ∀ y, Fine Q (next y)
theorem fine_steps : ∀ f n (V : View), 0 < n → (∀ x : Lab, x.round V.k = 0 → V.sh x = 0) →
    Fine (fun o => ∀ x : Lab, x.round V.k = 0 → told o x = 0) (steps (G := G) (placing V.k) none f n V)
  | 0, _, V, _, z => fun _ e => Option.some.inj e ▸ fun x hx => (congrFun told_outs x).trans (z x hx)
  | f + 1, n, V, hn, z => by
    rw [steps, Fine]
    refine ⟨?_, fun y => ?_⟩
    · rw [List.length_map, View.order, List.length_mergeSort, length_toList]
      exact (card_le_univ _).trans (Proof.Names.card_lab.trans_le (by norm_num))
    dsimp only
    split_ifs
    · exact fine_steps f (n + 1) (V.hear _ _) (by omega) fun x hx =>
        (if_neg fun m => by have := (Proof.Names.mem_order.1 m).2; change x.round V.k = 0 at hx; omega).trans (z x hx)
    · exact nofun
theorem fine_rounds (r c g) : Fine (fun o => ∀ x : Lab, x.round k = 0 → told o x = 0) (rounds k G r c g) := by
  show Fine _ (if _ then _ else _)
  split_ifs
  · exact fine_steps _ 4 (view₀ k r c g) (by omega) fun _ _ => rfl
  · exact nofun
theorem unbind {α γ : Type} {m : Result α} {f : α → Result γ} {Q} (a : (m >>= f) ⦃ Q ⦄) : m ⦃ x => f x ⦃ Q ⦄ ⦄ := by
  cases m with
  | ret x => exact spec.ret ((bind_tc_ok x f :) ▸ a)
  | _ => simp at a
theorem same {α : Type} {m : Result α} {A B : α → Prop} (a : m ⦃ A ⦄) (b : m ⦃ B ⦄) : ∃ x, A x ∧ B x := by
  obtain ⟨x, rfl, p⟩ := spec_imp_exists a
  exact ⟨x, p, (spec_ok _).1 b⟩
theorem least_eq (mine) : (role mine).2 = (holder k mine).least := by rcases mine with _ | ⟨_, _, _⟩ <;> rfl
theorem shown_nodup : (shownSlots k).Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
attribute [local irreducible] shownSlots

variable [X : Ext]
theorem walks {stage why} {K : T → program.Program → Results → Prop} {K' : T → program.Program → β × ω → Prop} {keep Q}
    (hK : ∀ s p o seen, Q o → K s p o → Weighs k p seen → K' s p (keep o, read seen)) :
    ∀ (F : Rounds G (Option Results)) seen s p, Fine Q F → Follows k h stage why K F seen s p →
      Walks stage K' (walk read h why keep F seen) s p
  | .done none, _, _, _, _, a => a
  | .done (some o), _, _, _, f, a => spec_mono a fun _ ⟨e, b, c⟩ => ⟨e, hK _ _ _ _ (f o rfl) b c⟩
  | .step _ _ v next, _, _, _, f, a => spec_mono a fun _ ⟨e, b, c⟩ => ⟨e, by simpa using f.1, b, fun y x hy hx =>
      spec_mono (c y ⟨0, 0, x⟩ hy (by simpa using hx)) fun _ d => walks hK _ _ _ _ (f.2 _) d⟩

variable {E ε : Type} {I : engine.Engine E} {En : Wire.Engine ε ω} {σ : Seat} {L : layout.Layout} (B : Box I L En σ)
  (hk : k.Valid) (A : Refine.MoulinUnaided.Answers k L)
include A
theorem sizes : B.nf = 16384 * k.cts ∧ B.np = 16384 * k.pairs.length := by
  obtain ⟨r, ⟨a, b⟩, c, d⟩ := same B.products A.products
  omega
include hk B in
theorem shown_length : En.shown.length = (shownSlots k).length := by
  obtain ⟨nf, np⟩ := sizes B A
  obtain ⟨-, small, -, chain, lt, -⟩ := B.places
  have both {x} (hx : Inside k (.inr x)) : place k (.inr x) - B.nf ∈ En.shown ↔ x ∈ shownSlots k := by
    have := place_lt hx
    have low : B.nf ≤ place k (.inr x) := by rw [nf, place]; omega
    unfold oneOf at this
    let i : Usize := .ofNatCore (place k (.inr x)) (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)
    obtain ⟨b, h1, h2⟩ := same (B.shown i low (show place k (.inr x) < B.nf + B.np by omega)) (A.opens i x hx rfl)
    exact h1.symm.trans h2
  rw [← List.length_map (f := fun x => place k (.inr x) - B.nf)]
  refine ((List.perm_ext_iff_of_nodup (List.isChain_iff_pairwise.1 chain).nodup (shown_nodup.map_on fun x hx y hy e => ?_)).2
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩).length_eq
  · have := x.2.2; have := y.2.2
    simp only [place, nf] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have := lt a ha
    have := pairs_le hk
    let x : Fin 192 × Moulin.Engine.Cell := (⟨a / 16384, by omega⟩, ⟨a % 16384, by omega⟩)
    have e : place k (.inr x) - B.nf = a := by simp only [place, x, nf]; omega
    exact List.mem_map.2 ⟨x, (both (show a / 16384 < _ by omega)).1 (e ▸ ha), e⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact (both (inside_shown hk hx)).2 hx
theorem starts {v : alloc.vec.Vec U64} {a b least} (hv : Holding v.val a) (len : a.length = B.nf) :
    Starts k (holder k (some (a, b, least))) v := by
  have f := words_iff.1 hv
  rw [len, (sizes B A).1] at f
  exact ⟨f.1, fun x _ _ lt => (f.2 _ lt).congr (List.getD_append _ _ _ _ (by rw [len, (sizes B A).1]; exact lt)).symm⟩
theorem began {mine p} (a : Wire.Began L p (started mine)) (len : ∀ x ∈ started mine, x.1.length = B.nf) :
    ∃ v, Starts k (holder k mine) v ∧ begin (holder k mine) L v = ok p := by
  rcases mine with _ | ⟨x, y, least⟩
  · exact ⟨.new _, trivial, a⟩
  · obtain ⟨v, hv, e⟩ := a
    exact ⟨v, starts B A hv (len _ rfl), e⟩
include hk in
theorem products {mine y z o} (a : Wire.Holds B.nf B.np En.shown.length mine y z o) :
    Products k (holder k mine) y z (cells k o) ∧ ∀ x ∈ started mine, x.1.length = B.nf := by
  obtain ⟨nf, np⟩ := sizes B A
  obtain ⟨hz, len, m⟩ := a
  have e : ((shownSlots k).map fun x => cells k o x.1 x.2) = o := by
    refine List.ext_getElem (by rw [List.length_map, len, shown_length B hk A]) fun i h1 h2 => ?_
    rw [List.getElem_map, cells, shown_nodup.idxOf_getElem, List.getD_eq_getElem]
  rcases mine with _ | ⟨x, w, least⟩
  · exact ⟨⟨e.symm ▸ hz, trivial⟩, nofun⟩
  obtain ⟨l1, l2, hy⟩ := m
  have f := words_iff.1 hy
  refine ⟨⟨e.symm ▸ hz, by rw [f.1]; omega, fun v _ lo hi => (f.2 _ (by omega)).congr ?_⟩, fun _ e => Option.some.inj e ▸ l1⟩
  exact ((List.getD_append_right _ _ _ _ (by omega)).trans (by rw [l1, nf])).symm
theorem begins {Q : Holder → program.Program → Prop} (H : ∀ h v, Starts k h v → begin h L v ⦃ Q h ⦄) : Begins L B.nf :=
  ⟨(spec_imp_exists (H .coordinator (.new _) trivial)).imp fun _ a => a.1, fun v _ least hv len =>
    (spec_imp_exists (H _ v (starts (b := []) (least := least) B A hv len))).imp fun _ a => a.1⟩
omit A in
include hk in
/-- From the claim at each holder to the shares that a signer deals and all that follows. -/
theorem deals {R : KeyRun ω} {pl : placement.Placement} {dealt : program.Program → Result (program.Wires × program.Program)} {p}
    {m : Option (List Fp × Bool)} {Q : Option (List Fp × List Fp × Bool) → program.Program → Prop} {Q' : program.Program → Prop}
    (masks : ∀ x l, R.masks x l = fun i => x.getD (k.address (k.base ((finSumFinEquiv (m := 5895) (n := 6).symm i).map
      Layout.spotAt id))) 0) (keying : k.Deals)    (H : ∀ mine, started mine = m → MayDeal k (holder k mine) (fun p => do
      let (a, p) ← dealt p
      let (b, p) ← pl.sum_masks p
      sharesOf p a b) p (Q mine))
    (hQ : ∀ q, (∀ mine, started mine = m → Q mine q) → Q' q) : Deals' R dealt pl m p Q' := by
  rcases m with _ | ⟨x, least⟩
  · exact hQ p fun mine e => (H mine e).1
  have all := spec_all (P := fun mine => started mine = some (x, least)) (i₀ := some (x, [], least)) rfl fun mine e => (H mine e).2
  refine spec_mono (unbind all) fun ⟨a, q⟩ h1 => spec_mono (unbind h1) fun ⟨b, q'⟩ h2 => spec_mono (unbind h2) fun ⟨c, q''⟩ h3 => ?_
  obtain ⟨v, e, h4⟩ := spec_imp_exists (unbind h3)
  have h4 := (spec_ok _).1 h4
  refine ⟨e ▸ spec.ret ((h4 (some (x, [], least)) rfl).1.congr (funext fun i => ?_)), hQ _ fun mine e => (h4 mine e).2.2⟩
  have use : (k.base ((finSumFinEquiv (m := 5895) (n := 6).symm i).map Layout.spotAt id)).Uses k := by
    generalize (finSumFinEquiv (m := 5895) (n := 6).symm i).map Layout.spotAt id = y
    rcases keying with rfl | rfl
    · exact .inl rfl
    · rcases y with (y | y | y) | y
      exacts [nofun, ⟨trivial, by simp [Layout.RowId.first, Layout.RowId.size]⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨rfl, _, rfl⟩)]
  rw [masks, share_eq _ (supp_one (place_spot hk use).2), evF_one, cell, holder, baseOf, if_pos (place_lt (place_spot hk use).2),
    varAt_place (place_spot hk use).2, (place_spot hk use).1, List.append_nil]
omit A in
theorem tossed (t : toss.Coin) : Streams t fun l => draw P 5895 ((coinOf t).stream calls (l + 1) 0) := fun l i hi => by
  rw [coin_stream t ⟨by omega, by decide⟩, hi]
  exact spec.ret ⟨_, yields_opened _ (by decide) _, rfl⟩
attribute [local irreducible] Wire.draw in
omit A in
/-- The first stage of a key session, with or without its weights. -/
theorem walks_first (keying : k.Deals) {r stage why} {K : T → program.Program → Results → Prop}
    {K' : T → program.Program → KeyKept × ω → Prop} {keep mine x t s p} (sq : ∀ g, rounds k G r (cells k x) g ≠ .done none)
    (H : (Short t → stage s p ⦃ y => y.1 = .Err .Draw ⦄) ∧ ∀ g, Tossed t g →
      Follows k (holder k mine) stage why K (rounds k G r (cells k x) g) [first k (cells k x)] s p)
    (hK : ∀ s p o seen, K s p o → Weighs k p seen → K' s p (keep (holder k mine) o, read seen)) :
    WalksFirst stage K' ((keyRun G k read r why keep).run mine x (coinOf t)) s p := by
  let o (l : Fin 6) := draw P 5895 ((coinOf t).stream calls (l + 1) 0)
  have ho : Streams t o := tossed t
  have w := fun a : ∀ l, o l = some ((o l).getD 0) => walks (read := read) (keep := keep (holder k mine))
    (fun s p o seen _ => hK s p o seen) _ _ s p (fine_rounds r _ _) (H.2 _ (funext a ▸ ho :))
  simp only [keyRun]
  generalize cells k x = c at *
  obtain ⟨a, b, v, next, e, three⟩ : ∃ a b v next, rounds k G r c (fun l => (o l).getD 0) = .step a b v next ∧ 6 ≤ v.length := by
    obtain ⟨f, hf⟩ : ∃ f, k.last - 3 = f + 1 := by rcases keying with rfl | rfl <;> exact ⟨_, rfl⟩
    have e : rounds k G r c (fun l => (o l).getD 0) = steps (placing k) none (f + 1) 4 (view₀ k r c fun l => (o l).getD 0) :=
      hf ▸ if_pos (by_contra fun d => sq _ (if_neg d))
    obtain ⟨l, hl⟩ := sums_first (V := view₀ k r c fun l => (o l).getD 0) keying
    refine ⟨_, _, _, _, e.trans (by rw [steps]), ?_⟩
    rw [List.length_map, show View.order (placing k) _ 4 = _ from hl, List.length_append]
    exact Nat.le_add_right 6 _
  rw [e, walk] at w ⊢
  dsimp only
  split_ifs with d
  · exact ⟨by rwa [List.length_map], w fun l => by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (d l); rw [show o l = _ from hy]; rfl⟩
  · exact H.1 ⟨o, ho, (not_forall.1 d).imp fun l => Option.not_isSome_iff_eq_none.1⟩
omit A in
theorem row_is {params size} (a : ParamsAre params size) : RowIs params (row size) := by
  cases size <;> exact ⟨_, a, rfl, rfl, rfl, rfl⟩
omit A in
theorem meet : Meet := fun G E ε ω I En σ read pl B k W => by
  refine ⟨fun nb n size h1 h8 hn hk e => ?_, fun size hk e => ?_, fun r hk e => ?_⟩ <;> subst hk
  · have C {params} (a : ParamsAre params size) := (spec_ok _).1 (e ▸ Prog.batch G nb n params _ h1 h8 hn (row_is a))
    obtain ⟨q, -, a, -⟩ := met.1 size
    have A := (C a).1
    refine ⟨begins B A (C a).2, A.tosses.trans (if_neg nofun), spec.ret A.attempts, fun params mine p y z o hp b x => ?_⟩
    obtain ⟨pr, len⟩ := products B (k := .batch nb) ⟨h1, h8⟩ A x
    obtain ⟨v, st, bg⟩ := began B A b len
    refine spec_mono (((spec_ok _).1 (bg ▸ (C hp).2 _ v st)).2 y z _ 0 pr) fun p h => spec_mono h fun ⟨r, q⟩ h => ?_
    rcases r with s | a
    · refine walks (fun s p o seen bare k w => ⟨W p seen k.1 w, spec_mono k.2 fun y ⟨l, a⟩ => ?_⟩) _ _ _ _ (fine_rounds ..) h.2
      rw [BatchKeeps, least_eq]
      refine ⟨kept_is l, by simpa only [batchOf] using slots_rise _, fun a ha => ?_, fun pk => a.imp fun z a b => ⟨b.1, rows_are bare b ..⟩⟩
      have := (of_decide_eq_true (List.mem_filter.1 ha).2).1
      have := a.2.2
      unfold slotNo; omega
    · obtain ⟨rfl, h⟩ := h
      simp only [batchRun, h, walk]
  · have C {params} (a : ParamsAre params size) := (spec_ok _).1 (e ▸ Prog.keygen G params _ (row_is a))
    obtain ⟨q, -, a, -⟩ := met.1 size
    have A := (C a).1
    refine ⟨begins B A (C a).2, A.tosses.trans (if_pos rfl), fun params m p hp b len => ?_⟩
    have one mine (e : started mine = m) := (began B A (e ▸ b) (e ▸ len)).elim fun v x => ((spec_ok _).1 (x.2 ▸ (C hp).2 _ v x.1)).2
    refine deals (k := .keygen) trivial (fun _ _ => rfl) (.inl rfl) one fun q H mine y z o t e x => ?_
    refine spec_mono (H mine e y z _ (products B (k := .keygen) trivial A x).1) fun p h => spec_mono h fun ⟨r, q⟩ h => ?_
    rcases r with s | a
    · refine walks_first (.inl rfl) h.1 (h.2 t) fun s p o seen k w => ⟨W p seen k.1 w, spec_mono k.2 fun y ⟨a, b, c, d, f⟩ => ?_⟩
      rw [MadeKeeps, least_eq]
      exact ⟨⟨⟨_, a, fun _ => rfl⟩, ⟨_, c, fun i => by rw [Subsingleton.elim i 0]; rfl⟩, _, d, fun _ => rfl⟩,
        ⟨_, b, fun _ => rfl⟩, by simpa only [madeOf, auth_values] using f⟩
    · obtain ⟨rfl, h⟩ := h
      simp only [keyRun, h, walk]
  · have C := (spec_ok _).1 (e ▸ Prog.reshare G r)
    have A := C.1
    refine ⟨begins B A C.2, A.tosses.trans (if_neg nofun), fun m p b len => ?_⟩
    have one mine (e : started mine = m) := (began B A (e ▸ b) (e ▸ len)).elim fun v x => (spec_ok _).1 (x.2 ▸ C.2 _ v x.1)
    obtain ⟨mine₀, e₀⟩ : ∃ mine, started mine = m := by
      rcases m with _ | ⟨x, l⟩
      exacts [⟨none, rfl⟩, ⟨some (x, [], l), rfl⟩]
    refine spec_mono (spec_all (P := fun mine => started mine = m) e₀ one) fun ⟨s, q⟩ H => ?_
    refine deals (k := .reshare) trivial (fun _ _ => rfl) (.inr rfl) (fun mine e => (H mine e).2) fun q H mine y z o t e x => ?_
    refine spec_mono (H mine e y z _ (products B (k := .reshare) trivial A x).1) fun p h => ?_
    refine walks_first (.inr rfl) (fun g => ?_) (h t) fun s p o seen k w => ⟨W p seen k.1 w, spec_mono k.2 fun y ⟨a, b, c⟩ => ?_⟩
    · rw [show rounds .reshare G r _ g = _ from if_pos fun s hs =>
        (Proof.Placing.hand_none (x := .inl s) (by cases s <;> first | exact hs | exact nomatch hs)).elim]
      nofun
    · rw [MovedKeeps, least_eq]
      exact ⟨⟨_, a, fun _ => rfl⟩, ⟨_, b, fun _ => rfl⟩, kept_is c⟩
end Refine.MoulinUnaided.Runs
