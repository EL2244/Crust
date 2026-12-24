import Model.SK.Rid
import Model.SK.Shape
namespace E2E.SK.L
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N
variable {K : Kem1}

theorem tl {α : Type} {e a : α} {l m : List α} (d : m = a :: l) (x : e ∈ m) (n : e ≠ a) : e ∈ l := (List.mem_cons.1 (d ▸ x)).resolve_left n
theorem oldId_inj {i j : Fin 128} (h : oldId i = oldId j) : i = j := Fin.ext (congrArg (·.val) h :)
theorem mem_hon {U : Setup} {hd : Head} {i : Fin 128} (hi : i ∈ hd.W) (hc : (U.com hd.desc).cor i = false) :
    oldId i ∈ (U.par hd).hon (U.par hd).S := by
  refine List.mem_filter.2 ⟨List.mem_map_of_mem hi, ?_⟩
  have : (U.par hd).C (oldId i) = (U.com hd.desc).bad i := dif_pos i.isLt
  rw [this]; simp [Cmt.bad, hc]

def HeadOk (U : Setup) (hd : Head) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ (U.com hd.desc).T ≤ hd.W.length
theorem headOk_of_admit {U : Setup} {s : RWorld K} {p hd name} (H : RAdmit U s p hd name) : HeadOk U hd := by
  refine ⟨H.1, H.2.1, ?_⟩
  unfold Head.W; split
  · rename_i c
    have := H.2.2.2; rw [c.1] at this
    have := (this.2.2.2 c.2).2.2
    rw [List.length_take]; omega
  · exact H.2.2.1
theorem HeadOk.quorum {U : Setup} {hd : Head} (o : HeadOk U hd) : Quorum U hd.desc hd.W :=
  ⟨(o.1.sublist (W_prefix _).sublist).imp fun h => Fin.ne_of_lt h, fun i hi =>
    List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true (o.2.1 i ((W_prefix _).subset hi))⟩, o.2.2⟩
def ProcOk (U : Setup) (s : RWorld K) (P : RProc K) : Prop :=
  HeadOk U P.hd ∧ (P.hd.kind = .batch → P.i = oldId P.p.2 ∧ P.p.1 = P.hd.desc ∧ ∃ d ∈ s.disk P.p, some d.name = P.name ∧ P.hd.kh = some d.key)
def BegunOk (U : Setup) (named : Bool) (T : Head → Option Y → Y → Prop) (s : RWorld K) (hd : Head) (rid : Y) (i : Id) (M : Bytes) : Prop :=
  HeadOk U hd ∧ ∃ j d W, i = oldId j ∧ d ∈ s.disk (hd.desc, j) ∧ hd.kh = some d.key ∧ T hd (some d.name) rid ∧
    .approved (hd.desc, j) ⟨d.name, M, W⟩ ∈ s.log ∧ (named = true → W = some hd.W)
structure RInv (U : Setup) (named : Bool) (T : Head → Option Y → Y → Prop) (s : RWorld K) : Prop where
  appr : ∀ p a, (p, a) ∈ s.appr → .approved p a ∈ s.log ∧ ¬ (a.M.head? = some 255 ∨ (named = true ∧ a.set = none))
  procs : ∀ P ∈ s.procs, ProcOk U s P
  begun : ∀ hd rid i th I M, .begun hd rid i th I M ∈ s.log → BegunOk U named T s hd rid i M
  heads : ∀ hd rid i, ((∃ r th, .tagged hd rid i r th ∈ s.log) ∨ .failed hd rid i ∈ s.log) → HeadOk U hd
structure Grow (s t : RWorld K) : Prop where
  disk : ∀ p, s.disk p ⊆ t.disk p
  log : s.log ⊆ t.log

variable {U : Setup} {named : Bool} {T T' : Head → Option Y → Y → Prop} {q : RCmd K} {s t : RWorld K}
theorem RInv.init : RInv U named T ({} : RWorld K) :=
  ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h),
    fun _ _ _ h => h.elim (fun ⟨_, _, h⟩ => nomatch h) fun h => nomatch h⟩
theorem RInv.wake (I : RInv U named T s) (q : RCmd K) : RInv U named T (s.wake q) := by
  obtain ⟨l, _, e⟩ := wake_eq s q; rw [e]; exact ⟨I.appr, I.procs, I.begun, I.heads⟩
theorem ProcOk.grow {P : RProc K} (h : ProcOk U s P) (g : Grow s t) : ProcOk U t P :=
  ⟨h.1, fun e => let ⟨a, b, d, x, y⟩ := h.2 e; ⟨a, b, d, g.disk _ x, y⟩⟩
theorem ProcOk.fix {P P' : RProc K} (h : ProcOk U s P) (e : L.Fix P P') : ProcOk U s P' := by
  obtain ⟨a, b, c, d, _⟩ := e
  unfold ProcOk; rw [a, b, c, d]; exact h
theorem BegunOk.grow {hd rid i M} (h : BegunOk U named T s hd rid i M) (g : Grow s t) : BegunOk U named T t hd rid i M :=
  let ⟨o, j, d, W, a, b, c, e, x, y⟩ := h; ⟨o, j, d, W, a, g.disk _ b, c, e, g.log x, y⟩
theorem RInv.mono (h : ∀ a b c, T a b c → T' a b c) (I : RInv U named T s) : RInv U named T' s :=
  ⟨I.appr, I.procs, fun _ _ _ _ _ _ m => let ⟨o, j, d, W, a, b, c, e, x⟩ := I.begun _ _ _ _ _ _ m; ⟨o, j, d, W, a, b, c, h _ _ _ e, x⟩,
    I.heads⟩

theorem Eff.grow (h : Eff U named q s t) : Grow s t := by
  have dk : t.disk = s.disk → ∀ p, s.disk p ⊆ t.disk p := fun e p => e ▸ List.Subset.refl _
  cases h with
  | same _ _ b d => exact ⟨dk b, d ▸ List.Subset.refl _⟩
  | put _ _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.Subset.refl _⟩
  | approve _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.subset_cons_self _ _⟩
  | task _ _ _ _ _ _ _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.Subset.refl _⟩
  | copy _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.Subset.refl _⟩
  | first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.Subset.refl _⟩
  | emit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b d => exact ⟨b, d ▸ fun _ x => List.mem_cons_of_mem _ (List.mem_append_right _ x)⟩
  | fail _ _ _ _ _ _ _ _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.subset_cons_self _ _⟩
  | begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b d => exact ⟨dk b, d ▸ List.subset_append_right _ _⟩

theorem RInv.step (I : RInv U named T s) (hT : ∀ P ∈ s.procs, ∀ rid, P.rid = some rid → T P.hd P.name rid) (h : Eff U named q s t) :
    RInv U named T t := by
  have g := h.grow
  have ap : t.appr ⊆ s.appr → ∀ p a, (p, a) ∈ t.appr → .approved p a ∈ t.log ∧ ¬ (a.M.head? = some 255 ∨ (named = true ∧ a.set = none)) :=
    fun e p a x => ⟨g.log (I.appr p a (e x)).1, (I.appr p a (e x)).2⟩
  have sub : t.appr = s.appr → t.appr ⊆ s.appr := fun e => e ▸ List.Subset.refl _
  have bg : (∀ a b c d e f, REv.begun a b c d e f ∈ t.log → .begun a b c d e f ∈ s.log) →
      ∀ a b c d e f, REv.begun a b c d e f ∈ t.log → BegunOk U named T t a b c f :=
    fun e _ _ _ _ _ _ x => (I.begun _ _ _ _ _ _ (e _ _ _ _ _ _ x)).grow g
  have pm : ∀ {h : Nat} {P : RProc K}, s.procs[h]? = some P → ProcOk U t P := fun e => (I.procs _ (List.mem_of_getElem? e)).grow g
  have st : ∀ {h : Nat} {P' : RProc K}, ProcOk U t P' → t.procs = s.procs.set h P' → ∀ X ∈ t.procs, ProcOk U t X :=
    fun a e X m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (fun x => (I.procs X x).grow g) fun x => x ▸ a
  have ad : ∀ {P' : RProc K}, ProcOk U t P' → t.procs = s.procs ++ [P'] → ∀ X ∈ t.procs, ProcOk U t X :=
    fun a e X m => (List.mem_append.1 (e ▸ m)).elim (fun x => (I.procs X x).grow g) fun x => List.mem_singleton.1 x ▸ a
  have kp : t.procs = s.procs → ∀ X ∈ t.procs, ProcOk U t X := fun e X m => (I.procs X (e ▸ m)).grow g
  have hh : t.log = s.log → ∀ hd rid i, ((∃ r th, .tagged hd rid i r th ∈ t.log) ∨ .failed hd rid i ∈ t.log) → HeadOk U hd :=
    fun e => e ▸ I.heads
  cases h with
  | same a _ _ d e => exact ⟨ap e, kp a, bg fun _ _ _ _ _ _ x => d ▸ x, hh d⟩
  | put _ P _ hP sm a _ _ d e => exact ⟨ap (sub e), st ((pm hP).fix sm.fix) a, bg fun _ _ _ _ _ _ x => d ▸ x, hh d⟩
  | approve p x _ hn a _ _ d e =>
    refine ⟨fun p' x' m => ?_, kp a, bg fun _ _ _ _ _ _ x => by rw [d] at x; simpa using x,
      fun a b c x => I.heads a b c (by rw [d] at x; simpa using x)⟩
    rcases List.mem_cons.1 (e ▸ m) with m | m
    · cases m; exact ⟨d ▸ List.mem_cons_self, hn⟩
    · exact ⟨g.log (I.appr _ _ m).1, (I.appr _ _ m).2⟩
  | task P _ _ _ am _ hi _ _ _ a _ _ d e =>
    refine ⟨ap (sub e), ad (ProcOk.grow ⟨headOk_of_admit am, fun k => ⟨?_, ?_⟩⟩ g) a, bg fun _ _ _ _ _ _ x => d ▸ x, hh d⟩
    · rw [hi, placeOf, if_neg fun x => by have := x.1; rw [k] at this; cases this]
    have := am.2.2.2; rw [k] at this
    obtain ⟨dk, c⟩ := Option.isSome_iff_exists.1 this.1
    unfold rloads at c
    split at c
    · next z =>
      have c0 := List.find?_some c
      exact ⟨z.1, dk, List.mem_of_find?_eq_some c, of_decide_eq_true c0⟩
    · cases c
  | copy _ P _ hP a _ _ d e => exact ⟨ap (sub e), ad (pm hP) a, bg fun _ _ _ _ _ _ x => d ▸ x, hh d⟩
  | first _ P _ _ _ _ _ hP _ fx _ _ _ _ a _ _ d e => exact ⟨ap (sub e), st ((pm hP).fix fx) a, bg fun _ _ _ _ _ _ x => d ▸ x, hh d⟩
  | emit _ P _ _ _ l _ hP _ fx _ _ _ _ _ hl a _ _ d e =>
    have no : ∀ x, x ∈ l ++ s.log → (∀ a b c, x ≠ .wrote a b c) → x ∈ s.log := fun x m n =>
      (List.mem_append.1 m).resolve_left fun z => let ⟨a, b, c, e⟩ := hl x z; n a b c e
    refine ⟨ap (sub e), st ((pm hP).fix fx) a, bg fun _ _ _ _ _ _ x => ?_, fun a b c x => ?_⟩
    · exact no _ (tl d x nofun) nofun
    · rcases x with ⟨r, th, x⟩ | x
      · rcases List.mem_cons.1 (d ▸ x) with x | x
        · cases x; exact (pm hP).1
        · exact I.heads _ _ _ (.inl ⟨r, th, no _ x nofun⟩)
      · exact I.heads _ _ _ (.inr (no _ (tl d x nofun) nofun))
  | fail _ P _ _ _ hP _ sm _ _ _ a _ _ d e =>
    refine ⟨ap (sub e), st ((pm hP).fix sm.fix) a, bg fun _ _ _ _ _ _ x => by rw [d] at x; simpa using x, fun a b c x => ?_⟩
    rcases x with ⟨r, th, x⟩ | x
    · exact I.heads _ _ _ (.inl ⟨r, th, tl d x nofun⟩)
    · rcases List.mem_cons.1 (d ▸ x) with x | x
      · cases x; exact (pm hP).1
      · exact I.heads _ _ _ (.inr x)
  | begin _ P _ rid th1 k nm J M _ hP hr fx _ _ _ _ _ rd _ _ hk hn am a _ _ d e =>
    refine ⟨ap (sub e), st ((pm hP).fix fx) a, fun _ _ _ _ _ _ x => ?_, fun a b c x => I.heads a b c ?_⟩
    · have o := pm hP
      obtain ⟨hi, l1, dk, l3, l4, l5⟩ := o.2 rd.1
      have ep : (P.hd.desc, P.p.2) = P.p := by rw [← l1]
      have en : dk.name = nm := Option.some.inj (l4.trans hn)
      rcases List.mem_append.1 (d ▸ x) with x | x
      · rcases List.mem_append.1 x with x | x
        · rcases List.mem_cons.1 x with x | x
          · cases x
            have key : ∃ W, REv.approved P.p ⟨nm, M, W⟩ ∈ t.log ∧ (named = true → W = some P.hd.W) := by
              rcases am with ⟨⟨n', M', W⟩, m, e1, e2, e3⟩ | ⟨_, _, e1⟩
              · cases e1; cases e2
                refine ⟨W, g.log (I.appr _ _ m).1, fun hz => ?_⟩
                cases W with
                | none => exact absurd (.inr ⟨hz, rfl⟩) (I.appr _ _ m).2
                | some W => rw [e3 W rfl]
              · exact ⟨_, by rw [d, e1]; simp, fun _ => rfl⟩
            obtain ⟨W, k1, k2⟩ := key
            exact ⟨o.1, P.p.2, dk, W, hi, ep ▸ l3, l5, l4 ▸ hT P (List.mem_of_getElem? hP) rid hr, by rw [ep, en]; exact k1, k2⟩
          · split at x <;> simp at x
        · simp at x
      · exact (I.begun _ _ _ _ _ _ x).grow g
    · rw [d] at x; split at x <;> simpa using x

theorem RInv.signed' (I : RInv U named T s) {k : Key} {M : Bytes} (h : RSigned U s k M) : ∃ hd rid, Quorum U hd.desc hd.W ∧
    (∃ name, T hd (some name) rid) ∧ ∀ i ∈ hd.W, (U.com hd.desc).cor i = true ∨
      ∃ name W', T hd (some name) rid ∧ RTook s k M name W' (hd.desc, i) ∧ (named = true → W' = some hd.W) := by
  obtain ⟨hd, rid, k', th, J, _, hk, hpk, ne, hall⟩ := h
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨o, _, d0, _, _, _, _, t0, _⟩ := I.begun _ _ _ _ _ _ (hall _ hi0)
  refine ⟨hd, rid, o.quorum, ⟨_, t0⟩, fun i hi => ?_⟩
  · cases hc : (U.com hd.desc).cor i
    · obtain ⟨_, j, d, W, b, c, f, t1, x, y⟩ := I.begun _ _ _ _ _ _ (hall _ (mem_hon hi hc))
      rw [← oldId_inj b] at c x
      rw [hk] at f; cases f
      exact .inr ⟨d.name, W, t1, ⟨d, c, hpk, rfl, x⟩, y⟩
    · exact .inl rfl
theorem RInv.level1 (I : RInv U named T s) {k : Key} {M : Bytes} (h : RSigned U s k M) : RLevel1 U s k M :=
  let ⟨hd, _, a, _, b⟩ := I.signed' h; ⟨hd.desc, hd.W, a, fun i hi => (b i hi).imp_right fun ⟨n, W, _, x, _⟩ => ⟨n, W, x⟩⟩
theorem RInv.level4 (I : RInv U true T s) (fn : ∀ hd a b r, T hd a r → T hd b r → a = b) {k : Key} {M : Bytes} (h : RSigned U s k M) :
    RLevel4 U s k M :=
  let ⟨hd, _, a, ⟨n0, t0⟩, b⟩ := I.signed' h
  ⟨hd.desc, hd.W, n0, a, fun i hi => (b i hi).imp_right fun ⟨_, _, t1, x, y⟩ => Option.some.inj (fn _ _ _ _ t1 t0) ▸ y rfl ▸ x⟩

theorem rinv_all (cap : Caps) (E : Env) (np : Nat) {α : Type} (A : Prog (RCmd K) (RAns K) α) :
    All (fun r => RInv U named (fun _ _ _ => True) r.2) (A.via (rctrl U cap E np named) {}) :=
  All.via (I := RInv U named fun _ _ _ => True) (fun s q I => (rctrl_all U cap E np named s q).mono fun _ e =>
    (I.wake q).step (fun _ _ _ _ => trivial) e) A {} RInv.init

def TabR (b : ISt K) (hd : Head) (name : Option Y) (rid : Y) : Prop := ∃ nl, Tab b (.rid hd name nl) rid
theorem rforged_mono (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (pr : RWorld K → Prop)
    (exc exc' : RWorld K → Key → Bytes → Prop)
    (h : ∀ T s k M, RInv U named T s → (∀ hd a b r, T hd a r → T hd b r → a = b) → exc' s k M → exc s k M)
    (A : RAdv K (Key × Bytes × Bytes)) : rplay U cap np named pr A (rforged exc) (boxISys K cd nk cm true false) ≤
      rplay U cap np named pr A (rforged exc') (boxISys K cd nk cm true false) := by
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  refine (Hr.via (I := fun s (σ : (boxISys K cd nk cm true false).σ) => J U s σ.1 ∧ RInv U named (TabR σ.1) s) (fun s q σ ⟨a, b⟩ =>
    (step_hr cap E np s a q).mono fun r t ⟨x, y, z, _⟩ => ⟨z, (((b.wake q).step (fun P m rid e =>
      let ⟨_, u, _⟩ := a.2 P (wake_procs s q ▸ m) rid e; ⟨_, u⟩) x).mono fun _ _ _ ⟨nl, z⟩ => ⟨nl, y.tab _ _ z⟩)⟩) (A E) {} v
    ⟨⟨inv_init hv, fun _ h => nomatch h⟩, RInv.init⟩).E_le fun x t ⟨a, b⟩ => ?_
  dsimp only
  split
  · unfold rforged
    split
    · next c =>
      rw [if_pos ⟨c.1, fun c' => c.2 (h _ _ _ _ b (fun _ _ _ _ ⟨_, u⟩ ⟨_, w⟩ => by cases a.1.pinj _ _ _ u w; rfl) c')⟩]
      exact Rat.le_refl
    · simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  · exact Rat.le_refl
end E2E.SK.L

namespace E2E.RO
open SK.L
theorem hopRL (K : Kem1) : StmtRL K := fun cd U cap np nk cm pr A =>
  ⟨fun named => rforged_mono cd U cap np nk cm named pr _ _ (fun _ _ _ _ I _ h => I.level1 h) A,
   rforged_mono cd U cap np nk cm true pr _ _ (fun _ _ _ _ I fn h => I.level4 fn h) A⟩

end E2E.RO
