import Model.SK.Rid
import Model.SK.Shape
namespace E2E.SK.L
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N
variable {K : Kem1}

theorem tl {α : Type} {e a : α} {l m : List α} (d : m = a :: l) (x : e ∈ m) (n : e ≠ a) : e ∈ l := (List.mem_cons.1 (d ▸ x)).resolve_left n
theorem oldId_inj {i j : Fin 128} (h : oldId i = oldId j) : i = j := Fin.ext (congrArg (·.val) h :)
theorem mem_honL {U : Setup} {hd : Head} {l : List Id} {i : Fin 128} (hi : oldId i ∈ l) (hc : (U.com hd.desc).cor i = false) :
    oldId i ∈ (U.par hd).hon l := by
  refine List.mem_filter.2 ⟨hi, ?_⟩
  have : (U.par hd).C (oldId i) = (U.com hd.desc).bad i := dif_pos i.isLt
  rw [this]; simp [Cmt.bad, hc]
theorem mem_hon {U : Setup} {hd : Head} {i : Fin 128} (hi : i ∈ hd.W) (hc : (U.com hd.desc).cor i = false) :
    oldId i ∈ (U.par hd).hon (U.par hd).S := mem_honL (List.mem_map_of_mem hi) hc

def HeadOk (U : Setup) (hd : Head) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ Sizes (U.com hd.desc) hd
theorem headOk_of_admit {U : Setup} {s : RWorld K} {p hd name} (H : RAdmit U s p hd name) : HeadOk U hd := ⟨H.1, H.2.1, H.2.2.1⟩
theorem supports_hon {U : Setup} {hd : Head} {L : List Id} (b : Supports U hd L) : (U.par hd).hon L ⊆ (U.par hd).hon (U.par hd).places := fun i m => by
  unfold Supports at b; split at b
  · exact List.mem_filter.2 ⟨List.mem_append_left _ (b.2.1 (List.mem_filter.1 m).1), (List.mem_filter.1 m).2⟩
  · exact b ▸ m
/-- A set that carries a session holds b parties of the old committee. -/
theorem HeadOk.crew {U : Setup} {hd : Head} {L : List Id} (o : HeadOk U hd) (b : Supports U hd L) : ∃ l : List (Fin 128), l.Nodup ∧
    l ⊆ (U.com hd.desc).parties ∧ (U.com hd.desc).b ≤ l.length ∧ ∀ i ∈ l, oldId i ∈ L ∧ oldId i ∈ (U.par hd).S := by
  have m : ∀ i ∈ hd.S, i ∈ (U.com hd.desc).parties := fun i hi => List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true (o.2.1 i hi)⟩
  have nd : hd.S.Nodup := o.1.imp fun h => Fin.ne_of_lt h
  unfold Supports at b; split at b
  · refine ⟨hd.W.filter (oldId · ∈ L), (nd.sublist (W_prefix _).sublist).filter _, fun i hi => m i ((W_prefix _).subset (List.mem_filter.1 hi).1), ?_,
      fun i hi => ⟨of_decide_eq_true (List.mem_filter.1 hi).2, List.mem_map_of_mem (List.mem_filter.1 hi).1⟩⟩
    have a := b.1.length_le_of_subset (l₂ := (hd.W.filter (oldId · ∈ L)).map oldId) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show x ∈ hd.W.map oldId from b.2.1 hx)
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨hj, decide_eq_true hx⟩)
    have g := b.2.2
    rw [List.length_map] at a; unfold Cmt.gap Cmt.need at g; omega
  · next k =>
    have s : ∀ i ∈ hd.S, oldId i ∈ (U.par hd).S := fun i hi => S_eq U k ▸ List.mem_map_of_mem hi
    refine ⟨hd.S, nd, m, ?_, fun i hi => ⟨b ▸ List.mem_append_left _ (s i hi), s i hi⟩⟩
    have := (U.fit2 hd.desc).2.2.2; have := o.2.2.1; have := o.2.2.2.1; omega
def ProcOk (U : Setup) (s : RWorld K) (P : RProc K) : Prop :=
  HeadOk U P.hd ∧ (P.hd.kind = .batch → P.i = oldId P.p.2 ∧ P.p.1 = P.hd.desc ∧ ∃ d ∈ s.disk P.p, some d.name = P.name ∧ P.hd.kh = some d.key)
structure RInv (U : Setup) (named : Bool) (T : Head → Option Y → Y → Prop) (s : RWorld K) : Prop where
  appr : ∀ p a, (p, a) ∈ s.appr → .approved p a ∈ s.log ∧ ¬ (a.M.head? = some 255 ∨ (named = true ∧ a.set = none))
  procs : ∀ P ∈ s.procs, ProcOk U s P
  heads : ∀ hd rid i, ((∃ r th, .tagged hd rid i r th ∈ s.log) ∨ .failed hd rid i ∈ s.log) → HeadOk U hd
structure Grow (s t : RWorld K) : Prop where
  disk : ∀ p, s.disk p ⊆ t.disk p
  log : s.log ⊆ t.log

variable {U : Setup} {named : Bool} {T T' : Head → Option Y → Y → Prop} {q : RCmd K} {s t : RWorld K}
theorem RInv.init : RInv U named T ({} : RWorld K) :=
  ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ _ _ h => h.elim (fun ⟨_, _, h⟩ => nomatch h) fun h => nomatch h⟩
theorem RInv.wake (I : RInv U named T s) (q : RCmd K) : RInv U named T (s.wake q) := by
  obtain ⟨l, _, e⟩ := wake_eq s q; rw [e]; exact ⟨I.appr, I.procs, I.heads⟩
theorem ProcOk.grow {P : RProc K} (h : ProcOk U s P) (g : Grow s t) : ProcOk U t P :=
  ⟨h.1, fun e => let ⟨a, b, d, x, y⟩ := h.2 e; ⟨a, b, d, g.disk _ x, y⟩⟩
theorem ProcOk.fix {P P' : RProc K} (h : ProcOk U s P) (e : L.Fix P P') : ProcOk U s P' := by
  obtain ⟨a, b, c, d, _⟩ := e
  unfold ProcOk; rw [a, b, c, d]; exact h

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

theorem RInv.step (I : RInv U named T s) (_ : ∀ P ∈ s.procs, ∀ rid, P.rid = some rid → T P.hd P.name rid) (h : Eff U named q s t) :
    RInv U named T t := by
  have g := h.grow
  have ap : t.appr ⊆ s.appr → ∀ p a, (p, a) ∈ t.appr → .approved p a ∈ t.log ∧ ¬ (a.M.head? = some 255 ∨ (named = true ∧ a.set = none)) :=
    fun e p a x => ⟨g.log (I.appr p a (e x)).1, (I.appr p a (e x)).2⟩
  have sub : t.appr = s.appr → t.appr ⊆ s.appr := fun e => e ▸ List.Subset.refl _
  have pm : ∀ {h : Nat} {P : RProc K}, s.procs[h]? = some P → ProcOk U t P := fun e => (I.procs _ (List.mem_of_getElem? e)).grow g
  have st : ∀ {h : Nat} {P' : RProc K}, ProcOk U t P' → t.procs = s.procs.set h P' → ∀ X ∈ t.procs, ProcOk U t X :=
    fun a e X m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (fun x => (I.procs X x).grow g) fun x => x ▸ a
  have ad : ∀ {P' : RProc K}, ProcOk U t P' → t.procs = s.procs ++ [P'] → ∀ X ∈ t.procs, ProcOk U t X :=
    fun a e X m => (List.mem_append.1 (e ▸ m)).elim (fun x => (I.procs X x).grow g) fun x => List.mem_singleton.1 x ▸ a
  have kp : t.procs = s.procs → ∀ X ∈ t.procs, ProcOk U t X := fun e X m => (I.procs X (e ▸ m)).grow g
  have hh : t.log = s.log → ∀ hd rid i, ((∃ r th, .tagged hd rid i r th ∈ t.log) ∨ .failed hd rid i ∈ t.log) → HeadOk U hd :=
    fun e => e ▸ I.heads
  cases h with
  | same a _ _ d e => exact ⟨ap e, kp a, hh d⟩
  | put _ P _ hP sm a _ _ d e => exact ⟨ap (sub e), st ((pm hP).fix sm.fix) a, hh d⟩
  | approve p x _ hn a _ _ d e =>
    refine ⟨fun p' x' m => ?_, kp a,
      fun a b c x => I.heads a b c (by rw [d] at x; simpa using x)⟩
    rcases List.mem_cons.1 (e ▸ m) with m | m
    · cases m; exact ⟨d ▸ List.mem_cons_self, hn⟩
    · exact ⟨g.log (I.appr _ _ m).1, (I.appr _ _ m).2⟩
  | task P _ _ _ am _ hi _ _ _ a _ _ d e =>
    refine ⟨ap (sub e), ad (ProcOk.grow ⟨headOk_of_admit am, fun k => ⟨?_, ?_⟩⟩ g) a, hh d⟩
    · rw [hi, placeOf, if_neg fun x => by have := x.1; rw [k] at this; cases this]
    have := am.2.2.2; rw [k] at this
    obtain ⟨dk, c⟩ := Option.isSome_iff_exists.1 this.1
    unfold rloads at c
    split at c
    · next z =>
      have c0 := List.find?_some c
      exact ⟨z.1, dk, List.mem_of_find?_eq_some c, of_decide_eq_true c0⟩
    · cases c
  | copy _ P _ hP a _ _ d e => exact ⟨ap (sub e), ad (pm hP) a, hh d⟩
  | first _ P _ _ _ _ _ hP _ fx _ _ _ _ a _ _ d e => exact ⟨ap (sub e), st ((pm hP).fix fx) a, hh d⟩
  | emit _ P _ _ _ l _ hP _ fx _ _ _ _ _ hl a _ _ d e =>
    have no : ∀ x, x ∈ l ++ s.log → (∀ a b c, x ≠ .wrote a b c) → x ∈ s.log := fun x m n =>
      (List.mem_append.1 m).resolve_left fun z => let ⟨a, b, c, e⟩ := hl x z; n a b c e
    refine ⟨ap (sub e), st ((pm hP).fix fx) a, fun a b c x => ?_⟩
    · rcases x with ⟨r, th, x⟩ | x
      · rcases List.mem_cons.1 (d ▸ x) with x | x
        · cases x; exact (pm hP).1
        · exact I.heads _ _ _ (.inl ⟨r, th, no _ x nofun⟩)
      · exact I.heads _ _ _ (.inr (no _ (tl d x nofun) nofun))
  | fail _ P _ _ _ hP _ sm _ _ _ a _ _ d e =>
    refine ⟨ap (sub e), st ((pm hP).fix sm.fix) a, fun a b c x => ?_⟩
    rcases x with ⟨r, th, x⟩ | x
    · exact I.heads _ _ _ (.inl ⟨r, th, tl d x nofun⟩)
    · rcases List.mem_cons.1 (d ▸ x) with x | x
      · cases x; exact (pm hP).1
      · exact I.heads _ _ _ (.inr x)
  | begin _ P _ _ _ _ _ _ _ _ hP _ fx _ _ _ _ _ _ _ _ _ _ _ a _ _ d e =>
    exact ⟨ap (sub e), st ((pm hP).fix fx) a, fun a b c x => I.heads a b c (by rw [d] at x; simpa using x)⟩

theorem rinv_all (cap : Caps) (E : Env) (np : Nat) {α : Type} (A : Prog (RCmd K) (RAns K) α) :
    All (fun r => RInv U named (fun _ _ _ => True) r.2) (A.via (rctrl U cap E np named) {}) :=
  All.via (I := RInv U named fun _ _ _ => True) (fun s q I => (rctrl_all U cap E np named s q).mono fun _ e =>
    (I.wake q).step (fun _ _ _ _ => trivial) e) A {} RInv.init
end E2E.SK.L
