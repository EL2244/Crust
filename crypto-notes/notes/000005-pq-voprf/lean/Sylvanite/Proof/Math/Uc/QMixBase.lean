import Sylvanite.Proof.Math.Uc.QMixRuns
import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! The invariant of the middle game in world 1. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} {T : Final.Setting C (Nz C c k)}
  {α β : Type} {M : Reg Bytes} {V : Eng C c k RR M} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
  {blank : Digest} {H : ∀ z, RZ C c k QR RR z} {τ : Fix P}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)} {X : (C.suite (Nz C c k)).cl.Sim} {code : X.Code}
  {nameOf : Site → Option (Name C)} (F : Faithful T V) {v : Bool} {lim : ℕ∞} {refs val : List Bytes}

theorem validated_eq {pk} {o o' : Option (CK C c k)}
    (h : o ∈ (((C.seeding _).wValidate T.W pk).eval (rd H)).support)
    (h' : o' ∈ (((C.seeding _).wValidate T.W pk).eval (rd H)).support) : o = o' := by
  obtain ⟨a, e⟩ := (T.det_wValidate pk).eval_pure (H := rd H)
  rw [e] at h h'
  simp only [PMF.mem_support_pure_iff] at h h'
  rw [h, h']

theorem runs_eng {q : SimQ} (hq : ∀ l, q ≠ .load l) {t : Low (Yd V blank)} (h : F.Inv H refs val t.1) :
    Runs T V blank H (Uc.sim (Yd V blank).toSimulator (.inr q) t) τ fun o =>
      F.Inv H refs val o.1.2.1 ∧ o.2 = τ :=
  (runs_call F (F.call H refs val (.inr q) _ (fun l e => hq l (Sum.inr.inj e)) h)).mono fun _ e => ⟨e.1, e.2.2⟩

/-- The calls for honest keys other than loads. -/
theorem runs_fn {q : Call fun _ : Bytes => False} (hq : ∀ l, q ≠ .cli (.load l)) {t : Low (Yd V blank)}
    (h : F.Inv H refs val t.1) : Runs T V blank H (fn (S := Sch T ι) (Yd V blank) v q t) τ fun o =>
      F.Inv H refs val o.1.2.1 ∧ o.2 = τ := by
  obtain ⟨s, f⟩ := t
  rcases q with ⟨_, h⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨i, t, x⟩ | ⟨j, r⟩
  · exact h.elim
  · exact (runs_eng F (fun _ e => by cases e) h).bind fun _ _ e => .pure e
  · simp only [fn, functionality]; split_ifs
    exacts [.pure ⟨h, rfl⟩, runs_eng F (fun _ e => by cases e) h]
  · simp only [fn, functionality]; split_ifs
    exacts [.pure ⟨h, rfl⟩, runs_eng F (fun _ e => by cases e) h]
  · simp only [fn, functionality]; split_ifs
    · exact .pure ⟨h, rfl⟩
    refine (runs_eng F (fun _ e => by cases e) h).bind ?_
    rintro ⟨⟨l, ok⟩, s, f⟩ _ ⟨e, rfl⟩
    dsimp only; split_ifs
    · exact .pure ⟨e, rfl⟩
    · refine Runs.bind (runs_eng F (val := val) (refs := refs) (fun _ e => by cases e) e) fun _ _ e => .pure e
  · simp only [fn, functionality]; split_ifs
    · exact .pure ⟨h, rfl⟩
    refine (runs_eng F (fun _ e => by cases e) h).bind ?_
    rintro ⟨⟨l, ok⟩, s, f⟩ _ ⟨e, rfl⟩
    dsimp only; split_ifs
    · exact .pure ⟨e, rfl⟩
    · exact .map ((Runs.read _).mono fun _ e' => ⟨e, e'⟩)
  · simp only [fn, functionality]; split_ifs
    · exact .pure ⟨h, rfl⟩
    refine (runs_eng F (fun _ e => by cases e) h).bind ?_
    rintro ⟨⟨l, ok⟩, s, f⟩ τ ⟨e, rfl⟩
    dsimp only; split_ifs
    · exact (Runs.map (Q' := fun o => o.2 = τ) (Runs.read _)).bind fun _ _ e' => by cases e'; exact .map (runs_eng F (fun _ e => by cases e) e)
    · exact (Runs.pure (Q := fun o => o.2 = τ) rfl).bind fun _ _ e' => by
        cases e'; exact .map (runs_eng F (fun _ e => by cases e) e)
  · exact (hq _ rfl).elim
  · simp only [fn, functionality]; split
    · exact .pure ⟨h, rfl⟩
    · exact (runs_eng F (fun _ e => by cases e) h).bind fun _ _ e => .pure e
  · simp only [fn, functionality]; split
    · exact .pure ⟨h, rfl⟩
    rw [if_neg (by simp)]
    refine (runs_eng F (fun _ e => by cases e) h).bind ?_
    rintro ⟨⟨l, ok⟩, s, f⟩ _ ⟨e, rfl⟩
    dsimp only; split
    · exact .pure ⟨e, rfl⟩
    · exact .map ((Runs.mapM (fun _ => .map (Runs.read _)) _).mono fun _ e' => ⟨e, e'⟩)

theorem runs_full {pk r} {t : Low (Yd V blank)} (h : F.Inv H refs val t.1) :
    Runs T V blank H (fn (S := Sch T ι) (Yd V blank) v (.cli (.load (.full pk (some r)))) t) τ fun o =>
      F.Inv H refs (r :: val) o.1.2.1 ∧ o.2 = τ ∧ ∀ a ∈ o.1.1.2, a = r :=
  (runs_call F (F.full H refs val pk r _ h)).bind fun _ _ e => .pure ⟨e.1, e.2.2, fun a ha => by
    have := (Option.filter_eq_some_iff.1 ha).2
    simp only [Fn.wanted, List.all_append, Bool.and_eq_true] at this
    simpa [eq_comm] using this.1⟩

theorem runs_short {sh r} {t : Low (Yd V blank)} (h : F.Inv H refs val t.1) :
    Runs T V blank H (fn (S := Sch T ι) (Yd V blank) v (.cli (.load (.short sh r))) t) τ fun o =>
      F.Inv H refs val o.1.2.1 ∧ o.2 = τ ∧ ∀ a ∈ o.1.1.2, a = r ∧ r ∈ val :=
  (runs_call F (F.short H refs val sh r _ h)).bind fun _ _ e => .pure ⟨e.1.1, e.2.2, fun a ha => by
    have := Option.filter_eq_some_iff.1 ha
    exact ⟨by simpa [Fn.wanted, eq_comm] using this.2, e.1.2 (by rw [this.1]; rfl)⟩⟩

include F in
/-- The note of an accepted key fixes its key. -/
theorem runs_accepted {pk ck} (hv : Valid T H pk ck) (t : Low (Yd V blank)) :
    Runs T V blank H (tell (Yd V blank) (.accepted pk) t) τ fun o =>
      o.1 = t ∧ o.2 = τ ++ [((ck.kid, some ((C.suite _).keyOf T.Good ck.K)) : Digest × Option (Key P))] := by
  have e : tell (Yd V blank) (.accepted pk) t = (fun o => (o.1.2, o.2)) <$>
      under' (V.call (.inr (.accepted pk)) t.1) t.2 := sim_map ..
  rw [e]
  erw [F.accepted]
  have h : (onZ (RR := RR) ((C.seeding _).wValidate T.W (cut pk))).EndsOn (fun z r => r = H z) (· = some ck) :=
    EndsOn.subst ((EndsOn.eval (fun q => H (.inl q)) _).mono fun a ha =>
      validated_eq (by rwa [QPrf.eval_ask₂] at ha) hv) fun _ => .ask _
  have h' : (one₀ (RR := RR) T.W T.Good (.inl (.inr (.load (cut pk)))) τ).EndsOn (fun z r => r = H z)
      fun o => o.2 = τ ++ [((ck.kid, some ((C.suite _).keyOf T.Good ck.K)) : Digest × Option (Key P))] :=
    .map (h.mono fun _ e => by subst e; rfl)
  refine EndsOn.bind ((h'.subst (ok' := fun x r => okΩ V H (.inr x) r) fun z => ?_).subst fun _ => ?_)
    fun _ e => .pure _ ⟨rfl, e⟩
  all_goals exact .query _ _ fun _ e => .pure _ e

theorem Lowers.reads (hι : Lowers T ι) {q kid} (h : kidOf q = some kid) (hr : kref C kid ∉ refs) :
    Reads T refs (ι (.inr q)) (ask q) :=
  ⟨(hι.keyed refs q kid h hr).1.mono_weight fun b => by
    by_cases e : fgn T.β refs b
    · refine le_of_eq ((if_pos fun x hx => .inr ?_).trans (if_pos e).symm)
      simpa [fgn, hx, Option.any_eq_true] using e
    · rw [if_neg e]; unfold wKept; split_ifs <;> simp,
  fun O => ((hι.keyed refs q kid h hr).2 O).trans (by rw [subst_ask])⟩

theorem ends_lowerLog (L : (C.suite (Nz C c k)).cl.L) :
    (lowerLog T.β (clLog L)).EndsOn (fun _ _ => True) (ClOnly T) := by
  induction L with
  | nil => exact .pure _ nofun
  | cons e L ih =>
    refine (EndsOn.triv _ _).bind fun t _ => .map (ih.mono fun l hl x hx => ?_)
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      exact ⟨_, i, T.β.dec_enc ⟨_, i⟩⟩
    · exact hl x h

theorem ends_retryN {Q R γ} {p : Comp Q R (Option γ)} {A : γ → Prop}
    (h : p.EndsOn (fun _ _ => True) fun o => ∀ a ∈ o, A a) (n) :
    (Suite.retryN p n).EndsOn (fun _ _ => True) fun o => ∀ a ∈ o.2, A a := by
  induction n with
  | zero => exact .pure _ nofun
  | succ n ih =>
    refine h.bind fun o ho => ?_
    cases o with
    | none => exact .map ih
    | some a => exact .pure _ ho

theorem ends_attempts (ck : CK C c k) (t h) : (attemptsOf (simAttempt code ck t h
    ((C.suite _).dummyView X ck t h))).EndsOn (fun _ _ => True) fun o => ∀ a ∈ o.1.2, ∀ j, a.2 j ≠ 0 := by
  refine EndsOn.subst (ok := fun _ _ => True) ((EndsOn.sim (I := fun _ => True) (ends_retryN ?_ _)
    (fun _ _ _ => (EndsOn.triv _ _).mono fun _ _ => ⟨trivial, trivial⟩) trivial).mono fun _ e => e.1)
    fun _ => .triv _ _
  refine (EndsOn.coin _).bind fun o ho => ?_
  rcases o with _ | w
  · exact .pure _ nofun
  refine .map ((EndsOn.triv _ _).mono fun π _ a ha => ?_)
  obtain ⟨π, -, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨oc, hc, h⟩ := (PMF.mem_support_bind_iff ..).1 ho
  rcases oc with _ | oc
  · simp at h
  obtain ⟨ρ, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
  cases e
  exact (Suite.mem_encCoins hc).2.1

theorem onOracle_bind {L} (p : Comp Bytes (RB Bytes Block) α) (f : α → Comp Bytes (RB Bytes Block) β) (t) :
    onOracle (Yd V blank) L (p >>= f) t =
      onOracle (Yd V blank) L p t >>= fun o => onOracle (Yd V blank) L (f o.1) o.2 := sim_bind ..

theorem runs_start (hι : Lowers T ι) {L} (hL : ClOnly T L) {ck : CK C c k} (hr : kref C ck.kid ∉ refs)
    (tag lens) {t : Low (Yd V blank)} (h : F.Inv H refs val t.1) :
    Runs T V blank H (onOracle (Yd V blank) L ((Dum T ι code).start ck tag lens) t) τ fun o =>
      F.Inv H refs val o.1.2.1 ∧ o.2 = τ ∧ ClOnly T o.1.1.2 ∧ ∀ r ∈ o.1.1.1.2, ∃ tg, T.W.tag tg = tag ∧
        C.hashes.toH (rd H (.inl (.inl (.ht ck.kid tg)))) ≠ none ∧ lens.length = P.nMain ∧
        (∀ n ∈ lens, n < 65535) ∧ ∀ d ∈ (show Option (Final.Dummy P) from r.2),
          d.1 = ck.kid ∧ d.2.1 = tg ∧ ∀ j, d.2.2.2 j ≠ 0 := by
  show Runs T V blank H (onOracle _ L (dummyStart T.W T.β ι code ck tag lens) t) τ _
  unfold dummyStart
  split
  swap
  · exact .pure ⟨h, rfl, nofun, nofun⟩
  rename_i tg e
  split_ifs with hl
  · exact .pure ⟨h, rfl, nofun, nofun⟩
  push Not at hl
  rw [map_def, onStrings, blankBlind]
  simp only [Seeding.lift, liftR, Comp.subst_bind, bind_assoc]
  rw [onOracle_bind, show subst ι (subst (fun q => ask (Sum.inr q)) (subst (C.seeding (Nz C c k)).base
    (Suite.hash (.ht ck.kid tg)))) = ι (.inr (.inl (.inl (.ht ck.kid tg)))) from Comp.bind_pure' _]
  refine (runs_reads F hL (hι.reads (q := .inl (.inl (.ht ck.kid tg))) rfl hr) h).bind ?_
  rintro ⟨r, t⟩ _ ⟨h1, h2, -, rfl⟩
  obtain rfl : r = rd H (.inl (.inl (.ht ck.kid tg))) := by simpa using h1
  refine (runs_any F (Q := fun o => ClOnly T o.2 ∧ ∀ r ∈ o.1.2, ∃ tg, T.W.tag tg = tag ∧
    C.hashes.toH (rd H (.inl (.inl (.ht ck.kid tg)))) ≠ none ∧ lens.length = P.nMain ∧
    (∀ n ∈ lens, n < 65535) ∧ ∀ d ∈ (show Option (Final.Dummy P) from r.2),
      d.1 = ck.kid ∧ d.2.1 = tg ∧ ∀ j, d.2.2.2 j ≠ 0) ?_ h2).mono fun o e => ⟨e.2.1, e.2.2.2, e.1⟩
  dsimp only
  split
  · next hh he =>
    refine EndsOn.bind (((ends_attempts ck tg hh).subst (fun _ => .triv _ _)).subst (fun _ => .triv _ _)
      |>.subst fun _ => .triv _ _) fun o ho => EndsOn.bind (.map ((ends_lowerLog _).mono fun _ e => ?_))
      fun _ e => .pure _ e
    refine ⟨e, fun r hr => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hr
    refine ⟨tg, partialInv_some ‹_›, fun e => Option.some_ne_none _ (he.symm.trans e), hl.1, hl.2, ?_⟩
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, ho a ha⟩
  · exact .pure _ ⟨nofun, nofun⟩

theorem ends_finish (st r) : ((Dum T ι code).finish st r).EndsOn (fun _ _ => True) fun o => o.2 = none := by
  refine .map (EndsOn.subst (ok := fun _ _ => True) ?_ fun _ => .triv _ _)
  rcases st with _ | ⟨kid, t, ct, z⟩
  · exact .pure _ rfl
  simp only [clientSim]
  split
  · exact .pure _ rfl
  · exact .map ((EndsOn.triv _ _).mono fun _ _ => rfl)

/-! ### References of public keys, and the invariant through each step -/

variable (T H) in
def Named (pk r : Bytes) : Prop := ∀ ck, Valid T H pk ck → kref C ck.kid = r

variable (T H) in
/-- The keys made have their true references, and no two share a public key or a reference. -/
def Made (made : List (Scheme.Given ℕ)) : Prop :=
  (∀ g ∈ made, ∀ a ∈ g.2, Named T H a.1 a.2) ∧
    made.Pairwise fun g g' => ∀ a ∈ g.2, ∀ b ∈ g'.2, a.1 ≠ b.1 ∧ a.2 ≠ b.2

variable (T H) in
structure Tidy (made : List (Scheme.Given ℕ)) (s : Mid (Dum T ι code)) : Prop where
  odd : ¬ s.flags.odd
  named : ∀ a ∈ s.named, Named T H a.1 a.2 ∧ (some a ∈ s.live ∨ (∃ ck, Valid T H a.1 ck) ∧
    (a.2 ∉ Inside.refs made ∨ s.live.any (·.any (·.2 = a.2))))
  live : ∀ a, some a ∈ s.live → ∃ g ∈ made.take s.live.length, g.2 = some a

theorem named_of {pk ck} (h : Valid T H pk ck) : Named T H pk (kref C ck.kid) := fun _ h' => by
  cases validated_eq h h'; rfl

theorem mem_lookup {l : List (Bytes × Bytes)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

theorem any_live {l : List (Option (Bytes × Bytes))} {r} :
    l.any (·.any (·.2 = r)) ↔ ∃ a, some a ∈ l ∧ a.2 = r := by
  simp only [List.any_eq_true, Option.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h, a, e, e'⟩ => ⟨a, e ▸ h, e'⟩, fun ⟨a, h, e⟩ => ⟨_, h, a, rfl, e⟩⟩

theorem of_expect {ref} {p : (C.seeding (Nz C c k)).M (Option (CK C c k))} {o : ℕ × Option (CK C c k)}
    (h : o ∈ ((expect ref <$> ((0, ·) <$> p)).eval (rd H)).support) {ck} (e : o.2 = some ck) :
    some ck ∈ (p.eval (rd H)).support ∧ ∀ w ∈ ref, w = kref C ck.kid := by
  simp only [eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := h
  obtain ⟨rfl, e'⟩ := Option.filter_eq_some_iff.1 e
  exact ⟨ha, fun w hw => by cases hw; simpa using e'⟩

variable {F} {made : List (Scheme.Given ℕ)} {s : Mid (Dum T ι code)} {t : Low (Yd V blank)}

theorem Tidy.wanted (h : Tidy T H made s) {pk ref ck} (hv : Valid T H pk ck) (hr : ∀ w ∈ ref, w = kref C ck.kid) :
    ¬ ∃ w ∈ Fn.wanted { named := s.named } (.full pk ref), w ≠ kref C ck.kid := by
  rintro ⟨w, hw, ne⟩
  rcases List.mem_append.1 hw with e | e
  · exact ne (hr w (by simpa using e))
  · exact ne ((h.named _ (mem_lookup (by simpa using e))).1 ck hv).symm

theorem Tidy.give (h : Tidy T H made s) (hm : Made T H made) {g} (hg : g = ([], none) ∨
    g = made.getD s.live.length ([], none)) (labels) :
    Tidy T H made { s with
      live := s.live ++ [g.2], labels := labels, named := g.2.toList ++ s.named
      flags.odd := s.flags.odd ∨ ∃ a ∈ g.2, s.named.lookup a.1 ≠ none } := by
  have key : ∀ a ∈ g.2, ∃ hn : s.live.length < made.length, made[s.live.length] = g := fun a ha => by
    rcases hg with rfl | rfl
    · cases ha
    by_cases hn : s.live.length < made.length
    · exact ⟨hn, (List.getD_eq_getElem _ _ hn).symm⟩
    · rw [List.getD_eq_default _ _ (by omega)] at ha; cases ha
  have mem : ∀ a ∈ g.2, g ∈ made := fun a ha => (key a ha).elim fun _ e => e ▸ List.getElem_mem _
  have new : ∀ a ∈ g.2, ∀ b, some b ∈ s.live → b.1 ≠ a.1 ∧ b.2 ≠ a.2 := fun a ha b hb => by
    obtain ⟨hn, e⟩ := key a ha
    obtain ⟨g', h1, h2⟩ := h.live b hb
    have := hm.2
    rw [← List.take_append_drop s.live.length made, List.pairwise_append] at this
    exact this.2.2 g' h1 g (by rw [List.drop_eq_getElem_cons hn, e]; simp) b h2 a ha
  refine ⟨?_, fun a ha => ?_, fun a ha => ?_⟩
  · rintro (e | ⟨a, ha, e⟩)
    · exact h.odd e
    obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨h1, h2 | ⟨⟨ck, hv⟩, h2⟩⟩ := h.named _ (mem_lookup e)
    · exact (new a ha _ h2).1 rfl
    have e' : w = a.2 := (h1 ck hv).symm.trans (hm.1 g (mem a ha) a ha ck hv)
    subst e'
    rcases h2 with h2 | h2
    · exact h2 (List.mem_filterMap.2 ⟨g, mem a ha, by rw [show g.2 = some a from ha]; rfl⟩)
    · obtain ⟨b, hb, e⟩ := any_live.1 h2
      exact (new a ha b hb).2 e
  · rcases List.mem_append.1 ha with e | e
    · have e : a ∈ g.2 := by simpa using e
      exact ⟨hm.1 g (mem a e) a e, .inl (by simp [show g.2 = some a from e])⟩
    · obtain ⟨h1, h2⟩ := h.named a e
      exact ⟨h1, h2.imp (List.mem_append_left _) (.imp id (.imp id fun e => by simp only [List.any_append, e, Bool.true_or]))⟩
  · simp only [List.length_append, List.length_singleton]
    rcases List.mem_append.1 ha with e | e
    · obtain ⟨g', h1, h2⟩ := h.live a e
      exact ⟨g', List.take_subset_take_left _ (Nat.le_succ _) h1, h2⟩
    · have e : g.2 = some a := (List.mem_singleton.1 e).symm
      obtain ⟨hn, e'⟩ := key a e
      exact ⟨g, by rw [List.take_succ_eq_append_getElem hn, e']; simp, e⟩

theorem Base.low (h : Base ι code blank F H made s t τ) {t'} {val}
    (h' : F.Inv H (Inside.refs made) val t'.1) (hv : ∀ r ∈ val, s.live.any (·.any (·.2 = r))) :
    Base ι code blank F H made s t' τ := { h with inv := ⟨val, h', hv⟩ }

theorem Base.hold (h : Base ι code blank F H made s t τ) {x} (hx : ∀ ck, x ≠ some (.inr ck)) (loads named flags)
    (hf : flags.bind = s.flags.bind) :
    Base ι code blank F H made { s with held := s.held ++ [x], loads := loads, named := named, flags := flags } t τ :=
  { h with
    held := fun ck => by simpa [(hx ck).symm] using h.held ck
    bind := hf ▸ h.bind }

theorem bind_keep (h : Base ι code blank F H made s t τ) (l ck) : (keep _ s l ck).flags.bind ↔
    ∃ a ∈ (l, ck) :: s.loaded, ∃ b ∈ (l, ck) :: s.loaded, a.2.kid = b.2.kid ∧ a.2 ≠ b.2 := by
  simp only [keep, h.bind, h.held, List.mem_cons]
  constructor
  · rintro (⟨a, ha, b, hb, e⟩ | ⟨ck', ⟨l', h'⟩, e, ne⟩)
    · exact ⟨a, .inr ha, b, .inr hb, e⟩
    · exact ⟨_, .inr h', _, .inl rfl, kref_inj e, ne⟩
  · rintro ⟨a, rfl | ha, b, rfl | hb, e, ne⟩
    · exact (ne rfl).elim
    · exact .inr ⟨b.2, ⟨b.1, hb⟩, congrArg (kref C) e.symm, ne.symm⟩
    · exact .inr ⟨a.2, ⟨a.1, ha⟩, congrArg (kref C) e, ne⟩
    · exact .inl ⟨a, ha, b, hb, e, ne⟩

theorem held_keep (h : Base ι code blank F H made s t τ) (l ck ck') :
    some (.inr ck') ∈ (keep _ s l ck).held ↔ ∃ l', (l', ck') ∈ (l, ck) :: s.loaded := by
  simp [keep, h.held, exists_or, or_comm]

theorem sessions_keep (h : Base ι code blank F H made s t τ) {asked} (ha : s.asked ⊆ asked) {e st}
    (he : some (.inr (e, st)) ∈ s.sessions) : ∃ ck tg, (ck, e.tag, e.inputs) ∈ asked ∧
    e.ref = kref C ck.kid ∧ T.W.tag tg = e.tag ∧ C.hashes.toH (rd H (.inl (.inl (.ht ck.kid tg)))) ≠ none ∧
    e.inputs.length = P.nMain ∧ (∀ x ∈ e.inputs, x.length < 65535) ∧
    ∀ d ∈ (show Option (Final.Dummy P) from st), d.1 = ck.kid ∧ d.2.1 = tg ∧ ∀ j, d.2.2.2 j ≠ 0 :=
  let ⟨ck, tg, a, b⟩ := h.sessions e st he; ⟨ck, tg, ha a, b⟩

theorem look_snoc {A B} [BEq A] [LawfulBEq A] {l : List (A × Option B)} {a a' b b'}
    (h : ((l ++ [(a, some b)]).lookup a').join = some b') : (l.lookup a').join = some b' ∨ a' = a ∧ b' = b := by
  rw [List.lookup_append] at h
  cases e : l.lookup a' with
  | some o => exact .inl (by simpa [e] using h)
  | none =>
    by_cases e' : a' = a
    · exact .inr ⟨e', by simpa [e, e', eq_comm, e' ▸ e] using h⟩
    · simp [e, List.lookup_cons, beq_eq_false_iff_ne.2 e'] at h

theorem look_snoc' {A B} [BEq A] [LawfulBEq A] {l : List (A × Option B)} {a a' b} (hl : ∀ x ∈ l, x.2 ≠ none)
    (h : (l.lookup a').join ≠ none ∨ a' = a) : ((l ++ [(a, some b)]).lookup a').join ≠ none := by
  rw [List.lookup_append]
  cases e : l.lookup a' with
  | some o =>
    obtain ⟨l₁, l₂, e₁, -⟩ := List.lookup_eq_some_iff.1 e
    simpa using hl (a', o) (by simp [e₁])
  | none =>
    rcases h with h | rfl
    · exact (h (by rw [e]; rfl)).elim
    · simp

theorem Base.full (h : Base ι code blank F H made s t τ) {pk ref ck} (hv : Valid T H pk ck)
    (hr : kref C ck.kid ∉ Inside.refs made) :
    Base ι code blank F H made { keep _ s (.full pk ref) ck with valid := kref C ck.kid :: s.valid } t
      (τ ++ [((ck.kid, some ((C.suite _).keyOf T.Good ck.K)) : Digest × Option (Key P))]) :=
  { h with
    loaded := fun l ck' e => by
      rcases List.mem_cons.1 e with e | e
      · cases e; exact ⟨hr, hv⟩
      · have := h.loaded l ck' e
        cases l with
        | full => exact this
        | short => exact ⟨this.1, this.2.1, this.2.2.1, List.mem_cons_of_mem _ this.2.2.2⟩
    valid := fun r e => by
      rcases List.mem_cons.1 e with rfl | e
      · exact ⟨pk, ref, ck, .head _, rfl⟩
      · obtain ⟨a, b, d, e, e'⟩ := h.valid r e; exact ⟨a, b, d, .tail _ e, e'⟩
    held := held_keep h _ _
    bind := bind_keep h _ _
    asked := fun a e => (h.asked a e).imp fun _ => .tail _
    fixed := fun kid key e => by
      rcases look_snoc e with e | ⟨rfl, rfl⟩
      · obtain ⟨a, b, d, e, e'⟩ := h.fixed kid key e
        exact ⟨a, b, d, .tail _ e, e'⟩
      · exact ⟨pk, ref, ck, .head _, rfl, rfl⟩
    fixes := fun pk' r ck' e => look_snoc' h.someKey (by
      rcases List.mem_cons.1 e with e | e
      · cases e; exact .inr rfl
      · exact .inl (h.fixes _ _ _ e))
    someKey := fun a ha => by
      rcases List.mem_append.1 ha with e | e
      · exact h.someKey a e
      · rw [List.mem_singleton.1 e]; nofun }

theorem Base.short (h : Base ι code blank F H made s t τ) {sh ck}
    (hv : some ck ∈ ((loadShort C _ sh).eval (rd H)).support) (hr : kref C ck.kid ∉ Inside.refs made)
    (hs : kref C ck.kid ∈ s.valid) : Base ι code blank F H made (keep _ s (.short sh (kref C ck.kid)) ck) t τ :=
  { h with
    loaded := fun l ck' e => by
      rcases List.mem_cons.1 e with e | e
      · cases e; exact ⟨hr, hv, rfl, hs⟩
      · exact h.loaded l ck' e
    valid := fun r e => let ⟨a, b, d, e, e'⟩ := h.valid r e; ⟨a, b, d, .tail _ e, e'⟩
    held := held_keep h _ _
    bind := bind_keep h _ _
    asked := fun a e => (h.asked a e).imp fun _ => .tail _
    fixed := fun kid key e => let ⟨a, b, d, e, e'⟩ := h.fixed kid key e; ⟨a, b, d, .tail _ e, e'⟩
    fixes := fun pk' r ck' e => by
      rcases List.mem_cons.1 e with e | e
      · cases e
      · exact h.fixes _ _ _ e }

theorem mem_join {γ} {l : List (Option γ)} {i : ℕ} {a} (h : l[i]?.join = some a) : some a ∈ l :=
  List.mem_of_getElem? (Option.join_eq_some_iff.1 h)

variable (ι code blank F H made) in
/-- The invariant, and the absence of `odd` if it held of `s₀`. -/
def Both (s₀ : Mid (Dum T ι code)) (o : (Mid (Dum T ι code) × Low (Yd V blank)) × Fix P) : Prop :=
  Base ι code blank F H made o.1.1 o.1.2 o.2 ∧ (Made T H made → Tidy T H made s₀ → Tidy T H made o.1.1)

theorem both_live (h : Base ι code blank F H made s t τ) {q : Call fun _ : Bytes => False}
    (hq : ∀ l, q ≠ .cli (.load l)) (i d) : Runs T V blank H (onLive (Dum T ι code) (Yd V blank) v q i d (s, t)) τ
      fun o => Both blank H ι code F made s (o.1.2, o.2) := by
  obtain ⟨val, h1, h2⟩ := h.inv
  unfold onLive; split_ifs
  · exact .map ((runs_fn F hq h1).mono fun o e => ⟨e.2 ▸ h.low e.1 h2, fun _ => id⟩)
  · exact .pure ⟨h, fun _ => id⟩

theorem step_both (hι : Lowers T ι) (q) (h : Base ι code blank F H made s t τ) :
    Runs T V blank H (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim q (s, t)) τ fun o =>
      Both blank H ι code F made s (o.1.2, o.2) := by
  obtain ⟨val, h1, h2⟩ := h.inv
  rcases q with ((I | q) | b) | ⟨_, h⟩ | src | i | i | _ | _ | _ | (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨i, tag, xs⟩ | ⟨j, r⟩
  · have e : Uc.sim (Yd V blank).toSimulator (.inl (.inl (.act I))) t = (fun o => (o.1.1, o.1.2, o.2)) <$>
        under' (V.wake t.1 >>= fun s => (·, s) <$> ask (Q := Op _ V.reg ⊕ _) (R := SumR OpR _)
          (.inl (.act (I.onLeft V.e)))) t.2 := by
      simp only [under', Comp.subst_bind, subst_map, subst_ask]; rfl
    refine .map (e ▸ .map ((runs_under (Q := fun o => F.Inv H _ val o.2) ((F.wake H _ val _ h1).bind fun _ e =>
      .map ((EndsOn.triv _ _).mono fun _ _ => e)) (Cost.bind (m := 0) (F.quiet.1 _) fun _ =>
        (Cost.ask _).map _) _).mono fun o e => ⟨e.2.2 ▸ h.low e.1 h2, fun _ => id⟩))
  · have e : ∀ q, Uc.sim (Yd V blank).toSimulator (.inl (.inl (.query q))) t =
        (fun o => ((), o.1, o.2)) <$> under' (V.query q t.1) t.2 := fun q =>
      (congrArg _ (sim_map ..)).trans (Functor.map_map ..)
    exact .map (e _ ▸ .map ((runs_under (F.query H _ val _ _ h1) (F.quiet.2.1 _ _) _).mono fun o e =>
      ⟨e.2.2 ▸ h.low e.1 h2, fun _ => id⟩))
  · exact .map ((runs_any F (EndsOn.triv _ _) h1).mono fun o e => ⟨e.2.2.2 ▸ h.low e.2.1 h2, fun _ => id⟩)
  · exact h.elim
  · refine .pure ⟨{ h with inv := ⟨val, h1, fun r hr => ?_⟩ }, fun hm ht => ht.give hm ?_ _⟩
    · simp only [List.any_append, h2 r hr, Bool.true_or]
    · split_ifs
      exacts [.inl rfl, .inr rfl]
  iterate 5 (simp only [step, answer]; refine both_live h (fun _ e => ?_) _ _; cases e)
  · refine (runs_reads F h.patch (hι.validate _ pk ref) h1).bind ?_
    rintro ⟨⟨l, _ | ck⟩, t'⟩ _ ⟨e0, e1, -, rfl⟩
    · exact .pure ⟨(h.low e1 h2).hold (fun _ e => by cases e) _ _ _ rfl, fun _ ht => { ht with }⟩
    obtain ⟨hv, hw⟩ := of_expect e0 rfl
    dsimp only
    split_ifs with hr hl
    · refine .map ((runs_full F e1).mono fun o ⟨e2, e3, e4⟩ => ⟨e3 ▸ ((h.low e2 fun r hr => ?_).hold ?_ _ _ _ rfl),
        fun _ ht => ⟨?_, fun a ha => ?_, ht.live⟩⟩)
      · rcases List.mem_cons.1 hr with rfl | hr
        exacts [hl, h2 r hr]
      · cases o.1.1.2 <;> nofun
      · rintro (e | ⟨a, ha, e⟩)
        · exact ht.odd e
        cases e4 a ha
        exact e.elim (· rfl) fun e => e.elim (· hl) (ht.wanted hv hw)
      · rcases List.mem_append.1 ha with e | e
        · cases e' : o.1.1.2 with
          | none => simp [e', naming] at e
          | some w =>
            cases e4 w e'
            obtain rfl : a = (pk, (typed T.W (attempts T.W) T.Good).cref ck) := by simpa [e', naming] using e
            exact ⟨named_of hv, .inr ⟨⟨ck, hv⟩, .inr hl⟩⟩
        · exact ht.named a e
    · exact .pure ⟨(h.low e1 h2).hold (fun _ e => by cases e) _ _ _ rfl, fun _ ht => { ht with }⟩
    · refine .map ((runs_accepted F hv t').mono fun o ⟨e2, e3⟩ => ⟨e2 ▸ e3 ▸ (h.low e1 h2).full hv hr,
        fun _ ht => ⟨fun e => e.elim ht.odd (ht.wanted hv hw), fun a ha => ?_, ht.live⟩⟩)
      rcases List.mem_cons.1 ha with rfl | e
      · exact ⟨named_of hv, .inr ⟨⟨ck, hv⟩, .inl hr⟩⟩
      · exact ht.named a e
  · simp only [step, answer]
    split_ifs with hr hs
    · refine .map ((runs_short F h1).mono fun o ⟨e2, e3, e4⟩ => ⟨e3 ▸ ((h.low e2 h2).hold ?_ _ _ _ rfl),
        fun _ ht => ⟨?_, ht.named, ht.live⟩⟩)
      · cases o.1.1.2 <;> nofun
      · rintro (e | ⟨a, ha, e⟩)
        · exact ht.odd e
        obtain ⟨rfl, e5⟩ := e4 a ha
        exact e.elim (· rfl) fun e => e.elim (· (h2 _ e5)) (by simp [Fn.wanted])
    · refine .map ((runs_reads F h.patch (hι.stored _ sh ref) h1).mono ?_)
      rintro ⟨⟨⟨l, _ | ck⟩, t'⟩, _⟩ ⟨e0, e1, -, rfl⟩
      · exact ⟨(h.low e1 h2).hold (fun _ e => by cases e) _ _ _ rfl, fun _ ht => { ht with }⟩
      obtain ⟨hv, hw⟩ := of_expect e0 rfl
      cases hw ref rfl
      exact ⟨(h.low e1 h2).short hv hr hs, fun _ ht =>
        ⟨fun e => e.elim ht.odd (by simp [Fn.wanted]; rfl), ht.named, ht.live⟩⟩
    · exact .pure ⟨h.hold (fun _ e => by cases e) _ _ _ rfl, fun _ ht => { ht with }⟩
  · simp only [step, answer]
    split
    · exact .pure ⟨{ h with sessions := fun e st he => h.sessions e st (by simpa using he) },
        fun _ ht => { ht with }⟩
    · refine .map ((runs_fn F (fun _ e => by cases e) h1).mono fun o e => ⟨e.2 ▸ { h.low e.1 h2 with
        sessions := fun e st he => h.sessions e st ?_ }, fun _ ht => { ht with }⟩)
      rcases List.mem_append.1 he with he | he
      · exact he
      · cases e' : o.1.1.2 <;> simp [e'] at he
    · next ck hk =>
      obtain ⟨l, hl⟩ := (h.held ck).1 (mem_join hk)
      refine .map ((runs_start F hι h.patch (h.loaded l ck hl).1 tag _ h1).mono fun o ⟨e1, e2, e3, e4⟩ =>
        ⟨e2 ▸ { h.low e1 h2 with
          patch := fun x hx => (List.mem_append.1 hx).elim (e3 x) (h.patch x)
          asked := fun a ha => (List.mem_cons.1 ha).elim (fun e => by subst e; exact ⟨l, hl⟩) (h.asked a)
          sessions := fun e st he => ?_ }, fun _ ht => { ht with }⟩)
      rcases List.mem_append.1 he with he | he
      · exact sessions_keep h (List.subset_cons_self ..) he
      obtain ⟨r, hr, e5⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 he).symm
      cases e5
      obtain ⟨tg, a1, a2, a3, a4, a5⟩ := e4 r hr
      exact ⟨ck, tg, .head _, rfl, a1, a2, by simpa using a3, fun x hx => a4 _ (List.mem_map_of_mem hx), a5⟩
  · simp only [step, answer]
    split
    · exact .pure ⟨h, fun _ => id⟩
    rename_i x hx
    split_ifs
    · exact .pure ⟨h, fun _ => id⟩
    refine .map ?_
    rcases x with j' | ⟨e, st⟩
    · exact .map ((runs_fn F (fun _ e => by cases e) h1).mono fun o e =>
        ⟨e.2 ▸ { h.low e.1 h2 with }, fun _ ht => { ht with }⟩)
    refine (runs_any F (ends_finish st r) h1).bind ?_
    rintro ⟨⟨⟨l, ls⟩, _⟩, t'⟩ _ ⟨rfl, e1, -, rfl⟩
    have hs : ∀ e' st', some (Sum.inr (e', st')) ∈ s.sessions.set j (some (.inr (e, none))) → _ :=
      fun e' st' he => (List.mem_or_eq_of_mem_set he).elim (h.sessions e' st') fun e₀ => by
        cases e₀
        obtain ⟨ck, tg, a1, a2, a3, a4, a5, a6, -⟩ := h.sessions e st (mem_join hx)
        exact ⟨ck, tg, a1, a2, a3, a4, a5, a6, nofun⟩
    cases ls with
    | none => exact .pure ⟨{ h.low e1 h2 with sessions := hs }, fun _ ht => { ht with }⟩
    | some ls =>
      exact (Runs.mapM (fun _ => Runs.out ..) _).bind fun _ _ e =>
        .pure ⟨e ▸ { h.low e1 h2 with sessions := hs }, fun _ ht => { ht with }⟩

theorem step_base (hι : Lowers T ι) (H made q s t τ) (h : Base ι code blank F H made s t τ) :
    Runs T V blank H (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim q (s, t)) τ fun o =>
      Base ι code blank F H made o.1.2.1 o.1.2.2 o.2 := (step_both hι q h).mono fun _ e => e.1

variable (F) in
theorem runs_keys (u : ℕ) : Runs T V blank H
    (firstKeys (S := Sch T ι) (Yd V blank) v u ((Yd V blank).init, {})) [] fun o =>
      F.Pre H o.1.2.1 ∧ o.2 = [] ∧ Made T H o.1.1 ∧
        ∀ g ∈ o.1.1, ∀ a ∈ g.2, some a.2 ∈ o.1.2.2.keys ∧ a ∈ o.1.2.2.named := by
  induction u with
  | zero => exact .pure ⟨F.init H, rfl, ⟨nofun, .nil⟩, nofun⟩
  | succ u ih =>
    refine ih.bind ?_
    rintro ⟨ks, t⟩ _ ⟨h1, rfl, ⟨h2, h3⟩, h4⟩
    refine .map ((runs_call F (F.key H _ h1)).bind ?_)
    rintro ⟨⟨l, g⟩, s, _⟩ _ ⟨⟨e1, e2⟩, ⟨tk, rfl⟩, rfl⟩
    refine .pure ⟨e1, rfl, ⟨fun g' hg a ha => ?_, List.pairwise_append.2 ⟨h3, by simp, fun g₁ hg₁ g₂ hg₂ a ha b hb => ?_⟩⟩,
      fun g' hg a ha => ?_⟩
    · rcases List.mem_append.1 hg with hg | hg
      · exact h2 g' hg a ha
      · cases List.mem_singleton.1 hg
        exact e2 a (Option.filter_eq_some_iff.1 ha).1
    · cases List.mem_singleton.1 hg₂
      have := of_decide_eq_true (Option.filter_eq_some_iff.1 hb).2
      obtain ⟨m1, m2⟩ := h4 g₁ hg₁ a ha
      refine ⟨fun e => ?_, fun e => this.1 (e ▸ m1)⟩
      simpa [e] using List.lookup_eq_none_iff.1 this.2.2 a m2
    · rcases List.mem_append.1 hg with hg | hg
      · exact ⟨List.mem_append_left _ (h4 g' hg a ha).1, List.mem_append_right _ (h4 g' hg a ha).2⟩
      · cases List.mem_singleton.1 hg
        exact ⟨List.mem_append_right _ (List.mem_singleton.2 (congrArg (Option.map Prod.snd) ha).symm),
          List.mem_append_left _ (Option.mem_toList.2 ha)⟩

variable (F) in
theorem runs_names (refs) {t : Low (Yd V blank)} (h : F.Pre H t.1) :
    Runs T V blank H (tell (Yd V blank) (.names refs) t) τ fun o => F.Inv H refs [] o.1.1 ∧ o.2 = τ := by
  have e : tell (Yd V blank) (.names refs) t = (fun o => (o.1.2, o.2)) <$>
      under' (V.call (.inr (.names refs)) t.1) t.2 := sim_map ..
  exact e ▸ .map ((runs_under (F.names H refs _ h) (F.quiet.2.2.2 _ _) _).mono fun _ e => ⟨e.1, e.2.2⟩)

theorem base_init (h : F.Inv H (Inside.refs made) [] t.1) : Base ι code blank F H made {} t [] :=
  ⟨⟨[], h, nofun⟩, nofun, nofun, nofun, by simp, by simp, nofun, nofun, nofun, nofun, nofun⟩

variable (F) in
theorem start_base (H) {u} : Runs T V blank H (firstKeys (S := Sch T ι) (Yd V blank) v u ((Yd V blank).init, {}) >>=
    fun o => (o.1, ·) <$> tell (Yd V blank) (.names (Inside.refs o.1)) o.2) [] fun o =>
      Base ι code blank F H o.1.1 {} o.1.2 o.2 :=
  (runs_keys F u).bind fun _ _ e => .map ((runs_names F _ e.1).mono fun _ e' => by
    exact (e'.2.trans e.2.1).symm ▸ base_init e'.1)

variable (F) in
include F in
theorem odd_zero (hι : Lowers T ι) {u} {Z : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α}
    {j : List (CK C c k × Bytes × List Bytes) → Comp Bytes (RB Bytes Block) β} :
    Pr (law₁ T V blank (judgedGame T V ι code blank nameOf v u lim Z j)) (fun o => o.1.2.flags.odd) = 0 := by
  refine law₁_zero fun H => (runs_keys F u).bind ?_
  rintro ⟨made, t⟩ _ ⟨h1, rfl, hm, -⟩
  refine (runs_names F _ h1).bind ?_
  rintro t _ ⟨h2, rfl⟩
  refine (Runs.sim (I := fun s τ => Base ι code blank F H made s.1 s.2 τ ∧ Tidy T H made s.1) Z
    (fun q s τ e => (step_both hι q e.1).mono fun _ e' => ⟨e'.1, e'.2 hm e.2⟩)
    ⟨base_init h2, id, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩).bind fun o _ e => .map ((Runs.triv ..).mono fun _ _ => e.2.odd)

end Sylvanite.Final.Uc.Mix
