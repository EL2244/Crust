import LedgerRules.PrivacyOrderOblivious
import LedgerRules.SlotNaturality
import LedgerRules.RerunBlind
/-! The core: the order of words that the coalition cannot yet compute decides nothing but the order in sets. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.OrderedCore
open LedgerRules.PassiveSlot
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {Hs : Hist} {Ok : OrdC} {E : Env W}
variable (fr : Free o ∧ Ok o ∧ Ok (reO o l)) (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) (t0 : StrictTotal o.lt) (t : StrictTotal l) (g : Agree Q o.lt l) (c : Closed o Q)
include fr hP hl t0 t g c
theorem ar_re {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) : arch (reO o l) (emp P) (H1 P Hs) ch = arch o (emp P) (H1 P Hs) ch :=
  arch_re g c hP (hl.sound o (Safe.ord_of t0) fr.1.2) hl h
theorem proveSound {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) (nk p fee n) : OR (fun z z' => z'.1 = z.1 ∧ F2 (SR o l P Hs) z.2 z'.2)
    (prove o (emp P) (H1 P Hs) (arch o (emp P) (H1 P Hs) ch) nk p [] fee n)
    (prove (reO o l) (emp P) (H1 P Hs) (arch (reO o l) (emp P) (H1 P Hs) ch) nk p [] fee n) := by
  have A := archOk hP (hl.sound o (Safe.ord_of t0) fr.1.2) ch
  have A' := archOk hP (hl.sound (reO o l) (Safe.ord_of t) fr.1.2) ch
  rw [ar_re fr hP hl t0 t g c h] at A' ⊢
  exact .of (fun z e => prove_re g c hP (Safe.ord_of t) fr.1.2 hl A' (archQ h).2 (Safe.ord_of t0) fr.2.1 fr.2.2 (arch_wide hP ch) e) fun z e =>
    let ⟨_, q, _⟩ := prove_re (o := reO o l) (l := o.lt) g.symm (cl_re c) hP (Safe.ord_of t0) fr.1.2 hl A (archQ h).2 (Safe.ord_of t) fr.2.2 fr.2.1 (arch_wide hP ch) e; Option.isSome_iff_exists.2 ⟨_, q⟩
omit fr hP hl t0 t g c in
theorem at_re {A A'} (e : A' = A) (ks d ch) : let x := coreAt o (emp P) (H1 P Hs) (fun _ => 0) fun _ => A
    let y := coreAt (reO o l) (emp P) (H1 P Hs) (fun _ => 0) fun _ => A'
    y.accept ks d ch = x.accept ks d ch ∧ y.part ks d ch = x.part ks d ch ∧ y.ask ks d ch = x.ask ks d ch := by
  subst e; exact ⟨by krfl, by krfl, by krfl⟩
theorem same_K {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) (ks d) : let x := designH (emp P) Hs W o; let y := designH (emp P) Hs W (reO o l)
    y.accept ks d ch = x.accept ks d ch ∧ y.part ks d ch = x.part ks d ch ∧ y.ask ks d ch = x.ask ks d ch := by
  exact at_re (ar_re (Hs := Hs) fr hP hl t0 t g c h) ks d ch
theorem job_K {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) (ks) :
    (designH (emp P) Hs W (reO o l)).job ks ch = (designH (emp P) Hs W o).job ks ch := by
  funext p _ fee d
  have := proveSound (Hs := Hs) fr hP hl t0 t g c h (fun j => (ks (0, j)).nk) p fee (ch.length - d)
  dsimp only [designH, core, coreAt]
  generalize prove o _ _ _ _ p [] fee _ = x at this; generalize prove (reO o l) _ _ _ _ p [] fee _ = y at this
  cases this with
  | none => rfl
  | some r => exact congrArg (fun s => (Doc.list s, [])) (r.2.map_eq fun _ _ _ _ q => by rcases q with ⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl)
theorem blind_K (mono : Mono E) (kn : ∀ k x, (∀ y ∈ k, Q y) → E.knows k x = true → Q x) :
    Blind (self (designH (emp P) Hs W o)) (altK o l (emp P) Hs) E (parK o l Q (emp P) Hs) where
  mono := mono
  knows := kn
  disk _ _ := rfl
  law := ⟨core_post o _ _ _ _, alt_eq o l P Hs ▸ core_post (reO o l) _ _ _ _⟩
  same h := ⟨fun ks d => same_K fr hP hl t0 t g c h ks d, fun _ => job_K fr hP hl t0 t g c h _⟩
  R f x a _ := R_re g c hl f x a
  prove h ks _ _ p _ _ _ fee d _ := (proveSound fr hP hl t0 t g c h _ p fee _).map fun ⟨k, st⟩ _ e _ r => ⟨r.1, by
      obtain ⟨_, _, _, _, _, rfl, _⟩ := prove_inv _ _ _ e
      exact ⟨.refl _, .inl ⟨pairwise_singleton .., pairwise_singleton ..⟩⟩, r.2.imp fun _ _ _ _ q => by
      rcases q with ⟨_, _, _, a, b, x, y⟩ | ⟨_, _, a, b⟩
      · exact ⟨_, _, _, a, b, y.trans x.symm⟩
      · exact ⟨_, _, _, a, b.trans a, rfl⟩⟩
  claims k := ⟨rfl, fun f m ⟨_, _, e⟩ => by
    obtain ⟨y, _, m⟩ := mem_flatMap.1 m; obtain ⟨j, _, m⟩ := mem_flatMap.1 m
    subst e; rcases mem_append.1 m with m | m <;> split at m <;> first | cases mem_singleton.1 m | cases m⟩
  row f h := by cases f with | d => exact ⟨_, _, rfl⟩ | _ => cases h
  serve _ _ _ := rfl
  pr h := ⟨h.1.flatMap_right _, h.1.map _, .bag (h.1.map _), by
      show (Doc.list _).words ~ (Doc.list _).words; rw [words_list, words_list]; exact (h.1.map _).flatMap_right _, by
      show (Doc.list _).size = (Doc.list _).size; rw [size_list, size_list]; exact ((h.1.symm.map _).map _).sum_nat, h.eq g t c⟩
  refl k q := ⟨.refl _, .inr ⟨rfl, q⟩⟩
  cancel x y := Bool.eq_iff_iff.2 (by
    rw [beq_iff_eq, beq_iff_eq]
    refine (Laws.pack ..).trans (Iff.trans ⟨?_, ?_⟩ (Laws.pack ..).symm) <;> rintro rfl
    · exact PRK.fn (o := reO o l) g.symm t0 (cl_re c) x.symm y.symm
    · exact x.fn g t c y)
  agg {ch} h op ks ks' _ p := by
    show OR _ ((agg o _ (arch o _ _ ch) op ks).map _) ((agg (reO o l) _ (arch (reO o l) _ _ ch) op ks').map _)
    rw [ar_re fr hP hl t0 t g c h, show agg (reO o l) (emp P) (arch o (emp P) (H1 P Hs) ch) op ks' = agg o (emp P) (arch o (emp P) (H1 P Hs) ch) op ks' by krfl]
    exact (agg_perm hP _ op (p.imp fun _ _ _ _ r => r.1)).map fun y y' e _ r => ⟨⟨((sortOn_perm ..).trans r.1).trans (sortOn_perm ..).symm,
      .inl ⟨srt_sortOn t0 .., kS_re (o := o) (l := l) ▸ srt_sortOn t ..⟩⟩, r.2.1, r.2.2, fun q => dq_pack.2 fun x m => dq_pack.1 (aggQ (fun _ =>
        (archOk hP (hl.sound o (Safe.ord_of t0) fr.1.2) ch).wordQ c hl.pub (archQ h).1 (archQ h).2) q e) x (mem_sortOn.1 m)⟩
  apply {ch st b} k h q := by
    have a := stateQ g c hP (hl.sound o (Safe.ord_of t0) fr.1.2) hl h
    rw [(Chain.arch k).1] at a
    show (apply (reO o l) _ _ st b).toOption.map _ = _
    erw [apply_re g hl a q]; krfl
  applyP _ st ks ks' p := by
    have p : F2 (· ~ ·) ks ks' := p.imp fun _ _ _ _ r => r.1
    have u := sortOn_perm (lt := o.lt) (kP o (emp P)) ks; have u' := sortOn_perm (lt := l) (kP (reO o l) (emp P)) ks'
    have f := (u.flatten.trans (flat_perm p)).trans u'.symm.flatten
    have n := (u'.all_eq.trans (all_eq p fun _ _ => one_perm)).trans (u.all_eq (f := Pack.one)).symm
    refine OR.map (R := fun _ _ => True) (.of (fun s e => ?_) fun s e => ?_) fun _ _ _ _ _ => ⟨⟨u.flatMap_right _, rfl⟩,
      (u'.flatMap_right _).trans (.of_eq (by krfl)), rfl⟩
    · cases a : apply o (emp P) (H1 P Hs) st (Doc.sortOn o.lt (kP o (emp P)) ks) with
      | error => erw [a] at e; cases e
      | ok => obtain ⟨s', b⟩ := apply_perm (l := l) hP hl f n a; exact ⟨s', by erw [b]; rfl, trivial⟩
    · cases a : apply (reO o l) (emp P) (H1 P Hs) st (Doc.sortOn l (kP (reO o l) (emp P)) ks') with
      | error => erw [a] at e; cases e
      | ok => obtain ⟨s', b⟩ := apply_perm (l := o.lt) hP hl f.symm n.symm a; erw [b]; rfl
  blk _ ks := forall_mem_cons.2 ⟨⟨_, sortOn_perm .., map_flatten, rfl⟩, forall_mem_singleton.2 ⟨_, sortOn_perm .., map_flatten, rfl⟩⟩
  mk' _ ks q := mk_re g t0 t c q
  tag _ _ _ _ := rfl
  moves b x tb tb' v v' e := moves_eq fr.1 hP b x fun x => .of (fun y a => by
      obtain ⟨y', a'⟩ := Option.isSome_iff_exists.1 (look_iff.2 (e ▸ mem_map_of_mem (look_mem a) : .v x ∈ fcts tb'))
      exact ⟨y', a', opens_of hP (v _ (look_mem a)), opens_of (o := reO o l) hP (v' _ (look_mem a'))⟩)
    fun y a => look_iff.2 (e ▸ mem_map_of_mem (look_mem a) : .v x ∈ fcts tb)
omit fr hP hl t0 t g c
theorem fine_K {lt l accts roles} {Q : Term → Prop} (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) (t : StrictTotal lt) (ms w)
    (r : run (symEnv accts roles lt) (World.start (designH (emp P) Hs Term (symOps lt))) ms = some w) :
    Fine (F := self _) (parK (symOps lt) l Q (emp P) Hs) w := by
  have i := run_inv r; have S := hl.sound (symOps lt) (Safe.ord_of t) (numInj_sym lt)
  refine ⟨fun n m => let ⟨_, e⟩ := getElem?_of_mem m; node_chain i e, fun k m h x mx => ?_,
    fun n m => (Safe.leds (N := .plain S rfl) ⟨nc_sym lt _, numInj_sym lt, hP⟩ (Subset.refl _) i n m).tN⟩
  obtain ⟨y, my, rfl⟩ := mem_map.1 mx
  obtain ⟨⟨j, z, _, _, _, v⟩, _⟩ := hon_src hP S i ((i.pack k m).hon h) m y my
  obtain ⟨_, _, _, po⟩ := i.plan j z v.get
  exact findIdx?_isSome.trans (any_eq_true.2 ⟨_, mem_plans.2 ⟨j, v.get⟩, beq_iff_eq.2 (po.id_of v.txid)⟩)
instance : Keys (designH P Hs) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem rerun_emp (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) : RerunO (designH (emp P) Hs) fun lt => Ok (symOps lt) := fun accts roles p lt nd t k0 k1 g => by
  have k := knows_sym (accts := accts) (roles := roles) (lt := p.lt)
  have cl := run_clean (k.duty hl.pub (virtPub_empty rfl) hP (hl.sound _ (Safe.ord_of p.ord) (numInj_sym _))) p.ok fun _ _ => trivial
  obtain ⟨ms, w, r, a1, a2, a3, a4, a5, a6⟩ := runsSelf (l := lt) (alt_eq (symOps p.lt) lt P Hs)
    (blind_K ⟨free_sym _, k0, k1⟩ hP hl p.ord t g (k.cl (p.seen 1).words) mono_sym fun _ _ a b => known_of_der a (der_of_known b))
    (fine_K hP hl p.ord) p.ok nd fun d m x u => k.mem _ x (by
      refine mem_append_right _ ?_
      rw [TwoOrders.words_list, drop_one]; exact mem_flatMap.2 ⟨_, mem_map_of_mem m, (TwoOrders.words_wire _ d).symm.subset u⟩)
      (cl.K x (view_K p.ms.reverse (by rw [reverse_reverse]; exact p.ok) d (mem_of_mem_tail m) u))
  exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) a1) a2, congrArg reverse a1, a3, a4, a5,
    fun l h => a6.map_eq fun _ _ _ _ e => e l h⟩
end LedgerRules.Criterion.TwoOrders.OrderedCore
