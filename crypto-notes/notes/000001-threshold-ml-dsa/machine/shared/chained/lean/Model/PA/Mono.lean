import Model.PA.Mono1
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel

variable {U : Setup} {E : Env} {cap : Caps} {s s' : World} {h h' : VH}

theorem Core.step (I : Core U E s h) (g : Grow s h s' h')
    (pars : h'.pars = s'.runs.map fun r => U.par r.hd) (nodup : s'.runs.Nodup)
    (heads : ∀ r ∈ s'.runs, r ∈ s.runs ∨ HeadOk U r.hd)
    (procs : ∀ (t : Nat) P, s'.procs[t]? = some P → s.procs[t]? = some P ∨ ProcFact U E s' h' t P)
    (tags : ∀ t ∈ s'.tags, t ∈ s.tags ∨ TagFact U E s' h' t)
    (calls : ∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x)
    (once : ∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v)
    (log : ∀ e ∈ s'.log, e ∈ s.log ∨ LogFact s' h' e)
    (disk : ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d) : Core U E s' h' where
  pars := pars
  nodup := nodup
  heads r a := (heads r a).elim (I.heads r) id
  procs t P a := (procs t P a).elim (fun b => g.procFact (I.procs t P b)) id
  tags t a := (tags t a).elim (fun b => g.tagFact (I.tags t b)) id
  calls x a := (calls x a).elim (fun b => g.callFact (I.calls x b)) id
  once n i w v v' sp a b := (once n i w v sp a).elim
    (fun c => (once n i w v' sp b).elim (fun d => I.once n i w v v' sp c d) fun d => d v a) fun c => (c v' b).symm
  log e a := (log e a).elim (fun b => g.logFact (I.log e b)) id
  disk p dk a := (disk p dk a).elim (fun b => let ⟨m, j, d, c⟩ := I.disk p dk b; ⟨m, j, d, g.ext.stored c⟩) id

theorem set_cases {α : Type} {l : List α} {t u : Nat} {a b : α} (x : (l.set t a)[u]? = some b) :
    (u = t ∧ b = a) ∨ (u ≠ t ∧ l[u]? = some b) := by
  by_cases hu : t = u
  · subst hu
    have hl : t < l.length := by simpa using (List.getElem?_eq_some_iff.1 x).1
    rw [List.getElem?_set_self hl] at x
    exact .inl ⟨rfl, (Option.some.inj x).symm⟩
  · rw [List.getElem?_set_ne hu] at x
    exact .inr ⟨fun e => hu e.symm, x⟩

def Back (s : World) (P P' : Proc) : Prop := P'.run = P.run ∨ ∀ n ns, P'.run = some (n, ns) → ¬ ∃ R, AtRun s n P'.i R
theorem grow_put {t : Nat} {P P' : Proc} (hP : s.procs[t]? = some P) (le : PLe P P') (e : Ext h h')
    (procs : s'.procs = s.procs.set t P') (runs : s.runs <+: s'.runs)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (hb : Back s P P' := by exact .inl rfl) : Grow s h s' h' := by
  refine ⟨e, runs, logm, diskm, fun u Q hQ => ?_, fun u Q' n ns hQ hr => ?_⟩
  · rw [procs]
    by_cases hu : t = u
    · subst hu
      rw [hP] at hQ; cases hQ
      exact ⟨P', by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1], le⟩
    · exact ⟨Q, by rw [List.getElem?_set_ne hu, hQ], PLe.refl Q⟩
  · rw [procs] at hQ
    rcases set_cases hQ with ⟨rfl, rfl⟩ | ⟨_, x⟩
    · exact hb.elim (fun z => .inl ⟨P, hP, z ▸ hr, le.i.symm⟩) fun z => .inr (z n ns hr)
    · exact .inl ⟨Q', x, hr, rfl⟩

theorem Core.put (I : Core U E s h) {t : Nat} {P P' : Proc} (hP : s.procs[t]? = some P) (le : PLe P P') (e : Ext h h')
    (procs : s'.procs = s.procs.set t P') (runs : s'.runs = s.runs) (pars : h'.pars = h.pars)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (new : Grow s h s' h' → ProcFact U E s' h' t P' ∧ (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagFact U E s' h' x) ∧
      (∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x) ∧
      (∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) ∧
      (∀ x ∈ s'.log, x ∈ s.log ∨ LogFact s' h' x) ∧
      ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d)
    (hb : Back s P P' := by exact .inl rfl) : Core U E s' h' := by
  have g := grow_put hP le e procs (runs ▸ List.prefix_refl _) logm diskm hb
  obtain ⟨a, b, c, d, f, k⟩ := new g
  refine I.step g (by rw [pars, runs, I.pars]) (runs ▸ I.nodup) (fun r x => .inl (runs ▸ x)) (fun u Q hQ => ?_) b c d f k
  rw [procs] at hQ
  rcases set_cases hQ with ⟨rfl, rfl⟩ | ⟨_, x⟩
  · exact .inr a
  · exact .inl x

theorem Core.call (I : Core U E s h) {q a} (hs : SaneStep h q a) (hn : ∀ R, q ≠ .new R) (hf : ∀ n i w, q ≠ .form n i w)
    (hc : CallFact U E s ((q, a) :: h) (q, a)) : Core U E s ((q, a) :: h) :=
  I.step (Grow.hist (ext_cons hs)) (by rw [pars_other hn, I.pars]) I.nodup (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ x => .inl x) (fun _ x => (List.mem_cons.1 x).elim (fun e => .inr (e ▸ hc)) .inl)
    (fun n i w _ _ x => (List.mem_cons.1 x).elim (fun e => absurd (congrArg Prod.fst e).symm (hf n i w)) .inl)
    (fun _ x => .inl x) fun _ _ x => .inl x

theorem Core.len (I : Core U E s h) : h.pars.length = s.runs.length := by rw [I.pars, List.length_map]
theorem Core.bounded (I : Core U E s h) : Bounded h := fun _ _ _ _ y => I.len ▸ I.calls _ y
theorem Core.atRun_unique (I : Core U E s h) {t n : Nat} {ns} {P P' : Proc} (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    (x : AtRun s n P.i P') : P' = P := by
  obtain ⟨t', ns', a, b, c⟩ := x
  obtain ⟨_, f, _⟩ := (I.procs t P hP).run n ns hr
  have e := f.2 t' P' ns' a b c
  subst e
  rw [hP] at a
  exact (Option.some.inj a).symm
theorem Core.par (I : Core U E s h) {n : Nat} {r} (x : s.runs[n]? = some r) : h.pars[n]? = some (U.par r.hd) := by
  rw [I.pars, List.getElem?_map, x]; rfl
theorem Static.loads {P : Proc} (H : Static U s P) (hk : P.hd.kind ≠ .keygen) (ho : P.i.val < 128) :
    Loads s P.p P.hd P.name ∧ P.i = oldId P.p.2 := by
  rcases H.role with ⟨a, _⟩ | ⟨_, a⟩ | ⟨_, _, a⟩
  · exact absurd a hk
  · exact a
  · rw [a] at ho; simp only [newId] at ho; omega
theorem Core.parent (I : Core U E s h) {n m k d r} (hr : s.runs[n]? = some r) (x : h.Parent n m k d) :
    r.hd.kind ≠ .keygen ∧ r.hd.kh = some k ∧ ∃ j p dk, DiskFact U E s h m j p k d ∧ s.disk p = some dk ∧ dk.name = r.name := by
  obtain ⟨i, p, j, ⟨l, kn, a, hj⟩, a', hs⟩ := x
  obtain ⟨P, ⟨t, ns, b, c, _⟩, f⟩ := I.calls _ hj
  have D : DiskFact U E s h m j p k d := I.calls _ hs
  have F := I.procs t P b
  have e := (F.run n ns c).1
  rw [hr] at e
  have e := Option.some.inj e
  subst e
  unfold srcOf at f
  split at f
  next y =>
    have f := Option.some.inj f
    subst f
    obtain ⟨⟨_, _, d0, x1, x2, x3⟩, _⟩ := F.st.loads y.1.1 y.1.2
    obtain ⟨dk, _, _, z1, z2, _⟩ := id D
    rw [x1] at z1
    have z1 := Option.some.inj z1
    subst z1
    exact ⟨y.1.1, z2 ▸ x3, j, _, d0, D, x1, x2⟩
  next => cases f
theorem Core.parent_of (I : Core U E s h) {t n : Nat} {ns} {P : Proc} (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    (hk : P.hd.kind ≠ .keygen) (hS : P.i ∈ (U.par P.hd).S) : ∃ m k d, h.Parent n m k d ∧ P.hd.kh = some k := by
  have F := I.procs t P hP
  have ho := F.st.place.2.2.1 hS
  obtain ⟨⟨_, _, d0, x1, _, x3⟩, _⟩ := F.st.loads hk ho
  obtain ⟨m, j, d, y⟩ := I.disk _ _ x1
  have z := (F.run n ns hr).2.2.1
  rw [srcOf, if_pos ⟨⟨hk, ho⟩, hS⟩] at z
  exact ⟨m, d0.key, d, ⟨P.i, P.p, j, z, y⟩, x3⟩
theorem Inv.general (I : Inv U E s h cap) : (∀ x ∈ h, ¬ x.1.final) ∧ h.blocks ≤ cap.blk ∧ (h.firsts .keygen).length ≤ cap.kg := by
  refine ⟨fun x hx hf => ?_, I.2.blk ▸ I.2.blk_le, I.2.kg ▸ I.2.kg_le⟩
  have y := I.1.calls x hx
  obtain ⟨q, a⟩ := x
  cases q with
  | forge => exact y
  | guess => exact y
  | _ => exact hf
theorem Cnt.other (C : Cnt s h cap) (hb : Bounded h) {q a} (hp : ∀ n, ¬ IsPass q a n)
    (e1 : s'.kgs = s.kgs) (e2 : s'.bats = s.bats) (e3 : s'.blocks = s.blocks) : Cnt s' ((q, a) :: h) cap :=
  ⟨by rw [firsts_other hb hp, e1, C.kg], fun n => by rw [firsts_other hb hp, e2, C.bat], by rw [blocks_other hb hp, e3, C.blk],
   e1 ▸ C.kg_le, e3 ▸ C.blk_le⟩
theorem Cnt.same (C : Cnt s h cap) (e1 : s'.kgs = s.kgs) (e2 : s'.bats = s.bats) (e3 : s'.blocks = s.blocks) : Cnt s' h cap :=
  ⟨e1 ▸ C.kg, e2 ▸ C.bat, e3 ▸ C.blk, e1 ▸ C.kg_le, e3 ▸ C.blk_le⟩
theorem Inv.liftV {α : Type} (I : Inv U E s h cap) (T : Prog Bytes Y α) :
    Safe E cap (liftV T) h fun x h' => Inv U E s h' cap ∧ Ext h h' ∧ Traced T h'.tbl x :=
  safe_liftV (fun h => Inv U E s h cap) (fun _ _ J => ⟨J.general.1, J.general.2.1, J.general.2.2, trivial⟩)
    (fun _ _ _ J hs => ⟨J.1.call hs (fun _ e => by cases e) (fun _ _ _ e => by cases e) trivial,
      J.2.other J.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl⟩) T h I
theorem ProcFact.dead {t : Nat} {P : Proc} (y : ProcFact U E s h t P) (b : Bool) : ProcFact U E s h t { P with dead := b } :=
  ⟨⟨y.st.head, y.st.lt, y.st.hon, y.st.key, y.st.role⟩, y.idle, y.nophase, fun n ns a => let ⟨b, c, d, f⟩ := y.run n ns a
    ⟨b, c, d, fun cs k => let z := f cs k; ⟨z.pass, z.k23, z.k24, z.tie, z.k25, z.b16, z.b17, z.b18, z.ph, z.apart⟩⟩⟩
theorem PLe.dead (P : Proc) (b : Bool) : PLe P { P with dead := b } :=
  let y := PLe.refl P; ⟨rfl, rfl, rfl, rfl, y.run, y.cs, y.ph⟩
theorem Inv.dead (I : Inv U E s h cap) {t : Nat} {P : Proc} (hP : s.procs[t]? = some P) :
    Inv U E (s.put t { P with dead := true }) h cap :=
  ⟨I.1.put hP (PLe.dead P true) (Ext.refl h) rfl rfl rfl (fun _ x => x) (fun _ _ x => x) fun g =>
    ⟨(g.procFact (I.1.procs t P hP)).dead true, fun _ x => .inl x, fun _ x => .inl x, fun _ _ _ _ _ x => .inl x,
     fun _ x => .inl x, fun _ _ x => .inl x⟩, I.2.same rfl rfl rfl⟩
abbrev Keeps (U : Setup) (E : Env) (cap : Caps) : Ans × World → VH → Prop := fun r h' => Inv U E r.2 h' cap
theorem safe_refuse (I : Inv U E s h cap) {t : Nat} {P : Proc} (hP : s.procs[t]? = some P) (j) :
    Safe E cap (refuse s t P j) h (Keeps U E cap) := I.dead hP
theorem safe_onOk (I : Inv U E s h cap) {t : Nat} {P : Proc} (hP : s.procs[t]? = some P) {v k}
    (hk : ∀ e, v = .ok e → Safe E cap (k e) h (Keeps U E cap)) : Safe E cap (onOk s t P v k) h (Keeps U E cap) := by
  cases v with
  | drop => exact safe_refuse I hP none
  | complain j => exact safe_refuse I hP (some j)
  | ok e => exact hk e rfl
theorem sane_form {n i w a} (ha : SaneStep h (.form n i w) a) : ∃ v, a = .vec v ∧ LenOk w v := by
  cases w with
  | key => rcases ha with rfl | rfl <;> exact ⟨_, rfl, trivial⟩
  | _ => exact ha
theorem safe_askVec {α : Type} {n i w} {k : Vec → Prog VQ VA α} {Q} (hl : Legal E h cap (.form n i w))
    (hk : ∀ v, LenOk w v → SaneStep h (.form n i w) (.vec v) → Safe E cap (k v) ((.form n i w, .vec v) :: h) Q) :
    Safe E cap (askVec (.form n i w) k) h Q := by
  refine ⟨hl, fun a ha => ?_⟩
  obtain ⟨v, rfl, hv⟩ := sane_form ha
  exact hk v hv ha
/-- A form that changes nothing else. -/
theorem Inv.formed (I : Inv U E s h cap) {n i w v} (hs : SaneStep h (.form n i w) (.vec v)) (hv : LenOk w v) (sp : ¬ spread w)
    (hf : FormFact U s n i w) : Inv U E s ((.form n i w, .vec v) :: h) cap :=
  ⟨I.1.step (Grow.hist (ext_cons hs)) ((pars_other (q := .form n i w) fun _ e => by cases e).trans I.1.pars) I.1.nodup (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ x => .inl x) (fun _ x => (List.mem_cons.1 x).elim (fun e => .inr (by subst e; exact ⟨hv, hf⟩)) .inl)
    (fun _ _ _ _ p x => (List.mem_cons.1 x).elim (fun e => by cases e; exact absurd p sp) .inl)
    (fun _ x => .inl x) (fun _ _ x => .inl x), I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => nomatch e) rfl rfl rfl⟩
theorem safe_askEncResps {n i J} (l : List (Sig.NP Int × Nat)) (I : Inv U E s h cap)
    (hg : ∃ lam pos m L v, h.Formed n i (.gate J lam pos m L) v)
    (hl : ∀ x ∈ l, ∃ st L v a t, h.Formed n i (.v st J L) v ∧ L[x.2]? = some (a, t, x.1)) :
    Safe E cap (askEncResps n i J l) h fun _ h' => Inv U E s h' cap ∧ Ext h h' := by
  induction l generalizing h with
  | nil => exact ⟨I, .refl h⟩
  | cons x l ih =>
    refine And.intro ⟨I.general.1, I.general.2.1, I.general.2.2, hg, hl x List.mem_cons_self⟩ fun a ha => ?_
    have e := ext_cons ha
    cases a with
    | bytes b =>
      have I' : Inv U E s ((.encResp n i J x.2 x.1, .bytes b) :: h) cap :=
        ⟨I.1.call ha (fun _ => nofun) (fun _ _ _ => nofun) trivial,
         I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => nomatch e) rfl rfl rfl⟩
      obtain ⟨x1, x2, x3, x4, x5, g⟩ := hg
      exact Safe.map ((ih I' ⟨x1, x2, x3, x4, x5, e.formed g⟩ fun y m =>
        let ⟨st, L, v, a, t, f, z⟩ := hl y (List.mem_cons_of_mem _ m); ⟨st, L, v, a, t, e.formed f, z⟩).mono
        fun _ _ z => ⟨z.1, e.trans z.2⟩)
    | _ => exact safe_fail

end E2E.PA
