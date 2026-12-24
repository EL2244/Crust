import Model.AL.PInv
namespace E2E.AL.P
open Lean.Grind MM Fields Classical Skel E2E.PA

variable {U : Setup} {E : Env} {cap : Caps} {s s' : World} {h h' : VH}

theorem Core.step (I : Core U E s h) (g : Grow s h s' h')
    (pars : h'.pars = s'.runs.map fun r => U.par r.hd) (nodup : s'.runs.Nodup)
    (heads : ∀ r ∈ s'.runs, r ∈ s.runs ∨ HeadOk U r.hd)
    (procs : ∀ (t : Nat) P, s'.procs[t]? = some P → s.procs[t]? = some P ∨ ProcFact U E s' h' t P)
    (tags : ∀ t ∈ s'.tags, t ∈ s.tags ∨ TagFact U E s' h' t)
    (calls : ∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x)
    (once : ∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v)
    (log : ∀ e ∈ s'.log, e ∈ s.log ∨ LogFact s' h' e)
    (disk : ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d)
    (said : ∀ n i w v, s'.Said n i w v → s.Said n i w v ∨ h'.Formed n i w v := by exact fun _ _ _ _ x => .inl x) : Core U E s' h' where
  pars := pars
  nodup := nodup
  heads r a := (heads r a).elim (I.heads r) id
  procs t P a := (procs t P a).elim (fun b => gProc g (I.procs t P b)) id
  tags t a := (tags t a).elim (fun b => g.tagFact (I.tags t b)) id
  calls x a := (calls x a).elim (fun b => gCall g (I.calls x b)) id
  once n i w v v' sp a b := (once n i w v sp a).elim
    (fun c => (once n i w v' sp b).elim (fun d => I.once n i w v v' sp c d) fun d => d v a) fun c => (c v' b).symm
  log e a := (log e a).elim (fun b => g.logFact (I.log e b)) id
  disk p dk a := (disk p dk a).elim (fun b => let ⟨m, j, d, c⟩ := I.disk p dk b; ⟨m, j, d, g.ext.stored c⟩) id
  said n i w v a := (said n i w v a).elim (fun b => g.ext.formed (I.said n i w v b)) id

theorem Core.put (I : Core U E s h) {t : Nat} {P P' : Proc} (hP : s.procs[t]? = some P) (le : PLe P P') (e : Ext h h')
    (procs : s'.procs = s.procs.set t P') (runs : s'.runs = s.runs) (pars : h'.pars = h.pars)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (new : Grow s h s' h' → ProcFact U E s' h' t P' ∧ (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagFact U E s' h' x) ∧
      (∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x) ∧
      (∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) ∧
      (∀ x ∈ s'.log, x ∈ s.log ∨ LogFact s' h' x) ∧
      ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d)
    (hb : Back s P P' := by exact .inl rfl) (sd : s'.said = s.said := by rfl) : Core U E s' h' := by
  have g := grow_put hP le e procs (runs ▸ List.prefix_refl _) logm diskm hb sd
  obtain ⟨a, b, c, d, f, k⟩ := new g
  refine I.step g (by rw [pars, runs, I.pars]) (runs ▸ I.nodup) (fun r x => .inl (runs ▸ x)) (fun u Q hQ => ?_) b c d f k
    fun _ _ _ _ x => .inl (by unfold World.Said at x ⊢; exact sd ▸ x)
  rw [procs] at hQ
  rcases set_cases hQ with ⟨rfl, rfl⟩ | ⟨_, x⟩
  · exact .inr a
  · exact .inl x

theorem Core.call (I : Core U E s h) {q a} (hs : SaneStep h q a) (hn : ∀ R, q ≠ .new R) (hf : ∀ n i w, q ≠ .form n i w)
    (hc : CallFact U E s ((q, a) :: h) (q, a)) : Core U E s ((q, a) :: h) :=
  I.step (Grow.hist (ext_cons hs)) (by rw [pars_other hn, I.pars]) I.nodup (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ x => .inl x) (fun _ x => (List.mem_cons.1 x).elim (fun e => .inr (e ▸ hc)) .inl)
    (fun n i w _ _ x => (List.mem_cons.1 x).elim (fun e => absurd (congrArg Prod.fst e).symm (hf n i w)) .inl)
    (fun _ x => .inl x) (fun _ _ x => .inl x)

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
theorem Core.run_of_par (I : Core U E s h) {n : Nat} {R} (x : h.pars[n]? = some R) : ∃ r, s.runs[n]? = some r ∧ R = U.par r.hd := by
  rw [I.pars, List.getElem?_map] at x
  cases y : s.runs[n]? with
  | none => rw [y] at x; cases x
  | some r => rw [y] at x; exact ⟨r, rfl, (Option.some.inj x).symm⟩
theorem Static.loads {P : Proc} (H : Static U s P) (hk : P.hd.kind ≠ .keygen) (ho : P.i.val < 128) :
    Loads s P.p P.hd P.name ∧ P.i = oldId P.p.2 := by
  rcases H.role with ⟨a, _⟩ | ⟨_, a⟩ | ⟨_, _, a⟩
  · exact absurd a hk
  · exact a
  · rw [a] at ho; simp only [newId] at ho; omega
theorem Core.parent (I : Core U E s h) {n m k d r} (hr : s.runs[n]? = some r) (x : h.Parent n m k d) :
    r.hd.kind ≠ .keygen ∧ r.hd.kh = some k ∧ ∃ j p dk, DiskFact U E s h m j p k d ∧ s.disk p = some dk ∧ dk.name = r.name ∧
      p.1 = r.hd.desc := by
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
    obtain ⟨⟨x0, _, d0, x1, x2, x3⟩, _⟩ := F.st.loads y.1.1 y.1.2
    obtain ⟨dk, _, _, z1, z2, _⟩ := id D
    rw [x1] at z1
    have z1 := Option.some.inj z1
    subst z1
    exact ⟨y.1.1, z2 ▸ x3, j, _, d0, D, x1, x2, x0⟩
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
theorem Inv.liftV {α : Type} (I : Inv U E s h cap) (T : Prog Bytes Y α) :
    Safe E cap (liftV T) h fun x h' => Inv U E s h' cap ∧ Ext h h' ∧ Traced T h'.tbl x :=
  safe_liftV (fun h => Inv U E s h cap) (fun _ _ J => ⟨J.general.1, J.general.2.1, J.general.2.2, trivial⟩)
    (fun _ _ _ J hs => ⟨J.1.call hs (fun _ e => by cases e) (fun _ _ _ e => by cases e) trivial,
      J.2.other J.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl⟩) T h I
theorem ProcFact.dead {t : Nat} {P : Proc} (y : ProcFact U E s h t P) : ProcFact U E s h t { P with dead := true } :=
  ⟨⟨y.st.head, y.st.lt, nofun, y.st.key, y.st.role⟩, y.idle, fun n ns a => let ⟨b, c, d, f⟩ := y.run n ns a
    ⟨b, c, d, fun cs k => let z := f cs k; ⟨z.pass, z.k23, z.k24, z.tie, z.k25, z.b16, z.b17, z.b18⟩⟩⟩
theorem Inv.dead (I : Inv U E s h cap) {t : Nat} {P : Proc} (hP : s.procs[t]? = some P) :
    Inv U E (s.put t { P with dead := true }) h cap :=
  ⟨I.1.put hP (PLe.dead P true) (Ext.refl h) rfl rfl rfl (fun _ x => x) (fun _ _ x => x) fun g =>
    ⟨(gProc g (I.1.procs t P hP)).dead, fun _ x => .inl x, fun _ x => .inl x, fun _ _ _ _ _ x => .inl x,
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
/-- A form of a phase enters the log of the world. -/
theorem Inv.said (I : Inv U E s h cap) {n i w v} (hs : SaneStep h (.form n i w) (.vec v)) (hv : LenOk w v) (sp : ¬ spread w)
    (hf : FormFact U { s with said := (n, i, w, v) :: s.said } n i w) :
    Inv U E { s with said := (n, i, w, v) :: s.said } ((.form n i w, .vec v) :: h) cap :=
  ⟨I.1.step ⟨ext_cons hs, List.prefix_refl _, fun _ x => x, fun _ _ x => x, fun _ P x => ⟨P, x, PLe.refl P⟩,
      fun _ Q _ _ a b => .inl ⟨Q, a, b, rfl⟩, fun _ x => List.mem_cons_of_mem _ x⟩
    ((pars_other (q := .form n i w) fun _ e => by cases e).trans I.1.pars) I.1.nodup (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ x => .inl x) (fun _ x => (List.mem_cons.1 x).elim (fun e => .inr (by subst e; exact ⟨hv, hf⟩)) .inl)
    (fun _ _ _ _ p x => (List.mem_cons.1 x).elim (fun e => by cases e; exact absurd p sp) .inl)
    (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ _ _ _ x => (List.mem_cons.1 x).elim (fun e => by cases e; exact .inr List.mem_cons_self) .inl),
   I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => nomatch e) rfl rfl rfl⟩

end E2E.AL.P
