import Model.PC.Defs
import Model.SKC.DefL
namespace E2E.SKC.W
open Lean.Grind MM Fields Classical Skel E2E.PC
open E2E.PA (AtRun tieC)

abbrev FR := Nat → Option (Rid × Vec)
section
variable (U : Setup) (s : World) (h : VH) (tab : TieTab)
def Late (_ : TieTab) (n : Nat) (r : Rid) (cs : List Common) : Prop :=
  (∀ j ∈ (U.par r.hd).hon (U.par r.hd).S, ∃ P cs', AtRun s n j P ∧ P.cs = some cs' ∧ cs.take 23 <+: cs') ∧
  ∃ e, h.All (U.par r.hd) n .seed e ∧ ShortP (U.par r.hd) e 0 12 (valV (U.par r.hd).S (cs.getD 23 .nil).ents (12, 0)).p
def TagW (x : PTag) : Prop :=
  (x.nm = .omega → x.th.1.length = 23 ∧ ∃ P cs, AtRun s x.n x.i P ∧ P.cs = some cs ∧ x.th.1 <+: cs) ∧
  (x.nm = .stored → ∃ P ns dk, AtRun s x.n x.i P ∧ P.run = some (x.n, ns) ∧ s.disk P.p = some dk ∧
    dk.name = .at P.hd P.name ns x.th.1)
def ProcW (P : Proc) : Prop := ∀ n ns cs, P.run = some (n, ns) → P.cs = some cs →
  (P.hd.kind = .keygen → 24 ≤ cs.length → Late U s h tab n ⟨P.hd, P.name, ns⟩ cs) ∧
  ((P.hd.kind = .keygen ∧ 26 ≤ cs.length) ∨ P.hd.kind = .reshare → ∃ dk, s.disk P.p = some dk ∧ dk.name = .at P.hd P.name ns cs) ∧
  (P.hd.kind = .reshare → P.p.1 = P.hd.newDesc ∧ P.i = newId P.p.2)
def Rows (R : Par) (e : Id → Vec) (V : List (List Int)) (d : Vec) : Prop := ∀ l, l < 86 → ∃ x y,
  Opens ptP R.f R.S (R.hon R.S) (fun j => (e j).p.getD (2 + l) 0) x ∧
  Opens ptQ R.f R.S (R.hon R.S) (fun j => (e j).q.getD l 0) y ∧ TieEq V d l x y
def StoreW (n : Nat) (d : Vec) : Prop := ∃ r, s.runs[n]? = some r ∧ (r.hd.kind = .keygen → ∃ cs e, 24 ≤ cs.length ∧
  d = (cs.getD 22 .nil).sum ∧ Late U s h tab n r cs ∧ h.All (U.par r.hd) n (.tee (tieC cs)) e ∧ Rows (U.par r.hd) e (tieC cs) d ∧
  ∃ i P cs', AtRun s n i P ∧ P.cs = some cs' ∧ cs.take 24 <+: cs')
def MarkW (p : Party) : Prop := ∃ dk, s.disk p = some dk ∧
  ∀ i ∈ U.good p.1, ∃ dk', s.disk (atId p.1 i) = some dk' ∧ dk'.name = dk.name
def FixW (n : Nat) (_ : Rid) (d : Vec) : Prop := ∃ r, s.runs[n]? = some r ∧ r.hd.kind = .keygen ∧
  ∃ i ∈ (U.par r.hd).hon (U.par r.hd).S, ∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ 23 ≤ cs.length ∧ (cs.getD 22 .nil).sum = d
structure WI (fr : FR) : Prop where
  tags : ∀ x ∈ s.tags, TagW s x
  procs : ∀ (t : Nat) P, s.procs[t]? = some P → ProcW U s h tab P
  store : ∀ n i p k d, h.Stored n i p k d → StoreW U s h tab n d
  mark : ∀ p, s.mark p = true → MarkW U s p
  fix : ∀ n r d, fr n = some (r, d) → FixW U s n r d
end

structure Le (P P' : Proc) : Prop where
  p : P'.p = P.p
  hd : P'.hd = P.hd
  name : P'.name = P.name
  i : P'.i = P.i
  run : ∀ x, P.run = some x → P'.run = some x
  cs : ∀ c, P.cs = some c → ∃ c', P'.cs = some c' ∧ c <+: c'
theorem Le.refl (P : Proc) : Le P P := ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨c, x, List.prefix_refl _⟩⟩
structure G (s : World) (h : VH) (tab : TieTab) (s' : World) (h' : VH) (tab' : TieTab) : Prop where
  mem : ∀ x ∈ h, x ∈ h'
  tab : ∀ c V, look tab c = some V → look tab' c = some V
  runs : s.runs <+: s'.runs
  disk : ∀ p d, s.disk p = some d → s'.disk p = some d
  procs : ∀ (t : Nat) P, s.procs[t]? = some P → ∃ P', s'.procs[t]? = some P' ∧ Le P P'

variable {U : Setup} {s s' : World} {h h' : VH} {tab tab' : TieTab} {fr fr' : FR}
namespace G
variable (g : G s h tab s' h' tab')
include g
theorem atRun {n i P} (x : AtRun s n i P) : ∃ P', AtRun s' n i P' ∧ Le P P' := by
  obtain ⟨t, ns, a, b, c⟩ := x
  obtain ⟨P', a', l⟩ := g.procs t P a
  exact ⟨P', ⟨t, ns, a', l.run _ b, l.i.trans c⟩, l⟩
theorem held {n i} {c : List Common} (x : ∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ c <+: cs) :
    ∃ P cs, AtRun s' n i P ∧ P.cs = some cs ∧ c <+: cs := by
  obtain ⟨P, cs, a, b, e⟩ := x
  obtain ⟨P', a', l⟩ := g.atRun a
  obtain ⟨c', b', e'⟩ := l.cs _ b
  exact ⟨P', c', a', b', e.trans e'⟩
theorem all {R n w e} (x : h.All R n w e) : h'.All R n w e := fun j hj => g.mem _ (x j hj)
theorem run {n : Nat} {r} (x : s.runs[n]? = some r) : s'.runs[n]? = some r := PA.prefix_get g.runs x
theorem late {n r cs} (x : Late U s h tab n r cs) : Late U s' h' tab' n r cs :=
  ⟨fun j hj => g.held (x.1 j hj), let ⟨e, a, b⟩ := x.2; ⟨e, g.all a, b⟩⟩
theorem tagW {x} (y : TagW s x) : TagW s' x := by
  refine ⟨fun e => ⟨(y.1 e).1, g.held (y.1 e).2⟩, fun e => ?_⟩
  obtain ⟨P, ns, dk, a, b, c, d⟩ := y.2 e
  obtain ⟨P', a', l⟩ := g.atRun a
  exact ⟨P', ns, dk, a', l.run _ b, by rw [l.p]; exact g.disk _ _ c, by rw [l.hd, l.name]; exact d⟩
theorem procW {P} (y : ProcW U s h tab P) : ProcW U s' h' tab' P := fun n ns cs a b =>
  ⟨fun c d => g.late ((y n ns cs a b).1 c d), fun c => let ⟨dk, d, e⟩ := (y n ns cs a b).2.1 c; ⟨dk, g.disk _ _ d, e⟩,
   (y n ns cs a b).2.2⟩
theorem storeW {n d} (y : StoreW U s h tab n d) : StoreW U s' h' tab' n d :=
  let ⟨r, a, b⟩ := y
  ⟨r, g.run a, fun c => let ⟨cs, e, b1, b2, b3, b4, b5, i, b6⟩ := b c; ⟨cs, e, b1, b2, g.late b3, g.all b4, b5, i, g.held b6⟩⟩
theorem markW {p} (y : MarkW U s p) : MarkW U s' p :=
  let ⟨dk, a, b⟩ := y
  ⟨dk, g.disk _ _ a, fun i hi => let ⟨dk', c, d⟩ := b i hi; ⟨dk', g.disk _ _ c, d⟩⟩
theorem fixW {n r d} (y : FixW U s n r d) : FixW U s' n r d := by
  obtain ⟨r₀, a, b, i, hi, P, cs, c, e, l, z⟩ := y
  obtain ⟨P', c', pr⟩ := g.atRun c
  obtain ⟨cs', e', p'⟩ := pr.cs _ e
  exact ⟨r₀, g.run a, b, i, hi, P', cs', c', e', Nat.le_trans l p'.length_le, by rw [PA.getD_prefix p' (by omega)]; exact z⟩
end G

theorem WI.step (W : WI U s h tab fr) (g : G s h tab s' h' tab')
    (tags : ∀ x ∈ s'.tags, x ∈ s.tags ∨ TagW s' x)
    (procs : ∀ (t : Nat) P, s'.procs[t]? = some P → s.procs[t]? = some P ∨ ProcW U s' h' tab' P)
    (store : ∀ n i p k d, h'.Stored n i p k d → h.Stored n i p k d ∨ StoreW U s' h' tab' n d)
    (mark : ∀ p, s'.mark p = true → s.mark p = true ∨ MarkW U s' p)
    (fix : ∀ n r d, fr' n = some (r, d) → fr n = some (r, d) ∨ FixW U s' n r d) : WI U s' h' tab' fr' :=
  ⟨fun x a => (tags x a).elim (fun b => g.tagW (W.tags x b)) id,
   fun t P a => (procs t P a).elim (fun b => g.procW (W.procs t P b)) id,
   fun n i p k d a => (store n i p k d a).elim (fun b => g.storeW (W.store n i p k d b)) id,
   fun p a => (mark p a).elim (fun b => g.markW (W.mark p b)) id,
   fun n r d a => (fix n r d a).elim (fun b => g.fixW (W.fix n r d b)) id⟩

theorem G.refl (hm : ∀ x ∈ h, x ∈ h') (ht : ∀ c V, look tab c = some V → look tab' c = some V) : G s h tab s h' tab' :=
  ⟨hm, ht, List.prefix_refl _, fun _ _ x => x, fun _ P x => ⟨P, x, Le.refl P⟩⟩
theorem stored_cons {q a n i p k d} (x : VH.Stored ((q, a) :: h) n i p k d) : q = .store n i p k d ∨ h.Stored n i p k d := by
  obtain ⟨b, x⟩ := x
  rcases List.mem_cons.1 x with e | e
  · cases e; exact .inl rfl
  · exact .inr ⟨b, e⟩
theorem WI.call (W : WI U s h tab fr) {q a} (hq : ∀ n i p k d, q ≠ .store n i p k d) : WI U s ((q, a) :: h) tab fr :=
  W.step (G.refl (fun _ x => List.mem_cons_of_mem _ x) fun _ _ x => x) (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ _ _ _ _ x => .inl ((stored_cons x).resolve_left (hq _ _ _ _ _))) (fun _ x => .inl x) (fun _ _ _ x => .inl x)

macro "nostoreL" : term => `(by intro _ _ _ _ _ e; cases e)

def Runs (s s' : World) (P' : Proc) : Prop := s'.runs = s.runs ∨ ∃ r ns, s'.runs = s.runs ++ [r] ∧ P'.run = some (s.runs.length, ns)
theorem WI.put (W : WI U s h tab fr) {t : Nat} {P P' : Proc} (hP : s.procs[t]? = some P)
    (procs : s'.procs = s.procs.set t P') (le : Le P P') (runs : Runs s s' P') (disk : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (hm : ∀ x ∈ h, x ∈ h')
    (new : G s h tab s' h' tab → s'.procs[t]? = some P' → ProcW U s' h' tab P' ∧ (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagW s' x) ∧
      (∀ n i p k d, h'.Stored n i p k d → h.Stored n i p k d ∨ StoreW U s' h' tab n d) ∧
      (∀ p, s'.mark p = true → s.mark p = true ∨ MarkW U s' p) ∧
      ∀ n r d, fr' n = some (r, d) → fr n = some (r, d) ∨ FixW U s' n r d) : WI U s' h' tab fr' := by
  have lt : t < s.procs.length := (List.getElem?_eq_some_iff.1 hP).1
  have at' : s'.procs[t]? = some P' := by rw [procs, List.getElem?_set_self lt]
  have g : G s h tab s' h' tab := ⟨hm, fun _ _ x => x, runs.elim (fun e => e ▸ List.prefix_refl _)
      fun ⟨_, _, e, _⟩ => e ▸ List.prefix_append _ _, disk, fun u Q x => by
    by_cases e : u = t
    · subst e; rw [hP] at x; cases x; exact ⟨P', at', le⟩
    · exact ⟨Q, by rw [procs, List.getElem?_set_ne (Ne.symm e)]; exact x, Le.refl Q⟩⟩
  obtain ⟨a, b, c, d, e⟩ := new g at'
  refine W.step g b (fun u Q x => ?_) c d e
  rw [procs] at x
  rcases PA.set_cases x with ⟨_, y⟩ | ⟨_, y⟩
  · exact .inr (y ▸ a)
  · exact .inl y

theorem tagW_other {x : PTag} (a : x.nm ≠ .omega) (b : x.nm ≠ .stored) : TagW s x := ⟨fun e => absurd e a, fun e => absurd e b⟩
theorem tags_other {a : At} {nm x} {l : List PTag} (h1 : nm ≠ .omega) (h2 : nm ≠ .stored) :
    ∀ y ∈ a.mkTags nm x ++ l, y ∈ l ∨ TagW s y := fun _ hy =>
  (List.mem_append.1 hy).elim (fun z => let ⟨_, e⟩ := PA.mem_mkTags z; .inr (e ▸ tagW_other h1 h2)) .inl

theorem WI.light (W : WI U s h tab fr) {t : Nat} {P P' : Proc} (hP : s.procs[t]? = some P)
    (procs : s'.procs = s.procs.set t P') (le : Le P P') (runs : Runs s s' P') (disk : s'.disk = s.disk) (mark : s'.mark = s.mark)
    (tags : ∀ x ∈ s'.tags, x ∈ s.tags ∨ TagW s' x)
    (c : (P'.run = P.run ∧ P'.cs = P.cs) ∨ P'.cs = none ∨ P.hd.kind = .batch ∨
      (P.hd.kind = .keygen ∧ ∀ cs, P'.cs = some cs → cs.length < 24)) : WI U s' h tab fr := by
  refine W.put hP procs le runs (fun _ _ x => disk ▸ x) (fun _ x => x) fun g _ =>
    ⟨fun n ns cs a b => ?_, tags, fun _ _ _ _ _ x => .inl x, fun _ x => .inl (mark ▸ x), fun _ _ _ x => .inl x⟩
  rw [le.hd, le.name, le.p, le.i]
  rcases c with ⟨c1, c2⟩ | c | c | ⟨c1, c2⟩
  · exact g.procW (W.procs t P hP) n ns cs (c1 ▸ a) (c2 ▸ b)
  · rw [c] at b; cases b
  · rw [c]; exact ⟨nofun, fun y => y.elim (fun z => nomatch z.1) nofun, nofun⟩
  · have := c2 cs b
    rw [c1]; exact ⟨fun _ y => by omega, fun y => y.elim (fun z => by omega) nofun, nofun⟩

theorem WI.side (W : WI U s h tab fr) (l : List Proc) (procs : s'.procs = s.procs ++ l) (hl : ∀ P ∈ l, P.cs = none)
    (runs : s.runs <+: s'.runs) (disk : s'.disk = s.disk) (mark : s'.mark = s.mark) (tags : s'.tags = s.tags) : WI U s' h tab fr := by
  refine W.step ⟨fun _ x => x, fun _ _ x => x, runs, fun _ _ x => disk ▸ x, fun t P x => ⟨P, ?_, Le.refl P⟩⟩
    (fun _ x => .inl (tags ▸ x)) (fun t P x => ?_) (fun _ _ _ _ _ x => .inl x) (fun _ x => .inl (mark ▸ x)) (fun _ _ _ x => .inl x)
  · rw [procs]; exact PA.prefix_get (List.prefix_append _ _) x
  · rw [procs] at x
    by_cases c : t < s.procs.length
    · rw [List.getElem?_append_left c] at x; exact .inl x
    · rw [List.getElem?_append_right (by omega)] at x
      exact .inr fun _ _ _ _ b => by rw [hl P (List.mem_of_getElem? x)] at b; cases b

theorem wi_init : WI U {} [] [] fun _ => none :=
  ⟨fun _ x => (nomatch x), fun _ _ x => (nomatch x), fun _ _ _ _ _ ⟨_, x⟩ => (nomatch x), fun _ x => (nomatch x), fun _ _ _ x => (nomatch x)⟩

theorem sum_of_late {E cap} (I : PA.Inv U E s h cap) {n r cs} (L : Late U s h tab n r cs) (hl : 24 ≤ cs.length) {j P c}
    (hj : j ∈ (U.par r.hd).hon (U.par r.hd).S) (a : AtRun s n j P) (b : P.cs = some c) : c.getD 22 .nil = cs.getD 22 .nil := by
  obtain ⟨P', c', a', b', p⟩ := L.1 j hj
  obtain ⟨t, ns, x, y, z⟩ := a
  have := I.1.atRun_unique x y (z ▸ a')
  subst this
  rw [b] at b'; cases b'
  rw [PA.getD_prefix p (by rw [List.length_take]; omega), PA.getD_prefix (List.take_prefix 23 cs) (by rw [List.length_take]; omega)]

structure PubL (U : Setup) (s : World) (h : VH) (fr : FR) : Prop where
  fix : ∀ n r d, fr n = some (r, d) → Fixed s n ∧ ∀ i p k d', h.Stored n i p k d' → d' = d
  tie : ∀ n r i p k d, s.runs[n]? = some r → r.hd.kind = .keygen → h.Stored n i p k d →
    ∃ (e e' : Id → Vec) (P : Proc) (ns : Id → Nat) (cs : List Common), P ∈ s.procs ∧ P.run = some (n, ns) ∧ P.hd = r.hd ∧
      P.cs = some cs ∧ 24 ≤ cs.length ∧ h.All (U.par r.hd) n .seed e ∧ ShortP (U.par r.hd) e 0 12 (sdAt U P cs) ∧
      h.All (U.par r.hd) n (.tee (tieC cs)) e' ∧ Rows (U.par r.hd) e' (tieC cs) d
  mark : ∀ p, s.mark p = true → MarkW U s p
theorem WI.pub {E cap} (I : PA.Inv U E s h cap) (W : WI U s h tab fr) : PubL U s h fr := by
  have st : ∀ {n r i p k d}, s.runs[n]? = some r → r.hd.kind = .keygen → h.Stored n i p k d → ∃ cs e, 24 ≤ cs.length ∧
      d = (cs.getD 22 .nil).sum ∧ Late U s h tab n r cs ∧ h.All (U.par r.hd) n (.tee (tieC cs)) e ∧
      Rows (U.par r.hd) e (tieC cs) d ∧ ∃ i P cs', AtRun s n i P ∧ P.cs = some cs' ∧ cs.take 24 <+: cs' := fun a b c => by
    obtain ⟨r', a', f⟩ := W.store _ _ _ _ _ c
    cases a.symm.trans a'
    exact f b
  have hd : ∀ {n t : Nat} {r : Rid} {P : Proc} {ns}, s.runs[n]? = some r → s.procs[t]? = some P → P.run = some (n, ns) → P.hd = r.hd := fun a b c => by
    cases Option.some.inj (((I.1.procs _ _ b).run _ _ c).1.symm.trans a); rfl
  refine ⟨fun n r d x => ?_, fun n r i p k d a b c => ?_, W.mark⟩
  · obtain ⟨r₀, a, b, i, hi, P, c, y, z, l, e⟩ := W.fix n r d x
    refine ⟨let ⟨_, ns, y1, y2, _⟩ := y; ⟨P, List.mem_of_getElem? y1, ns, c, y2, hd a y1 y2 ▸ b, z, l⟩, fun i' p k d' w => ?_⟩
    obtain ⟨cs, _, l, e', L, _⟩ := st a b w
    rw [e', ← e, sum_of_late I L l hi y z]
  · obtain ⟨cs, e', l, _, ⟨_, e, a1, a2⟩, a5, a6, j, P, cs', ⟨t, ns, y1, y2, _⟩, z, pf⟩ := st a b c
    have lt : (cs.take 24).length = 24 := by rw [List.length_take]; omega
    have eq : cs'.getD 23 .nil = cs.getD 23 .nil := by
      rw [PA.getD_prefix pf (by omega), PA.getD_prefix (List.take_prefix 24 cs) (by omega)]
    have et : tieC cs' = tieC cs := by unfold tieC; rw [eq]
    refine ⟨e, e', P, ns, cs', List.mem_of_getElem? y1, y2, hd a y1 y2, z, lt ▸ pf.length_le, a1, ?_, et ▸ a5, et ▸ a6⟩
    unfold sdAt; rw [eq, hd a y1 y2]; exact a2

end E2E.SKC.W
