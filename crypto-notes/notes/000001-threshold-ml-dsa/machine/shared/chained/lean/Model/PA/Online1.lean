import Model.PA.Mono
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)
attribute [local irreducible] Par.cand readLong valV syms

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h h' : VH} {t n u : Nat} {P : Proc} {ns : Id → Nat}
  {cs : List Common} {k : Key} {φ ψ : Phase}

structure Ctx (U : Setup) (E : Env) (cap : Caps) (s : World) (h : VH) (t n : Nat) (P : Proc) (ns : Id → Nat)
    (cs : List Common) (k : Key) (u : Nat) (φ : Phase) : Prop where
  inv : Inv U E s h cap
  hP : s.procs[t]? = some P
  hr : P.run = some (n, ns)
  hc : P.cs = some cs
  hk : P.key = some k
  hφ : P.phases[u]? = some φ

abbrev setPh (s : World) (t : Nat) (P : Proc) (u : Nat) (ψ : Phase) (tags : List PTag) : World :=
  s.put t { P with phases := P.phases.set u ψ } tags

namespace Ctx
variable (c : Ctx U E cap s h t n P ns cs k u φ)
include c

theorem later (I : Inv U E s h' cap) : Ctx U E cap s h' t n P ns cs k u φ := ⟨I, c.hP, c.hr, c.hc, c.hk, c.hφ⟩
theorem proc : ProcFact U E s h t P := c.inv.1.procs t P c.hP
theorem run : s.runs[n]? = some ⟨P.hd, P.name, ns⟩ := (c.proc.run n ns c.hr).1
theorem post : PostFact U E s h n ⟨P.hd, P.name, ns⟩ P cs := (c.proc.run n ns c.hr).2.2.2 cs c.hc
theorem mem : φ ∈ P.phases := List.mem_of_getElem? c.hφ
theorem kind : P.hd.kind = .batch := (c.post.ph φ c.mem).1
theorem len : cs.length = (U.par P.hd).k + 9 := (c.post.ph φ c.mem).2.1
theorem ph : PhaseFact U E s h n ⟨P.hd, P.name, ns⟩ P.i cs φ := (c.post.ph φ c.mem).2.2.1
theorem kh : P.hd.kh = some k := c.proc.st.key ▸ c.hk
theorem key_eq {k' : Key} (e : P.hd.kh = some k') : k' = k := Option.some.inj (e.symm.trans c.kh)
theorem ok : (U.par P.hd).Ok := par_ok c.proc.st.head
theorem at_eq (th : Th) : P.at U n th = ⟨n, P.i, (U.par P.hd).S, (U.par P.hd).f, (U.par P.hd).C, P.link, th⟩ := by
  unfold Proc.at; simp only [c.kind, reduceCtorEq, if_false]
theorem inS : P.i ∈ (U.par P.hd).S :=
  let ⟨_, _, _, _, d⟩ := c.post.pass
  keeps_S c.ok (by rw [show (U.par P.hd).kind = .batch from c.kind]; decide) c.proc.st.place.1 d
theorem hon : P.i ∈ (U.par P.hd).hon (U.par P.hd).S := mem_hon.2 ⟨c.inS, c.proc.st.place.2.1⟩
theorem tag {nm j th x} (m : (⟨n, nm, j, P.i, th, x⟩ : PTag) ∈ s.tags) : EntFact U E s h n ⟨P.hd, P.name, ns⟩ j P.i th x nm := by
  obtain ⟨r, hr, f⟩ := c.inv.1.tags _ m
  cases Option.some.inj (hr.symm.trans c.run); exact f
theorem parent : ∃ m d, h.Parent n m k d := by
  obtain ⟨m, k', d, a, b⟩ := c.inv.1.parent_of c.hP c.hr (by rw [c.kind]; exact fun e => nomatch e) c.inS
  exact ⟨m, d, c.key_eq b ▸ a⟩
theorem legal {w : What} (H : ∀ c0, c0 <+: cs → 16 ≤ c0.length → LegalForm E h (U.par P.hd) n P.i c0 w) :
    Legal E h cap (.form n P.i w) := by
  obtain ⟨c0, a, b, d, d'⟩ := c.post.pass
  have := k_batch (R := U.par P.hd) c.kind
  rw [stop_batch (R := U.par P.hd) c.kind d'] at d
  exact ⟨c.inv.general.1, c.inv.general.2.1, c.inv.general.2.2, _, c0, c.inv.1.par c.run, a, H c0 b (by omega)⟩
theorem other {P' : Proc} {φ' : Phase} (a : AtRun s n P.i P') (m : φ' ∈ P'.phases) : φ' = φ ∨ ∀ x ∈ φ.I, x ∉ φ'.I := by
  cases c.inv.1.atRun_unique c.hP c.hr a
  obtain ⟨u', hu⟩ := List.getElem?_of_mem m
  by_cases e : u = u'
  · subst e; exact Or.inl (Option.some.inj (hu.symm.trans c.hφ))
  · exact Or.inr (c.post.apart u u' φ φ' c.hφ hu e)
theorem memSet : ψ ∈ P.phases.set u ψ := List.mem_set (List.getElem?_eq_some_iff.1 c.hφ).1 ψ

theorem set {tags : List PTag} (hI : ψ.I = φ.I) (hM : ψ.M = φ.M) (hl : φ.cs.length ≤ ψ.cs.length) (e : Ext h h')
    (pars : h'.pars = h.pars) (cnt : Cnt s h' cap)
    (new : Grow s h (setPh s t P u ψ tags) h' →
      PhaseFact U E (setPh s t P u ψ tags) h' n ⟨P.hd, P.name, ns⟩ P.i cs ψ ∧
      (∀ x ∈ tags, TagFact U E (setPh s t P u ψ tags) h' x) ∧ (∀ x ∈ h', x ∈ h ∨ CallFact U E (setPh s t P u ψ tags) h' x) ∧
      ∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) :
    Inv U E (setPh s t P u ψ tags) h' cap := by
  have hu := (List.getElem?_eq_some_iff.1 c.hφ).1
  have look : ∀ (a : Nat) χ, (P.phases.set u ψ)[a]? = some χ → ∃ χ', P.phases[a]? = some χ' ∧ χ.I = χ'.I := fun a χ e => by
    by_cases q : u = a
    · subst q; rw [List.getElem?_set_self hu] at e; cases e; exact ⟨φ, c.hφ, hI⟩
    · rw [List.getElem?_set_ne q] at e; exact ⟨χ, e, rfl⟩
  refine ⟨c.inv.1.put (P' := { P with phases := P.phases.set u ψ }) c.hP
    ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun x y => ⟨x, y, List.prefix_refl _, fun _ => rfl⟩, fun χ m => ?_⟩ e rfl rfl pars
    (fun _ x => x) (fun _ _ x => x) fun g => ?_, cnt.same rfl rfl rfl⟩
  · obtain ⟨a, ha⟩ := List.getElem?_of_mem m
    by_cases q : u = a
    · subst q; cases Option.some.inj (ha.symm.trans c.hφ); exact ⟨ψ, c.memSet, hI, hM, hl⟩
    · exact ⟨χ, List.mem_of_getElem? ((List.getElem?_set_ne q).trans ha), rfl, rfl, Nat.le_refl _⟩
  · obtain ⟨n1, n2, n3, n4⟩ := new g
    have f := g.procFact c.proc
    refine ⟨⟨⟨f.st.head, f.st.lt, f.st.hon, f.st.key, f.st.role⟩, f.idle, fun x => ?_, fun m ms x => ?_⟩, fun x m => ?_, n3, n4,
      fun x m => Or.inl m, fun _ _ m => Or.inl m⟩
    · exact nomatch c.hc.symm.trans x
    · obtain ⟨a1, a2, a3, a4⟩ := f.run m ms x
      refine ⟨a1, a2, a3, fun cs' y => ?_⟩
      cases Option.some.inj (c.hr.symm.trans x); cases Option.some.inj (c.hc.symm.trans y)
      have p := a4 cs c.hc
      refine ⟨p.pass, p.k23, p.k24, p.tie, p.k25, p.b16, p.b17, p.b18, fun χ m => ?_, fun a a' χ χ' e1 e2 ne => ?_⟩
      · rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact p.ph χ m
        · exact ⟨c.kind, c.len, n1, hI ▸ (p.ph φ c.mem).2.2.2⟩
      · obtain ⟨b, b1, b2⟩ := look a χ e1
        obtain ⟨b', b3, b4⟩ := look a' χ' e2
        rw [b2, b4]; exact p.apart a a' b b' b1 b3 ne
    · exact (List.mem_append.1 m).symm.imp id (n2 x)

theorem set0 {tags : List PTag} (hI : ψ.I = φ.I) (hM : ψ.M = φ.M) (hl : φ.cs.length ≤ ψ.cs.length)
    (new : Grow s h (setPh s t P u ψ tags) h → PhaseFact U E (setPh s t P u ψ tags) h n ⟨P.hd, P.name, ns⟩ P.i cs ψ ∧
      ∀ x ∈ tags, TagFact U E (setPh s t P u ψ tags) h x) : Inv U E (setPh s t P u ψ tags) h cap :=
  c.set hI hM hl (Ext.refl h) rfl c.inv.2 fun g => ⟨(new g).1, (new g).2, fun _ m => Or.inl m, fun _ _ _ _ _ m => Or.inl m⟩

theorem set1 {tags : List PTag} {w v} (hI : ψ.I = φ.I) (hM : ψ.M = φ.M) (hl : φ.cs.length ≤ ψ.cs.length) (hv : LenOk w v)
    (hs : SaneStep h (.form n P.i w) (.vec v)) (first : spread w → ∀ v', ¬ h.Formed n P.i w v')
    (new : Grow s h (setPh s t P u ψ tags) ((.form n P.i w, .vec v) :: h) →
      PhaseFact U E (setPh s t P u ψ tags) ((.form n P.i w, .vec v) :: h) n ⟨P.hd, P.name, ns⟩ P.i cs ψ ∧
      (∀ x ∈ tags, TagFact U E (setPh s t P u ψ tags) ((.form n P.i w, .vec v) :: h) x) ∧
      FormFact U (setPh s t P u ψ tags) n P.i w) :
    Inv U E (setPh s t P u ψ tags) ((.form n P.i w, .vec v) :: h) cap :=
  c.set hI hM hl (ext_cons hs) (pars_other fun _ e => nomatch e)
    (c.inv.2.other c.inv.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => nomatch e) rfl rfl rfl) fun g =>
    ⟨(new g).1, (new g).2.1, fun x m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact Or.inr ⟨hv, (new g).2.2⟩
      · exact Or.inl m,
     fun n' i' w' v' sp m => by
      rcases List.mem_cons.1 m with e | m
      · cases e
        refine Or.inr fun v'' m' => ?_
        rcases List.mem_cons.1 m' with e | m'
        · cases e; rfl
        · exact absurd m' (first sp v'')
      · exact Or.inl m⟩

omit c in
theorem over_fact {r i} (f : PhaseFact U E s h n r i cs φ) : PhaseFact U E s h n r i cs { φ with over := true } :=
  ⟨f.begun, f.shape, f.live, f.mu, f.le, f.s1, f.s2, f.s3⟩
theorem over : Inv U E (setPh s t P u { φ with over := true } []) h cap :=
  c.set0 rfl rfl (Nat.le_refl _) fun g => ⟨over_fact (g.phaseFact c.ph), fun _ m => nomatch m⟩
theorem tags {s' : World} {nm th x} (g : Grow s h s' h') (f : ∀ j, EntFact U E s' h' n ⟨P.hd, P.name, ns⟩ P.i j th (x j) nm) :
    ∀ y ∈ At.mkTags ⟨n, P.i, (U.par P.hd).S, (U.par P.hd).f, (U.par P.hd).C, P.link, th⟩ nm x, TagFact U E s' h' y := fun y m => by
  obtain ⟨j, rfl⟩ := mem_mkTags m
  exact ⟨_, g.run c.run, f j⟩
theorem phase_lt : phNo φ.I < (U.par P.hd).nph cs := (c.ph.live _ (last_mem c.ph.shape)).2 c.ph.shape.2.2.2.1
/-- Nonce items are reclaimed after a true key. -/
theorem returned {j x} (f : h.Formed n P.i (.key φ.I j x) ⟨[1], []⟩) :
    Inv U E (s.put t { P with unused := returns (P.phases.flatMap (·.I)) P.unused φ.I j }) h cap := by
  refine ⟨c.inv.1.put (P' := { P with unused := returns (P.phases.flatMap (·.I)) P.unused φ.I j }) c.hP
    ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun x y => ⟨x, y, List.prefix_refl _, fun _ => rfl⟩, fun χ m => ⟨χ, m, rfl, rfl, Nat.le_refl _⟩⟩
    (Ext.refl h) rfl rfl rfl (fun _ x => x) (fun _ _ x => x) fun g => ?_, c.inv.2.same rfl rfl rfl⟩
  have F := g.procFact c.proc
  refine ⟨⟨⟨F.st.head, F.st.lt, F.st.hon, F.st.key, F.st.role⟩, F.idle, F.nophase, fun m ms y => ?_⟩, fun _ m => Or.inl m,
    fun _ m => Or.inl m, fun _ _ _ _ _ m => Or.inl m, fun _ m => Or.inl m, fun _ _ m => Or.inl m⟩
  obtain ⟨a1, a2, a3, a4⟩ := F.run m ms y
  refine ⟨a1, a2, a3, fun cs' z => ?_⟩
  cases Option.some.inj (c.hr.symm.trans y); cases Option.some.inj (c.hc.symm.trans z)
  have p := a4 cs c.hc
  refine ⟨p.pass, p.k23, p.k24, p.tie, p.k25, p.b16, p.b17, fun a b => ⟨(p.b18 a b).1, (p.b18 a b).2.1, fun d m => ?_⟩,
    fun χ m => ⟨(p.ph χ m).1, (p.ph χ m).2.1, (p.ph χ m).2.2.1, fun a ha z => ?_⟩, p.apart⟩
  · rcases List.mem_append.1 m with m | m
    · exact (p.b18 a b).2.2 d m
    · have mb := (List.mem_filter.1 m).1
      obtain ⟨lt, a0, m0, rfl⟩ := mem_back mb
      have : a0 % 32 < (U.par P.hd).K := ((c.ph.live a0 (List.dropLast_subset _ m0)).1 (by omega)).1
      show CodeOk h (U.par P.hd) n cs (a0 + 32)
      exact ⟨fun _ => ⟨by omega, fun _ => ⟨_, _, _, _, f, mb⟩⟩, fun _ => by omega⟩
  · rcases List.mem_append.1 z with z | z
    · exact (p.ph χ m).2.2.2 a ha z
    · exact (_root_.of_decide_eq_true (List.mem_filter.1 z).2).1 (List.mem_flatMap.2 ⟨χ, m, ha⟩)
end Ctx

end E2E.PA
