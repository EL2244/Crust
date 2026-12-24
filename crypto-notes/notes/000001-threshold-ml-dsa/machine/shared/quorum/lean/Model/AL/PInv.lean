import Model.PA.Main
/-! The invariant of PA, where dead processes may be those of corrupt parties. -/
namespace E2E.AL.P
open Lean.Grind MM Fields Classical Skel E2E.PA

structure Static (U : Setup) (s : World) (P : Proc) : Prop where
  head : HeadOk U P.hd
  lt : P.p.2.val < (U.com P.p.1).N
  hon : P.dead = false → (U.com P.p.1).cor P.p.2 = false
  key : P.key = P.hd.kh
  role : (P.hd.kind = .keygen ∧ P.p.1 = P.hd.desc ∧ P.i = oldId P.p.2) ∨
    (P.hd.kind ≠ .keygen ∧ Loads s P.p P.hd P.name ∧ P.i = oldId P.p.2) ∨
    (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc ∧ P.i = newId P.p.2)
section
variable (U : Setup) (E : Env) (s : World) (h : VH)
structure ProcFact (t : Nat) (P : Proc) : Prop where
  st : Static U s P
  idle : P.run = none → P.cs = none
  run : ∀ n ns, P.run = some (n, ns) → s.runs[n]? = some ⟨P.hd, P.name, ns⟩ ∧ Solo s n P.i t ∧ h.Joined n P.i (srcOf U P) ∧
    ∀ cs, P.cs = some cs → PostFact U E s h n ⟨P.hd, P.name, ns⟩ P cs
/-- All holders that are not corrupted have common parts with c. -/
def Agree (n : Nat) (c : List Common → Prop) : Prop := ∃ r, s.runs[n]? = some r ∧ ∀ k ∈ (U.par r.hd).hon (U.par r.hd).S,
  ∃ P cs, AtRun s n k P ∧ P.cs = some cs ∧ c cs
def FormFact (n : Nat) (i : Id) : What → Prop
  | .load .. => ∃ P cs, AtRun s n i P ∧ P.cs = some cs
  | .tz ρ d => (∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ 24 ≤ cs.length ∧ ρ = rhoC (U.par P.hd) cs ∧ d = (cs.getD 22 .nil).sum) ∧
      Agree U s n fun cs => 23 ≤ cs.length ∧ d = (cs.getD 22 .nil).sum
  | .tee V => Agree U s n fun cs => 24 ≤ cs.length ∧ V = tieC cs
  | .psi I M => ∃ r v, s.runs[n]? = some r ∧ r.hd.kind = .batch ∧ s.Said n i (.psi I M) v
  | _ => True
def CallFact : VQ × VA → Prop
  | (.join n i _ _ src, _) => ∃ P, AtRun s n i P ∧ src = srcOf U P
  | (.form n i w, .vec v) => LenOk w v ∧ FormFact U s n i w
  | (.store m j p k d, _) => DiskFact U E s h m j p k d
  | (.reply n _ _, _) => n < s.runs.length
  | (.forge .., _) => False
  | (.guess .., _) => False
  | _ => True
structure Core : Prop where
  pars : h.pars = s.runs.map fun r => U.par r.hd
  nodup : s.runs.Nodup
  heads : ∀ r ∈ s.runs, HeadOk U r.hd
  procs : ∀ (t : Nat) P, s.procs[t]? = some P → ProcFact U E s h t P
  tags : ∀ t ∈ s.tags, TagFact U E s h t
  calls : ∀ x ∈ h, CallFact U E s h x
  once : ∀ n i w v v', spread w → h.Formed n i w v → h.Formed n i w v' → v = v'
  log : ∀ e ∈ s.log, LogFact s h e
  disk : ∀ p dk, s.disk p = some dk → ∃ m j d, h.Stored m j p dk.key d
  said : ∀ n i w v, s.Said n i w v → h.Formed n i w v
def Inv (cap : Caps) : Prop := Core U E s h ∧ Cnt s h cap
end

variable {U : Setup} {E : Env} {s s' : World} {h h' : VH}
theorem Static.cor {P : Proc} (H : Static U s P) : (U.par P.hd).C P.i = (U.com P.p.1).cor P.p.2 := by
  have l := decide_eq_true H.lt
  rcases H.role with ⟨_, e, ei⟩ | ⟨_, ⟨e, _⟩, ei⟩ | ⟨_, e, ei⟩
  · rw [ei, par_C_old, ← e, Cmt.bad, l, Bool.true_and]
  · rw [ei, par_C_old, ← e, Cmt.bad, l, Bool.true_and]
  · rw [ei, par_C_new, ← e, Cmt.bad, l, Bool.true_and]
theorem Static.place {P : Proc} (H : Static U s P) :
    P.i ∈ (U.par P.hd).places ∧ (P.dead = false → (U.par P.hd).C P.i = false) ∧ (P.i ∈ (U.par P.hd).S → P.i.val < 128) ∧
      (¬ (U.par P.hd).pk → P.i.val < 128 → P.i ∈ (U.par P.hd).S) := by
  have old : P.p.1 = P.hd.desc → P.p.2 ∈ P.hd.S → P.i = oldId P.p.2 →
      P.i ∈ (U.par P.hd).places ∧ (P.dead = false → (U.par P.hd).C P.i = false) ∧ (P.i ∈ (U.par P.hd).S → P.i.val < 128) ∧
      (¬ (U.par P.hd).pk → P.i.val < 128 → P.i ∈ (U.par P.hd).S) := fun e m ei => by
    have hS : ¬ (U.par P.hd).pk → P.i ∈ (U.par P.hd).S := fun np => ei ▸ List.mem_map.2 ⟨_, W_plain np ▸ m, rfl⟩
    refine ⟨?_, ?_, fun _ => ei ▸ P.p.2.isLt, fun np _ => hS np⟩
    · by_cases kr : P.hd.kind = .reshare
      · exact List.mem_append_left _ (hS (not_pk (by rw [show (U.par P.hd).kind = .reshare from kr]; decide)))
      · rw [places_old U kr, ei]; exact List.mem_map.2 ⟨_, m, rfl⟩
    · exact fun d => H.cor.trans (H.hon d)
  rcases H.role with ⟨hk, e, ei⟩ | ⟨_, hl, ei⟩ | ⟨hk, e, ei⟩
  · exact old e (by rw [H.head.2.2.2.1 hk, mem_parties, ← e]; exact H.lt) ei
  · exact old hl.1 hl.2.1 ei
  · have eN : (U.par P.hd).N = (U.com P.hd.newDesc).parties.map newId := if_pos hk
    have hi : ¬ P.i.val < 128 := by rw [ei]; simp [newId]
    refine ⟨List.mem_append_right _ ?_, ?_, fun hS => absurd ((par_ok H.head).S_old _ hS) hi, fun _ h => absurd h hi⟩
    · rw [eN, ei]; exact List.mem_map.2 ⟨_, mem_parties.2 (e ▸ H.lt), rfl⟩
    · exact fun d => H.cor.trans (H.hon d)
theorem gStatic (g : Grow s h s' h') {P} (y : Static U s P) : Static U s' P :=
  ⟨y.head, y.lt, y.hon, y.key, y.role.imp_right fun z => z.imp_left fun ⟨a, ⟨b, c, d, f, k⟩, l⟩ =>
    ⟨a, ⟨b, c, d, g.disk _ _ f, k⟩, l⟩⟩
theorem gProc (g : Grow s h s' h') {t P} (y : ProcFact U E s h t P) : ProcFact U E s' h' t P :=
  ⟨gStatic g y.st, y.idle, fun n ns a => let ⟨b, c, d, f⟩ := y.run n ns a
    ⟨g.run b, g.solo c, g.ext.joined d, fun cs k => g.postFact (f cs k)⟩⟩
theorem gAgree (g : Grow s h s' h') {n} {c : List Common → Prop} (m : ∀ a b, a <+: b → c a → c b) (y : Agree U s n c) : Agree U s' n c := by
  obtain ⟨r, hr, y⟩ := y
  refine ⟨r, g.run hr, fun k hk => ?_⟩
  obtain ⟨P, cs, a, b, d⟩ := y k hk
  obtain ⟨P', a', le⟩ := g.atRun a
  obtain ⟨c', e', p'⟩ := le.cs cs b
  exact ⟨P', c', a', e', m _ _ p' d⟩
theorem d_mono {d : Vec} (a b : List Common) (p : a <+: b) (x : 23 ≤ a.length ∧ d = (a.getD 22 .nil).sum) :
    23 ≤ b.length ∧ d = (b.getD 22 .nil).sum := ⟨Nat.le_trans x.1 p.length_le, by rw [x.2, getD_prefix p (by omega)]⟩
theorem v_mono {V} (a b : List Common) (p : a <+: b) (x : 24 ≤ a.length ∧ V = tieC a) : 24 ≤ b.length ∧ V = tieC b :=
  ⟨Nat.le_trans x.1 p.length_le, by rw [x.2, tieC, tieC, getD_prefix p (by omega)]⟩
theorem gForm (g : Grow s h s' h') {n i w} (y : FormFact U s n i w) : FormFact U s' n i w := by
  cases w with
  | load ρ K => exact g.formFact (U := U) (w := .load ρ K) y
  | tz ρ d0 => exact ⟨g.formFact (w := .tz ρ d0) y.1, gAgree g d_mono y.2⟩
  | tee V => exact gAgree g v_mono y
  | psi I M => exact g.formFact (U := U) (w := .psi I M) y
  | _ => trivial
theorem gCall (g : Grow s h s' h') {x} (y : CallFact U E s h x) : CallFact U E s' h' x := by
  obtain ⟨q, a⟩ := x
  cases q with
  | form n i w =>
    cases a with
    | vec v => exact ⟨y.1, gForm g y.2⟩
    | _ => trivial
  | join n i l k src => exact g.callFact (E := E) (x := (.join n i l k src, a)) y
  | store m j p k d => exact g.diskFact (show DiskFact U E s h m j p k d from y)
  | reply n i x => exact Nat.lt_of_lt_of_le (show n < s.runs.length from y) g.runs.length_le
  | forge => exact y
  | guess => exact y
  | _ => trivial

end E2E.AL.P
