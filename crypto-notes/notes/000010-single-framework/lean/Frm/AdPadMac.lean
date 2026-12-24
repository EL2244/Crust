import Frm.AdPad
import Frm.AdDef
import Frm.AdMvEx
namespace Frm.Ad.Pad
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Mv (Acc AllN)
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The requests that F_open admits. -/
abbrev Rq (L : Type) (B : BoxPar Pt X O) := {r : Req Pt L X O // B.Q r.W ∧ B.adm r.G r.fn}
noncomputable def adm (B : BoxPar Pt X O) (l : List (Pt × Req Pt L X O)) : List (Pt × Rq L B) :=
  l.filterMap fun x => if h : B.Q x.2.W ∧ B.adm x.2.G x.2.fn then some (x.1, ⟨x.2, h⟩) else none
/-- The records below m, and 0 above. -/
def ext (K : Type) [CommRing K] [Mod K X] {m : Nat} (v : Fin m → X) : Nat → X := fun g => if h : g < m then v ⟨g, h⟩ else 0
/-- For each record its value (none) and its MAC toward each receiver (some j). -/
abbrev Vals (m : Nat) (Pt X : Type) := Fin m → Option Pt → X

/-- Deliver a value and a MAC, read the key and the values β of a corrupted party, read what it has accepted, call the source. -/
inductive MA (Pt L X O A : Type) | dlv (j : Pt) (r : Req Pt L X O) (y t : O) | key (j : Pt) | got (j : Pt) | src (a : A)
inductive MC (m : Nat) (K Pt L X O C : Type) | bit (b : Bool) | key (o : Option (K × (Fin m → X))) | got (l : Acc Pt L X O) | src (c : C)
variable (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (val : S.σ → Nat → X) (m d : Nat)
/-- The receiver is not corrupted, has asked, and holds the tags of all members, and fewer than d tests were made. -/
def Can (n : Nat) (c : List Pt) (l : List (Pt × Req Pt L X O)) (j : Pt) (r : Req Pt L X O) : Prop :=
  j ∉ c ∧ (j, r) ∈ l ∧ AllN c l r ∧ n < d ∧ B.adm r.G r.fn
/-- MACs M, tests made, accepted values, and the state of F_open and of the source. -/
structure MS (L O : Type) {Pt Pb X A C : Type} (S : Src Pt Pb X A C) (m : Nat) where
  M : Fin m → Pt → X
  n : Nat := 0
  acc : Acc Pt L X O := []
  b : BSt Pt Pb L X O := ⟨fun _ => none, [], []⟩
  s : S.σ
/-- β = M − α x, for the key α of receiver j. -/
def beta (a : K) (s : MS L O S m) (j : Pt) : Fin m → X := fun g => s.M g j + smul (-a) (val s.s g)
noncomputable def hon (c : List Pt) (s : MS L O S m) : BH Pt L X O → Dist (BB Pb O × MS L O S m)
  | .get i r => .pure (.val ((s.acc.find? fun x => x.1 = i ∧ x.2.1 = r).map (·.2.2)), s)
  | q => (((box (par B c)).on S).hon (s.b, s.s) q).map fun r => (r.1, { s with b := r.2.1, s := r.2.2 })
/-- The test is t = α y + φ β. The receivers in strict also refuse false values (a device of the proof). -/
noncomputable def adv (strict : List Pt) (α : Pt → K) (c : List Pt) (s : MS L O S m) :
    MA Pt L X O A → Dist (MC m K Pt L X O C × MS L O S m)
  | .dlv j r y t => if Can B d s.n c (Mac.Vs.names s.b) j r then
      (if t = smul (α j) y + r.fn (ext K (beta S val m (α j) s j)) ∧ (j ∈ strict → y = r.fn (val s.s)) then
        .pure (.bit true, { s with n := s.n + 1, acc := (j, r, y) :: s.acc }) else .pure (.bit false, { s with n := s.n + 1 }))
      else .pure (.bit false, s)
  | .key j => .pure (.key (if j ∈ c then some (α j, beta S val m (α j) s j) else none), s)
  | .got j => .pure (.got (if j ∈ c then s.acc.filter (·.1 = j) else []), s)
  | .src a => (S.adv s.s a).map fun r => (.src r.1, { s with s := r.2 })
def vals (s : MS L O S m) : Vals m Pt X := fun g o => match o with | none => val s.s g | some j => s.M g j

section
variable {B S val m d}
/-- The values read are those of v, and the logged requests are admitted and were read. -/
def Tidy (B : BoxPar Pt X O) (b : BSt Pt Pb L X O) (v : Nat → X) : Prop :=
  (∀ g z, b.c g = some z → z.2 = v g) ∧ ∀ x ∈ b.log, (B.Q x.2.1.W ∧ B.adm x.2.1.G x.2.1.fn) ∧ ∀ g ∈ x.2.1.G, (b.c g).isSome
omit [CommRing K] [Mod K X] [Mod K O] in
theorem read1_supp (hS : Fixed S val) {c : Cache Pb X} {i g s r} (h : ((read1 c i g).run S.hon s).Supp r) :
    val r.2 = val s ∧ CExt c r.1.2 ∧ (r.1.1.isSome → (r.1.2 g).isSome) ∧
      ((∀ g z, c g = some z → z.2 = val s g) → ∀ g z, r.1.2 g = some z → z.2 = val s g) := by
  obtain ⟨x, hx, hr⟩ := supp_bind h
  have k := hS.hon _ _ _ hx
  cases e : x.1 with
  | none => rw [e] at hr; cases supp_pure hr; exact ⟨k.1, CExt.refl _, fun h => (nomatch h), id⟩
  | some z =>
    rw [e] at hr; cases supp_pure hr
    refine ⟨k.1, Run.rd_ext c g (some z), fun _ => keep_some _ _ _, fun a g' z' h' => ?_⟩
    simp only [Cache.keep] at h'
    split at h'
    · exact a _ _ h'
    · by_cases e' : g' = g
      · subst e'; rw [put_self] at h'; cases h'; exact k.2 _ e
      · rw [put_ne _ _ e'] at h'; exact a _ _ h'
omit [CommRing K] [Mod K X] [Mod K O] in
theorem readAll_supp (hS : Fixed S val) (i : Pt) : ∀ (l : List Nat) {c : Cache Pb X} {s r}, ((readAll i l c).run S.hon s).Supp r →
    val r.2 = val s ∧ CExt c r.1.2 ∧ (r.1.1 = true → ∀ g ∈ l, (r.1.2 g).isSome) ∧
      ((∀ g z, c g = some z → z.2 = val s g) → ∀ g z, r.1.2 g = some z → z.2 = val s g)
  | [], c, s, r, h => by cases supp_pure h; exact ⟨rfl, CExt.refl _, fun _ _ h => (nomatch h), id⟩
  | g :: l, c, s, r, h => by
    obtain ⟨x, hx, hr⟩ := supp_run_bind h
    have a := read1_supp hS hx
    split at hr
    · next p =>
      have b := readAll_supp hS i l hr
      refine ⟨b.1.trans a.1, a.2.1.trans b.2.1, fun t g' hg => ?_, fun k => a.1 ▸ b.2.2.2 (a.1 ▸ a.2.2.2 k)⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (a.2.2.1 p); rw [b.2.1 _ _ hz]; rfl
      · exact b.2.2.1 t _ hg
    · cases supp_pure hr; exact ⟨a.1, a.2.1, fun h => (nomatch h), a.2.2.2⟩
omit [CommRing K] [Mod K X] [Mod K O] in
theorem Tidy.ext {b : BSt Pt Pb L X O} {v} (h : Tidy B b v) {c'} (e : CExt b.c c') (a : ∀ g z, c' g = some z → z.2 = v g) :
    Tidy B { b with c := c' } v := ⟨a, fun x hx => ⟨(h.2 x hx).1, fun g hg => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((h.2 x hx).2 g hg); show (c' g).isSome = true; rw [e _ _ hz]; rfl⟩⟩
omit [CommRing K] [Mod K X] [Mod K O] in
theorem box_supp (hS : Fixed S val) {c} {b : BSt Pt Pb L X O} {s q r} (h : ((bh B c b q).run S.hon s).Supp r) :
    val r.2 = val s ∧ b.log ⊆ r.1.2.log ∧ (Tidy B b (val s) → Tidy B r.1.2 (val s)) := by
  cases q with
  | info i g =>
    obtain ⟨x, hx, hr⟩ := supp_run_bind (f := fun x => .ret _) h
    cases supp_pure hr
    have a := read1_supp hS hx
    exact ⟨a.1, fun _ h => h, fun t => t.ext a.2.1 (a.2.2.2 t.1)⟩
  | get i r => cases supp_pure h; exact ⟨rfl, fun _ h => h, id⟩
  | opn i r =>
    simp only [bh, box] at h
    split at h
    · next p =>
      obtain ⟨x, hx, hr⟩ := supp_run_bind (f := fun x => .ret _) h
      cases supp_pure hr
      have a := readAll_supp hS i _ hx
      cases e : x.1.1 with
      | false => exact ⟨a.1, fun _ h => h, fun t => t.ext a.2.1 (a.2.2.2 t.1)⟩
      | true =>
        refine ⟨a.1, fun _ h => List.mem_cons_of_mem _ h, fun t => ⟨a.2.2.2 t.1, fun y hy => ?_⟩⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨⟨p.2.2.1, p.2.2.2⟩, a.2.2.1 e⟩
        · exact (t.ext a.2.1 (a.2.2.2 t.1)).2 y hy
    · cases supp_pure h; exact ⟨rfl, fun _ h => h, id⟩
omit [CommRing K] [Mod K X] [Mod K O] in
theorem hon_supp (hS : Fixed S val) {c} {s : MS L O S m} {q r} (h : (hon B S m c s q).Supp r) :
    r.2.M = s.M ∧ r.2.n = s.n ∧ val r.2.s = val s.s ∧ s.b.log ⊆ r.2.b.log := by
  have old : ∀ q r, ((((box (par B c)).on S).hon (s.b, s.s) q).map fun r => (r.1, ({ s with b := r.2.1, s := r.2.2 } : MS L O S m))).Supp r →
      r.2.M = s.M ∧ r.2.n = s.n ∧ val r.2.s = val s.s ∧ s.b.log ⊆ r.2.b.log := fun q r h => by
    obtain ⟨y, hy, rfl⟩ := supp_map h
    obtain ⟨z, hz, rfl⟩ := supp_map (d := (bh B c s.b q).run S.hon s.s) hy
    have := box_supp hS hz
    exact ⟨rfl, rfl, this.1, this.2.1⟩
  cases q with
  | get i r => cases supp_pure h; exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | info i g => exact old _ _ h
  | opn i r => exact old _ _ h
theorem adv_supp (hS : Fixed S val) {st} {α : Pt → K} {c} {s : MS L O S m} {q r} (h : (adv B S val m d st α c s q).Supp r) :
    r.2.M = s.M ∧ s.n ≤ r.2.n ∧ val r.2.s = val s.s ∧ r.2.b = s.b := by
  cases q <;> simp only [adv] at h
  · repeat' split at h
    all_goals cases supp_pure h; exact ⟨rfl, by simp, rfl, rfl⟩
  · cases supp_pure h; exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  · cases supp_pure h; exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map h; exact ⟨rfl, Nat.le_refl _, hS.adv _ _ _ hy, rfl⟩
omit [CommRing K] [Mod K X] [Mod K O] in
theorem mem_adm {l : List (Pt × Req Pt L X O)} {j} {r : Rq L B} : (j, r) ∈ adm B l ↔ (j, r.1) ∈ l := by
  simp only [adm, List.mem_filterMap]
  refine ⟨fun ⟨x, a, b⟩ => ?_, fun h => ⟨_, h, by rw [dif_pos r.2]⟩⟩
  split at b
  · cases b; exact a
  · cases b
omit [CommRing K] [Mod K X] [Mod K O] in
theorem adm_mono {b b' : BSt Pt Pb L X O} (h : b.log ⊆ b'.log) : adm B (Mac.Vs.names b) ⊆ adm B (Mac.Vs.names b') := fun (_, _) x =>
  mem_adm.2 (List.map_subset _ h (mem_adm.1 x))
theorem vals_eq {s s' : MS L O S m} (h : s'.M = s.M) (h' : val s'.s = val s.s) : vals S val m s' = vals S val m s := by
  funext g o; cases o <;> simp only [vals, h, h']
end

variable {S val}
/-- **Keys, MACs, tags and tests.** At the start a dealer draws a key α for each receiver and a MAC M for each record and receiver. -/
@[reducible] noncomputable def host (hS : Fixed S val) (DK : Dist (Pt → K)) (DM : Dist (Fin m → Pt → X)) (strict : List Pt) :
    Host Pt (Rq L B) (Vals m Pt X) (BH Pt L X O) (BB Pb O) (MA Pt L X O A) (MC m K Pt L X O C) where
  σ := (Pt → K) × MS L O S m
  init := S.init.bind fun s => DK.bind fun α => DM.map fun M => (α, { M := M, s := s })
  hon c s q := (hon B S m c s.2 q).map fun r => (r.1, (s.1, r.2))
  adv c s q := (adv B S val m d strict s.1 c s.2 q).map fun r => (r.1, (s.1, r.2))
  val s := vals S val m s.2
  log s := adm B (Mac.Vs.names s.2.b)
  keepH c s q r h := by
    obtain ⟨y, hy, rfl⟩ := supp_map h
    have := hon_supp hS hy
    exact ⟨vals_eq this.1 this.2.2.1, adm_mono this.2.2.2⟩
  keepA c s q r h := by
    obtain ⟨y, hy, rfl⟩ := supp_map h
    have := adv_supp hS hy
    exact ⟨vals_eq this.1 this.2.2.1, by simp only [this.2.2.2]; exact fun _ h => h⟩

/-- Keys α, values β, tests made and accepted values. -/
abbrev MT (m : Nat) (K Pt L X O : Type) := (Pt → K) × (Fin m → Pt → X) × Nat × Acc Pt L X O
noncomputable def macAct (t : MT m K Pt L X O) (c : List Pt) (l : List (Pt × Req Pt L X O)) :
    (Sum.IA (Rq L B) ⊕ MA Pt L X O A) ⊕ Unit →
      Mv.VP Pt L X O A C (((Sum.IC Pt (Rq L B) (Option Pt → O) ⊕ MC m K Pt L X O C) ⊕ List Pt) × MT m K Pt L X O)
  | .inl (.inl .log) => .ret (.inl (.inl (.log (adm B l))), t)
  | .inl (.inl (.look r)) => Mv.look r.1 fun o => .ret (.inl (.inl (.val (o.map fun y p => match p with
      | none => y | some j => smul (t.1 j) y + r.1.fn (ext K (t.2.1 · j))))), t)
  | .inl (.inr (.dlv j r y u)) => if Can B d t.2.2.1 c l j r then Mv.look r fun o =>
      if u = smul (t.1 j) y + r.fn (ext K (t.2.1 · j)) ∧ o = some y then .ask (.inl (.inl (.allow j r))) fun _ =>
        .ret (.inl (.inr (.bit true)), (t.1, t.2.1, t.2.2.1 + 1, (j, r, y) :: t.2.2.2))
      else .ret (.inl (.inr (.bit false)), (t.1, t.2.1, t.2.2.1 + 1, t.2.2.2)) else .ret (.inl (.inr (.bit false)), t)
  | .inl (.inr (.key j)) => .ret (.inl (.inr (.key (if j ∈ c then some (t.1 j, (t.2.1 · j)) else none))), t)
  | .inl (.inr (.got j)) => .ret (.inl (.inr (.got (if j ∈ c then t.2.2.2.filter (·.1 = j) else []))), t)
  | .inl (.inr (.src a)) => .ask (.inl (.inr a)) fun x => match x with
      | .inl (.inr y) => .ret (.inl (.inr (.src y)), t) | _ => Prog.fail
  | .inr _ => .ret (.inr c, t)
noncomputable def macStep (t : MT m K Pt L X O) (q : (Sum.IA (Rq L B) ⊕ MA Pt L X O A) ⊕ Unit) :
    Mv.VP Pt L X O A C (((Sum.IC Pt (Rq L B) (Option Pt → O) ⊕ MC m K Pt L X O C) ⊕ List Pt) × MT m K Pt L X O) :=
  .ask (.inr ()) fun a => match a with
    | .inr c => .ask (.inl (.inl .log)) fun b => match b with
      | .inl (.inl (.log l)) => macAct B m d t c l q
      | _ => Prog.fail
    | _ => Prog.fail
/-- **The simulator** draws keys α and values β, computes MACs as α y + φ β, and inverts no map. -/
noncomputable def macSim (DK : Dist (Pt → K)) (DM : Dist (Fin m → Pt → X)) (L A C : Type) :=
  Mv.drawn (DK.bind fun α => DM.map fun β => ((α, β, 0, []) : MT m K Pt L X O)) (macStep (A := A) (C := C) B m d)

end Frm.Ad.Pad
