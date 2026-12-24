import Model.PW.Stmt
import Model.PF2.LinkA
/-! The relation between the last dealer and its caller over the real pool. -/
namespace E2E.PW.Lo
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2

abbrev Rd := Nat → Option (Views × (Nat → List FP))
abbrev Mm := Table ((Nat × Nat) × Id × Nat) (List Y)
def pubOf (B : HBat) : HBat := pubB B.f B.H B.d.sh
section
variable (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat)
noncomputable def stI : Step Mm (Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP)) (Y ⊕ TA Tb Y) :=
  fun m q => under O ((rowPool 0).ideal (univ Y) m q)
noncomputable def evD {α : Type} (T : TP α) (m : Mm) (f : α × Mm → Rat) : Rat := (T.run (stI O) m).E f
noncomputable def ev3 {α : Type} (T : Prog Q2 A2 α) (t : S3) (κ : Kap) (F : α × S3 × Kap → Rat) : Rat :=
  (T.run (wrap (fun3 E k n) (stR n O)) (t, κ)).E F
noncomputable def picked (sh : Nat → Fq) (B : HBat) (V : Views) (M : Bytes) (ψ : List FP) (I : List Nat) : Option Ch :=
  (((((nonces I).map fun a m => B.w E k a m + V.kn a m).zipIdx).map fun x =>
    selO O E (E.xa k.rho) (O (bytesOf (O (k.key E sh).pk) ++ M)) x.1 (O (gPt ψ x.2))).mapM id).map flatP
structure PhRel (sh : Nat → Fq) (B : HBat) (V : Views) (κ : Nat → List FP) (φ : PD) (l : PL) (t : P3) : Prop where
  b : l.b = φ.b ∧ t.b = φ.b
  I : l.I = φ.I ∧ t.I = φ.I
  sp : Shape φ.I
  ts : t.ts = tsOf φ.I
  ψ : l.ψ = κ (phNo φ.I)
  rows : t.rows = (picked O E k sh B V φ.M (κ (phNo φ.I)) φ.I).map (rowsOf k B φ.I (tsOf φ.I) φ.er)
  y : l.y = φ.y
  old : ∀ y, φ.y = some y → ∃ r, t.rows = some r ∧ y.js = firstChalIx (r.map (·.2.1))
def PRel (bats : List HBat) (rd : Rd) (e : Option (Nat → Fq)) (x : PD × PL × P3) : Prop :=
  ∃ B V κ, bats[x.1.b]? = some B ∧ rd x.1.b = some (V, κ) ∧ ∃ sh, e = some sh ∧ PhRel O E k sh B V κ x.1 x.2.1 x.2.2
structure Rel (s : SD) (l : SL) (t : S3) : Prop where
  hs : l.bats = s.bats.map pubOf ∧ ∀ B ∈ s.bats, B.K = 32
  vw : ∀ b, l.vw b = (s.rd b).map (·.1)
  bats : t.1.bats = s.bats
  ret : t.1.ret = s.ret
  kr : t.2.1 = s.kr
  msgs : t.2.2 = s.msgs
  len : s.bats.length ≤ ((s.bats.map (·.K)).map (· / 4)).sum
  cap : ((s.bats.map (·.K)).map (· / 4)).sum ≤ n
  phs : ∃ z : List (PD × PL × P3), s.phs = z.map (·.1) ∧ l.phs = z.map (·.2.1) ∧ t.1.phs = z.map (·.2.2) ∧
    ∀ x ∈ z, PRel O E k s.bats s.rd s.kr.e x
def Agree (rd : Rd) (κ : Kap) : Prop := ∀ b V c, rd b = some (V, c) → ∀ x ∈ List.range 32, κ (b, x) = c x
def Sim (rd : Rd) (T : TP (AH × SD)) (m : Mm) (T' : Prog Q2 A2 (AH × SL)) (t : S3) : Prop :=
  ∀ (D : Dist Kap) (φ : Kap → Kap), (∀ κ, Agree rd (φ κ)) → ∀ (f : (AH × SD) × Mm → Rat) (F : (AH × SL) × S3 × Kap → Rat), (∀ r, 0 ≤ F r) →
    (∀ a s' l' t', Rel O E k n s' l' t' → s'.rd = rd → f ((a, s'), l'.m) ≤ D.E fun κ => F ((a, l'), t', φ κ)) →
    evD O T m f ≤ D.E fun κ => ev3 O E k n T' t (φ κ) F
end

variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {α β : Type} {m : Mm}
theorem evD_ret (a : α) (f : α × Mm → Rat) : evD O (.ret a) m f = f (a, m) := by simp only [evD, run, E_pure]
theorem evD_coin (d : Dist β) (c : β → TP α) (f : α × Mm → Rat) : evD O (.coin d c) m f = d.E fun x => evD O (c x) m f := by
  simp only [evD, run, E_bind]
theorem evD_fail (f : α × Mm → Rat) : evD O (Prog.fail : TP α) m f = 0 := E_run_fail ..
theorem evD_bind (T : TP α) (c : α → TP β) (f : β × Mm → Rat) : evD O (T.bind c) m f = evD O T m fun r => evD O (c r.1) r.2 f :=
  E_run_bind ..
theorem evD_map (T : TP α) (c : α → β) (f : β × Mm → Rat) : evD O (T.map c) m f = evD O T m fun r => f (c r.1, r.2) := E_run_map ..
theorem evD_lift (T : Prog Bytes Y α) (f : α × Mm → Rat) : evD O (liftT T) m f = (under O T).E fun a => f (a, m) := by
  induction T with
  | ret a => rw [under_ret]; exact evD_ret ..
  | ask x c ih =>
    rw [under_ask, ← ih]
    simp only [liftT, evD, run, E_bind, stI, TPool.ideal, under_ask, under_ret]
  | coin d c ih => rw [under_coin]; simp only [liftT, evD_coin, ih]
theorem evD_up (dat) (T : Prog Bytes Y α) (f : α × Mm → Rat) : evD O ((srcV dat).up T) m f = (under O T).E fun a => f (a, m) := evD_lift T f
theorem evD_er (dat b I) (f : Er × Mm → Rat) : evD O ((srcV dat).er b I) m f = (iid kitDraw (nonces I).length).E fun x => f (x, m) :=
  (evD_coin ..).trans (E_congr _ fun _ => evD_ret ..)
theorem evD_fill (dat b) (f : Unit × Mm → Rat) : evD O ((srcV dat).fill b) m f = f ((), m) := evD_ret ..
attribute [local irreducible] tbLaw in
theorem evD_tb (dat b I) (f : Tb × Mm → Rat) : evD O ((srcV dat).tb b I) m f = tbLaw.E fun x => f (x, m) := by
  simp only [srcV, evD, run, E_bind, stI, TPool.ideal, under_coin, under_ret, E_pure]; rfl
theorem ev3_ret (a : α) (t κ F) : ev3 O E k n (.ret a) t κ F = F (a, t, κ) := by simp only [ev3, run, E_pure]
theorem ev3_coin (d : Dist β) (c : β → Prog Q2 A2 α) (t κ F) : ev3 O E k n (.coin d c) t κ F = d.E fun x => ev3 O E k n (c x) t κ F := by
  simp only [ev3, run, E_bind]
theorem ev3_ask (q : Q2) (c : A2 → Prog Q2 A2 α) (t κ F) : ev3 O E k n (.ask q c) t κ F =
    ((fun3 E k n t q).run (stR n O) κ).E fun r => ev3 O E k n (c r.1.1) r.1.2 r.2 F := by simp only [ev3, run, E_bind, wrap, E_map]
theorem ev3_bind (T : Prog Q2 A2 α) (c : α → Prog Q2 A2 β) (t κ F) :
    ev3 O E k n (T.bind c) t κ F = ev3 O E k n T t κ fun r => ev3 O E k n (c r.1) r.2.1 r.2.2 F := by simp only [ev3, E_run_bind]
theorem ev3_nonneg (T : Prog Q2 A2 α) (t κ) {F} (h : ∀ r, 0 ≤ F r) : 0 ≤ ev3 O E k n T t κ F := E_nonneg _ h
theorem ev3_lift (T : Prog Bytes Y α) (t κ F) : ev3 O E k n (liftH2 T) t κ F = (under O T).E fun a => F (a, t, κ) := by
  induction T with
  | ret a => rw [under_ret]; exact ev3_ret ..
  | ask x c ih =>
    rw [under_ask, ← ih]
    simp only [liftH2, ev3_ask, fun3, E_run_map, run_liftP, askH, under_ask, under_ret]
  | coin d c ih => rw [under_coin]; simp only [liftH2, ev3_coin, ih]

variable {rd : Rd} {T : TP (AH × SD)} {T' : Prog Q2 A2 (AH × SL)} {t : S3}
theorem sim_fail : Sim O E k n rd Prog.fail m T' t := fun _ _ _ _ _ h _ => by
  rw [evD_fail]; exact E_nonneg _ fun _ => ev3_nonneg _ _ _ h
theorem sim_of (d : Dist β) (a : β → AH) (s' : β → SD) (l' : β → SL) (t' : β → S3)
    (h1 : ∀ f, evD O T m f = d.E fun x => f ((a x, s' x), (l' x).m))
    (h2 : ∀ κ, Agree rd κ → ∀ F, ev3 O E k n T' t κ F = d.E fun x => F ((a x, l' x), t' x, κ))
    (h3 : ∀ x, d.Supp x → Rel O E k n (s' x) (l' x) (t' x) ∧ (s' x).rd = rd) : Sim O E k n rd T m T' t := fun D φ hφ f F _ hf => by
  rw [h1, E_congr D fun κ => h2 _ (hφ κ) F, E_comm]
  exact E_mono_supp fun x hx => hf _ _ _ _ (h3 x hx).1 (h3 x hx).2
theorem sim_ret {a s'} {l' : SL} {t'} (h3 : Rel O E k n s' l' t') (h1 : ∀ f, evD O T m f = f ((a, s'), l'.m))
    (h2 : ∀ κ, Agree rd κ → ∀ F, ev3 O E k n T' t κ F = F ((a, l'), t', κ)) (h4 : s'.rd = rd) : Sim O E k n rd T m T' t :=
  fun D φ hφ f F _ hf => by
  rw [h1, E_congr D fun κ => h2 _ (hφ κ) F]
  exact hf _ _ _ _ h3 h4
theorem sim_up {dat} {P : Prog Bytes Y β} {c : β → TP (AH × SD)} (a : β) (h : ∀ g, (under O P).E g = g a)
    (hs : Sim O E k n rd (c a) m T' t) : Sim O E k n rd (((srcV dat).up P).bind c) m T' t := fun D φ hφ f F p hf => by
  rw [evD_bind, evD_up, h]
  exact hs D φ hφ f F p hf

theorem find_at {l : List α} {p : α × Nat → Bool} {x : α} {u : Nat} (h : l.zipIdx.find? p = some (x, u)) :
    l[u]? = some x ∧ p (x, u) = true := ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), List.find?_some h⟩
theorem find_map {γ : Type} (f : γ → α) (p : α × Nat → Bool) (q : γ × Nat → Bool) (z : List γ) (h : ∀ x ∈ z, ∀ u, p (f x, u) = q (x, u))
    (o : Nat) : ((z.map f).zipIdx o).find? p = ((z.zipIdx o).find? q).map fun x => (f x.1, x.2) := by
  induction z generalizing o with
  | nil => rfl
  | cons x z ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.find?_cons, h x List.mem_cons_self]
    cases q (x, o) with
    | true => rfl
    | false => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
theorem mem_ix {b p : Nat} (hb : b < n) (hp : p < 32) : ((b, p) : Ix2) ∈ (pool n).ix :=
  List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩

variable {s : SD} {l : SL}
theorem Rel.lt (h : Rel O E k n s l t) {b B} (hb : s.bats[b]? = some B) : b < n := by
  have := h.len; have := h.cap; have := (List.getElem?_eq_some_iff.1 hb).1; omega
theorem Rel.miss (h : Rel O E k n s l t) {b I} (e : s.at b I = none) : l.at b I = none := by
  obtain ⟨z, z1, z2, -, z4⟩ := h.phs
  unfold SD.at at e; unfold SL.at
  rw [z1, find_map _ _ (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) z (fun _ _ _ => rfl), Option.map_eq_none_iff] at e
  rw [z2, find_map _ _ (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) z (fun x hx _ => by
    obtain ⟨_, _, _, -, -, _, -, r⟩ := z4 x hx; simp only [r.b.1, r.I.1]), e]; rfl
/-- The three records of a phase, and their replacement. -/
theorem Rel.at (h : Rel O E k n s l t) {b I B V κ φ u sh} (hb : s.bats[b]? = some B) (hr : s.rd b = some (V, κ)) (hs : s.kr.e = some sh)
    (e : s.at b I = some (φ, u)) :
    φ.b = b ∧ φ.I = I ∧ ∃ x y, l.at b I = some (x, u) ∧ t.1.at b I = some (B, y, u) ∧ PhRel O E k sh B V κ φ x y ∧ t.1.phs.set u y = t.1.phs ∧
      ∀ φ' x' y', φ'.b = b → PhRel O E k sh B V κ φ' x' y' → Rel O E k n { s with phs := s.phs.set u φ' } { l with phs := l.phs.set u x' }
        ({ t.1 with phs := t.1.phs.set u y' }, t.2) := by
  obtain ⟨z, z1, z2, z3, z4⟩ := h.phs
  unfold SD.at at e
  rw [z1, find_map _ _ (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) z (fun _ _ _ => rfl), Option.map_eq_some_iff] at e
  obtain ⟨⟨w, u'⟩, e, q⟩ := e
  obtain rfl : φ = w.1 := (congrArg Prod.fst q).symm
  obtain rfl : u = u' := (congrArg Prod.snd q).symm
  have p : w.1.b = b ∧ w.1.I = I := _root_.of_decide_eq_true (find_at e).2
  have hu : z[u]? = some w := (find_at e).1
  obtain ⟨B', V', κ', a1, a2, sh', a4, a3⟩ := z4 w (List.mem_of_getElem? hu)
  rw [p.1, hb] at a1; rw [p.1, hr] at a2; rw [hs] at a4; cases a1; cases a2; cases a4
  refine ⟨p.1, p.2, w.2.1, w.2.2, ?_, ?_, a3, ?_, fun φ' x' y' c r => ⟨h.hs, h.vw, h.bats, h.ret, h.kr, h.msgs, h.len, h.cap,
    z.set u (φ', x', y'), ?_, ?_, ?_, fun v hv => ?_⟩⟩
  · unfold SL.at
    rw [z2, find_map _ _ (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) z (fun x hx _ => by
      obtain ⟨_, _, _, -, -, _, -, r⟩ := z4 x hx; simp only [r.b.1, r.I.1]), e]; rfl
  · unfold St3.at
    rw [h.bats, hb, z3, find_map _ _ (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) z (fun x hx _ => by
      obtain ⟨_, _, _, -, -, _, -, r⟩ := z4 x hx; simp only [r.b.2, r.I.2]), e]; rfl
  · obtain ⟨c, d⟩ := List.getElem?_eq_some_iff.1 hu
    rw [z3, ← List.map_set (f := fun x : PD × PL × P3 => x.2.2), ← d, List.set_getElem_self]
  · show s.phs.set u φ' = _; rw [z1, List.map_set]
  · show l.phs.set u x' = _; rw [z2, List.map_set]
  · show t.1.phs.set u y' = _; rw [z3, List.map_set]
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact z4 v hv
    · exact ⟨B, V, κ, c ▸ hb, c ▸ hr, sh, hs, r⟩
/-- The statement for one job. -/
def JobSim (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) (w : Job) : Prop := ∀ s l t b B V κ i sh, Rel O E k n s l t → s.bats[b]? = some B →
  s.rd b = some (V, κ) → s.kr.e = some sh → 
    Sim O E k n s.rd (serve (srcV shownOf) E k sh s b B V κ i w) l.m (lowJob E l b (pubOf B) V i w) t

end E2E.PW.Lo
