import Frm.LateCor
import Frm.SumRunsBase
namespace Frm.Late.Forge
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Sum (Fits data values inTurn inTurn_runs)
variable {Pt Pb In Sl X O HX HY A C α : Type}

abbrev NP (Pt In Sl X O HX HY A C α : Type) := Prog (OutA Pt In Sl X O HX A) (OutC Pt In Sl X O HY C) α
/-- Process n j of party j begins. -/
def start (a : Sl) (W : List Pt) (m : In) (n : Pt → Nat) (j : Pt) : NP Pt In Sl X O HX HY A C Unit :=
  .ask (.inl (.act j (n j) (.begin a W m))) fun _ => .ret ()
/-- The value of r arrives from the quorum V at process n j of party j, which steps. -/
def move (a : Sl) (V : List Pt) (m : In) (n : Pt → Nat) (r : Req Pt (Lab Sl In) X O) (j : Pt) : NP Pt In Sl X O HX HY A C Unit :=
  .ask (.inr (.inl (.inr (.inl (.allow j r V))))) fun _ => .ask (.inr (.inl (.inl [(j, n j, r)]))) fun _ =>
  .ask (.inl (.act j (n j) (.next a m))) fun _ => .ret ()
/-- The value of the last request. -/
def last (o : O) : NP Pt In Sl X O HX HY A C O :=
  .ask (.inr (.inl (.inr (.inl .log)))) fun b => .ret (match b with | .inr (.inl (.inr (.inl (.log (x :: _))))) => x.2.2 | _ => o)
def hash (x : HX) : NP Pt In Sl X O HX HY A C HY := inR (inR (call x))

variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
noncomputable def ad (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C) :
    Step (LS Pt Pb In Sl X O HX HY S.σ) (OutA Pt In Sl X O HX A) (OutC Pt In Sl X O HY C) := (RR Γ P Z B uY S).adv
def st (ap : Pt → List (Appr Pt In)) (ps : Procs Pt Pb In Sl X O) (d : Dl Pt (Lab Sl In) X O) (b : BSt Pt Pb (Lab Sl In) X O) (s : S.σ)
    (τ : Table HX HY) : LS Pt Pb In Sl X O HX HY S.σ := ((ap, ps), ((d, (b, s)), τ))
variable {ap : Pt → List (Appr Pt In)} {ps : Procs Pt Pb In Sl X O} {d : Dl Pt (Lab Sl In) X O} {b : BSt Pt Pb (Lab Sl In) X O} {s : S.σ}
  {τ : Table HX HY}
theorem ad_act {i n x} (h : Runs P.cor Z.res i n) (G) : (ad Γ P Z B uY S (st ap ps d b s τ) (.inl (.act i n x))).E G =
    ((party Γ P.ok Z i n (ap i) (ps (i, n)) x).run (rst Z B uY S) ((d, (b, s)), τ)).E fun r =>
      G (.inl (), ((ap, put ps (i, n) r.1), r.2)) := by
  refine (radv_ev (ap, ps) G _ _).trans ?_
  simp only [Late.run, if_pos h]; exact E_run_map _ _ _ _ _
theorem E_last (o : O) {i r v l} (h : b.log = (i, r, v) :: l) (G) :
    ((last o).run (ad Γ P Z B uY S) (st ap ps d b s τ)).E G = G (v, st ap ps d b s τ) := by
  rw [last, E_ask]; refine (radv_q s τ (ap, ps) d b _ _).trans ?_
  simp only [qbox, E_ret, h]; rfl
theorem E_hash (x : HX) (G) : ((hash x).run (ad Γ P Z B uY S) (st ap ps d b s τ)).E G =
    (lazy uY τ x).E fun r => G (r.1, st ap ps d b s r.2) := by
  simp only [hash, inR, call, E_ask]
  refine (radv_hash s τ (ap, ps) d b _ x).trans (E_congr _ fun r => ?_)
  simp only [inR, E_ret]; rfl
theorem E_src (U : Prog A C α) (G) : ((inR (inL (inR (inR U)))).run (ad Γ P Z B uY S) (st ap ps d b s τ)).E G =
    (U.run S.adv s).E fun r => G (r.1, st ap ps d b r.2 τ) := by
  induction U generalizing s with
  | ret x => simp only [inR, inL, E_ret]
  | ask q k ih =>
    simp only [inR, inL, E_ask]
    exact (radv_src s τ (ap, ps) d b _ q).trans (E_congr _ fun r => ih r.1)
  | coin e k ih => simp only [inR, inL, E_coin]; exact E_congr _ fun x => ih x
theorem lo_hash (T : Prog HX HY α) (z : Dl Pt (Lab Sl In) X O × BSt Pt Pb (Lab Sl In) X O × S.σ) (G) :
    ((inR T).run (rst Z B uY S) (z, τ)).E G = (T.run (lazy uY) τ).E fun r => G (r.1, (z, r.2)) :=
  E_inR (st := rst Z B uY S) (s1 := lazy uY) (fun τ => (z, τ)) (fun _ _ _ => E_map _ _ _) T τ G

variable {a : Sl} {rec : Nat → Pb × X} {W V : List Pt} {m : In} {n : Pt → Nat}
section
variable {i : Pt} (hS : ∀ g ∈ Γ.G a, Eqv (S.hon s (i, g)) (.pure (some (rec g), s)))
include hS
theorem lo_infos (lg al) : ∀ (l : List Nat) (c : Cache Pb X), l ⊆ Γ.G a → Fits c (Γ.G a) rec →
    ∃ c', Fits c' (Γ.G a) rec ∧ CExt c c' ∧ ∀ F, ((infos i l).run (rst Z B uY S) ((d, (⟨c, lg, al⟩, s)), τ)).E F =
      F (some (data rec l), ((d, (⟨c', lg, al⟩, s)), τ))
  | [], c, _, h => ⟨c, h, CExt.refl _, fun _ => E_ret _ _ _ _⟩
  | g :: l, c, u, h => by
    have k := u List.mem_cons_self
    obtain ⟨c', a1, a3, a2⟩ := lo_infos lg al l _ (fun _ x => u (List.mem_cons_of_mem _ x)) (Sum.keep_fits h k).1
    refine ⟨c', a1, (Run.keep_ext _ _ _).trans a3, fun F => ?_⟩
    rw [infos, E_ask, rst_box _ _ _ _ _ (.info i g) rfl]
    simp only [box, E_run_map, Sum.read1_gives hS h k, a2]; rfl
theorem lo_request {r : Req Pt (Lab Sl In) X O} (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn) (hr : Rd r.G r.fn)
    (u : r.G ⊆ Γ.G a) (h : Fits b.c (Γ.G a) rec) (p vs) : ∃ c', Fits c' (Γ.G a) rec ∧ CExt b.c c' ∧ Sum.Has c' r.G rec ∧ ∀ F,
      ((request i p m vs r).run (rst Z B uY S) ((d, (b, s)), τ)).E F =
        F (.wait p m vs r, ((d, (⟨c', (i, r, r.fn (values rec)) :: b.log, b.allowed⟩, s)), τ)) := by
  obtain ⟨c', a1, a2, a3, a4⟩ := Sum.readAll_gives hS r.G b.c u h
  refine ⟨c', a1, a2, a3, fun F => ?_⟩
  rw [request, E_ask, rst_box _ _ _ _ _ (.opn i r) rfl]
  simp only [box, if_pos ok, E_run_map, a4, if_true, E_ret, a3.val hr]
end

/-- The set W may run on the slot a, V is a quorum, and its honest members get the records rec and have approved m. -/
structure Able (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (s : S.σ)
    (ap : Pt → List (Appr Pt In)) (a : Sl) (rec : Nat → Pb × X) (W V : List Pt) (m : In) (n : Pt → Nat) : Prop where
  once : Γ.once = true
  cor : B.cor = P.cor
  use : ∃ H, Γ.W a (data rec (Γ.G a)) = some H ∧ Z.use H W
  ok : P.ok W
  opens : B.Q W
  quo : Z.quo W V
  sub : V ⊆ W
  nodup : V.Nodup
  echo : B.adm [] fun _ => Γ.o0
  each : ∀ j ∈ V, P.cor j = false → (j, m, none) ∈ ap j ∧ (Z.res j = true ∨ n j = 0) ∧
    ∀ g ∈ Γ.G a, Eqv (S.hon s (j, g)) (.pure (some (rec g), s))
/-- The processes of the parties l wait for r. Other processes are as in ps0, and the log extends that of b0. -/
def Wait (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (rec : Nat → Pb × X) (m : In) (n : Pt → Nat) (ps0 : Procs Pt Pb In Sl X O)
    (b0 : BSt Pt Pb (Lab Sl In) X O) (vs : List O) (r : Req Pt (Lab Sl In) X O) (l : List Pt) (ps : Procs Pt Pb In Sl X O)
    (b : BSt Pt Pb (Lab Sl In) X O) : Prop :=
  Fits b.c (Γ.G a) rec ∧ CExt b0.c b.c ∧ b0.log ⊆ b.log ∧ (∀ j k, j ∉ l ∨ k ≠ n j → ps (j, k) = ps0 (j, k)) ∧
    (∀ j ∈ l, ps (j, n j) (a, none) = .wait (data rec (Γ.G a)) m vs r ∧ b.Asked j r) ∧
    (l ≠ [] → Sum.Has b.c r.G rec ∧ ∃ j t, b.log = (j, r, r.fn (values rec)) :: t)
theorem Wait.step {ps0 b0 vs r l j c' al} (h : Wait Γ a rec m n ps0 b0 vs r l ps b) (f : Fits c' (Γ.G a) rec) (e : CExt b.c c')
    (k : Sum.Has c' r.G rec) : Wait Γ a rec m n ps0 b0 vs r (j :: l)
      (put ps (j, n j) (put (ps (j, n j)) (a, none) (.wait (data rec (Γ.G a)) m vs r))) ⟨c', (j, r, r.fn (values rec)) :: b.log, al⟩ := by
  refine ⟨f, h.2.1.trans e, fun _ x => List.mem_cons_of_mem _ (h.2.2.1 x), fun i k x => ?_, fun i x => ?_, fun _ => ⟨k, j, _, rfl⟩⟩
  · rw [put_ne, h.2.2.2.1 i k (x.imp (fun y u => y (List.mem_cons_of_mem _ u)) id)]
    rintro ⟨⟩; exact x.elim (fun y => y List.mem_cons_self) fun y => y rfl
  · by_cases e : i = j
    · subst e; exact ⟨by rw [put_self, put_self], _, List.mem_cons_self⟩
    · obtain ⟨u, v, w⟩ := h.2.2.2.2.1 i ((List.mem_cons.1 x).resolve_left e)
      exact ⟨by rw [put_ne _ _ fun y => e (Prod.mk.inj y).1]; exact u, v, List.mem_cons_of_mem _ w⟩
theorem Wait.same {ps0 b0 vs r l l'} (h : Wait Γ a rec m n ps0 b0 vs r l ps b) (e : ∀ i, i ∈ l ↔ i ∈ l') :
    Wait Γ a rec m n ps0 b0 vs r l' ps b :=
  ⟨h.1, h.2.1, h.2.2.1, fun j k x => h.2.2.2.1 j k (x.imp_left fun y u => y ((e j).1 u)), fun j x => h.2.2.2.2.1 j ((e j).2 x),
    fun x => h.2.2.2.2.2 fun y => x (List.eq_nil_iff_forall_not_mem.2 fun i u => by have := (e i).2 u; rw [y] at this; cases this)⟩
theorem turns {f : Pt → NP Pt In Sl X O HX HY A C Unit} {l : List Pt} (nd : l.Nodup) (hb : Fits b.c (Γ.G a) rec) {vs r}
    (h : ∀ k ps' d' b' j, j ∈ l → Wait Γ a rec m n ps b vs r k ps' b' → ps' (j, n j) = ps (j, n j) → ∃ d'' c' al, Fits c' (Γ.G a) rec ∧
      CExt b'.c c' ∧ Sum.Has c' r.G rec ∧ Sum.Runs (ad Γ P Z B uY S) (f j) (st ap ps' d' b' s τ)
        (st ap (put ps' (j, n j) (put (ps' (j, n j)) (a, none) (.wait (data rec (Γ.G a)) m vs r))) d''
          ⟨c', (j, r, r.fn (values rec)) :: b'.log, al⟩ s τ)) :
    ∃ ps' d' b', Wait Γ a rec m n ps b vs r l ps' b' ∧ Sum.Runs (ad Γ P Z B uY S) (inTurn f l) (st ap ps d b s τ) (st ap ps' d' b' s τ) := by
  obtain ⟨_, k, run, ⟨ps', d', b', rfl, w⟩, e⟩ := inTurn_runs (st := ad Γ P Z B uY S) (f := f) (L := l)
    (fun k z => ∃ ps' d' b', z = st ap ps' d' b' s τ ∧ Wait Γ a rec m n ps b vs r k ps' b')
    (fun k j _ x y ⟨ps', d', b', e, w⟩ => by
      obtain ⟨d'', c', al, a1, a2, a3, a4⟩ := h k ps' d' b' j x w (w.2.2.2.1 j _ (.inl y))
      exact ⟨_, e ▸ a4, _, _, _, rfl, w.step a1 a2 a3⟩) l [] (st ap ps d b s τ) (fun _ x => x) nd (fun _ _ => nofun)
    ⟨ps, d, b, rfl, hb, CExt.refl _, fun _ x => x, fun _ _ _ => rfl, nofun, fun x => absurd rfl x⟩
  exact ⟨ps', d', b', w.same fun i => by simp [e], run⟩

variable (h : Able Γ P Z B S s ap a rec W V m n)
include h
theorem name_once (m) : Γ.name a m = (a, none) := by simp [Prg.name, h.once]
/-- The honest members of the quorum begin and ask for the echo. -/
theorem starts (hb : Fits b.c (Γ.G a) rec) (idle : ∀ j ∈ V, P.cor j = false → ps (j, n j) (a, none) = .idle) :
    ∃ ps' d' b', Wait Γ a rec m n ps b [] (echo Γ a W m) (honest P.cor V) ps' b' ∧
      Sum.Runs (ad Γ P Z B uY S) (inTurn (start a W m n) (honest P.cor V)) (st ap ps d b s τ) (st ap ps' d' b' s τ) :=
  turns (h.nodup.filter _) hb fun k ps' d' b' j x w e => by
    obtain ⟨x, cj⟩ := mem_honest.1 x
    obtain ⟨a1, a2, a3⟩ := h.each j x cj
    obtain ⟨c1, f1, x1, e1⟩ := lo_infos (Z := Z) (B := B) (uY := uY) (d := d') (τ := τ) a3 b'.log b'.allowed (Γ.G a) b'.c (fun _ y => y) w.1
    obtain ⟨c', f2, x2, f3, f4⟩ := lo_request (Z := Z) (uY := uY) (d := d') (τ := τ) (m := m) (b := ⟨c1, b'.log, b'.allowed⟩)
      (r := echo Γ a W m) a3 ⟨h.cor ▸ cj, h.sub x, h.opens, h.echo⟩ (fun _ _ _ => rfl) nofun f1 (data rec (Γ.G a)) []
    refine ⟨d', c', b'.allowed, f2, x1.trans x2, f3, fun F => ?_⟩
    have go : (∃ H, Γ.W a (data rec (Γ.G a)) = some H ∧ Z.use H W) ∧ P.ok W ∧ j ∈ W ∧ Z.Approved (ap j) j W m :=
      ⟨h.use, h.ok, h.sub x, .inl a1⟩
    rw [start, E_ask, ad_act ⟨cj, a2⟩]
    simp only [party, name_once h, e, idle j x cj, E_run_bind, e1, if_pos go, h.once, if_true, E_run_map, f4, E_ret]
    rfl
/-- The value of r arrives at the parties l, which ask for the next map φ. -/
theorem moves {ps0 b0 vs r l φ} (w0 : Wait Γ a rec m n ps0 b0 vs r (honest P.cor V) ps b) (hW : r.W = W) (hr : Rd r.G r.fn) (hl : l ⊆ honest P.cor V)
    (nd : l.Nodup) {vs'} (hv : vs' = if r.lab.2.2 = 0 then [] else vs ++ [r.fn (values rec)])
    (nx : det τ (Γ.next a (data rec (Γ.G a)) m vs') = some (some φ)) (adm : B.adm (Γ.G a) φ) (rd : Rd (Γ.G a) φ) :
    ∃ ps' d' b', Wait Γ a rec m n ps b vs' ⟨(a, m, vs'.length + 1), W, Γ.G a, φ⟩ l ps' b' ∧
      Sum.Runs (ad Γ P Z B uY S) (inTurn (move a V m n r) l) (st ap ps d b s τ) (st ap ps' d' b' s τ) :=
  turns nd w0.1 fun k ps' d' b' j x w e => by
    obtain ⟨y, cj⟩ := mem_honest.1 (hl x)
    obtain ⟨a1, a2, a3⟩ := h.each j y cj
    have asked : ∀ i ∈ V, P.cor i = false → b'.Asked i r := fun i u v =>
      (w0.2.2.2.2.1 i (mem_honest.2 ⟨u, v⟩)).2.imp fun _ z => w.2.2.1 z
    have has : Sum.Has b'.c r.G rec := ((w0.2.2.2.2.2 (List.ne_nil_of_mem (hl x))).1).ext w.2.1
    obtain ⟨c', f1, f2, f3, f4⟩ := lo_request (Z := Z) (uY := uY) (d := [(j, n j, r)]) (τ := τ) (m := m)
      (b := { b' with allowed := (j, r) :: b'.allowed }) (r := ⟨(a, m, vs'.length + 1), W, Γ.G a, φ⟩) a3
      ⟨h.cor ▸ cj, h.sub y, h.opens, adm⟩ rd (fun _ z => z) w.1 (data rec (Γ.G a)) vs'
    refine ⟨[(j, n j, r)], c', (j, r) :: b'.allowed, f1, f2, f3, fun F => ?_⟩
    have ar : Arrives B.cor Z.quo b' j r V := ⟨asked j y cj, y, hW ▸ h.sub, hW ▸ h.quo, fun i u v => asked i u (h.cor ▸ v)⟩
    rw [move, E_ask]
    refine (radv_q s τ (ap, ps') d' b' _ _).trans ?_
    simp only [qbox, if_pos ar, E_ret, E_ask]
    refine (radv_dl s τ (ap, ps') d' _ _ _).trans ((ad_act (d := [(j, n j, r)]) ⟨cj, a2⟩ _).trans ?_)
    simp only [party, name_once h, e, (w0.2.2.2.2.1 j (hl x)).1, E_ask]
    rw [rst_box _ _ _ _ (.get j (n j) r) (.get j r) (if_pos List.mem_cons_self)]
    simp only [box, List.mem_cons_self, if_true, E_ret, has.val hr, ← hv, E_run_map, advance, E_run_bind, lo_hash, Run.E_det nx, hW, f4]
    rfl

end Frm.Late.Forge
