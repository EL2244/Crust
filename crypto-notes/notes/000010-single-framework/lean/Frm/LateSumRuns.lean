import Frm.LateFair
import Frm.LateSumMain
import Frm.LateMore
namespace Frm.Late.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Arr (fair Call Rule Within Still sessions auto ASt)
variable {Pt Pb In Sl X O HX HY A C A' C' α : Type}

/-- **A network that delivers**: d rounds for a session, with no round for an echo. It activates only honest members. -/
def net (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (A C : Type) :
    Simu (Call Pt Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY)) (NA Pt In Sl X O HX A) (NC O HY C) where
  τ := Unit
  t0 := ()
  step t z := match z with
    | .inl q => (rounds Γ cor q q.d (.begin q.a q.W q.m) []).map fun vs => (.inl vs, ())
    | z => (Late.net Γ cor A C).step t z
/-- The maps of the session q may open. -/
def Opens (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (q : Call Pt Pb In Sl O) : Prop :=
  ∀ vs, Std.All (fun o => ∀ φ, o = some φ → B.adm (Γ.G q.a) φ) (Γ.next q.a q.p q.m vs)
noncomputable def fad (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY)
    (S : Src Pt Pb X A C) : Step (FS Pt Pb In Sl X O HX HY S.σ) (NA Pt In Sl X O HX A) (NC O HY C) :=
  (scheme Γ P Z uY ((fair B Z.quo cap).on S)).adv
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {cap : Option Nat} {uY : List HY}
  {S : Src Pt Pb X A C} {d : Dl Pt (Lab Sl In) X O} {c c' c1 : Cache Pb X} {lg : Lg Pt In Sl X O} {al : Al Pt In Sl X O} {n : Nat}
  {s : S.σ} {τ : Table HX HY} {f : Pt × Nat → Option (Pb × X)} {ap : Pt → List (Appr Pt In)} {ps : Procs Pt Pb In Sl X O}
  {q : Call Pt Pb In Sl O} {l : List (Appr Pt In)}

theorem fad_ev (y) (x : FL Pt Pb In Sl X O HX HY S.σ) (q G) : (fad Γ P Z B cap uY S (y, x) (.inl q)).E G =
    (((run Γ P Z).net y q).run (pst Z B cap uY S) x).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  on_advL (FR Z B cap uY S) (run Γ P Z) y x q G
theorem fad_low (y) (x : FL Pt Pb In Sl X O HX HY S.σ) (q G) : (fad Γ P Z B cap uY S (y, x) (.inr q)).E G =
    ((FR Z B cap uY S).adv x q).E fun r => G (.inr r.1, (y, r.2)) := on_advR (FR Z B cap uY S) (run Γ P Z) y x q G
theorem fad_hash (T : Prog HX HY α) (y x G) : ((inR (inR T)).run (fad Γ P Z B cap uY S) (y, (x, τ))).E G =
    (T.run (lazy uY) τ).E fun r => G (r.1, (y, (x, r.2))) :=
  (E_inR (st := fad Γ P Z B cap uY S) (s1 := (FR Z B cap uY S).adv) (fun x => (y, x)) (fad_low y) _ (x, τ) G).trans
    (E_inR (st := (FR Z B cap uY S).adv) (s1 := lazy uY) (fun τ => (x, τ)) (fun _ _ _ => E_map _ _ _) T τ _)
theorem fad_src (T : Prog A C α) (y b G) : ((inR (inL (inR (inR T)))).run (fad Γ P Z B cap uY S) (y, ((d, (b, s)), τ))).E G =
    (T.run S.adv s).E fun r => G (r.1, (y, ((d, (b, r.2)), τ))) :=
  (E_inR (st := fad Γ P Z B cap uY S) (s1 := (FR Z B cap uY S).adv) (fun x => (y, x)) (fad_low y) _ ((d, (b, s)), τ) G).trans
    ((E_inL (st := (FR Z B cap uY S).adv) (s1 := (proc.on ((fair B Z.quo cap).on S)).adv) (fun x => (x, τ)) (fun _ _ _ => E_map _ _ _) _
      (d, (b, s)) _).trans ((E_inR (st := (proc.on ((fair B Z.quo cap).on S)).adv) (s1 := ((fair B Z.quo cap).on S).adv) (fun x => (d, x))
        (fun _ _ _ => E_map _ _ _) _ (b, s) _).trans
        (E_inR (st := ((fair B Z.quo cap).on S).adv) (s1 := S.adv) (fun x => (b, x)) (fun _ _ _ => E_map _ _ _) T s _)))
theorem fad_dl (y x l G) : (fad Γ P Z B cap uY S (y, ((d, x), τ)) (.inr (.inl (.inl l)))).E G =
    G (.inr (.inl (.inl ())), (y, ((l, x), τ))) :=
  (fad_low ..).trans ((padv_l (proc.on ((fair B Z.quo cap).on S)) (oracle uY) (d, x) τ _ _).trans
    ((on_advL ((fair B Z.quo cap).on S) proc d x l _).trans (E_ret _ _ _ _)))
theorem fad_fair (y b q G) : (fad Γ P Z B cap uY S (y, ((d, (b, s)), τ)) (.inr (.inl (.inr (.inl q))))).E G =
    (((fair B Z.quo cap).net b q).run S.hon s).E fun r => G (.inr (.inl (.inr (.inl r.1.1))), (y, ((d, (r.1.2, r.2)), τ))) :=
  (fad_low ..).trans ((padv_l (proc.on ((fair B Z.quo cap).on S)) (oracle uY) (d, (b, s)) τ _ _).trans
    ((on_advR ((fair B Z.quo cap).on S) proc d (b, s) _ _).trans (on_advL S (fair B Z.quo cap) b s q _)))

/-- The step x of party i leads from the phase x0 to y and logs the request r. -/
def Moves (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY)
    (S : Src Pt Pb X A C) (ap : Pt → List (Appr Pt In)) (d : Dl Pt (Lab Sl In) X O) (al : Al Pt In Sl X O) (n : Nat) (s : S.σ)
    (τ : Table HX HY) (nm : Sl × Option In) (x : Act Pt Sl In) (x0 y : Phase Pt Pb In Sl X O)
    (r : Option (Req Pt (Lab Sl In) X O)) (i : Pt) (c c' : Cache Pb X) : Prop :=
  ∀ (s0 : Phs Pt Pb In Sl X O) lg, s0 nm = x0 → ∃ lg', lg ⊆ lg' ∧ (∀ r', r = some r' → ∃ v, (i, r', v) ∈ lg') ∧ ∀ F,
    ((party Γ P.ok Z i 0 (ap i) s0 x).run (pst Z B cap uY S) ((d, ((⟨c, lg, al⟩, n), s)), τ)).E F =
      F (put s0 nm y, ((d, ((⟨c', lg', al⟩, n), s)), τ))
theorem E_each {G nm x x0 y r} {K : Cache Pb X → Prop} : ∀ {l : List Pt} {ps c lg}, l.Nodup → (∀ i ∈ l, P.cor i = false) →
    (∀ i ∈ l, ps (i, 0) nm = x0) → K c → la f G l c = (true, c1) →
    (∀ i ∈ l, ∀ c c', K c → ra f i G c = (true, c') → CExt c' c1 → Moves Γ P Z B cap uY S ap d al n s τ nm x x0 y r i c c' ∧ K c') →
    ∃ ps' lg', (∀ i ∈ l, ps' (i, 0) nm = y) ∧ (∀ i nm', nm' ≠ nm → ps' (i, 0) nm' = ps (i, 0) nm') ∧
      (∀ j, j ∉ l → ps' (j, 0) = ps (j, 0)) ∧ lg ⊆ lg' ∧ (∀ i ∈ l, ∀ r', r = some r' → ∃ v, (i, r', v) ∈ lg') ∧ ∀ F,
      ((askAll (fun i => .inl (.act i 0 x)) l).run (fad Γ P Z B cap uY S) ((ap, ps), ((d, ((⟨c, lg, al⟩, n), s)), τ))).E F =
        F ((), ((ap, ps'), ((d, ((⟨c1, lg', al⟩, n), s)), τ)))
  | [], ps, c, lg, _, _, _, _, h, _ => by
    cases h; exact ⟨ps, lg, nofun, fun _ _ _ => rfl, fun _ _ => rfl, fun _ z => z, nofun, fun F => E_ret _ _ _ _⟩
  | i :: l, ps, c, lg, nd, hc, h0, k, h, mv => by
    obtain ⟨c', a, b⟩ := la_cons h
    obtain ⟨m, k'⟩ := mv i List.mem_cons_self c c' k a (la_true b).1
    obtain ⟨lg', u1, u2, u3⟩ := m _ lg (h0 i List.mem_cons_self)
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    have ne : ∀ j, j ≠ i → ∀ z, put ps (i, 0) z (j, 0) = ps (j, 0) := fun j e z => put_ne _ _ fun w => e (Prod.mk.inj w).1
    obtain ⟨ps', lg'', v1, v2, v3, v4, v5, v6⟩ := E_each (ps := put ps (i, 0) (put (ps (i, 0)) nm y)) (lg := lg') nd
      (fun j m => hc j (List.mem_cons_of_mem _ m))
      (fun j m => by rw [ne j fun e => ni (e ▸ m)]; exact h0 j (List.mem_cons_of_mem _ m)) k' b fun j m => mv j (List.mem_cons_of_mem _ m)
    refine ⟨ps', lg'', fun j m => ?_, fun j nm' e => ?_, fun j m => ?_, fun _ z => v4 (u1 z), fun j m r' e => ?_, fun F => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · rw [v3 _ ni, put_self, put_self]
      · exact v1 j m
    · rw [v2 j nm' e]
      by_cases w : j = i
      · subst w; rw [put_self, put_ne _ _ e]
      · rw [ne j w]
    · rw [v3 j fun z => m (List.mem_cons_of_mem _ z), ne j fun e => m (e ▸ List.mem_cons_self)]
    · rcases List.mem_cons.1 m with rfl | m
      · exact (u2 r' e).imp fun _ z => v4 z
      · exact v5 j m r' e
    · rw [askAll, E_ask, fad_ev]
      simp only [run, if_pos (show Runs P.cor Z.res i 0 from ⟨hc i List.mem_cons_self, .inr rfl⟩), E_run_map, u3, v6]

section
variable {i : Pt} (hf : ∀ q, S.hon s q = .pure (f q, s)) (hA : Opens Γ B q) (hi : B.cor i = false) (hW : i ∈ q.W) (hQ : B.Q q.W)
include hf hA hi hW hQ
theorem E_advance {vs o} (at' : At τ (Γ.next q.a q.p q.m vs) o) (full : ∀ g ∈ Γ.G q.a, (f (i, g)).isSome ∧ (c g).isSome) (lg) :
    ∃ lg', lg ⊆ lg' ∧ (∀ r', o.map (rq Γ q vs) = some r' → ∃ v, (i, r', v) ∈ lg') ∧ ∀ F,
      ((advance Γ i q.a q.p q.W q.m vs).run (pst Z B cap uY S) ((d, ((⟨c, lg, al⟩, n), s)), τ)).E F =
        F (phase Γ q vs o, ((d, ((⟨c, lg', al⟩, n), s)), τ)) := by
  have := Late.E_advance (Γ := { Γ with once := false, G := fun _ => Γ.G q.a, next := fun _ _ _ => Γ.next q.a q.p q.m })
    (Z := Z) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) hf ⟨nofun, fun _ _ _ => hA⟩ hi hW hQ at' full lg
  cases o <;> exact this
theorem moves_next {vs0 vs o r} (at' : At τ (Γ.next q.a q.p q.m vs) o) (full : ∀ g ∈ Γ.G q.a, (f (i, g)).isSome ∧ (c g).isSome)
    (h1 : (i, 0, r) ∈ d) (h2 : (i, r) ∈ al) (h3 : r.W = q.W) (h4 : vs0 ++ [r.fn (c.val B.x0)] = vs) :
    Moves Γ P Z B cap uY S ap d al n s τ (Γ.name q.a q.m) (.next q.a q.m) (.wait q.p q.m vs0 r) (phase Γ q vs o) (o.map (rq Γ q vs)) i c c :=
  fun s0 lg e => by
    obtain ⟨lg', a, b, k⟩ := E_advance (Z := Z) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) hf hA hi hW hQ at' full lg
    refine ⟨lg', a, b, fun F => ?_⟩
    simp only [party, e]
    rw [E_ask, pst_box _ (.get i 0 r) (.get i r) (if_pos h1)]
    simp only [box, if_pos h2, E_ret, E_run_map, h3, h4, k]
theorem moves_begin (h : ra f i (Γ.G q.a) c = (true, c')) (hp : pubs c' (Γ.G q.a) = some q.p)
    (t : (∃ H, Γ.W q.a q.p = some H ∧ Z.use H q.W) ∧ P.ok q.W ∧ i ∈ q.W ∧ Z.Approved (ap i) i q.W q.m) {o}
    (at' : At τ (Γ.next q.a q.p q.m []) o) : Moves Γ P Z B cap uY S ap d al n s τ (Γ.name q.a q.m) (.begin q.a q.W q.m)
      .idle (phase Γ q [] o) (o.map (rq Γ q [])) i c c' := fun s0 lg e => by
  obtain ⟨lg', a, b, k⟩ := E_advance (Z := Z) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) hf hA hi hW hQ at' (ra_true h).2 lg
  refine ⟨lg', a, b, fun F => ?_⟩
  simp only [party, e, E_run_bind, E_infos hf h hp, if_pos t, E_run_map, k]
end

theorem E_deliver (fit : Fits Γ q P Z B l) (ne : honest B.cor q.V ≠ []) {r : Req Pt (Lab Sl In) X O} (hW : r.W = q.W)
    (asked : ∀ j ∈ honest B.cor q.V, ∃ v, (j, r, v) ∈ lg) (w : Within cap (n + (honest B.cor q.V).length)) (y F) :
    ((deliver B.cor q r).run (fad Γ P Z B cap uY S) (y, ((d, ((⟨c, lg, al⟩, n), s)), τ))).E F =
      F (r.fn (c.val B.x0), (y, (((honest B.cor q.V).map (·, 0, r),
        ((⟨c, lg, (honest B.cor q.V).map (·, r) ++ al⟩, n + (honest B.cor q.V).length), s)), τ))) := by
  rw [deliver, E_ask, fad_fair]
  simp only [fair]
  rw [if_pos ⟨hW ▸ fit.sub, hW ▸ fit.quo, ne, asked, w⟩]
  simp only [E_ret, E_ask, fad_dl]

def Ready (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY)
    (S : Src Pt Pb X A C) (f : Pt × Nat → Option (Pb × X)) (q : Call Pt Pb In Sl O) (c1 : Cache Pb X) (ap : Pt → List (Appr Pt In))
    (s : S.σ) (x : Act Pt Sl In) (vs : List O) (ps : Procs Pt Pb In Sl X O) (d : Dl Pt (Lab Sl In) X O) (c : Cache Pb X)
    (al : Al Pt In Sl X O) (n : Nat) : Prop :=
  ∃ (x0 : Phase Pt Pb In Sl X O) (K : Cache Pb X → Prop), (∀ i ∈ honest B.cor q.V, ps (i, 0) (Γ.name q.a q.m) = x0) ∧ K c ∧
    la f (Γ.G q.a) (honest B.cor q.V) c = (true, c1) ∧ ∀ τ o, At τ (Γ.next q.a q.p q.m vs) o → ∀ i ∈ honest B.cor q.V, ∀ c c', K c →
      ra f i (Γ.G q.a) c = (true, c') → CExt c' c1 →
      Moves Γ P Z B cap uY S ap d al n s τ (Γ.name q.a q.m) x x0 (phase Γ q vs o) (o.map (rq Γ q vs)) i c c' ∧ K c'

variable (hc : B.cor = P.cor) (hf : ∀ q, S.hon s q = .pure (f q, s)) (hA : Opens Γ B q) (fit : Fits Γ q P Z B l)
  (ne : honest B.cor q.V ≠ []) (has : ∀ i ∈ honest B.cor q.V, ∀ g ∈ Γ.G q.a, (f (i, g)).isSome) (hp : pubs c1 (Γ.G q.a) = some q.p)
include hf hA fit has hp in
theorem ready_next {vs0 vs} {r : Req Pt (Lab Sl In) X O} (h0 : ∀ i ∈ honest B.cor q.V, ps (i, 0) (Γ.name q.a q.m) = .wait q.p q.m vs0 r)
    (h3 : r.W = q.W) (h4 : vs0 ++ [r.fn (c1.val B.x0)] = vs) :
    Ready Γ P Z B cap uY S f q c1 ap s (.next q.a q.m) vs ps ((honest B.cor q.V).map (·, 0, r)) c1
      ((honest B.cor q.V).map (·, r) ++ al) n :=
  ⟨_, (· = c1), h0, rfl, la_full (pubs_some hp) has, fun τ o at' i m c c' k e _ => by
    subst k
    have full : ∀ g ∈ Γ.G q.a, (f (i, g)).isSome ∧ (c g).isSome := fun g z => ⟨has i m g z, pubs_some hp g z⟩
    rw [ra_full full] at e; cases e
    exact ⟨moves_next hf hA (mem_honest.1 m).2 (fit.sub (mem_honest.1 m).1) fit.opens at' full (List.mem_map_of_mem m)
      (List.mem_append_left _ (List.mem_map_of_mem m)) h3 h4, rfl⟩⟩
include hc hf hA fit ne has hp in
theorem rounds_le (F : List O × Table HX HY → Rat) (F' : List O × FS Pt Pb In Sl X O HX HY S.σ → Rat) (ps0 : Procs Pt Pb In Sl X O) (N : Nat)
    (hN : Within cap N) (hF : ∀ vs τ ps d lg al n, n ≤ N → (∀ i nm, nm ≠ Γ.name q.a q.m → ps (i, 0) nm = ps0 (i, 0) nm) →
      F (vs, τ) ≤ F' (vs, ((ap, ps), ((d, ((⟨c1, lg, al⟩, n), s)), τ)))) :
    ∀ k x vs ps d c lg al n τ, (k = 0 → c = c1) → Ready Γ P Z B cap uY S f q c1 ap s x vs ps d c al n →
      n + (honest B.cor q.V).length * k ≤ N → (∀ i nm, nm ≠ Γ.name q.a q.m → ps (i, 0) nm = ps0 (i, 0) nm) →
      ((Std.trace Γ q.a q.p q.m (c1.val B.x0) k vs).prog.run (lazy uY) τ).E F ≤
        ((rounds Γ B.cor q k x vs).run (fad Γ P Z B cap uY S) ((ap, ps), ((d, ((⟨c, lg, al⟩, n), s)), τ))).E F'
  | 0, x, vs, ps, d, c, lg, al, n, τ, h0, _, hn, hs => by
    obtain rfl := h0 rfl
    simp only [Std.trace, HP.prog, rounds, E_ret]; exact hF _ _ _ _ _ _ _ (by omega) hs
  | k + 1, x, vs, ps, d, c, lg, al, n, τ, _, ⟨x0, K, r1, r2, r3, r4⟩, hn, hs => by
    rw [Nat.mul_succ] at hn
    simp only [Std.trace, Std.prog_hbind, rounds, E_run_bind, fad_hash]
    refine E_mono_supp fun ⟨o, τ'⟩ hr => ?_
    obtain ⟨ps', lg', v1, v2, -, -, v5, v6⟩ := E_each (lg := lg) (l := honest B.cor q.V) (fit.nodup.filter _) (fun i m => hc ▸ (mem_honest.1 m).2) r1 r2 r3
      (r4 τ' o (supp_at hr).1)
    have hs' : ∀ i nm, nm ≠ Γ.name q.a q.m → ps' (i, 0) nm = ps0 (i, 0) nm := fun i nm e => (v2 i nm e).trans (hs i nm e)
    rw [turn]; dsimp only; rw [v6]
    cases o with
    | none => simp only [HP.prog, E_ret]; exact hF _ _ _ _ _ _ _ (by omega) hs'
    | some φ =>
      dsimp only
      rw [E_run_bind]
      refine Rat.le_trans ?_ (le_of_eq' (E_deliver (r := rq Γ q vs φ) fit ne rfl (fun j m => v5 j m _ rfl)
        (fun z e => by have := hN z e; omega) _ _).symm)
      exact rounds_le F F' ps0 N hN hF k _ _ _ _ _ _ _ _ _ (fun _ => rfl)
        (ready_next hf hA fit has hp (r := rq Γ q vs φ) v1 rfl rfl) (by omega) hs'
include hc hf hA fit ne hp in
theorem session_le (F : List O × Table HX HY → Rat) (F' : List O × FS Pt Pb In Sl X O HX HY S.σ → Rat) (N : Nat)
    (hN : Within cap N) (hF : ∀ vs τ ps' d lg al n, n ≤ N → (∀ i nm, nm ≠ Γ.name q.a q.m → ps' (i, 0) nm = ps (i, 0) nm) →
      F (vs, τ) ≤ F' (vs, ((ap, ps'), ((d, ((⟨c1, lg, al⟩, n), s)), τ)))) (hl : la f (Γ.G q.a) (honest B.cor q.V) c = (true, c1))
    (idle : ∀ i, ps (i, 0) (Γ.name q.a q.m) = .idle) (hap : ∀ i, ap i = l.filter (·.1 = i))
    (hn : n + (honest B.cor q.V).length * (q.d + 1) ≤ N) :
    ((Std.trace Γ q.a q.p q.m (c1.val B.x0) q.d []).prog.run (lazy uY) τ).E F ≤
      ((rounds Γ B.cor q q.d (.begin q.a q.W q.m) []).run (fad Γ P Z B cap uY S) ((ap, ps), ((d, ((⟨c, lg, al⟩, n), s)), τ))).E F' := by
  have has := (la_true hl).2
  rw [Nat.mul_succ] at hn
  have beg := fun (τ : Table HX HY) o i (m : i ∈ honest B.cor q.V) c c' (e : ra f i (Γ.G q.a) c = (true, c')) (k : CExt c' c1) =>
    moves_begin (Z := Z) (P := P) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) (τ := τ) (ap := ap) (o := o) hf hA (mem_honest.1 m).2
      (fit.sub (mem_honest.1 m).1) fit.opens e (by
        obtain ⟨p, z⟩ := pubs_full fun g z => ((ra_true e).2 g z).2
        rw [z, ← Run.pubs_mono k z, hp])
      ⟨fit.use, fit.ok, fit.sub (mem_honest.1 m).1, by
        rw [hap]
        exact (fit.appr i (mem_honest.1 m).1 (hc ▸ (mem_honest.1 m).2)).imp (fun z => List.mem_filter.2 ⟨z, by simp⟩)
          fun z => ⟨z.1, List.mem_filter.2 ⟨z.2, by simp⟩⟩⟩
  exact rounds_le hc hf hA fit ne has hp F F' ps N hN hF _ _ _ _ _ _ _ _ _ _ (fun z => absurd fit.pos (by omega))
    ⟨.idle, fun _ => True, fun i _ => idle i, trivial, hl, fun τ o at' i m c c' _ e k => ⟨beg τ o i m c c' e k at', trivial⟩⟩
    (by omega) fun _ _ _ => rfl

section
variable {I : S.σ → Prop} {ρ : Rule Pt Pb In Sl O} {e : ASt Pt Pb In Sl X} (i : I s)
  (h : n ≤ e.spent ∧ ∀ nm, nm ∉ e.used → ∀ i, ps (i, 0) nm = .idle)
include hc hf i h in
theorem call_same (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l ∧ Opens Γ B q) (q)
    (F : (List O ⊕ (C ⊕ HY)) × (ASt Pt Pb In Sl X × (S.σ × Table HX HY)) → Rat)
    (F' : (List O ⊕ (C ⊕ HY)) × (Unit × FS Pt Pb In Sl X O HX HY S.σ) → Rat) (hF : ∀ a t t', Same I t t' → F (a, t) ≤ F' (a, t'))
    (h0 : ∀ r, 0 ≤ F' r) :
    ((((auto Γ B.cor ρ B.x0).net e q).run (Frm.Sum.low S uY) (s, τ)).E fun r => F (.inl r.1.1, (r.1.2, r.2))) ≤
      ((rounds Γ B.cor q q.d (.begin q.a q.W q.m) []).run (fad Γ P Z B ρ.cap uY S) ((fun i => e.appr.filter (·.1 = i), ps), ((d, ((⟨e.c, lg, al⟩, n), s)), τ))).E
        fun r => F' (.inl r.1, ((), r.2)) := by
  simp only [auto]; split
  · next g =>
    rw [E_run_bind, low_inL, E_la hf]; dsimp only; split
    · next k =>
      simp only [E_run_bind, low_inR]
      refine session_le hc hf (hρ q _ g.2.2.1).2 (hρ q _ g.2.2.1).1 g.2.1 k.2 _ _ _ g.2.2.2 (fun vs τ' ps' d lg al n' hn hs => ?_)
        (Prod.ext k.1 rfl) (h.2 _ g.1) (fun _ => rfl) (Nat.add_le_add_right h.1 _)
      dsimp only; split
      · rw [E_ret]
        exact hF _ _ _ ⟨i, ps', d, lg, al, n', rfl, hn, fun nm m j => (hs j nm fun z => m (z ▸ List.mem_cons_self)).trans
          (h.2 nm (fun z => m (List.mem_cons_of_mem _ z)) j)⟩
      · rw [E_run_fail]; exact h0 _
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
end

theorem serves (hc : B.cor = P.cor) (hS : Still S) {ρ : Rule Pt Pb In Sl O}
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l ∧ Opens Γ B q) :
    Realizes 0 (sessions Γ B.cor ρ B.x0 uY S) (net Γ B.cor A C) (scheme Γ P Z uY ((fair B Z.quo ρ.cap).on S)) := by
  obtain ⟨I, i0, ia, ih⟩ := hS
  refine Le.of_sim (R := sessions Γ B.cor ρ B.x0 uY S) (R' := (net Γ B.cor A C).on (scheme Γ P Z uY ((fair B Z.quo ρ.cap).on S)))
    (Same I) (fun F F' h _ => ?_) (fun ⟨e, s, τ⟩ ⟨_, b⟩ z ⟨i, ps, d, lg, al, n, hb, h⟩ F F' hF _ => ?_)
    fun ⟨e, s, τ⟩ ⟨_, b⟩ z ⟨i, ps, d, lg, al, n, hb, h⟩ F F' hF h0 => ?_
  · refine le2 ((on_init (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) F).trans ((par_init S (oracle uY) _).trans (E_congr _ fun _ => E_pure _ _)))
      ((simu_init _ (net Γ B.cor A C) F').trans ((on_init (FR Z B ρ.cap uY S) (run Γ P Z) _).trans ((par_init _ (oracle uY) _).trans
        ((on_init _ proc _).trans ((on_init S (fair B Z.quo ρ.cap) _).trans (E_congr _ fun _ => E_pure _ _))))))
      (E_mono_supp fun s hs => h _ _ ⟨i0 s hs, _, _, _, _, _, rfl, Nat.le_refl _, fun _ _ _ => rfl⟩)
  · dsimp only at hb i h; subst hb
    obtain ⟨f, hf⟩ := still_fn ih i
    exact le2 (E_wrap (auto Γ B.cor ρ B.x0).hon (Frm.Sum.low S uY) e (s, τ) z F)
      ((E_map _ (wrap (run Γ P Z).hon (pst Z B ρ.cap uY S) _ z) _).trans (E_wrap _ _ _ _ _ _)) (hon_same (Γ := Γ) (P := P) (Z := Z) hf i h z F F' hF)
  · dsimp only at hb i h; subst hb
    obtain ⟨f, hf⟩ := still_fn ih i
    refine Rat.le_trans ?_ (le_of_eq' (E_wrap (net Γ B.cor A C).step (fad Γ P Z B ρ.cap uY S) () _ z F').symm)
    rcases z with q | a | x
    · exact le2 (on_advL (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) e (s, τ) q F) (E_run_map _ _ _ _ _)
        (call_same hc hf i h hρ q F F' hF h0)
    · exact le2 ((on_advR (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) e (s, τ) _ F).trans (padv_l S (oracle uY) s τ a _))
        ((E_run_map _ _ _ _ _).trans ((fad_src (call a) _ _ _).trans (E_call _ _ _ _)))
        (E_mono_supp fun r hr => hF _ (e, (r.2, τ)) _ ⟨ia s a r i hr, ps, d, lg, al, n, rfl, h⟩)
    · exact le2 ((on_advR (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) e (s, τ) _ F).trans (padv_r S (oracle uY) s τ x _))
        ((E_run_map _ _ _ _ _).trans ((fad_hash (call x) _ _ _).trans (E_call _ _ _ _)))
        (E_mono _ fun r => hF _ (e, (s, r.2)) _ ⟨i, ps, d, lg, al, n, rfl, h⟩)

/-- **Late signer sets with a sum in place of the echo are complete.** With a network that delivers to the honest members, and
activates no other party, the parties return what the machine for whole sessions returns. -/
theorem complete (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor)
    (uY : List HY) (S : Src Pt Pb X A C) (hS : Still S) (ρ : Rule Pt Pb In Sl O)
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l ∧ Opens Γ B q) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S) (net Γ P.cor A C) (scheme Γ P Z uY ((fair B Z.quo ρ.cap).on S)) :=
  hc ▸ serves hc hS hρ
/-- The network on an MPC layer whose values ν delivers. -/
def netOn (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (ν : Simu ((Req Pt (Lab Sl In) X O × List Pt) ⊕ A) (O ⊕ C) A' C') :=
  (net Γ cor A C).comp (((ν.right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit)
/-- The same on any MPC layer that serves a network that delivers. -/
theorem complete_on (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor)
    (uY : List HY) (S : Src Pt Pb X A C) (hS : Still S) (ρ : Rule Pt Pb In Sl O)
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l ∧ Opens Γ B q) {δ} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {ν}
    (h : Realizes δ ((fair B Z.quo ρ.cap).on S) ν R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S) (netOn Γ P.cor ν) (scheme Γ P Z uY R) :=
  ((complete Γ P Z B hc uY S hS ρ hρ).trans (((h.under proc).parL (oracle uY)).under (run Γ P Z))).mono
    (le_of_eq' (Rat.zero_add δ))

theorem tot_party (Γ : Prg Pt Pb In Sl X O HX HY) (ok Z i n l s x) : TotL (party Γ ok Z i n l s x) := by
  cases x with
  | begin a W m =>
    simp only [party]; split
    · refine (tot_infos i _).bind fun o _ => ?_
      split
      · split
        · exact (tot_advance ..).map fun _ _ => trivial
        · trivial
      · trivial
    · trivial
  | next a m =>
    simp only [party]; split
    · refine ⟨trivial, fun b _ => ?_⟩; dsimp only; split
      · exact (tot_advance ..).map fun _ _ => trivial
      · trivial
    · trivial
/-- **The scheme with late signer sets and no echo stops only where its MPC layer stops.** -/
theorem scheme_live (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) {uY : List HY} (h : uY ≠ [])
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {okA c n} (l : Live R any anyA okA c n) :
    Live (scheme Γ P Z uY R) any anyA (Sum.elim any (Sum.elim (Sum.elim any okA) any))
      (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => 0) c) fun _ => 0)) n :=
  ((l.on proc (okH' := any) (sh' := anyA) (okN := any) (fun t q _ => by
      cases q with
      | info i g => exact (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial
      | opn i r => exact (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial
      | get i k r =>
        simp only [proc]; split
        · exact (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial
        · trivial) fun _ _ _ => trivial).par (live_oracle h n)).on (run Γ P Z) (fun t q _ => by
    cases q with
    | hash x => exact (Tot.call (ok := any) (sh := anyA) trivial).inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact ⟨trivial, fun _ _ => trivial⟩) fun t q _ => by
    cases q with
    | act i k x =>
      simp only [run]; split
      · exact (tot_party ..).map fun _ _ => trivial
      · trivial
    | copy i k k' => trivial

end Frm.Late.Sum
