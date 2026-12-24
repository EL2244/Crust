import Frm.LateRead
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Arr (fair Call)
variable {Pt Pb In Sl X O HX HY A C α : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY)
  (S : Src Pt Pb X A C)

abbrev Lg (Pt In Sl X O : Type) := List (Pt × Req Pt (Lab Sl In) X O × O)
abbrev Al (Pt In Sl X O : Type) := List (Pt × Req Pt (Lab Sl In) X O)
abbrev FL (Pt Pb In Sl X O HX HY σ : Type) := (Dl Pt (Lab Sl In) X O × ((BSt Pt Pb (Lab Sl In) X O × Nat) × σ)) × Table HX HY
abbrev FS (Pt Pb In Sl X O HX HY σ : Type) := ((Pt → List (Appr Pt In)) × Procs Pt Pb In Sl X O) × FL Pt Pb In Sl X O HX HY σ
noncomputable abbrev FR := (proc.on ((fair (L := Lab Sl In) B Z.quo cap).on S)).par (oracle (HX := HX) uY)
noncomputable def pst : Step (FL Pt Pb In Sl X O HX HY S.σ) (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  ((proc.on ((fair B Z.quo cap).on S)).par (oracle uY)).hon
noncomputable def fad : Step (FS Pt Pb In Sl X O HX HY S.σ) (NA Pt In Sl X O HX A) (NC O HY C) :=
  (scheme Γ P Z uY ((fair B Z.quo cap).on S)).adv
variable {Γ P Z B cap uY S} {d : Dl Pt (Lab Sl In) X O} {c c' c1 : Cache Pb X} {lg : Lg Pt In Sl X O} {al : Al Pt In Sl X O} {n : Nat}
  {s : S.σ} {τ : Table HX HY} {f : Pt × Nat → Option (Pb × X)} {ap : Pt → List (Appr Pt In)}

theorem pst_box (b : BSt Pt Pb (Lab Sl In) X O) (q : PH Pt (Lab Sl In) X O) (q' : BH Pt (Lab Sl In) X O)
    (hq : (proc (Pb := Pb)).hon d q = (call q').map fun a => (a, d)) (G) : (pst Z B cap uY S ((d, ((b, n), s)), τ) (.inl q)).E G =
    (((box B).hon b q').run S.hon s).E fun r => G (.inl r.1.1, ((d, ((r.1.2, n), r.2)), τ)) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  rw [hq]; exact (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)))
theorem pst_hash (T : Prog HX HY α) (x) (G) : ((inR T).run (pst (In := In) (Sl := Sl) Z B cap uY S) (x, τ)).E G =
    (T.run (lazy uY) τ).E fun r => G (r.1, (x, r.2)) :=
  E_inR (st := pst Z B cap uY S) (s1 := lazy uY) (fun τ => (x, τ)) (fun _ _ _ => E_map _ _ _) T τ G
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

section
variable (hf : ∀ q, S.hon s q = .pure (f q, s))
include hf
theorem E_infos {i : Pt} : ∀ {l c p}, ra f i l c = (true, c') → pubs c' l = some p → ∀ F,
    ((infos i l).run (pst Z B cap uY S) ((d, ((⟨c, lg, al⟩, n), s)), τ)).E F = F (some p, ((d, ((⟨c', lg, al⟩, n), s)), τ))
  | [], _, _, h, e, F => by cases h; cases e; exact E_ret _ _ _ _
  | g :: l, c, p, h, e, F => by
    rw [ra] at h; split at h
    · next x hx =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keep_some c g x)
      simp only [pubs, (ra_true h).1 _ _ hy, Option.bind_some, Option.map_eq_some_iff] at e
      obtain ⟨p', e, rfl⟩ := e
      rw [infos, E_ask, pst_box _ _ (.info i g) rfl]
      simp only [box, E_run_map, E_one hf, hx, hy, Option.map_some, E_infos h e]
    · cases h
theorem E_request {i p m vs} {r : Req Pt (Lab Sl In) X O} (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn)
    (full : ∀ g ∈ r.G, (f (i, g)).isSome ∧ (c g).isSome) (F) :
    ((request i p m vs r).run (pst Z B cap uY S) ((d, ((⟨c, lg, al⟩, n), s)), τ)).E F =
      F (.wait p m vs r, ((d, ((⟨c, (i, r, r.fn (c.val B.x0)) :: lg, al⟩, n), s)), τ)) := by
  rw [request, E_ask, pst_box _ _ (.opn i r) rfl]
  simp only [box, if_pos ok, E_run_map, E_ra hf, ra_full full, if_true, E_ret]
end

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

def rq (Γ : Prg Pt Pb In Sl X O HX HY) (q : Call Pt Pb In Sl O) (vs : List O) (φ : (Nat → X) → O) : Req Pt (Lab Sl In) X O :=
  ⟨(q.a, q.m, vs.length + 1), q.W, Γ.G q.a, φ⟩
def phase (Γ : Prg Pt Pb In Sl X O HX HY) (q : Call Pt Pb In Sl O) (vs : List O) : Option ((Nat → X) → O) → Phase Pt Pb In Sl X O
  | some φ => .wait q.p q.m vs (rq Γ q vs φ)
  | none => .done
variable {q : Call Pt Pb In Sl O} {i : Pt} (hf : ∀ q, S.hon s q = .pure (f q, s)) (hA : Admits Γ B) (hi : B.cor i = false) (hW : i ∈ q.W)
  (hQ : B.Q q.W)
include hf hA hi hW hQ
theorem E_advance {vs o} (at' : At τ (Γ.next q.a q.p q.m vs) o) (full : ∀ g ∈ Γ.G q.a, (f (i, g)).isSome ∧ (c g).isSome) (lg) :
    ∃ lg', lg ⊆ lg' ∧ (∀ r', o.map (rq Γ q vs) = some r' → ∃ v, (i, r', v) ∈ lg') ∧ ∀ F,
      ((advance Γ i q.a q.p q.W q.m vs).run (pst Z B cap uY S) ((d, ((⟨c, lg, al⟩, n), s)), τ)).E F =
        F (phase Γ q vs o, ((d, ((⟨c, lg', al⟩, n), s)), τ)) := by
  cases o with
  | none => exact ⟨lg, fun _ z => z, nofun, fun F => by rw [advance, E_run_bind, pst_hash, at'.run]; exact E_ret _ _ _ _⟩
  | some φ =>
    refine ⟨(i, rq Γ q vs φ, φ (c.val B.x0)) :: lg, fun _ z => List.mem_cons_of_mem _ z, fun _ e => by cases e; exact ⟨_, List.mem_cons_self⟩,
      fun F => ?_⟩
    rw [advance, E_run_bind, pst_hash, at'.run]
    exact E_request hf (r := rq Γ q vs φ) ⟨hi, hW, hQ, at'.all (hA.maps _ _ _ _) φ rfl⟩ full F
theorem moves_next {vs0 vs o r} (at' : At τ (Γ.next q.a q.p q.m vs) o) (full : ∀ g ∈ Γ.G q.a, (f (i, g)).isSome ∧ (c g).isSome)
    (h1 : (i, 0, r) ∈ d) (h2 : (i, r) ∈ al) (h3 : r.W = q.W) (h4 : (if r.lab.2.2 = 0 then [] else vs0 ++ [r.fn (c.val B.x0)]) = vs) :
    Moves Γ P Z B cap uY S ap d al n s τ (Γ.name q.a q.m) (.next q.a q.m) (.wait q.p q.m vs0 r) (phase Γ q vs o) (o.map (rq Γ q vs)) i c c :=
  fun s0 lg e => by
    obtain ⟨lg', a, b, k⟩ := E_advance (Z := Z) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) hf hA hi hW hQ at' full lg
    refine ⟨lg', a, b, fun F => ?_⟩
    simp only [party, e]
    rw [E_ask, pst_box _ (.get i 0 r) (.get i r) (if_pos h1)]
    simp only [box, if_pos h2, E_ret, E_run_map, h3, h4, k]
theorem moves_begin (h : ra f i (Γ.G q.a) c = (true, c')) (hp : pubs c' (Γ.G q.a) = some q.p)
    (t : (∃ H, Γ.W q.a q.p = some H ∧ Z.use H q.W) ∧ P.ok q.W ∧ i ∈ q.W ∧ Z.Approved (ap i) i q.W q.m) :
    (Γ.once = true → Moves Γ P Z B cap uY S ap d al n s τ (Γ.name q.a q.m) (.begin q.a q.W q.m) .idle
      (.wait q.p q.m [] (echo Γ q.a q.W q.m)) (some (echo Γ q.a q.W q.m)) i c c') ∧
    (Γ.once = false → ∀ o, At τ (Γ.next q.a q.p q.m []) o → Moves Γ P Z B cap uY S ap d al n s τ (Γ.name q.a q.m) (.begin q.a q.W q.m)
      .idle (phase Γ q [] o) (o.map (rq Γ q [])) i c c') := by
  refine ⟨fun ho s0 lg e => ⟨(i, echo Γ q.a q.W q.m, Γ.o0) :: lg, fun _ z => List.mem_cons_of_mem _ z,
    fun _ e => by cases e; exact ⟨_, List.mem_cons_self⟩, fun F => ?_⟩, fun ho o at' s0 lg e => ?_⟩
  · simp only [party, e, E_run_bind, E_infos hf h hp, if_pos t, ho, if_true, E_run_map]
    exact E_request hf (r := echo Γ q.a q.W q.m) ⟨hi, hW, hQ, hA.echo ho⟩ nofun _
  · obtain ⟨lg', a, b, k⟩ := E_advance (Z := Z) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) hf hA hi hW hQ at' (ra_true h).2 lg
    refine ⟨lg', a, b, fun F => ?_⟩
    simp only [party, e, E_run_bind, E_infos hf h hp, if_pos t, ho, Bool.false_eq_true, if_false, E_run_map, k]

end Frm.Late
