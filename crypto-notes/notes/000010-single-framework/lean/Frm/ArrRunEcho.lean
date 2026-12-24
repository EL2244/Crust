import Frm.StdGen
import Frm.LateMoves
import Frm.ArrRunEchoLow
namespace Frm.Arr.Echo
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY) (S : Src Pt Pb X A C)

section sides
variable {H Y H' Y' N D A₂ C₂ : Type} (R : Res H Y A C)
theorem on_hon (π : Proto H' Y' N D H Y) (t s q G) : ((π.on R).hon (t, s) q).E G =
    ((π.hon t q).run R.hon s).E fun r => G (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
theorem sim_hon (σ : Simu A₂ C₂ A C) (t s q G) : ((σ.on R).hon (t, s) q).E G = (R.hon s q).E fun r => G (r.1, (t, r.2)) := E_map _ _ _
theorem sim_adv (σ : Simu A₂ C₂ A C) (t s q G) : ((σ.on R).adv (t, s) q).E G =
    ((σ.step t q).run R.adv s).E fun r => G (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
end sides
abbrev Ps (Pt Pb In Sl X O : Type) := Pt → PSt Pt Pb In Sl X O
noncomputable def up : Step (Ps Pt Pb In Sl X O × Lo In Sl O HX HY S) (NA Pt In Sl X O HX A) (NC O HY C) :=
  (scheme Γ P uY ((fair B Late.whole cap).on S)).adv
theorem up_act (ps : Ps Pt Pb In Sl X O) (z) {i : Pt} (h : P.cor i = false) (x G) : (up Γ P B cap uY S (ps, z) (.inl (i, x))).E G =
    ((party Γ P.ok i (ps i) x).run (lo B cap uY S) z).E fun r => G (.inl (), (put ps i r.1, r.2)) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  simp only [Frm.run, h, Bool.false_eq_true, if_false]
  exact E_run_map (lo B cap uY S) _ _ z _
theorem up_hash (Q : Prog HX HY α) (ps : Ps Pt Pb In Sl X O) (z) (τ : Table HX HY) (G) :
    ((inR (inR Q)).run (up Γ P B cap uY S) (ps, (z, τ))).E G = (Q.run (lazy uY) τ).E fun r => G (r.1, (ps, (z, r.2))) :=
  (E_inR (st := up Γ P B cap uY S) (s1 := (((fair B Late.whole cap).on S).par (oracle uY)).adv) (fun y => (ps, y))
    (fun _ _ _ => E_map _ _ _) _ (z, τ) G).trans
    (E_inR (st := (((fair B Late.whole cap).on S).par (oracle uY)).adv) (fun τ => (z, τ)) (fun _ _ _ => E_map _ _ _) Q τ _)
theorem up_src (a : A) (ps : Ps Pt Pb In Sl X O) (y s) (τ : Table HX HY) (G) :
    ((inR (inL (inR (call a)))).run (up Γ P B cap uY S) (ps, ((y, s), τ))).E G = (S.adv s a).E fun r => G (r.1, (ps, ((y, r.2), τ))) := by
  have k : ∀ G, (up Γ P B cap uY S (ps, ((y, s), τ)) (.inr (.inl (.inr a)))).E G =
      (S.adv s a).E fun r => G (.inr (.inl (.inr r.1)), (ps, ((y, r.2), τ))) := fun G =>
    (Late.on_advR _ (Frm.run Γ P) _ _ _ _).trans ((padv_l _ (oracle uY) _ _ _ _).trans (Late.on_advR S (fair B Late.whole cap) _ _ _ _))
  simp only [inR, inL, call, E_ask, k, E_ret]
theorem up_deliver (ps : Ps Pt Pb In Sl X O) (b : Bx Pt Pb In Sl X O) (n s) (τ : Table HX HY) (r : Req Pt (Lab Sl In) X O)
    (h : honest B.cor r.W ≠ [] ∧ (∀ j ∈ honest B.cor r.W, b.Asked j r) ∧ Within cap (n + (honest B.cor r.W).length)) (G) :
    ((deliver r).run (up Γ P B cap uY S) (ps, (((b, n), s), τ))).E G = G (r.fn (b.c.val B.x0),
      (ps, ((({ b with allowed := (honest B.cor r.W).map (·, r) ++ b.allowed }, n + (honest B.cor r.W).length), s), τ))) := by
  have k : ∀ G, (up Γ P B cap uY S (ps, (((b, n), s), τ)) (.inr (.inl (.inl (r, r.W))))).E G =
      (((fair B Late.whole cap).net (b, n) (r, r.W)).run S.hon s).E fun x => G (.inr (.inl (.inl x.1.1)), (ps, ((x.1.2, x.2), τ))) :=
    fun G => (Late.on_advR _ (Frm.run Γ P) _ _ _ _).trans ((padv_l _ (oracle uY) _ _ _ _).trans (Late.on_advL S (fair B Late.whole cap) _ _ _ _))
  have c : r.W ⊆ r.W ∧ Late.whole r.W r.W ∧ honest B.cor r.W ≠ [] ∧ (∀ j ∈ honest B.cor r.W, b.Asked j r) ∧
      Within cap (n + (honest B.cor r.W).length) := ⟨fun _ m => m, rfl, h⟩
  simp only [deliver, inR, inL, call, E_ask, k, fair, if_pos c, E_ret]

/-- The party waits for the request tgt, which is in the log. -/
def Waits (q : Call Pt Pb In Sl O) (vs : List O) (tgt : Option (Req Pt (Lab Sl In) X O)) (i : Pt) (ph : Phase Pt Pb In Sl X O)
    (lg : Late.Lg Pt In Sl X O) : Prop := ∀ r, tgt = some r → ph = .wait q.p q.m vs r ∧ ∃ v, (i, r, v) ∈ lg
/-- Only the session k has changed. -/
def Fr (k : Sl × Option In) (ps ps' : Ps Pt Pb In Sl X O) : Prop :=
  ∀ i, (ps' i).appr = (ps i).appr ∧ ∀ k', k' ≠ k → (ps' i).ph k' = (ps i).ph k'
theorem Fr.trans {k} {a b c : Ps Pt Pb In Sl X O} (h : Fr k a b) (h' : Fr k b c) : Fr k a c := fun i =>
  ⟨(h' i).1.trans (h i).1, fun k' n => ((h' i).2 k' n).trans ((h i).2 k' n)⟩
/-- One activation of i on the cache c leads to the cache c' and to a wait for tgt. -/
def One (q : Call Pt Pb In Sl O) (x : Act Sl In) (vs : List O) (tgt : Option (Req Pt (Lab Sl In) X O)) (s : S.σ) (τ : Table HX HY)
    (al : List (Pt × Req Pt (Lab Sl In) X O)) (n : Nat) (c c' : Cache Pb X) (i : Pt) (t : PSt Pt Pb In Sl X O) : Prop := ∀ lg, ∃ ph lg', lg ⊆ lg' ∧ Waits q vs tgt i ph lg' ∧ ∀ G,
      ((party Γ P.ok i t x).run (lo B cap uY S) (((⟨c, lg, al⟩, n), s), τ)).E G =
        G ({ t with ph := put t.ph (Γ.name q.a q.m) ph }, (((⟨c', lg', al⟩, n), s), τ))
variable {Γ P B cap uY S} {q : Call Pt Pb In Sl O} {s : S.σ} {c' : Cache Pb X}
theorem pass {x vs tgt τ al n} : ∀ (l : List Pt) (ps : Ps Pt Pb In Sl X O) (c lg), l.Nodup → (∀ i ∈ l, P.cor i = false) →
    (∀ i ∈ l, One Γ P B cap uY S q x vs tgt s τ al n c' c' i (ps i)) →
    (match l with | [] => c = c' | i :: _ => One Γ P B cap uY S q x vs tgt s τ al n c c' i (ps i)) →
    ∃ ps' lg', Fr (Γ.name q.a q.m) ps ps' ∧ (∀ j, j ∉ l → ps' j = ps j) ∧ lg ⊆ lg' ∧
      (∀ i ∈ l, Waits q vs tgt i ((ps' i).ph (Γ.name q.a q.m)) lg') ∧ ∀ G,
      ((each x l).run (up Γ P B cap uY S) (ps, (((⟨c, lg, al⟩, n), s), τ))).E G = G ((), (ps', (((⟨c', lg', al⟩, n), s), τ)))
  | [], ps, c, lg, _, _, _, e => ⟨ps, lg, fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ m => m, nofun, fun G => by
      cases e; exact E_ret _ _ _ _⟩
  | i :: l, ps, c, lg, nd, hc, all, e => by
    obtain ⟨ph, lg1, s1, w1, e1⟩ := e lg
    have nd' := List.nodup_cons.1 nd
    have ne : ∀ j ∈ l, j ≠ i := fun j m z => nd'.1 (z ▸ m)
    have all' : ∀ j ∈ l, One Γ P B cap uY S q x vs tgt s τ al n c' c' j
        (put ps i { ps i with ph := put (ps i).ph (Γ.name q.a q.m) ph } j) := fun j m => by
      rw [put_ne _ _ (ne j m)]; exact all j (List.mem_cons_of_mem _ m)
    obtain ⟨ps', lg', f, o, s2, w2, e2⟩ := pass l (put ps i { ps i with ph := put (ps i).ph (Γ.name q.a q.m) ph }) c' lg1 nd'.2
      (fun j m => hc j (List.mem_cons_of_mem _ m)) all' (by
        cases l with
        | nil => rfl
        | cons j l => exact all' j List.mem_cons_self)
    refine ⟨ps', lg', Fr.trans (fun j => ?_) f, fun j m => ?_, fun _ m => s2 (s1 m), List.forall_mem_cons.2 ⟨fun r z => ?_, w2⟩,
      fun G => ?_⟩
    · by_cases z : j = i
      · subst z; rw [put_self]; exact ⟨rfl, fun k n => put_ne _ _ n⟩
      · rw [put_ne _ _ z]; exact ⟨rfl, fun _ _ => rfl⟩
    · rw [o j fun z => m (List.mem_cons_of_mem _ z), put_ne _ _ fun z : j = i => m (z ▸ List.mem_cons_self)]
    · rw [o i nd'.1, put_self]; dsimp only; rw [put_self]
      exact ⟨(w1 r z).1, (w1 r z).2.imp fun _ m => s2 m⟩
    · simp only [each, E_ask, up_act Γ P B cap uY S _ _ (hc i List.mem_cons_self), e1, e2]

/-- What holds throughout a session. -/
structure Ctx (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (q : Call Pt Pb In Sl O)
    (s : S.σ) (rd : Rd Pt Pb X) (c' : Cache Pb X) : Prop where
  cor : B.cor = P.cor
  maps : Key.Maps Γ B.adm
  echo : B.adm [] fun _ => Γ.o0
  still : ∀ q, S.hon s q = .pure (rd q, s)
  has : ∀ i ∈ honest P.cor q.W, Has rd i (Γ.G q.a)
  full : ∀ g ∈ Γ.G q.a, (c' g).isSome
  pub : pubs c' (Γ.G q.a) = some q.p
  set : Γ.W q.a q.p = some q.W
  nodup : q.W.Nodup
  ok : P.ok q.W
  opens : B.Q q.W
  some : honest P.cor q.W ≠ []
variable {rd : Rd Pt Pb X} (h : Ctx Γ P B S q s rd c')
include h
theorem advance_ok {i} (m : i ∈ honest P.cor q.W) {τ vs o} (d : det τ (Γ.next q.a q.p q.m vs) = some o) (al n lg) :
    ∃ ph lg', lg ⊆ lg' ∧ Waits q vs (o.map (Late.rq Γ q vs)) i ph lg' ∧ ∀ G,
      ((advance Γ i q.a q.p q.W q.m vs).run (lo B cap uY S) (((⟨c', lg, al⟩, n), s), τ)).E G = G (ph, (((⟨c', lg', al⟩, n), s), τ)) := by
  cases o with
  | none => exact ⟨.done, lg, fun _ z => z, nofun, fun G => by simp only [advance, E_run_bind, lo_hash, Run.E_det d, E_ret]⟩
  | some φ =>
    have ok : B.cor i = false ∧ i ∈ (Late.rq Γ q vs φ).W ∧ B.Q (Late.rq Γ q vs φ).W ∧ B.adm (Late.rq Γ q vs φ).G (Late.rq Γ q vs φ).fn :=
      ⟨h.cor ▸ (mem_honest.1 m).2, (mem_honest.1 m).1, h.opens, all_det d (h.maps _ _ _ _) φ rfl⟩
    refine ⟨.wait q.p q.m vs (Late.rq Γ q vs φ), (i, Late.rq Γ q vs φ, φ (c'.val B.x0)) :: lg, fun _ z => List.mem_cons_of_mem _ z,
      fun r z => by cases z; exact ⟨rfl, _, List.mem_cons_self⟩, fun G => ?_⟩
    simp only [advance, E_run_bind, lo_hash, Run.E_det d, E_run_map]
    exact lo_opn cap uY h.still ok (h.has i m) h.full _
/-- The party i waits on an allowed request r whose value extends its list to vs (vs is empty when r is at round 0). -/
def Pre (Γ : Prg Pt Pb In Sl X O HX HY) (x0 : X) (q : Call Pt Pb In Sl O) (c' : Cache Pb X) (al : List (Pt × Req Pt (Lab Sl In) X O))
    (vs : List O) (i : Pt) (t : PSt Pt Pb In Sl X O) : Prop := ∃ vs0 r, t.ph (Γ.name q.a q.m) = .wait q.p q.m vs0 r ∧ r.W = q.W ∧
      (i, r) ∈ al ∧ (if r.lab.2.2 = 0 then [] else vs0 ++ [r.fn (c'.val x0)]) = vs
theorem one_next {i} (m : i ∈ honest P.cor q.W) {τ vs o} (d : det τ (Γ.next q.a q.p q.m vs) = some o) {al} (n) {t}
    (p : Pre Γ B.x0 q c' al vs i t) : One Γ P B cap uY S q (.next q.a q.m) vs (o.map (Late.rq Γ q vs)) s τ al n c' c' i t := fun lg => by
  obtain ⟨vs0, r, e, w, a, v⟩ := p
  obtain ⟨ph, lg', a1, a2, a3⟩ := advance_ok (cap := cap) (uY := uY) h m d al n lg
  exact ⟨ph, lg', a1, a2, fun G => by simp only [party, e, E_ask, lo_box, box, a, if_true, E_ret, E_run_map, w, v, a3]⟩
theorem one_begin {i} (m : i ∈ honest P.cor q.W) {τ al n c vs tgt} {t : PSt Pt Pb In Sl X O} (e : t.ph (Γ.name q.a q.m) = .idle)
    (a : Approved t.appr i q.W q.m) (hc : ld rd i (Γ.G q.a) c = c')
    (k : ∀ lg, ∃ ph lg', lg ⊆ lg' ∧ Waits q vs tgt i ph lg' ∧ ∀ G,
      ((if Γ.once then (opn i ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩).map
          fun _ => .wait q.p q.m [] ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩ else advance Γ i q.a q.p q.W q.m []).run
        (lo B cap uY S) (((⟨c', lg, al⟩, n), s), τ)).E G = G (ph, (((⟨c', lg', al⟩, n), s), τ))) :
    One Γ P B cap uY S q (.begin q.a q.m) vs tgt s τ al n c c' i t := fun lg => by
  obtain ⟨ph, lg', a1, a2, a3⟩ := k lg
  have c1 : P.ok q.W ∧ i ∈ q.W ∧ Approved t.appr i q.W q.m := ⟨h.ok, (mem_honest.1 m).1, a⟩
  exact ⟨ph, lg', a1, a2, fun G => by
    simp only [party, e, E_run_bind, lo_infos cap uY h.still _ _ _ _ _ _ (h.has i m), hc, h.pub, Option.bind_some, h.set,
      Option.map_some, if_pos c1, E_run_map, a3]⟩

theorem steps_ok {K : Nat} (hK : Within cap K) {ps0 : Ps Pt Pb In Sl X O} (G : List O × Table HX HY → Rat) (G' : _ → Rat)
    (hG : ∀ vs τ ps lg al n, Fr (Γ.name q.a q.m) ps0 ps → n ≤ K → G (vs, τ) ≤ G' (vs, (ps, (((⟨c', lg, al⟩, n), s), τ)))) :
    ∀ (j : Nat) (x vs ps c lg al n τ), Fr (Γ.name q.a q.m) ps0 ps → n + (honest P.cor q.W).length * j ≤ K → (j = 0 → c = c') →
      (∀ τ' o, det τ' (Γ.next q.a q.p q.m vs) = some o →
        (∀ i ∈ honest P.cor q.W, One Γ P B cap uY S q x vs (o.map (Late.rq Γ q vs)) s τ' al n c' c' i (ps i)) ∧
        ∀ i l, honest P.cor q.W = i :: l → One Γ P B cap uY S q x vs (o.map (Late.rq Γ q vs)) s τ' al n c c' i (ps i)) →
      ((Std.trace Γ q.a q.p q.m (c'.val B.x0) j vs).prog.run (lazy uY) τ).E G ≤
        ((steps Γ P.cor q j x vs).run (up Γ P B cap uY S) (ps, (((⟨c, lg, al⟩, n), s), τ))).E G'
  | 0, x, vs, ps, c, lg, al, n, τ, f, le, z, _ => by
    cases z rfl
    simp only [Std.trace, HP.prog, steps, E_ret]; exact hG _ _ _ _ _ _ f (by omega)
  | j + 1, x, vs, ps, c, lg, al, n, τ, f, le, _, one => by
    simp only [Std.trace, Std.prog_hbind, steps, E_run_bind, up_hash]
    refine Run.E_hp _ _ fun o τ' d _ => ?_
    obtain ⟨ps', lg', f', -, -, w, e⟩ := pass (honest P.cor q.W) ps c lg (h.nodup.filter _) (fun i m => (mem_honest.1 m).2) (one τ' o d).1 (by
      split
      · next y => exact absurd y h.some
      · next y => exact (one τ' o d).2 _ _ y)
    dsimp only
    rw [e, Nat.mul_succ] at *
    cases o with
    | none => simp only [HP.prog, E_ret]; exact hG _ _ _ _ _ _ (f.trans f') (by omega)
    | some φ =>
      simp only [E_run_bind]
      have dl := up_deliver Γ P B cap uY S ps' ⟨c', lg', al⟩ n s τ' (Late.rq Γ q vs φ) (by
        rw [h.cor]
        exact ⟨h.some, fun i m => (w i m _ rfl).2, fun k y => Nat.le_trans (by show n + (honest P.cor q.W).length ≤ K; omega) (hK k y)⟩)
      refine Rat.le_trans ?_ (le_of_eq' (dl _).symm)
      have nx : ∀ τ'' o', det τ'' (Γ.next q.a q.p q.m (vs ++ [φ (c'.val B.x0)])) = some o' → ∀ i ∈ honest P.cor q.W, _ :=
        fun τ'' o' d' i m => one_next (cap := cap) (uY := uY) (al := (honest B.cor q.W).map (·, Late.rq Γ q vs φ) ++ al) h m d'
          (n + (honest B.cor q.W).length) (t := ps' i) ⟨vs, _, (w i m _ rfl).1, rfl,
            List.mem_append_left _ (List.mem_map.2 ⟨i, h.cor ▸ m, rfl⟩), if_neg (Nat.succ_ne_zero _)⟩
      exact steps_ok hK G G' hG j _ _ ps' c' lg' _ _ τ' (f.trans f') (by show n + (honest B.cor q.W).length + _ ≤ K; rw [h.cor]; omega)
        (fun _ => rfl) fun τ'' o' d' => ⟨nx τ'' o' d', fun i l y => nx τ'' o' d' i (y ▸ List.mem_cons_self)⟩

theorem session_ok {ps : Ps Pt Pb In Sl X O} {c lg al n τ} {K : Nat} (hK : Within cap K)
    (le : n + (honest P.cor q.W).length * (q.d + 1) ≤ K) (pos : Γ.once = true ∨ 0 < q.d)
    (idle : ∀ i, (ps i).ph (Γ.name q.a q.m) = .idle) (ap : ∀ i ∈ honest P.cor q.W, Approved (ps i).appr i q.W q.m)
    (hc : ∀ i l, honest P.cor q.W = i :: l → c' = ld rd i (Γ.G q.a) c) (G : List O × Table HX HY → Rat) (G' : _ → Rat)
    (hG : ∀ vs τ ps' lg al n, Fr (Γ.name q.a q.m) ps ps' → n ≤ K → G (vs, τ) ≤ G' (vs, (ps', (((⟨c', lg, al⟩, n), s), τ)))) :
    ((Std.trace Γ q.a q.p q.m (c'.val B.x0) q.d []).prog.run (lazy uY) τ).E G ≤
      ((session Γ P.cor q).run (up Γ P B cap uY S) (ps, (((⟨c, lg, al⟩, n), s), τ))).E G' := by
  have f0 : Fr (Γ.name q.a q.m) ps ps := fun _ => ⟨rfl, fun _ _ => rfl⟩
  rw [Nat.mul_succ] at le
  unfold session
  by_cases o : Γ.once = true
  · rw [if_pos o]
    have b : ∀ i ∈ honest P.cor q.W, ∀ c, ld rd i (Γ.G q.a) c = c' → One Γ P B cap uY S q (.begin q.a q.m) []
        (some ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩) s τ al n c c' i (ps i) := fun i m c e =>
      one_begin h m (idle i) (ap i m) e fun lg => ⟨_, (i, ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩, Γ.o0) :: lg,
        fun _ z => List.mem_cons_of_mem _ z, fun r z => by cases z; exact ⟨rfl, _, List.mem_cons_self⟩, fun G => by
          rw [if_pos o, E_run_map]
          exact lo_opn cap uY h.still ⟨h.cor ▸ (mem_honest.1 m).2, (mem_honest.1 m).1, h.opens, h.echo⟩ (fun _ z => absurd z List.not_mem_nil)
            (fun _ z => absurd z List.not_mem_nil) _⟩
    obtain ⟨ps', lg', f', -, -, w, e⟩ := pass (honest P.cor q.W) ps c lg (h.nodup.filter _) (fun i m => (mem_honest.1 m).2)
      (fun i m => b i m c' (ld_same h.full)) (by
        split
        · next y => exact absurd y h.some
        · next y => exact b _ (y ▸ List.mem_cons_self) c (hc _ _ y).symm)
    simp only [E_run_bind, e]
    have dl := up_deliver Γ P B cap uY S ps' ⟨c', lg', al⟩ n s τ ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩ (by
      rw [h.cor]
      exact ⟨h.some, fun i m => (w i m _ rfl).2, fun k y => Nat.le_trans (by show n + (honest P.cor q.W).length ≤ K; omega) (hK k y)⟩)
    refine Rat.le_trans ?_ (le_of_eq' (dl _).symm)
    have nx : ∀ τ'' o', det τ'' (Γ.next q.a q.p q.m []) = some o' → ∀ i ∈ honest P.cor q.W, _ :=
      fun τ'' o' d' i m => one_next (cap := cap) (uY := uY)
        (al := (honest B.cor q.W).map (·, ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩) ++ al) h m d'
        (n + (honest B.cor q.W).length) (t := ps' i) ⟨[], _, (w i m _ rfl).1, rfl,
          List.mem_append_left _ (List.mem_map.2 ⟨i, h.cor ▸ m, rfl⟩), if_pos rfl⟩
    exact steps_ok h hK G G' hG q.d _ _ ps' c' lg' _ _ τ f' (by show n + (honest B.cor q.W).length + _ ≤ K; rw [h.cor]; omega)
      (fun _ => rfl) fun τ'' o' d' => ⟨nx τ'' o' d', fun i l y => nx τ'' o' d' i (y ▸ List.mem_cons_self)⟩
  · rw [if_neg o]
    have b : ∀ τ' o', det τ' (Γ.next q.a q.p q.m []) = some o' → ∀ i ∈ honest P.cor q.W, ∀ c, ld rd i (Γ.G q.a) c = c' →
        One Γ P B cap uY S q (.begin q.a q.m) [] (o'.map (Late.rq Γ q [])) s τ' al n c c' i (ps i) := fun τ' o' d i m c e =>
      one_begin h m (idle i) (ap i m) e fun lg => by rw [if_neg o]; exact advance_ok h m d al n lg
    exact steps_ok h hK G G' hG q.d _ _ ps c lg al n τ f0 (by omega) (fun z => by have := pos.resolve_left o; omega)
      fun τ' o' d => ⟨fun i m => b τ' o' d i m c' (ld_same h.full), fun i l y => b τ' o' d i (y ▸ List.mem_cons_self) c (hc _ _ y).symm⟩

end Frm.Arr.Echo
