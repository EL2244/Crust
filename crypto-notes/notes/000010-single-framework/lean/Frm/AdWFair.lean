import Frm.ArrRunEchoMain
import Frm.AdW
namespace Frm.Ad.W.Fair
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Arr (fair Call Rule Within Still sessions auto ASt)
open Frm.Arr.Echo
open Frm.Sum (low E_lowL E_lowR)
variable {Pt Pb In Sl X O HX HY A C α : Type}

/-- **The network that runs sessions with no echo**: d rounds, in each of which the honest members step and the value is delivered. -/
def net (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (A C : Type) :
    Simu (Call Pt Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY)) (NA Pt In Sl X O HX A) (NC O HY C) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl q => (steps Γ cor q q.d (.begin q.a q.m) []).map fun vs => (.inl vs, ())
    | .inr (.inl a) => (inR (inL (inR (call a)))).map fun c => (.inr (.inl c), ())
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), ())
/-- The slot names the allowed set W, all of W takes part, its honest members approved the input, and the maps may open. -/
structure May (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (q : Call Pt Pb In Sl O) (l : List (Appr Pt In)) : Prop where
  all : q.V = q.W
  set : Γ.W q.a q.p = some q.W
  nodup : q.W.Nodup
  ok : P.ok q.W
  opens : B.Q q.W
  appr : ∀ i ∈ q.W, P.cor i = false → Approved l i q.W q.m
  maps : ∀ vs, Key.HP.All (fun o => ∀ φ, o = some φ → B.adm (Γ.G q.a) φ) (Γ.next q.a q.p q.m vs)
  pos : 0 < q.d

section
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY) (S : Src Pt Pb X A C)
noncomputable def up : Step (Ps Pt Pb In Sl X O × Lo In Sl O HX HY S) (NA Pt In Sl X O HX A) (NC O HY C) :=
  (scheme Γ P uY ((fair B Late.whole cap).on S)).adv
theorem up_act (ps : Ps Pt Pb In Sl X O) (z) {i : Pt} (h : P.cor i = false) (x G) : (up Γ P B cap uY S (ps, z) (.inl (i, x))).E G =
    ((party Γ P.ok i (ps i) x).run (lo B cap uY S) z).E fun r => G (.inl (), (put ps i r.1, r.2)) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  simp only [run, h, Bool.false_eq_true, if_false]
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
    (Late.on_advR _ (run Γ P) _ _ _ _).trans ((padv_l _ (oracle uY) _ _ _ _).trans (Late.on_advR S (fair B Late.whole cap) _ _ _ _))
  simp only [inR, inL, call, E_ask, k, E_ret]
theorem up_deliver (ps : Ps Pt Pb In Sl X O) (b : Bx Pt Pb In Sl X O) (n s) (τ : Table HX HY) (r : Req Pt (Lab Sl In) X O)
    (h : honest B.cor r.W ≠ [] ∧ (∀ j ∈ honest B.cor r.W, b.Asked j r) ∧ Within cap (n + (honest B.cor r.W).length)) (G) :
    ((deliver r).run (up Γ P B cap uY S) (ps, (((b, n), s), τ))).E G = G (r.fn (b.c.val B.x0),
      (ps, ((({ b with allowed := (honest B.cor r.W).map (·, r) ++ b.allowed }, n + (honest B.cor r.W).length), s), τ))) := by
  have k : ∀ G, (up Γ P B cap uY S (ps, (((b, n), s), τ)) (.inr (.inl (.inl (r, r.W))))).E G =
      (((fair B Late.whole cap).net (b, n) (r, r.W)).run S.hon s).E fun x => G (.inr (.inl (.inl x.1.1)), (ps, ((x.1.2, x.2), τ))) :=
    fun G => (Late.on_advR _ (run Γ P) _ _ _ _).trans ((padv_l _ (oracle uY) _ _ _ _).trans (Late.on_advL S (fair B Late.whole cap) _ _ _ _))
  have c : r.W ⊆ r.W ∧ Late.whole r.W r.W ∧ honest B.cor r.W ≠ [] ∧ (∀ j ∈ honest B.cor r.W, b.Asked j r) ∧
      Within cap (n + (honest B.cor r.W).length) := ⟨fun _ m => m, rfl, h⟩
  simp only [deliver, inR, inL, call, E_ask, k, fair, if_pos c, E_ret]

/-- One activation of i on the cache c, for any log lg, leads to the cache c' and a larger log lg', in which i waits for tgt. -/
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
    (s : S.σ) (rd : Arr.Echo.Rd Pt Pb X) (c' : Cache Pb X) : Prop where
  cor : B.cor = P.cor
  maps : ∀ vs, Key.HP.All (fun o => ∀ φ, o = some φ → B.adm (Γ.G q.a) φ) (Γ.next q.a q.p q.m vs)
  still : ∀ q, S.hon s q = .pure (rd q, s)
  has : ∀ i ∈ honest P.cor q.W, Has rd i (Γ.G q.a)
  full : ∀ g ∈ Γ.G q.a, (c' g).isSome
  pub : pubs c' (Γ.G q.a) = some q.p
  set : Γ.W q.a q.p = some q.W
  nodup : q.W.Nodup
  ok : P.ok q.W
  opens : B.Q q.W
  some : honest P.cor q.W ≠ []
variable {rd : Arr.Echo.Rd Pt Pb X} (h : Ctx Γ P B S q s rd c')
include h
theorem advance_ok {i} (m : i ∈ honest P.cor q.W) {τ vs o} (d : det τ (Γ.next q.a q.p q.m vs) = some o) (al n lg) :
    ∃ ph lg', lg ⊆ lg' ∧ Waits q vs (o.map (Late.rq Γ q vs)) i ph lg' ∧ ∀ G,
      ((advance Γ i q.a q.p q.W q.m vs).run (lo B cap uY S) (((⟨c', lg, al⟩, n), s), τ)).E G = G (ph, (((⟨c', lg', al⟩, n), s), τ)) := by
  cases o with
  | none => exact ⟨.done, lg, fun _ z => z, nofun, fun G => by simp only [advance, E_run_bind, lo_hash, Run.E_det d, E_ret]⟩
  | some φ =>
    have ok : B.cor i = false ∧ i ∈ (Late.rq Γ q vs φ).W ∧ B.Q (Late.rq Γ q vs φ).W ∧ B.adm (Late.rq Γ q vs φ).G (Late.rq Γ q vs φ).fn :=
      ⟨h.cor ▸ (mem_honest.1 m).2, (mem_honest.1 m).1, h.opens, all_det d (h.maps _) φ rfl⟩
    refine ⟨.wait q.p q.m vs (Late.rq Γ q vs φ), (i, Late.rq Γ q vs φ, φ (c'.val B.x0)) :: lg, fun _ z => List.mem_cons_of_mem _ z,
      fun r z => by cases z; exact ⟨rfl, _, List.mem_cons_self⟩, fun G => ?_⟩
    simp only [advance, E_run_bind, lo_hash, Run.E_det d, E_run_map]
    exact lo_opn cap uY h.still ok (h.has i m) h.full _
theorem one_next {i} (m : i ∈ honest P.cor q.W) {τ vs o} (d : det τ (Γ.next q.a q.p q.m vs) = some o) {al} (n) {t : PSt Pt Pb In Sl X O}
    (p : ∃ vs0 r, t.ph (Γ.name q.a q.m) = .wait q.p q.m vs0 r ∧ r.W = q.W ∧ (i, r) ∈ al ∧ vs0 ++ [r.fn (c'.val B.x0)] = vs) :
    One Γ P B cap uY S q (.next q.a q.m) vs (o.map (Late.rq Γ q vs)) s τ al n c' c' i t := fun lg => by
  obtain ⟨vs0, r, e, w, a, v⟩ := p
  obtain ⟨ph, lg', a1, a2, a3⟩ := advance_ok (cap := cap) (uY := uY) h m d al n lg
  exact ⟨ph, lg', a1, a2, fun G => by
    simp only [party, pstep, Run.nmOf, e, E_ask, lo_box, Frm.box, a, if_true, E_ret, E_run_map, w, v, a3]⟩
theorem one_begin {i} (m : i ∈ honest P.cor q.W) {τ o} (d : det τ (Γ.next q.a q.p q.m []) = some o) {al n c} {t : PSt Pt Pb In Sl X O}
    (e : t.ph (Γ.name q.a q.m) = .idle) (a : Approved t.appr i q.W q.m) (hc : ld rd i (Γ.G q.a) c = c') :
    One Γ P B cap uY S q (.begin q.a q.m) [] (o.map (Late.rq Γ q [])) s τ al n c c' i t := fun lg => by
  obtain ⟨ph, lg', a1, a2, a3⟩ := advance_ok (cap := cap) (uY := uY) h m d al n lg
  have c1 : P.ok q.W ∧ i ∈ q.W ∧ Approved t.appr i q.W q.m := ⟨h.ok, (mem_honest.1 m).1, a⟩
  exact ⟨ph, lg', a1, a2, fun G => by
    simp only [party, pstep, Run.nmOf, e, E_run_bind, lo_infos cap uY h.still _ _ _ _ _ _ (h.has i m), hc, h.pub, Option.bind_some,
      h.set, Option.map_some, if_pos c1, E_run_map, a3]⟩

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
            List.mem_append_left _ (List.mem_map.2 ⟨i, h.cor ▸ m, rfl⟩), rfl⟩
      exact steps_ok hK G G' hG j _ _ ps' c' lg' _ _ τ' (f.trans f') (by show n + (honest B.cor q.W).length + _ ≤ K; rw [h.cor]; omega)
        (fun _ => rfl) fun τ'' o' d' => ⟨nx τ'' o' d', fun i l y => nx τ'' o' d' i (y ▸ List.mem_cons_self)⟩

theorem session_ok {ps : Ps Pt Pb In Sl X O} {c lg al n τ} {K : Nat} (hK : Within cap K)
    (le : n + (honest P.cor q.W).length * (q.d + 1) ≤ K) (pos : 0 < q.d)
    (idle : ∀ i, (ps i).ph (Γ.name q.a q.m) = .idle) (ap : ∀ i ∈ honest P.cor q.W, Approved (ps i).appr i q.W q.m)
    (hc : ∀ i l, honest P.cor q.W = i :: l → c' = ld rd i (Γ.G q.a) c) (G : List O × Table HX HY → Rat) (G' : _ → Rat)
    (hG : ∀ vs τ ps' lg al n, Fr (Γ.name q.a q.m) ps ps' → n ≤ K → G (vs, τ) ≤ G' (vs, (ps', (((⟨c', lg, al⟩, n), s), τ)))) :
    ((Std.trace Γ q.a q.p q.m (c'.val B.x0) q.d []).prog.run (lazy uY) τ).E G ≤
      ((steps Γ P.cor q q.d (.begin q.a q.m) []).run (up Γ P B cap uY S) (ps, (((⟨c, lg, al⟩, n), s), τ))).E G' := by
  rw [Nat.mul_succ] at le
  exact steps_ok h hK G G' hG q.d _ _ ps c lg al n τ (fun _ => ⟨rfl, fun _ _ => rfl⟩) (by omega) (fun z => by omega) fun τ' o' d =>
    ⟨fun i m => one_begin h m d (idle i) (ap i m) (ld_same h.full), fun i l y =>
      one_begin h (y ▸ List.mem_cons_self) d (idle i) (ap i (y ▸ List.mem_cons_self)) (hc _ _ y).symm⟩
end

variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {ρ : Rule Pt Pb In Sl O} {uY : List HY} {S : Src Pt Pb X A C}
section
variable {I : S.σ → Prop} (iH : ∀ s q, I s → ∃ o, S.hon s q = .pure (o, s)) {t : ASt Pt Pb In Sl X} {s' : S.σ} {τ' : Table HX HY}
  {ps : Ps Pt Pb In Sl X O} {lg al n} (h : Rel I (t, s', τ') ((), ps, (((⟨t.c, lg, al⟩, n), s'), τ')))
include iH h
theorem rel_call (hc : B.cor = P.cor) (hρ : ∀ q l, ρ.may q l → May Γ P B q l)
    (q) (f : List O × U In Sl HX HY S → Rat) (f' : List O × V In Sl O HX HY S → Rat)
    (hf : ∀ a t t', Rel I t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (((aN Γ P.cor ρ B.x0 t q).run (low S uY) (s', τ')).E fun r => f (r.1.1, r.1.2, r.2)) ≤
      ((steps Γ P.cor q q.d (.begin q.a q.m) []).run (up Γ P B ρ.cap uY S) (ps, (((⟨t.c, lg, al⟩, n), s'), τ'))).E fun r => f' (r.1, (), r.2) := by
  simp only [aN, auto]
  split
  · next y =>
    obtain ⟨y1, y2, y3, y4⟩ := y
    have M := hρ q _ y3
    have hs : ∀ z, S.hon s' z = .pure ((fun z => choose (iH s' z h.ok)) z, s') := fun z => choose_spec (iH s' z h.ok)
    obtain ⟨b, c', e, k⟩ := E_loadAll hs (Γ.G q.a) (honest P.cor q.V) t.c
    rw [M.all] at y2 y4 e k
    simp only [E_run_bind, E_lowL, M.all, e]
    split
    · next z =>
      obtain ⟨i, l, hl⟩ := List.exists_cons_of_ne_nil y2
      have k := k z.1
      have cx : Ctx Γ P B S q s' _ c' := ⟨hc, M.maps, hs, k.1, by
        rw [k.2.2 i l hl]; exact ld_full _ (k.1 i (hl ▸ List.mem_cons_self)), z.2, M.set, M.nodup, M.ok, M.opens, y2⟩
      simp only [E_run_bind, E_lowR]
      refine session_ok cx y4 (Nat.add_le_add_right h.n _) M.pos (h.idle _ y1) (fun j m =>
        (M.appr j (mem_honest.1 m).1 (mem_honest.1 m).2).imp (h.appr _) (h.appr _)) k.2.2 _ _ fun vs τ ps' lg al n fr le => ?_
      dsimp only
      split
      · rw [E_ret]
        refine hf _ _ _ ⟨rfl, rfl, rfl, h.ok, fun a m => ?_, fun k m i => ?_, le⟩
        · exact (fr a.1).1 ▸ h.appr a m
        · exact ((fr i).2 k fun z => m (z ▸ List.mem_cons_self)).trans (h.idle k (fun z => m (List.mem_cons_of_mem _ z)) i)
      · rw [E_run_fail]; exact h0 _
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
end

/-- **Sessions with no echo complete.** Over values behind a network that delivers, the network net obtains the values of every
session that the one machine runs. -/
theorem complete (hc : B.cor = P.cor) (hS : Still S) (hρ : ∀ q l, ρ.may q l → May Γ P B q l) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S) (net Γ P.cor A C) (scheme Γ P uY ((fair B Late.whole ρ.cap).on S)) := by
  obtain ⟨I, i0, iA, iH⟩ := hS
  refine Le.of_sim (R := sessions Γ P.cor ρ B.x0 uY S) (R' := (net Γ P.cor A C).on (scheme Γ P uY ((fair B Late.whole ρ.cap).on S)))
    (Rel I) (fun f f' hf _ => ?_) (fun u v q h f f' hf _ => ?_) fun u v q h f f' hf h0 => ?_
  · exact Rat.le_trans (le_of_eq' ((Late.on_init _ (auto Γ P.cor ρ B.x0) f).trans (ora_init S uY _))) (Rat.le_trans
      (E_mono_supp fun s hs => hf _ _ ⟨rfl, rfl, rfl, i0 s hs, nofun, fun _ _ _ => rfl, Nat.le_refl _⟩)
      (le_of_eq' ((Late.simu_init _ (net Γ P.cor A C) f').trans ((Late.on_init _ (run Γ P) _).trans ((ora_init _ uY _).trans
        (Late.on_init S (fair B Late.whole ρ.cap) _)))).symm))
  · obtain ⟨t, s, τ⟩ := u
    obtain ⟨⟨⟩, ps, ⟨⟨⟨c, lg, al⟩, n⟩, s'⟩, τ'⟩ := v
    obtain rfl : c = t.c := h.c
    obtain rfl : s' = s := h.s
    obtain rfl : τ' = τ := h.τ
    exact Rat.le_trans (le_of_eq' (on_hon (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') q f)) (Rat.le_trans (rel_hon iH h q f f' hf)
      (le_of_eq' ((sim_hon _ (net Γ P.cor A C) () _ q f').trans (on_hon _ (run Γ P) ps _ q _)).symm))
  · obtain ⟨t, s, τ⟩ := u
    obtain ⟨⟨⟩, ps, ⟨⟨⟨c, lg, al⟩, n⟩, s'⟩, τ'⟩ := v
    obtain rfl : c = t.c := h.c
    obtain rfl : s' = s := h.s
    obtain rfl : τ' = τ := h.τ
    refine Rat.le_trans ?_ (le_of_eq' (sim_adv _ (net Γ P.cor A C) () _ q f').symm)
    rcases q with q | a | x
    · exact Rat.le_trans (le_of_eq' (Late.on_advL (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') q f))
        (Rat.le_trans (rel_call iH h hc hρ q (fun r => f (.inl r.1, r.2)) (fun r => f' (.inl r.1, r.2))
          (fun a => hf (.inl a)) fun _ => h0 _) (le_of_eq' (E_run_map (up Γ P B ρ.cap uY S) (steps Γ P.cor q q.d (.begin q.a q.m) [])
            (fun vs => (Sum.inl vs, ())) _ fun r => f' (r.1.1, r.1.2, r.2)).symm))
    · refine Rat.le_trans (le_of_eq' ((Late.on_advR (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') _ f).trans (padv_l S _ _ _ _ _))) (Rat.le_trans ?_
        (le_of_eq' ((E_run_map (up Γ P B ρ.cap uY S) (inR (inL (inR (call a)))) (fun c => (Sum.inr (Sum.inl c), ())) _
          fun r => f' (r.1.1, r.1.2, r.2)).trans (up_src ..)).symm))
      exact E_mono_supp fun r hr => hf (.inr (.inl r.1)) _ _ ⟨rfl, rfl, rfl, iA _ _ r h.ok hr, h.appr, h.idle, h.n⟩
    · refine Rat.le_trans (le_of_eq' ((Late.on_advR (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') _ f).trans (padv_r S _ _ _ _ _))) (Rat.le_trans ?_
        (le_of_eq' ((E_run_map (up Γ P B ρ.cap uY S) (inR (inR (call x))) (fun c => (Sum.inr (Sum.inr c), ())) _
          fun r => f' (r.1.1, r.1.2, r.2)).trans ((up_hash ..).trans (E_call ..))).symm))
      exact E_mono _ fun r => hf (.inr (.inr r.1)) _ _ ⟨rfl, rfl, rfl, h.ok, h.appr, h.idle, h.n⟩

/-- The network on an MPC layer whose values ν delivers. -/
def netOn {A' C' : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool)
    (ν : Simu ((Req Pt (Lab Sl In) X O × List Pt) ⊕ A) (O ⊕ C) A' C') :=
  (net Γ cor A C).comp ((ν.left HX HY).right (Pt × Act Sl In) Unit)
/-- **Sessions with no echo complete on any MPC layer that realizes the fair network within δ.** -/
theorem complete_on {A' C' : Type} {δ : Rat} (hc : B.cor = P.cor) (hS : Still S) (hρ : ∀ q l, ρ.may q l → May Γ P B q l)
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {ν} (h : Realizes δ ((fair B Late.whole ρ.cap).on S) ν R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S) (netOn Γ P.cor ν) (scheme Γ P uY R) :=
  ((complete hc hS hρ).trans ((h.parL (oracle uY)).under (run Γ P))).mono (le_of_eq' (Rat.zero_add δ))

end Frm.Ad.W.Fair
