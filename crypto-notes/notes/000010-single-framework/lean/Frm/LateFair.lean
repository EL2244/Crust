import Frm.StdGen
import Frm.LateMoves
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Arr (fair Call Rule Within Still sessions auto ASt)
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {cap : Option Nat} {uY : List HY}
  {S : Src Pt Pb X A C} {d : Dl Pt (Lab Sl In) X O} {c c1 : Cache Pb X} {lg : Lg Pt In Sl X O} {al : Al Pt In Sl X O} {n : Nat}
  {s : S.σ} {τ : Table HX HY} {f : Pt × Nat → Option (Pb × X)} {ap : Pt → List (Appr Pt In)} {ps : Procs Pt Pb In Sl X O}
  {q : Call Pt Pb In Sl O} {l : List (Appr Pt In)}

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

variable (hc : B.cor = P.cor) (hf : ∀ q, S.hon s q = .pure (f q, s)) (hA : Admits Γ B) (fit : Fits Γ q P Z B l)
  (ne : honest B.cor q.V ≠ []) (has : ∀ i ∈ honest B.cor q.V, ∀ g ∈ Γ.G q.a, (f (i, g)).isSome) (hp : pubs c1 (Γ.G q.a) = some q.p)
include hf hA fit has hp in
theorem ready_next {vs0 vs} {r : Req Pt (Lab Sl In) X O} (h0 : ∀ i ∈ honest B.cor q.V, ps (i, 0) (Γ.name q.a q.m) = .wait q.p q.m vs0 r)
    (h3 : r.W = q.W) (h4 : (if r.lab.2.2 = 0 then [] else vs0 ++ [r.fn (c1.val B.x0)]) = vs) :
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
        (ready_next hf hA fit has hp (r := rq Γ q vs φ) v1 rfl (if_neg (Nat.succ_ne_zero _))) (by omega) hs'
include hc hf hA fit ne hp in
theorem session_le (F : List O × Table HX HY → Rat) (F' : List O × FS Pt Pb In Sl X O HX HY S.σ → Rat) (N : Nat)
    (hN : Within cap N) (hF : ∀ vs τ ps' d lg al n, n ≤ N → (∀ i nm, nm ≠ Γ.name q.a q.m → ps' (i, 0) nm = ps (i, 0) nm) →
      F (vs, τ) ≤ F' (vs, ((ap, ps'), ((d, ((⟨c1, lg, al⟩, n), s)), τ)))) (hl : la f (Γ.G q.a) (honest B.cor q.V) c = (true, c1))
    (idle : ∀ i, ps (i, 0) (Γ.name q.a q.m) = .idle) (hap : ∀ i, ap i = l.filter (·.1 = i))
    (hn : n + (honest B.cor q.V).length * (q.d + 1) ≤ N) :
    ((Std.trace Γ q.a q.p q.m (c1.val B.x0) q.d []).prog.run (lazy uY) τ).E F ≤
      ((session Γ B.cor q).run (fad Γ P Z B cap uY S) ((ap, ps), ((d, ((⟨c, lg, al⟩, n), s)), τ))).E F' := by
  have has := (la_true hl).2
  rw [Nat.mul_succ] at hn
  have beg := fun (τ : Table HX HY) i (m : i ∈ honest B.cor q.V) c c' (e : ra f i (Γ.G q.a) c = (true, c')) (k : CExt c' c1) =>
    moves_begin (Z := Z) (P := P) (cap := cap) (uY := uY) (d := d) (al := al) (n := n) (τ := τ) (ap := ap) hf hA (mem_honest.1 m).2
      (fit.sub (mem_honest.1 m).1) fit.opens e (by
        obtain ⟨p, z⟩ := pubs_full fun g z => ((ra_true e).2 g z).2
        rw [z, ← Run.pubs_mono k z, hp])
      ⟨fit.use, fit.ok, fit.sub (mem_honest.1 m).1, by
        rw [hap]
        exact (fit.appr i (mem_honest.1 m).1 (hc ▸ (mem_honest.1 m).2)).imp (fun z => List.mem_filter.2 ⟨z, by simp⟩)
          fun z => ⟨z.1, List.mem_filter.2 ⟨z.2, by simp⟩⟩⟩
  rw [session]
  cases ho : Γ.once with
  | false =>
    rw [if_neg nofun]
    exact rounds_le hc hf hA fit ne has hp F F' ps N hN hF _ _ _ _ _ _ _ _ _ _ (fun z => absurd fit.pos (by omega))
      ⟨.idle, fun _ => True, fun i _ => idle i, trivial, hl, fun τ o at' i m c c' _ e k => ⟨(beg τ i m c c' e k).2 ho o at', trivial⟩⟩
      (by omega) fun _ _ _ => rfl
  | true =>
    obtain ⟨ps', lg', v1, v2, -, -, v5, v6⟩ := E_each (K := fun _ => True) (lg := lg) (l := honest B.cor q.V) (fit.nodup.filter _)
      (fun i m => hc ▸ (mem_honest.1 m).2) (fun i _ => idle i) trivial hl fun i m c c' _ e k => ⟨(beg τ i m c c' e k).1 ho, trivial⟩
    rw [if_pos rfl, E_run_bind, turn, v6, E_run_bind, E_deliver (r := echo Γ q.a q.W q.m) fit ne rfl (fun j m => v5 j m _ rfl)
      fun z e => by have := hN z e; omega]
    exact rounds_le hc hf hA fit ne has hp F F' ps N hN hF _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)
      (ready_next hf hA fit has hp (r := echo Γ q.a q.W q.m) v1 rfl (if_pos rfl)) (by omega) v2

def Same {σ : Type} (I : σ → Prop) (a : ASt Pt Pb In Sl X × (σ × Table HX HY)) (b : Unit × FS Pt Pb In Sl X O HX HY σ) : Prop :=
  I a.2.1 ∧ ∃ ps d lg al n, b.2 = ((fun i => a.1.appr.filter (·.1 = i), ps), ((d, ((⟨a.1.c, lg, al⟩, n), a.2.1)), a.2.2)) ∧
    n ≤ a.1.spent ∧ ∀ nm, nm ∉ a.1.used → ∀ i, ps (i, 0) nm = .idle
theorem still_fn {I : S.σ → Prop} (h : ∀ s q, I s → ∃ o, S.hon s q = .pure (o, s)) (i : I s) :
    ∃ f : Pt × Nat → Option (Pb × X), ∀ q, S.hon s q = .pure (f q, s) := ⟨fun q => choose (h s q i), fun q => choose_spec (h s q i)⟩

section
variable {I : S.σ → Prop} {ρ : Rule Pt Pb In Sl O} {e : ASt Pt Pb In Sl X} (i : I s)
  (h : n ≤ e.spent ∧ ∀ nm, nm ∉ e.used → ∀ i, ps (i, 0) nm = .idle)
include hf i h in
theorem hon_same (z) (F : SB Pb HY × (ASt Pt Pb In Sl X × (S.σ × Table HX HY)) → Rat)
    (F' : SB Pb HY × (Unit × FS Pt Pb In Sl X O HX HY S.σ) → Rat) (hF : ∀ a t t', Same I t t' → F (a, t) ≤ F' (a, t')) :
    ((((auto Γ B.cor ρ B.x0).hon e z).run (Sum.low S uY) (s, τ)).E fun r => F (r.1.1, (r.1.2, r.2))) ≤
      (((run Γ P Z).hon (fun i => e.appr.filter (·.1 = i), ps) z).run (pst Z B ρ.cap uY S) ((d, ((⟨e.c, lg, al⟩, n), s)), τ)).E
        fun r => F' (r.1.1, ((), (r.1.2, r.2))) := by
  cases z with
  | hash x =>
    simp only [auto, run, E_run_map, low_inR, pst_hash]
    exact E_mono _ fun r => hF _ (e, (s, r.2)) _ ⟨i, ps, d, lg, al, n, rfl, h⟩
  | approve x =>
    simp only [auto, run, E_ret]
    refine hF _ _ _ ⟨i, ps, d, lg, al, n, ?_, h⟩
    have : put (fun i => e.appr.filter (·.1 = i)) x.1 (x :: e.appr.filter (·.1 = x.1)) = fun i => (x :: e.appr).filter (·.1 = i) :=
      funext fun i => by
        unfold put; split
        · next c => subst c; simp
        · next c => simp [Ne.symm c]
    rw [this]
  | key j =>
    simp only [auto, run, E_run_map, low_inL, E_ask, E_ret]
    rw [pst_box _ (.info j 0) (.info j 0) rfl]
    simp only [box, E_run_map, E_one hf]
    cases f (j, 0) <;> exact hF _ _ _ ⟨i, ps, d, lg, al, n, rfl, h⟩
include hc hf hA i h in
theorem call_same (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l) (q)
    (F : (List O ⊕ (C ⊕ HY)) × (ASt Pt Pb In Sl X × (S.σ × Table HX HY)) → Rat)
    (F' : (List O ⊕ (C ⊕ HY)) × (Unit × FS Pt Pb In Sl X O HX HY S.σ) → Rat) (hF : ∀ a t t', Same I t t' → F (a, t) ≤ F' (a, t'))
    (h0 : ∀ r, 0 ≤ F' r) :
    ((((auto Γ B.cor ρ B.x0).net e q).run (Sum.low S uY) (s, τ)).E fun r => F (.inl r.1.1, (r.1.2, r.2))) ≤
      ((session Γ B.cor q).run (fad Γ P Z B ρ.cap uY S) ((fun i => e.appr.filter (·.1 = i), ps), ((d, ((⟨e.c, lg, al⟩, n), s)), τ))).E
        fun r => F' (.inl r.1, ((), r.2)) := by
  simp only [auto]; split
  · next g =>
    rw [E_run_bind, low_inL, E_la hf]; dsimp only; split
    · next k =>
      simp only [E_run_bind, low_inR]
      refine session_le hc hf hA (hρ q _ g.2.2.1) g.2.1 k.2 _ _ _ g.2.2.2 (fun vs τ' ps' d lg al n' hn hs => ?_)
        (Prod.ext k.1 rfl) (h.2 _ g.1) (fun _ => rfl) (Nat.add_le_add_right h.1 _)
      dsimp only; split
      · rw [E_ret]
        exact hF _ _ _ ⟨i, ps', d, lg, al, n', rfl, hn, fun nm m j => (hs j nm fun z => m (z ▸ List.mem_cons_self)).trans
          (h.2 nm (fun z => m (List.mem_cons_of_mem _ z)) j)⟩
      · rw [E_run_fail]; exact h0 _
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
end

theorem complete (hc : B.cor = P.cor) (hA : Admits Γ B) (hS : Still S) {ρ : Rule Pt Pb In Sl O}
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l) :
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
    exact le2 (E_wrap (auto Γ B.cor ρ B.x0).hon (Sum.low S uY) e (s, τ) z F)
      ((E_map _ (wrap (run Γ P Z).hon (pst Z B ρ.cap uY S) _ z) _).trans (E_wrap _ _ _ _ _ _)) (hon_same hf i h z F F' hF)
  · dsimp only at hb i h; subst hb
    obtain ⟨f, hf⟩ := still_fn ih i
    refine Rat.le_trans ?_ (le_of_eq' (E_wrap (net Γ B.cor A C).step (fad Γ P Z B ρ.cap uY S) () _ z F').symm)
    rcases z with q | a | x
    · exact le2 (on_advL (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) e (s, τ) q F) (E_run_map _ _ _ _ _)
        (call_same hc hf hA i h hρ q F F' hF h0)
    · exact le2 ((on_advR (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) e (s, τ) _ F).trans (padv_l S (oracle uY) s τ a _))
        ((E_run_map _ _ _ _ _).trans ((fad_src (call a) _ _ _).trans (E_call _ _ _ _)))
        (E_mono_supp fun r hr => hF _ (e, (r.2, τ)) _ ⟨ia s a r i hr, ps, d, lg, al, n, rfl, h⟩)
    · exact le2 ((on_advR (S.par (oracle uY)) (auto Γ B.cor ρ B.x0) e (s, τ) _ F).trans (padv_r S (oracle uY) s τ x _))
        ((E_run_map _ _ _ _ _).trans ((fad_hash (call x) _ _ _).trans (E_call _ _ _ _)))
        (E_mono _ fun r => hF _ (e, (s, r.2)) _ ⟨i, ps, d, lg, al, n, rfl, h⟩)

/-- **Completeness of late signer sets and quorums.** With a network that delivers to the honest members of a quorum, and
activates no other party, the parties return what the machine for whole sessions returns. -/
theorem late_complete (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor)
    (hA : Admits Γ B) (uY : List HY) (S : Src Pt Pb X A C) (hS : Still S) (ρ : Rule Pt Pb In Sl O)
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S) (net Γ P.cor A C) (scheme Γ P Z uY ((fair B Z.quo ρ.cap).on S)) :=
  hc ▸ complete hc hA hS hρ

end Frm.Late
