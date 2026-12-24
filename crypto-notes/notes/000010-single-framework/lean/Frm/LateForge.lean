import Frm.LateRound
import Frm.LateStdRun
import Frm.LateExact
import Frm.SigFit
namespace Frm.Late.Forge
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig
open Frm.Sum (inTurn)
open Frm.Std (stdSrc)
open Frm.Mod (smul)
variable {K X Y In HX HY Pt A' C' α : Type} [Field K] [Mod K X] [Mod K Y] (G : Sigma K X Y In HX HY) (P : Pol Pt) (Z : Par Pt) (g : Nat)

abbrev FP (Pt In X Y HX HY α : Type) := NP Pt In Nat X (Y × X) HX HY (Std.SA Pt) (Pub Pt Y ⊕ Bool) α
/-- A session on slot g with the quorum V of W. It returns the challenge and the response, which party i asks for. -/
noncomputable def session (y : Y) (W V : List Pt) (i : Pt) (m : In) (n : Pt → Nat) : FP Pt In X Y HX HY (K × X) :=
  (inTurn (start g W m n) (honest P.cor V)).bind fun _ => (inTurn (move g V m n (echo (late G) g W m)) (honest P.cor V)).bind fun _ =>
  (last (0, 0)).bind fun R => (hash (G.enc y R.1 m)).bind fun h =>
  (inTurn (move g V m n ⟨(g, m, 1), W, [0, g + 1], fun v => (G.φ (v (g + 1)), 0)⟩) [i]).bind fun _ =>
  (last (0, 0)).map fun z => (G.chal h, z.2)
/-- Two sessions on one nonce, the key from the two responses, and a signature on m₂. In the second session resettable parties run
a new process. -/
noncomputable def attack (W V W' V' : List Pt) (i i' : Pt) (m₀ m₁ m₂ : In) : List (Pub Pt Y) → FP Pt In X Y HX HY (Pt × In × Y × X)
  | [.key y, _] => (session G P g y W V i m₀ fun _ => 0).bind fun a =>
    (session G P g y W' V' i' m₁ fun j => if Z.res j then 1 else 0).bind fun b => (hash (G.enc y (G.φ 0) m₂)).map fun h =>
      (i, m₂, G.φ 0, 0 + smul (G.chal h) (smul (a.1 - b.1)⁻¹ (a.2 + smul (-1 : K) b.2)))
  | _ => Prog.fail
def approves {Pb : Type} : List (Appr Pt In) → Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') Unit
  | [] => .ret ()
  | x :: l => .ask (.inl (.approve x)) fun _ => approves l
/-- **The forger.** The members of V approve m₀ and those of V' approve m₁, and the holders H get the key and the nonce. -/
noncomputable def forger (H W V W' V' : List Pt) (i i' : Pt) (m₀ m₁ m₂ : In) :
    Prog (SH Pt In HX ⊕ OutA Pt In Nat X (Y × X) HX (Std.SA Pt)) (SB (Pub Pt Y) HY ⊕ OutC Pt In Nat X (Y × X) HY (Pub Pt Y ⊕ Bool))
      (Pt × In × Y × X) :=
  (approves (V.map (·, m₀, none) ++ V'.map (·, m₁, none))).bind fun _ =>
    inR ((inR (inL (inR (inR (setup mkSlot g H))))).bind (attack G P Z g W V W' V' i i' m₀ m₁ m₂))
/-- Linear maps open among the allowed sets. -/
def lin (K : Type) [Field K] [Mod K X] [Mod K Y] (P : Pol Pt) : BoxPar Pt X (Y × X) := ⟨P.cor, P.ok, Lin K, 0⟩
noncomputable abbrev src (N : Nat) := stdSrc G.gen (G.alg (Pt := Pt)).pub (fun _ => unif G.uX) mkSlot N
/-- Late signer sets for the program late, over F_open with delivery by quorums, on N nonces. -/
noncomputable def real (N : Nat) (uY : List HY) := scheme (late G) P Z uY ((qbox (lin K P) Z.quo).on (src G N))

variable {G P Z g} {N : Nat} {uY : List HY} {H W V : List Pt} {i : Pt} {m : In} {n : Pt → Nat} {x k : X}
def recs (G : Sigma K X Y In HX HY) (H : List Pt) (x k : X) : Nat → Pub Pt Y × X | 0 => (.key (G.φ x), x) | _ + 1 => (mkSlot H, k)
theorem run_session {s ap ps d b τ} (h : Able (late G) P Z (lin K P) (src G N) s ap g (recs G H x k) W V m n) (hi : i ∈ V) (ci : P.cor i = false)
    (hb : Sum.Fits b.c [0, g + 1] (recs G H x k)) (idle : ∀ j ∈ V, P.cor j = false → ps (j, n j) (g, none) = .idle) (F) (F' : HY × Table HX HY → Rat)
    (hF : ∀ r ps' d' b', Sum.Fits b'.c [0, g + 1] (recs G H x k) → (∀ j k, j ∉ V ∨ k ≠ n j → ps' (j, k) = ps (j, k)) →
      F' r ≤ F ((G.chal r.1, k + smul (G.chal r.1) x), st ap ps' d' b' s r.2)) :
    (lazy uY τ (G.enc (G.φ x) (G.φ k) m)).E F' ≤
      ((session G P g (G.φ x) W V i m n).run (ad (late G) P Z (lin K P) uY (src G N)) (st ap ps d b s τ)).E F := by
  have mem := mem_honest.2 ⟨hi, ci⟩
  obtain ⟨p1, d1, b1, w1, r1⟩ := starts (uY := uY) (d := d) (τ := τ) h hb idle
  obtain ⟨p2, d2, b2, w2, r2⟩ := moves (uY := uY) (d := d1) (τ := τ) h w1 rfl (fun _ _ _ => rfl) (fun _ y => y) (h.nodup.filter _)
    (vs' := []) (φ := fun v => (G.φ (v (g + 1)), 0)) rfl rfl (lin_com G g) (lin_com G g).reads
  obtain ⟨-, _, _, l2⟩ := w2.2.2.2.2.2 (List.ne_nil_of_mem mem)
  rw [session, E_run_bind, r1, E_run_bind, r2, E_run_bind, E_last _ l2, E_run_bind, E_hash]
  refine E_mono_supp fun r hr => ?_
  obtain ⟨p3, d3, b3, w3, r3⟩ := moves (uY := uY) (d := d2) (τ := r.2) (l := [i]) h w2 rfl (lin_com G g).reads
    (fun _ y => List.mem_singleton.1 y ▸ mem) (by simp) (vs' := [(G.φ k, 0)]) rfl
    (φ := fun v => (0, v (g + 1) + smul (G.chal r.1) (v 0))) (by
      show det r.2 (.ask (G.enc (G.φ x) (G.φ k) m) _) = _
      simp only [det, (Run.lazy_ext hr).1, Option.bind_some]) (lin_resp g _) (lin_resp g _).reads
  obtain ⟨-, _, _, l3⟩ := w3.2.2.2.2.2 nofun
  dsimp only
  rw [E_run_bind]
  refine Rat.le_trans ?_ (le_of_eq' (r3 _).symm)
  rw [E_run_map, E_last _ l3]
  refine hF r p3 d3 b3 w3.1 fun j k y => ?_
  have o := y.imp_left fun u (v : j ∈ honest P.cor V) => u (mem_honest.1 v).1
  rw [w3.2.2.2.1 j k (o.imp_left fun u v => u (List.mem_singleton.1 v ▸ mem)), w2.2.2.2.1 j k o, w1.2.2.2.1 j k o]

section game
variable {Pb Sl O A C : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {B : BoxPar Pt X O} {S : Src Pt Pb X A C}
noncomputable def sy (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C) :
    Step (LS Pt Pb In Sl X O HX HY S.σ) (SH Pt In HX ⊕ OutA Pt In Sl X O HX A) (SB Pb HY ⊕ OutC Pt In Sl X O HY C) :=
  (RR Γ P Z B uY S).sys.step
theorem sy_hon (y z q F) : (sy Γ P Z B uY S (y, z) (.inl q)).E F =
    (((Late.run Γ P Z).hon y q).run (rst Z B uY S) z).E fun r => F (.inl r.1.1, (r.1.2, r.2)) :=
  (sys_inl (RR Γ P Z B uY S) _ _ _).trans (rhon y z q fun r => F (.inl r.1, r.2))
theorem run_approves : ∀ (l l0 : List (Appr Pt In)) ap, ∃ ap', (∀ j y, y ∈ ap j → y ∈ ap' j) ∧ (∀ y ∈ l, y ∈ ap' y.1) ∧ ∀ ps z F,
    ((approves l).run (wrap note (sy Γ P Z B uY S)) (l0, ((ap, ps), z))).E F = F ((), (l.reverse ++ l0, ((ap', ps), z)))
  | [], _, ap => ⟨ap, fun _ _ u => u, nofun, fun _ _ _ => E_ret _ _ _ _⟩
  | y :: l, l0, ap => by
    obtain ⟨ap', a, b, e⟩ := run_approves l (y :: l0) (put ap y.1 (y :: ap y.1))
    refine ⟨ap', fun j w u => a j w ?_, fun w u => ?_, fun ps z F => ?_⟩
    · by_cases c : j = y.1
      · rw [c, put_self]; exact List.mem_cons_of_mem _ (c ▸ u)
      · rw [put_ne _ _ c]; exact u
    · exact (List.mem_cons.1 u).elim (fun c => c ▸ a _ _ (by rw [put_self]; exact List.mem_cons_self)) (b w)
    · simp only [approves, E_ask, E_wrap, note, sy_hon, Late.run, E_ret, e, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem run_net (U : NP Pt In Sl X O HX HY A C α) (l z F) : ((inR U).run (wrap note (sy Γ P Z B uY S)) (l, z)).E F =
    (U.run (ad Γ P Z B uY S) z).E fun r => F (r.1, (l, r.2)) :=
  E_inR (st := wrap note (sy Γ P Z B uY S)) (s1 := ad Γ P Z B uY S) (fun z => (l, z)) (fun z q F => by
    simp only [E_wrap, note, E_ask, E_ret]; exact sys_inr (RR Γ P Z B uY S) _ _ _) U z F
noncomputable def close {Out : Type} (P : Pol Pt) (vf : Pb → In → Out → Prog HX HY Bool) (r : (Pt × In × Out) × List (Appr Pt In)) :
    Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool := .ask (.inl (.key r.1.1)) fun a => match a with
  | .inl (.key (some k)) => if P.Signed true r.2 r.1.2.1 then .ret false else viaHash (vf k r.1.2.1 r.1.2.2)
  | _ => .ret false
theorem run_game {Out σ : Type} (vf : Pb → In → Out → Prog HX HY Bool) (T) (t : Step σ (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C)) (s F) :
    ((game P true vf T).run t s).E F = (T.run (wrap note t) ([], s)).E fun r => ((close P vf (r.1, r.2.1)).run t r.2.2).E F := by
  have : game P true vf T = (T.via note []).bind (close P vf) := congrArg _ (funext fun r => congrArg _ (funext fun a => by
    rcases a with (_ | _ | (_ | _)) | _ <;> rfl))
  rw [this]
  exact (E_run_bind t (T.via note []) (close P vf) s F).trans (E_run_via note t T [] s fun r => ((close P vf (r.1, r.2.1)).run t r.2.2).E F)
end game

theorem solve {c c' : K} (h : c ≠ c') (x k : X) : smul (c - c')⁻¹ (k + smul c x + smul (-1 : K) (k + smul c' x)) = x := by
  rw [reuse, ← Mod.mul_smul, show (c - c')⁻¹ * (c - c') = 1 by grind, Mod.one_smul]
theorem two_draws {pr : Rat} (hY : uY ≠ []) (hp : ∀ c, (unif uY).Pr (fun h => decide (G.chal h = c)) ≤ pr) {q q' : HX} (hq : q ≠ q') :
    1 - pr ≤ (lazy uY [] q).E fun r => (lazy uY r.2 q').E fun r' => ind (decide (G.chal r'.1 ≠ G.chal r.1)) := by
  rw [E_lazy_none rfl]
  refine Rat.le_trans (le_of_eq' (by rw [E_const, mass_unif hY, Rat.one_mul])) (E_mono (f := fun _ => 1 - pr) _ fun h => ?_)
  rw [E_lazy_none (by simp [look, hq])]
  have a := hp (G.chal h)
  have b : (unif uY).E (fun h' => ind (decide (G.chal h' ≠ G.chal h))) + (unif uY).Pr (fun h' => decide (G.chal h' = G.chal h)) = 1 := by
    rw [Pr, ← E_add, ← mass_unif hY]; exact E_congr _ fun h' => by by_cases e : G.chal h' = G.chal h <;> simp [e] <;> grind
  dsimp only; grind

/-- **Without a common honest party that cannot be reset, signatures are forged.** Two quorums sign two messages on one nonce, the
forger solves for the key and signs a message that no party approved. It fails only if the two challenges are equal. -/
theorem forges {W' V' : List Pt} {i' : Pt} {m₀ m₁ m₂ : In} {pr : Rat} (hg : g < N) (h1 : G.gen.mass = 1) (hX : G.uX ≠ []) (hY : uY ≠ [])
    (hp : ∀ c, (unif uY).Pr (fun h => decide (G.chal h = c)) ≤ pr) (he : ∀ y r, G.enc y r m₀ ≠ G.enc y r m₁) (n0 : m₂ ≠ m₀) (n1 : m₂ ≠ m₁)
    (hP : ∀ U, P.ok U → ∃ j ∈ U, P.cor j = false)
    (hu : Z.use H W) (ho : P.ok W) (hq : Z.quo W V) (hs : V ⊆ W) (hn : V.Nodup) (hH : V ⊆ H) (hi : i ∈ V) (ci : P.cor i = false)
    (hu' : Z.use H W') (ho' : P.ok W') (hq' : Z.quo W' V') (hs' : V' ⊆ W') (hn' : V'.Nodup) (hH' : V' ⊆ H) (hi' : i' ∈ V')
    (ci' : P.cor i' = false) (h : ∀ j ∈ V, j ∈ V' → P.cor j = false → Z.res j = true) :
    1 - pr ≤ forge P true G.vf (real G P Z N uY) (forger G P Z g H W V W' V' i i' m₀ m₁ m₂) := by
  let S := src (Pt := Pt) G N
  let l : List (Appr Pt In) := V.map (·, m₀, none) ++ V'.map (·, m₁, none)
  have ns : ¬ P.Signed true (l.reverse ++ []) m₂ := fun ⟨U, o, a⟩ => by
    obtain ⟨j, b, c⟩ := hP U o
    rcases a j b c with a | a <;> simp [l, n0.symm, n1.symm] at a
  refine Rat.le_trans ?_ (le_of_eq' ((E_out _ _ _).trans (rinit (S := S) fun s =>
    ((game P true G.vf (forger G P Z g H W V W' V' i i' m₀ m₁ m₂)).run (sy (late G) P Z (lin K P) uY S) s).E fun r => ind r.1)).symm)
  obtain ⟨ap, -, ha, e⟩ := run_approves (P := P) (Z := Z) (uY := uY) (Γ := late G) (B := lin K P) (S := S) l [] fun _ => []
  let fin := fun r : (Pt × In × Y × X) × List (Appr Pt In) × LS Pt (Pub Pt Y) In Nat X (Y × X) HX HY S.σ =>
    ((close P G.vf (r.1, r.2.1)).run (sy (late G) P Z (lin K P) uY S) r.2.2).E fun r => ind r.1
  let rest := fun r : List (Pub Pt Y) × Std.SSt Pt X => ((attack G P Z g W V W' V' i i' m₀ m₁ m₂ r.1).run (ad (late G) P Z (lin K P) uY S)
    (st ap (fun _ _ => .idle) [] ⟨fun _ => none, [], []⟩ r.2 [])).E fun r => fin (r.1, (l.reverse ++ [], r.2))
  have top : ∀ s : S.σ, (((game P true G.vf (forger G P Z g H W V W' V' i i' m₀ m₁ m₂)).run (sy (late G) P Z (lin K P) uY S)
      ((fun _ => [], fun _ _ => .idle), (([], (⟨fun _ => none, [], []⟩, s)), []))).E fun r => ind r.1) =
      ((setup mkSlot g H).run S.adv s).E rest := fun s => by
    rw [run_game, forger, E_run_bind, e, run_net, E_run_bind]
    exact E_src (Γ := late G) (P := P) (Z := Z) (B := lin K P) (uY := uY) (S := S) (ap := ap) (ps := fun _ _ => .idle) (d := [])
      (b := ⟨fun _ => none, [], []⟩) (τ := []) (s := s) (setup mkSlot g H) fun r =>
        ((attack G P Z g W V W' V' i i' m₀ m₁ m₂ r.1).run (ad (late G) P Z (lin K P) uY S) r.2).E fun r => fin (r.1, (l.reverse ++ [], r.2))
  refine Rat.le_trans ?_ (le_of_eq' (((E_congr _ top).trans (E_bind S.init _ rest).symm).trans (E_setup hg rest)).symm)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, h1, Rat.one_mul])) (E_mono (f := fun _ => 1 - pr) _ fun x => ?_)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, mass_unif hX, Rat.one_mul])) (E_mono (f := fun _ => 1 - pr) _ fun k => ?_)
  let s : S.σ := (⟨x, H.reverse, put (fun _ => none) g (some (H, k)), (H.map (g, ·)).reverse⟩ : Std.SSt Pt X)
  have gives : ∀ j ∈ H, ∀ a ∈ [0, g + 1], Eqv (S.hon s (j, a)) (.pure (some (recs G H x k a), s)) := fun j u a v F => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at v
    rcases v with rfl | rfl <;> simp [S, s, src, stdSrc, recs, u, put_self, Sigma.alg]
  have a0 : Able (late G) P Z (lin K P) S s ap g (recs G H x k) W V m₀ fun _ => 0 := ⟨rfl, rfl, ⟨H, rfl, hu⟩, ho, ho, hq, hs, hn, Lss.lin_echo,
    fun j u _ => ⟨ha (j, m₀, none) (List.mem_append_left _ (List.mem_map_of_mem u)), .inr rfl, gives j (hH u)⟩⟩
  have a1 : Able (late G) P Z (lin K P) S s ap g (recs G H x k) W' V' m₁ fun j => if Z.res j then 1 else 0 :=
    ⟨rfl, rfl, ⟨H, rfl, hu'⟩, ho', ho', hq', hs', hn', Lss.lin_echo,
    fun j u _ => ⟨ha (j, m₁, none) (List.mem_append_right _ (List.mem_map_of_mem u)), by cases Z.res j <;> simp, gives j (hH' u)⟩⟩
  refine Rat.le_trans (two_draws hY hp (he (G.φ x) (G.φ k))) ?_
  simp only [rest, Sigma.alg, attack]
  rw [E_run_bind]
  refine run_session a0 hi ci (fun _ _ => .inl rfl) (fun _ _ _ => rfl) _ _ fun r ps d b fb fr => ?_
  dsimp only
  rw [E_run_bind]
  refine run_session a1 hi' ci' fb (fun j u c => by
    rw [fr j _ (by cases r : Z.res j; exact .inl (fun v => by simp [h j v u c] at r); simp)]) _ _ fun r' ps' d' b' fb' _ => ?_
  dsimp only
  rw [E_run_map]
  by_cases c : G.chal r'.1 = G.chal r.1
  · rw [decide_eq_false (not_not_intro c)]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  rw [decide_eq_true c, solve (Ne.symm c)]
  refine Rat.le_trans ?_ (le_of_eq' (E_hash (s := s) _ _).symm)
  refine Rat.le_trans (le_of_eq' ?_) (E_mono_supp (f := fun _ => 1) fun t ht => le_of_eq' (Eq.symm ?_))
  · unfold lazy; split
    · exact (E_pure _ _).symm
    · exact ((Unif.map_mass _ _).trans (mass_unif hY)).symm
  · simp only [fin, close, st, E_ask, sy_hon, Late.run]
    rw [rst_box _ _ _ _ _ (.info i 0) rfl]
    simp only [box, E_run_map, Sum.read1_gives (S := S) (gives i (hH hi)) fb' List.mem_cons_self, E_ret, recs, if_neg ns, Sigma.vf, viaHash, E_ask,
      sy_hon, Late.run, lo_hash, E_call, E_lazy_some (Run.lazy_ext ht).1, G.lin, decide_true, ind_true]

/-- Under the premise, a forgery is an EUF-CMA forgery. -/
theorem bounded (P' : Pol Pt) (hM : Meets (late G) P Z) (hC : Counts true In P P' Z) (hY : uY ≠ []) (T) :
    forge P' true G.vf (real G P Z N uY) T ≤ cma G.alg G.vf uY (Ev.toCma (((sim (late G) P Z (lin K P) _ _).comp
      (Std.simStd (late G) P' mkSlot some N (simLate (K := K)))).absorb T)) := by
  have := Ev.realizes_cma P' true G.vf G.alg uY ((quorum_realizes (late G) P P' Z (lin K P) rfl (fun _ _ x => x.reads) hM hC uY _).trans
    (late_realizes G P' N hY)) T
  rwa [Rat.add_zero, Rat.add_zero] at this

/-- As Twice.place, and the parties test that the holders of a slot are the first n parties. -/
def among (n f e : Nat) : Par Nat := { Twice.place f e whole true with use := fun H W => H = List.range n ∧ W ⊆ H }
open Twice in
/-- **The count is exact in the forgery game.** With n holders, sets of T, the first f parties corrupt and the next e resettable, each
forgery is an EUF-CMA forgery if 2T − n > f + e, and the forger on two sets wins if not. -/
theorem forge_exact {G : Sigma K X Y In HX HY} {n T f : Nat} (e : Nat) (hf : f < T) (hT : T ≤ n) {m₀ m₁ m₂ : In} {pr : Rat}
    (hg : g < N) (h1 : G.gen.mass = 1) (hX : G.uX ≠ []) (hY : uY ≠ []) (hp : ∀ c, (unif uY).Pr (fun h => decide (G.chal h = c)) ≤ pr)
    (he : ∀ y r, G.enc y r m₀ ≠ G.enc y r m₁) (n0 : m₂ ≠ m₀) (n1 : m₂ ≠ m₁) :
    let P := pol T f; let Z := among n f e
    (n + f + e < 2 * T → ∀ A, forge P true G.vf (real G P Z N uY) A ≤ cma G.alg G.vf uY (Ev.toCma (((sim (late G) P Z (lin K P) _ _).comp
      (Std.simStd (late G) P mkSlot some N (simLate (K := K)))).absorb A))) ∧
    (2 * T ≤ n + f + e → 1 - pr ≤ forge P true G.vf (real G P Z N uY)
      (forger G P Z g (List.range n) (List.range T) (List.range T) (other n T) (other n T) f (if T < n then T else f) m₀ m₁ m₂)) :=
  have s : List.range T ⊆ List.range n := fun j x => by simp only [List.mem_range] at x ⊢; omega
  ⟨fun h => bounded _ (meets_of_count _ (pol T f) (among n f e)
      (fun _ _ _ _ _ x => by
        rw [x.1]; exact ⟨Nat.le_of_eq List.length_range, few (a := 0) fun j x => by simpa [pol] using x, few fun j x => of_decide_eq_true x⟩)
      (fun _ _ x => x.2) (fun W V o (q : V = W) => q ▸ o) h)
    (counts_whole _ _ _ rfl) hY, fun h => forges hg h1 hX hY hp he n0 n1
    (fun U o => Classical.byContradiction fun no => by
      have := Comp.Late.len_le (m := List.range f) o.1 fun j x => List.mem_range.2 (Nat.lt_of_not_le fun y => no ⟨j, x, by
        simp only [pol, decide_eq_false_iff_not]; omega⟩)
      have := o.2; rw [List.length_range] at *; omega)
    ⟨rfl, s⟩ ⟨List.nodup_range, Nat.le_of_eq List.length_range.symm⟩ rfl (fun _ x => x) List.nodup_range s (List.mem_range.2 hf) (by simp [pol])
    ⟨rfl, (other_ok hT).2.1⟩ ⟨(other_ok hT).1, (other_ok hT).2.2⟩ rfl (fun _ x => x) (other_ok hT).1 (other_ok hT).2.1
    (by simp only [other, List.mem_append, List.mem_range, List.mem_range'_1]; split <;> omega)
    (by simp only [pol]; split <;> simp <;> omega) fun j x y c => by
      simp only [other, pol, among, place, List.mem_append, List.mem_range, List.mem_range'_1, decide_eq_false_iff_not, decide_eq_true_eq] at x y c ⊢
      omega⟩

end Frm.Late.Forge
