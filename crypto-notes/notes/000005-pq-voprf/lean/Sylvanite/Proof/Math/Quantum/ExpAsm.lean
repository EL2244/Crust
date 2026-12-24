import Sylvanite.Proof.Math.Quantum.ExpStep
import Sylvanite.Proof.Math.Quantum.PrfEff
import Sylvanite.Proof.Math.Quantum.SeekMain
/-! The two searches as runs of their handlers. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type}
  (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (g : (C.suite N).SymQ → (C.suite N).P.F)
  (τ : ∀ x, EntR (C.suite N) u x) (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q)
  (Hr : ∀ q, T.β.SideR q) (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (i : Fin u) (two : Bool)

theorem stop_cut (w) (B : Suite.QPrf.Adv (C.suite N) u (RR C N) (regX T E M) α) (s n) :
    stopAt w ((Suite.QPrf.cut i B).sim (wire K) s) n = stopAt w (B.simE (wireE T E K i) s) n := by
  induction B generalizing s n with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s n)
  | query x k ih =>
    have go : ∀ (p : Comp (WT T E u M) WXR (_ × St (C.suite N) u)), wireE T E K i x s = some <$> p →
        stopAt w (p >>= fun o => (Suite.QPrf.cut i (k o.1)).sim (wire K) o.2) n =
        stopAt w ((Comp.query x k).simE (wireE T E K i) s) n := fun p e => by
      erw [Comp.simE, e]
      exact (stopAt_bind_congr w p (fun a n => ih _ _ n) n).trans
        (congrArg (stopAt w · n) (bind_map_left some p fun o => o.elim (Comp.pure none)
          fun o => (k o.1).simE (wireE T E K i) o.2).symm)
    rcases x with o | q | y
    · exact go _ rfl
    · exact go _ rfl
    · by_cases e : y = .corrupt i
      · subst e
        erw [Comp.simE, wireE, if_pos rfl, Suite.QPrf.cut, if_pos rfl]; rfl
      · refine Eq.trans ?_ (go _ (if_neg e))
        cases y with
        | corrupt j => erw [Suite.QPrf.cut, if_neg fun a => e (congrArg _ a)]; rfl
        | _ => rfl

theorem sub_eT (x s) : Sub (eT (M := M) T E K g H x s) := by
  rcases x with (((I | q) | x) | e) | q | q
  exacts [co_sub (M := regB T E K M) (.inl (.act I)) s, co_sub (M := regB T E K M) (.inl (.query (q.left H))) s,
    co_sub (M := regB T E K M) (.inr x) s, (cmeas_sub (M := regB T E K M) _ _).map _, .pure _, .pure _]

theorem wp_finP_none (L ψ) : wp ((finP (M := M) T E K τ i two none).sim (eT T E K g H) L)
    (Quantum.out fun o => ind o.1) ψ = 0 := by
  refine Nizk.wp_ends (E := (· = false)) ?_ _ (fun o φ e => by simp [Quantum.out, e, ind]) _ _
  cases two <;> exact .query _ _ fun _ => .pure _ rfl

theorem sub_halt {B X σ} [Fintype B] {RX : X → Type} {w : X → ℕ} {h : ∀ x, σ → KProg B (RX x × σ)}
    {fin : X → σ → KProg B Bool} {idle : ∀ x, KProg B (RX x)} (a : ∀ x s, Sub (h x s)) (b : ∀ x s, Sub (fin x s)) 
    (c : ∀ x, Sub (idle x)) (x s) :
    Sub (halt w h fin idle x s) := by
  rcases s with ⟨n, s⟩ | s
  swap; · exact (c x).map _
  rw [halt.eq_def]; dsimp only
  split_ifs
  · exact (a x s).map _
  · cases n; exacts [(b x s).bind fun _ => (c x).map _, (a x s).map _]

theorem sub_keptBy {B X Y σ S} [Fintype B] {RX : X → Type} {RY : Y → Type} {done g}
    {κ : ∀ x, S → KProg B (RX x × S)} {rest : ∀ y, KProg B (RY y)} (a : ∀ x s, Sub (κ x s))
    (c : ∀ y, Sub (rest y)) (y) (s : σ × S) : Sub (keptBy done g κ rest y s) :=
  (Sub.sim a _ _).bind fun o => by
    rcases o with ⟨_ | _, t⟩
    · dsimp only [Option.elim]; split_ifs; exacts [(c y).map _, sub_dead]
    · exact .pure _

theorem sub_actT (I) : Sub (actT (M := M) T E K I) :=
  .query _ _ (fun ψ => (nsq_onW (M := regB T E K M) I ψ).le) fun _ => .pure _

theorem sub_κT (x s) : Sub (κT (M := M) T E K G g τ H i two x s) := by
  refine sub_keptBy (sub_halt (sub_kcomp _ (sub_eT T E K g H))
    (fun _ _ => (Sub.sim (sub_eT T E K g H) _ _).map _) fun x => ?_) (fun x => ?_) x s
  · cases x; exacts [sub_actT .., .pure _, .pure _, .pure _]
  · rcases x with (_ | _) | _ | _; exacts [sub_actT .., .pure _, .pure _, .pure _]

theorem sub_κV (x s) : Sub (κV (M := M) T E K G g τ Hc H ctx i two x s) :=
  sub_kcomp _ (sub_κT T E K G g τ H i two) _ _

theorem won_le {B S β} [Fintype B] (done : S → Option Bool) (o : β × S) (φ : Vec B) :
    won done o φ ≤ nsq φ := by
  unfold won
  rcases done o.2 with _ | _ | _ <;> simp [ind]

/-- A run up to a stop, then the test, through a stateful interpreter `ex` and its operators `k`. -/
theorem wp_upTo {B X Y σ τ β} [Fintype B] {RX : X → Type} {RY : Y → Type} (w : X → ℕ)
    (ex : ∀ x, σ → Comp Y RY (RX x × σ)) (k : ∀ y, τ → KProg B (RY y × τ))
    (f : Option X → Comp Y RY Bool) (hf : ∀ t ψ, wp ((f none).sim k t) (Quantum.out fun o => ind o.1) ψ = 0)
    {idle} (hi : ∀ x, Keeps (idle x)) (c : Comp X RX β) (n s t ψ) :
    wp (((stopAt w c n).sim ex s >>= fun o => f o.1).sim k t) (Quantum.out fun o => ind o.1) ψ =
      wp (c.sim (halt w (kcomp ex k) (fun x s => Prod.fst <$> (f (some x)).sim k s.2) idle)
        (.inl (n, s, t))) (won Sum.getRight?) ψ := by
  rw [← wp_stopAt _ _ _ hi, sim_bind, wp_bind, wp_bind, ← wp_kcomp]
  refine congrArg (wp _ · ψ) (funext fun o => funext fun φ => ?_)
  rcases o with ⟨⟨_ | x, _⟩, t⟩
  · exact (hf t φ).trans (by simp [Quantum.out, ind])
  · exact (wp_map ((f (some x)).sim k t) Prod.fst (Quantum.out ind) φ).symm

theorem winAt_eq (B : Suite.QPrf.Adv (C.suite N) u (RR C N) (regX T E M) α) (n) [NeZero n] :
    (expOf two K G i B n).winAt K H g = Ex (PMF.uniformOfFintype _) fun τ =>
      Ex (PMF.uniformOfFintype (Fin n)) fun m =>
        wp (B.sim (κT T E K (update G i 0) g τ H i two) ({}, .inl (m, [], [])))
          (won (·.2.getRight?)) (start _ _) := by
  have key : ∀ τ (m : ℕ), EProg.winAt K (upTo K (outsOf τ) (etaOf τ) G i (wT T E two) B m >>=
      finP T E K τ i two) H g = wp (B.sim (κT T E K (update G i 0) g τ H i two)
        ({}, .inl (m, [], []))) (won (·.2.getRight?)) (start _ _) := fun τ m => by
    refine Eq.trans ?_ (wp_keptBy _ (absorbs_haltT T E K _ g τ H i two) (keeps_restT T E K) ..)
    refine Eq.trans ?_ (wp_upTo (B := BT T E K M) _ _ _ (finP T E K τ i two)
      (wp_finP_none T E K g τ H i two) (keeps_idleT T E K) ..)
    rw [← stop_cut, upTo, bind_map_left]; rfl
  simp only [← key]
  cases two
  · refine Eq.trans ?_ (ex_tables fun Z η => EProg.winAt K (coin (PMF.uniformOfFintype (Fin n)) >>=
      fun k => pre1 K Z η G i B k >>= fun o => syms K (test1 K η i o.1 o.2)) H g) |>.trans ?_
    · rfl
    · refine ex_congr _ fun τ _ => ex_congr (p := PMF.uniformOfFintype (Fin n)) fun m _ => ?_
      refine congrArg (fun c => wp (Comp.sim _ c []) _ _) ?_
      exact (bind_assoc ..).trans (congrArg _ (funext fun x => bind_assoc ..))
  · refine Eq.trans ?_ (ex_tables fun Z η => EProg.winAt K (coin (PMF.uniformOfFintype (Fin n)) >>=
      fun k => pre2 K Z η G i B k >>= fun o => syms K (test2 i o.1 o.2)) H g) |>.trans ?_
    · rfl
    · refine ex_congr _ fun τ _ => ex_congr (p := PMF.uniformOfFintype (Fin n)) fun m _ => ?_
      refine congrArg (fun c => wp (Comp.sim _ c []) _ _) ?_
      exact (bind_assoc ..).trans (congrArg _ (funext fun x => bind_map_left ..))

/-- The value of a client of the extractor that stops at call `m`. -/
noncomputable def valE (c : VP T u M α) (m : ℕ) : ℝ≥0∞ :=
  wp (c.sim (κV T E K G g τ Hc H ctx i two) (([], true), {}, .inl (m, [], [])))
    (won (·.2.2.getRight?)) (start _ _)

theorem valE_le (c : VP T u M α) (m) : valE T E K G g τ Hc H ctx i two c m ≤ 1 :=
  (wp_mono _ (won_le _) _).trans
    ((wp_nsq_le (Sub.sim (sub_κV T E K G g τ Hc H ctx i two) c _) _).trans nsq_start.le)

theorem mean_valE (c : VP T u M α) (m : ℕ) : Mean (fun Hc => valE T E K G g τ Hc H ctx i two c m)
    (wp ((c.sim (E.step' ctx) (([], true), [])).sim (κT T E K G g τ H i two) ({}, .inl (m, [], [])))
      (won (·.2.getRight?)) (start _ _)) :=
  (E.mean_qext (f := won (·.2.getRight?)) (sub_κT T E K G g τ H i two) (won_le _) ctx c ([], true) []
    ({}, .inl (m, [], [])) (start _ _)).congr fun Hc => wp_kcomp (E.stepAt Hc ctx) _ c _ _
      (won fun s : _ × _ × HT C N u => s.2.2.getRight?) _

/-- The value on strings. -/
noncomputable def valS (c : FProg C N u M α) (m : ℕ) : ℝ≥0∞ :=
  wp (c.sim (κS T E K G g τ Hc H Hr ctx i two) ({}, .inl (m, [], [], ()))) (won (·.2.getRight?))
    (start _ _)

theorem valS_eq (hs : Single T.β E) (hb : Blockwise T) (c : FProg C N u M α) (m) :
    valE T E K G g τ Hc H ctx i two (c.subst (lowerAt T Hr)) m = valS T E K G g τ Hc H Hr ctx i two c m := by
  rw [valE, sim_subst, valS, ← unn_start (sp := splits T E K)]
  refine XRel.sim (h := fun x s => (lowerAt T Hr x).sim (κV T E K G g τ Hc H ctx i two) s)
    (fun x s b F φ e hF => (absorbs_κV T E K G g τ Hc H ctx i two).sim hF _ () s b φ e)
    (absorbs_κS T E K G g τ Hc H Hr ctx i two) (step_rel T E K G g τ Hc H Hr ctx i two hs hb) c
    ⟨rfl, _, _, _, _, rfl, rfl, Both.nil⟩ _ _ (settled_won _) (settled_won _) ?_ _
  rintro a ⟨_, _, _⟩ ⟨_, _⟩ φ ⟨-, n, V, Lb, L, rfl, rfl, -⟩
  simp [won]

variable (d : (C.suite N).ServerKey)

theorem val_expS (J : Maker C N) (τ : ∀ x, EntR (C.suite N) (u + 1) x) (A : RestS T M α) (n) [NeZero n] (k) :
    (expG T E T.β.read d J A two n k).val (joinH (strOf T Hc H Hr) τ) g =
    Ex ((J.first k).eval H) fun l =>
    Ex (PMF.uniformOfFintype (Fin (u + 1))) fun i => Ex ((iter J.mk u).eval H) fun ks =>
      let ks := ks.insertIdx i (l, (blank T d k).2)
      Ex (PMF.uniformOfFintype (Fin n)) fun m => valS T E (keysOf (sks (u + 1) d ks))
        (update (symsOf (sks (u + 1) d ks)) i 0) g τ Hc H Hr (ctxOf fun j => (sks (u + 1) d ks j).pub)
        i two (advF T d A ks (secs (u + 1) ks)) m := by
  have e : (via₂ fun q => strs (u := u + 1) (M := M) T E (T.β.read q)) =
      fun q => strs T E (via₂ T.β.read q) := by funext q; rcases q with _ | _ | _ <;> rfl
  have e' : ∀ {β} (c : Comp (Q₂ C N) (R₂ C N) β) s F ψ, wp ((c.subst (via₂ fun q =>
      strs (u := u + 1) (M := M) T E (T.β.read q))).sim (kS T E g τ Hc H Hr) s) F ψ =
      Ex (c.eval H) fun a => F (a, s) ψ := fun c s F ψ => by
    rw [e]
    erw [← subst_subst, wp_strs,
      eval_subst_of H _ _ (by rintro (_ | _ | _) <;> exact eval_read_strOf ..) c]
  change wp (Comp.sim _ (Comp.subst _ _ >>= _) _) _ _ = _
  rw [sim_bind, wp_bind, e']
  refine ex_congr _ fun l _ => ex_congr (p := PMF.uniformOfFintype (Fin (u + 1))) fun i _ => ?_
  change wp (Comp.sim _ (Comp.subst _ _ >>= _) _) _ _ = _
  rw [sim_bind, wp_bind, e']
  refine ex_congr _ fun ks _ => ex_congr (p := PMF.uniformOfFintype (Fin n)) fun m _ => ?_
  refine Eq.trans ?_ (wp_keptBy _ (absorbs_haltS T E _ _ g τ Hc H Hr _ i two) (keeps_restS T E) ..)
  exact wp_upTo _ _ _ (·.elim (pure false) (finalE T E _ i two))
    (fun _ _ => by simp [Quantum.out, ind]) (keeps_idleS T E) ..

end Sylvanite.Final.QPrf
