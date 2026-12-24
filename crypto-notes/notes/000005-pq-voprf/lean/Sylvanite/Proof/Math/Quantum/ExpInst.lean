import Sylvanite.Proof.Math.Quantum.ExpMain
import Sylvanite.Proof.Math.Quantum.ExpLazy
import Sylvanite.Proof.Math.Quantum.ExpCount
import Sylvanite.Proof.Math.Quantum.StopClaims
import Sylvanite.Proof.Math.Quantum.SeekInst
import Sylvanite.Proof.Math.Quantum.AimOps
/-! The searches on two lists are the typed searches. -/
namespace Sylvanite.Final
open Nizk Consts QPrf Quantum Seeding Bridge Model Sylvanite.Cost
variable {P : Params} {C : Consts P} {M : Reg Bytes} {α : Type}

theorem QPrf.exp_realizesG {N : Proofs P C.hashes} (T : Setting C N) {E : (C.suite N).cl.Thin} {u} (d)
    (J : Maker C N) (hs : Single T.β E) (hb : Blockwise T) {ρ Y c pub} {K₁ K₂ : Type} [LinearOrder K₁]
    [LinearOrder K₂] (κ₁ : (regE T E (u + 1) M).D ↪ K₁) (κ₂ : domO C N (u + 1) M ↪ K₂)
    {A : RestS T M α} {B : Log _ T.β.SideR → Rest (T.regI M) α}
    (hA : ∀ L m, B L m = T.hatFrom L (A m)) (two n) [NeZero n] {V}
    (h : ∀ k, (expG (u := u) T E ρ d J A two n k).Cost wMulti V)
    {ok : (C.suite N).Pub → Prop} (hp : ∀ a mat, (pub a mat).Ends fun o => ∀ k, o = some k → ok k)
    (hr : ∀ k, ok k → ∀ O τ G, (expG (u := u) T E ρ d J A two n k).val (joinH O τ) G =
      (expG T E T.β.read d J A two n k).val (joinH O τ) G) :
    (T.thin ρ E Y c pub).Realizes (fun L => searchG T d J (u := u) (E.qext _ _ _) (B L) two n)
      (expRunG T E ρ d J κ₁ κ₂ V A two n) := by
  refine ⟨fun k => denE T E (expG (u := u) T E T.β.read d J A two n k), fun G L => ?_, ok, hp,
    fun k hk L G =>
      (eval_algoE T E κ₁ κ₂ (h k) L G).trans (out_congr_eval fun O => ext_of_ex ?_)⟩
  · have m := exp_matches (u := u) T E d J hs hb A two n G L
    rw [← show B L = _ from funext (hA L)] at m
    exact m
  · rw [ex_denE, ex_denE]; exact ex_congr _ fun τ _ => hr k hk _ τ G

theorem QPrf.exp_realizes {N : Proofs P C.hashes} (T : Setting C N) {E : (C.suite N).cl.Thin} {u} (d)
    (hs : Single T.β E) (hb : Blockwise T) {ρ Y c pub} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (regE T E (u + 1) M).D ↪ K₁) (κ₂ : domO C N (u + 1) M ↪ K₂)
    (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (two n) [NeZero n] {V}
    (h : ∀ k, (expS (u := u) T E ρ d (T.restS B) two n k).Cost wMulti V)
    (hr : ∀ k O τ G, (expS (u := u) T E ρ d (T.restS B) two n k).val (joinH O τ) G =
      (expS T E T.β.read d (T.restS B) two n k).val (joinH O τ) G) :
    (T.thin ρ E Y c pub).Realizes (fun L => search T d (u := u) (E.qext _ _ _) (T.restFrom L B) two n)
      (expRun T E ρ d κ₁ κ₂ V (T.restS B) two n) :=
  exp_realizesG T d (.plain T) hs hb κ₁ κ₂ (B := fun L => T.restFrom L B)
    (fun L => T.slimRest_hatFrom L B) two n h (ok := fun _ => True)
    (fun _ _ => (Comp.Ends.any _).mono fun _ _ _ _ => trivial) fun k _ => hr k

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k) {a : ℕ} (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a)
  (pk : c.Picks) (κ : T.PrfKit)

include eβ in
theorem blockwise : Blockwise T := by
  unfold Blockwise putAt
  rw [eβ]
  rintro (_ | _ | _ | _ | _ | _) e r w i
  case expA => exact (e _ rfl).elim
  case ht => cases i <;> rfl
  all_goals rfl

include s z eβ eW in
/-- The searches have the same value under lazy and full reading. -/
theorem val_exp_lazy {E : (C.suite (proofs C.hashes c k)).cl.Thin} (eE : E = ok.thin C.hashes hn ha pk)
    {J key} (hJ : T.LazyMaker J key) {u} {A : RestS T M α} (hA : ∀ m, T.Lazy (A m))
    (d two n) [NeZero n] (O τ G) :
    (expG (u := u) T E (lazyTyped T.β) d J A two n key).val (joinH O τ) G =
      (expG T E T.β.read d J A two n key).val (joinH O τ) G := by
  subst eE
  exact val_expS_reads T _ (T.progAlike h f s z eβ eW O) (fun | .inl _, e => nomatch e | .inr _, _ => rfl)
    (by rw [eβ]; exact (readAlike h f s z ok hn ha pk O).aux) (lazyTyped_at _ O) (read_at _ _ O)
    (hJ O) (fun l => hA l O) two n τ G

include s z eβ eW in
/-- `expRun` realizes the search on `B`, for `B` that is tame under lazy reading (`Setting.lazy_up`,
`Tame.pwPlain`) and for any program `pub` that publishes the key. -/
theorem stops_lazy {u} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (regE T (ok.thin C.hashes hn ha pk) (u + 1) M).D ↪ K₁) (κ₂ : domO C _ (u + 1) M ↪ K₂)
    (hX : κ.X (u + 1) = (ok.thin C.hashes hn ha pk).qext _ _ _) (Y cc pub)
    {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hB : T.Lazy B) (two) (m : ℕ+) {V ops e syms}
    (hV : ∀ key, CountsM T (expS (u := u) T (ok.thin C.hashes hn ha pk) (lazyTyped T.β) (standIn κ.π)
      (T.restS B) two m key) V ops e syms) :
    κ.Stops (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub u B two m
      (expRun T _ (lazyTyped T.β) (standIn κ.π) κ₁ κ₂ V (T.restS B) two m) := by
  unfold Setting.PrfKit.Stops
  rw [hX]
  exact exp_realizes T _ (eβ ▸ thin_single h f ok hn ha pk) (blockwise h f eβ) κ₁ κ₂ B two m
    (fun key => (hV key).queries.mono_weight (by rintro ((_ | _ | _ | _ | _) | _) <;> exact le_rfl))
    fun key O τ G => val_expS_reads T _ (T.progAlike h f s z eβ eW O)
      (fun | .inl _, e => nomatch e | .inr _, _ => rfl)
      (by rw [eβ]; exact (readAlike h f s z ok hn ha pk O).aux) (lazyTyped_at _ O) (read_at _ _ O)
      (T.lazy_plain h f s z eβ eW key O) (fun l => Setting.Lazy.slimRest h f s z T eβ eW hB l O) two m τ G

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : ∀ u, (regE T (ok.thin C.hashes hn ha pk) (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C _ (u + 1) M ↪ K₂)
  (hX : ∀ u, κ.X u = (ok.thin C.hashes hn ha pk).qext _ _ _) {Y cc pub} {K' b : ℕ}
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  (r : κ.Ready (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub K' b) {Leak : Type} (φ : ℕ → Leak)
include s z eβ eW hX r

/-- The hypothesis `hs` of `Ready.pseudorandom`. -/
theorem listed_prf (y : LazySizes C c k) (A : (Qrom M).Adv Srv (Srv.Ans Leak) Bool) (n u V) (x : AtServers A n)
    (hu : n.key = u + 1) (w : n.work + 2 ^ 11 * n.session ≤ V) :
    κ.Listed (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub κ₁ κ₂ u
      (upA T.β.lower askStr (seeing (Srv.relabel φ) A)) A V n.ops n.eval :=
  have t := r.frugalM_prf φ x hu w
  ⟨fun two m => stops_lazy h f s z eβ eW ok hn ha pk κ _ _ (hX _) Y cc pub
    (T.lazy_up h f s z eβ eW _) two m (t.counts two m), t.ops fun _ _ _ _ _ o =>
      o.withOps ((thrifty_lazy h f y eβ ok hn ha pk).exp_prf r.outer hu (x.seeing _) ..)⟩

/-- The hypothesis `hs` of `Ready.guessing`. -/
theorem listed_pw (y : LazySizes C c k) (g p) (A : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes) (n u V)
    (x : Within A Pw.srvCalls Pw.cliCalls n) (hu : n.key = u + 1) (hl : Calls A (Pw.wLoose g p) 0)
    (w : n.work + 2 ^ 11 * n.session ≤ V) :
    κ.Listed (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub κ₁ κ₂ u
      (Scheme.pwPlain T.sim g (upA T.β.lower askStr (seeing (Pw.relabel φ) A))) A V n.ops n.eval :=
  have t := r.frugalM_pw φ x hu hl w
  ⟨fun two m => stops_lazy h f s z eβ eW ok hn ha pk κ _ _ (hX _) Y cc pub
    (fun O => (T.lazy_up h f s z eβ eW _ O).pwPlain (T.progAlike h f s z eβ eW O) _ g) two m
    (t.counts two m), t.ops fun _ _ _ _ _ o =>
      o.withOps ((thrifty_lazy h f y eβ ok hn ha pk).exp_pw r.outer hu (x.seeing _) (hl.seeing _) ..)⟩

end Sylvanite.Final
