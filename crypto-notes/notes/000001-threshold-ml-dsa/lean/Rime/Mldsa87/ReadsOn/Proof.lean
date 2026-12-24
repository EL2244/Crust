import Rime.Mldsa87.ReadsOn.Statement
import Rime.Mldsa87.Proof.Game.MassWork
import Rime.Mldsa87.Proof.Game.RareUntil
import Rime.Mldsa87.Standard.Proof
import Fips204.ReadsOn.Wide.Proof
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.ReadsOn
open Common Common.Hop _root_.ReadsOn Rime.Mldsa87.Encoding

theorem sizes {ρ : Row} (h : ρ ∈ allowed) : ρ.n ≤ 8 ∧ ρ.K ≤ 240 := by
  obtain ⟨r, hr, K, _, k, rfl⟩ := mem_allowed.1 h
  have : ∀ r ∈ rows, r.n ≤ 8 ∧ r.K ≤ 240 := by decide
  exact ⟨(this r hr).1, k.trans (this r hr).2⟩
theorem long {ρ : Row} {W : World ρ.n} (w : Wire (setting ρ W)) : 256 ≤ (code w).L := by
  show 256 ≤ 1000 + _ + _ + _
  omega
theorem work_le {ρ : Row} (h : ρ ∈ allowed) (W : World ρ.n) : Keygen.work (setting ρ W) (Share.work ρ) ≤ 2 ^ 24 := by
  obtain ⟨n, K⟩ := sizes h
  have p : (pieceSets (setting ρ W)).length ≤ 256 :=
    (List.length_filterMap_le _ _).trans (by rw [List.length_range]; exact Nat.pow_le_pow_right (by norm_num) n)
  have a : (setting ρ W).width + 1 ≤ 265 := by unfold Setting.width; have : (setting ρ W).n = ρ.n := rfl; omega
  have b : Share.work ρ ≤ 40 * 241 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.pow_le_pow_left a 2
  unfold Keygen.work; omega
theorem step : Step := by
  intro ρ hρ W x w whole k least weak A v N hv hM
  refine ⟨long w, fun F => ?_⟩
  obtain ⟨a, b, c⟩ := work_holds ρ hρ W
  have few {β : Type} {p : X (signer ρ W) β} (h : Law.Calls (fun _ => true) p (Keygen.work (setting ρ W) (Share.work ρ))) :
      Law.Calls (hash w whole (long w)).isH (p.via (both (code w) whole).text) (2 ^ 24) := by
    refine Law.calls_mono (calls_via (k := 1) h fun z => ?_) (by simpa using work_le hρ W)
    cases z with
    | a rho =>
      have : Law.Calls (hash w whole (long w)).isH (Wide.expandA (V := (both (code w) whole).V) Wide.shake rho) (8 * (7 * 0)) :=
        calls_each fun r => calls_each fun s => Law.calls_map.2 (calls_call _ le_rfl)
      have e : (both (code w) whole).text (.a rho) = Wide.expandA Wide.shake rho >>= pure := rfl
      rw [e, bind_pure]; exact Law.calls_mono this (by simp)
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
  have := _root_.ReadsOn.Wide.within_on (hash w whole (long w)) (o := Sum.isLeft) (f := setup.via (both (code w) whole).text) (h := host x (both (code w) whole))
    (l := fun f s => (final k least weak (f, 0) s).via (both (code w) whole).text) (fun x e => ?_) (few a) (fun x s e => ?_)
    (fun f s => few (c ..)) hv hM ⟨F.σ, F.same, F.first, F.host, fun f => F.last (f, 0), F.starts, F.oracle, F.moves, fun f => F.ends (f, 0)⟩
  · unfold chance game
    rw [Rarely.chance_map, Rarely.chance_map]
    exact this
  · rcases x with (y | y) | y
    · exact ⟨.inl y, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ whole y, fun _ => rfl⟩
    · cases e
  · rcases x with y | y
    · exact (e rfl).elim
    · exact few (b ..)
theorem Wins.mono {ρ : Row} {W : World ρ.n} {x} {w : Wire (setting ρ W)} {whole k f weak A y z} (h : Wins x w whole k f weak A y) (e : y ≤ z) :
    Wins x w whole k f weak A z := h.imp fun _ h => h.mono e
theorem lead_of (h : Numbers.Hedged) (h' : Numbers.NamedRnd) : Lead := fun ρ hρ W U dl f c x k weak q N w whole A ok u hw hq hN =>
  have s (l) {y} (e : chance x _ k l weak A ≤ y) := (step ρ hρ W x w whole k l weak A _ N ((meets _ _ _ _ _).1 A q hq) hN).mono
    (add_le_add e (_root_.ReadsOn.Wide.counted_one _ _).le)
  ⟨fun δ d g => (h ρ hρ W U dl f c δ d x k weak q N w whole A g ok u hw hq hN).imp (s _) (s _),
    (h' ρ hρ W U dl f c x k weak q N w whole A ok u hw hq hN).imp (s _) (s _)⟩
theorem quantum_of (h : Identity.Quantum) : Quantum := fun ρ hρ W C' ld y f ok δ d x k weak N g t u w hw whole F q l c hF hN =>
  have s (e) {z} (e' : chance x _ k e weak F.shadow ≤ z) := (step ρ hρ W x w whole k e weak F.shadow _ N ((meets _ _ _ _ _).2 F q l c hF) hN).mono
    (add_le_add e' le_rfl)
  ((h ρ hρ W C' ld y f ok δ d x k weak _ N g t u).2 w hw whole _ ⟨F, q, l, c, rfl, rfl, hF⟩ hN).imp (s _) (s _)
theorem own_chance {I Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {H : HashAt ν short87} {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {o A y} (e : WithinGames (Game.on ν f h l) H o A y) :
    (Game.on ν f h l).chance A ≤ y :=
  have u {β : Type} {bad} (p : Prog Z V β) : _root_.ReadsOn.Until bad Eq (raise (lower p)) p := by rw [raise_lower]; exact .refl _
  e ⟨σ, Eq, f, h, l, (u _).pair, fun _ _ _ _ e => e ▸ (u _).pair, fun _ _ _ _ e => e ▸ (u _).pair, fun _ _ _ e => e ▸ (u _).mono fun _ _ e => e ▸ id⟩
theorem pins : Pins := fun _ _ w _ => ⟨fun h _ => congrArg (Prog.ask _) (funext fun o => congrArg Prog.ret (funext fun i => by
    show Whole.stream (n := (code w).L) o (0 + i.val) = _
    rw [Nat.zero_add]; exact dif_pos (i.2.trans_le h))), fun _ _ _ _ _ _ h => h.elim fun _ => own_chance⟩
theorem challenge : Challenge := fun X b ct hb h =>
  let ⟨c, h1, h2⟩ := _root_.ReadsOn.Wide.sameChallenge X b ct hb h
  ⟨c, h1, Fips204.Mldsa87.ball_out (b := { b with ball := 256 }) le_rfl h2⟩
end Rime.Mldsa87.MaskedForm.Model.ReadsOn
