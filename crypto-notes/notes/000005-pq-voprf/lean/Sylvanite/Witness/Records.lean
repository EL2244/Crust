import Sylvanite.Spec.Sponge.SharpClaims
import Sylvanite.Spec.Sponge.Defined
import Sylvanite.Spec.Traced.Final.DefinedDefs
/-!
The bounds inside the records of `time` and inside those on failures in `live` and `perm`, each written out once more. A theorem
that assumes a whole record can rest on any of its fields; these fail if a single field is loosened.
-/
open ENNReal
namespace Sylvanite.Witness.Records
open Final Model Scheme Cost

variable {Z : Suite} {L : Type} {S : Scheme Final.Bytes (Bridge.RB Final.Bytes Block) L} {Y : Simulator Rom Rom L} {k : Numbers}

section
variable {r : Rates} {M : Machines Z L}

/-- Forgery, POPRF, forgery with all calls and passwords, in steps. -/
theorem sharp {Γ : Play Rom L} (h : Sharp r Γ S Y M k) :
    (∀ A (n : Count) x T t l m, AtServers A { n with check := x.tests } → Checks A x m →
      Wide A srvNums srvStrs forged (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 → n.value = 0 → n.session = 0 → n.close = 0 →
      strings n + (32 + r.weight) * x.tests ≤ T → Γ.servers (S.omu (untimed A)) ≤ server M k (M.omu · A) n.key T) ∧
    (∀ A n x T t l m, AtServers A n → Asks A srvStrs corrupts x m → Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l →
      0 < n.key → n.key < 2 ^ 60 → strings n + r.weight * x.tests ≤ T →
      gap (Γ.servers (untimed A)) (S.ideal Y (untimed A) true) ≤ server M k (M.prf n.key · A) n.key T + k.client n.session T) ∧
    (∀ A n x T t l m, AtServers A n → Asks A srvStrs corrupts x m → Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l →
      0 < n.key → n.key < 2 ^ 60 → strings n + r.weight * x.tests ≤ T →
      Γ.servers (S.omu (untimed A)) ≤ server M k (M.prf n.key · A) n.key T + k.client n.session T) ∧
    ∀ g p A B n x T t l m, Within A Pw.srvCalls Pw.cliCalls n → Alike B (drawn A) → Within B Told.srvCalls Told.cliCalls n →
      Asks B toldStrs Told.spare x m → Wide B toldNums toldStrs (fun _ => []) (fun _ => 1) n t l → 0 < n.key → n.key < 2 ^ 60 →
      strings n + r.weight * x.tests ≤ T →
      Γ.pw g p (untimed A) ≤ p + server M k (M.pw n.key · B) n.key T + k.client n.session T + k.client n.start T :=
  ⟨fun A n x T t l m a b c d e f g i j => (h.omu A n x T t l m a b c d e f g i j).1,
    fun A n x T t l m a b c d e f => (h.poprf A n x T t l m a b c d e f).1,
    fun A n x T t l m a b c d e f => (h.omuAll A n x T t l m a b c d e f).1,
    fun g p A B n x T t l m a b c d e f i j => (h.password g p A B n x T t l m a b c d e f i j).1⟩

/-- The same over a permutation. -/
theorem sharpP {d} {Γ : Play Rpm L} (h : SharpP r d Γ S Y M k) :
    (∀ A (n : Count) x N T t l m, AtServersP d.val (silent A) { n with check := x.tests } N → Checks (coded d A) x m →
      WideP A srvNums srvStrs forged (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 → n.value = 0 → n.session = 0 → n.close = 0 →
      strings n + (32 + r.weight) * x.tests ≤ T →
      Γ.servers (S.omu (silent A)) ≤ server M k (M.omu · (coded d A)) n.key T + slack (N + 2 ^ 22)) ∧
    (∀ A n N T t l s m, AtServersP d.val (silent A) n N → Says A srvStrs corrupts s m →
      WideP A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 → strings n + r.weight * n.hash ≤ T →
      gap (Γ.servers (silent A)) (S.ideal ((Shake.sponge.emul d.val).simulator Y) (silent A) true) ≤
        server M k (M.prf n.key · (coded d A)) n.key T + k.client n.session T + slack N) ∧
    (∀ A n N T t l s m, AtServersP d.val (silent A) n N → Says A srvStrs corrupts s m →
      WideP A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 → strings n + r.weight * n.hash ≤ T →
      Γ.servers (S.omu (silent A)) ≤ server M k (M.prf n.key · (coded d A)) n.key T + k.client n.session T + slack (N + 2 ^ 22)) ∧
    ∀ g p A B n N T t l s m, WithinP d.val (silent A) Pw.srvCalls Pw.cliCalls n N → AlikeP B (drawnP A) →
      Within (silent B) Told.srvCalls Told.cliCalls n → Says B toldStrs Told.spare s m →
      WideP B toldNums toldStrs (fun _ => []) (fun _ => 1) n t l → 0 < n.key → n.key < 2 ^ 60 → strings n + r.weight * n.hash ≤ T →
      Γ.pw g p (silent A) ≤ p + server M k (M.pw n.key · (coded d B)) n.key T + k.client n.session T + k.client n.start T + slack N :=
  ⟨fun A n x N T t l m a b c d e f g i j => (h.omu A n x N T t l m a b c d e f g i j).1,
    fun A n N T t l s m a b c d e f => (h.poprf A n N T t l s m a b c d e f).1,
    fun A n N T t l s m a b c d e f => (h.omuAll A n N T t l s m a b c d e f).1,
    fun g p A B n N T t l s m a b c d e f i j => (h.password g p A B n N T t l s m a b c d e f i j).1⟩
end

section
variable {M : Model Final.Bytes (Bridge.RB Final.Bytes Block)} (Γ : Play M L)
  (S : Scheme Final.Bytes (Bridge.RB Final.Bytes Block) L) (ok : Final.Bytes → List Final.Bytes → Prop)
  (fits : ∀ {G RG α}, M.Adv G RG α → (G → List Srv) → Count → ℕ → Prop) (work work' : Count → ℕ) (ε δ : Count → ℕ → ℕ → ℝ≥0∞)

/-- A call fails with probability at most `ε`, and POPRIV1 with each output shown on its own is bounded by `δ`. -/
def Live : Prop :=
  (∀ (A : M.Adv Srv _ Unit) n N T, fits A ([·]) n N → work n ≤ T → Γ.servers (S.failing ok A) ≤ ε n N T) ∧
  ∀ A n N T, fits A Pop1.calls n N → work' n ≤ T → gap (Γ.servers (Prod.fst <$> wrap (transEach false) A ()))
    (Γ.servers (Prod.fst <$> wrap (transEach true) A ())) ≤ δ n N T

variable {Γ S ok fits}

theorem definedIn {seen g F P} (h : DefinedIn Γ S ok fits seen g F P) : Live Γ S ok fits (fun n => (seen n).work)
    (fun n => (seen n).work + g * n.session) F fun n N T => 2 * P (seen n) N T + 2 * F n N T := ⟨h.real, h.popriv1⟩
end

variable {ok f t}

theorem defined [Nonempty (Fin Z.P.m)] {Γ : Play Rom L} {C : Z.Setup} {red} (h : Defined Γ S Y C red k ok f t) :
    Live Γ S ok (fun A s n _ => Within A s (fun _ => []) n) Count.work Count.work (fun n _ T => failBound f t n T)
      (fun n _ T => 2 * k.client n.session T + 2 * failBound f t n T) ∧
    ∀ (A : Rom.Adv Srv _ Unit) n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      S.ideal Y (S.failing ok A) true ≤ failBound f t n T +
        (k.server (against C (red.prf n.key (S.failing ok A))) n.key T + k.client n.session T) :=
  ⟨⟨fun A n _ => h.real A n, fun A n _ => h.popriv1 A n⟩, fun A n T a b c => (h.ideal A n T a b c).1⟩

theorem definedP {l} {Γ : Play Rpm L} (h : DefinedP l Γ S k ok f t) :
    Live Γ S ok (fun A s => WithinP l A s fun _ => []) Count.work Count.work (fun n N T => failBound f t n T + slack N)
      fun n N T => 2 * k.client n.session T + 2 * failBound f t n T + 2 * slack N := ⟨h.real, h.popriv1⟩

open Impl.Code in
theorem definedPT {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {cl : Nizk.ClientCfg P K} {y}
    {D : Data C (proofs C.hashes cl y)} {cx lo hi c l} (h : DefinedPT D cx lo hi c k f t l) (m) :
    Live (tracedPermPlay D cx.s.id m) (D.specL.addLeak (completeP cx P lo hi c m)) (Allowed P.nMain (P.e != 0))
      (fun A s => WithinP l A s fun _ => []) (fun n => (n.told c).work) (fun n => (n.told c).work + 0 * n.session)
      (fun n N T => failBound f t n T + slack N) fun n N T => 2 * k.client n.session T + 2 * (failBound f t n T + slack N) :=
  ⟨(h m).real, (h m).popriv1⟩

end Sylvanite.Witness.Records
