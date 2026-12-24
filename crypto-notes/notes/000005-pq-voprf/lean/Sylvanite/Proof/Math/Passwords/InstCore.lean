import Sylvanite.Spec.Math.Passwords.InstCore
import Sylvanite.Spec.Passwords.OprfTerms
import Sylvanite.Proof.Math.Passwords.InstBase
import Sylvanite.Proof.Math.Passwords.InstNum
import Sylvanite.Proof.Math.Passwords.QromWorld
import Sylvanite.Spec.Passwords.Claims
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.Oracle.Hidden
/-! What the games need of a simulation theorem, in one form for both oracle models. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp

variable {Leak Leak' G α : Type} {RG : G → Type} {M : Model Bytes H}

theorem reg_encD (k : Bytes) : Pr (PMF.uniformOfFintype Digest) (encD · = k) ≤ 1 / 2 ^ num(digestBits) := by
  refine (Hidden.pr_unif_unique fun a b e e' => encD_injective (e.trans e'.symm)).trans_eq ?_
  rw [Nizk.KeyCfg.card_digest]; simp

variable (hard : Stretch → Bytes → Bytes → Bytes)

variable {hard} {g : Game G RG α} {w : Weights G} {A : Adv M Leak G RG α} {b : Budget}

theorem Covered.calls (C : Covered g w b.keys) (h : w.Bounds A b) (p : Price) (hp : p.rand = 0) {k n} {x : G → ℕ}
    (hv : ∀ q, C.v p q ≤ k * x q) (hx : Calls A (Sum.elim x fun _ => 0) n) {y : Uc.Call free → ℕ}
    (hy : ∀ q, y q ≤ p.uc q) : Calls (env hard g A) y (k * n) := by
  have := envOf_cost hard (C.costed p) (fun _ => 0) (A := A) (n := k * n)
    ((Cost.smul k hx).mono_weight (by rintro (_ | q | _) <;> simp [hv]))
    (Cost.mono_weight (by rintro (_ | q | _) <;> simp [C.u_le]) h.keys)
  rw [hp, zero_add] at this
  exact this.mono_weight (by rintro (_ | q) <;> simp [hy])

theorem Covered.within (C : Covered g w b.keys) (h : w.Bounds A b) :
    Within (env hard g A) Call.srvCalls Call.cliCalls (w.count b) ∧
      Calls (env hard g A) Call.wHash (w.blocks * b.calls) := by
  have B := envOf_bound hard (A := A) (fun a => C.costed a) h.hash
    (Cost.mono_weight (by rintro (_ | q | _) <;> simp [C.u_le]) h.keys)
    ((Cost.smul w.blocks h.calls).mono_weight (by rintro (_ | q | _) <;> simp [C.block]))
    (h.keys.mono_weight (by rintro (_ | q | _) <;> simp [C.gen]))
    ((Cost.smul w.evals h.calls).mono_weight (by rintro (_ | q | _) <;> simp [C.eval]))
    ((Cost.smul w.loads h.calls).mono_weight (by rintro (_ | q | _) <;> simp [C.load]))
    ((Cost.smul w.sessions h.own).mono_weight (by rintro (_ | q | _) <;> simp [C.start]))
    ((Cost.smul w.sessions h.own).mono_weight (by rintro (_ | q | _) <;> simp [C.fin]))
  simp only [zero_add] at B
  have m : ∀ {y y' : Uc.Call free → ℕ} {n}, Calls (env hard g A) y n → (∀ q, y' q ≤ y q) → Calls (env hard g A) y' n :=
    fun c e => Cost.mono_weight (by rintro (_ | q) <;> simp [e]) c
  refine ⟨⟨?_, m B.key ?_, m B.upkeep ?_, m B.eval ?_, m B.value ?_, m B.value ?_, m B.value ?_, m B.value ?_,
    m B.load ?_, m B.start ?_, m B.finish ?_⟩, C.calls h { block := 1 } rfl C.block h.calls ?_⟩
  · have := envOf_cost hard (C.costed {}) (Sum.elim M.cost fun _ => 1) (A := A) (n := b.hash)
      (h.hash.mono_weight (by rintro (_ | q | _) <;> simp [C.none]))
      (Cost.mono_weight (by rintro (_ | q | _) <;> simp [C.u_le]) h.keys)
    rw [show ({} : Price).rand = 0 from rfl, zero_add] at this
    exact this.mono_weight (by rintro (_ | q) <;> simp)
  all_goals rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    simp [Call.srvCalls, Call.cliCalls, Cli.shape, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
      Srv.wSession, Srv.wFinish, Cli.wLoad, Cli.wStart, Cli.wFinish, Call.wHash, Price.uc]

theorem Covered.corrupts (C : Covered g w b.keys) (h : w.Bounds A b) :
    Calls (env hard g A) Call.wCorrupt (w.extra b).2 :=
  C.calls h { corrupt := 1 } rfl C.corrupt h.thefts (by
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Call.wCorrupt, Price.uc])

section
variable {O : Type} {W : World Bytes H O} (X : Simulator M W Leak)
variable {X} in
theorem Steps.flat {a c} (h : Steps X a c) (q s) : (X.step q s).Cost
    (Sum.elim (Sum.elim W.M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun q => a * Sum.elim M.cost (fun _ => 1) q) (fun _ => c) q) :=
  (h q s).mono (by rcases q with q | q; exacts [le_rfl, by cases q <;> simp [callPrice]])
end

section
variable {O : Type} [Fintype O] [Nonempty O] {ob : O → Bytes} {a c : ℕ}
theorem Steps.rom {X : Simulator M (World.rom Bytes H ob) Leak} (h : Steps X a c) : Steps (upSimRom X) a c :=
  fun q s => upSimRom_cost X (h q s)
theorem Values.rom {X : Simulator M (World.rom Bytes H ob) Leak} (h : Values X) : Values (upSimRom X) :=
  fun q s => upSimRom_cost X (h q s)
theorem Steps.qrom {R blank} {X : Simulator M (World.qrom H R ob blank) Leak} (h : Steps X a c) :
    Steps (upSim X) a c := fun q s => Cost.subst (by
  rintro (((I | q) | x) | t) <;> exact Cost.ask
    (R := SumR (SumR (Effect.world (Effect.quantum O R) ob blank).M.RE (RX O)) _) _) (h q s)
end

/-- For environments within the counts, the scheme is within `ε` of the functionality with the simulator `X`. -/
def Near {W : World Bytes H Digest} (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool) (n : Count) (g : ℕ)
    (ε : Env M free Leak Bool → ℝ≥0∞) : Prop :=
  ∀ Z, Within Z Call.srvCalls Call.cliCalls n → Calls Z Call.wHash g → ucAdv S X ver ⊤ Z ≤ ε Z

theorem Near.game {W : World Bytes H Digest} {S : Scheme Bytes H Leak} {X : Simulator M W Leak} {ver ε}
    (h : Near S X ver (w.count b) (w.blocks * b.calls) ε) (C : Covered g w b.keys) (hA : w.Bounds A b) :
    ucAdv S X ver ⊤ (envOf hard g A) ≤ ε (env hard g A) :=
  (ucAdv_prune ..).symm.trans_le (h _ (C.within hA).1 (C.within hA).2)

theorem Near.close {W : World Bytes H Digest} {S : Scheme Bytes H Leak} {X : Simulator M W Leak} {ver fits n k T}
    {ε : Count → ℕ × ℕ → ℕ → Env M free Leak Bool → ℝ≥0∞} (h : Near S X ver n k.1 (ε n k T)) :
    Close' Class.all (fun g => g.play S hard) hard S X ver (oprfOf hard fits ε) n k T := by
  rintro G RG α g w b A rfl rfl l - C hA
  exact (play_adv hard S X ver l A).trans_le (h.game C hA)

variable (Γ : Played M Leak) (hard) (S : Scheme Bytes H Leak) (a c : ℕ) (ver : Bool) (o : Oprf M Leak)

def RomSim : Prop := ∃ X, RomSimBy hard Γ S a c ver o X

/-- A world and a simulator. -/
structure Ideal (M : Model Bytes H) (Leak : Type) where
  ef : Effect Digest
  blank : Digest
  X : Simulator M (ef.world encD blank) Leak

noncomputable def Ideal.rom (X : Simulator M (World.rom Bytes H encD) Leak) : Ideal M Leak := ⟨_, _, upSimRom X⟩
noncomputable def Ideal.qrom {R blank} (X : Simulator M (World.qrom H R encD blank) Leak) : Ideal M Leak := ⟨_, _, upSim X⟩

/-- A quantum simulator for each number of keys. -/
def QromSim (cls : Class) {R : ℕ → Quantum.Reg Pw.X} {blank} (X : ∀ u, Simulator M (World.qrom H (R u) encD blank) Leak) :
    Prop := ∀ n k T, o.fits n k T → 0 < n.key → Steps (X n.key) a c ∧ Close' cls Γ hard S (upSim (X n.key)) ver o n k T

/-- An ideal world with its laws for each number of keys. -/
def Worlds (cls : Class) (off : Bool) (L : Loss) (lossP : ℕ → ℝ≥0∞) (lossR : ℕ → ℝ≥0∞ → ℝ≥0∞) (I : ℕ → Ideal M Leak) :
    Prop := ∀ n k T, o.fits n k T → 0 < n.key → let J := I n.key
  Laws (J.ef.model J.blank) L ∧ VLaws J.ef J.blank L lossR ∧ CollP (J.ef.model J.blank) encD lossP ∧ Steps J.X a c ∧
    (off → IsEmpty J.ef.E ∧ Values J.X) ∧ Close' cls Γ hard S J.X ver o n k T

variable {hard Γ S a c ver o} in
theorem RomSimBy.worlds {X} (h : RomSimBy hard Γ S a c ver o X) : Worlds hard Γ S a c ver o Class.all true Loss.rom
    (fun T => (T + 2) ^ 2 * (1 / 2 ^ num(digestBits))) (fun T lam => T * lam) fun _ => .rom X :=
  fun _ _ _ f u => ⟨laws_rom _, vlaws_rom _, collP_rom reg_encD, h.1.rom,
    fun _ => ⟨inferInstanceAs (IsEmpty Empty), h.2.1.rom⟩, h.2.2 _ _ _ f u⟩

variable {hard Γ S a c ver o} in
theorem QromSim.worlds {cls : Class} {R blank X} (h : QromSim hard Γ S a c ver o cls (R := R) (blank := blank) X) :
    Worlds hard Γ S a c ver o cls false Loss.qrom (fun T => 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * (1 / 2 ^ num(digestBits)))
      (fun T lam => 4 * Quantum.rt (T * (T * lam))) fun u => .qrom (X u) :=
  fun _ _ _ f u => ⟨laws_qrom .., vlaws_qrom .., collP_quantum reg_encD, (h _ _ _ f u).1.qrom, nofun, (h _ _ _ f u).2⟩

def Game.Costed.relax {a v₀ v₀' v u U} (C : g.Costed a v₀ v u U) (h : v₀ ≤ v₀') : g.Costed a v₀' v u U :=
  { C with init := C.init.mono (fun _ => id) h }

theorem one_le {p h : PMF Bool} {a e d : ℝ≥0∞} (he : adv p h ≤ e) (hh : h true ≤ a + d) : p true ≤ a + e + d :=
  (le_add_adv p h).trans ((add_le_add hh he).trans_eq (add_right_comm ..))

theorem two_le {p p' h h' : PMF Bool} {a e e' d : ℝ≥0∞} (he : adv p h ≤ e) (he' : adv p' h' ≤ e')
    (hh : adv h h' ≤ a + d) : adv p p' ≤ a + e + e' + d :=
  (adv_triangle p h p').trans <| (add_le_add he ((adv_triangle h h' p').trans
    (add_le_add hh ((adv_comm ..).trans_le he')))).trans_eq (by ring)

end Sylvanite.Pw
