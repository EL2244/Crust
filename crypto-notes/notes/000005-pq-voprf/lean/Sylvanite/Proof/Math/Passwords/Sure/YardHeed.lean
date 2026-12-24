import Sylvanite.Proof.Math.Passwords.Sure.Kit
import Sylvanite.Proof.Math.Passwords.Sure.YardCost
import Sylvanite.Proof.Math.Passwords.Sure.YardFair
import Sylvanite.Proof.Math.Passwords.LiveRaid
/-! From an invariant in the ideal world to the bound on `heeded` for the web server's machine. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Uc Final.Model Sylvanite.Comp
open Raid.Clash (V Apart)
open Raid (raidWork)
variable [Raid.Channel] {G α : Type} {RG : G → Type}

/-- An invariant under `Sure.Tr` that excludes a win. -/
structure Guards (hard : Stretch → Bytes → Bytes → Bytes) (ver : Bool) (g : Game G RG α) where
  I : (Bytes → Prop) → (Bytes → Block) → (Index → Bytes → Bytes → Bytes) → g.σ ℕ ℕ ℕ → V → Prop
  init : ∀ L f F, Along (Sure.Tr L f F hard ver) (I L f F) g.init ⟨[], [], [], []⟩
  step : ∀ L f F, Apart L f → ∀ q s v, I L f F s v → Along (Sure.Tr L f F hard ver) (fun o => I L f F o.2) (g.step q s) v
  tick : ∀ L f F k s v, I L f F s v → I L f F (g.tick k s) v
  judge : ∀ L f F a s v, I L f F s v → g.judge a s = false

variable {Leak : Type} {M : Model Bytes H} {L lossP A B} {a c : ℕ} {shape : Bytes → Option Shape} {Γ : Played M Leak}
  {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {ver off firm : Bool} {o : Oprf M Leak} {lossR I}
  {rates tenant}

/-- The bound for a linear game on the calls of Yard, at the costs of Yard, in which an invariant of the ideal
world excludes a win (`Guards`). -/
theorem guarded_le (u : Terms L lossP A B) (h : Worlds hard Γ S a c ver o Class.all off L lossP lossR I)
    {g : Game Op Op.Ans α} (l : g.Linear) (C : ∀ U, Covered g Op.weights U) (hv : ∀ U, (C U).v = Op.cost)
    (k : Guards hard ver g) {Z b T} (z : o.Covers Op.weights b T Z) :
    Γ g Z true ≤ o.at' Op.weights b T g Z + (8 * A (raidWork a c b) + 8 * B b.calls (raidWork a c b)) := by
  obtain ⟨hA, ft⟩ := z
  obtain ⟨lw, -, -, s, -, N⟩ := h _ _ _ ft hA.pos
  refine (one_le (a := 0) (N rfl rfl l trivial (C _) hA) ?_).trans_eq (by rw [zero_add]; rfl)
  rw [zero_add]
  let p : Price := { block := 1, gen := c, corrupt := c, eval := 2 * c, load := c, start := c, fin := c + 1 }
  refine (Sure.hybrid_le hard ver S _ g lw (T := a * b.hash + (6 * c + 10) * b.calls) ?_
    k.I k.init k.step k.tick k.judge).trans ?_
  · refine (hybProg_cost hard S ver (X := (I (Op.weights.count b).key).X) (w := Sum.elim (Model.cost _) fun _ => 1)
      (wh := 1) (wp := 1) (x := fun q => a * Sum.elim M.cost (fun _ => 1) q) (c := fun _ => c)
      ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => Cost.ask _, s.flat⟩ (a := p)
      ⟨le_rfl, le_rfl, fun _ => le_rfl, fun _ _ _ => by simp only [p]; omega, fun _ => le_rfl,
        fun _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩ ((C _).costed p) (n := a * b.hash + (6 * c + 10) * b.calls) ?_
      (Cost.mono_weight (by rintro (_ | q | _) <;> simp [(C _).u_le]) hA.keys)).mono (fun _ => id) (by simp [p])
    refine ((Cost.smul a hA.hash).add (Cost.smul (6 * c + 10) hA.calls)).mono_weight ?_
    rintro (_ | q | _)
    · simp
    · rw [hv]
      cases q <;> simp [Op.cost, Bill.opening, Bill.closing, Op.weights, p] <;> omega
    · simp
  · refine (u.coll (T := raidWork a c b) (by unfold raidWork; nlinarith [Nat.zero_le (c * b.calls)])).trans ?_
    exact (le_mul_of_one_le_left zero_le (by norm_num)).trans le_self_add

theorem heeded_of (u : Terms L lossP A B) (h : Worlds hard Γ S a c ver o Class.all off L lossP lossR I)
    (k : Guards hard ver (eye shape rates tenant firm).heeded) :
    (eye shape rates tenant firm).Heeded Γ o Op.weights fun b => 8 * A (raidWork a c b) + 8 * B b.calls (raidWork a c b) :=
  fun _ _ _ z => guarded_le u h (eye_fair shape rates tenant firm).heeded (fun U => (failing_covered shape rates tenant firm U).watch)
    (fun _ => rfl) k z

theorem heeded_rom {Γ : Played Rom Leak} {o : Oprf Rom Leak} {X} (h : RomSimBy hard Γ S a c ver o X)
    (k : Guards hard ver (eye shape rates tenant firm).heeded) :
    (eye shape rates tenant firm).Heeded Γ o Op.weights fun b => romErr b.calls (raidWork a c b) :=
  romErr_eq ▸ heeded_of terms_rom h.worlds k

end Sylvanite.Pw.Yard
