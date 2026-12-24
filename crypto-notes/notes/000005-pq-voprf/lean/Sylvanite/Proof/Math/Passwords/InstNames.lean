import Sylvanite.Proof.Math.Passwords.InstRogue
import Sylvanite.Proof.Math.Passwords.HardenOblNames
/-! Obliviousness without the decoy secret, and with it at the cost of one secret. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Final.Uc Sylvanite.Comp

variable {Leak : Type} {M : Model Bytes H} {shape : Bytes → Option Shape}

def unveiled_covered (d b U) : Covered (unveiled shape d b) Blind.weights U :=
  { blind_covered shape b U with
    costed := fun a => have C := Obl.unveiled_costed shape d b a
      { I := fun _ => C.I 0, init := C.init, step := fun q _ s h => C.step q 0 s h, tick := fun n _ => C.tick n 0 } }

variable {Γ : Played M Leak} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {a c : ℕ}
  {ver off : Bool} {o : Oprf M Leak} {L lossP lossR A B I}

theorem three_le (u : Terms L lossP A B) (b : Budget) : let T := a * b.hash + (2 * c + 6) * b.calls
    L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits)) ≤ 3 * A (rogueWork a c b) := by
  have w : a * b.hash + (2 * c + 6) * b.calls + 2 ≤ rogueWork a c b := by unfold rogueWork; nlinarith
  exact (add_le_add (add_le_add (u.coll w) (u.collP w)) (u.search w)).trans_eq (by ring)

theorem unveiled_of (u : Terms L lossP A B) (h : Worlds hard Γ S a c ver o Class.all off L lossP lossR I) :
    Unveiled Γ shape o (rogueWork a c) fun T => 6 * A T := fun d Z b T hd ⟨hA, f⟩ h0 => by
  obtain ⟨l, -, cp, s, -, N⟩ := h _ _ _ f hA.pos
  refine (two_le (a := 0) (N rfl rfl (Obl.unveiled_linear _ _ _) trivial (unveiled_covered ..) hA)
    (N rfl rfl (Obl.unveiled_linear _ _ _) trivial (unveiled_covered ..) hA)
    ((Obl.unveiled_hybrid hard S ver shape Z s.flat hA.hash hA.calls l cp h0 hd).trans ?_)).trans_eq
    (by rw [zero_add]; rfl)
  rw [zero_add]
  exact (mul_le_mul_right (three_le u b) 2).trans_eq (by ring)

variable (hard Γ S a c ver o L lossP) in
/-- Ideal worlds in which one secret costs as much as no call on it. -/
def Lone : Prop := ∀ n k T, o.fits n k T → 0 < n.key → ∃ (ef : Effect Digest) (blank : Digest)
  (X : Simulator M (ef.world encD blank) Leak), Laws (ef.model blank) L ∧ CollP (ef.model blank) encD lossP ∧
    OneSecret (ef.model blank) (fun T => L.keys T 0) ∧ Steps X a c ∧ Close' Class.all Γ hard S X ver o n k T

theorem lone_of {N : Model Pw.X (RX Digest)} {k k'} (h : OneSecret N k) (e : ∀ T l, k T l = k' T l) :
    OneSecret N k' := (funext₂ e : k = k') ▸ h

theorem _root_.Sylvanite.Pw.RomSim.lone (h : RomSim hard Γ S a c ver o) :
    Lone Γ S hard a c ver o Loss.rom fun T => (T + 2) ^ 2 * (1 / 2 ^ num(digestBits)) :=
  have ⟨_, s, _, N⟩ := h
  fun _ _ _ f u => ⟨_, _, _, laws_rom _, collP_rom reg_encD, lone_of (oneSecret_rom _) (by simp [Loss.rom]),
    s.rom, N _ _ _ f u⟩

theorem _root_.Sylvanite.Pw.QromSim.lone {R blank X}
    (h : QromSim hard Γ S a c ver o Class.all (R := R) (blank := blank) X) :
    Lone Γ S hard a c ver o Loss.qrom fun T => 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * (1 / 2 ^ num(digestBits)) :=
  fun _ _ _ f u =>
    have ⟨s, N⟩ := h _ _ _ f u
    ⟨_, _, _, laws_qrom .., collP_quantum reg_encD, lone_of (oneSecret_qrom _ _) (by simp [Loss.qrom]),
      s.qrom, N⟩

/-- The decoy secret's term is `B 0 T`, where `Terms` has `B q T` for `q` calls: it depends on the calls only
through the work `T`. -/
theorem oblivious_lone (u : Terms L lossP A B) (h : Lone Γ S hard a c ver o L lossP) :
    Oblivious Γ shape o (rogueWork a c) fun _ T => 6 * A T + 2 * B 0 T := fun Z b T ⟨hA, f⟩ => by
  obtain ⟨ef, blank, X, l, cp, k, s, N⟩ := h _ _ _ f hA.pos
  have hD : Calls Z (Sum.elim Blind.renames fun _ => 0) b.calls := Cost.mono_weight (by
    rintro (_ | q | _)
    · exact le_rfl
    · show q.renames ≤ 1
      unfold Blind.renames; split <;> (try split_ifs) <;> omega
    · exact le_rfl) hA.calls
  refine (two_le (a := 0) (N rfl rfl (oblivious_linear _ _) trivial (blind_covered ..) hA)
    (N rfl rfl (oblivious_linear _ _) trivial (blind_covered ..) hA)
    ((Obl.names_hybrid hard S ver shape Z s.flat hA.hash hA.calls l cp k hD).trans ?_)).trans_eq
    (by rw [zero_add]; rfl)
  have w : a * b.hash + (2 * c + 6) * b.calls + 2 ≤ rogueWork a c b := by unfold rogueWork; nlinarith
  rw [zero_add]
  refine (mul_le_mul_right (add_le_add (three_le u b) (?_ : _ ≤ B 0 (rogueWork a c b))) 2).trans_eq (by ring)
  unfold Obl.decoy; split_ifs
  exacts [zero_le, u.keys256 (by omega) (by omega) le_rfl]

end Sylvanite.Pw.Harden
