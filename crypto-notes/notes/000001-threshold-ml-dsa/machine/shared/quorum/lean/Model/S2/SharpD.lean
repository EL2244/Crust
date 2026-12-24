import Model.S2.Store
namespace E2E.S2
open MM Fields Classical Skel Skel.Q E2E E2E.RO E2E.SB
variable {K : Kem1}

def isPk : BQ K → Nat | .ro (.key _ (.rcpt ..)) => 0 | .ro (.key ..) => 1 | _ => 0
/-- Reads under keys of the KEM at points that were asked before are paid once, and r counts the calls isPk. -/
def errS (γ e₁ e₂ e₃ : Rat) (q r n m nc : Nat) : Rat :=
  δBox γ nc m (2 * n) + (1 + e₁⁻¹) * (q * (4 * (1 / 2 ^ 256 + m * (1 / 2 ^ 512)))) +
  ((1 + e₃⁻¹) * (n * (1 / 2 ^ 512)) + (1 + e₁⁻¹) * (m * (1 / 2 ^ 512)) + (1 + e₂⁻¹) * (1 / 2 ^ 256)) * (4 * (q + r : Nat))
def NeverQ {X Y Q A : Type} {R : Reg X Y} : QP R Q A Bool → Prop
  | .ret b => b = false
  | .ask _ k => ∀ a, NeverQ (k a)
  | .coin _ k => ∀ b, NeverQ (k b)
  | .meas _ k => ∀ o, NeverQ (k o)
  | .qry _ k => NeverQ k
inductive CutsQ {R : OReg K} : QP R (BQ K) (BA K) Bool → QP R (BQ K) (BA K) Bool → Prop
  | win (T) : CutsQ T (.ret true)
  | lose {T} (T') : NeverQ T → CutsQ T T'
  | coin {β : Type} (d : Dist β) {f g} : (∀ b, d.Supp b → CutsQ (f b) (g b)) → CutsQ (.coin d f) (.coin d g)
  | meas {β : Type} (I : Ins R β) {f g} : (∀ b, CutsQ (f b) (g b)) → CutsQ (.meas I f) (.meas I g)
  | qry (u) {f g} : CutsQ f g → CutsQ (.qry u f) (.qry u g)
  | ask (q) {f g} : (∀ h, q ≠ .tell h) → (∀ a, CutsQ (f a) (g a)) → CutsQ (.ask q f) (.ask q g)
  | tell (h) {f g} : (∀ v, CutsQ (f (.bytes v)) (g (.bytes v))) → g (.bit false) = .ret true → CutsQ (.ask (.tell h) f) (.ask (.tell h) g)
def StmtBoxS (K : Kem1) : Prop := ∀ (cd : Codec) (δ γ : Rat), K.toKem.Good δ γ → ∀ (e₁ e₂ e₃ : Rat), 0 < e₁ → 0 < e₂ → 0 < e₃ →
  ∀ (R : OReg K) (nk cm q np r n m nc : Nat) (T T' : QP R (BQ K) (BA K) Bool), CutsQ T T' → T.Budget (fun _ => 0) 1 q → T.Budget isPair 0 np →
  T.Budget isPk 0 r → T.Budget BQ.isCall 0 n → T.Budget BQ.isOwn 0 m → T.Budget BQ.isCheck 0 nc → ∀ zs : List (Call K), zs.Nodup →
  (∀ x ∈ R.pts, x ∈ zs) → ∀ τ : Table Bytes Y, mean R zs (plainT cd nk cm T false (· ∈ zs) [] ({ τ := τ }, {})) ≤
      facB e₁ e₂ e₃ q np n * (mean R zs (idealT cd nk cm false T' [] ({ τ := τ }, {})) + (errS γ e₁ e₂ e₃ q r n m nc - nc / 2 ^ 256))

end E2E.S2
