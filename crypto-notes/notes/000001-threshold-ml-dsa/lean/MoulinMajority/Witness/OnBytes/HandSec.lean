import MoulinMajority.Witness.OnBytes.Bar
import MoulinMajority.Witness.OnBytes.Low
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness
open Common (Layer Game Nothing)
variable {G : Setup}

def prfV (k : Kit G) (g : Tab k) (key : Bytes) (w : String) (parts : List Bytes) : Stream :=
  g (funAt k (.prf key (label w) (encode parts)))
def gV (k : Kit G) (g : Tab k) (w : String) (parts : List Bytes) : Stream := g (funAt k (.g (label w) (encode parts)))

section
variable (k : Kit G) (g : Tab k) (m : (Mid G).σ) (lo : (Lows k).σ)

theorem hand_hash (y : Bytes) (h : (SecretCall.hash (G := G) y).kept = false) :
    ((List.ofFn (g (funAt k (.hash y))) : Bytes), (m, lo)) ∈ (fixed g (raise (handler k (.sec (.hash y) h) (m, lo)))).support :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem hand_run (n : ℕ) (y : List Bytes) (h : (SecretCall.run (G := G) n y).kept = false) :
    (lo.1.names.length, (m, ({ lo.1 with names := lo.1.names ++ [(prfV k g (lo.1.pairs.getD n []) "run" y).read 0 64] }, lo.2))) ∈
      (fixed g (raise (handler k (.sec (.run n y) h) (m, lo)))).support :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem hand_tag (n : ℕ) (y : List Bytes) (h : (SecretCall.tag (G := G) n y).kept = false) :
    ((prfV k g (lo.1.pairs.getD n []) "echo" y).read 0 32, (m, lo)) ∈
      (fixed g (raise (handler k (.sec (.tag n y) h) (m, lo)))).support :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem hand_check (n : ℕ) (y : List Bytes) (τ : Bytes) (h : (SecretCall.check (G := G) n y τ).kept = false) :
    (decide (τ = (prfV k g (lo.1.pairs.getD n []) "echo" y).read 0 32), (m, lo)) ∈
      (fixed g (raise (handler k (.sec (.check n y τ) h) (m, lo)))).support :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem hand_brief (n : ℕ) (key : Bool) (y : List Bytes) (h : (SecretCall.commitHash (G := G) n key y).kept = false) :
    ((gV k g (if key then "key" else "seed") (lo.1.names.getD n [] :: y)).read 0 192, (m, lo)) ∈
      (fixed g (raise (handler k (.sec (.commitHash n key y) h) (m, lo)))).support :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem hand_pair (hh : Party G) (ct : Bytes) (n : ℕ) (x y : List Bytes) (h : (SecretCall.pair hh ct n x y).kept = false) :
    (lo.1.pairs.length, (m, ({ lo.1 with pairs := lo.1.pairs ++
        [xor64 (prfV k g (lo.1.kems.getD n []) "pair" x) (prfV k g (ringKey k lo.2 hh ct) "pair" y)] }, lo.2))) ∈
      (fixed g (raise (handler k (.sec (.pair hh ct n x y) h) (m, lo)))).support :=
  (PMF.mem_support_pure_iff _ _).2 rfl
end
end MoulinMajority.ByteMove.Wit
