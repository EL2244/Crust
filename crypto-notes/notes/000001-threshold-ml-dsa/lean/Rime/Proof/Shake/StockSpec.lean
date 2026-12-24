import Rime.Proof.Core.Stock.Spec
import Rime.Proof.Shake.Spec
open Rime.Encoding Rime.Model Shared.Games.Roster.Core.Stock
noncomputable section
namespace Rime.Shake.Stock
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Shared.Games.Roster.Core (Shared)
open Shared.Games.Roster.Core.Stock (shake Secret expandA expandS app fromSeed attempt loop)
open Standards.Fips204 (Power2Round)

def onto (L : ℕ) : (z : (Bytes ⊕ Key) ⊕ shake.Z) → Code L (Two Roster.Core.Shared shake.V z)
  | .inl (.inl y) => .ask (.inr y) fun o => .ret ((Whole.stream o).cut 0 256)
  | .inl (.inr rho) => reads L (.a rho)
  | .inr (.inl (rho, c)) => .ask (.inl (B.bytes rho ++ [.ofNat 256 c.1.2, .ofNat 256 c.1.1])) fun x => .ret (Wide.intt (Wide.rej x))
  | .inr (.inr y) => .ask (.inr y) fun o => .ret ((Whole.stream o).cut 256 384)
def front (xi : Key) : Roster.Core.Stock.X (Bytes × Secret) := do
  let o ← Roster.Core.Stock.hash (List.ofFn xi ++ [8, 7])
  let rho : Key := fun i => o (i.castLE (by decide))
  let A ← Roster.Core.Stock.expandA rho
  let s1 ← expandS ((take 96 o).drop 32) 7 0
  let s2 ← expandS ((take 96 o).drop 32) 8 7
  let t := app A (modq s1) + modq s2
  let t0 : Vec 8 ℤ := fun i => (Power2Round (t i)).2
  pure (Groups.Stock.Key.encode (rho, A, fun i => .ofNat _ (Power2Round (t i)).1.toNat),
    ⟨rho, (take 128 o).drop 96, [], s1, s2, t0⟩)
def signWith (sk : Secret) (ctx m : Bytes) (rnd : Key) : Roster.Core.Stock.X (Option Bytes × ℕ) :=
  if ctx.length ≤ 255 then do
    let A ← Roster.Core.Stock.expandA sk.rho
    let mu := take 64 (← Roster.Core.Stock.hash (sk.tr ++ Roster.Core.Stock.format ctx m))
    let seed := take 64 (← Roster.Core.Stock.hash (sk.K ++ List.ofFn rnd ++ mu))
    loop (fun n => attempt sk A mu seed (7 * n)) 1000 0
  else pure (none, 0)
def scheme (L : ℕ) : Coded L (B 2592) Bytes where
  key xi := (fun k i => k.1.getD i 0) <$> (front xi).via (onto L)
  sign xi ctx m rnd := (·.1) <$> (fromSeed xi >>= fun k => signWith k.2 ctx m rnd).via (onto L)
  verify vk ctx m y := (fun p : Prop => decide p) <$> (Roster.Core.Stock.verify vk.bytes ctx m y).via (onto L)
def pad : Key ↪ B 2592 := ⟨fun x i => if h : i.val < 32 then x ⟨i, h⟩ else 0, fun x y e => funext fun i => by
  simpa using congrFun e ⟨i, by omega⟩⟩

def Split : Prop := ∀ xi, fromSeed xi = front xi >>= fun k =>
  (fun tr => (k.1, { k.2 with tr := take 64 tr })) <$> Roster.Core.Stock.hash k.1
def Hedged : Prop := ∀ sk ctx m, ctx.length ≤ 255 → Roster.Core.Stock.sign sk ctx m = sample (unif Key) >>= signWith sk ctx m
def Fits : Prop := ∀ L, (scheme L).Ok 16206
def Long : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Wire (setting ρ W)), 640 ≤ (code w).L
def Sound : Prop := ∀ L g xi, ∃ k vk, fixed g ((fromSeed xi).via (onto L)) = .pure k ∧ fixed g ((scheme L).key xi) = .pure vk ∧
  vk.bytes = k.1 ∧ ∀ ctx m rnd y, fixed g ((scheme L).sign xi ctx m rnd) = .pure (some y) →
    fixed g ((scheme L).verify vk ctx m y) = .pure true
def Met : Prop := ∀ ρ ∈ allowed, ∃ (W₀ : World ρ.n) (w : Wire (setting ρ (marked W₀ pad Bytes))) (C' : PieceSet (setting ρ (marked W₀ pad Bytes)))
  (ld : Fin ρ.n), Wired w ∧ w.vk = B.bytes ∧ (scheme (code w).L).Ready 16206 w.vk pad ∧ Bound.Fit C' ld
def Claims : Prop := Split ∧ Hedged ∧ Fits ∧ Long ∧ Sound ∧ Met
end Rime.Shake.Stock
