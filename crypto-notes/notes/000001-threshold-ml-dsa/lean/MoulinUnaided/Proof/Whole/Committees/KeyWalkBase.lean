import Moulin.Proof.Engine.BridgeLaw
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Proof.Whole.Committees.KeyDrop
import MoulinUnaided.Proof.Whole.Committees.KeyPadJoin
import MoulinUnaided.Proof.Whole.Committees.VaultGuessBase
open _root_.Common Common.Coin Common.Hop Shared.Circuit Shared.Gauss Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins avg)
open Common.Hop (val)
variable {G : Setup} {T : Kinds} {α β ω : Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [U : Under B]
variable (K : Kem) (nb : ℕ) (f : Prf G T) (sk pk : Host N → Bytes) (tab : Slot N → Bytes) (last : α → B.σ → PMF Bool)

def calling : (y : Low B N) → B.sight.St → Over (Svc.Reply (N := N) (T := T)) (y.Reply × B.sight.St)
  | .aim x, z => (fun r => (r.1, z.1, r.2)) <$> up ((B.aim x z.1).serve B.answer z.2)
  | .go x v, z => (fun r => (r.1.1, r.1.2, r.2)) <$> up ((B.go x v z.1).serve B.answer z.2)
  | .ora x, z => (fun r => (r.1, z.1, r.2)) <$> up (B.answer x z.2)
  | .logged i n d x, z => pure (decide (B.sight.logged z i n d x), z)
  | .sealed d i j, z => pure (B.sight.sealed z.2 d i j, z)
  | .refit x t n π r, z => let y := B.sight.refit x t n π (r, z.2); pure (y.1, z.1, y.2)
  | .svc y, z => (·, z) <$> Coin.call (With.ora y)
def walk : Common.Prog (Up B N) (Up.Reply B N) α → Notes N T → B.sight.St → Over (Svc.Reply (N := N) (T := T)) Bool
  | .ret a, _, z => up (ofLaw (last a z.2))
  | .draw p k, u, z => up (ofLaw p) >>= fun b => walk (k b) u z
  | .ask x k, u, z => (layer K nb true pk tab x u).serve calling z >>= fun r => walk (k r.1.1) r.1.2 r.2
def caller (A : I₀ × (Host N → Bytes) → Common.Prog (Up B N) (Up.Reply B N) α) : Caller N T := fun pk tab =>
  up B.init >>= fun y => walk K nb pk tab last (A (y.1, pk)) .init (B.notes y.1, y.2)
open MoulinUnaided.Whole.Pairwise.Guess (Spend) in
open MoulinUnaided.Whole.Pairwise.OnHosts.Guess in
theorem spend_walk (A : Common.Prog (Up B N) (Up.Reply B N) α) (u : Notes N T) (z : B.sight.St) (n : ℕ) (hn : nb ≤ n + spent nb u) :
    Spend failedUp (walk K nb pk tab last A u z) n fun _ _ => True := by
  induction A generalizing u z n with
  | ret a => exact ((calm_up _).spend n).mono fun _ _ _ => trivial
  | draw p k ih => exact ((calm_up _).spend n).bind fun b m hm => ih b u z m (hm.1 ▸ hn)
  | ask x k ih =>
    refine (Spend.serve (mark := failedLow) (fun y s n hn => ?_) (spend_layer x u n hn) z).bind fun r m hm => ih _ _ _ m hm
    cases y
    case svc y => exact fun r => ⟨fun h => ⟨hn r h, (if_pos h).symm⟩, fun h => (if_neg h).symm⟩
    case logged | sealed | refit => exact (if_neg id).symm
    all_goals exact (((calm_up _).map (S := fun _ => True) fun _ => trivial).spend n).mono fun _ _ h => h.1.trans (if_neg id).symm
open MoulinUnaided.Whole.Pairwise.Guess (Spend) in
open MoulinUnaided.Whole.Pairwise.OnHosts.Guess in
theorem fails_caller (A) (pk tab) : Fails (caller (B := B) (N := N) K nb last A pk tab) nb :=
  fails_of_spend (((calm_up _).spend nb).bind fun _ m hm => spend_walk _ _ _ _ _ _ _ _ m (hm.1 ▸ Nat.le_add_right _ _))

variable (level : ℕ) (h : (y : Ora N T) → ω → M (y.Reply × ω))
def step : (x : With (Svc N T)) → Vault N T × ω → M (With.Reply Svc.Reply x × Vault N T × ω)
  | .base a, s => (·, s) <$> Coin.call a
  | .ora y, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (vault f level tab y s.1).serve h s.2
theorem under_onStore (p : Over (Svc.Reply (N := N) (T := T)) Bool) (s : ω) : (onStore f level tab p).under Coin.call h s =
    (fun r => r.1 || r.2.1.lost) <$> p.serve (step f tab level h) (.empty, s) := by
  unfold Over.under onStore
  rw [serve_bind, serve_serve, _root_.map_bind, bind_map_left, map_def]
  congr 2
  funext x u
  cases x with
  | base a => rfl
  | ora y => exact congrArg _ (Guess.serve_asked _ _)
theorem up_step (p : M β) (s) : (up p : Over _ β).serve (step f tab level h) s = (·, s) <$> p := by
  rw [up, Pads.serve_passed]; exact Pads.serve_same p s
def serving (y : Low B N) (w : B.sight.St × Vault N T × ω) : M (y.Reply × B.sight.St × Vault N T × ω) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (calling y w.1).serve (step f tab level h) w.2
def kern (x : Up B N) (w : Notes N T × B.sight.St × Vault N T × ω) : PMF (x.Reply × Notes N T × B.sight.St × Vault N T × ω) :=
  (distM 0 ((layer K nb true pk tab x w.1).serve (serving f tab level h) w.2)).map fun r => (r.1.1, r.1.2, r.2)
def fin (a : α) (w : Notes N T × B.sight.St × Vault N T × ω) : ℝ≥0∞ := avg (last a w.2.1.2) fun b => indB (b || w.2.2.1.lost)
theorem walk_val (A : Common.Prog (Up B N) (Up.Reply B N) α) (u z s) :
    mean (distM 0 ((walk K nb pk tab last A u z).serve (step f tab level h) s)) (fun r => indB (r.1 || r.2.1.lost)) =
      Hop.val (kern K nb f pk tab level h) (fin last) A (u, z, s) := by
  induction A generalizing u z s with
  | ret a => rw [walk, up_step, lawM_map, mean_map, Bridge.lawM_ofLaw, Tool.Hyb.val_ret]; rfl
  | draw p k ih =>
    rw [walk, serve_bind, up_step, bind_map_left, lawM_bind, mean_bind, Bridge.lawM_ofLaw, Tool.Hyb.val_draw]
    exact congrArg _ (funext fun b => ih b u z s)
  | ask x k ih =>
    rw [walk, serve_bind, serve_serve, bind_map_left, lawM_bind, mean_bind, Tool.Hyb.val_ask, kern, Tool.Hyb.avg_map]
    exact congrArg _ (funext fun r => ih _ _ _ _)
theorem caller_val (A) (s : ω) : distM 0 ((onStore f level tab (caller (B := B) K nb last A pk tab)).under Coin.call h s) true =
    mean (distM 0 B.init) fun y => Hop.val (kern K nb f pk tab level h) (fin last) (A (y.1, pk))
      (.init, (B.notes y.1, y.2), .empty, s) := by
  rw [under_onStore, ← Tool.Hyb.avg_ind, lawM_map, Tool.Hyb.avg_map, caller, serve_bind, up_step, bind_map_left, lawM_bind]
  exact (mean_bind ..).trans (congrArg _ (funext fun y => walk_val ..))
theorem serving_eq : serving (B := B) f tab 3 (random K sk) = server K f sk tab true := by
  funext y ⟨z, v, F⟩
  cases y with
  | aim _ | go _ _ | ora _ => simp only [serving, calling, serve_map, up_step, Functor.map_map, server]
  | logged | sealed | refit => rfl
  | svc y =>
    simp only [serving, calling, serve_map, Functor.map_map, server, Coin.call, serve_ask, serve_ret, step, _root_.map_bind, bind_map_left]
    rfl
end MoulinUnaided.Whole.Pairwise.OnHosts
