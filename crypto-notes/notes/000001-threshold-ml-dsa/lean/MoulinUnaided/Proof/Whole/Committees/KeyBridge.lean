import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
import MoulinUnaided.Proof.Whole.Committees.KeyWalkBase
open _root_.Common Common.Coin Common.Hop Shared.Circuit Shared.Gauss Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside avg_bind' avg_map)
variable {G : Setup} {T : Kinds} {α β ω σ τ ι Q Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type}

variable {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} (K : Kem) (nb : ℕ) (f : Public N → Prf G T)
  (Λ : Layer I R₀ α (Public N) Nothing Bool) {B : Net G T I R₀}
  (S : Sight B Λ.σ)
variable (level : ℕ) (ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply) (h' : (x : Q') → τ → PMF (R' x × τ))
variable (k : Drawn N) (h : (y : Ora N T) → ω → M (y.Reply × ω)) (φ : τ → Table N T → ω)
def Answers : Prop := ∀ y t F₀ F (g : y.Reply → Tab Λ.V → ω → ℝ≥0∞),
  Hop.val (Tool.Hyb.both h' (sides Λ)) (fun r z => g r (left Λ z.2) (φ z.1 (right Λ z.2))) (ora k y) (t, beside F₀ F) =
    avg (distM 0 (h y (φ t F))) fun r => g r.1 F₀ r.2
variable {Λ ora h' k h φ}
theorem atop_run (ha : Answers Λ ora h' k h φ) (A : Common.Prog (Up B N) (Up.Reply B N) α) (u m z v t F) :
    Hop.val (Tool.Hyb.both h' (sides Λ)) (fun b _ => indB b) (A.serve (atopHost K nb f Λ S level ora) (k, u, m, z, v) >>= fun r =>
      (· || r.2.2.2.2.2.lost) <$> inside Λ (Λ.last r.1 r.2.2.2.2.1)) (t, F) =
    Hop.val (kern (B := B) (U := under (started Λ k.pk) S) K nb (f k.pk) k.pk (k.table · |>.1) level h)
      (fin (U := under (started Λ k.pk) S) (ending (started Λ k.pk))) A (u, (m, z, left Λ F), v, φ t (right Λ F)) := by
  letI := under (started Λ k.pk) S
  induction A generalizing u m z v t F with
  | ret a => exact (val_map ..).trans ((val_inside ..).trans (by rw [val_ret, fin, ending, lazy_eq_map, Tool.Hyb.avg_map]))
  | draw p c ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b u m z v t F)).trans (val_draw ..).symm)
  | ask x c ih =>
    refine (congrArg (Hop.val _ _ · _) (LawfulMonad.bind_assoc (atopHost K nb f Λ S level ora x _) _ _)).trans ?_
    rw [val_bind, val_ask, kern, Tool.Hyb.avg_map, atopHost, val_map]
    refine Eq.trans (congrArg (Hop.val _ · _ _) (funext fun r : (x.Reply × Notes N T) × _ => funext fun s =>
      ih r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2 s.1 s.2)) ?_
    refine val_makes (h' := serving (f k.pk) _ level h) (fun (w : B.μ × Λ.σ × Vault N T) (s : τ × Sides Λ T) =>
      ((w.1, w.2.1, left Λ s.2), w.2.2, φ s.1 (right Λ s.2)))
      (fun y ⟨m, z, v⟩ ⟨t, F⟩ g _ => ?_) (fun r : (x.Reply × Notes N T) × _ => Hop.val _ _ (c r.1.1) (r.1.2, r.2)) (makes_true _) _ (t, F)
    cases y with
    | aim y | go y w =>
      simp only [inner, serving, calling, serve_map, up_step, Functor.map_map, lawM_map, Tool.Hyb.avg_map, val_map, val_inside]
      symm; exact avg_of (law_below (started Λ k.pk) _ (z, left Λ F)) _
    | ora y =>
      simp only [inner, serving, calling, serve_map, up_step, Functor.map_map, lawM_map, Tool.Hyb.avg_map, val_map, val_inside]
      symm; exact avg_of (Bridge.lawM_ofLaw 0 ((started Λ k.pk).law y (z, left Λ F))) _
    | logged | sealed | refit => exact (val_pure ..).trans (avg_pure _ _).symm
    | svc y =>
      refine (val_map ..).trans ((val_via (h' := fun y w => (fun r => (r.1, w.1, r.2)) <$> h y w.2)
        (fun s : τ × Sides Λ T => (left Λ s.2, φ s.1 (right Λ s.2))) (fun y ⟨t, F⟩ g => ?_)
        (fun r : (y.Reply × Vault N T) × _ => g (r.1.1, (m, z, r.2.1), r.1.2, r.2.2)) _ (t, F)).trans ?_)
      · rw [lawM_map, Tool.Hyb.avg_map]
        have := ha y t (left Λ F) (right Λ F) fun r F₀ s => g (r, F₀, s)
        rwa [← beside_eta] at this
      · simp only [serve_aside, serving, calling, serve_map, Functor.map_map, Coin.call, serve_ask, serve_ret, step, bind_map_left,
          lawM_map, Tool.Hyb.avg_map, lawM_bind, avg_bind']
        exact congrArg _ (funext fun b => by symm; exact avg_pure _ _)
variable (A : I × (Host N → Bytes) → Common.Prog (Up B N) (Up.Reply B N) α)
abbrev called : Caller N T := fun pk => caller (B := B) (U := under (started Λ pk) S) K nb (ending (started Λ pk)) A pk
theorem atop_eq {start : ι → Above Λ T R' (Drawn N)} {i : ι} {p : PMF β} {keys : β → Drawn N} (hs : start i = keys <$> sample p)
    {h : β → (y : Ora N T) → ω → M (y.Reply × ω)} (ha : ∀ b, Answers Λ ora h' (keys b) (h b) φ) (t : τ) :
    Hop.val h' (fun b _ => indB b) ((atop K nb f Λ S level start ora).run A i) t = avg p fun b =>
      distM 0 ((onStore (f (keys b).pk) level ((keys b).table · |>.1) (called K nb S A (keys b).pk ((keys b).table · |>.1))).under Coin.call (h b)
        (φ t fun _ => none)) true := by
  have e : (atop K nb f Λ S level start ora).run A i = aside (sides Λ) ((start i >>= fun k => inside Λ (Λ.first k.pk) >>= fun y =>
      pure ((y.1, k.pk), k, .init, B.notes y.1, y.2, .empty)) >>= fun y =>
      (A y.1).serve (atopHost K nb f Λ S level ora) y.2 >>= fun r => (· || r.2.2.2.2.2.lost) <$> inside Λ (Λ.last r.1 r.2.2.2.2.1)) := by
    rw [← atop_host (start := start)]; rfl
  rw [e, val_aside, val_bind, val_bind, hs, val_map, val_sample]
  refine congrArg _ (funext fun b => ?_)
  letI := under (started Λ (keys b).pk) S
  rw [called, caller_val, val_bind, val_inside, show distM 0 (Net.init (U := under (started Λ (keys b).pk) S) B) = _ from Bridge.lawM_ofLaw _ _, mean_map]
  exact congrArg _ (funext fun y => (val_pure ..).trans (atop_run K nb f S level (ha b) ..))

theorem makes_of {ok : Q → Prop} {p : Coin.Prog Q R β} (hp : Pads.Makes ok p) : Pairwise.Pads.Makes ok p := by
  induction p with
  | ret => trivial
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem runs_step [Under B] {f : Prf G T} {H sk pk tb text s} (x : Up B N) (k : x.Reply → Common.Prog (Up B N) (Up.Reply B N) α) (u : Notes N T)
    (w : Ground B N) : runs H K nb f sk pk tb text s (.ask x k) u w =
      (ground H K f sk tb s (layer K nb text pk tb x u) w).bind fun o => runs H K nb f sk pk tb text s (k o.1.1) o.1.2 o.2 :=
  PMF.bind_map ..
theorem plain_run {Λ : Game I R₀ α} (S : Sight B Λ.σ) (k : Drawn N) (A : Common.Prog (Up B N) (Up.Reply B N) α) (u m v z F) :
    Hop.val (Tool.Hyb.both Λ.law fun y : Ora N T => Common.unif y.Reply) (fun a s => Λ.fin a s.1)
      (A.serve (plainHost K nb f) (k, u, m, v) >>= fun r => pure r.1) (z, F) =
    mean (runs (U := under Λ S) 0 K nb (f k.pk) k.sk k.pk (k.table · |>.1) false false A u ((m, z), v, F))
      fun r => ending Λ r.1 r.2.2.1.2 true := by
  letI := under Λ S
  induction A generalizing u m v z F with
  | ret a => exact (val_ret ..).trans (mean_pure (a, u, (m, z), v, F) fun r => ending Λ r.1 r.2.2.1.2 true).symm
  | draw p c ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b u m v z F)).trans (mean_bind ..).symm)
  | ask x c ih =>
    refine (congrArg (Hop.val _ _ · _) (LawfulMonad.bind_assoc (plainHost K nb f x _) _ _)).trans ?_
    rw [val_bind, runs_step, mean_bind, plainHost, val_map]
    refine Eq.trans (congrArg (Hop.val _ · _ _) (funext fun r : (x.Reply × Notes N T) × _ => funext fun s =>
      ih r.1.1 r.1.2 r.2.1 r.2.2 s.1 s.2)) ?_
    refine val_makes (h' := server K (f k.pk) k.sk _ false) (fun (w : B.μ × Vault N T) (s : (Λ.σ × Tab Λ.V) × Table N T) =>
      ((w.1, s.1), w.2, s.2)) (fun y ⟨m, v⟩ ⟨z, F⟩ g hy => ?_)
      (fun r : (x.Reply × Notes N T) × Ground B N => mean (runs 0 K nb (f k.pk) k.sk _ _ false false (c r.1.1) r.1.2 r.2)
        fun r => ending Λ r.1 r.2.2.1.2 true) (makes_of (Pads.public_layer ..)) _ (z, F)
    have net {γ : Type} (p : Coin.Prog Q₀ R₀ γ) (g : γ × (Λ.σ × Tab Λ.V) × Table N T → ℝ≥0∞) :
        Hop.val (Tool.Hyb.both Λ.law fun y : Ora N T => Common.unif y.Reply) (fun r s => g (r, s))
          ((ofCoins p).via fun y => Common.call (Sum.inl y)) (z, F) =
        avg (distM 0 (p.serve (below Λ).answer z)) fun r => g (r.1, r.2, F) := by
      refine Eq.trans (val_via (h' := fun y w => (fun r => (r.1, w.1, r.2)) <$> (below Λ).answer y w.2) Prod.swap
        (fun y ⟨z, F⟩ g => ?_) (fun r => g (r.1, r.2.swap)) p (z, F))
        (avg_of ((congrArg (distM 0) (serve_aside _ F p z)).trans (lawM_map ..)) _)
      refine (val_below ..).trans ?_
      symm; exact avg_of ((lawM_map ..).trans (congrArg _ (Bridge.lawM_ofLaw _ _))) _
    cases y with
    | aim y => exact (val_map ..).trans ((net _ fun r => g (r.1, (m, r.2.1), v, r.2.2)).trans (avg_of (lawM_map ..) _).symm)
    | go y w =>
      exact (val_map ..).trans ((net (B.go y w m) fun r => g (r.1.1, (r.1.2, r.2.1), v, r.2.2)).trans (avg_of (lawM_map ..) _).symm)
    | ora y =>
      exact (val_map ..).trans ((val_below ..).trans (avg_of ((lawM_map ..).trans (congrArg _ (Bridge.lawM_ofLaw _ _))) _).symm)
    | logged | sealed | refit => exact hy.elim
    | svc y =>
      refine (val_map ..).trans (Eq.trans (val_via (h' := fun y w => (fun r => (r.1, w.1, r.2)) <$> random K k.sk y w.2) id
        (fun y ⟨z, F⟩ g => ?_) (fun r : (y.Reply × Vault N T) × _ => g (r.1.1, (m, r.2.1), r.1.2, r.2.2)) _ (z, F))
        ((avg_of ((congrArg (distM 0) (serve_aside _ z _ F)).trans (lawM_map ..)) _).trans ?_))
      swap
      · rw [lawM_map, Tool.Hyb.avg_map]
        cases y with
        | dec a y => symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..)
        | table s x => exact (val_table _ _ (Ora.table s x) ..).trans (congrArg (fun p => avg p fun r => g (r.1, z, r.2)) (tab_lazily _ F))
        | named n x => exact (val_table _ _ (Ora.named n x) ..).trans (congrArg (fun p => avg p fun r => g (r.1, z, r.2)) (tab_lazily _ F))
      · symm; exact avg_of (lawM_map ..) _
end MoulinUnaided.Whole.Pairwise.OnHosts
