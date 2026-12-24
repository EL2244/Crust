import AllLive.Statement.KeyOnly
import AllLive.Proof.Box.TargetTop
/-! # A box under the layer that notes sessions is the box with a stricter last step -/
noncomputable section
namespace AllLive.Proof.KeyOnly
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Shown Caller noted blank wary)
open scoped ENNReal
variable {r : Row} {τ α : Type}

/-- The digest of the key is the digest of a session, and not the start of the key. -/
def Clash (k : PK) (l : List Bytes) (e : Out) : Prop := take 64 e ∈ l ∧ take 64 e ≠ k.encode.take 64
def note (x : Call r) (s : PK × List Bytes) : Prog (Call r) Call.Reply (x.Reply × PK × List Bytes) := (·, s.1, noted s.2 x) <$> call x
def close (o : Bytes × Sig) (s : PK × List Bytes) : Prog (Call r) Call.Reply (Bytes × Sig) :=
  (fun e : Out => if Clash s.1 s.2 e then blank else o) <$> call (Call.f s.1.encode)
theorem aside_below {Q : Type} {R : Q → Type} (ν : (z : Empty) → PMF (Nothing z)) (p : Prog Q R α) :
    aside ν (p.via fun x => (call (Sum.inl x) : Prog (Q ⊕ Empty) (Two R Nothing) _)) = p := by
  have h (T : (z : Empty) → Option (Nothing z)) :
      (p.via fun x => (call (Sum.inl x) : Prog (Q ⊕ Empty) (Two R Nothing) _)).serve (keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
  rw [aside, h, Functor.map_map]; exact id_map p
theorem wary_run (B : Caller r) (i : Shown r) :
    (wary r).run B i = (B i).serve note (.of i.1 i.2.1, []) >>= fun y => close y.1 y.2 := by
  rw [← aside_below (wary r).ν ((B i).serve note _ >>= _), Common.via_bind, Common.via_serve]
  have e : (wary r).last = fun o s => (close o s).via fun x => call (Sum.inl x) := by
    funext o s; simp only [close, Common.via_map, Common.via_call, wary]
    exact congrArg (· <$> _) (funext fun e => if_congr Iff.rfl rfl rfl)
  have e' : (wary r).host = fun x s => (note x s).via fun x => call (Sum.inl x) := rfl
  rw [Layer.run, e, e']; rfl

/-- A box that reads the hash by `rd`, keeps its key, and lists the digests of its sessions. -/
structure Notes (h : (x : Call r) → τ → P (x.Reply × τ)) (l : Bytes × Sig → τ → P Bool) (rd : τ → Bytes → P Out) (pk : τ → PK)
    (mus : τ → List Bytes) : Prop where
  reads : ∀ y t, h (.f y) t = (·, t) <$> rd t y
  still : ∀ t y, NoDraw (rd t y)
  keeps : ∀ x t, Leaves (fun y => pk y.2 = pk t ∧ ∀ m, m ∈ mus y.2 ↔ m ∈ noted (mus t) x) (h x t)
  refuses : ∀ g t, fixed g (l blank t) true = 0
/-- The last step that also asks for no clash. -/
def strict (l : Bytes × Sig → τ → P Bool) (rd : τ → Bytes → P Out) (pk : τ → PK) (mus : τ → List Bytes) (o : Bytes × Sig) (t : τ) :
    P Bool := rd t (pk t).encode >>= fun e => if Clash (pk t) (mus t) e then pure false else l o t
theorem leaves_support {Z β : Type} {V : Z → Type} {E : β → Prop} (g : (z : Z) → V z) {p : Prog Z V β} (h : Leaves E p) :
    ∀ b ∈ (fixed g p).support, E b := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff ..).1 hb; exact h
  | draw q k ih => intro b hb; obtain ⟨x, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih x (h x) b hb
  | ask z k ih => exact ih _ (h _)
theorem noted_congr {l l' : List Bytes} (h : ∀ m, m ∈ l ↔ m ∈ l') (x : Call r) (m) : m ∈ noted l x ↔ m ∈ noted l' x := by
  cases x <;> simp [noted, h]
variable {h : (x : Call r) → τ → P (x.Reply × τ)} {l : Bytes × Sig → τ → P Bool} {rd pk mus} (N : Notes h l rd pk mus)
include N
theorem fixed_wary (g : Bytes → Out) (p : Prog (Call r) Call.Reply (Bytes × Sig)) (u : List Bytes) (t : τ) (e : ∀ m, m ∈ u ↔ m ∈ mus t) :
    fixed g ((p.serve note (pk t, u) >>= fun y => close y.1 y.2).serve h t >>= fun y => l y.1 y.2) true =
      fixed g (p.serve h t >>= fun y => strict l rd pk mus y.1 y.2) true := by
  induction p generalizing u t with
  | ret o =>
    show fixed g ((h (.f (pk t).encode) t >>= fun y => pure (if Clash (pk t) u y.1 then blank else o, y.2)) >>= fun y => l y.1 y.2) true =
      fixed g (strict l rd pk mus o t) true
    rw [N.reads, strict]
    simp only [fixed_bind, fixed_map, fixed_eval g (N.still ..), PMF.pure_map, PMF.pure_bind, fixed_pure]
    have c : Clash (pk t) u (eval g (rd t (pk t).encode)) ↔ Clash (pk t) (mus t) (eval g (rd t (pk t).encode)) := and_congr_left' (e _)
    by_cases q : Clash (pk t) (mus t) (eval g (rd t (pk t).encode))
    · rw [if_pos q, if_pos (c.2 q), N.refuses, fixed_pure, PMF.pure_apply_of_ne _ _ (by decide)]
    · rw [if_neg q, if_neg (mt c.1 q)]
  | draw q k ih =>
    exact (bind_true ..).trans ((congrArg _ (funext fun b => ih b u t e)).trans (bind_true ..).symm)
  | ask x k ih =>
    show fixed g ((h x t).bind (fun y => ((k y.1).serve note (pk t, noted u x) >>= fun y => close y.1 y.2).serve h y.2) >>= _) true =
      fixed g ((h x t).bind (fun y => (k y.1).serve h y.2) >>= _) true
    rw [← bind_eq, ← bind_eq, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, fixed_bind, fixed_bind, bind_true, bind_true]
    refine tsum_support_congr _ fun y hy => ?_
    obtain ⟨a, b⟩ := leaves_support g (N.keeps x t) y hy
    rw [← a]; exact ih y.1 _ y.2 fun m => (noted_congr e x m).trans (b m).symm
theorem chance_wary (f : P (Shown r × τ)) (hf : Leaves (fun y => pk y.2 = .of y.1.1 y.1.2.1 ∧ mus y.2 = []) f) (B : Caller r) :
    (Game.on (fun _ => unif Out) f h l).chance ((wary r).run B) = (Game.on (fun _ => unif Out) f h (strict l rd pk mus)).chance B := by
  have e (g : Bytes → Out) : fixed g (play f h l ((wary r).run B)) true = fixed g (play f h (strict l rd pk mus) B) true := by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    refine tsum_support_congr _ fun y hy => ?_
    obtain ⟨a, b⟩ := leaves_support g hf y hy
    rw [wary_run, ← a]; exact fixed_wary N g _ [] y.2 fun m => by rw [b]
  have le {p p' : P Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
      lazy (fun _ => unif Out) p (fun _ => none) true ≤ lazy (fun _ => unif Out) p' (fun _ => none) true := by
    have := lazy_le (fun _ : Bytes => unif Out) p p' (pure false) 1 0 fun g => (h g).le.trans (by simp only [one_mul, add_zero]; exact le_self_add)
    simpa [lazy_pure] using this
  rw [chance_on, chance_on, le_antisymm (le e) (le fun g => (e g).symm)]
end AllLive.Proof.KeyOnly
