import Gyre.Engine.Statement.QuantumStock
import Gyre.Engine.Proof.StrongQuantum
import Gyre.Online.Released.Main
import Gyre.Online.Main
import Common.LowBits.Main
import Common.Tools.Same
import Common.Tools.Law
import Common.Tools.Norm
/-! # The bound with named circuits -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Quantum
open scoped BigOperators

theorem run_codeLayer {I Q α J G β κ σ : Type} {R : Q → Type} {RG : G → Type} (pre : J → Prog G RG κ) (key : κ → I) (s₀ : σ)
    (host : κ → (x : Q) → σ → Prog G RG (R x × σ)) (last : κ → α × σ → Prog G RG β) (A : I → Prog Q R α) (j : J) :
    (codeLayer pre key s₀ host last).run A j = pre j >>= fun k => (A (key k)).serve (host k) s₀ >>= last k := by
  have := run_plainLayer (fun j => (fun k => (key k, k, s₀)) <$> pre j)
    (fun x (s : κ × σ) => (fun r => (r.1, s.1, r.2)) <$> host s.1 x s.2) (fun a s => last s.1 (a, s.2)) A j
  simp only [bind_map_left, serve_beside] at this
  exact this
theorem atMost_of {Q α : Type} {R : Q → Type} {c : Q → Bool} {P P' : Prog Q R α} {n : ℕ} (hP : P.Calls c n)
    (e : Quantum.Same P P') : AtMost c P' n := fun σ h s y hy => by
  rw [← e] at hy
  obtain ⟨m, hm⟩ := lawWith_inv_calls (Inv := fun m (u : σ × ℕ) => u.2 + m ≤ n) (fun x u m l i r hr => by
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    show u.2 + (c x).toNat + (m - (c x).toNat) ≤ n
    omega) hP.law (s := (s, 0)) (by simp) y hy
  omega
theorem euf_same {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (E : Env Q R) {B B' : Γ.Forger (Bytes × Γ.Sig)}
    (e : ∀ k, Quantum.Same (B k) (B' k)) : Γ.euf E B = Γ.euf E B' := by
  unfold SigScheme.euf
  refine Prog.Same.pr (Prog.Same.right _ fun k => ?_) E
  have s : (B k.1).Same (B' k.1) := e k.1
  exact (s.serve (Γ.oracle k.2) []).left _
theorem suf_same {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (E : Env Q R) {B B' : Γ.Forger (Bytes × Γ.Sig)}
    (e : ∀ k, Quantum.Same (B k) (B' k)) : Γ.suf E B = Γ.suf E B' := by
  unfold SigScheme.suf
  refine Prog.Same.pr (Prog.Same.right _ fun k => ?_) E
  have s : (B k.1).Same (B' k.1) := e k.1
  exact (s.serve (Γ.oracle k.2) []).left _
theorem mlwe_same (W : World) (χ) {D D' : W.Distinguisher (Vec 6 Fq)} (e : ∀ a t, Quantum.Same (D a t) (D' a t)) :
    W.mlwe χ D = W.mlwe χ D' := by
  unfold World.mlwe lwe
  congr 1 <;> exact Prog.Same.pr (Prog.Same.right _ fun a => Prog.Same.right _ fun _ => e _ _) _

variable (H : Bytes → Out) (E : Rho → Mat) (L : ℕ)
theorem stock_same (strong full) {B B' : Online.Key → Prog _ (Signer H E) (Bytes × Sig)} (e : ∀ k, Quantum.Same (B k) (B' k)) :
    stockGame H E L strong full B = stockGame H E L strong full B' := by
  unfold stockGame
  split
  · exact suf_same ((World.plain H E).mldsa full Stock.key L 55) _ e
  · exact euf_same ((World.plain H E).mldsa full Stock.key L 55) _ e
theorem reduce_eq (pre S n) (F : Online.Key → Prog _ (Signer H E) (Bytes × Sig)) (k) :
    LowBits.reduce (.plain H E) pre S n F k = probes H E pre S n k >>= F := by
  simp only [probes, bind_map_left]; rfl
theorem byForgers {Q α Q' : Type} {R : Q → Type} {R' : Q' → Type} {A : Attacker Unit Q R α} {o : Q → Bool}
    {on : ℕ → Layer Unit R α Online.Key R' (Bytes × Sig)}
    {stock : (Online.Key → Prog _ (Signer H E) Online.Key) → Layer Online.Key R' (Bytes × Sig) Online.Key (Signer H E) (Bytes × Sig)}
    (T : (Online.Key → Prog Q' R' (Bytes × Sig)) → Online.Key → Prog _ (Signer H E) (Bytes × Sig))
    (run : ∀ first B k, (stock first).run B k = first k >>= T B) (z : ∀ first, IsEmpty (stock first).Z)
    {strong : Bool} {x rest : ℝ} {NG N q d h M c : ℕ} (st : ∀ g, Stays o (on g) c) (caps : A.Caps o 1 q d h) (sends : Sends o A.shadow M)
    (asks : ∀ g k, (T ((on g).run A.shadow) k).Calls Sum.isRight N)
    (hx : x ≤ ∑ g ∈ range NG, stockGame H E L strong true (T ((on g).run A.shadow)) + rest) :
    ByForgers H E L A on stock strong x rest NG N q d (c * (M + 2) + h) := by
  intro pre S n low F
  let W := World.plain H E
  have s (g first) := st g _ _ _ _ (stock first) (z first) A q d h M caps sends
  have e₁ (g k) : Quantum.Same (T ((on g).run A.shadow) k) (F g pure k) := by
    have := (s g pure).2 k; rwa [run, pure_bind] at this
  have e₂ (g k) : Quantum.Same (LowBits.reduce W pre S n (T ((on g).run A.shadow)) k) (F g low k) := by
    have := (s g low).2 k; rwa [run, ← reduce_eq] at this
  refine ⟨?_, ?_, fun g => ⟨(s g pure).1, (s g low).1, fun k => ⟨atMost_of (asks g k) (e₁ g k),
    atMost_of (LowBits.Main.asks W pre S n _ N (asks g) k) (e₂ g k)⟩⟩⟩
  · refine hx.trans_eq (congrArg (· + rest) (sum_congr rfl fun g _ => stock_same H E L _ _ (e₁ g)))
  · refine hx.trans (add_le_add_left ?_ _)
    have one (g) : stockGame H E L strong true (T ((on g).run A.shadow)) ≤
        stockGame H E L strong false (F g low) + lowLoss H E L pre n := by
      have := LowBits.Main.forTypicalKeys H E Stock.key L pre S n (T ((on g).run A.shadow)) fun s hs => Stock.key_short hs
      rw [← stock_same H E L _ _ (e₂ g)]
      cases strong
      exacts [this.1, this.2]
    refine (sum_le_sum fun g _ => one g).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
theorem run_stock (first B k) : (stockLayer H E L first).run B k = first k >>= Online.toStock (.plain H E) L B := by
  refine (run_codeLayer ..).trans (congrArg _ (funext fun pk => ?_))
  rw [serve_still, bind_map_left]
  refine (bind_pure (m := Prog _ (Signer H E)) _).trans ?_
  unfold Online.toStock
  exact congrArg (Prog.via · (B pk)) (funext fun x => by rcases x with y | ⟨d, m⟩ <;> rfl)
theorem run_mlwe (b τ B j) : (mlweLayer H E L b τ).run B j = Online.toMlwe (.plain H E) b L B τ j.1 j.2 := by
  refine (run_codeLayer ..).trans ?_
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  unfold Online.toMlwe Online.play
  refine congrArg _ (funext fun s => congrArg _ (funext fun w => ?_))
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext fun x => funext fun log => ?_)) (funext fun r => rfl)
  rcases x with y | ⟨d, m⟩ <;> rfl
theorem byCircuits {Q α : Type} {R : Q → Type} {A : Attacker Unit Q R α} {o : Q → Bool}
    {on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig)}
    {x e : ℝ} {NG N q d h M c : ℕ} (st : ∀ g, Stays o (on g) c) (caps : A.Caps o 1 q d h) (sends : Sends o A.shadow M)
    (starts : ∀ g, Online.Starts (.plain H E) ((on g).run A.shadow) N)
    (hx : x ≤ ∑ g ∈ range NG, ((World.plain H E).euf65 true L (Online.toStock _ L ((on g).run A.shadow)) +
      ∑ τ ∈ range N, (World.plain H E).mlwe65 (Online.toMlwe _ false L ((on g).run A.shadow) τ)) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + e) :
    ByCircuits H E L A on x e NG N q d (c * (M + 2) + h) := by
  have s (g τ) := st g _ _ _ _ (mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty)) A q d h M caps sends
  refine ⟨byForgers H E L (Online.toStock _ L) (run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty)) st caps sends
    (fun g => Online.asksOnce' _ L N _ (starts g)) (hx.trans_eq ?_), fun g τ => (s g τ).1⟩
  have e' (g τ) : (World.plain H E).mlwe65 (Online.toMlwe _ false L ((on g).run A.shadow) τ) =
      (World.plain H E).mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) (c * (M + 2) + h))) :=
    mlwe_same _ _ fun a t => by have := (s g τ).2 (a, t); rwa [run_mlwe] at this
  simp only [e', sum_add_distrib, add_assoc]
  rfl
theorem run_keep (B) : (keepLayer H E).run B = Online.Released.toOnline (.plain H E) B := funext fun pk => by
  refine (run_codeLayer ..).trans ?_
  rw [pure_bind]
  unfold Online.Released.toOnline
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext fun x => funext fun xs => ?_)) (funext fun r => rfl)
  rcases x with y | x | i <;> rfl
theorem run_search (τ B j) : (searchLayer H E τ).run B j = Online.Released.toSearch (.plain H E) B τ j.1 j.2 := by
  refine (run_codeLayer ..).trans ?_
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  unfold Online.Released.toSearch Online.Released.run
  refine congrArg _ (funext fun s => congrArg _ (funext fun w => ?_))
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext fun x => funext fun log => ?_)) (funext fun r => rfl)
  rcases x with y | ⟨d, m⟩ | i <;> rfl
theorem byStrongCircuits {Q α : Type} {R : Q → Type} {A : Attacker Unit Q R α} {o : Q → Bool}
    {on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R Online.Released.Call.Reply) (Bytes × Sig)}
    {x e : ℝ} {NG N q d h M c : ℕ} (st : ∀ g, Stays o (on g) c) (caps : A.Caps o 1 q d h) (sends : Sends o A.shadow M)
    (starts : ∀ g, Online.Released.Starts (.plain H E) ((on g).run A.shadow) N)
    (hx : x ≤ ∑ g ∈ range NG, (let B := (on g).run A.shadow; let W := World.plain H E
      W.suf65 true L (Online.toStock W L (Online.Released.toOnline W B)) + ∑ τ ∈ range N,
        (W.mlwe65 (Online.toMlwe W true L (Online.Released.toOnline W B) τ) + W.mlwe65 (Online.Released.toSearch W B τ))) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) + e) :
    ByStrongCircuits H E L A on x e NG N q d (c * (M + 2) + h) := by
  unfold ByStrongCircuits
  intro W first
  have s (g τ) := st g _ _ _ _ (first τ) (inferInstanceAs (IsEmpty (Empty ⊕ Empty))) A q d h M caps sends
  have s' (g τ) := st g _ _ _ _ (searchLayer H E τ) (inferInstanceAs (IsEmpty Empty)) A q d h M caps sends
  refine ⟨byForgers H E L (fun B => Online.toStock W L (Online.Released.toOnline W B))
    (fun k B j => by rw [Hop.run_comp, run_keep, run_stock]) (fun _ => inferInstanceAs (IsEmpty (Empty ⊕ Empty))) st caps sends
    (fun g => Online.asksOnce' _ L N _ (Online.Released.reduces H E N _ (starts g)).2) (hx.trans_eq ?_),
    fun g τ => ⟨(s g τ).1, (s' g τ).1⟩⟩
  have e₁ (g τ) : (World.plain H E).mlwe65 (Online.toMlwe _ true L (Online.Released.toOnline _ ((on g).run A.shadow)) τ) =
      W.mlwe65 (Function.curry (played A (on g) (first τ) (c * (M + 2) + h))) :=
    mlwe_same _ _ fun a t => by have := (s g τ).2 (a, t); rwa [Hop.run_comp, run_keep, run_mlwe] at this
  have e₂ (g τ) : (World.plain H E).mlwe65 (Online.Released.toSearch _ ((on g).run A.shadow) τ) =
      W.mlwe65 (Function.curry (played A (on g) (searchLayer H E τ) (c * (M + 2) + h))) :=
    mlwe_same _ _ fun a t => by have := (s' g τ).2 (a, t); rwa [run_search] at this
  dsimp only
  rw [sum_add_distrib, add_assoc, add_assoc, ← add_assoc (∑ g ∈ range NG, ∑ τ ∈ range N, _)]
  simp only [e₁, e₂]
  rfl
theorem quantumToStock_of (h₁ : AgainstQuantum) : QuantumToStock := fun p H E A NG N a q d h M L ok caps ha sends hL => by
  have e (g) : (onlineLayer H E g N).run A.shadow = toOnline H E g N (A.shadow ()) := funext (online_run H E g N (A.shadow ()))
  refine byCircuits H E L (fun g => (staysQuantum p H E g N).2.1) caps sends (fun g => ?_) ?_
  · rw [e]; exact starts H E g N _
  · simp only [e]; exact (h₁ p H E A NG N a q d h ok caps ha).2 L hL
theorem Strong.quantumToStock : Strong.QuantumToStock := fun p H E A NG N a q d h M L ok caps ha sends hL => by
  have e (g) : (Strong.releasedLayer H E g N).run A.shadow = Strong.toReleased H E g N (A.shadow ()) :=
    funext ((Strong.staysQuantum p H E g N).1 (A.shadow ()))
  refine byStrongCircuits H E L (fun g => (Strong.staysQuantum p H E g N).2.1) caps sends (fun g => ?_) ?_
  · rw [e]; exact Strong.starts H E g N _
  · simp only [e]; exact (Strong.againstQuantum p H E A NG N a q d h ok caps ha).2 L hL
end Gyre.Engine
