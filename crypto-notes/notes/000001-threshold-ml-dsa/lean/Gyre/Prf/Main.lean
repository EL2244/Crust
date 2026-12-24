import Gyre.Prf.Statement
import Quantum.Lift.Keyed
import Quantum.Borrow.Proof.Residues
import Gyre.Engine.Main
import Gyre.Reshare.Main
import Gyre.Band.Engine.Main
import Gyre.Band.Engine.Strong.Main
import Gyre.Band.Reshare.Main
import Gyre.Band.Reshare.Strong.Main
/-! # The engine's quantum bounds with a PRF: the theorems -/
noncomputable section
namespace Gyre.Prf.Main
open Common Classical Finset Quantum
open Gyre.Engine (Setup gyre Stays)
open Gyre.Band.Engine (band)
open scoped BigOperators

theorem run_keyGame (H E) {Q σ : Type} {R : Q → Type} (s₀ : σ) (host last) (B : Online.Key → Prog Q R (Bytes × Sig)) :
    (keyGame H E s₀ host last).run B () = (World.plain H E).matrix >>= fun a => sample Stock.key >>= fun s =>
      (B (a, image a.2 s)).serve (host (a, s)) s₀ >>= last (a, s) := by
  simp only [keyGame, Code.run, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun s => ?_))
  rw [Lifting.Prf.serve_key host, bind_map_left]
theorem plays : Plays := fun H E => by
  refine ⟨fun B => ?_, fun B => ?_, fun B => ?_, fun B => ?_⟩ <;> refine (run_keyGame ..).trans ?_ <;>
    refine congrArg _ (funext fun a => congrArg _ (funext fun s => ?_)) <;>
    refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext fun x => funext fun l => ?_)) (funext fun r => rfl)
  · rcases x with y | ⟨d, m⟩ <;> rfl
  · rcases x with y | ⟨d, m⟩ | i <;> rfl
  · rcases x with y | ⟨d, m⟩ <;> rfl
  · rcases x with y | ⟨d, m⟩ | i <;> rfl
/-- The exchange, once in the game of each key generation. -/
theorem swap (H E) {I Q α Q' : Type} {R : Q → Type} {R' : Q' → Type} {A : Attacker I Q R α}
    {on : ℕ → Layer I R α Online.Key R' (Bytes × Sig)} (F : (g : ℕ) → Family (on g).V) (c) {o k q d h n NG} {x e : ℝ}
    (caps : A.Caps o 1 q d h) (pw : ∀ g, Law.Pointwise o (ownCalls _ _) k (on g).host)
    (own : ∀ g, ((on g).comp c.layer).Own o (ownCalls _ _) A.shadow n)
    (hx : x ≤ ∑ g ∈ range NG, (World.plain H E).Pr (c.run ((on g).run A.shadow) ()) + e) :
    x ≤ ∑ g ∈ range NG, (World.plain H E).Pr (c.run ((keyed (on g) (F g)).run A.shadow) ()) + (e + gains H E A on F c NG (n + k * h)) ∧
      Tellers A on c k q d (n + k * h) := by
  have s (g) := ((Lift.keyed _ _ _ _ _ _ _ _ (on g) (F g)).1 A o q d h k caps (pw g)).1 _ _ (World.plain H E).env c n (own g)
  refine ⟨hx.trans_eq ?_, fun g => (s g).1⟩
  have e' : ∑ g ∈ range NG, (World.plain H E).Pr (c.run ((on g).run A.shadow) ()) = ∑ g ∈ range NG,
      ((World.plain H E).Pr (c.run ((keyed (on g) (F g)).run A.shadow) ()) + told _ A (on g) (F g) c (n + k * h)) :=
    sum_congr rfl fun g _ => (s g).2
  rw [e', sum_add_distrib, gains]
  ring
theorem stays_keyed {Q α I Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer Unit R α I R' α'} (F : Family L.V) {o k}
    (pw : Law.Pointwise o (ownCalls _ _) k L.host) : Stays o (keyed L F) 0 := by
  intro J G β RG _ L' hz A q d h M caps _
  obtain ⟨-, u, s⟩ := ((Lift.keyed _ _ _ _ _ _ _ _ L F).1 A o q d h k caps pw).2 _ _ _ _ L' (Classical.arbitrary β) (0 * (M + 2) + h) hz
  exact ⟨⟨u.1, fun i => (u.2 i).mono (fun _ v => v.mono zero_le_one) le_rfl le_rfl le_rfl⟩, s⟩
section
variable (H E) {Q α : Type} {R : Q → Type} {A : Attacker Unit Q R α} {o : Q → Bool} {x e : ℝ} {NG N q d h M n L : ℕ}
  (caps : A.Caps o 1 q d h) (sends : Sends o A.shadow M) (hL : 6 ≤ L)
include caps sends hL
theorem short_of {on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig)} (F : (g : ℕ) → Family (on g).V)
    (pw : ∀ g, Law.Pointwise o (ownCalls _ _) 1 (on g).host) (own : ∀ g, ((on g).comp (onlineCode H E).layer).Own o (ownCalls _ _) A.shadow n)
    (starts : ∀ g, Online.Starts (.plain H E) ((on g).run A.shadow) N)
    (hx : x ≤ ∑ g ∈ range NG, (World.plain H E).Pr (Online.game _ false ((on g).run A.shadow)) + e) :
    Engine.ByCircuits H E L A (fun g => keyed (on g) (F g)) x (e + gains H E A on F (onlineCode H E) NG (n + h)) NG N q d h ∧ Tellers A on (onlineCode H E) 1 q d (n + h) := by
  obtain ⟨hx, tell⟩ := swap H E F (onlineCode H E) caps pw own (by simpa only [(plays H E).1] using hx)
  simp only [(plays H E).1, Nat.one_mul] at hx tell
  have st (g) : Online.Starts (.plain H E) ((keyed (on g) (F g)).run A.shadow) N :=
    fun pk => (Lift.keyed _ _ _ _ _ _ _ _ (on g) (F g)).2 A.shadow pk _ N (starts g pk)
  have := Engine.byCircuits H E L (x := x) (e := (e + gains H E A on F (onlineCode H E) NG (n + h))) (NG := NG) (fun g => stays_keyed (F g) (pw g)) caps sends st
    (hx.trans ((add_le_add_left (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (st g) hL).1) _).trans_eq (by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring)))
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact ⟨this, tell⟩
theorem strong_of {on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R Online.Released.Call.Reply) (Bytes × Sig)} (F : (g : ℕ) → Family (on g).V)
    (pw : ∀ g, Law.Pointwise o (ownCalls _ _) 1 (on g).host) (own : ∀ g, ((on g).comp (releasedCode H E).layer).Own o (ownCalls _ _) A.shadow n)
    (starts : ∀ g, Online.Released.Starts (.plain H E) ((on g).run A.shadow) N)
    (hx : x ≤ ∑ g ∈ range NG, (World.plain H E).Pr (Online.Released.game _ ((on g).run A.shadow)) + e) :
    Engine.ByStrongCircuits H E L A (fun g => keyed (on g) (F g)) x (e + gains H E A on F (releasedCode H E) NG (n + h)) NG N q d h ∧ Tellers A on (releasedCode H E) 1 q d (n + h) := by
  obtain ⟨hx, tell⟩ := swap H E F (releasedCode H E) caps pw own (by simpa only [(plays H E).2.1] using hx)
  simp only [(plays H E).2.1, Nat.one_mul] at hx tell
  have st (g) : Online.Released.Starts (.plain H E) ((keyed (on g) (F g)).run A.shadow) N :=
    fun pk => (Lift.keyed _ _ _ _ _ _ _ _ (on g) (F g)).2 A.shadow pk _ N (starts g pk)
  have := Engine.byStrongCircuits H E L (x := x) (e := (e + gains H E A on F (releasedCode H E) NG (n + h))) (NG := NG) (fun g => stays_keyed (F g) (pw g)) caps sends st
    (hx.trans ((add_le_add_left (sum_le_sum fun g _ => Online.Released.unforgeable H E N L _ (st g) hL) _).trans_eq (by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring)))
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact ⟨this, tell⟩
theorem wide_of {on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Band.Shown) (Bytes × Sig)} (F : (g : ℕ) → Family (on g).V)
    (pw : ∀ g, Law.Pointwise o (ownCalls _ _) 1 (on g).host) (own : ∀ g, ((on g).comp (bandCode H E).layer).Own o (ownCalls _ _) A.shadow n)
    (starts : ∀ g, Band.Starts (.plain H E) ((on g).run A.shadow) N)
    (hx : x ≤ ∑ g ∈ range NG, (World.plain H E).Pr (Band.game _ false ((on g).run A.shadow)) + e) :
    Engine.ByForgers H E L A (fun g => keyed (on g) (F g)) (Band.Engine.stockLayer H E L) false x
      (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (e + gains H E A on F (bandCode H E) NG (n + h))) NG N q d h ∧ Tellers A on (bandCode H E) 1 q d (n + h) := by
  obtain ⟨hx, tell⟩ := swap H E F (bandCode H E) caps pw own (by simpa only [(plays H E).2.2.1] using hx)
  simp only [(plays H E).2.2.1, Nat.one_mul] at hx tell
  have st (g) : Band.Starts (.plain H E) ((keyed (on g) (F g)).run A.shadow) N :=
    fun pk => (Lift.keyed _ _ _ _ _ _ _ _ (on g) (F g)).2 A.shadow pk _ N (starts g pk)
  have := Engine.byForgers H E L (Band.toStock _ L) (Band.Engine.run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty))
    (strong := false) (x := x) (rest := NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (e + gains H E A on F (bandCode H E) NG (n + h))) (NG := NG) (fun g => stays_keyed (F g) (pw g)) caps sends (fun g => Band.asksOnce' _ L N _ (st g))
    (hx.trans ((add_le_add_left (sum_le_sum fun g _ => (Band.unforgeable H E N L _ (st g) hL).1) _).trans_eq (by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Engine.stockGame, Bool.false_eq_true, if_false]; ring)))
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact ⟨this, tell⟩
theorem wideStrong_of {on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R Band.Released.Call.Reply) (Bytes × Sig)} (F : (g : ℕ) → Family (on g).V)
    (pw : ∀ g, Law.Pointwise o (ownCalls _ _) 1 (on g).host) (own : ∀ g, ((on g).comp (bandReleasedCode H E).layer).Own o (ownCalls _ _) A.shadow n)
    (starts : ∀ g, Band.Released.Starts (.plain H E) ((on g).run A.shadow) N)
    (hx : x ≤ ∑ g ∈ range NG, (World.plain H E).Pr (Band.Released.game _ ((on g).run A.shadow)) + e) :
    Engine.ByForgers H E L A (fun g => keyed (on g) (F g)) (fun k => (Engine.BandStrong.keepLayer H E).comp (Band.Engine.stockLayer H E L k)) true x
      (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + (e + gains H E A on F (bandReleasedCode H E) NG (n + h))) NG N q d h ∧ Tellers A on (bandReleasedCode H E) 1 q d (n + h) := by
  obtain ⟨hx, tell⟩ := swap H E F (bandReleasedCode H E) caps pw own (by simpa only [(plays H E).2.2.2] using hx)
  simp only [(plays H E).2.2.2, Nat.one_mul] at hx tell
  have st (g) : Band.Released.Starts (.plain H E) ((keyed (on g) (F g)).run A.shadow) N :=
    fun pk => (Lift.keyed _ _ _ _ _ _ _ _ (on g) (F g)).2 A.shadow pk _ N (starts g pk)
  have := Engine.byForgers H E L (fun B => Band.toStock _ L (Band.Released.toBand _ B))
    (stock := fun k => (Engine.BandStrong.keepLayer H E).comp (Band.Engine.stockLayer H E L k))
    (fun k B j => by rw [Hop.run_comp, Engine.BandStrong.run_keep, Band.Engine.run_stock]) (fun _ => inferInstanceAs (IsEmpty (Empty ⊕ Empty)))
    (strong := true) (x := x) (rest := NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + (e + gains H E A on F (bandReleasedCode H E) NG (n + h))) (NG := NG) (fun g => stays_keyed (F g) (pw g)) caps sends (fun g => Band.asksOnce' _ L N _ (Band.Released.reduces' H E N _ (st g)).2)
    (hx.trans ((add_le_add_left (sum_le_sum fun g _ => Band.Released.unforgeable H E N L _ (st g) hL) _).trans_eq (by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Engine.stockGame, if_true]; ring)))
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact ⟨this, tell⟩
end
theorem belowBand (p : Setup) (H E) (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig)) (NG N a q d k : ℕ) (ok : p.Ok) 
    (caps : A.Caps Engine.hashes 1 q d k) (ha : Law.Calls Engine.driving (A.shadow ()) a) :
    (World.plain H E).Pr (Engine.game band H E NG N (A.shadow ())) ≤ ∑ g ∈ range NG, (World.plain H E).Pr
      (Band.game _ false (Band.Engine.toBand H E g N (A.shadow ()))) + (8 * d * q + 2 * (k + p.N * a)) * Engine.luck p := by
  have l := Engine.luck_nonneg p
  have rule : Search.Resists Engine.hashes (A.shadow ()) 1 (p.N * a) (Engine.luck p) ((8 * d * q + 2 * (k + p.N * a)) * Engine.luck p) :=
    fun W X Z Y V Γ ε' R o m f => by
      refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.N * a) (Engine.luck p) W X Z Y V Γ ε' R o m f).trans
        (ENNReal.ofReal_le_ofReal ((Engine.roots_le (by positivity) (by positivity)).trans_eq ?_))
      push_cast; ring
  refine (Engine.Main.anyCircuit p band Band.Engine.good H E _ NG N ok).trans (add_le_add ?_ (Engine.luckRule band H E Engine.coinFew ok _ (by positivity) ha rule))
  simp only [Band.Engine.middle_band H E _ N Band.Engine.good Band.Engine.opens]
  exact le_rfl
theorem belowBandReshare (p : Setup) (H E) (A : Attacker Unit (Reshare.Move p) (fun _ => List Fq) (Reshare.Name p × Bytes × Sig)) (NG N a q d k : ℕ) 
    (caps : A.Caps Reshare.hashes 1 q d k) (ha : Law.Calls Reshare.driving (A.shadow ()) a) :
    (World.plain H E).Pr (Reshare.game band H E NG N (A.shadow ())) ≤ ∑ g ∈ range NG, (World.plain H E).Pr
      (Band.game _ false (Band.Reshare.toBand H E g N (A.shadow ()))) + (8 * d * q + 2 * (k + p.T * a)) * Reshare.luck p := by
  have l := Reshare.luck_nonneg p
  have rule : Search.Resists Reshare.hashes (A.shadow ()) 1 (p.T * a) (Reshare.luck p) ((8 * d * q + 2 * (k + p.T * a)) * Reshare.luck p) :=
    fun W X Z Y V Γ ε' R o m f => by
      refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.T * a) (Reshare.luck p) W X Z Y V Γ ε' R o m f).trans
        (ENNReal.ofReal_le_ofReal ((Engine.roots_le (by positivity) (by positivity)).trans_eq ?_))
      push_cast; ring
  refine (Reshare.Main.anyCircuit p band Band.Engine.good H E _ NG N).trans (add_le_add ?_ (Reshare.luckRule band H E _ (by positivity) ha rule))
  simp only [Band.Reshare.middle_band H E _ N Band.Engine.good Band.Engine.opens]
  exact le_rfl

theorem short : Short := fun p H E A F NG N a q d h M L ok caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Engine.Main.staysQuantum p H E g N).1 (A.shadow ()))
  refine short_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Engine.Luck.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Engine.starts H E g N _
  · simp only [run]; exact (Engine.Main.againstQuantum p H E A NG N a q d h ok caps ha).1
theorem shortStrong : ShortStrong := fun p H E A F NG N a q d h M L ok caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Engine.Strong.staysQuantum p H E g N).1 (A.shadow ()))
  refine strong_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Engine.Strong.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Engine.Strong.starts H E g N _
  · simp only [run]; exact (Engine.Strong.againstQuantum p H E A NG N a q d h ok caps ha).1
theorem shortReshare : ShortReshare := fun p H E A F NG N a q d h M L caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Reshare.Main.staysQuantum p H E g N).1 (A.shadow ()))
  refine short_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Reshare.Count.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Reshare.starts H E g N _
  · simp only [run]; exact (Reshare.Main.againstQuantum p H E A NG N a q d h caps ha).1
theorem shortReshareStrong : ShortReshareStrong := fun p H E A F NG N a q d h M L caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Reshare.Strong.staysQuantum p H E g N).1 (A.shadow ()))
  refine strong_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Reshare.Strong.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Reshare.Strong.starts H E g N _
  · simp only [run]; exact (Reshare.Strong.againstQuantum p H E A NG N a q d h caps ha).1
theorem wide : Wide := fun p H E A F NG N a q d h M L ok caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Band.Engine.Main.staysQuantum p H E g N).1 (A.shadow ()))
  refine wide_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Band.Engine.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Band.Engine.starts H E g N _
  · simp only [run]; exact belowBand p H E A NG N a q d h ok caps ha
theorem wideStrong : WideStrong := fun p H E A F NG N a q d h M L ok caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Engine.BandStrong.staysQuantum p H E g N).1 (A.shadow ()))
  refine wideStrong_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Engine.BandStrong.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Engine.BandStrong.starts H E g N _
  · simp only [run]; exact (Engine.BandStrong.againstQuantum p H E A NG N a q d h ok caps ha).1
theorem wideReshare : WideReshare := fun p H E A F NG N a q d h M L caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Band.Reshare.Main.staysQuantum p H E g N).1 (A.shadow ()))
  refine wide_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Band.Reshare.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Band.Reshare.starts H E g N _
  · simp only [run]; exact belowBandReshare p H E A NG N a q d h caps ha
theorem wideReshareStrong : WideReshareStrong := fun p H E A F NG N a q d h M L caps ha sends hL => by
  intro on c n e
  have run (g) : (on g).run A.shadow = _ := funext ((Reshare.BandStrong.staysQuantum p H E g N).1 (A.shadow ()))
  refine wideStrong_of H E caps sends hL (on := on) (fun _ => F) (fun g x s hx => ?_)
    (fun g => Reshare.BandStrong.own_comp H E g N _ (inferInstanceAs (IsEmpty Empty)) A.shadow sends) (fun g => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · rw [run]; exact Reshare.BandStrong.starts H E g N _
  · simp only [run]; exact (Reshare.BandStrong.againstQuantum p H E A NG N a q d h caps ha).1
theorem near_equiv {V : Type} [Fintype V] [Nonempty V] (B M : ℕ) [NeZero B] [NeZero M] (σ : Fin M ≃ V) (v : V) :
    |((unif (Fin B)).map (fun x : Fin B => σ (Fin.ofNat M x)) v).toReal - (unif V v).toReal| ≤ M / B * (unif V v).toReal := by
  have h : |((unif (Fin B)).map (fun x : Fin B => Fin.ofNat M x) (σ.symm v)).toReal - (unif (Fin M) (σ.symm v)).toReal| ≤
      M / B * (unif (Fin M) (σ.symm v)).toReal := Borrow.residues.1 B M (σ.symm v)
  have a : (unif (Fin B)).map (fun x : Fin B => σ (Fin.ofNat M x)) v = (unif (Fin B)).map (fun x : Fin B => Fin.ofNat M x) (σ.symm v) := by
    simp only [PMF.map_apply, Equiv.symm_apply_eq]
  have b : unif V v = unif (Fin M) (σ.symm v) := by simp only [unif, PMF.uniformOfFintype_apply, Fintype.card_congr σ]
  rwa [a, b]
theorem near_digits {B : ℕ} [NeZero B] {Z Z' : Type} {ν : (z : Z ⊕ Z') → PMF (Two (fun _ => Engine.Ext Fq) (fun _ => Fq) z)}
    (h₁ : ∀ z, ν (.inl z) = unif (Engine.Ext Fq)) (h₂ : ∀ z, ν (.inr z) = unif Fq) : ∀ z v,
    |((unif (Fin B)).map (digits z) v).toReal - (ν z v).toReal| ≤ (q : ℝ) ^ 16 / B * (ν z v).toReal
  | .inl z, v => by
    have := near_equiv B (q ^ 16) (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ : Fin 16 => (ZMod.finEquiv q).toEquiv)) v
    rw [Nat.cast_pow] at this
    rw [h₁]; exact this
  | .inr z, v => by
    have := (near_equiv B q (ZMod.finEquiv q).toEquiv v).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_self_pow₀ (a := (q : ℝ)) (n := 16) (by norm_num [q]) (by norm_num)) (Nat.cast_nonneg B)) ENNReal.toReal_nonneg)
    rw [h₂]; exact this
theorem atBlocks : AtBlocks := by
  intro H E I Q α Q' σ Z Z' K X _ _ R R' B _ ν first host last A c f e q' d n h₁ h₂ he L F D u
  letI : ∀ z, Fintype (L.V z) := fun | .inl _ => inferInstanceAs (Fintype (Engine.Ext Fq)) | .inr _ => inferInstanceAs (Fintype Fq)
  letI : ∀ y, Fintype ((World.plain H E).R y) := fun y => y.elim
  obtain ⟨a, b, -⟩ := Lift.fromPrf _ _ _ _ _ _ _ K X (Fin B) _ _ _ (fun y => y.elim) (World.plain H E).env L f e digits c (teller A L c n)
    (fun _ => false) 1 q' d n (Lift.close.2 _) (fun y => y.elim) he u
  exact ⟨a, (b ((q : ℝ) ^ 16 / B) (by positivity) (near_digits h₁ h₂)).trans_eq (by push_cast; ring)⟩
theorem sum_le {NG : ℕ} {u v : ℕ → ℝ} {x : ℝ} (h : ∀ g, |u g + v g| ≤ x) : ∑ g ∈ range NG, u g ≤ ∑ g ∈ range NG, - v g + NG * x := by
  have : ∑ g ∈ range NG, (- v g + x) = ∑ g ∈ range NG, - v g + NG * x := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [← this]
  exact sum_le_sum fun g _ => by have := (le_abs_self _).trans (h g); linarith
theorem joined : Joined := fun p H E K X _ _ B _ f e e' A A' NG N q' d n he he' => ⟨
  fun t => have s (g) := let L := Engine.onlineLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A (onlineCode H E) f e q' d n (fun _ => rfl) (fun _ => rfl) he (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Engine.Strong.releasedLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A (releasedCode H E) f e q' d n (fun _ => rfl) (fun _ => rfl) he (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Band.Engine.bandLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A (bandCode H E) f e q' d n (fun _ => rfl) (fun _ => rfl) he (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Engine.BandStrong.releasedLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A (bandReleasedCode H E) f e q' d n (fun _ => rfl) (fun _ => rfl) he (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Reshare.onlineLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A' (onlineCode H E) f e' q' d n (fun _ => rfl) (fun _ => rfl) he' (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Reshare.Strong.releasedLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A' (releasedCode H E) f e' q' d n (fun _ => rfl) (fun _ => rfl) he' (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Band.Reshare.bandLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A' (bandCode H E) f e' q' d n (fun _ => rfl) (fun _ => rfl) he' (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩,
  fun t => have s (g) := let L := Reshare.BandStrong.releasedLayer (p := p) H E g N
      atBlocks H E _ _ _ _ _ _ _ K X _ _ B L.ν L.first L.host L.last A' (bandReleasedCode H E) f e' q' d n (fun _ => rfl) (fun _ => rfl) he' (t g)
    ⟨fun g => (s g).1, sum_le fun g => (s g).2⟩⟩
theorem singles : Singles := by
  intro K X _ _ B _ f D q' d n u enc D'
  have := Lift.inSingles Empty X (Fin B) (fun _ => Unit) (fun _ => Fin B) ⟨K, unif K, f⟩ (fun _ => unif (Fin B)) .closed D (fun _ => false) enc 1 q' d n
    ((Lifting.mixtures.1 Empty (fun _ => Unit) (fun _ => false)).1 _) (fun | .inl x, _ => x.elim | .inr _, _ => Function.injective_id) u
  refine ⟨this.1, neg_injective ?_⟩
  rw [← Lift.tied, ← Lift.tied]; exact this.2
set_option exponentiation.threshold 2100 in
theorem share : Share := ⟨by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul], by norm_num [q]⟩
/-- The claim applies at the named family. -/
example (p : Setup) (H E G) := joined p H E Dig Bytes (256 ^ 256) (prefixed G)
end Gyre.Prf.Main
