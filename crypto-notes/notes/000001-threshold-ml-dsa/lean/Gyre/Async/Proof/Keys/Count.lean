import Gyre.Async.Proof.Arith.AheadRun
import Gyre.Async.Statement.Game.Simulator
import Common.Regularity.Proof.Ring
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

def Paid (c : Q → Bool) (w : α → ℕ) : Coin.Prog Q R α → ℕ → Prop
  | .ret a, b => w a ≤ b
  | .coin _ k, b => ∀ i, Paid c w (k i) b
  | .ask x k, b => (c x).toNat ≤ b ∧ ∀ r, Paid c w (k r) (b - (c x).toNat)
variable {c : Q → Bool}
theorem Paid.mono {w : α → ℕ} : ∀ {p : Coin.Prog Q R α} {b b'}, Paid c w p b → b ≤ b' → Paid c w p b'
  | .ret _, _, _, h, e => h.trans e
  | .coin .., _, _, h, e => fun i => (h i).mono e
  | .ask .., _, _, h, e => ⟨h.1.trans e, fun r => (h.2 r).mono (Nat.sub_le_sub_right e _)⟩
theorem Paid.bind {w : α → ℕ} {w' : β → ℕ} {f : α → Coin.Prog Q R β} (hf : ∀ a, Paid c w' (f a) (w a)) :
    ∀ {p : Coin.Prog Q R α} {b}, Paid c w p b → Paid c w' (p >>= f) b
  | .ret a, _, h => (hf a).mono h
  | .coin .., _, h => fun i => Paid.bind hf (h i)
  | .ask .., _, h => ⟨h.1, fun r => Paid.bind hf (h.2 r)⟩
theorem Paid.calls {w : α → ℕ} : ∀ {p : Coin.Prog Q R α} {b}, Paid c w p b → p.Calls c b
  | .ret _, _, _ => trivial
  | .coin .., _, h => fun i => (h i).calls
  | .ask .., _, h => ⟨h.1, fun r => (h.2 r).calls⟩
theorem Paid.call (x : Q) (v : ℕ) {n : ℕ} (h : (c x).toNat ≤ n) : Paid c (fun _ => v) (Coin.call x : Coin.Prog Q R _) (n + v) :=
  ⟨by omega, fun _ => show v ≤ _ by omega⟩
theorem Paid.serve {d : Q' → Bool} {K : ℕ} {w : σ → ℕ} {h : (x : Q') → σ → Coin.Prog Q R (R' x × σ)}
    (hh : ∀ x s v, Paid c (fun r => v + w r.2) (h x s) (K * (d x).toNat + (v + w s))) :
    ∀ (p : Coin.Prog Q' R' α) n s v, p.Calls d n → Paid c (fun r => v + w r.2) (p.serve h s) (K * n + (v + w s))
  | .ret _, _, _, _, _ => Nat.le_add_left ..
  | .coin .., n, s, v, hp => fun i => Paid.serve hh _ n s v (hp i)
  | .ask x k, n, s, v, hp => by
    refine Paid.bind (w := fun r : R' x × σ => K * (n - (d x).toNat) + v + w r.2)
      (fun r : R' x × σ => (Paid.serve hh _ _ r.2 v (hp.2 r.1)).mono (by omega)) ((hh x s _).mono (le_of_eq ?_))
    have := hp.1
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' this, Nat.add_assoc]
theorem Paid.fold {γ : Type} {w : α → ℕ} {f : α → γ → Coin.Prog Q R α} {n : ℕ} (hf : ∀ a x v, Paid c (fun a => v + w a) (f a x) (n + (v + w a))) :
    ∀ (l : List γ) a v, Paid c (fun a => v + w a) (l.foldlM f a) (l.length * n + (v + w a))
  | [], _, _ => Nat.le_add_left ..
  | x :: l, a, v => by
    rw [List.foldlM_cons]
    exact Paid.bind (w := fun a => l.length * n + v + w a) (fun a => (Paid.fold hf l a v).mono (by omega))
      ((hf a x _).mono (by simp [Nat.succ_mul]; omega))

variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (u : Public) (τ τ' : Place (V L) → V L)
  (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
variable {c : Ask → Bool} {cm cs ch cc co : ℕ}
structure Rates (c : Ask → Bool) (cm cs ch cc co : ℕ) : Prop where
  (m : ∀ κ i x, (c (.message κ i x)).toNat ≤ cm) (s : ∀ κ i, (c (.step κ i)).toNat ≤ cs) (h : ∀ x, (c (.hash x)).toNat ≤ ch)
  (k : ∀ κ j l x, (c (.commit κ j l x)).toNat ≤ cc) (o : ∀ κ, (c (.omega κ)).toNat ≤ co) (t : ∀ κ, (c (.tee κ)).toNat ≤ 0)
def left (cm cs cc co : ℕ) (m : Rec L) : ℕ :=
  (cm + 3 * cs) * (p.N - m.sent) + cc * (p.NC - m.made) + co * (p.NG - m.keys.length)
theorem paid_steps (hr : Rates c cm cs ch cc co) (κ i v : ℕ) : ∀ n, Paid c (fun _ => v) (steps κ i n) (n * cs + v)
  | 0 => show v ≤ _ by omega
  | n + 1 => Paid.bind (w := fun _ => n * cs + v) (fun _ => Paid.bind (fun _ => le_rfl) (paid_steps hr κ i v n))
      ((Paid.call _ _ (hr.s κ i)).mono (by rw [Nat.succ_mul]; omega))
theorem step_down (a N k : ℕ) (h : k < N) : a * (N - k) = a + a * (N - (k + 1)) := by
  rw [show N - k = N - (k + 1) + 1 by omega, Nat.mul_succ, Nat.add_comm]
attribute [local irreducible] steps Setup.move Setup.play attemptNo origin Setup.own Setup.circuit Setup.kept mine
theorem paid_before {H} (hr : Rates c cm cs ch cc co) (m : Rec L) (x s pub st v) :
    Paid c (fun m => v + left p cm cs cc co m) (p.before u H τ τ' υ π m x s pub st) (v + left p cm cs cc co m) := by
  unfold Setup.before
  split
  · dsimp only
    split
    · rename_i h
      generalize hb : v + left p cm cs cc co { m with sent := m.sent + 1 } = b
      refine Paid.bind (w := fun _ => 3 * cs + b) (fun e => Paid.bind (w := fun _ => b) (fun z => le_of_eq (by rw [← hb]; rfl))
        (paid_steps hr _ _ _ 3)) ((Paid.call _ _ (hr.m _ _ _)).mono ?_)
      rw [← hb]
      simp only [left, step_down _ _ _ h.2]
      omega
    · exact le_rfl
  · refine (Paid.fold (n := 0) (fun m y v => ?_) _ m v).mono (by simp)
    dsimp only
    split
    · rename_i h
      refine Paid.bind (w := fun _ => v + left p cm cs cc co { m with made := m.made + 1 }) (fun _ => le_rfl)
        ((Paid.call _ _ (hr.k _ _ _ _)).mono ?_)
      simp only [left, step_down _ _ _ h.2]
      omega
    · exact Nat.le_add_left ..
  · split
    · rename_i h
      generalize hb : v + left p cm cs cc co { m with keys := origin s :: m.keys } = b
      refine Paid.bind (w := fun _ => 0 + b) (fun _ => Paid.bind (w := fun _ => b) (fun _ => le_of_eq (by rw [← hb]; rfl))
        (Paid.call _ _ (hr.t _))) ((Paid.call _ _ (hr.o _)).mono ?_)
      rw [← hb]
      simp only [left, step_down _ _ _ h.2, List.length_cons]
      omega
    · exact le_rfl
  · exact le_rfl
attribute [local irreducible] Setup.before
theorem paid_ahead {H} (hr : Rates c cm cs ch cc co) (m : Rec L) (a v) :
    Paid c (fun m => v + left p cm cs cc co m) (p.ahead u H τ τ' υ ς π m a) (1792 * cs + (v + left p cm cs cc co m)) := by
  have opt (o : Option (Sim (Rec L))) (h : ∀ z ∈ o, Paid c (fun m => v + left p cm cs cc co m) z (v + left p cm cs cc co m)) :
      Paid c (fun m => v + left p cm cs cc co m) (o.getD (pure m)) (1792 * cs + (v + left p cm cs cc co m)) := by
    cases o with
    | none => exact Nat.le_add_left ..
    | some z => exact (h z rfl).mono (Nat.le_add_left ..)
  unfold Setup.ahead
  split
  · exact Nat.le_add_left ..
  split
  · refine (Paid.fold (n := 28 * cs) (fun m r v => ?_) _ m v).mono ?_
    · split
      · exact Paid.bind (w := fun _ => v + left p cm cs cc co m) (fun _ => le_rfl) (paid_steps hr _ _ _ 28)
      · exact Nat.le_add_left ..
    · split
      · simp; omega
      · simp
  all_goals first
    | refine opt _ fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact paid_before p u τ τ' υ π hr m ..
    | exact Nat.le_add_left ..
attribute [local irreducible] Setup.ahead
variable [Fintype L] (H : Bytes → Common.Out) (S : Inputs L) (𝒜 : Adv L)
theorem sim_calls (hr : Rates c cm cs ch cc co) (d : Call₂ (V L) → Bool) (K : ℕ)
    (hf : ∀ x, ch ≤ K * (d (.old (.fips x))).toNat) (ha : ∀ a, 1792 * cs ≤ K * (d (.old (.act a))).toNat) {n : ℕ}
    (hd : ∀ u, (𝒜 u).Calls d n) (u) :
    (p.sim H S 𝒜 u).Calls c (K * n + ((cm + 3 * cs) * p.N + cc * p.NC + co * p.NG)) := by
  have draw {β γ : Type} [Fintype β] [Nonempty β] {f : β → Sim γ} {u : ℕ} (h : ∀ b, (f b).Calls c u) :
      (Coin.unif β >>= f).Calls c u := fun _ => h _
  unfold Setup.sim
  refine draw fun τ => draw fun τ' => draw fun υ => draw fun ς => draw fun π => ?_
  refine Paid.calls (w := fun _ => 0) (Paid.bind (fun _ => Nat.zero_le _) ((Paid.serve (d := d) (K := K)
    (w := left p cm cs cc co) (fun x m v => ?_) _ n _ 0 (hd u)).mono (by simp [left])))
  rcases x with (x | _ | x | a) | _ | _
  · exact Nat.le_add_left ..
  · exact Nat.le_add_left ..
  · exact Paid.bind (fun _ => le_rfl) (Paid.call _ _ ((hr.h x).trans (hf x)))
  · exact Paid.bind (fun _ => le_rfl) ((paid_ahead p u _ _ _ _ _ hr m a v).mono (Nat.add_le_add_right (ha a) _))
  · exact Nat.le_add_left ..
  · exact Nat.le_add_left ..
end Gyre.Async.Game
