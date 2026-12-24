import Gyre.Unfiltered.Proof.Base
import Gyre.Unfiltered.Proof.MaskOnce
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Mask
open Classical Finset
open scoped ENNReal

variable {α ι : Type} {tr : Bytes} {fin fin' : Finisher} {s : St}

def Keeping (fin : Finisher) : Prop := ∀ s r mu c, Leaf (fin s r mu) c → c.2.msgs = s.msgs
def after (i : ℕ) (m : Bytes) (c : Attempt × St) : Coin.P (List Fq × St) :=
  St.step { c.2 with attempts := Function.update c.2.attempts i c.1, msgs := m :: c.2.msgs } i

theorem respond_ready {i : ℕ} {r : Ready Fq} (m : Bytes) (h : s.attempts i = .ret (some r)) :
    respond tr fin (.message i m) s = s.hash (tr ++ m) >>= fun o => fin s r (take 64 o) >>= after i m := by
  simp only [respond, h]; rfl

theorem respond_idle {i : ℕ} (m : Bytes) (h : ∀ r, s.attempts i ≠ .ret (some r)) :
    respond tr fin (.message i m) s = pure ([], s) := by
  simp only [respond]

theorem leaf_step {i : ℕ} {r : List Fq × St} (h : Leaf (s.step i) r) : r.2.msgs = s.msgs := by
  obtain ⟨a, -, rfl⟩ := leaf_map.1 h
  rfl

theorem leaf_after {i : ℕ} {m : Bytes} {c : Attempt × St} {r : List Fq × St} (h : Leaf (after i m c) r) :
    r.2.msgs = m :: c.2.msgs := leaf_step h

theorem leaf_respond (hf : Keeping fin) {x : Call} {r : x.Reply × St} (h : Leaf (respond tr fin x s) r) :
    s.msgs.length ≤ r.2.msgs.length ∧ r.2.msgs.length ≤ s.msgs.length + (isMessage x).toNat := by
  cases x with
  | hash x =>
    obtain ⟨a, -, rfl⟩ := leaf_map.1 h
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | step i =>
    rw [leaf_step h]
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | message i m =>
    by_cases hi : ∃ r, s.attempts i = .ret (some r)
    · obtain ⟨rd, hi⟩ := hi
      rw [respond_ready m hi] at h
      obtain ⟨o, -, h⟩ := leaf_bind.1 h
      obtain ⟨c, hc, h⟩ := leaf_bind.1 h
      rw [leaf_after h, hf _ _ _ _ hc]
      exact ⟨Nat.le_succ _, le_rfl⟩
    · rw [respond_idle m (not_exists.1 hi)] at h
      obtain rfl := leaf_pure.1 h
      exact ⟨le_rfl, Nat.le_add_right _ _⟩

theorem respond_congr {x : Call} (h : isMessage x = true → fin s = fin' s) :
    respond tr fin x s = respond tr fin' x s := by
  cases x with
  | hash x => rfl
  | step i => rfl
  | message i m => simp only [respond, h rfl]

theorem serve_congr_cap {N : ℕ} (hf : Keeping fin) (e : ∀ s : St, s.msgs.length < N → fin s = fin' s)
    (p : Coin.Prog Call Call.Reply α) : ∀ (m : ℕ) (s : St), p.Calls isMessage m → s.msgs.length + m ≤ N →
      p.serve (respond tr fin) s = p.serve (respond tr fin') s := by
  induction p with
  | ret a => intros; rfl
  | coin n k ih => intro m s hp hs; exact congrArg (Prog.coin n) (funext fun i => ih i m s (hp i) hs)
  | ask x k ih =>
    intro m s hp hs
    have h1 := hp.1
    rw [serve_ask, serve_ask, ← respond_congr (fin := fin) fun hx => e s (by simp [hx] at h1; omega)]
    refine bind_congr_leaf fun r hr => ih r.1 _ r.2 (hp.2 r.1) ?_
    have := (leaf_respond hf hr).2
    omega

theorem serve_congr_late {τ : ℕ} (hf : Keeping fin) (e : ∀ s : St, τ < s.msgs.length → fin s = fin' s)
    (p : Coin.Prog Call Call.Reply α) : ∀ s : St, τ < s.msgs.length →
      p.serve (respond tr fin) s = p.serve (respond tr fin') s := by
  induction p with
  | ret a => intros; rfl
  | coin n k ih => intro s hs; exact congrArg (Prog.coin n) (funext fun i => ih i s hs)
  | ask x k ih =>
    intro s hs
    rw [serve_ask, serve_ask, ← respond_congr (fin := fin) fun _ => e s hs]
    exact bind_congr_leaf fun r hr => ih r.1 r.2 (hs.trans_le (leaf_respond hf hr).1)

def switch (τ : ℕ) (fin G : Finisher) : Finisher := fun s => if s.msgs.length = τ then G s else fin s

abbrev Input (ι : Type) := ι × St × Ready Fq × Bytes
abbrev OnceAt (τ : ℕ) (Φ : (Input ι → Coin.P (Attempt × St)) → Coin.P Bool) : Prop :=
  Once (fun i : Input ι => i.2.1.msgs.length = τ) (fun i (c : Attempt × St) => c.2.msgs = i.2.1.msgs) Φ
def part (G : Input ι → Coin.P (Attempt × St)) (key : ι) : Finisher := fun s r mu => G (key, s, r, mu)

theorem once_serve {τ : ℕ} (hf : Keeping fin) (key : ι) (L : α × St → Coin.P Bool) (p : Coin.Prog Call Call.Reply α) :
    ∀ s : St, s.msgs.length ≤ τ → OnceAt τ fun G => p.serve (respond tr (switch τ fin (part G key))) s >>= L := by
  induction p with
  | ret a => intro s _; exact .never (L (a, s))
  | coin n k ih => intro s hs; exact .bind (.coin n .ret) _ fun i _ => ih i s hs
  | ask x k ih =>
    intro s hs
    by_cases hx : s.msgs.length = τ ∧ ∃ i m r, x = .message i m ∧ s.attempts i = .ret (some r)
    · obtain ⟨hτ, i, m, rd, rfl, hi⟩ := hx
      refine .congr _ _ (.bind (s.hash (tr ++ m)) _ fun o _ => .here (key, s, rd, take 64 o)
        (fun c => after i m c >>= fun r => (k r.1).serve (respond tr fin) r.2 >>= L) hτ) fun G hG => ?_
      rw [serve_ask, respond_ready m hi]
      simp only [bind_assoc, switch, if_pos hτ, part]
      refine bind_congr_leaf fun o _ => bind_congr_leaf fun c hc => bind_congr_leaf fun r hr => ?_
      have h1 : τ < r.2.msgs.length := by rw [leaf_after hr, hG _ _ hc, ← hτ]; exact Nat.lt_succ_self _
      exact congrArg (· >>= L) (serve_congr_late hf (fun s hs => (if_neg hs.ne').symm) (k r.1) r.2 h1).symm
    · refine .congr _ _ (.bind (respond tr fin x s) _ fun r hr => ih r.1 r.2 ?_) ?_
      · have h1 := (leaf_respond hf hr).2
        rcases hs.lt_or_eq with hs | hs
        · have := Bool.toNat_le (isMessage x); omega
        · cases x with
          | hash x => exact h1.trans hs.le
          | step i => exact h1.trans hs.le
          | message i m =>
            rw [respond_idle m fun r hi => hx ⟨hs, i, m, r, rfl, hi⟩] at hr
            obtain rfl := leaf_pure.1 hr
            exact hs.le
      · intro G _
        rw [serve_ask, bind_assoc]
        refine congrArg (· >>= _) ?_
        by_cases hτ : s.msgs.length = τ
        · cases x with
          | hash x => rfl
          | step i => rfl
          | message i m =>
            have hi : ∀ r, s.attempts i ≠ .ret (some r) := fun r hi => hx ⟨hτ, i, m, r, rfl, hi⟩
            rw [respond_idle m hi, respond_idle m hi]
        · exact respond_congr fun _ => if_neg hτ

def gameAt (𝒜 : Attacker) (A : Mat) (τ : ℕ) (base : Vec 5 Fq → Vec 6 Fq → Finisher)
    (G : Input (Vec 5 Fq × Vec 6 Fq) → Coin.P (Attempt × St)) : Coin.P Bool :=
  game 𝒜 A (fun s1 t => (t, switch τ (base s1 t) (part G (s1, t)))) false (wins A)

theorem once_game (𝒜 : Attacker) (A : Mat) (τ : ℕ) {base : Vec 5 Fq → Vec 6 Fq → Finisher}
    (hb : ∀ s1 t, Keeping (base s1 t)) : OnceAt τ (gameAt 𝒜 A τ base) := by
  refine .congr _ _ ?_ fun G _ => game_eq ..
  refine .bind _ _ fun rho _ => .bind _ _ fun r _ => ?_
  obtain ⟨v, _ | key⟩ := r
  · exact .never (pure false)
  · exact .bind (Coin.call (pkEncode rho key.2)) _ fun o _ => once_serve (hb key.1 key.2) key
      (fun r => wins A rho key.2 r.1 r.2) (𝒜 rho A key.2 v) (St.init A) (Nat.zero_le τ)

theorem game_congr_cap (𝒜 : Attacker) (A : Mat) {N : ℕ} (h : ∀ rho t v, (𝒜 rho A t v).Calls isMessage N)
    {F F' : Vec 5 Fq → Vec 6 Fq → Finisher} (hF : ∀ s1 t, Keeping (F s1 t))
    (e : ∀ s1 t (s : St), s.msgs.length < N → F s1 t s = F' s1 t s) :
    game 𝒜 A (fun s1 t => (t, F s1 t)) false (wins A) = game 𝒜 A (fun s1 t => (t, F' s1 t)) false (wins A) := by
  rw [game_eq, game_eq]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun r => ?_))
  obtain ⟨v, _ | key⟩ := r
  · rfl
  · refine congrArg (Coin.call (pkEncode rho key.2) >>= ·) (funext fun o => congrArg (· >>= _) ?_)
    exact serve_congr_cap (hF _ _) (e _ _) _ N _ (h rho key.2 v) (Nat.zero_add N).le

end Gyre.Unfiltered.Mask
