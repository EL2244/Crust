import Gyre.Unfiltered.Proof.MaskServe
import Gyre.Unfiltered.Proof.StrongPlan
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongMask
open Classical Finset Gyre.Unfiltered.Mask
open scoped ENNReal

variable {α ι : Type} {A : Mat} {t : Vec 6 Fq} {tr : Bytes} {fin fin' : Finisher} {s : St} {made : List Forgery}

def listed (A : Mat) (t : Vec 6 Fq) (i : ℕ) (m : Bytes) (d : Vec 6 Fq) (mu : Bytes) (made : List Forgery)
    (c : Attempt × St) : Coin.P (List Fq × St × List Forgery) :=
  gives c.2.hash A t d m mu c.1 >>= fun l => after i m c >>= fun a => pure (a.1, a.2, l ++ made)

theorem listing_ready {i : ℕ} {r : Ready Fq} (m : Bytes) (h : s.attempts i = .ret (some r)) :
    respondListing A t tr fin (.message i m) (s, made) =
      s.hash (tr ++ m) >>= fun o => fin s r (take 64 o) >>= listed A t i m r.d (take 64 o) made := by
  simp only [respondListing, h]; rfl

theorem listing_idle {i : ℕ} (m : Bytes) (h : ∀ r, s.attempts i ≠ .ret (some r)) :
    respondListing A t tr fin (.message i m) (s, made) = pure ([], s, made) := by
  simp only [respondListing]

theorem leaf_listed {i : ℕ} {m mu : Bytes} {d : Vec 6 Fq} {c : Attempt × St} {r : List Fq × St × List Forgery}
    (h : Leaf (listed A t i m d mu made c) r) : r.2.1.msgs = m :: c.2.msgs := by
  obtain ⟨l, -, h⟩ := leaf_bind.1 h
  obtain ⟨a, ha, h⟩ := leaf_bind.1 h
  obtain rfl := leaf_pure.1 h
  exact leaf_after ha

def Starts (x : Call) (s : St) : Prop := ∃ i m r, x = .message i m ∧ s.attempts i = .ret (some r)

theorem listing_quiet {x : Call} (hx : ¬ Starts x s) :
    respondListing A t tr fin x (s, made) = respondListing A t tr fin' x (s, made) ∧
      ∀ r, Leaf (respondListing A t tr fin x (s, made)) r → r.2.1.msgs = s.msgs := by
  cases x with
  | hash x =>
    refine ⟨rfl, fun r h => ?_⟩
    obtain ⟨a, ha, rfl⟩ := leaf_map.1 h
    obtain ⟨o, -, rfl⟩ := leaf_map.1 ha
    rfl
  | step i =>
    refine ⟨rfl, fun r h => ?_⟩
    obtain ⟨a, ha, rfl⟩ := leaf_map.1 h
    exact leaf_step ha
  | message i m =>
    have hi : ∀ r, s.attempts i ≠ .ret (some r) := fun r hi => hx ⟨i, m, r, rfl, hi⟩
    rw [listing_idle m hi, listing_idle m hi]
    exact ⟨rfl, fun r h => by rw [leaf_pure.1 h]⟩

theorem leaf_listing (hf : Keeping fin) {x : Call} {r : x.Reply × St × List Forgery}
    (h : Leaf (respondListing A t tr fin x (s, made)) r) :
    s.msgs.length ≤ r.2.1.msgs.length ∧ r.2.1.msgs.length ≤ s.msgs.length + (isMessage x).toNat := by
  by_cases hx : Starts x s
  · obtain ⟨i, m, rd, rfl, hi⟩ := hx
    rw [listing_ready m hi] at h
    obtain ⟨o, -, h⟩ := leaf_bind.1 h
    obtain ⟨c, hc, h⟩ := leaf_bind.1 h
    rw [leaf_listed h, hf _ _ _ _ hc]
    exact ⟨Nat.le_succ _, le_rfl⟩
  · rw [(listing_quiet (fin' := fin) hx).2 r h]
    exact ⟨le_rfl, Nat.le_add_right _ _⟩

theorem listing_congr {x : Call} (h : isMessage x = true → fin s = fin' s) :
    respondListing A t tr fin x (s, made) = respondListing A t tr fin' x (s, made) := by
  by_cases hx : Starts x s
  · obtain ⟨i, m, rd, rfl, hi⟩ := hx
    rw [listing_ready m hi, listing_ready m hi, h rfl]
  · exact (listing_quiet hx).1

theorem serve_cap {N : ℕ} (hf : Keeping fin) (e : ∀ s : St, s.msgs.length < N → fin s = fin' s)
    (p : Coin.Prog Call Call.Reply α) : ∀ (m : ℕ) (s : St × List Forgery), p.Calls isMessage m →
      s.1.msgs.length + m ≤ N → p.serve (respondListing A t tr fin) s = p.serve (respondListing A t tr fin') s := by
  induction p with
  | ret a => intros; rfl
  | coin n k ih => intro m s hp hs; exact congrArg (Prog.coin n) (funext fun i => ih i m s (hp i) hs)
  | ask x k ih =>
    intro m ⟨s, made⟩ hp hs
    have h1 := hp.1
    dsimp only at hs
    rw [serve_ask, serve_ask, ← listing_congr (fin := fin) fun hx => e s (by simp [hx] at h1; omega)]
    refine bind_congr_leaf fun r hr => ih r.1 _ r.2 (hp.2 r.1) ?_
    have := (leaf_listing hf hr).2
    omega

theorem serve_late {τ : ℕ} (hf : Keeping fin) (e : ∀ s : St, τ < s.msgs.length → fin s = fin' s)
    (p : Coin.Prog Call Call.Reply α) : ∀ s : St × List Forgery, τ < s.1.msgs.length →
      p.serve (respondListing A t tr fin) s = p.serve (respondListing A t tr fin') s := by
  induction p with
  | ret a => intros; rfl
  | coin n k ih => intro s hs; exact congrArg (Prog.coin n) (funext fun i => ih i s hs)
  | ask x k ih =>
    intro ⟨s, made⟩ hs
    rw [serve_ask, serve_ask, ← listing_congr (fin := fin) fun _ => e s hs]
    exact bind_congr_leaf fun r hr => ih r.1 r.2 (hs.trans_le (leaf_listing hf hr).1)

theorem once_listing {τ : ℕ} (hf : Keeping fin) (key : ι) (L : α × St × List Forgery → Coin.P Bool)
    (p : Coin.Prog Call Call.Reply α) : ∀ s : St × List Forgery, s.1.msgs.length ≤ τ →
      OnceAt τ fun G => p.serve (respondListing A t tr (switch τ fin (part G key))) s >>= L := by
  induction p with
  | ret a => intro s _; exact .never (L (a, s))
  | coin n k ih => intro s hs; exact .bind (.coin n .ret) _ fun i _ => ih i s hs
  | ask x k ih =>
    intro ⟨s, made⟩ hs
    dsimp only at hs
    by_cases hx : s.msgs.length = τ ∧ Starts x s
    · obtain ⟨hτ, i, m, rd, rfl, hi⟩ := hx
      refine .congr _ _ (.bind (s.hash (tr ++ m)) _ fun o _ => .here (key, s, rd, take 64 o)
        (fun c => listed A t i m rd.d (take 64 o) made c >>= fun r =>
          (k r.1).serve (respondListing A t tr fin) r.2 >>= L) hτ) fun G hG => ?_
      rw [serve_ask, listing_ready m hi]
      simp only [bind_assoc, switch, if_pos hτ, part]
      refine bind_congr_leaf fun o _ => bind_congr_leaf fun c hc => bind_congr_leaf fun r hr => ?_
      have h1 : τ < r.2.1.msgs.length := by rw [leaf_listed hr, hG _ _ hc, ← hτ]; exact Nat.lt_succ_self _
      exact congrArg (· >>= L) (serve_late hf (fun s hs => (if_neg hs.ne').symm) (k r.1) r.2 h1).symm
    · refine .congr _ _ (.bind (respondListing A t tr fin x (s, made)) _ fun r hr => ih r.1 r.2 ?_) ?_
      · rcases hs.lt_or_eq with hs | hs
        · have h1 := (leaf_listing hf hr).2
          have := Bool.toNat_le (isMessage x); omega
        · rw [(listing_quiet (fin' := fin) fun h => hx ⟨hs, h⟩).2 r hr]
          exact hs.le
      · intro G _
        rw [serve_ask, bind_assoc]
        refine congrArg (· >>= _) ?_
        by_cases hτ : s.msgs.length = τ
        · exact (listing_quiet fun h => hx ⟨hτ, h⟩).1
        · exact listing_congr fun _ => if_neg hτ

theorem gameListing_eq : GameListingEq := by
  intro α 𝒜 A fin void last
  unfold gameListing setup
  generalize keygen (S := Fq) A = c
  simp only [bind_assoc]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun ⟨squares, c1⟩ => congrArg _ (funext fun ⟨cubes, c2⟩ =>
    congrArg _ (funext fun ⟨_, c3⟩ => ?_))))
  rcases c3 with (_ | ⟨s1, t₀⟩) | _ | _ <;> rfl

def listingAt (𝒜 : Attacker) (A : Mat) (τ : ℕ) (base : Vec 5 Fq → Vec 6 Fq → Finisher)
    (G : Input (Vec 5 Fq × Vec 6 Fq) → Coin.P (Attempt × St)) : Coin.P Bool :=
  gameListing 𝒜 A (fun s1 t => switch τ (base s1 t) (part G (s1, t))) false (winsStrongly A)

theorem once_listingAt (𝒜 : Attacker) (A : Mat) (τ : ℕ) {base : Vec 5 Fq → Vec 6 Fq → Finisher}
    (hb : ∀ s1 t, Keeping (base s1 t)) : OnceAt τ (listingAt 𝒜 A τ base) := by
  refine .congr _ _ ?_ fun G _ => gameListing_eq ..
  refine .bind _ _ fun rho _ => .bind _ _ fun r _ => ?_
  obtain ⟨v, _ | key⟩ := r
  · exact .never (pure false)
  · exact .bind (Coin.call (pkEncode rho key.2)) _ fun o _ => once_listing (hb key.1 key.2) key
      (fun r => winsStrongly A rho key.2 r.1 r.2) (𝒜 rho A key.2 v) (St.init A, []) (Nat.zero_le τ)

theorem gameListing_cap (𝒜 : Attacker) (A : Mat) {N : ℕ} (h : ∀ rho t v, (𝒜 rho A t v).Calls isMessage N)
    {F F' : Vec 5 Fq → Vec 6 Fq → Finisher} (hF : ∀ s1 t, Keeping (F s1 t))
    (e : ∀ s1 t (s : St), s.msgs.length < N → F s1 t s = F' s1 t s) :
    gameListing 𝒜 A F false (winsStrongly A) = gameListing 𝒜 A F' false (winsStrongly A) := by
  rw [gameListing_eq, gameListing_eq]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun r => ?_))
  obtain ⟨v, _ | key⟩ := r
  · rfl
  · refine congrArg (Coin.call (pkEncode rho key.2) >>= ·) (funext fun o => congrArg (· >>= _) ?_)
    exact serve_cap (hF _ _) (e _ _) _ N _ (h rho key.2 v) (Nat.zero_add N).le

end Gyre.Unfiltered.StrongMask
