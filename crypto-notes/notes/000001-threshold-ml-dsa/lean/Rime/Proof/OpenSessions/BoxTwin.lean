import Rime.Proof.OpenSessions.BoxLe
import Rime.Proof.OpenSessions.Plan
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {α Q Z τ : Type} {R : Q → Type} {V : Z → Type}

theorem same_via {g : (z : Z) → V z} {h : (x : Q) → τ → PMF (R x × τ)} {f : Bytes → Prog Z V Out} {f' : Bytes → Prog Q R Out}
    (e : ∀ y, Same g h (f y) (f' y)) (p : P α) : Same g h (p.via f) (p.via f') := by
  induction p with
  | ret a => exact Same.pure a
  | draw p k ih => exact (Same.sample p).bind ih
  | ask y k ih => exact (e y).bind ih
theorem fixed_via {g : (z : Z) → V z} {f : Bytes → Prog Z V Out} {t : Bytes → Out} (e : ∀ y, fixed g (f y) = .pure (t y))
    (p : P α) : fixed g (p.via f) = fixed t p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask y k ih => exact (fixed_bind _ (f y) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem steer_via (f : Bytes → Prog Q R Out) (A t hid mu w) : steer f A t hid mu w = (steer call A t hid mu w : P _).via f := by
  simp only [steer, Hop.via_bind, via_each, Hop.via_map, via_call, Hop.via_pure]
theorem picks_via (f : Bytes → Prog Q R Out) (G : Group (setting ℓ W)) (c pad) : picks G f c pad = (picks G call c pad : P _).via f := by
  simp only [picks, via_each, ← steer_via]
theorem point_via (f : Bytes → Prog Q R Out) (k msg y) : pointOf f k msg y = (pointOf call k msg y : P _).via f := by
  unfold pointOf; cases Strong.sigDecode y
  · rfl
  · simp only [Option.elim, verify, recompute, digest, Hop.via_bind, via_call, Hop.via_pure]
theorem noDraw_steer (A t hid mu w) : NoDraw (steer call A t hid mu w : P _) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => noDraw_pure _
theorem noDraw_point (k msg y) : NoDraw (pointOf call k msg y : P _) := by
  unfold pointOf; cases Strong.sigDecode y
  · trivial
  · exact fun _ _ _ _ _ _ _ => trivial
theorem steer_head (t : Bytes → Out) (A k hid) (mu : Dig) (w) :
    ∀ p ∈ Hop.eval t (steer call A k hid mu.bytes w : P _), p.point.take 64 = mu.bytes := by
  intro p hp
  simp only [steer, eval_bind, eval_pure, Option.mem_def, Option.map_eq_some_iff] at hp
  obtain ⟨j, -, rfl⟩ := hp
  exact List.take_left' (by simp [B.bytes])
theorem point_head (t : Bytes → Out) (k msg y) :
    ∀ x ∈ Hop.eval t (pointOf call k msg y : P _), x.take 64 = take 64 (t (take 64 (t k.encode) ++ msg)) := by
  unfold pointOf; cases Strong.sigDecode y
  · intro x hx; cases hx
  · intro x hx
    simp only [Option.elim, recompute, digest, eval_bind, eval_pure, eval_call, Option.mem_def, Option.ite_none_right_eq_some,
      Option.some.injEq] at hx
    rw [← hx.2]; exact List.take_left' (by rw [take, List.length_take, List.length_ofFn]; rfl)

abbrev Table (ℓ : Line) (W : World ℓ.n) := (z : Bytes ⊕ Own ℓ W) → Low ℓ W z
abbrev Held (ℓ : Line) := Tries.State ℓ × Bool
abbrev Up (ℓ : Line) (W : World ℓ.n) := Common.Two (Tries.Call.Reply (ℓ := ℓ)) (Own.Ans (W := W))
def boxHost (W : World ℓ.n) : (x : Tries.Call ℓ) → Held ℓ → P (x.Reply × Held ℓ) :=
  boxAnswer W call fun P => some <$> sample (each ℓ.K fun _ => nonceLaw W P)
variable (g : Table ℓ W)
def hash (y : Bytes) : Out := g (.inl y)
def host : (y : Tries.Call ℓ ⊕ Own ℓ W) → Held ℓ → PMF (Up ℓ W y × Held ℓ)
  | .inl x, t => fixed (hash g) (boxHost W x t)
  | .inr z, t => .pure (g (.inr z), t)
abbrev left (ℓ : Line) (W : World ℓ.n) : Sim ℓ W (Low ℓ W) := renewed (base true) fips
theorem with_above (x : Tries.Call ℓ) (t) : lawWith (host g) (above x) t = fixed (hash g) (boxHost W x t) := with_call ..
theorem same_own (z : Own ℓ W) : Same g (host g) (own z) (own z) := fun t =>
  (with_call ..).trans (PMF.pure_map (·, t) (g (.inr z))).symm
theorem same_f (y : Bytes) : Same g (host g) (fips y) (above (Tries.Call.f y)) := fun t =>
  (with_above ..).trans (PMF.pure_map (·, t) (g (.inl y))).symm
theorem same_base (x : Pt ℓ W) : Same g (host g) (base true x) (base true x) := by
  cases x
  case cm => exact (same_own g _).bind fun _ => (same_own g _).bind fun _ => Same.pure _
  all_goals exact same_own g _
theorem same_h (x : Pt ℓ W) (K : Kept ℓ W) (n) : Same g (host g) ((left ℓ W).h x K) (caller.h x (K.at n)) := by
  have e (st : Stem ℓ W) (sd : Seed) : Same g (host g) ((K.cells (st, sd)).elim (st.read (base true) sd) pure)
      ((K.cells (st, sd)).elim (st.read (base true) sd) pure) := by
    cases K.cells (st, sd)
    · rcases st with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      exacts [same_base g (.ns a b c sd), same_base g (.cs a b c sd), same_base g (.cm a b c sd)]
    · exact Same.pure _
  cases x
  case ns a b c d => exact e (.ns a b c) d
  case cs a b c d => exact e (.cs a b c) d
  case cm a b c d => exact e (.cm a b c) d
  all_goals exact same_base g _
theorem twin_look (x : Pt ℓ W) : Twin g (host g) (look (left ℓ W) x) (look caller x) := fun K n t => by
  rw [run_look, run_look, with_map, same_h, fixed_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext v; simp only [comp]; cases mark x v <;> rfl
theorem twin_ask (x : Pt ℓ W) : Twin g (host g) (ask (left ℓ W) x) (ask caller x) := fun K n t => by
  rw [run_ask, run_ask, with_map, same_h, fixed_map, PMF.map_comp, PMF.map_comp]; rfl
theorem twin_number (n : ℕ) : Twin g (host g) (number n : M ℓ W (Low ℓ W) ℕ) (number n) := fun K m t =>
  (PMF.pure_map (fun r : ℕ × Kept ℓ W => ((r.1, r.2.at m), t)) (K.next, { K with next := K.next + n })).symm
theorem twin_mu (k msg) : Twin g (host g) (muOf (left ℓ W).f k msg : M ℓ W _ _) (muOf caller.f k msg) := fun K n t => by
  rw [run_muOf, run_muOf, with_bind, show caller.f = fun y => above (Tries.Call.f y) from rfl, same_f, PMF.bind_map,
    fixed_bind, PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  simp only [comp]
  rw [with_bind, same_f, PMF.bind_map, fixed_bind, PMF.map_bind]
  exact congrArg _ (funext fun o => (PMF.pure_map (fun r : Dig × Kept ℓ W => ((r.1, r.2.at n), t))
    (B.take 64 o, K.note (.inr (take 64 a ++ msg)) (B.take 64 o))).symm)
theorem twin_close (st x n) : Twin g (host g) ((left ℓ W).close st x n) (caller.close st x n) := Twin.up (Same.sample _)
theorem twin_show (st n v) : Twin g (host g) ((left ℓ W).show st n v) (caller.show st n v) :=
  Twin.of (Same.sample _) (fun K x => (x, { K.show st x v with cells := update K.cells (st, x) (some v) })) fun _ _ _ => rfl
variable (C' : PieceSet (setting ℓ W)) (G : Group (setting ℓ W)) (i : Parties ℓ) (ks : Key) (E E' : PieceSet (setting ℓ W) → Pair)
theorem twin_offer : Twin g (host g) (offer (left ℓ W) G ⟨i, ks, E⟩) (offer caller G ⟨i, ks, E'⟩) :=
  (Twin.up (Same.sample _)).bind fun _ => (twin_number g _).bind fun _ =>
    (Twin.each fun _ => (twin_close g _ _ _).bind fun _ => (twin_close g _ _ _).bind fun _ => Twin.pure _).bind fun _ =>
      (twin_look g _).bind fun _ => Twin.pure _
theorem twin_commit (o salt S) : Twin g (host g) (commit (left ℓ W) C' G ⟨i, ks, E⟩ o salt S) (commit caller C' G ⟨i, ks, E'⟩ o salt S) := by
  unfold commit
  refine Twin.bind (twin_look g _) fun tau => ?_
  refine Twin.bind (Twin.each fun k => twin_ask g (.nonce tau k)) fun _ => ?_
  refine Twin.bind (Twin.up (Same.sample (unif Coins))) ?_
  rintro ⟨a, b, c, d⟩
  refine Twin.ite ((twin_number g _).bind fun _ => Twin.ite ?_ ?_) (Twin.pure _)
  · exact (twin_close g _ _ _).bind fun _ => Twin.pure _
  · exact (twin_look g _).bind fun _ => Twin.pure _
def _root_.Rime.Sess.Tok.with (k : Tok ℓ W) (x : Index ℓ → Pair) (n : ℕ) : Tok ℓ W := { k with x := x, slot := n }
theorem twin_shows (k : Tok ℓ W) (x n pick) :
    Twin g (host g) (shows (left ℓ W) C' G ⟨i, ks, E⟩ k pick) (shows caller C' G ⟨i, ks, E'⟩ (k.with x n) pick) :=
  Twin.ite ((twin_show g _ _ _).bind fun _ => (Twin.mapM fun _ => twin_show g _ _ _).bind fun _ => Twin.pure _)
    ((Twin.pure _).bind fun _ => (Twin.mapM fun _ => twin_show g _ _ _).bind fun _ => Twin.pure _)
theorem twin_outcomes (k : Tok ℓ W) (x n c fl r) :
    Twin g (host g) (outcomes (left ℓ W) G ⟨i, ks, E⟩ k c fl r) (outcomes caller G ⟨i, ks, E'⟩ (k.with x n) c fl r) := by
  refine Twin.each fun j => ?_
  rcases r j with _ | ⟨p, _ | _ | _⟩
  · exact Twin.pure _
  · exact Twin.pure _
  · exact (twin_show g _ _ _).map _
  · exact Twin.pure _
theorem same_eager (k : Tok ℓ W) (c pad U) (e : shareOf E i k.S = shareOf E' i k.S) :
    Same g (host g) (eager (left ℓ W).f G ⟨i, ks, E⟩ k c pad U) (eager caller.f G ⟨i, ks, E'⟩ k c pad U) := by
  unfold eager resultsOf
  rw [picks_via (left ℓ W).f, picks_via caller.f]
  simp only [e]
  exact (same_via (same_f g) _).map _
end Rime.Sess.Box
