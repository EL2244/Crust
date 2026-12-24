import Gyre.Async.Quantum.Proof.Attackers.BelowTwo
import Gyre.Async.Quantum.Proof.Attackers.Once
import Gyre.Async.Quantum.Proof.Attackers.Stock
import Gyre.Async.Quantum.Statement.Solvers
import Gyre.Online.Main
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin Quantum
noncomputable section
namespace Quantum
open Classical Function Common
variable {I U Q A G α α' β γ σ : Type} {C : Type} {R : Q → Type} {RA : A → Type} {RG : G → Type}
def RunsInto (o : Q → Bool) (pass : Bool → (x : Q) → Common.Prog G RG (R x)) (f c l l' : ℕ)
    (F : (I → Coin.Prog Q R α) → Common.Prog G RG β) : Prop :=
  ∃ w : Code' I Q R α G RG β, w.Ok o pass f c l l' ∧ ∀ p, Same (F p) (w.run fun i => ofCoins (p i))
theorem RunsInto.comp {o : Q → Bool} {pass : Bool → (x : Q) → Common.Prog G RG (R x)} {f c l l' : ℕ} {a : A → Bool} {pass₁ : Bool → (x : Q) → Common.Prog A RA (R x)} {pass₂ : Bool → (x : A) → Common.Prog G RG (RA x)}
    {F₁ : U → (I → Coin.Prog Q R α) → Coin.Prog A RA α'} {F₂ : (U → Coin.Prog A RA α') → Common.Prog G RG β}
    {f₂ c₂ l₂ : ℕ} (u₁ : ∀ u, RunsOnce o pass₁ f c l l' (F₁ u)) (u₂ : RunsInto a pass₂ f₂ c₂ l₂ 0 F₂) (hc : 1 ≤ c₂)
    (hp : ∀ b x, a x → Bills (pass₂ b x) 1 fun _ => True)
    (e : ∀ b₁ b₂ x, o x → Law.Plain a (pass₁ b₁ x) 1 ∧ route (pass₂ b₂) (pass₁ b₁ x) = pass (b₁ || b₂) x) :
    RunsInto o pass (f₂ + c₂ * f) (c₂ * c) (c₂ * l + l₂) (c₂ * l') fun p => F₂ fun u => F₁ u p := by
  choose v ok₁ e₁ using u₁
  obtain ⟨w, ok, e₂⟩ := u₂
  refine ⟨⟨(u : U) × (v u).σ × w.σ,
    w.first >>= fun y => (fun r => (r.1.1, ⟨y.1, r.1.2, r.2⟩)) <$> (v y.1).first.serve w.host y.2,
    fun x s => (fun r => (r.1.1, ⟨s.1, r.1.2, r.2⟩)) <$> ((v s.1).host x s.2.1).serve w.host s.2.2,
    fun y s => ((v s.1).last y s.2.1).serve w.host s.2.2 >>= fun r => w.last r.1 r.2,
    fun s => (v s.1).stop s.2.1 || w.stop s.2.2, fun s j => (v s.1).Inv s.2.1 j ∧ ∃ j, w.Inv s.2.2 j⟩,
    ⟨fun x s hx => ?_, ok.first.bind fun y h => Bills.map.2 (pays_serve ok hp hc (ok₁ y.1).first ⟨0, h⟩),
      fun x s j hx h => Bills.map.2 (pays_serve ok hp hc ((ok₁ s.1).host x _ j hx h.1) h.2),
      fun s j h => ⟨(ok₁ s.1).mono _ j h.1, h.2⟩, fun y s j h => ?_⟩, fun p => ?_⟩
  · dsimp only
    rw [(ok₁ s.1).call x _ hx, serve_map, serve_route (fun y hy => ok.call y s.2.2 hy) (e _ (w.stop s.2.2) x hx).1,
      (e _ _ x hx).2, Functor.map_map, Functor.map_map]
  · exact ((pays_serve ok hp hc ((ok₁ s.1).last y _ j h.1) h.2).bind fun r ⟨_, i, hi⟩ => ok.last r.1 r.2 i hi |>.mono
      (show l₂ + 0 * i ≤ l₂ by omega) fun _ x => x).mono (by rw [Nat.mul_add, Nat.mul_assoc]; omega) fun _ x => x
  · have key (u) (q : Common.Prog Q R α) (s : (v u).σ) (t : w.σ) : q.serve (fun x (s : (u : U) × (v u).σ × w.σ) =>
        (fun r => (r.1.1, (⟨s.1, r.1.2, r.2⟩ : (u : U) × (v u).σ × w.σ))) <$> ((v s.1).host x s.2.1).serve w.host s.2.2)
        ⟨u, s, t⟩ = (fun r => (r.1.1, ⟨u, r.1.2, r.2⟩)) <$> (q.serve (v u).host s).serve w.host t := by
      induction q generalizing s t with
      | ret a => rfl
      | draw m k ih => exact congrArg (Prog.draw m) (funext fun b => ih b s t)
      | ask x k ih =>
        change (_ <$> _ : Common.Prog _ _ _) >>= _ = _ <$> (Common.Prog.bind _ _).serve _ _
        rw [Law.serve_bind, bind_map_left, ← bind_eq, _root_.map_bind]
        exact bind_congr fun r => ih _ _ _
    refine (e₂ _).trans (Same.trans ((Same.refl _).bind fun y => ((e₁ y.1 p).serve _ _).bind fun _ => .refl _) (.of_eq ?_))
    unfold Code'.run
    dsimp only
    rw [← bind_eq, LawfulMonad.bind_assoc]
    refine bind_congr fun y => ?_
    rw [bind_map_left, bind_eq (v y.1).first, Law.serve_bind, ← bind_eq, ← bind_eq, LawfulMonad.bind_assoc]
    refine bind_congr fun r => ?_
    rw [key, bind_map_left, bind_eq (Common.Prog.serve (v y.1).host _ _), Law.serve_bind, ← bind_eq, LawfulMonad.bind_assoc]

theorem below_into {a : A → Bool} {pass : Bool → (x : A) → Common.Prog G RG (RA x)} {f c l l' : ℕ} {K : Keeps R RA} {o : Q → Bool} {a' : G → Bool} {k n₁ n₂ : ℕ} {P : C → Prop} {view : C → I → Common.Prog Q R α}
    {S : C → U → Coin.Prog A RA α'} {F : (U → Coin.Prog A RA α') → Common.Prog G RG β}
    (hS : ∀ u, Above K o a k n₁ n₂ P view fun c => ofCoins (S c u)) (hn : n₂ ≤ Nat.card K.Z) (h : RunsInto a pass f c l l' F)
    (hp : ∀ b x, a x → Law.Plain a' (pass b x) 1) (hc : 1 ≤ c) :
    BuiltTwo (K.via pass) o a' k (f + c * n₁ + l + l' * n₁) P view fun c => F (S c) := by
  obtain ⟨w, ok, hF⟩ := h
  choose v hv hs using hS
  have hp' : ∀ b x, a x → Bills (pass b x) 1 fun _ => True := fun b x hx => pays_of_plain (hp b x hx)
  refine ⟨w.under pass v, fun s x hx => ?_, fun y => ⟨?_, fun hP => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨e, pl⟩ := hv s.1 s.2.1 x hx
    refine ⟨?_, plain_routeBeside (hp _) pl⟩
    change _ <$> ((v s.1).host x s.2.1).serve _ _ = _
    rw [e, serve_map, serve_plain (fun y hy => ok.call y s.2.2 hy) pl, Functor.map_map, Functor.map_map]
  · rw [under_run]
    exact (hF _).trans ((Same.refl _).bind fun u => ((hs u.1 y).1.serve _ _).bind fun _ => .refl _)
  · have hn' : n₂ ≤ Nat.card (K.via pass).Z := hn
    refine spends_bind.2 (spends_imp (ok.first.up.spends _ (X := n₂ + c * n₁ + (l + l' * n₁)) (by omega)) fun u m h => ?_)
    exact spends_map'.2 (spends_imp (spends_beside ok hp' hc _ ((hs u.1 y).2 hP).1 ((hs u.1 y).2 hP).2 h.1 (J := n₁)
      (by omega) h.2) fun r m' ⟨_, _, _, h₁, h₂, ht, hj, hm⟩ => under_own ok hp' hc v _ _ h₁ h₂ ht hj hm)
  · refine spends_bind.2 (spends_imp (ok.first.up.spends _ (X := c * n₁ + (l + l' * n₁)) (by omega)) fun u m h => ?_)
    exact spends_map'.2 (spends_imp (spends_left ok hp' hc _ ((hs u.1 y).2 hP).1 h.1 (J := n₁) (by omega) h.2)
      fun r m' ⟨_, _, h₁, ht, hj, hm⟩ => under_left ok hp' hc v _ _ h₁ ht hj hm)

end Quantum
namespace Gyre.Async.Quantum
open Classical Function Common
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type}
open Gyre.Async.Circuit (drawn online pair shown)
theorem back_bind (p : Common.Prog G RG α) (f : α → Common.Prog G RG β) :
    back (p >>= f) = back p >>= fun a => back (f a) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Common.Prog.ask x) (funext ih)
theorem bills_back {p : Common.Prog G RG α} : ∀ {n}, p.Calls (fun _ => true) n → Bills (back p) n fun _ => True := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw μ k ih => exact fun h b _ => ih b (h b)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
variable (H : Bytes → Common.Out)
theorem calls_drawn (p : Coin.P α) : (drawn H p : Common.Prog G RG α).Calls (fun _ => true) 0 := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih => exact ih _
theorem drawn_serve {h : (x : Q) → σ → Common.Prog G RG (R x × σ)} (p : Coin.P α) (f : α → Common.Prog Q R β) (s : σ) :
    (drawn H p >>= f).serve h s = drawn H p >>= fun a => (f a).serve h s := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Common.Prog.draw _) (funext ih)
  | ask x k ih => exact ih _
abbrev Up := Empty ⊕ Gyre.Online.Ask
abbrev Down : Up → Type := Common.Two (fun _ => Unit) fun _ => Gyre.Online.Shown
def under (h : (x : Up) → σ → Common.Prog G RG (Down x × σ)) :
    (x : Call) → (ℕ → Attempt) × σ → Common.Prog G RG (x.Reply × (ℕ → Attempt) × σ)
  | .hash x, s => pure (H x, s)
  | .step i, s => drawn H (next Coin.call (s.1 i)) >>= fun r => pure (r.1, update s.1 i r.2, s.2)
  | .message i m, s => match s.1 i with
    | .ret (some r) => h (.inr (r.d, m)) s.2 >>= fun y =>
        drawn H (next Coin.call (Circuit.shown r.d y.1.1 (y.1.2.map Common.modq))) >>= fun r =>
          pure (r.1, update s.1 i r.2, y.2)
    | _ => pure ([], s)
theorem online_serve (h : (x : Up) → σ → Common.Prog G RG (Down x × σ)) (g : (Common.Bytes × Common.Sig) × σ → Common.Prog G RG β)
    (z : Coin.Prog Call Call.Reply Forgery) : ∀ ts s,
    (back ((online H z ts).serve h s) >>= g) =
      (ofCoins z).serve (fun x s => back (under H h x s)) (ts, s) >>= fun r => g (pair r.1, r.2.2) := by
  induction z with
  | ret f => exact fun _ _ => rfl
  | coin n k ih => exact fun ts s => congrArg (Prog.draw _) (funext fun i => ih i ts s)
  | ask x k ih =>
    intro ts s
    change _ = (back (under H h x (ts, s)) >>= fun r => (ofCoins (k r.1)).serve _ r.2) >>= _
    cases x with
    | hash x => exact ih (H x) ts s
    | step i =>
      rw [online, under]
      simp only [drawn_serve, back_bind, LawfulMonad.bind_assoc]
      exact bind_congr fun r => ih r.1 _ s
    | message i m =>
      rw [online, under]
      dsimp only
      rcases ts i with (_ | r) | _ | _
      case ret.some =>
        change back (h _ s >>= fun y => (drawn H _ >>= _ : Common.Prog _ _ _).serve h y.2) >>= _ = _
        simp only [drawn_serve, back_bind, LawfulMonad.bind_assoc]
        exact bind_congr fun y => bind_congr fun r => ih r.1 _ y.2
      all_goals exact ih [] ts s
theorem calls_under {h : (x : Up) → σ → Common.Prog G RG (Down x × σ)} (hh : ∀ x s, (h x s).Calls (fun _ => true) 1) (x s) :
    (under H h x s).Calls (fun _ => true) 1 := by
  cases x with
  | hash x => trivial
  | step i => exact Common.Prog.Calls.bind (a := 0) (b := 1) (calls_drawn H _) fun _ => trivial
  | message i m =>
    simp only [under]
    split
    · exact Common.Prog.Calls.bind (b := 0) (hh _ _) fun _ => Common.Prog.Calls.bind (b := 0) (calls_drawn H _) fun _ => trivial
    · trivial
theorem into_online {Y : Type} (pre : Common.Prog G RG Y) (pk : Y → Gyre.Online.Key) (s : σ)
    (h : Y → (x : Up) → σ → Common.Prog G RG (Down x × σ)) (g : Y → (Common.Bytes × Common.Sig) × σ → Common.Prog G RG β)
    (hp : pre.Calls (fun _ => true) 0) (hh : ∀ y x s, (h y x s).Calls (fun _ => true) 1)
    (hg : ∀ y r, (g y r).Calls (fun _ => true) 0) (E) :
    RunsInto isC (passC fun x => pure (H x)) 0 1 0 0 fun q : In → Coin.Prog Call Call.Reply Forgery =>
      back (pre >>= fun y => (toOnline H E (curry q) (pk y)).serve (h y) s >>= g y) := by
  refine ⟨⟨Y × (ℕ → Attempt) × σ,
    back pre >>= fun y => pure (((pk y).1.1, (pk y).1.2, (pk y).2, []), y, fun _ => prepare (pk y).1.2, s),
    fun x t => (fun r => (r.1, t.1, r.2)) <$> back (under H (h t.1) x t.2), fun f t => back (g t.1 (pair f, t.2.2)),
    fun _ => false, fun _ _ => True⟩, ⟨?_, (bills_back hp).bind (m := 0) fun _ _ => trivial,
      fun x t _ _ _ => Bills.map.2 (bills_back (calls_under H (hh t.1) x t.2)), fun _ _ _ => trivial,
      fun a t _ _ => (bills_back (hg _ _)).mono (Nat.zero_le _) fun _ x => x⟩, fun q => .of_eq ?_⟩
  · rintro (x | _ | _) t hx <;> first | rfl | cases hx
  have keep (y : Y) (z : Common.Prog Call Call.Reply Forgery) : ∀ t, z.serve (fun x (t : Y × _) =>
      (fun r => (r.1, t.1, r.2)) <$> back (under H (h t.1) x t.2)) (y, t) =
        (fun r => (r.1, y, r.2)) <$> z.serve (fun x t => back (under H (h y) x t)) t := by
    induction z with
    | ret a => exact fun _ => rfl
    | draw μ k ih => exact fun t => congrArg (Prog.draw μ) (funext fun b => ih b t)
    | ask x k ih =>
      intro t
      change (_ <$> _ : Common.Prog _ _ _) >>= _ = _ <$> (_ >>= _ : Common.Prog _ _ _)
      rw [bind_map_left, _root_.map_bind]
      exact bind_congr fun r => ih _ _
  unfold Code'.run
  simp only [back_bind, LawfulMonad.bind_assoc, pure_bind, keep, bind_map_left]
  exact bind_congr fun y => online_serve H (h y) _ _ _ s
end Gyre.Async.Quantum
