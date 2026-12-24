import Rime.Estimates.Repair.Proof.MoveKemStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
open scoped ENNReal
section
variable {I Q α Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)}
  {ν' : (z : Z') → PMF (V' z)}
theorem LC.serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)}
    {Rl : σ × Tab V → τ × Tab V' → Prop} (step : ∀ x u v, Rl u v →
      LC ν ν' (h x u.1) u.2 (h' x v.1) v.2 fun r A r' B => r.1 = r'.1 ∧ Rl (r.2, A) (r'.2, B)) (p : Prog Q R α) :
    ∀ u v, Rl u v → LC ν ν' (p.serve h u.1) u.2 (p.serve h' v.1) v.2 fun r A r' B => r.1 = r'.1 ∧ Rl (r.2, A) (r'.2, B) := by
  induction p with
  | ret a => exact fun u v r => .pure ⟨rfl, r⟩
  | draw q k ih => exact fun u v r => .draw q fun b _ => ih b u v r
  | ask x k ih =>
    refine fun u v r => (step x u v r).bind fun a A a' B ⟨e, r'⟩ => ?_
    rw [← e]; exact ih a.1 (a.2, A) (a'.2, B) r'
theorem lazy_at (p : Prog Z V Bool) (A : Tab V) (b : Bool) :
    lazy ν p A b = avg (lazyT ν p A) fun r => if r.1 = b then 1 else 0 := by
  rw [lazy_eq_map, ← Hyb.avg_map (lazyT ν p A) Prod.fst fun x => if x = b then 1 else 0]
  unfold avg; rw [tsum_fintype, Fintype.sum_bool]; cases b <;> simp
theorem LC.true_eq {p : Prog Z V Bool} {p' : Prog Z' V' Bool} {A : Tab V} {B : Tab V'}
    (h : LC ν ν' p A p' B fun x _ y _ => x = y) : lazy ν p A true = lazy ν' p' B true := by
  have le (b : Bool) : lazy ν p A b ≤ lazy ν' p' B b := by
    rw [lazy_at, lazy_at]; exact h _ _ fun _ _ _ _ e => by subst e; exact le_rfl
  have one (q : PMF Bool) : q true + q false = 1 := by rw [← q.tsum_coe, tsum_fintype, Fintype.sum_bool]
  refine le_antisymm (le true) ((ENNReal.add_le_add_iff_right (PMF.apply_ne_top (lazy ν' p' B) false)).1 ?_)
  rw [one, ← one (lazy ν p A)]; exact add_le_add le_rfl (le false)
theorem chance_of_LC (Γ Γ' : Game I R α) (Rl : Γ.σ × Tab Γ.V → Γ'.σ × Tab Γ'.V → Prop)
    (first : LC Γ.ν Γ'.ν (raise (Γ.first ())) (fun _ => none) (raise (Γ'.first ())) (fun _ => none)
      fun r A r' B => r.1 = r'.1 ∧ Rl (r.2, A) (r'.2, B))
    (step : ∀ x u v, Rl u v → LC Γ.ν Γ'.ν (raise (Γ.host x u.1)) u.2 (raise (Γ'.host x v.1)) v.2
      fun r A r' B => r.1 = r'.1 ∧ Rl (r.2, A) (r'.2, B))
    (last : ∀ a u v, Rl u v → LC Γ.ν Γ'.ν (raise (Γ.last a u.1)) u.2 (raise (Γ'.last a v.1)) v.2 fun x _ y _ => x = y)
    (A : I → Prog Q R α) : Γ.chance A = Γ'.chance A := by
  rw [chance_eq, chance_eq]
  refine congrArg _ (LC.true_eq (first.bind fun y B y' B' ⟨e, r⟩ => ?_))
  rw [← e]
  refine (LC.serve step (A y.1) (y.2, B) (y'.2, B') r).bind fun a C a' C' ⟨e', r'⟩ => ?_
  rw [← e']; exact last a.1 (a.2, C) (a'.2, C') r'
end
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
def over0 (vk : Party G → Option G.W.identity.VK) : Over G := ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩
def book0 : Bk G := ⟨[], [], []⟩
omit M in
theorem openedL_first : (openedL T c).first () = (seedFirst T c).via fun z => call (Sum.inr z) :=
  (congrArg (pass (G := G)) (lower_raise ((Still.Keygen.seeded T c).first ())).symm).trans (pass_lower _)
omit M in
theorem openedL_last (a : Forgery G) (t : Still.State T) :
    (openedL T c).last a t = (seedLast T c a t).via fun z => call (Sum.inr z) :=
  (congrArg (pass (G := G)) (lower_raise ((Still.Keygen.seeded T c).last a t)).symm).trans (pass_lower _)
theorem right_serve (real : Bool) (p : Low T β) (b : Bk G × Unit) :
    (right (p.via fun z => call (Sum.inr z)) : Prog (Last G ⊕ Spot G ⊕ Ora T ⊕ Cell G)
      (Two Lasting.Reply (Two Spot.Ans (Below T))) β).serve (U5 real T c) b =
      (·, b) <$> (second p : Prog (Z3 T) (V3 T) β).via emb := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
theorem first_left (lv : ℕ) : raise ((flat lv T c).first ()) =
    second (seedFirst T c) >>= fun y => pure (y.1, over0 y.1, y.2) := raise_lower _
theorem first_right (real : Bool) : raise ((flatL real T c).first ()) =
    (second (seedFirst T c)).via emb >>= fun y => pure (y.1, (over0 y.1, y.2), (book0, ())) := by
  refine (raise_lower _).trans ?_
  show (fun r => (r.1.1, r.1.2, r.2)) <$> ((toLasting T c).first ()).serve (U5 real T c) (book0, ()) = _
  have e : ((toLasting T c).first ()).serve (U5 real T c) (book0, ()) =
      (second (seedFirst T c)).via emb >>= fun y => pure ((y.1, over0 y.1, y.2), (book0, ())) :=
    (Keygen.serve_bind' _ _ _ _).trans ((congrArg (· >>= _) ((congrArg (fun p => (right p).serve (U5 real T c) (book0, ()))
      (openedL_first c)).trans (right_serve c real _ _))).trans (bind_map_left ..))
  exact (congrArg (_ <$> ·) e).trans (_root_.map_bind ..)
def handed (a : Forgery G) (s : Over G) : Forgery G := if s.lost then { a with ctx := List.replicate 256 0 } else a
theorem last_left (lv : ℕ) (a : Forgery G) (s : Over G) (t : Still.State T) :
    raise ((flat lv T c).last a (s, t)) = second (seedLast T c (handed a s) t) := raise_lower _
theorem last_right (real : Bool) (a : Forgery G) (s : Over G) (t : Still.State T) (b : Bk G × Unit) :
    raise ((flatL real T c).last a ((s, t), b)) = (second (seedLast T c (handed a s) t)).via emb := by
  refine (raise_lower _).trans ?_
  show (right ((openedL T c).last (handed a s) t)).serve (U5 real T c) b >>= (fun r => pure r.1) = _
  refine (congrArg (· >>= _) ((congrArg (fun p => (right p).serve (U5 real T c) b) (openedL_last c _ t)).trans
    (right_serve c real _ _))).trans ((bind_map_left ..).trans (bind_pure _))
omit M in
theorem calls_second (p : Low T β) : Law.Calls markSpot (second p : Prog (Z3 T) (V3 T) β) 0 :=
  calls_via (k := 0) (calls_never _) fun _ => calls_call _ (Nat.zero_le _)
theorem ends (lv : ℕ) (real : Bool)
    (Rl : (Over G × Still.State T) × Tab (V3 T) → ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T) → Prop)
    (same : ∀ u v, Rl u v → v.1.1 = u.1 ∧ ∀ o, u.2 (.inr o) = v.2 (.inl (.inr o)))
    (start : ∀ vk t (A : Tab (V3 T)) (B : Tab (V5 T)), (∀ o, A (.inr o) = B (.inl (.inr o))) → (∀ z, A (.inl z) = none) →
      (∀ z, B (.inl (.inl z)) = none) → (∀ w, B (.inr w) = none) → Rl ((over0 vk, t), A) (((over0 vk, t), (book0, ())), B))
    (step : ∀ x u v, Rl u v → LC law3 law5 (Law.nest (moves lv T).host down x u.1) u.2
      (Law.nest (toLasting T c).host (U5 real T c) x v.1) v.2 fun r A r' B => r.1 = r'.1 ∧ Rl (r.2, A) (r'.2, B))
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flat lv T c).chance A = (flatL real T c).chance A := by
  refine chance_of_LC (flat lv T c) (flatL real T c) Rl ?_ (fun x u v r => ?_) (fun a u v r => ?_) A
  · rw [first_left, first_right]
    refine (LC.left (ν := law3) (μ := Lasting.law) markSpot _ (fun _ => none) (fun _ => none) (calls_second (seedFirst T c))
      fun _ _ => rfl).bind fun y A₁ y' B₁ ⟨e, ha, hb, hw⟩ => ?_
    subst e
    exact .pure ⟨rfl, start y.1 y.2 A₁ B₁ (fun o => ha (.inr o) rfl) (fun z => (hb (.inl z) rfl).1)
      (fun z => (hb (.inl z) rfl).2) hw⟩
  · have e : raise ((flat lv T c).host x u.1) = Law.nest (moves lv T).host down x u.1 := raise_lower _
    have e' : raise ((flatL real T c).host x v.1) = Law.nest (toLasting T c).host (U5 real T c) x v.1 := raise_lower _
    rw [e, e']; exact step x u v r
  · obtain ⟨⟨s, t⟩, A₁⟩ := u; obtain ⟨⟨st, b⟩, B₁⟩ := v
    obtain ⟨e, ag⟩ := same _ _ r
    obtain rfl : st = (s, t) := e
    have e₁ := last_left (T := T) c lv a s t
    have e₂ := last_right (T := T) c real a s t b
    refine e₁ ▸ e₂ ▸ (LC.left (ν := law3) (μ := Lasting.law) markSpot _ A₁ B₁ (calls_second (seedLast T c (handed a s) t))
      fun z hz => ?_).mono fun _ _ _ _ k => k.1
    rcases z with z | o
    · exact absurd hz (by simp [markSpot])
    · exact ag o
theorem good_start (vk : Party G → Option G.W.identity.VK) {A : Tab (V3 T)} {B : Tab (V5 T)} (hA : ∀ z, A (.inl z) = none)
    (hB : ∀ z, B (.inl (.inl z)) = none) (hw : ∀ w, B (.inr w) = none) : Good (over0 vk) book0 A B :=
  ⟨rfl, fun z _ => (hA z).trans (hB z).symm, nofun, nofun, fun _ _ => hw _, fun _ _ h => absurd (hw _) h, nofun, List.nodup_nil,
    fun z _ _ _ _ => hB z, nofun, nofun, nofun, nofun, fun _ => Nat.zero_le _, List.nodup_nil, nofun⟩
theorem flat_eq (step : ∀ (x : Call T) u v, Rel u v → Couple c x u v)
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flat 1 T c).chance A = (flatL true T c).chance A :=
  ends c 1 true Rel (fun _ _ r => ⟨r.1, r.2.1⟩) (fun vk _ _ _ ag hA hB hw => ⟨rfl, ag, fun _ => good_start vk hA hB hw⟩) step A
theorem flat_le (step : ∀ (x : Call T) u v, Rel u v → Couple c x u v)
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flat 1 T c).chance A ≤ (flatL true T c).chance A := (flat_eq c step A).le
theorem kems_true (step : ∀ (x : Call T) u v, Rel u v → Couple c x u v)
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (opened T c).chance ((moves 1 T).run A) ≤ (lastingG G true).chance ((toLasting T c).run A) :=
  (flat_chance 1 T c A).ge.trans ((flat_le c step A).trans (flatL_chance true T c A).le)
end Rime.Estimates.Repair.Moves.Kem
