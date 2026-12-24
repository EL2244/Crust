import Common.Hops.Proof.LawSim
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Mldsa87.Proof.ToolSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.One
open Classical Function Shared.Games Common Rime.Kit
open scoped ENNReal
section
variable {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_eq_rel (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s = fin' a t)
    (step : ∀ x s t, Rel s t → ∃ e : R x × τ → σ, h x s = (h' x t).map (fun r => (r.1, e r)) ∧
      ∀ r ∈ (h' x t).support, Rel (e r) r.2) (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s = val h' fin' p t := by
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s t r)
  | ask x k ih =>
    intro s t r
    obtain ⟨e, he, keep⟩ := step x s t r
    rw [val_ask, val_ask, he, avg_map]
    exact le_antisymm (avg_le_avg fun y hy => (ih y.1 _ _ (keep y hy)).le) (avg_le_avg fun y hy => (ih y.1 _ _ (keep y hy)).ge)
end
variable {Tg X C E K Y : Type} (loc : X → C)
abbrev Tags (Tg X E K : Type) := List (Tg × (X → E → Option K))
variable (H : (z : (X ⊕ Tg × C × K) ⊕ Tg × C) → Plant.Cells Tg X C E K Y z)
def found (x : X) : Tags Tg X E K → X ⊕ Tg × C × K
  | [] => .inl x
  | r :: l => (r.2 x (H (.inr (r.1, loc x)))).elim (found x l) fun k => .inr (r.1, loc x, k)
theorem fixed_look (x : X) : ∀ l : Tags Tg X E K, fixed H (Plant.look loc Y x l) = .pure (found loc H x l)
  | [] => rfl
  | r :: l => by
    rw [Plant.look, found]
    split_ifs with a
    · rw [a]; exact fixed_look x l
    · show fixed H ((r.2 x (H (.inr (r.1, loc x)))).elim _ _) = _
      cases r.2 x (H (.inr (r.1, loc x))) with
      | none => exact fixed_look x l
      | some k => rfl
theorem found_none {x : X} : ∀ {l : Tags Tg X E K}, (∀ r ∈ l, r.2 x (H (.inr (r.1, loc x))) = none) → found loc H x l = .inl x
  | [], _ => rfl
  | r :: l, h => by rw [found, h r (.head _)]; exact found_none fun s hs => h s (.tail _ hs)
theorem found_some {x : X} {r : Tg × (X → E → Option K)} {k : K} (e : r.2 x (H (.inr (r.1, loc x))) = some k) :
    ∀ {l : Tags Tg X E K}, r ∈ l → (∀ s ∈ l, s.2 x (H (.inr (s.1, loc x))) ≠ none → s = r) →
      found loc H x l = .inr (r.1, loc x, k)
  | [], h, _ => by cases h
  | s :: l, h, u => by
    rw [found]
    cases c : s.2 x (H (.inr (s.1, loc x))) with
    | none =>
      refine found_some e ((List.mem_cons.1 h).resolve_left fun k => ?_) fun t ht => u t (.tail _ ht)
      rw [k, c] at e; cases e
    | some k' =>
      obtain rfl : s = r := u s (.head _) (by rw [c]; nofun)
      rw [c] at e; cases e; rfl
variable [Fintype E] [Nonempty E] [Fintype Y] [Nonempty Y] (ε : ℝ)
def host (new : Bool) : (c : Plant.Call Tg X C E K) → Tags Tg X E K →
    Prog _ (Plant.Cells Tg X C E K Y) (c.Reply Y × Tags Tg X E K)
  | .ask x, l => (if new then Plant.look loc Y x l else pure (.inl x)) >>= fun z => .ask (.inl z) fun y => .ret (y, l)
  | .read t c, l => if t ∈ l.map (·.1) then .ask (.inr (t, c)) fun e => .ret (some e, l) else .ret (none, l)
  | .open t claim, l => if t ∉ l.map (·.1) ∧ Plant.Fair loc ε claim then .ret (true, (t, claim) :: l) else .ret (false, l)
theorem game_eq (new : Bool) : Plant.game loc Y Tg K new ε = Hop.box (V := Plant.Cells Tg X C E K Y)
    (laws (fun _ => unif Y) fun _ => unif E) [] (host loc ε new) fun _ => True := by
  unfold Plant.game; congr 1; funext c l; cases c
  · rfl
  all_goals simp only [host]
theorem fixed_ask (new : Bool) (x : X) (l : Tags Tg X E K) : fixed H (host loc ε new (.ask x) l) =
    .pure (H (.inl (if new then found loc H x l else .inl x)), l) := by
  rw [host, fixed_bind]
  cases new
  · exact PMF.pure_bind _ _
  · rw [if_pos rfl, fixed_look, PMF.pure_bind]; rfl
theorem fixed_read (new : Bool) {t : Tg} (c : C) {l : Tags Tg X E K} (h : t ∈ l.map (·.1)) :
    fixed H (host loc ε new (.read t c) l) = .pure (some (H (.inr (t, c))), l) := by rw [host, if_pos h]; rfl
theorem fixed_shut (new : Bool) {t : Tg} (c : C) {l : Tags Tg X E K} (h : t ∉ l.map (·.1)) :
    fixed H (host loc ε new (.read t c) l) = .pure (none, l) := by rw [host, if_neg h]; rfl
theorem fixed_open (new : Bool) {t : Tg} {claim : X → E → Option K} {l : Tags Tg X E K} (h : t ∉ l.map (·.1))
    (f : Plant.Fair loc ε claim) : fixed H (host loc ε new (.open t claim) l) = .pure (true, (t, claim) :: l) := by
  rw [host, if_pos ⟨h, f⟩]; rfl
end Rime.Mldsa87.Ideal.One
