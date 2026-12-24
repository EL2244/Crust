import Graupel.Moves.Proof.StorePlan
import Graupel.Adaptive.Whole.Proof.MirrorReal
import Graupel.Proof.Top.NumCostsPrf
/-! # Across resharing under adaptive corruption: the draws and the calls in one step of a machine -/
noncomputable section
namespace Graupel.Reshare.Moves.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof
open Graupel.Proof.Whole (costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via costs_serve costs_drawn)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {d b e n : ℕ}

/-! ## The one draw of a step -/
/-- The program draws at most one string, before all its calls. -/
def OneDraw (p : Prog Q R α) : Prop := NoDraw p ∨ ∃ k : Seed → Prog Q R α, p = .draw (unif Seed) k ∧ ∀ s, NoDraw (k s)
theorem fed_still (s : Seed) : ∀ {p : Prog Q R α}, NoDraw p → fed s p = p
  | .ret _, _ => rfl
  | .ask x _, h => congrArg (Prog.ask x) (funext fun r => fed_still s (h r))
theorem fed_draw (s : Seed) (p : PMF Seed) (k : Seed → Prog Q R α) : fed s (.draw p k) = fed s (k s) := by rw [fed, dif_pos rfl]
theorem OneDraw.map {p : Prog Q R α} (h : OneDraw p) (f : α → β) : OneDraw (f <$> p) :=
  h.imp (noDraw_map f) fun ⟨_, e, u⟩ => ⟨_, e ▸ rfl, fun s => noDraw_map f (u s)⟩
theorem OneDraw.via {p : Prog Q R α} (h : OneDraw p) {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, NoDraw (r x)) : OneDraw (p.via r) :=
  h.imp (noDraw_via · hr) fun ⟨_, e, u⟩ => ⟨_, e ▸ rfl, fun s => noDraw_via (u s) hr⟩
theorem OneDraw.fed {p : Prog Q R α} (h : OneDraw p) (s : Seed) : NoDraw (fed s p) := by
  rcases h with h | ⟨k, rfl, h⟩
  exacts [(fed_still s h).symm ▸ h, (fed_draw s _ k).symm ▸ (fed_still s (h s)).symm ▸ h s]
theorem OneDraw.costs {w : Q → ℕ} {p : Prog Q R α} (h : OneDraw p) (c : Whole.Costs w p n) (s : Seed) : Whole.Costs w (Moves.fed s p) n := by
  rcases h with h | ⟨k, rfl, h⟩
  exacts [(fed_still s h).symm ▸ c, (fed_draw s _ k).symm ▸ (fed_still s (h s)).symm ▸ c s (PMF.mem_support_uniformOfFintype s)]
theorem oneDraw_sign (s : State E) (r x) : OneDraw (Graupel.step s r x) := by
  by_cases h : ∀ t, s.run r = .idle → x ≠ .start t
  · exact .inl (Falls.Mirror.noDraw_step s r h)
  simp only [not_forall, not_not] at h
  obtain ⟨t, u, rfl⟩ := h
  unfold Graupel.step; simp only [u]; split_ifs
  exacts [.inr ⟨_, rfl, fun _ _ _ _ => trivial⟩, .inl trivial]
theorem noDraw_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : NoDraw p) (h' : NoDraw p') : NoDraw (if c then p else p') := by
  split_ifs <;> assumption
theorem noDraw_elim {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : NoDraw p) (h' : ∀ y, NoDraw (f y)) :
    NoDraw (x.elim p f) := by cases x; exacts [h, h' _]
theorem noDraw_whenever {m : ℕ} {p : Fin m → Prop} {f : Fin m → Reshare.Steps E L CT α} (h : ∀ i, NoDraw (f i)) : NoDraw (whenever p f) :=
  noDraw_each fun i => noDraw_ite (noDraw_map _ (h i)) trivial
theorem noDraw_advance (c : Core E L) (r) (x : Msg CT) : NoDraw (advance c r x) := by
  unfold advance; dsimp only
  repeat' first
    | exact trivial
    | with_reducible refine noDraw_ite ?_ ?_
    | exact noDraw_map _ (noDraw_whenever fun _ => noDraw_call _)
    | (with_reducible refine noDraw_bind ?_ fun _ => ?_
       · first
         | exact noDraw_call _ | exact noDraw_whenever fun _ => noDraw_call _
         | exact noDraw_map _ (noDraw_whenever fun _ => noDraw_call _)
         | exact noDraw_each fun _ => noDraw_elim trivial fun _ => noDraw_call _)
    | split
theorem oneDraw_greet (c : Core E L) (r q me) : OneDraw (greet (CT := CT) c r q me) := by
  refine .inr ⟨_, rfl, fun _ _ _ => ?_⟩
  exact noDraw_bind (f := fun _ => pure _) (noDraw_whenever fun _ => noDraw_call _) fun _ => trivial
theorem oneDraw_step (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : OneDraw (c.step r x) := by
  unfold Core.step; dsimp only; split
  · exact .inl trivial
  · cases c.held
    exacts [.inl trivial, ((oneDraw_sign ..).via fun x => by cases x <;> exact noDraw_call _).map _]
  · split_ifs
    · cases c.role _
      exacts [.inl trivial, (oneDraw_greet ..).map _]
    · exact .inl trivial
  · exact .inl (noDraw_map _ (noDraw_advance ..))

/-! ## The calls of a step -/
/-- An oracle call weighs d, a read for signing b, a capsule for the machine s weighs u s, the keys to keep 64 e, and any other
call of the store e. -/
def toll (d b e : ℕ) (u : Seat L → ℕ) : Ask E L CT → ℕ
  | .oracle _ => d | .hash _ => 0 | .key (.sign ..) => b | .key (.send _ _ _ _ _ s) => u s | .key (.keep ..) => 64 * e | .key _ => e
variable {u : Seat L → ℕ}
abbrev Tolled (d b e : ℕ) (u : Seat L → ℕ) (p : Reshare.Steps E L CT β) (n : ℕ) : Prop := Whole.Costs (toll d b e u) p n
theorem tolled_keys (x : KeyCall L CT) (h : toll (E := E) d b e u (.key x) = e := by rfl) : Tolled (E := E) d b e u (keys x) e := costs_call _ h.le
theorem tolled_whenever {m : ℕ} {p : Fin m → Prop} {f : Fin m → Reshare.Steps E L CT β} (h : ∀ i, Tolled d b e u (f i) n) :
    Tolled d b e u (whenever p f) (m * n) := costs_each fun _ => costs_ite (fun _ => costs_map (h _)) costs_pure
theorem tolled_tags (r) (a : Role L) (P rid name view) : Tolled (E := E) (CT := CT) d b e u (a.tags r P rid name view) (256 * e) :=
  tolled_whenever fun _ => tolled_keys _
theorem tolled_heard (r) (a : Role L) (P rid name view t) : Tolled (E := E) (CT := CT) d b e u (a.heard r P rid name view t) (256 * e) :=
  costs_map (tolled_whenever fun _ => tolled_keys _)
theorem tolled_advance (c : Core E L) (r) (x : Msg CT) : Tolled d b e u (advance c r x) (768 * e + d) := by
  unfold advance; dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact costs_call (n := 64 * e) (Ask.key (.keep ..)) le_rfl | exact tolled_keys _ | exact costs_call (n := 0) (Ask.hash _) le_rfl
         | exact tolled_heard .. | exact tolled_whenever fun _ => tolled_keys _
         | exact costs_each fun _ => costs_elim costs_pure fun _ => tolled_keys _
         | exact costs_call (n := d) (Ask.oracle _) le_rfl
       · omega
       try intro _)
    | split
/-- The capsules of one request weigh at most the prices f of its two committees. -/
def Capped (u : Seat L → ℕ) (f : L.Place → ℕ) : Prop :=
  ∀ (q : Request L) me, q.Admits → ∑ k, (if q.Keyed me k then u (q.seat k) else 0) ≤ f q.old + f q.new
theorem capped_all (e : ℕ) : Capped (L := L) (fun _ => e) fun _ => 128 * e := fun _ _ _ =>
  (sum_le_card_nsmul _ _ e fun _ _ => by split_ifs <;> simp).trans (by simp; omega)
theorem capped_one (s : Seat L) : Capped (fun t => if t = s then 1 else 0) fun r => if r = s.1 ∧ s.2.val < L.n s.1 then 1 else 0 := fun q me ok => by
  have side {k : Number} (h : q.Keyed me k ∧ q.seat k = s) :
      s.2.val < L.n s.1 ∧ (q.old = s.1 ∨ q.new = s.1) ∧ k.val = s.2.val + if s.1 = q.old then 0 else 128 := by
    have p : k.party.val = k.val % 128 := rfl
    have := k.2; have ne := ok.2.2.ne'
    obtain ⟨h, rfl⟩ := h; unfold Request.seat
    rcases h.2 with ⟨a, b⟩ | ⟨⟨a, b⟩, -⟩
    · rw [if_neg (by omega)]; exact ⟨b, .inr rfl, by rw [if_neg ne, p]; omega⟩
    · rw [if_pos a]; exact ⟨ok.1 _ b, .inl rfl, by rw [if_pos rfl, p]; omega⟩
  simp only [← ite_and, sum_boole, Nat.cast_id]
  rcases (univ.filter fun k => q.Keyed me k ∧ q.seat k = s).eq_empty_or_nonempty with z | ⟨k, m⟩
  · exact (card_eq_zero.2 z).trans_le (Nat.zero_le _)
  refine (card_le_one.2 fun a ha b hb => Fin.ext ((side (mem_filter.1 ha).2).2.2.trans (side (mem_filter.1 hb).2).2.2.symm)).trans ?_
  obtain ⟨m, e | e, -⟩ := side (mem_filter.1 m).2 <;> simp [e, m]
theorem told_start {c : Core E L} {x : Input' L kem} {q} (h : action c x = some (.start q)) : told x = {q.old, q.new} := by
  unfold action at h; split at h <;> simp at h
  rw [← h.2]; rfl
theorem tolled_step (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) (s : Seed)
    (cap : ∀ q me, action c x = some (.start q) → q.Admits → ∑ k, (if q.Keyed me k then u (q.seat k) else 0) ≤ n) :
    Tolled d b e u (fed s (c.step r x)) (8960 * d + 14504 * b + 768 * e + n) := by
  refine (oneDraw_step c r x).costs ?_ s
  unfold Core.step; dsimp only; split
  · exact costs_pure
  · refine costs_elim costs_pure fun _ => costs_then (costs_via ?_ (rated_step (d := d) (e := b) ..)) (by omega)
    rintro (_ | _ | _) <;> exact costs_call _ le_rfl
  next q h =>
    exact costs_ite (fun ok => costs_elim costs_pure fun me => costs_map (costs_drawn fun _ =>
      costs_next (costs_call (n := 0) _ le_rfl) (by omega) fun _ => costs_next (tolled_keys _) (by omega) fun _ =>
        costs_next ((Whole.costs_sum fun k => by split_ifs; exacts [costs_map (costs_call _ le_rfl), costs_pure]).mono (cap q me h ok))
          (by omega) fun _ => costs_pure)) costs_pure
  · exact costs_then (tolled_advance c r _) (by omega)
theorem tolled_all (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) (s : Seed) :
    Tolled d b e (fun _ => e) (fed s (c.step r x)) (8960 * d + 14504 * b + 1024 * e) :=
  (tolled_step (u := fun _ => e) c r x s fun q me _ => capped_all e q me).mono (by omega)

/-! ## The reads of a store, and a history -/
variable (F : Prims E L kem.CT)
/-- A read of the PRF weighs d. -/
def Need.toll (d : ℕ) : Need L CT → ℕ | .prf .. => d | _ => 0
theorem costs_store (i x g) : Whole.Costs (Need.toll d) (store F i x g) (toll (E := E) d d (3 * d) (fun _ => 3 * d) (.key x)) := by
  have prf (u k) (x : PrfIn kem.CT) : Whole.Costs (Need.toll d) (call (Need.prf u k x) : Prog (Need L kem.CT) Need.Ans x.Ans) d := costs_call _ le_rfl
  have key (ref : Ref) (x : PrfIn kem.CT) : Whole.Costs (Need.toll d) ((match ref with
      | .held j => fun x => call (Need.prf (.held j) (g.held j) x) | .made r k => fun x => call (Need.prf (.made r k) (g.made r k) x) :
        (x : PrfIn kem.CT) → Prog (Need L kem.CT) Need.Ans x.Ans) x) d := by cases ref <;> exact prf ..
  cases x <;> dsimp only [store, toll]
  case sign => exact costs_map (prf ..)
  case draw => split_ifs <;> exact costs_then (prf ..) (by omega)
  case send => split_ifs <;> exact costs_next (prf ..) (by omega) fun _ => costs_next (costs_call (n := 0) _ le_rfl) (by omega) fun _ => costs_pure
  case link =>
    exact costs_elim costs_pure fun _ => costs_next (prf ..) (by omega) fun _ => costs_next (costs_call (n := 0) _ le_rfl) (by omega) fun _ =>
      costs_next (prf ..) (by omega) fun _ => costs_pure
  case point => exact costs_then (prf ..) (by omega)
  case tag | test => exact costs_then (key ..) (by omega)
  case keep =>
    exact costs_next (costs_each (n := d) fun _ => costs_ite (fun _ => costs_pure) (prf ..)) (by omega) fun _ => costs_then (prf ..) (by omega)
theorem costs_history (m : Machine E L kem) : ∀ l, Whole.Costs (fun _ => d) (history F m l) (27000 * d * l.length)
  | [] => trivial
  | y :: l => costs_le (costs_history m l) (fun s => costs_map (costs_serve (w := toll d d (3 * d) fun _ => 3 * d) (fun
      | .oracle _, _ => costs_map (costs_call _ le_rfl)
      | .hash _, _ => costs_pure
      | .key x, g => costs_via (fun | .prf .. => costs_call _ le_rfl | .wrap .. | .unwrap _ => costs_pure) (costs_store F _ x g))
        (tolled_all ..) _)) (by rw [List.length_cons, Nat.mul_succ]; omega)
end Graupel.Reshare.Moves.Count
