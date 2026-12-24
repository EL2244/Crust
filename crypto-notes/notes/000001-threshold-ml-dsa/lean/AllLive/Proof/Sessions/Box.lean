import AllLive.Proof.Sessions.BoxReveal
import AllLive.Proof.Sessions.BoxRespond
/-! # The last session game, on a log that is apart, is at most the box under the outer layer -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
namespace Boxed
variable {G : Setting} {α : Type} {g : Tbl G}

theorem format_inj {c c' m m' : Bytes} (h : c.length < 256) (h' : c'.length < 256) (e : format c m = format c' m') : c = c' ∧ m = m' := by
  simp only [format, List.cons_append, List.cons.injEq, true_and] at e
  have := congrArg Fin.val e.1
  simp only [Fin.ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this
  exact List.append_inj e.2 this
theorem head_inj {o o' : Out} (h : take 64 o = take 64 o') : head o = head o' :=
  List.ofFn_injective (by rw [ofFn_head, ofFn_head, h])
theorem steps : ∀ x, Step g x
  | .inl (.inl y) => step_f y
  | .inl (.inr x) => step_point x
  | .inr (.deal ek) => (asked_deal ek).step
  | .inr (.load i p) => (asked_load i p).step
  | .inr (.commit i) => (asked_commit i).step
  | .inr (.reveal ..) => (asked_reveal _ _ _ _ _).step
  | .inr (.flag ..) => (asked_flag _ _).step
  | .inr (.respond ..) => (asked_respond _ _).step
/-- A win of the game is a win in the box. -/
theorem last (some : ∃ i, i ∉ G.C) (o : Output) {s : All G} {E cs} (I : Inv g s) (t : Tie g s E cs) :
    fixed g (final flat true o s) true ≤ fixed g.f (Held.ending (format o.1 o.2.1, o.2.2) (below s.1 cs)) true := by
  obtain ⟨b, s, K⟩ := s
  have nd : NoDraw (Held.ending (format o.1 o.2.1, o.2.2) (below b cs)) :=
    noDraw_bind (noDraw_accepts (hash := call) noDraw_call _ _ _ _) fun _ => noDraw_bind (noDraw_digest (hash := call) noDraw_call _ _) fun _ => trivial
  rw [← masked_summed, fixed_final, fixed_eval _ nd]
  by_cases w : (PMF.pure (eval g.f (Held.ending (format o.1 o.2.1, o.2.2) (below b cs)))) true = 1
  · exact (PMF.coe_le_one _ _).trans w.ge
  rw [PMF.pure_apply_of_ne]
  · exact bot_le
  intro e
  obtain ⟨lost, -, ok, len, un, A⟩ := of_decide_eq_true e.symm
  refine w (PMF.pure_apply .. |>.trans (if_pos (Eq.symm ?_)))
  have R := (show Records g b (gidOf g s) s K from I.records).later (grown_heard g (accepts call 55 b.k.pk (format o.1 o.2.1) o.2.2) K).later
  rw [Held.ending, eval_bind, eval_bind, eval_pure]
  refine decide_eq_true ⟨lost, ok, fun c hc hp q => ?_⟩
  have q : List.ofFn c.mu = muAt g b (format o.1 o.2.1) := q.trans (eval_digest (hash := call) ..)
  obtain ⟨m, hc⟩ := List.getElem?_of_mem hc
  have lt : m < E.length := t.length ▸ (List.getElem?_eq_some_iff.1 hc).1
  have B := t.both m _ c (List.getElem?_eq_getElem lt) hc
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨i, hi, ni⟩ := un E[m].ssid
  obtain ⟨a, e, op, qe⟩ := B.bound i ((B.picks p hp).1 i hi)
  obtain ⟨-, -, -, -, -, ctx, msg, cx, bd, mu, lg⟩ := R.opened i a e op
  have := A _ lg _ (mem_heard g (asked_accepts ..) K) (head_inj (mu.symm.trans ((B.opened i a e op qe).1.symm.trans q)))
  obtain ⟨rfl, rfl⟩ := format_inj cx len (List.append_cancel_left (Low.f.inj this))
  exact ni (qe ▸ bd)
/-- The simulation at one table. -/
theorem val_le {lst : Bytes × Sig → BS G → P Bool} (last : ∀ (o : Output) s E cs, Inv g s → Tie g s E cs →
      fixed g (final flat true o s) true ≤ fixed g.f (lst (format o.1 o.2.1, o.2.2) (below s.1 cs)) true) (p : Prog (Ora G.r G.κ ⊕ Req G) (Reply G) Output) {s : All G} {E cs} (h : Inv g s) (x : Tie g s E cs) :
    val (fun x s => fixed g (reply flat x s)) (fun o s => fixed g (final flat true o s) true) p s ≤
      val (right g) (fun o s => fixed g.f (lst (format o.1 o.2.1, o.2.2) s.2) true) p (above s E, below s.1 cs) := by
  have keep (x s) (d : s.1.k.lost ∨ ¬ s.2.2.Apart) (r) (hr : r ∈ (fixed g (reply flat x s)).support) : r.2.1.k.lost ∨ ¬ r.2.2.2.Apart :=
    d.imp (fun d => (reply_move summed_keeps x s r hr).1 ▸ d) fun d a => d (apart_reply summed_keeps x s r hr a)
  refine val_le_dead (fun s (t : Outer.State G × BS G) => Inv g s ∧ ∃ E cs, t = (above s E, below s.1 cs) ∧ (Live g s → Tie g s E cs))
    (fun s => s.1.k.lost ∨ ¬ s.2.2.Apart) (fun o s d => final_dead g summed o d) keep ?_ ?_ p s _ ⟨h, E, cs, rfl, fun _ => x⟩
  · rintro o s _ ⟨I, E, cs, rfl, r⟩
    by_cases d : s.1.k.lost ∨ ¬ s.2.2.Apart
    · exact (final_dead g summed o d).trans_le bot_le
    · push Not at d; exact last o _ _ _ I (r ⟨I, d.2, d.1⟩)
  · rintro x s _ F F' ⟨I, E, cs, rfl, r⟩ dead le
    by_cases d : s.1.k.lost ∨ ¬ s.2.2.Apart
    · rw [avg_zero _ fun y hy => dead y.1 y.2 (keep x s d y hy)]; exact bot_le
    push Not at d
    refine le_trans (avg_le_avg (F' := fun y => if Live g y.2 then F y else 0) fun y hy => ?_)
      (steps x s E cs _ F' ⟨I, d.2, d.1⟩ (r ⟨I, d.2, d.1⟩) (fun y s' n => if_neg n) fun y s' E' cs' tie => ?_)
    · split_ifs with l
      · exact le_rfl
      · refine (dead y.1 y.2 ?_).le
        by_contra n; push Not at n
        exact l ⟨inv_reply summed_keeps x I y hy, n.2, n.1⟩
    · split_ifs with l
      · exact le y s' _ ⟨l.1, E', cs', rfl, tie⟩
      · exact bot_le

/-! ## One family of oracles for both sides -/
abbrev Joint (G : Setting) : Side G ⊕ Bytes → Type := Two Side.Ans fun _ => Out
def place : Side G ⊕ Bytes → Low G
  | .inl (.point x) => .s x | .inl (.digest n) => .tok n | .inl (.pads a j c) => .pads a j c | .inr y => .f y
def back : (z : Side G ⊕ Bytes) → (place z).Ans → Joint G z
  | .inl (.point _), v => v | .inl (.digest _), v => v | .inl (.pads ..), v => v | .inr _, v => v
def route (z : Side G ⊕ Bytes) : L G (Joint G z) := back z <$> call (place z)
theorem place_injective : Injective (place (G := G)) := by
  rintro ((_ | _ | _) | _) ((_ | _ | _) | _) h <;> simp_all [place]
instance (z : Low G) : Countable z.Ans := by
  rcases z with x | _ | _ | _ | ⟨_, u⟩ | _ | _ | _
  · cases x
    case deal _ u => cases u <;> (dsimp only [Low.Ans, Point.Ans, Use.Ans]; infer_instance)
    all_goals dsimp only [Low.Ans, Point.Ans]; infer_instance
  case under => cases u <;> (dsimp only [Low.Ans, Under.Ans]; infer_instance)
  all_goals dsimp only [Low.Ans]; infer_instance
variable (g)
theorem fixed_second (p : P α) : fixed g ((second (V₀ := Side.Ans) p).via route) = fixed g.f p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_under (p : Outer.Code G α) (t : BS G) :
    fixed g ((p.serve (under Side.Ans (Held.answer G.C G.qs false)) t).via route) = run g p t := by
  rw [Common.via_serve, fixed_serve, run]
  congr 1; funext y t
  rcases y with x | z
  · exact fixed_second g _
  · cases z <;> rfl
omit g in
/-- The first step of the box with no table. -/
def first (σ : PMF (Start G.r)) : P (Inner.Shown G.r × BS G) := do
  let k ← sample σ; pure (k.shown G.C, ⟨k, none, [], fun _ => none⟩)
omit g in
theorem boxes_of (A : Adversary G) (σ : PMF (Start G.r)) (lst : Bytes × Sig → BS G → P Bool)
    (last : ∀ g (o : Output) s E cs, Inv g s → Tie g s E cs →
      fixed g (final flat true o s) true ≤ fixed g.f (lst (format o.1 o.2.1, o.2.2) (below s.1 cs)) true) :
    (stored σ true flat true).chance A ≤
      (Game.on (fun _ : Bytes => unif Out) (first σ) (Held.answer G.C G.qs false) lst).chance ((outer G).run A) := by
  rw [comp_on]
  refine le_of_le_of_eq ?_ (on_via (ν' := Low.law true) route (fun p => tables.1 _ _ _ _ _ _ _ place back p place_injective fun z => by
    rcases z with (_ | _ | _) | _ <;> exact PMF.map_id _) _ _ _ A)
  rw [stored, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have le {p p' : L G Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
      lazy (Low.law true) p (fun _ => none) true ≤ lazy (Low.law true) p' (fun _ => none) true := by
    have := lazy_le (Low.law true) p p' (pure false) 1 0 fun g => (h g).trans (by simp only [one_mul, add_zero]; exact le_self_add)
    simpa [lazy_pure] using this
  refine le fun (g : Tbl G) => ?_
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run]
  have er : (fun x s => fixed g ((Law.nest (outer G).host (under (outer G).V (Held.answer G.C G.qs false)) x s).via route)) = right g := by
    funext x s
    exact (congrArg _ (Common.via_map ..)).trans ((fixed_map ..).trans (congrArg _ (fixed_under g _ _)))
  have el : (fun (o : Output) (s : (outer G).σ × BS G) => fixed g ((((outer G).last o s.1).serve (under (outer G).V (Held.answer G.C G.qs false)) s.2 >>=
      fun r => second (lst r.1 r.2)).via route) true) = fun o s => fixed g.f (lst (format o.1 o.2.1, o.2.2) s.2) true := by
    funext o s; exact congrArg (· true) (fixed_second g _)
  show avg (σ.bind fun k => (unif _).bind fun seeds => (unif _).bind fun table => PMF.pure _) _ ≤
    avg (σ.bind fun k => (unif _).bind fun seeds => (unif _).bind fun table => PMF.pure _) _
  simp only [Boxed.avg_bind', avg_pure]
  refine avg_le_avg fun k _ => avg_le_avg fun seeds _ => avg_le_avg fun table _ => ?_
  refine le_of_le_of_eq (val_le (s := (⟨k, eks seeds, table⟩, .start, .empty)) (E := []) (cs := []) (last g) _ (inv_start _)
    ⟨rfl, List.nodup_nil, ?_, ?_, fun _ => le_rfl, fun _ _ _ h => by cases h⟩) ?_
  rotate_left 2
  · rw [← er]; erw [← el]
    exact (fixed_run g _ (fun o (s : (outer G).σ × BS G) => ((((outer G).last o s.1).serve (under (outer G).V
      (Held.answer G.C G.qs false)) s.2 >>= fun r => second (lst r.1 r.2)).via route)) _ _).symm
  · rintro i d ⟨a, e, m, -⟩; cases m
  · intro d k i h; cases h
omit g in
theorem some_honest (ok : G.r.Ok) (few : #G.C < G.r.T) : ∃ i, i ∉ G.C := by
  by_contra n; push Not at n
  have := ok.size.2
  rw [eq_univ_iff_forall.2 n, card_univ, Fintype.card_fin] at few; omega
end Boxed
open Boxed in
theorem boxes : Boxes := fun _ A ok few σ => boxes_of A σ Held.ending fun _ o _ _ _ I t => last (some_honest ok few) o I t
end AllLive.Proof
