import Frm.GatMutBase
import Frm.GatMain
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Lss Frm.Sum
variable {Pt K L O : Type}

/-- The honest parties make the requests l for sums in turn. -/
def asks : List (Pt × GReq Pt L K O) → Prog (GH Pt L K O) (BB K O) Unit
  | [] => .ret ()
  | e :: l => .ask (.inr e) fun _ => asks l
/-- Party i reads the public data of record 0. -/
def reveal (i : Pt) : Prog (GH Pt L K O) (BB K O) (Option K) :=
  .ask (.inl (.info i 0)) fun a => .ret (match a with | .pub o => o | _ => none)

def sH : Step K (Pt × Nat) (Option (K × K)) := fun x _ => .pure (some (x, x), x)
def sA : Step K Empty Empty := fun _ e => e.elim
def True' (x : K) (c : Cache K K) : Prop := ∀ g y, c g = some y → y = (x, x)
theorem True'.keep {x : K} {c : Cache K K} (h : True' x c) (g : Nat) : True' x (c.keep g (x, x)) ∧ c.keep g (x, x) g = some (x, x) := by
  have t : True' x (c.keep g (x, x)) := fun a y e => by
    unfold Cache.keep at e; split at e
    · exact h a y e
    · by_cases k : a = g
      · subst k; rw [put_self] at e; exact (Option.some.inj e).symm
      · rw [put_ne _ _ k] at e; exact h a y e
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (keep_some c g (x, x))
  exact ⟨t, by rw [e, t g y e]⟩
theorem E_read (x : K) (c : Cache K K) (h : True' x c) (i : Pt) (g : Nat) (G) :
    ((read1 c i g).run sH x).E G = G ((some x, c.keep g (x, x)), x) := by
  simp only [read1, E_ask, sH, E_pure, E_ret, (h.keep g).2, Option.map_some]
theorem E_readAll (x : K) (i : Pt) : ∀ (l : List Nat) (c : Cache K K), True' x c →
    ∃ c', True' x c' ∧ ∀ G, ((readAll i l c).run sH x).E G = G ((true, c'), x)
  | [], c, h => ⟨c, h, fun _ => E_ret _ _ _ _⟩
  | g :: l, c, h => by
    obtain ⟨c', a, b⟩ := E_readAll x i l _ (h.keep g).1
    exact ⟨c', a, fun G => by simp only [readAll, E_run_bind, E_read x c h, Option.isSome_some, if_true, b]⟩

variable (B : BoxPar Pt K O) (Q' : GReq Pt L K O → Prop)
noncomputable def logOf : List (Pt × GReq Pt L K O) → GL Pt L K O → GL Pt L K O
  | [], gl => gl
  | e :: l, gl => logOf l (if B.cor e.1 = false ∧ e.1 ∈ e.2.r.W ∧ Q' e.2 ∧ e.2.Ok B then e :: gl else gl)
theorem mem_logOf : ∀ (l gl : GL Pt L K O) e, e ∈ logOf B Q' l gl → e ∈ l ∨ e ∈ gl
  | [], _, _, h => .inr h
  | a :: l, gl, e, h => by
    rcases mem_logOf l _ e h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · split at h
      · exact (List.mem_cons.1 h).imp_left fun (x : e = a) => x ▸ List.mem_cons_self ..
      · exact .inr h
def Quiet (x : K) (gl : GL Pt L K O) (z : (BSt Pt K L K O × GL Pt L K O) × K) : Prop :=
  z.1.1.log = [] ∧ z.1.2 = gl ∧ z.2 = x ∧ True' x z.1.1.c
theorem run_asks (x : K) : ∀ (l gl : GL Pt L K O) z, Quiet x gl z →
    ∃ z', Quiet x (logOf B Q' l gl) z' ∧ ∀ G, ((asks l).run (wrap (gxH B Q') sH) z).E G = G ((), z')
  | [], _, z, h => ⟨z, h, fun _ => E_ret _ _ _ _⟩
  | (i, r) :: l, _, ⟨⟨b, gl⟩, _⟩, ⟨h1, rfl, rfl, h4⟩ => by
    by_cases ok : B.cor i = false ∧ i ∈ r.r.W ∧ Q' r ∧ r.Ok B
    · obtain ⟨c', a, e⟩ := E_readAll x i r.r.G b.c h4
      obtain ⟨z', q, e'⟩ := run_asks x l ((i, r) :: gl) (({ b with c := c' }, (i, r) :: gl), x) ⟨h1, rfl, rfl, a⟩
      refine ⟨z', by simpa only [logOf, if_pos ok] using q, fun G => ?_⟩
      simp only [asks, E_ask, E_wrap, gxH_r, if_pos ok, E_run_map, e, if_true, e']
    · obtain ⟨z', q, e'⟩ := run_asks x l gl ((b, gl), x) ⟨h1, rfl, rfl, h4⟩
      refine ⟨z', by simpa only [logOf, if_neg ok] using q, fun G => ?_⟩
      simp only [asks, E_ask, E_wrap, gxH_r, if_neg ok, E_ret, e']
def quiet (gl : GL Pt L K O) : JA Pt L K O Empty → JC Pt L K O Empty × GL Pt L K O
  | .inl (.inl .log) => (.inl (.inl (.log [])), gl)
  | .inl (.inl (.allow ..)) => (.inl (.inl (.bit false)), gl)
  | .inl (.inr .log) => (.inl (.inr (.log gl)), gl)
  | .inl (.inr (.look _)) => (.inl (.inr (.val none)), gl)
  | .inr e => e.elim
theorem quiet_adv {l : GL Pt L K O} (hl : ∀ r v, AllAsked B.cor l r → r.gate = true ∧ ¬ Holds r.chk v) {x : K} {b : BSt Pt K L K O}
    {gl : GL Pt L K O} (m : ∀ y ∈ gl, y ∈ l) (h1 : b.log = []) (a) (G) :
    (onAdv (gxN B Q') sH sA ((b, gl), x) a).E G = G ((quiet gl a).1, ((b, gl), x)) := by
  rcases a with ((_ | ⟨j, r⟩) | _ | r) | ⟨⟨⟩⟩
  · simp only [onAdv, E_map, E_wrap, gxN_l, bxN_log, E_run_map, E_ret, h1, quiet]
  · simp only [onAdv, E_map, E_wrap, gxN_l, bxN_allow, E_run_map, quiet]
    rw [if_neg fun ⟨⟨_, m⟩, _⟩ => (by rw [h1] at m; cases m), E_ret]
  · simp only [onAdv, E_map, E_wrap, gxN_log, E_ret, quiet]
  · simp only [onAdv, E_map, E_wrap, gxN_look, E_ret, quiet]
    rw [if_neg fun ⟨⟨⟨j, a⟩, e⟩, c⟩ =>
      have := hl r (b.c.val B.x0) ⟨⟨j, m _ a⟩, fun j w o => m _ (e j w o)⟩
      this.2 (c this.1)]
theorem quiet_reveal {x : K} {b : BSt Pt K L K O} (gl : GL Pt L K O) (h : True' x b.c) (i : Pt) (y : K) :
    ((reveal i).run (wrap (gxH B Q') sH) ((b, gl), x)).E (fun o => ind (decide (o.1 = some y))) = ind (decide (x = y)) := by
  simp only [reveal, E_ask, E_wrap, gxH_l, bxH_info, E_run_map, E_read x b.c h, E_ret, Option.some.injEq]
/-- **F_sum hides the value.** After requests l in which each sum lacks an honest member or has a false claim, no simulator guesses the value with probability above 1/|u|. -/
theorem gbox_hides {A' C' : Type} (σ : Simu A' C' _ _) {u : List K} (hn : u.Nodup) (l : List (Pt × GReq Pt L K O))
    (hl : ∀ r v, AllAsked B.cor l r → r.gate = true ∧ ¬ Holds r.chk v) (P : Prog A' C' K) (i : Pt) :
    ((guessIn (asks l) P (reveal i)).out (σ.on ((gbox B Q').on (secret Pt u))).sys).E ind ≤ (u.length : Rat)⁻¹ := by
  refine unguessed σ ((gbox B Q').on (secret Pt u)) hn (fun x gl z => gl = logOf B Q' l [] ∧ Quiet x gl z) quiet (logOf B Q' l [])
    (fun F g h => ?_) (fun x gl z a h => ?_) (fun x gl z y h => ?_) P
  · refine Rat.le_trans (le_of_eq' (E_map _ (unif u) _)) (E_mono _ fun x => ?_)
    obtain ⟨z', q, e⟩ := run_asks B Q' x l [] ((⟨fun _ => none, [], []⟩, []), x) ⟨rfl, rfl, rfl, nofun⟩
    exact Rat.le_trans (le_of_eq' (e _)) (h x z' ⟨rfl, q⟩)
  · obtain ⟨⟨b, gl'⟩, s⟩ := z
    obtain ⟨e, h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4; subst h2 h3
    refine ⟨((b, gl'), s), ⟨by rcases a with ((_ | _) | _ | _) | ⟨⟨⟩⟩ <;> exact e,
      by rcases a with ((_ | _) | _ | _) | ⟨⟨⟩⟩ <;> exact ⟨h1, rfl, rfl, h4⟩⟩, fun G => ?_⟩
    rw [on_adv]
    exact quiet_adv B Q' hl (fun y hy => (mem_logOf B Q' l [] y (e ▸ hy)).resolve_right nofun) h1 a G
  · obtain ⟨⟨b, gl'⟩, s⟩ := z
    obtain ⟨e, h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4; subst h2 h3
    exact le_of_eq' (quiet_reveal B Q' gl' h4 i y)

end Frm.Mut
