import HelpedWhiteout.Proof.VeilLayer
/-! # The layer over the box that draws openings late is the game with uniform tokens -/
noncomputable section
namespace HelpedWhiteout.Sessions.Veil
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ}

abbrev Deep : Pt G → Type := Two Priv.Ans (Sealed.Cell (St := Label G) (Sd := Seed) Dig (Pad G.b))
def back : (z : Pt G) → Pt.Ans z → Deep z | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id
theorem countable_pt (z : Pt G) : Countable (Pt.Ans z) := by rcases z with (_ | _) | _ <;> infer_instance
abbrev LateState (G : Setting) := Sealed.Late (Label G) Seed Dig Pair (Pad G.b)
/-- The state of the game is that of the box and the layer, and the box holds the digest and the body of a token that is not bound. -/
structure Late (A : Mat) (T : Tokens G) (t : (Label G → Pair) × LateState G) (K : Mid G) : Prop where
  shut : ∀ x, K.shut x = (t.2.made x).map (·.1)
  known : K.known = t.2.known
  seen : K.seen = t.2.seen
  cells : K.cells = t.2.cells
  lost : K.lost → t.2.lost
  y : K.y = t.1
  used : ∀ x ∈ t.2.used, T x ≠ none
  made : ∀ x u, T x = some u → u.bound = none → t.2.made x = some (u.sent.1, u.sent.2, G.piece, fun y => enc G.b (image A y))
variable (g : (z : Pt G) → Pt.Ans z)
abbrev deep (z : Pt G) : Deep z := back z (g z)
abbrev lateUnder := under (Priv.Ans (G := G)) (Sealed.lateHost (St := Label G) (Sd := Seed) (D := Dig) (W := Pair) (P := Pad G.b))
theorem update_inst {ι β : Type} {d d' : DecidableEq ι} {f f' : ι → β} (e : f = f') (a : ι) (v : β) :
    @update ι (fun _ => β) d f a v = @update ι (fun _ => β) d' f' a v := by rw [e, Subsingleton.elim d d']
theorem late_read (s : LateState G) {c} (e : c = s.cells) (x sd) : Twin (deep g) g (second (s.read x sd)) (onCom c x sd) Eq := by
  rw [e, Sealed.Late.read, onCom]; rcases s.cells (x, sd) with _ | v
  · exact .eval (fun _ _ => trivial) (fun _ _ => trivial) rfl
  · exact .pure rfl

theorem late_step (i₀ : Given G) (F : Party G → Share G) (L : Log G) (t K) (r : Late i₀.a.2 L.token t K) (x : Call G) :
    Twin (deep g) g (step (atop (boxed i₀ F) lateUnder) x (L, t)) (step (veiled i₀ F) x (L, K))
      fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Late i₀.a.2 a.2.1.token a.2.2 b.2.2 := by
  obtain ⟨Y, s⟩ := t
  have cell (x : Cell G) : NoDraw (onCell x) := noDraw_call _
  refine step_twin (Late i₀.a.2) r (fun y => ?_) (fun x sd => ?_) (fun j β k => ?_)
    (fun x e => ?_) (fun i β rq u e n => ?_) (fun i β k rq sd u e n => ?_) x
  · exact .eval (fun _ => trivial) (fun _ => trivial) rfl
  · rw [over_com, Sealed.lateHost, second, Hop.via_map]
    exact .mapL (.mapL (late_read g s r.cells x sd))
  · rw [over_lend]
    refine .map (.eval (noDraw_down (noDraw_lent _ noDraw_privCell _ _)) (noDraw_lent _ cell _ _) ⟨?_, r⟩)
    rw [eval_down, eval_lent, eval_lent]; rfl
  · rw [over_commit, Sealed.lateHost, if_neg fun m => r.used x m e]
    refine .draw _ fun v => .pure ⟨rfl, fun x' => ?_, r.known, r.seen, r.cells, Or.imp r.lost fun m => r.seen ▸ m, r.y,
      fun x' m => ?_, fun x' u e' n => ?_⟩ <;> by_cases c : x' = x
    · simp [c]
    · simpa [c] using r.shut x'
    · simp [c]
    · rw [update_of_ne c]; exact r.used x' ((List.mem_cons.1 m).resolve_left c)
    · subst c; rw [update_self] at e'; cases e'; simp
    · rw [update_of_ne c] at e'; simpa [c] using r.made x' u e' n
  · rw [over_bind, Sealed.lateHost, r.made _ u e n]
    refine .draw _ fun y => .draw _ fun sd => .pure ⟨rfl, fun x' => ?_, by dsimp only; exact update_inst r.known _ _, r.seen,
      by dsimp only; exact update_inst r.cells _ _, r.lost, update_inst r.y _ _,
      fun x' m => ?_, fun x' u' e' n' => ?_⟩ <;> by_cases c : x' = (rq.rid, rq.k, i)
    · simp [c]
    · simpa [c] using r.shut x'
    · simp [c]
    · rw [update_of_ne c]; exact r.used x' m
    · subst c; rw [update_self] at e'; cases e'; cases n'
    · rw [update_of_ne c] at e'; simpa [c] using r.made x' u' e' n'
  · have keep {s K} (r : Late i₀.a.2 L.token (Y, s) K) :
        Late i₀.a.2 (update L.token (β.rid, k, i) (some { u with spent := true })) (Y, s) K := by
      refine { r with used := fun x' m => ?_, made := fun x' u' e' n' => ?_ } <;> by_cases c : x' = (β.rid, k, i)
      · simp [c]
      · rw [update_of_ne c]; exact r.used x' m
      · subst c; rw [update_self] at e'; cases e'; exact r.made _ u e n'
      · rw [update_of_ne c] at e'; exact r.made x' u' e' n'
    rw [over_answer]
    refine .bind (Mid := fun a b => a.1 = b.1 ∧ Late i₀.a.2 L.token (Y, a.2) b.2) ?_ ?_
    · refine rel_challenged (M := Up G) (M' := StateT (Mid G) (On G)) (fun p p' => ∀ s K, Late i₀.a.2 L.token (Y, s) K →
          Twin (deep g) g (p.serve lateUnder s) (p'.run K) fun a b => a.1 = b.1 ∧ Late i₀.a.2 L.token (Y, a.2) b.2)
        (fun a s K r => .pure ⟨rfl, r⟩) (fun h h' s K r => ?_) _ (fun y s K r => ?_) (fun x o s K r => ?_) _ _ _ s K r
      · rw [serve_seq]; exact (h s K r).bind fun a b e => e.1 ▸ h' a.1 a.2 b.2 e.2
      · exact .eval (fun _ => trivial) (fun _ => trivial) ⟨rfl, r⟩
      · rw [serve_toBox, Sealed.lateHost, second, Hop.via_map]
        refine .map ((late_read g s r.cells x o).mono ?_)
        rintro v _ rfl
        exact ⟨rfl, { r with
          seen := congrArg _ r.seen
          lost := Or.imp r.lost (Or.imp (fun m => by simpa [r.shut x] using m) fun m => r.known ▸ m) }⟩
    rintro ⟨_ | ⟨ct, c⟩, s⟩ ⟨_, K⟩ ⟨rfl, r⟩
    · exact .pure ⟨rfl, keep r⟩
    simp only [finish]; split_ifs
    · refine .eval (noDraw_map _ (noDraw_down (noDraw_map _ (noDraw_handsIn noDraw_privCell _ _ _ _ _))))
        (noDraw_bind (noDraw_handsIn cell _ _ _ _ _) fun _ => trivial) ?_
      simp only [eval_bind, eval_map, eval_down, eval_handsIn, eval_pure]
      exact ⟨by rw [r.y]; rfl, keep r⟩
    · exact .pure ⟨rfl, keep r⟩

theorem late_le_veiled (B : Caller G w) :
    (Sealed.late (Label G) Seed Dig Pair (Pad G.b)).chance ((veil G w).run B) ≤ (veiledGame G w).chance B := by
  have := @countable_pt G
  rw [Sealed.late, box_veil _ _ _ _ fun _ _ _ => ⟨_, rfl⟩]
  refine on_le_read id back injective_id (by rintro (_ | _ | _) <;> exact PMF.map_id _)
    (fun s t => s.1.1 = t.1 ∧ s.1.2.1 = t.2.1 ∧ Late s.1.1.1.a.2 s.1.2.1.token (s.1.2.2, s.2) t.2.2) (fun g => ?_) ?_ ?_ B
  · exact .draw _ fun a => .pure ⟨rfl, rfl, rfl, by constructor <;> simp [Mid.empty, Log.empty]⟩
  · rintro g x ⟨⟨a, L, Y⟩, s⟩ ⟨_, _, K⟩ ⟨e, e', r⟩
    dsimp only at e e'; subst e e'
    exact .map ((late_step g a.1 a.2 L (Y, s) K r x).mono fun a b e => ⟨e.1, rfl, e.2⟩)
  · rintro g f ⟨⟨a, L, Y⟩, s⟩ ⟨_, _, K⟩ ⟨e, e', r⟩
    dsimp only at e e'; subst e e'
    refine .map (.eval (noDraw_down (noDraw_verified noDraw_privH _ _)) (noDraw_verified (hash := onH) (fun _ => noDraw_call _) _ _) ?_)
    rw [eval_down, eval_verified, eval_verified]
    simp only [decide_eq_true_eq]
    exact And.imp id (mt r.lost)
end HelpedWhiteout.Sessions.Veil
