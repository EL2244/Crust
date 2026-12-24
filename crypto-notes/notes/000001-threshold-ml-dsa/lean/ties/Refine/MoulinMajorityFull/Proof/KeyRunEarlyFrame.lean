import Refine.MoulinMajorityFull.Proof.LocalBase
import Rust.MoulinMajorityFull.Funs.Key
import Rust.Std.DefaultsSpec
open moulin_majority_full.key moulin_majority_full.link.Link.Insts moulin_majority_full.link.received moulin_majority_full.prep
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Aeneas.Data.Coinductive
variable [X : MoulinMajority.Rust.Ext]

def LinkKept (x y : link.Link) : Prop := y.passed = x.passed ∧ y.keys = x.keys

theorem LinkKept.refl (x : link.Link) : LinkKept x x := ⟨rfl, rfl⟩
theorem LinkKept.trans {x y z : link.Link} (h : LinkKept x y) (h' : LinkKept y z) : LinkKept x z :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (m >>= f) = .ok r) :
    ∃ a, m = .ok a ∧ f a = .ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

unseal Result in
theorem csup_ok {β : Type} {c : Result β → Prop} (hc : Lean.Order.chain c) {b : β} (h : Lean.Order.CCPO.csup hc = Result.ok b) :
    c (Result.ok b) := by
  by_contra hne
  have hdiv : ∀ x, c x → x = Result.div := by
    intro x hx
    have hle : Lean.Order.PartialOrder.rel x (Lean.Order.CCPO.csup hc) := Lean.Order.le_csup hc hx
    rw [h] at hle
    have hle' : @Lean.Order.PartialOrder.rel (ITree RustEffect β) _ (show ITree RustEffect β from x) (ITree.ret b) := hle
    have e := ITree.le_unfold (E := RustEffect) (R := β) (show ITree RustEffect β from x) (ITree.ret b)
    have hle'' := cast e hle'
    rcases hle'' with e | ⟨r, e1, e2⟩ | ⟨i, t1, t2, e1, e2, -⟩
    · exact e
    · have ex : x = Result.ok r := e1
      have hrb : r = b := by
        have e3 : ITree.ret (E := RustEffect) b = ITree.ret r := e2
        exact ((ret_inj).1 e3).symm
      subst hrb
      exact absurd (ex ▸ hx) hne
    · simp [Result.ok] at e2
  have hle : Lean.Order.PartialOrder.rel (Lean.Order.CCPO.csup hc) (Result.div : Result β) :=
    Lean.Order.csup_le hc fun x hx => by rw [hdiv x hx]; exact Lean.Order.PartialOrder.rel_refl
  have := ITree.le_div_is_div _ hle
  rw [h] at this
  simp [Result.ok, Result.div] at this

theorem loop_ok {α β : Type} (body : α → Result (ControlFlow α β)) (I : α → Prop) (Q : β → Prop)
    (hb : ∀ a, I a → ∀ c, body a = .ok c → match c with | .cont a' => I a' | .done b => Q b) :
    ∀ a, I a → ∀ b, loop body a = .ok b → Q b := by
  delta loop
  refine Lean.Order.fix_induct _ (fun (k : α → Result β) => ∀ a, I a → ∀ b, k a = .ok b → Q b) ?_ ?_
  · refine Lean.Order.admissible_pi _ fun a => Lean.Order.admissible_apply (fun a (t : Result β) => I a → ∀ b, t = Result.ok b → Q b) a ?_
    intro c hc hall hI b hsup
    exact hall _ (csup_ok hc hsup) hI b rfl
  · intro k ih a hI b h
    obtain ⟨cf, h1, h2⟩ := bind_ok_inv h
    have := hb a hI cf h1
    cases cf with
    | cont a' => exact ih a' this b h2
    | done b' => simp at h2; subst h2; exact this

theorem wait_kept (x : link.Link) (m : Option (alloc.vec.Vec Std.U8)) :
    ∀ r, x.wait m = .ok r → r.2 = { x with line := r.2.line } := by
  intro r h
  unfold link.Link.wait at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok_inv h) | (split at h) | (dsimp only at h))
  all_goals (simp only [Result.ok.injEq] at h; subst h; rfl)

theorem test_tags_kept (x : link.Link) (ld : Received) (i : Std.Usize) :
    ∀ r, x.test_tags ld i = .ok r → r.2 = { x with line := r.2.line } := by
  intro r h
  unfold link.Link.test_tags at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok_inv h) | (split at h) | (dsimp only at h))
  all_goals (simp only [Result.ok.injEq] at h; subst h; rfl)

theorem trade_loop0_kept (x : link.Link) fields me cr priv i :
    ∀ r, link.Link.trade_loop0 x fields me cr priv i = .ok r → r.1 = x := by
  unfold link.Link.trade_loop0
  refine loop_ok _ (fun _ => True) (fun (r : link.Link × alloc.vec.Vec wire.Vector) => r.1 = x) ?_ _ trivial
  intro a _ c h
  unfold link.Link.trade_loop0.body at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok_inv h) | (split at h) | (dsimp only at h))
  all_goals (simp only [Result.ok.injEq] at h; subst h; trivial)

theorem trade_loop2_kept (x : link.Link) (ld : Received) (k : Std.Usize) :
    ∀ r, x.trade_loop2 ld k = .ok r → r.2 = { x with line := r.2.line } := by
  unfold link.Link.trade_loop2
  refine loop_ok _ (fun (a : link.Link × Std.Usize) => a.1 = { x with line := a.1.line })
    (fun (r : core.result.Result Received End × link.Link) => r.2 = { x with line := r.2.line }) ?_ _ rfl
  rintro ⟨y, k'⟩ hy c h
  dsimp only at hy
  unfold link.Link.trade_loop2.body at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok_inv h) | (split at h) | (dsimp only at h))
  all_goals (simp only [Result.ok.injEq] at h; subst h; dsimp only)
  all_goals first
    | exact hy
    | (have e := test_tags_kept y ld k' _ (by assumption)
       rw [e, hy])

theorem wait_kk {x : link.Link} {m : Option (alloc.vec.Vec Std.U8)} {w} (h : x.wait m = .ok w) : LinkKept x w.2 := by
  rw [wait_kept x m w h]; exact ⟨rfl, rfl⟩
theorem loop2_kk {y : link.Link} {ld : Received} {k : Std.Usize} {w} (h : y.trade_loop2 ld k = .ok w) :
    LinkKept y w.2 := by
  rw [trade_loop2_kept y ld k w h]; exact ⟨rfl, rfl⟩

theorem trade_kk (x : link.Link) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ r, x.trade fs dt = .ok r → LinkKept x r.2 := by
  intro r h
  unfold link.Link.trade at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok_inv h) | (split at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h; dsimp only))
  all_goals first
    | exact wait_kk (by assumption)
    | (rw [trade_loop0_kept _ _ _ _ _ _ _ (by assumption)]; exact wait_kk (by assumption))
    | (have e1 := trade_loop0_kept _ _ _ _ _ _ _ (by assumption)
       have k2 := loop2_kk h
       rw [e1] at k2
       exact (wait_kk (by assumption)).trans k2)

theorem send_kk (x : link.Link) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ r, x.exchange fs dt = .ok r → LinkKept x r.2 := by
  intro r h
  unfold link.Link.exchange at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok_inv h) | (split at h) | (dsimp only at h))
  all_goals (simp only [Result.ok.injEq] at h; subst h; dsimp only)
  all_goals exact trade_kk x fs dt _ (by assumption)

theorem uncurry_proj {α β γ : Type} (f : α → β → γ) (w : α × β) : Std.uncurry f w = f w.1 w.2 := by
  cases w; rfl

theorem carry_kk (x : link.Link) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ r, Moulin_majority_fullPrepRunning.carry x fs dt = .ok r → LinkKept x r.2 := by
  unfold Moulin_majority_fullPrepRunning.carry; exact send_kk x fs dt
theorem deal_kk (x : link.Link) (sz : dealt.Sizes) (more : alloc.vec.Vec wire.Field)
    (dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ r, prep.deal Moulin_majority_fullPrepRunning x sz more dt = .ok r → LinkKept x r.2 := by
  intro r h
  unfold prep.deal at h
  repeat' (first | (replace h := bind_ok_inv h; obtain ⟨_, _, h⟩ := h) | (split at h) |
    (simp only [uncurry_proj] at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h))
  all_goals (try dsimp only)
  all_goals exact carry_kk x _ _ _ (by assumption)

theorem show_beside_kk (x : link.Link) (prog : program.Program) (fs : alloc.vec.Vec wire.Field)
    (dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ r, reveal_beside Moulin_majority_fullPrepRunning x prog fs dt = .ok r → LinkKept x r.2.1 := by
  intro r h
  unfold reveal_beside at h
  repeat' (first | (replace h := bind_ok_inv h; obtain ⟨_, _, h⟩ := h) | (split at h) |
    (simp only [uncurry_proj] at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h))
  all_goals (try dsimp only)
  all_goals exact carry_kk x _ _ _ (by assumption)

theorem show_kk (x : link.Link) (prog : program.Program) :
    ∀ r, reveal Moulin_majority_fullPrepRunning x prog = .ok r → LinkKept x r.2.1 := by
  intro r h
  unfold reveal at h
  repeat' (first | (replace h := bind_ok_inv h; obtain ⟨_, _, h⟩ := h) | (split at h) |
    (simp only [uncurry_proj] at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h))
  all_goals (try dsimp only)
  all_goals exact show_beside_kk x prog _ _ _ (by assumption)

theorem show_chain {x y : link.Link} (hy : LinkKept x y) {prog : program.Program} {w}
    (h : reveal Moulin_majority_fullPrepRunning y prog = .ok w) : LinkKept x w.2.1 :=
  hy.trans (show_kk y prog w h)
theorem show_beside_chain {x y : link.Link} (hy : LinkKept x y) {prog : program.Program}
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {w}
    (h : reveal_beside Moulin_majority_fullPrepRunning y prog fs dt = .ok w) : LinkKept x w.2.1 :=
  hy.trans (show_beside_kk y prog fs dt w h)

theorem rounds_kk (x : link.Link) (prog : program.Program) (cmp : circuit.Comparisons) (left : Std.Usize) (fresh : Bool) :
    ∀ r, levels Moulin_majority_fullPrepRunning x prog cmp left fresh = .ok r → LinkKept x r.2.1 := by
  unfold levels levels_loop
  refine loop_ok _ (fun (a : link.Link × program.Program × circuit.Comparisons × Bool) => LinkKept x a.1)
    (fun (r : core.result.Result Unit End × link.Link × program.Program × circuit.Comparisons) => LinkKept x r.2.1) ?_ _
    (LinkKept.refl x)
  rintro ⟨y, p, cm, fr⟩ hy cf h
  dsimp only at hy
  unfold levels_loop.body at h
  repeat' (first | (replace h := bind_ok_inv h; obtain ⟨_, _, h⟩ := h) | (split at h) |
    (simp only [uncurry_proj] at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h))
  all_goals (try dsimp only)
  all_goals (repeat (first | exact hy | refine show_chain ?_ (by assumption)))
theorem rounds_chain {x y : link.Link} (hy : LinkKept x y) {prog : program.Program} {cmp : circuit.Comparisons}
    {left : Std.Usize} {fresh : Bool} {w}
    (h : levels Moulin_majority_fullPrepRunning y prog cmp left fresh = .ok w) : LinkKept x w.2.1 :=
  hy.trans (rounds_kk y prog cmp left fresh w h)

theorem run_on_kk (x : link.Link) (c : program.Program) (cls : params.Params) :
    ∀ r, key.run_on Moulin_majority_fullPrepRunning x c cls = .ok r → LinkKept x r.2.1 := by
  intro r h
  unfold key.run_on at h
  repeat' (first | (replace h := bind_ok_inv h; obtain ⟨_, _, h⟩ := h) | (split at h) |
    (simp only [uncurry_proj] at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h))
  all_goals (try dsimp only)
  all_goals (repeat (first | exact LinkKept.refl _ | refine show_chain ?_ (by assumption) |
    refine show_beside_chain ?_ (by assumption) | refine rounds_chain ?_ (by assumption)))

theorem send_chain {x y : link.Link} (hy : LinkKept x y) {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {w} (h : y.exchange fs dt = .ok w) : LinkKept x w.2 :=
  hy.trans (send_kk y fs dt w h)

theorem check_run_kk (x : link.Link) (prog : program.Program) (pts : dealt.Points) :
    ∀ r, engine.check.run x prog pts = .ok r → LinkKept x r.2 := by
  intro r h
  unfold engine.check.run at h
  repeat' (first | (replace h := bind_ok_inv h; obtain ⟨_, _, h⟩ := h) | (split at h) |
    (simp only [uncurry_proj] at h) | (dsimp only at h))
  all_goals (try (simp only [Result.ok.injEq] at h; subst h))
  all_goals (try dsimp only)
  all_goals (repeat (first | exact LinkKept.refl _ | refine send_chain ?_ (by assumption)))

theorem meets_code_and {T L β : Type} {X₀ : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {c : Result (T × L)} {p : Prg β} {l : Line} (h : Meets X₀ line kind c p l R) {P : T → L → Prop}
    (hc : ∀ t L', c = .ok (t, L') → P t L') : Meets X₀ line kind c p l fun t L' v => R t L' v ∧ P t L' := by
  unfold Meets at h ⊢
  intro hg
  have h := h hg
  rcases he : exec X₀ p.run l with ⟨(e | v) | _ | _, l'⟩ <;> rw [he] at h
  · exact h
  · obtain ⟨t, L', hc', hl, hR⟩ := h
    exact ⟨t, L', hc', hl, hR, hc t L' hc'⟩
  · exact h
  · trivial

end Refine.MoulinMajorityFull
