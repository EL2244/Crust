import LargeRobust.Proof.True
import MoulinCores.Proof.Redraw

/-! # Coins, kits and fills, drawn when they are made or when they show -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal OneCell lawWith_late_start)
open MoulinTables (Name Item KeyTest)
open LargeTables (Profile Listing Long Kit statistic)
open LargeTables.Signer.Ruled (withHash look_mem)
open scoped ENNReal
variable {p : Profile} {W : Wires p} (Q : ℕ) (H : Bytes → Out) (key : Key)
attribute [local irreducible] statistic judge MoulinTables.pickAt

variable (W) in
abbrev Cell := Kit × W.F × p.Toss
variable (W) in
abbrev Pub := Used W × LargeTables.Vault p
def cells : PMF (Cell W) := Kit.law.bind fun K => (unif W.F).bind fun y => (unif p.Toss).map fun t => (K, y, t)
def blank : Cell W := (⟨0, 0, 0⟩, 0, default)
def Ask.junk : (x : Ask W) → x.Reply
  | .key | .verdict .. => none | .nonce _ | .kit _ | .coin _ => () | .commit .. | .plus .. | .number .. | .response .. => 0 | .complete _ | .toss _ => default
  | .bit .. | .onP .. | .onB .. => False
def Ask.cell : Ask W → Item
  | .kit κ | .number _ κ .. | .verdict _ κ .. | .bit _ κ .. => .kit κ | .coin n | .toss n => .coin n | .complete l => .coin l.coin | _ => .attempt 0
/-- The calls that read no cell. -/
def plain : (x : Ask W) → Pub W → PMF (x.Reply × Pub W)
  | .key, s => .pure (if KeyTest key.2 then some key.pub else none, s)
  | .nonce a, s => (LargeTables.Vault.answer key (.nonce a) s.2).map fun r => ((), { s.1 with made := insert (.attempt a) s.1.made }, r.2)
  | .commit a D y, s => (LargeTables.Vault.answer key (.commit a D y) s.2).map fun r => (r.1, { s.1 with committed := insert a s.1.committed, tries := s.1.tries + 1 }, s.2)
  | .plus t l i, s => (LargeTables.Signer.Ruled.look s.1.shifts (t, l, i)).map fun y => (y, { s.1 with shifts := update s.1.shifts (t, l, i) (some y) }, s.2)
  | .response a _, s => .pure ((s.1.verdicts a).join.getD 0, s)
  | .onP j _ κ _ G P, s => .pure (P.eval (W.pts.x j) = W.pts.fill W.slot G (((s.1.values κ).map (·.2.2.1)).getD 0) 0 j, s)
  | .onB j a _ _ G R, s => .pure (R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE G (if (s.1.verdicts a).join ≠ none then 1 else 0) 0 j, s)
  | x, s => .pure (x.junk, s)
def judged (s : Pub W) (K : Kit) (a : Name) (c : Chal) (D : Long) : Option (Vec 5 Fq) := (s.1.verdicts a).getD (judge key K (s.2.masks a) c D)
/-- One call on its cell. If own holds, what (D2) shows first and each fill are drawn afresh. -/
def onCell (own : Bool) : (x : Ask W) → Pub W → Cell W → PMF (x.Reply × Pub W × Cell W)
  | .kit κ, s, _ => cells.map fun c => ((), ({ s.1 with made := insert (.kit κ) s.1.made }, s.2), c)
  | .coin n, s, _ => cells.map fun c => ((), ({ s.1 with made := insert (.coin n) s.1.made }, s.2), c)
  | .complete l, s, c => let t := (s.1.coins l.coin).getD c.2.2; .pure (t, (s.1.completed l t, s.2), blank)
  | .toss n, s, c => ((s.1.coins n).elim (if own then unif p.Toss else .pure c.2.2) .pure).map fun t => (t, (s.1.tossed n t, s.2), blank)
  | .number a κ e d, s, c => (s.1.values κ).elim ((if own then unif W.F else .pure c.2.1).map fun y =>
      let y := if d || !own then withTrace y (statistic key.2 (s.2.nonces a) e + c.1.mask) else y
      (y, (s.1.valued a κ e y d, s.2), if d then (c.1, 0, default) else blank)) fun z => .pure (z.2.2.1, s, c)
  | .verdict a _ e D, s, c => .pure (judged key s c.1 a e D, (s.1.judged a (judged key s c.1 a e D), s.2), c)
  | .bit a _ e D, s, c => .pure (judged key s c.1 a e D ≠ none, (s.1.judged a (judged key s c.1 a e D), s.2), c)
  | x, s, c => (plain key x s).map fun r => (r.1, r.2, c)
def guardedCell (own : Bool) (x : Ask W) (s : Pub W) (c : Cell W) : PMF (x.Reply × Pub W × Cell W) :=
  if s.1.Allows Q H key.pub x then onCell key own x s c else .pure (x.junk, s, c)
def eager (own : Bool) (x : Ask W) (s : Pub W × (Item → Cell W)) : PMF (x.Reply × Pub W × (Item → Cell W)) :=
  (guardedCell Q H key own x s.1 (s.2 x.cell)).map fun r => (r.1, r.2.1, update s.2 x.cell r.2.2)
def lateOn : (x : Ask W) → Pub W × (Name → Kit) → PMF (x.Reply × Pub W × (Name → Kit))
  | .kit κ, (s, K) => .pure ((), ({ s.1 with made := insert (.kit κ) s.1.made }, s.2), K)
  | .coin n, (s, K) => .pure ((), ({ s.1 with made := insert (.coin n) s.1.made }, s.2), K)
  | .complete l, (s, K) => ((s.1.coins l.coin).elim (unif p.Toss) .pure).map fun t => (t, (s.1.completed l t, s.2), K)
  | .toss n, (s, K) => ((s.1.coins n).elim (unif p.Toss) .pure).map fun t => (t, (s.1.tossed n t, s.2), K)
  | .number a κ e d, (s, K) => (s.1.values κ).elim (if d then Kit.law.bind fun k => (unif W.F).map fun y =>
        let y := withTrace y (statistic key.2 (s.2.nonces a) e + k.mask); (y, (s.1.valued a κ e y d, s.2), update K κ k)
      else (unif W.F).map fun y => (y, (s.1.valued a κ e y d, s.2), K)) fun z => .pure (z.2.2.1, s, K)
  | .verdict a κ e D, (s, K) => .pure (judged key s (K κ) a e D, (s.1.judged a (judged key s (K κ) a e D), s.2), K)
  | .bit a κ e D, (s, K) => .pure (judged key s (K κ) a e D ≠ none, (s.1.judged a (judged key s (K κ) a e D), s.2), K)
  | x, (s, K) => (plain key x s).map fun r => (r.1, r.2, K)
def late (x : Ask W) (s : Pub W × (Name → Kit)) : PMF (x.Reply × Pub W × (Name → Kit)) :=
  if s.1.1.Allows Q H key.pub x then lateOn key x s else .pure (x.junk, s)
def post (s : Pub W × (Name → Kit)) : Item → PMF (Cell W)
  | .kit κ => (s.1.1.values κ).elim (if .kit κ ∈ s.1.1.made then cells else .pure blank) fun z => .pure (if z.2.2.2 then (s.2 κ, 0, default) else blank)
  | .coin n => if .coin n ∈ s.1.1.made ∧ s.1.1.coins n = none then cells else .pure blank
  | .attempt _ => .pure blank

variable {Q H key}
/-- A uniform element, put right to a uniform trace, is uniform. -/
theorem mean_value (one : W.tr W.one = 1) (T : Long) (φ : W.F → ℝ≥0∞) : mean (cells (W := W)) (fun c => φ (withTrace c.2.1 (T + c.1.mask))) = mean (unif W.F) φ := by
  have e : mean (unif Long) (fun D => mean (unif W.F) fun y => φ (withTrace y D)) = mean (unif W.F) φ := by
    have back (y : W.F) (D e : Long) : W.tr (y - (D - e).val • W.one) = W.tr y - D + e := by
      rw [map_sub, map_nsmul, one, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; ring
    let e : W.F × Long ≃ W.F × Long := ⟨fun z => (withTrace z.1 z.2, W.tr z.1), fun z => (z.1 - (W.tr z.1 - z.2).val • W.one, W.tr z.1),
      fun z => by simp only [tr_withTrace one]; simp [withTrace], fun z => by simp only [withTrace, back]; simp⟩
    have := mean_unif_equiv e fun z => φ z.1
    rw [mean_unif_prod, mean_unif_prod] at this
    rw [mean_comm]; simp only [mean_const] at this; exact this
  have k (ψ : Long → ℝ≥0∞) : mean Kit.law (fun K => ψ (T + K.mask)) = mean (unif Long) ψ := by
    have one (b c : Long) : mean (unif Long) (fun o => ψ (T + (o - b - c))) = mean (unif Long) ψ :=
      mean_unif_equiv ((Equiv.subRight b).trans ((Equiv.subRight c).trans (Equiv.addLeft T))) ψ
    simp only [Kit.law, mean_bind', mean_pure', Kit.mask]
    rw [mean_comm]
    refine (mean_congr _ fun U _ => ?_).trans (mean_const ..)
    rw [mean_comm]
    exact (mean_congr _ fun E _ => one _ _).trans (mean_const ..)
  rw [← e, ← k]
  simp only [cells, mean_bind, mean_map, mean_const]
theorem plain_gives {x : Ask W} {s} (hx : x.cell = .attempt 0) : ∀ r ∈ (plain key x s).support, s.1.Gives key.pub x r.1 r.2.1 := by
  intro r hr
  cases x <;> simp only [plain, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr <;> first | cases hx | skip
  case key => subst hr; exact ⟨by dsimp only; split_ifs <;> simp, rfl⟩
  case nonce | commit => obtain ⟨_, -, rfl⟩ := hr; rfl
  case plus => obtain ⟨_, a, rfl⟩ := hr; exact ⟨look_mem a, rfl⟩
  case response => subst hr; rfl
  case onP | onB => subst hr; exact ⟨fun z e => by simp only [show _ = some z from e]; rfl, rfl⟩
theorem elim_mem {X : Type} {o : Option X} {l : PMF X} {t} (h : t ∈ (o.elim l .pure).support) : ∀ t' ∈ o, t = t' := by
  rintro _ ⟨⟩; exact (PMF.mem_support_pure_iff ..).1 h
theorem judged_old' {s : Pub W} {K a c D} : ∀ z ∈ s.1.verdicts a, judged key s K a c D = z := fun z e => by rw [judged, show _ = some z from e]; rfl
theorem valued_same {u : Used W} {a κ c y d z} (e : u.values κ = some z) : u.valued a κ c y d = u := by rw [Used.valued, e, Option.getD_some, ← e, update_eq_self]
theorem late_gives {x : Ask W} {s} : ∀ r ∈ (lateOn key x s).support, s.1.1.Gives key.pub x r.1 r.2.1.1 := by
  obtain ⟨s, K⟩ := s
  intro r hr
  cases x <;> simp only [lateOn, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
  case kit | coin => subst hr; rfl
  case complete | toss => obtain ⟨t, a, rfl⟩ := hr; exact ⟨elim_mem a, rfl⟩
  case verdict => subst hr; exact ⟨judged_old', rfl⟩
  case bit => subst hr; exact ⟨_, judged_old', .rfl, rfl⟩
  case number a κ e d =>
    rcases w : s.1.values κ with _ | z <;> simp only [w, Option.elim] at hr
    · split_ifs at hr <;> simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
      · obtain ⟨_, -, _, -, rfl⟩ := hr; exact ⟨by simp [w], rfl⟩
      · obtain ⟨_, -, rfl⟩ := hr; exact ⟨by simp [w], rfl⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun _ e => by cases w.symm.trans e; rfl, (valued_same w).symm⟩
  all_goals obtain ⟨y, a, rfl⟩ := hr; exact plain_gives rfl y a
theorem late_tidy (x : Bytes ⊕ Ask W) (s) (t : s.1.1.Tidy (H := H) (k := key.pub)) : ∀ r ∈ (withHash H (late Q H key) x s).support, r.2.1.1.Tidy (H := H) (k := key.pub) := by
  intro r hr
  rcases x with x | x
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact t
  · rw [withHash, late] at hr; split_ifs at hr with a
    exacts [t.next a (late_gives r hr), by cases (PMF.mem_support_pure_iff ..).1 hr; exact t]
theorem post_congr {s s' : Pub W × (Name → Kit)} {b : Item} (made : ∀ n, b = .coin n ∨ b = .kit n → (b ∈ s'.1.1.made ↔ b ∈ s.1.1.made))
    (coins : ∀ n, b = .coin n → s'.1.1.coins n = s.1.1.coins n) (values : ∀ n, b = .kit n → s'.1.1.values n = s.1.1.values n ∧ s'.2 n = s.2 n) : post s' b = post s b := by
  cases b with
  | attempt => rfl
  | kit κ => simp only [post, made κ (.inr rfl), values κ rfl]
  | coin n => simp only [post, made n (.inl rfl), coins n rfl]
theorem one_cell (one : W.tr W.one = 1) (own : Bool) (x : Bytes ⊕ Ask W) (s : Pub W × (Name → Kit)) (t : s.1.1.Tidy (H := H) (k := key.pub)) :
    ∃ a f, OneCell (withHash H (late Q H key)) (withHash H (eager Q H key own)) Prod.fst post x s a f := by
  rcases x with x | x
  · exact ⟨.attempt 0, _, .idle _ (fun m => by rw [withHash, withHash, PMF.pure_map]) fun r hr b => by rw [(PMF.mem_support_pure_iff ..).1 hr]⟩
  by_cases al : s.1.1.Allows Q H key.pub x
  swap
  · exact ⟨x.cell, _, .idle _ (fun m => by simp only [withHash, eager, guardedCell, late, if_neg al, PMF.pure_map, update_eq_self]) fun r hr b => by
      rw [withHash, late, if_neg al] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]⟩
  obtain ⟨s, K⟩ := s
  by_cases hx : x.cell = .attempt 0
  · have e₁ : lateOn key x (s, K) = (plain key x s).map fun r => (r.1, r.2, K) := by cases x <;> first | rfl | cases hx
    have e₂ (c) : onCell key own x s c = (plain key x s).map fun r => (r.1, r.2, c) := by cases x <;> first | rfl | cases hx
    refine ⟨x.cell, _, .idle _ (fun m => by simp only [withHash, eager, guardedCell, late, if_pos al, e₁, e₂, PMF.map_comp, comp_def, update_eq_self]) fun r hr b => ?_⟩
    rw [withHash, late, if_pos al, e₁] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have g := plain_gives hx y hy
    cases x <;> first | (exfalso; cases hx; done) | skip
    case nonce => exact post_congr (by rintro n (rfl | rfl) <;> rw [g] <;> simp) (fun _ _ => by rw [g]) fun _ _ => ⟨by rw [g], rfl⟩
    case commit | response => exact post_congr (fun _ _ => by rw [g]) (fun _ _ => by rw [g]) fun _ _ => ⟨by rw [g], rfl⟩
    all_goals exact post_congr (fun _ _ => by rw [g.2]) (fun _ _ => by rw [g.2]) fun _ _ => ⟨by rw [g.2], rfl⟩
  refine ⟨x.cell, guardedCell Q H key own x s, fun m => rfl, ?_, fun r hr b hb => ?_⟩
  · rw [withHash, late, if_pos al, show guardedCell Q H key own x s = onCell key own x s from funext fun _ => if_pos al]
    refine ext_mean fun φ => ?_
    cases x <;> first | exact (hx rfl).elim | skip
    case kit κ =>
      have : s.1.values κ = none := by_contra fun z => let ⟨z, e⟩ := Option.ne_none_iff_exists'.1 z; al (t.values κ z e).2
      simp [onCell, lateOn, post, Ask.cell, mean_bind, mean_map, this]
    case coin n =>
      have : s.1.coins n = none := by_contra fun z => al (t.coins n z).1
      simp [onCell, lateOn, post, Ask.cell, mean_bind, mean_map, this]
    case complete l =>
      have m : .coin l.coin ∈ s.1.made := al.2.2.1 _ (coin_mem l)
      rcases e : s.1.coins l.coin with _ | y <;> simp [onCell, lateOn, post, Ask.cell, mean_bind, mean_map, e, m, cells, Used.completed]
    case toss n =>
      have m : .coin n ∈ s.1.made := al
      rcases e : s.1.coins n with _ | y <;> cases own <;> simp [onCell, lateOn, post, Ask.cell, mean_bind, mean_map, e, m, cells, Used.tossed]
    case number a κ c d =>
      have m : .kit κ ∈ s.1.made := al.2.1
      rcases e : s.1.values κ with _ | y
      swap; · simp [onCell, lateOn, post, Ask.cell, mean_bind, mean_map, e]
      have v (y K') : post ((s.1.valued a κ c y d, s.2), K') (.kit κ) = .pure (if d then (K' κ, 0, default) else blank) := by simp [post, Used.valued, e]
      simp only [onCell, lateOn, Ask.cell, mean_bind, e, Option.elim, show post (s, K) (.kit κ) = cells by simp [post, e, m]]
      cases d <;> cases own <;> simp only [mean_bind, mean_map, v, mean_pure, mean_const, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.or_true,
        Bool.not_true, Bool.or_false, Bool.true_or, update_self]
      · exact mean_value one _ fun y => φ (y, (s.1.valued a κ c y false, s.2), blank)
      all_goals simp only [cells, mean_bind, mean_map, mean_const]
    case verdict a κ c D | bit a κ c D =>
      obtain ⟨_, _, _, _, -, -, e, -⟩ := al
      simp [onCell, lateOn, post, Ask.cell, mean_bind, mean_map, show s.1.values κ = _ from e, Used.judged]
  · rw [withHash, late, if_pos al] at hr
    have ne {n m : Name} {f : Name → Item} (e : b = f n) (z : x.cell = f m) : n ≠ m := by rintro rfl; exact hb (e.trans z.symm)
    cases x <;> first | exact (hx rfl).elim | skip
    all_goals simp only [lateOn, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
    case kit | coin => subst hr; exact post_congr (fun _ _ => or_iff_right hb) (fun _ _ => rfl) fun _ _ => ⟨rfl, rfl⟩
    case complete | toss => obtain ⟨_, -, rfl⟩ := hr; exact post_congr (fun _ _ => .rfl) (fun _ e => update_of_ne (ne e rfl) ..) fun _ _ => ⟨rfl, rfl⟩
    case verdict | bit => subst hr; exact post_congr (fun _ _ => .rfl) (fun _ _ => rfl) fun _ _ => ⟨rfl, rfl⟩
    case number a κ c d =>
      rcases w : s.1.values κ with _ | z <;> simp only [w, Option.elim] at hr
      · split_ifs at hr <;> simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
        · obtain ⟨_, -, _, -, rfl⟩ := hr
          exact post_congr (fun _ _ => .rfl) (fun _ _ => rfl) fun _ e => ⟨update_of_ne (ne e rfl) .., update_of_ne (ne e rfl) ..⟩
        · obtain ⟨_, -, rfl⟩ := hr; exact post_congr (fun _ _ => .rfl) (fun _ _ => rfl) fun _ e => ⟨update_of_ne (ne e rfl) .., rfl⟩
      · cases (PMF.mem_support_pure_iff ..).1 hr; rfl
/-- **Both early forms have one law.** -/
theorem eager_eq (one : W.tr W.one = 1) {α : Type} (c : Code W α) (φ : α → ℝ≥0∞) :
    mean (lawWith (withHash H (eager Q H key false)) c (({}, {}), fun _ => blank)) (φ ·.1) = mean (lawWith (withHash H (eager Q H key true)) c (({}, {}), fun _ => blank)) (φ ·.1) := by
  have e (own) := congrArg (mean · φ) (lawWith_late_start (fun s : Pub W × (Name → Kit) => s.1.1.Tidy (H := H) (k := key.pub)) late_tidy (one_cell (Q := Q) one own) c (({}, {}), fun _ => ⟨0, 0, 0⟩)
    (fun _ => blank) .first fun a => by cases a <;> simp [post])
  simp only [mean_map] at e
  exact (e false).trans (e true).symm

end LargeRobust
