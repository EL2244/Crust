import RobustTables.Proof.Ahead.Fixed
import RobustTables.Proof.Ahead.Diag

/-! # The two hosts agree until a guess is true

The values of the tables at true points move to cells of their own. After this change the two hosts differ only on a call that holds a key or salt that is shut. -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Wire.Locks (Both)
open MoulinCores (coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal
namespace Swap

section General
variable {Q Q' Q'' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem via_via (e : (x : Q) → Prog Q' R' (R x)) (e' : (x : Q') → Prog Q'' R'' (R' x)) (q : Prog Q R α) :
    (q.via e).via e' = q.via fun x => (e x).via e' := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact (via_bind' e' (e x) _).trans (congrArg ((e x).via e').bind (funext ih))
/-- Two hosts that give one answer until the second reaches a bad state. -/
theorem until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Bad : τ → Prop}
    (step : ∀ x s t, Both (fun r r' => Bad r'.2 ∨ r.1 = r'.1) (h x s) (h' x t)) (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (D : Prog Q R α) (s : σ) (t : τ) : Both (fun r r' => Bad r'.2 ∨ r.1 = r'.1) (lawWith h D s) (lawWith h' D t) := by
  induction D generalizing s t with
  | ret a => exact Both.pure (.inr rfl)
  | draw l k ih => exact ⟨coupled_binds l fun b _ => (ih b s t).1, coupled_binds l fun b _ => (ih b s t).2⟩
  | ask x k ih =>
    refine (step x s t).seq fun r r' e => ?_
    rcases e with e | e
    · exact Both.of_forall _ fun y hy _ => .inl (lawWith_inv (Inv := Bad) stays _ e y hy)
    · rw [← e]; exact ih _ _ _
theorem reads_each {A : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Reads A (f i)) : Reads A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem reads_every {O : Type} [Fintype O] {A : Q → Prop} {f : O → Prog Q R α} (h : ∀ o, Reads A (f o)) : Reads A (every f) :=
  (reads_each fun _ => h _).map _
theorem walk_via {K I : Type} {Y : K → Type} {P : K → Prop} {g : (c : K × I) → Y c.1} {J : Set (Twin K I) → Prop}
    {e : (x : Q) → Prog (Twin K I) (fun w => Y w.1) (R x)} (h : ∀ x S, J S → Walk P g (e x) S fun _ S => J S) (q : Prog Q R α) {S} (i : J S) :
    Walk P g (q.via e) S fun _ S => J S := by
  induction q generalizing S with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b i
  | ask x k ih => exact Walk.bind (q := e x) ((h x S i).mono fun r S i => ih r i)
end General

variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair) (C : Finset p.Party) (g : Values X)

/-! ## True points move to their cells -/
abbrev Pairs (X : Firm p) := Prog (Twin (Kind X) (Spot X)) fun w => w.1.Val
/-- The table on the left, and the cell of the point on the right. -/
def moved (z : X.Early) : Pairs X z.Val := cast z <$> twin (Y := Kind.Val) (kindOf z) (some (.table z)) (some (homeOf z))
def pairs : (x : Op X) → Pairs X x.Val
  | .ask z => (place z).elim (diag (table z)) fun γ => diag (secret γ.1) >>= fun v => if v = γ.2 then moved z else diag (table z)
  | .noise j a c => diag (secret (.key a (.inl j))) >>= fun η => moved (.noise a j η c)
  | .pad a e => diag (secret (.key a (.inr e))) >>= fun k => moved (.pad a e k)
  | .leaf j a m => diag (secret (.salt j a)) >>= fun s => moved (.leaf a j s m)
  | x => diag (onTables ν C x)
/-- The call holds the true key or salt. -/
def Hits (z : X.Early) : Prop := ∃ γ ∈ place z, secretAt g γ.1 = γ.2
/-- Cells that both sides read alike. -/
def Plain (c : Cell X) : Prop := match c.2 with | .table z => ¬ Hits g z | .noise .. | .pad .. | .leaf .. => False | _ => True
def Allowed (w : Twin (Kind X) (Spot X)) : Prop :=
  (∃ c, Plain g c ∧ w = (c.1, some c.2, some c.2)) ∨ ∃ z, Hits g z ∧ w = (kindOf z, some (.table z), some (homeOf z))
def Pinned : Kind X → Prop | .key | .salt => True | _ => False
variable {g}
theorem home_ne {c : Cell X} {z} (a : Plain g c) (b : Hits g z) : c.2 ≠ .table z ∧ c.2 ≠ homeOf z := by
  obtain ⟨k, i⟩ := c
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> dsimp only at e <;> subst e
  · exact a b
  · obtain ⟨γ, m, -⟩ := b
    cases z <;> first | exact a | cases m
theorem home_inj {z z' : X.Early} (b : Hits g z) (b' : Hits g z') (k : kindOf z' = kindOf z) (e : homeOf z = homeOf z') : z = z' := by
  obtain ⟨γ, m, t⟩ := b; obtain ⟨γ', m', t'⟩ := b'
  cases z <;> cases z' <;> cases m <;> cases m' <;> cases e <;> cases k <;> cases t.symm.trans t' <;> rfl
theorem fits {S : Set (Twin (Kind X) (Spot X))} (h : ∀ w ∈ S, Allowed g w) {w} (a : Allowed g w) : Fits S w ∧ ∀ w' ∈ insert w S, Allowed g w' := by
  refine ⟨fun w' m k => ?_, fun w' m => m.elim (· ▸ a) (h w')⟩
  rcases a with ⟨c, a, rfl⟩ | ⟨z, a, rfl⟩ <;> rcases h w' m with ⟨c', b, rfl⟩ | ⟨z', b, rfl⟩
  · rfl
  · simp [(home_ne a b).1, (home_ne a b).2]
  · simp [(home_ne b a).1.symm, (home_ne b a).2.symm]
  · refine ⟨fun e => ⟨?_, nofun⟩, fun e => ⟨?_, nofun⟩⟩
    · rw [Spot.table.inj (Option.some.inj e.1)]
    · rw [home_inj a b k (Option.some.inj e.1)]
theorem walk_plain {α : Type} {q : Code X α} (h : Reads (Plain g) q) {S} (i : ∀ w ∈ S, Allowed g w) :
    Walk Pinned g (diag q) S fun _ S => ∀ w ∈ S, Allowed g w :=
  Walk.diag (J := fun S => ∀ w ∈ S, Allowed g w) (fun c _ a i => fits i (.inl ⟨c, a, rfl⟩)) h i
theorem walk_secret {α : Type} (c : Secret p) {f : (c.kind X).Val → Pairs X α} {S Post} (i : ∀ w ∈ S, Allowed g w)
    (h : ∀ S, (∀ w ∈ S, Allowed g w) → Walk Pinned g (f (secretAt g c)) S Post) : Walk Pinned g (diag (secret c) >>= f) S Post := by
  have := fits i (.inl ⟨(c.kind X, c.spot X), by cases c <;> trivial, rfl⟩)
  exact ⟨this.1, fun _ => ⟨_, rfl, h _ this.2⟩, fun n => (n (by cases c <;> trivial)).elim⟩
theorem walk_moved {z : X.Early} (b : Hits g z) {S} (i : ∀ w ∈ S, Allowed g w) : Walk Pinned g (moved z) S fun _ S => ∀ w ∈ S, Allowed g w := by
  have := fits i (.inr ⟨z, b, rfl⟩)
  exact ⟨this.1, fun n => by cases z <;> exact n.elim, fun _ _ => this.2⟩
theorem walk_pairs (x : Op X) (S) (i : ∀ w ∈ S, Allowed g w) : Walk Pinned g (pairs ν C x) S fun _ S => ∀ w ∈ S, Allowed g w := by
  cases x with
  | ask z =>
    simp only [pairs]
    rcases e : place z with _ | γ
    · exact walk_plain (q := table z) ⟨fun ⟨_, m, _⟩ => (by rw [e] at m; cases m), fun _ => trivial⟩ i
    · refine walk_secret γ.1 i fun S i => ?_
      split_ifs with t
      · exact walk_moved ⟨γ, e, t⟩ i
      · exact walk_plain (q := table z) ⟨fun ⟨_, m, u⟩ => (by rw [e] at m; cases m; exact t u), fun _ => trivial⟩ i
  | noise j a c => exact walk_secret _ i fun S i => walk_moved ⟨_, rfl, rfl⟩ i
  | pad a e => exact walk_secret _ i fun S i => walk_moved ⟨_, rfl, rfl⟩ i
  | leaf j a m => exact walk_secret _ i fun S i => walk_moved ⟨_, rfl, rfl⟩ i
  | base z => exact walk_plain (q := cell (.base z) .unit) ⟨trivial, fun _ => trivial⟩ i
  | salt j a => exact walk_plain (q := cell .salt (.salt j a)) ⟨trivial, fun _ => trivial⟩ i
  | wire a e => exact walk_plain (q := cell .pad (.wire a e)) ⟨trivial, fun _ => trivial⟩ i
  | draw j a c => exact walk_plain (q := sample _) (fun _ => trivial) i
  | fresh j a m => exact walk_plain (q := sample _) (fun _ => trivial) i
  | keys a => exact walk_plain (q := allKeys a) (reads_every fun _ => ⟨trivial, fun _ => trivial⟩) i
  | known a =>
    refine walk_plain (q := knownKeys C a) (reads_every fun o => ?_) i
    split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]

/-! ## The two readings -/
variable (g)
theorem left_moved (z : X.Early) : left (Kind.law ν) (moved z) = table z := rfl
theorem right_moved (z : X.Early) : right (Kind.law ν) (moved z) = home z := rfl
theorem fixed_left (x : Op X) : fixed g (left (Kind.law ν) (pairs ν C x)) = fixed g (onTables ν C x) := by
  cases x with
  | ask z =>
    simp only [pairs, onTables]
    rcases place z with _ | γ
    · exact congrArg _ (left_diag _ _)
    · simp only [Option.elim]
      rw [left_seq, left_diag, fixed_seq, fixed_secret, PMF.pure_bind]
      split_ifs
      · rw [left_moved]
      · rw [left_diag]
  | noise j a c | pad a e | leaf j a m => rfl
  | _ => exact congrArg _ (left_diag _ _)
/-- The host that reads cells at all true points. -/
def patched (x : Op X) : Code X x.Val := right (Kind.law ν) (pairs ν C x)
theorem patched_ask (z : X.Early) : fixed g (patched ν C (.ask z)) =
    .pure ((place z).elim (tableAt g z) fun γ => if secretAt g γ.1 = γ.2 then homeAt g z else tableAt g z) := by
  simp only [patched, pairs]
  rcases place z with _ | γ
  · exact congrArg _ (right_diag _ _)
  · simp only [Option.elim]
    rw [right_seq, right_diag, fixed_seq, fixed_secret, PMF.pure_bind]
    split_ifs
    · rw [right_moved, fixed_home]
    · rw [right_diag, fixed_table]
/-- Other operations give the same values, and keep the log. -/
theorem cellsOn_other (x : Op X) (S : Side X) (n : ∀ z, x ≠ .ask z) :
    ∃ S' : Side X, S'.log = S.log ∧ cellsOn ν C g false false x S = (fixed g (patched ν C x)).map (·, S') := by
  have d (y : Op X) (e : pairs ν C y = diag (onTables ν C y)) : patched ν C y = onTables ν C y := by rw [patched, e, right_diag]
  cases x with
  | ask z => exact (n z rfl).elim
  | noise j a c => exact ⟨S, rfl, fixed_map g (·, S) (cell (.noise c) (.noise j a))⟩
  | pad a e => exact ⟨S, rfl, fixed_map g (·, S) (cell .pad (.pad a e))⟩
  | leaf j a m => exact ⟨S, rfl, fixed_map g (·, S) (cell .dig (.leaf j a m))⟩
  | keys a => rw [d _ rfl]; exact ⟨{ S with opened := insert a S.opened }, rfl, fixed_map g _ _⟩
  | salt j a => rw [d _ rfl]; exact ⟨{ S with sent := insert (j, a) S.sent }, rfl, fixed_map g _ _⟩
  | base z | known a | draw j a c | wire a e | fresh j a m => rw [d _ rfl]; exact ⟨S, rfl, fixed_map g _ _⟩
theorem step (x : Op X) (u : Unit) (S : Side X) : Both (fun r r' => Bad g r'.2 ∨ r.1 = r'.1)
    ((fun x (_ : Unit) => (fixed g (patched ν C x)).map (·, ())) x u) (cellsOn ν C g false false x S) := by
  by_cases n : ∀ z, x ≠ .ask z
  · obtain ⟨S', -, e⟩ := cellsOn_other ν C g x S n
    rw [e]; exact Both.maps _ fun _ => .inr rfl
  obtain ⟨z, rfl⟩ : ∃ z, x = .ask z := by simpa using n
  dsimp only
  rw [patched_ask, cellsOn_ask, PMF.pure_map, askAt]
  refine Both.pure ?_
  rcases place z with _ | γ
  · exact .inr rfl
  · simp only [Option.elim]
    split_ifs with a b
    · exact .inl ⟨γ, List.mem_cons_self, b⟩
    all_goals exact .inr rfl
theorem stays (x : Op X) (S : Side X) (b : Bad g S) : ∀ r ∈ (cellsOn ν C g false false x S).support, Bad g r.2 := fun r hr => by
  obtain ⟨γ, m, t⟩ := b
  refine ⟨γ, ?_, t⟩
  by_cases n : ∀ z, x ≠ .ask z
  · obtain ⟨S', l, e⟩ := cellsOn_other ν C g x S n
    rw [e] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact l ▸ m
  obtain ⟨z, rfl⟩ : ∃ z, x = .ask z := by simpa using n
  rw [cellsOn_ask] at hr
  cases (PMF.mem_support_pure_iff _ _).1 hr
  rw [askAt]
  rcases place z with _ | δ
  · exact m
  · simp only [Option.elim]
    split_ifs
    · exact List.mem_cons_of_mem _ m
    all_goals exact m
omit g in
theorem win_eq (r : Rematch) (D : Ops X Prop) : win ν C D = mean (drawn ν (D.via (patched ν C))) ind := by
  have e := r _ _ _ Kind.Val (Kind.law ν) Pinned (D.via (pairs ν C)) fun g =>
    (walk_via (J := fun S => ∀ w ∈ S, Allowed g w) (walk_pairs ν C) D (S := ∅) nofun).mono fun _ _ _ => trivial
  have l (g : Values X) : fixed g (left (Kind.law ν) (D.via (pairs ν C))) = fixed g (D.via (onTables ν C)) := by
    rw [left, via_via, fixed_via, fixed_via]
    exact congrArg (fun k => (lawWith k D ()).map Prod.fst) (funext₂ fun x _ => congrArg (PMF.map _) (fixed_left ν C g x))
  have e' : right (Kind.law ν) (D.via (pairs ν C)) = D.via (patched ν C) := via_via _ _ D
  rw [← e', drawn, ← e]
  exact le_antisymm (drawn_le ν _ _ _ _ fun g => (congrArg (mean · ind) (l g)).ge) (drawn_le ν _ _ _ _ fun g => (congrArg (mean · ind) (l g)).le)
end Swap

open Swap in
theorem swap_of (r : Rematch) : Swap := fun p X ν C D => by
  have c (g : Values X) := until_bad (step ν C g) (stays ν C g) D () {}
  rw [win_eq ν C r, good, lose, ← mean_add]
  refine ⟨drawn_le ν _ _ _ _ fun g => ?_, drawn_le ν _ _ _ _ fun g => ?_⟩ <;> rw [fixed_second, fixed_via, mean_map, mean_map]
  · refine ((c g).1 _ _ (fun _ => ind_le_one _) fun y y' e => ?_).trans_eq (by rw [one_mul, add_zero])
    by_cases b : Bad g y'.2
    · exact (ind_le_one _).trans ((ind_pos b).ge.trans le_add_self)
    · simp only [e.resolve_left b, b, not_false_iff, and_true]; exact le_self_add
  · refine ((c g).2 _ _ (fun _ => ind_le_one _) fun y' y e => ?_).trans_eq (by rw [one_mul, add_zero])
    by_cases b : Bad g y'.2
    · exact (ind_neg fun n : y'.1 ∧ ¬ Bad g y'.2 => n.2 b).le.trans zero_le
    · simp only [e.resolve_left b, b, not_false_iff, and_true]; exact le_rfl

end RobustTables.Ahead
