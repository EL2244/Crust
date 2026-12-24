import Graupel.Proof.Resharing.OutReal
import Graupel.Reshare.Last.Statement
open Common.Hop
/-! # The test of the last tags: the real game as players over the real stores -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Tab avg avg_pure laws right)
open Common.Hop (val raise)
open Common (Nothing Layer Game via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono avg_serve)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z Z' α β γ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
variable (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings

/-! ## The flat game -/
section
variable (ora : (z : Oracles) → Prog Z V z.Ans) (box : Box L kem.CT V τ) (first : Prog Z V (Issued L kem × τ))
def acting : (x : Act F) → (Players F × Dues L) × τ → Prog Z V (x.Reply × (Players F × Dues L) × τ)
  | .inl x, w => (fun r => (r.1, (r.2.1, noted F w.1.1.core w.1.2 x r.1), r.2.2)) <$> hosting F ora box x (w.1.1, w.2)
  | .inr (i, t), w => (w.1.2 i).elim (pure (none, w)) fun d =>
      (fun y => (if y.1 then some d.handle else none, w.1, y.2.2)) <$> (d.check t).serve (served F ora box i) (w.1.1.trace, w.2)
def staged (A : Caller F α) : Prog Z V (α × (Players F × Dues L) × τ) :=
  opening F C ora first >>= fun y => (A y.1).serve (acting F ora box) ((y.2.1, fun _ => none), y.2.2)
theorem staged_via (r : (z : Z) → Prog Z' V' (V z)) (A : Caller F α) : (staged F C ora box first A).via r =
    staged F C (fun z => (ora z).via r) (fun x t => (box x t).via r) (first.via r) A := by
  have one (x w) : (acting F ora box x w).via r = acting F (fun z => (ora z).via r) (fun x t => (box x t).via r) x w := by
    rcases x with x | ⟨i, t⟩
    · simp only [acting, Hop.via_map, hosting_via]
    · simp only [acting]
      cases w.1.2 i
      · rfl
      · simp only [Option.elim, Hop.via_map, Hop.via_serve, served_via]
  simp only [staged, Hop.via_bind, opening_via, Hop.via_serve, one]
end
section
variable (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans α)
theorem nest_eq (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit R β) (i) (x : Ask E L kem.CT)
    (u : Trace E L × B.σ) : served F near (fun x t => right (B.host x t)) i x u = Law.nest (serving F i) (B.inner Oracles.Ans) x u := by
  have key (x : KeyCall L kem.CT) : (call (Sum.inl (i, x)) : Over L kem.CT _).serve (B.inner Oracles.Ans) u.2 =
      right (B.host (i, x) u.2) := Proof.Text.bind_done _
  rcases x with z | (x | x) | x
  · rfl
  · rfl
  · rfl
  · rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
      (simp only [served, serving, Law.nest, Proof.Text.serve_map, map_twice]; erw [key]; rfl)
theorem chain (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit Nothing β) (A) (g) :
    fixed g (((testers F C fin).comp B).run A ()) = lazy (laws Oracles.dist B.ν)
      (staged F C cell (fun x t => boxed (B.host x t)) (boxed (B.first ())) A >>= fun r => ending F fin B (r.1, r.2.1.1, r.2.2))
      fun _ => none := by
  refine (fixed_aside ..).trans (congrArg (lazy _ · _) ?_)
  have first : ((testers F C fin).comp B).first () =
      (fun y => (y.1, (y.2.1, fun _ => none), y.2.2)) <$> opening F C near (right (B.first ())) := by
    rw [← chain_first F C fin B]
    show right _ >>= _ = _ <$> (right _ >>= _)
    refine Eq.trans (congrArg _ (funext fun k => ?_)) (_root_.map_bind ..).symm
    simp only [testers]
    erw [Proof.Text.serve_map, map_twice]
  have host : ((testers F C fin).comp B).host = acting F near fun x t => right (B.host x t) := by
    funext x w
    rcases x with x | ⟨i, t⟩
    · refine Eq.trans ?_ (congrArg (_ <$> ·) (chain_host F C fin B x (w.1.1, w.2)))
      show _ <$> Prog.serve _ (_ <$> _) _ = _ <$> _ <$> _
      erw [Proof.Text.serve_map, map_twice, map_twice]
      rfl
    · show _ <$> Prog.serve _ ((w.1.2 i).elim _ _) _ = (w.1.2 i).elim _ _
      cases w.1.2 i
      · rfl
      · simp only [Option.elim]
        rw [funext fun x => funext (nest_eq F B i x), Law.serve_serve]
        erw [Proof.Text.serve_map, map_twice, map_twice]
        rfl
  have last : ((testers F C fin).comp B).last = fun f w => (fin f w.1.1).via near >>= fun a => right (B.last a w.2) :=
    funext fun f => funext fun w => chain_last F C fin B f (w.1.1, w.2)
  have e : raise (staged F C near (fun x t => right (B.host x t)) (right (B.first ())) A >>= fun r =>
      (fin r.1 r.2.1.1).via near >>= fun a => right (B.last a r.2.2)) =
      staged F C cell (fun x t => boxed (B.host x t)) (boxed (B.first ())) A >>= fun r => ending F fin B (r.1, r.2.1.1, r.2.2) := by
    simp only [raise, Hop.via_bind, staged_via, via_twice]
    rfl
  rw [first, host, last, ← e, staged, then_assoc]
  erw [map_then]
  rfl
/-- The run over the real stores, up to the last step. -/
def played (A : Caller F γ) := staged F C cell (direct F C) (starting C 0) A
theorem real_law (fin' : α → Vault L kem.CT → β) (A) (g) : fixed g (((testers F C fin).comp (real F C fin')).run A ()) =
      lazy Bare.law (played F C A >>= fun r => (fin' · r.2.2.2) <$> (fin r.1 r.2.1.1).via cell) fun _ => none := by
  have host : (fun x t => boxed ((real F C fin').host x t)) = direct F C := funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (vault_via ..)))
  have first : boxed ((real F C fin').first ()) = starting C 0 := (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))
  have last : ending F fin (real F C fin') = fun r => (fin' · r.2.2.2) <$> (fin r.1 r.2.1).via cell := funext fun r =>
    congrArg (((fin r.1 r.2.1).via cell) >>= ·) (funext fun a => (boxed_eq _).trans (Hop.via_pure ..))
  rw [chain, host, first, last]
  rfl
end
theorem named_chance (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool) (n : ℕ) (A) :
    Game.chance ((testers F C fin).comp (named F C n sound)) A = (lazy Cells.law (staged F C cell (keeping F C n) (starting C 6) A >>=
      fun r => judged F fin (r.1, r.2.1.1, r.2.2)) (fun _ => none) true).toReal := by
  have host : (fun x t => boxed ((named F C n sound).host x t)) = keeping F C n := funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (congrArg
      (fun u => vault F C 6 (1 ≤ n) (means t.1 u) x t.2) (funext fun _ => funext fun _ => funext fun _ => hidden_via ..)))))
  have first : boxed ((named F C n sound).first ()) = starting C 6 :=
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))
  have last : ending F fin (named F C n sound) = judged F fin := funext fun r =>
    congrArg (((fin r.1 r.2.1).via cell) >>= ·) (funext fun a => (boxed_eq _).trans (Hop.via_pure ..))
  have law : laws Oracles.dist (named F C n sound).ν = Cells.law := rfl
  have same {p q : Prog (Oracles ⊕ Spot L kem.CT) (Cells L kem.CT) Bool} (h : p = q) :
      (lazy Cells.law p (fun _ => none) true).toReal = (lazy Cells.law q (fun _ => none) true).toReal := by rw [h]
  rw [Game.chance, odds, chain, host, first, last, law]
  exact same rfl

/-! ## A test changes no state -/
/-- The code tests tags and makes no other call. -/
def Tests : Steps E L kem.CT α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => (∃ ref y t, x = .key (.test ref y t)) ∧ ∀ a, Tests (k a)
theorem Tests.bind {p : Steps E L kem.CT α} {f : α → Steps E L kem.CT β} (h : Tests p) (h' : ∀ a, Tests (f a)) : Tests (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
theorem tests_check (d : Due L) (t) : Tests (d.check t : Steps E L kem.CT _) := by
  have all {n : ℕ} {f : Fin n → Steps E L kem.CT (Option Bool)} (h : ∀ i, Tests (f i)) : Tests (each n f) := by
    induction n with
    | zero => trivial
    | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
  refine (all fun k => ?_).bind fun _ => trivial
  split_ifs
  exacts [⟨⟨_, _, _, rfl⟩, fun _ => trivial⟩, trivial]
theorem Tests.still {σ : Type} {p : Steps E L kem.CT α} (h : Tests p) {a : (x : Ask E L kem.CT) → σ → Prog Z V (x.Ans × σ)}
    (ha : ∀ ref y t s, Leaves (·.2 = s) (a (.key (.test ref y t)) s)) (s) : Leaves (·.2 = s) (p.serve a s) := by
  induction p with
  | ret => rfl
  | draw => exact h.elim
  | ask x k ih =>
    obtain ⟨⟨ref, y, t, rfl⟩, h⟩ := h
    exact leaves_bind (ha ref y t s) (by rintro ⟨b, _⟩ rfl; exact ih b (h b))
theorem test_still (level strict) (m : Means L kem V) (s ref y t v) :
    Leaves (·.2 = v) (vault F C level strict m (s, .test ref y t) v) := by
  simp only [vault]; split_ifs; exacts [rfl, leaves_map _ fun _ => rfl]

/-! ## The hop -/
variable (A : Caller F (Forgery (types L kem.EK))) (G : (z : Oracles ⊕ Empty) → Bare z)
/-- The machines agree, and so do the records, which list honest machines alone. -/
def Same (c : Config (scheme F) × Dues L) (w : (Players F × Dues L) × Lasting L kem) : Prop :=
  Alike F C c.1 (w.1.1, w.2) ∧ c.2 = w.1.2 ∧ ∀ i ∈ C, c.2 i = none
theorem noted_cases (c u j r x y) : noted F c u (.step j r x) y = u ∨ ∃ l t n o rid view s v, x = .inr (.inr (.lists l)) ∧
    y = some (.inr (.stored t), n) ∧ (c j).runs r = .listed o rid view s v ∧
      noted F c u (.step j r x) y = update u j (some ⟨r, o, rid, F.hash (.inr (.handle view l))⟩) := by
  rcases x with _ | _ | (_ | _ | _ | _ | l) <;> try exact .inl rfl
  rcases y with _ | ⟨_ | (_ | _ | _ | _ | _ | _ | _ | t), n⟩ <;> try exact .inl rfl
  cases e : (c j).runs r <;> simp only [noted, e, true_or]
  exact .inr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
theorem act_le (x : Act F) (c w) (Φ Φ' : _ → ℝ≥0∞) (h : Same F C c w) (le : ∀ r c' w', Same F C c' w' → Φ (r, c') ≤ Φ' (r, w')) :
    avg (fixed (fun z => G (.inl z)) (reply F x c)) Φ ≤ avg (fixed G (acting F cell (direct F C) x w)) Φ' := by
  obtain ⟨alike, dues, bad⟩ := id h
  have cores : (fun i => (c.1.state i).1) = w.1.1.core := funext fun i => by
    by_cases m : i ∈ C
    · exact alike.2.2.2 i m
    · obtain ⟨g, e, -⟩ := alike.2.2.1 i m; rw [e]
  rcases x with x | ⟨i, t⟩
  · rw [reply, acting, fixed_map, fixed_map, avg_map, avg_map, cores, dues]
    have quiet : Leaves (fun r => ∀ i ∈ C, noted F w.1.1.core w.1.2 x r.1 i = none) (hosting F cell (direct F C) x (w.1.1, w.2)) := by
      rcases x with z | ⟨j, r, x⟩ | j | ⟨_, x⟩
      · exact leaves_map _ fun _ i m => dues ▸ bad i m
      · unfold hosting
        dsimp only
        split_ifs with ok
        · refine leaves_map _ fun _ i m => ?_
          rcases noted_cases F w.1.1.core w.1.2 j r x _ with e | ⟨_, _, _, _, _, _, _, _, -, -, -, e⟩ <;> rw [e]
          · exact dues ▸ bad i m
          · exact (update_of_ne (fun e : i = j => ok.1 ((alike.2.1.corrupt _).2 (e ▸ m))) ..).trans (dues ▸ bad i m)
        · intro i m
          rcases noted_cases F w.1.1.core w.1.2 j r x none with e | ⟨_, _, _, _, _, _, _, _, -, ⟨⟩, -⟩
          exact (congrFun e i).trans (dues ▸ bad i m)
      · exact fun i m => dues ▸ bad i m
      · exact x.elim
    refine (move_le F C G x c.1 _ _ (fun r => if ∀ i ∈ C, noted F w.1.1.core w.1.2 x r.1 i = none then
      Φ' (r.1, (r.2.1, noted F w.1.1.core w.1.2 x r.1), r.2.2) else ⊤) alike fun r c' w' u => ?_).trans
      (avg_le_avg fun y m => (if_pos (leaves_fixed G quiet y m)).le)
    split_ifs with v
    exacts [le _ _ _ ⟨u, rfl, v⟩, le_top]
  · simp only [reply, acting, ← dues]
    cases e : c.2 i with
    | none => exact (avg_pure ..).trans_le ((le _ _ _ h).trans_eq (avg_pure ..).symm)
    | some d =>
      have hi : i ∉ C := fun m => by rw [bad i m] at e; cases e
      obtain ⟨g, eg, m, dk⟩ := alike.2.2.1 i hi
      simp only [Option.elim]
      rw [fixed_map, fixed_map, avg_map, avg_map, eg]
      have still := leaves_fixed G ((tests_check d t).still (a := served F cell (direct F C) i)
        (fun ref y t s => leaves_then (leaves_then (test_still F C _ _ _ i ref y t s.2.2) (P' := fun z => z.2 = s.2)
          fun _ e => by rw [e]) fun _ e => by rw [e]; rfl) (w.1.1.trace, w.2))
      refine (code_le F C G hi _ w.2.1 w.2.2 _ (fun y => Φ' (if y.1 then some d.handle else none, w)) (fun a _ _ _ _ _ _ => le _ _ _ h) g w.1.1.trace m dk).trans
        (avg_le_avg fun y u => ?_)
      show _ ≤ Φ' (if y.1 then some d.handle else none, w.1, y.2.2)
      rw [still y u]
theorem forge_le : Last.forge F C A ≤ (lazy Bare.law (played F C A >>= fun r =>
    (verdict F .opened (fun _ => True) r.1 r.2.1.1).via cell) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Graupel.Out.law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← Common.lazy_map, ← Moment.tables.1 _ _ _ _ Bare Oracles.dist Bare.law Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _]
  refine lazy_of_fixed _ fun G => le_of_eq_of_le (congrArg (· true) (fixed_cell G _)) ?_
  simp only [Last.play, played, staged, opening, starting, scheme, then_map, map_then, then_assoc, pure_then]
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  erw [fixed_closed _ G]
  refine avg_le_avg fun k mk => ?_
  have empty := leaves_fixed G (leaves_via rings_empty _) k mk
  have deal := fixed_cell G ((dealt L).via fun z => call (Sum.inl z))
  rw [via_twice] at deal
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  erw [← deal]
  refine avg_le_avg fun d _ => ?_
  have given : (fun i => if i ∈ C then some (cores F k.1 d.1 d.2 i, k.2 i, k.1) else none) = (begun F C (issued C k) d).1.2 :=
    funext fun i => by simp only [begun, issued]; split_ifs <;> rfl
  erw [given]
  refine (fixed_run _ (reply F) (fun f c => (fun b => decide b) <$> goal F .opened f c.1) _ _).trans_le (le_of_le_of_eq ?_
    (fixed_run G (acting F cell (direct F C)) (fun f w => (verdict F .opened (fun _ => True) f w.1.1).via cell) _ _).symm)
  refine val_le_rel (Same F C) (fun f c w h => last_le F C .opened G f c.1 _ h.1) (act_le F C G) _ _ _
    ⟨⟨rfl, tidy_begun .., fun i _ => ?_, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  exact ⟨k.2 i, rfl, ⟨rfl, rfl, by rw [(empty i).2]; rfl, fun _ _ => by rw [(empty i).1]; rfl⟩, rfl⟩
theorem firm_rare : avg (fixed G (played F C A)) (fun r => fails (Firm F C (r.2.1.1, r.2.2) ∧ Once F (r.2.1.1, r.2.2))) ≤ (2 ^ 321)⁻¹ := by
  let Good (w : Players F × Lasting L kem) := Firm F C w ∧ Once F w
  have move (x : Move (scheme F)) (w) (good : Good w) : Rare (fixed G (hosting F cell (direct F C) x w)) (Good ·.2)
      (requests ·.2.1.log) (requests w.1.log) (2 ^ 32) (2 ^ 384)⁻¹ := by
    have same {β : Type} (p : Prog _ Bare β) : Rare (fixed G ((·, w) <$> p)) (Good ·.2) (requests ·.2.1.log) (requests w.1.log)
        (2 ^ 32) (2 ^ 384)⁻¹ := .inl (leaves_fixed G (leaves_map _ fun _ => ⟨good, le_rfl⟩))
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact same _
    · unfold hosting
      dsimp only
      split_ifs with ok
      swap; exact same (pure none)
      have all {P : _ → Prop} {f : _ → Option ((scheme F).Out × List (Note (types L kem.EK))) × Players F × Lasting L kem} {p : PMF _}
          (h : ∀ y : Moved E L kem.CT × Trace E L × Lasting L kem, y ∈ p.support → P (f y)) : ∀ a ∈ (p.map f).support, P a := fun a m => by
        obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h y my
      rw [fixed_map]
      exact ((firm_step G (direct_wrote F C G) w i r x good.1 ok).and (once_step G (direct_listing F C G) w i r x good.2)).imp all
        fun ⟨a, b⟩ => ⟨all a, (avg_map ..).trans_le b⟩
    · exact same (pure none)
    · exact x.elim
  rw [played, staged, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans ((avg_const ..).trans_le
    ((left_zero (K := 2 ^ 32) (μ := (2 ^ 384)⁻¹) (m := 2 ^ 63) (by norm_num)).trans_eq (pow_ratio (n := 321) rfl)))
  have good : Good y.2 := by
    rw [opening, fixed_bind] at m
    obtain ⟨k, mk, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [fixed_map] at m'
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
    obtain ⟨a, b, c⟩ := leaves_fixed G (P := fun y : _ × Lasting L kem => y.2.2.ends = [] ∧ y.2.2.coins = [] ∧ y.2.2.kept = [])
      (leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩) k mk
    exact ⟨⟨⟨tidy_begun .., titled_first _ _ _⟩, fun e m => by simp [a] at m, nofun, ∅, ⟨b ▸ List.nodup_nil, fun e m => by simp [b] at m⟩,
      Nat.zero_le _⟩, c ▸ List.nodup_nil, fun e m => by simp [c] at m⟩
  refine (avg_serve G (acting F cell (direct F C)) (fun r => fails (Good (r.2.1.1, r.2.2))) _ _).trans_le ((falls _
    (fun w : (Players F × Dues L) × Lasting L kem => Good (w.1.1, w.2))
    (requests ·.1.1.log) (2 ^ 32) (2 ^ 384)⁻¹ (fun x w good => ?_) _ _ good).trans (left_anti (Nat.zero_le _)))
  rcases x with x | ⟨i, t⟩
  · rw [acting, fixed_map]
    have all {P : _ → Prop} {f : _ → Move.Reply x × (Players F × Dues L) × Lasting L kem} {p : PMF _}
        (h : ∀ y : Move.Reply x × Players F × Lasting L kem, y ∈ p.support → P (f y)) : ∀ a ∈ (p.map f).support, P a := fun a m => by
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h y my
    exact (move x _ good).imp all fun ⟨a, b⟩ => ⟨all a, (avg_map ..).trans_le b⟩
  · refine .inl (leaves_fixed G ?_)
    simp only [acting]
    cases w.1.2 i with
    | none => exact ⟨good, le_rfl⟩
    | some d =>
      exact leaves_then ((tests_check d t).still (a := served F cell (direct F C) i)
        (fun ref y t s => leaves_then (leaves_then (test_still F C _ _ _ i ref y t s.2.2) (P' := fun z => z.2 = s.2)
          fun _ e => by rw [e]) fun _ e => by rw [e]; rfl) (w.1.1.trace, w.2)) fun _ e => by rw [e]; exact ⟨good, le_rfl⟩
theorem layered : Last.forge F C A ≤ collision F ((Last.toCollision F C).run A ()) + 1 / 2 ^ 321 +
    Game.chance (real F C fitting) (Last.caller F C A) := by
  have : ∀ z : Empty, Countable (Nothing z) := fun z => z.elim
  have top : ((2 ^ 321)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  unfold Last.toCollision Last.caller
  rw [← chance_comp, Game.chance, collision, odds, odds, fixed_map, real_law, real_law,
    ← Common.lazy_map, show (1 / 2 ^ 321 : ℝ) = ((2 ^ 321)⁻¹ : ℝ≥0∞).toReal by simp, add_right_comm, add_comm (ENNReal.toReal _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) top]
  refine (forge_le F C A).trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, top⟩) ?_)
  refine (lazy_le Bare.law _ _ _ 1 _ fun G => ?_).trans_eq (by rw [one_mul])
  rw [then_map, fixed_bind, fixed_bind, fixed_bind, bind_true, bind_true, bind_true, one_mul]
  refine le_trans ?_ (add_le_add le_rfl (firm_rare F C A G))
  rw [← Hyb.avg_add, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases firm : Firm F C (r.2.1.1, r.2.2) ∧ Once F (r.2.1.1, r.2.2)
  swap; exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg firm).symm)
  refine le_add_right ?_
  by_cases apart : Apart F r.2.1.1.trace
  · refine le_add_right (le_of_eq ?_)
    have same : verdict F .opened (fun _ => True) r.1 r.2.1.1 = verdict F .opened (Apart F) r.1 r.2.1.1 := by
      simp only [verdict, apart]; congr!
    have fits : r.2.2.2.Fits := firm.1.fits firm.2.1 apart
    simp only [same, fitting, fits, decide_true, Bool.and_true, id_map']
  · refine le_add_left ((PMF.coe_le_one ..).trans_eq (Eq.symm ?_))
    exact (congrArg (PMF.pure · true) (decide_eq_true (found_of F apart))).trans (PMF.pure_apply_self _)
end Graupel.Reshare.Out.Late
