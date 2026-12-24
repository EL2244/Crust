import MoulinMajority.Sealed.Adaptive.Moves.Proof.Eval
import Common.Hops.Proof.Logged
import Common.Hops.Proof.ToolsHold
/-! # Run keys under two identifiers do not collide

Each run key in the log of the service is the value of a uniform cell that names its identifier. A name in a key run is read at the first fall of an end alone,
so the call that notes it pays for these reads. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Clean

abbrev Place (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
/-- The cells that hold run keys. -/
def watched : Place G → Bool
  | .inl (.inl (.key ..)) | .inl (.inl (.base (.keyed _ (.run ..)))) | .inl (.inr (.run ..)) => true | _ => false
def valueAt : (z : Place G) → Below G z → Dig
  | .inl (.inl (.key ..)), y => y | .inl (.inl (.base (.keyed _ (.run ..)))), y => y | .inl (.inr (.run ..)), y => y | _, _ => 0
def ridOf : Place G → Dig
  | .inl (.inl (.key rid _)) | .inl (.inl (.base (.keyed _ (.run rid _)))) | .inl (.inr (.run _ rid ..)) => rid | _ => 0
/-- The log L holds the run key a.2 under the identifier a.1. -/
def Has (L : Hop.Seen (Below G)) (a : Dig × Dig) : Prop := ∃ b ∈ L, ridOf b.1 = a.1 ∧ valueAt b.1 b.2 = a.2
theorem Has.mono {L L' : Hop.Seen (Below G)} {a} (h : Has L a) (u : L ⊆ L') : Has L' a := let ⟨b, m, e⟩ := h; ⟨b, u m, e⟩
def Noted (s : Mid G) (L : Hop.Seen (Below G)) : Prop := ∀ a ∈ s.rks, Has L a
theorem grows (p : Low G α) (L : Hop.Seen (Below G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger watched) L) :=
  leaves_serve (logger watched) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem leaves_under {P : α → Prop} {p : Low G α} (h : Leaves P p) (L : Hop.Seen (Below G)) : Leaves (fun r => P r.1) (p.serve (logger watched) L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih => exact fun v => ih v (h v) _
theorem leaves_and {P P' : α → Prop} {p : Low G α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem leaves_then {P : α × Hop.Seen (Below G) → Prop} {P' : β × Hop.Seen (Below G) → Prop} {p : Low G α} {f : α → Low G β} {L}
    (h : Leaves P (p.serve (logger watched) L)) (u : ∀ r, P r → Leaves P' ((f r.1).serve (logger watched) r.2)) :
    Leaves P' ((p >>= f).serve (logger watched) L) := by
  rw [show (p >>= f).serve _ L = _ from Law.serve_bind ..]; exact Rule.leaves_bind h u

/-! ## Code that reads no run key, or one -/
structure Dark (p : Low G α) : Prop where out : Law.Calls watched p 0
theorem Dark.ret (a : α) : Dark (pure a : Low G α) := ⟨trivial⟩
theorem Dark.bind {p : Low G α} {f : α → Low G β} (h : Dark p) (h' : ∀ a, Dark (f a)) : Dark (p >>= f) := ⟨calls_add (m := 0) h.1 fun a => (h' a).1⟩
theorem Dark.map {p : Low G α} (f : α → β) (h : Dark p) : Dark (f <$> p) := h.bind fun _ => .ret _
theorem Dark.ite {c : Prop} {_ : Decidable c} {p q : Low G α} (h : Dark p) (h' : Dark q) : Dark (if c then p else q) := by split <;> assumption
theorem dark_look {c : Cell G} (h : watched (.inl (.inl c)) = false) : Dark (look c) := ⟨by simp [h], fun _ => trivial⟩
theorem dark_peek {c : Extra G} (h : watched (.inl (.inr c)) = false) : Dark (peek c) := ⟨by simp [h], fun _ => trivial⟩
theorem calls_mapM {f : α → Low G β} {n : ℕ} (h : ∀ a, Law.Calls watched (f a) n) (l : List α) : Law.Calls watched (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact calls_add (h a) fun _ => calls_add (m := 0) ih fun _ => trivial
theorem Dark.mapM {f : α → Low G β} (h : ∀ a, Dark (f a)) (l : List α) : Dark (l.mapM f) := ⟨calls_mapM (fun a => (h a).1) l⟩
theorem Dark.one {p : Low G α} (h : Dark p) : Law.Calls watched p 1 := Law.calls_mono h.1 zero_le_one
theorem dark_value (z : Named G) : Dark (Chest.value peek z) := by
  have : ∀ x, Dark (Chest.read (G := G) peek x) := fun x => by obtain ⟨k | n, y⟩ := x <;> exact dark_peek rfl
  exact (this _).bind fun _ => (this _).bind fun _ => .ret _
/-- The code reads one run key under rid, and returns it. -/
structure Logs (rid : Dig) (p : Low G Dig) : Prop where
  (has : ∀ L, Leaves (fun r => Has r.2 (rid, r.1)) (p.serve (logger watched) L)) (few : Law.Calls watched p 1)
theorem Logs.after {rid} {p : Low G α} {f : α → Low G Dig} (h : Dark p) (u : ∀ a, Logs rid (f a)) : Logs rid (p >>= f) :=
  ⟨fun _ => leaves_then (Rule.leaves_true _) fun r _ => (u r.1).has r.2, calls_add (n := 0) (m := 1) h.1 fun a => (u a).few⟩
theorem logs_run (o : Option (Handle G)) (rid p n) : Logs rid (peek (.run o rid p n)) := ⟨fun _ _ => ⟨_, .head _, rfl, rfl⟩, le_rfl, fun _ => trivial⟩
variable (W : Gear G) (s : Mid G) (k : Chest G) (hid : Bool)
theorem logs_own (o R rid p) : Logs rid (k.own look peek hid o R (.run rid p)) := by
  rw [Chest.own]; split
  exacts [⟨fun _ _ => ⟨_, .head _, rfl, rfl⟩, le_rfl, fun _ => trivial⟩, logs_run ..]
theorem logs_ownAt (o p rid n) : Logs rid (k.ownAt look peek hid o p (.run rid n)) := by
  rw [Chest.ownAt]; split
  exacts [⟨fun _ _ => ⟨_, .head _, rfl, rfl⟩, le_rfl, fun _ => trivial⟩, logs_run ..]
theorem logs_using (i j o R rid p) : Logs rid (s.using W hid i j o R (.run rid p)) := by
  rw [Mid.using, Chest.under_eq]; cases s.toChest.found W i j o
  · exact logs_own ..
  dsimp only [Option.elim]; split
  · exact logs_own ..
  refine .after (dark_value _) fun y => ?_
  show Logs _ ((s.toChest.route y).elim _ _)
  cases s.toChest.route y
  exacts [⟨fun _ _ => ⟨_, .head _, rfl, rfl⟩, le_rfl, fun _ => trivial⟩, logs_ownAt ..]
theorem dark_using (i j o R u) (h : ∀ rid p, u ≠ .run rid p) : Dark (s.using W hid i j o R u) := by
  have own (o) : Dark (s.toChest.own look peek hid o R u) := by
    cases u
    exacts [absurd rfl (h _ _), dark_peek rfl, dark_peek rfl]
  rw [Mid.using, Chest.under_eq]; cases s.toChest.found W i j o
  · exact own _
  refine .ite (own _) ((dark_value _).bind fun y => ?_)
  cases u
  · exact absurd rfl (h _ _)
  all_goals
    show Dark ((s.toChest.route y).elim _ _)
    cases s.toChest.route y
  exacts [dark_look (c := .base (.keyed ..)) rfl, dark_peek (c := .echo ..) rfl, dark_look (c := .base (.keyed ..)) rfl, dark_peek (c := .mark ..) rfl]
theorem dark_padded (i j o R rid x) : Dark (k.padded W peek i j o R rid x) := by
  have late (o rid x n) : Dark (k.late peek o rid x n) := by
    rw [Chest.late]; cases k.lates.lookup _
    exacts [dark_peek rfl, .ret _]
  rw [Chest.padded_eq]; cases k.found W i j o
  · exact late ..
  refine .ite (late ..) ((dark_value _).bind fun y => ?_)
  rw [Chest.more]; cases k.route y
  exacts [dark_peek rfl, late ..]
theorem dark_mark (i κ l j out v) : Dark (s.mark W i κ l j out v) := dark_using W s true i j _ _ (.mark ..) nofun
theorem dark_echo (i κ j out v e) : Dark (s.echo W i κ j out v e) := dark_using W s true i j _ _ (.echo ..) nofun
theorem dark_send (i u t j) : Dark (k.send W peek i u t j) := by
  unfold Chest.send; cases k.sends.lookup _
  exacts [(dark_peek rfl).map _, .ret _]
theorem calls_fell (j) {ref : Dig → Party G → Low G _} {wide : Source → Dig → Low G _} (h : ∀ rid a, Dark (ref rid a)) (h' : ∀ u th, Dark (wide u th)) :
    Law.Calls watched (k.fell look peek hid j ref wide) (k.flowing j).length := by
  have v : Dark (k.vault.fell look j) := Dark.bind (.mapM (fun _ => (dark_look rfl).bind fun _ => (dark_look rfl).bind fun _ => .ret _) _) fun _ => .ret _
  refine Law.calls_mono (calls_add (n := 0) (m := (k.flowing j).length * 1 + 0) (Dark.mapM (fun _ => (dark_value _).map _) _).1 fun _ =>
    calls_add (calls_mapM (fun ⟨_, _, _, b⟩ => calls_add (n := 1) (m := 0) (logs_run ..).few fun _ => Dark.out ((h ..).bind fun _ => by
      cases b
      · exact (dark_peek rfl).bind fun _ => (dark_peek rfl).bind fun _ => Dark.bind (.ret _) fun _ => .mapM (fun _ => (dark_peek rfl).map _) _
      · exact Dark.bind (.ret _) fun _ => .mapM (fun _ => (dark_peek rfl).map _) _)) _) fun _ => Dark.out ?_) (by omega)
  cases hid
  · exact (Dark.ret []).bind fun _ => v.bind fun _ => .ret _
  · exact Dark.bind (.mapM (fun _ => (dark_look rfl).bind fun _ => (dark_peek rfl).bind fun _ => (h' ..).bind fun _ => by exact .ret _) _) fun _ => v.bind fun _ => .ret _
/-- At most one read of a private oracle. -/
def Once (γ : Type) (p : Low G γ) : Prop := (∃ a, p = pure a) ∨ ∃ (c : Cell G ⊕ Extra G) (f : Below G (.inl c) → γ), p = .ask (.inl c) fun y => .ret (f y)
theorem Once.calls {p : Low G α} (h : Once α p) : Law.Calls watched p 1 := by
  obtain ⟨a, rfl⟩ | ⟨c, f, rfl⟩ := h
  exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem more_once (x) : Once _ (k.more peek x) := k.more_ind (m := Low G) Once (fun c => .inr ⟨.inr c, id, rfl⟩) (fun _ a => .inl ⟨a, rfl⟩) x
theorem ask_once [Bad] (x : Spot G) : Once _ (s.answer W hid false x) := by
  refine s.toChest.ask_ind (m := Low G) Once (fun c => .inr ⟨.inl c, id, rfl⟩) (fun c => .inr ⟨.inr c, id, rfl⟩) (fun _ a => .inl ⟨a, rfl⟩) hid x
    (.inr ⟨.inl (.base x), id, ?_⟩)
  split
  · split
    exacts [if_neg (by simp), rfl]
  · split
    exacts [if_neg (by simp), rfl]
  · rfl

/-! ## The steps -/
/-- The names in key runs that a fall may still show. -/
def waiting : ℕ := k.truth.countP (¬ Opened k.vault.fallen ·.1.2) + k.offs.countP (¬ Opened k.vault.fallen ·.2.1)
/-- The step keeps the log covered, and c with the waiting names pays for its reads of run keys. -/
structure Pays (p : Low G (α × Mid G)) (c : ℕ) : Prop where
  noted : ∀ L, Noted s L → Leaves (fun r => Noted r.1.2 r.2) (p.serve (logger watched) L)
  paid : ∃ n, Law.Calls watched p n ∧ n ≤ c + 2 * waiting s.toChest ∧ Leaves (fun r => n + 2 * waiting r.2.toChest ≤ c + 2 * waiting s.toChest) p
variable {s}
theorem Pays.of {p : Low G (α × Mid G)} {n w c : ℕ} (h : Law.Calls watched p n) (e : Leaves (fun r => r.2.rks = s.rks ∧ waiting r.2.toChest ≤ waiting s.toChest + w) p)
    (l : n + 2 * w ≤ c) : Pays s p c :=
  ⟨fun L u => leaves_imp (leaves_and (leaves_under e L) (grows p L)) fun _ e a m => (u a (e.1.1 ▸ m)).mono e.2,
    n, h, by omega, leaves_imp e fun _ e => by have := e.2; omega⟩
theorem Pays.map {p : Low G α} (h : Law.Calls watched p 1) {f : α → β × Mid G} (e : ∀ a, (f a).2.rks = s.rks ∧ waiting (f a).2.toChest ≤ waiting s.toChest + 0) :
    Pays s (f <$> p) 2 := .of (Law.calls_map.2 h) (Rule.leaves_bind (Rule.leaves_true p) fun a _ => e a) (by omega)
theorem Pays.now {a : α} {t : Mid G} {c} (e : t.rks = s.rks ∧ waiting t.toChest ≤ waiting s.toChest + 0) : Pays s (pure (a, t)) c :=
  .of (n := 0) trivial e (Nat.zero_le _)
variable (s)
theorem waiting_enter (i j o) : waiting (k.enter W i j o) = waiting k := by obtain ⟨_, _, e⟩ := k.enter_eq W i j o; rw [e]; rfl
theorem waiting_judge (i j h rid) : waiting (k.judge i j h rid).2 ≤ waiting k + 1 := by
  unfold Chest.judge; dsimp only; split <;> simp only [waiting, List.countP_append, List.countP_cons, List.countP_nil] <;> split <;> omega
section
variable [Bad]
theorem pays_close (i κ l v S last m) : Pays s (s.close W false i κ l v S last m) 2 := by
  refine .of (n := 0) (w := 0) (Dark.out ?_) ?_ (Nat.zero_le _)
  · unfold Mid.close
    refine (Dark.mapM (fun _ => dark_mark _ _ _ _ _ _ _ _) _).bind fun _ => (Dark.mapM (fun _ => dark_mark _ _ _ _ _ _ _ _) _).bind fun due => ?_
    have pd (s : Mid G) : Dark ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) := by
      cases s.held.lookup (l, v, i); exacts [dark_look rfl, .ret _]
    dsimp only
    split_ifs
    all_goals repeat' first
      | exact .ret _ | exact .mapM (fun y => by split <;> exact dark_look rfl) _ | exact pd _ | exact (dark_look rfl).map _ | refine Dark.bind ?_ fun _ => ?_
  · unfold Mid.close
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
    dsimp only
    split_ifs
    all_goals simp only [pure_bind]
    all_goals repeat' first | exact ⟨rfl, le_rfl⟩ | refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish .. => 2 | _ => 0
theorem pays_wish (i) (x : Wish G) : Pays s (s.wish W true true false i x) (cost (.wish i x)) := by
  cases x with
  | cts c => exact .map (dark_look rfl).one fun _ => ⟨rfl, le_rfl⟩
  | context => exact .map (dark_peek rfl).one fun _ => ⟨rfl, le_rfl⟩
  | send u t j =>
    refine .of (n := 0) (w := 0) (Law.calls_map.2 (dark_send ..).1)
      (Rule.leaves_bind (P := fun r : Ct × Chest G => waiting r.2 = waiting s.toChest) ?_ fun _ e => ⟨rfl, e.le⟩) (Nat.zero_le _)
    unfold Chest.send; cases s.sends.lookup _
    exacts [fun _ => by dsimp only [Leaves]; split <;> rfl, rfl]
  | flow j h rid out R =>
    have e := waiting_enter W s.toChest i j h
    have e' := waiting_judge ((s.toChest.enter W i j h).cast rid R) i j h rid
    rw [show waiting ((s.toChest.enter W i j h).cast rid R) = _ from e] at e'
    rw [Mid.wish]; split
    · exact .now ⟨rfl, e.le⟩
    dsimp only; split
    · split
      · exact .of (n := 0) (w := 1) ((dark_peek rfl).map _).1 (fun _ => ⟨rfl, e'⟩) le_rfl
      · exact .of (n := 0) (w := 1) ((dark_peek rfl).bind fun _ => (dark_peek rfl).bind fun _ => .ret _).1 (fun _ _ => ⟨rfl, e'⟩) le_rfl
    · refine ⟨fun L n => leaves_then (leaves_and ((logs_using ..).has L) (grows _ L)) fun r u => leaves_then (grows _ r.2) fun r' u' => leaves_then (grows _ r'.2) fun _ u'' y m => ?_,
        2, calls_add (n := 1) (m := 1) (logs_using ..).few fun _ => calls_add (n := 1) (m := 0) (ask_once ..).calls fun _ => calls_add (n := 0) (m := 0) (dark_padded ..).1 fun _ => trivial,
        Nat.le_add_right .., Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_⟩
      · exact (((List.mem_cons.1 m).elim (fun w => w ▸ u.1) fun m => (n y m).mono u.2).mono u').mono u''
      · show 2 + 2 * waiting (s.toChest.enter W i j h) ≤ 2 + _; omega
  | wide =>
    rw [Mid.wish]; split
    exacts [.now ⟨rfl, le_rfl⟩, .map (dark_peek rfl).one fun _ => ⟨rfl, le_rfl⟩]
  | old κ x =>
    cases x with
    | ora z => exact .of (n := 0) (w := 0) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, le_rfl⟩) le_rfl
    | hash | nonce => exact .map (dark_look rfl).one fun _ => ⟨rfl, le_rfl⟩
    | pub x => exact .map (ask_once ..).calls fun _ => ⟨rfl, le_rfl⟩
    | tag => exact .map (dark_echo ..).one fun _ => ⟨rfl, le_rfl⟩
    | seeds =>
      simp only [Mid.wish, Mid.want]; split
      exacts [.now ⟨rfl, le_rfl⟩, .map (dark_look rfl).one fun _ => ⟨rfl, le_rfl⟩]
    | runKey j rid =>
      simp only [Mid.wish, Mid.want]; split
      · exact .now ⟨rfl, le_rfl⟩
      have one (t : Mid G) (a : t.rks = s.rks) (b : waiting t.toChest = waiting s.toChest) :
          Pays s ((fun y => (y, { t with rks := (rid, y) :: t.rks })) <$> t.using W true i j (κ j) κ.new (.run rid (pairOf i j))) 2 := by
        have u := logs_using W t true i j (κ j) κ.new rid (pairOf i j)
        refine ⟨fun L n => leaves_then (leaves_and (u.has L) (grows _ L)) fun r e y m => ?_, 1, Law.calls_map.2 u.few, by omega,
          Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_⟩
        · exact (List.mem_cons.1 m).elim (fun w => w ▸ e.1) fun m => (n y (a ▸ m)).mono e.2
        · show 1 + 2 * waiting t.toChest ≤ _; omega
      split <;> exact one _ rfl rfl
    | check =>
      simp only [Mid.wish, Mid.want]; split
      exacts [.map (dark_echo ..).one fun _ => ⟨rfl, le_rfl⟩, .now ⟨rfl, le_rfl⟩]
    | close =>
      simp only [Mid.wish, Mid.want]; split
      exacts [.now ⟨rfl, le_rfl⟩, pays_close ..]
    | due =>
      simp only [Mid.wish, Mid.want]; split
      exacts [.now ⟨rfl, le_rfl⟩, .map (Dark.mapM (fun _ => dark_mark _ _ _ _ _ _ _ _) _).one fun _ => ⟨rfl, le_rfl⟩]
    | expects =>
      simp only [Mid.wish, Mid.want]; split
      exacts [.now ⟨rfl, le_rfl⟩, .map (dark_mark ..).one fun _ => ⟨rfl, le_rfl⟩]
end
/-- A name that the fall of j shows waits no more. -/
theorem shown_le {A B : Type} (j : Party G) (l : List A) (p : A → Party G × Party G) (f : A → Party G → B) :
    (l.filterMap fun z => (k.mate j (p z)).map (f z)).length + l.countP (fun z => ¬ Opened (k.vault.fallen ++ [j]) (p z)) ≤
      l.countP fun z => ¬ Opened k.vault.fallen (p z) := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    have more : Opened k.vault.fallen (p z) → Opened (k.vault.fallen ++ [j]) (p z) := Or.imp (List.mem_append_left _) (List.mem_append_left _)
    rw [List.filterMap_cons, List.countP_cons, List.countP_cons, Chest.mate]
    by_cases a : Opened k.vault.fallen (p z)
    · simp only [a, more a, if_true, Option.map_none, not_true, decide_false, Bool.false_eq_true, if_false]; omega
    by_cases b : (p z).1 = j
    · have : Opened (k.vault.fallen ++ [j]) (p z) := .inl (by simp [b])
      simp only [a, b, this, if_true, if_false, Option.map_some, List.length_cons, not_true, not_false_eq_true, decide_false, decide_true, Bool.false_eq_true]; omega
    by_cases c : (p z).2 = j
    · have : Opened (k.vault.fallen ++ [j]) (p z) := .inr (by simp [c])
      simp only [a, b, c, this, if_true, if_false, Option.map_some, List.length_cons, not_true, not_false_eq_true, decide_false, decide_true, Bool.false_eq_true]; omega
    simp only [a, b, c, if_false, Option.map_none, not_false_eq_true, decide_true, if_true]; split <;> omega
theorem logs_list (j : Party G) (n : Dig × Party G × Option (Handle G) × Bool → Labels G) (l : List (Dig × Party G × Option (Handle G) × Bool)) : ∀ L, Leaves (fun r => ∀ a ∈ r.1, Has r.2 a)
    ((l.mapM fun x => (x.1, ·) <$> peek (.run x.2.2.1 x.1 (pairOf j x.2.1) (n x))).serve (logger watched) L) := by
  induction l with
  | nil => exact fun _ _ m => nomatch m
  | cons x l ih =>
    intro L
    rw [List.mapM_cons]
    refine leaves_then (P := fun r => Has r.2 r.1) (leaves_then ((logs_run ..).has L) fun _ e => e) fun r e =>
      leaves_then (leaves_and (ih r.2) (grows _ r.2)) fun r' e' a m => ?_
    exact (List.mem_cons.1 m).elim (fun w => w ▸ e.mono e'.2) (e'.1 a)
theorem pays_fall (j) : Pays s (mid W true true false (.fall j) s) 0 := by
  rw [mid]; split
  · exact .now ⟨rfl, le_rfl⟩
  have a := shown_le s.toChest j s.truth (·.1.2) fun z => (z.1.1, ·, z.2, true)
  have b := shown_le s.toChest j s.offs (·.2.1) fun z => (z.1, ·, z.2.2, false)
  have c : (s.toChest.flowing j).length + (s.truth.countP (¬ Opened (s.vault.fallen ++ [j]) ·.1.2) + s.offs.countP (¬ Opened (s.vault.fallen ++ [j]) ·.2.1)) ≤
      waiting s.toChest := by rw [Chest.flowing, List.length_append, waiting]; omega
  refine ⟨fun L n => leaves_then (grows _ L) fun r₀ e₀ => leaves_then (leaves_and (logs_list j _ _ r₀.2) (grows _ r₀.2)) fun r e => leaves_then (grows _ r.2) fun r' e' y m => ?_,
    0 + ((s.toChest.flowing j).length * 1 + (s.toChest.flowing j).length), calls_add (Dark.mapM dark_value _).1 fun _ => calls_add (calls_mapM (fun _ => Law.calls_map.2 (logs_run ..).few) _) fun _ =>
      Law.calls_map.2 (calls_fell _ _ _ (fun _ _ => (dark_peek rfl).bind fun _ => (dark_peek rfl).bind fun _ => .ret _) fun _ _ => dark_peek rfl), by omega,
    Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
      (P := fun k : Chest G => k.truth = s.truth ∧ k.offs = s.offs ∧ k.vault.fallen = s.vault.fallen ++ [j]) ?_ fun k e => ?_⟩
  · exact ((List.mem_append.1 m).elim (e.1 y) fun m => ((n y m).mono e₀).mono e.2).mono e'
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
      Rule.leaves_bind (P := fun v : Vault G => v.fallen = s.vault.fallen ++ [j]) (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl) fun _ e => ⟨rfl, rfl, e⟩
  · show _ + 2 * waiting k ≤ _
    rw [waiting, e.1, e.2.1, e.2.2]; omega
theorem pays_mid (x : Svc G) (h : ¬ x.marked) : Pays s (mid W true true false x s) (cost x) := by
  cases x with
  | ora | ask | more => exact (h rfl).elim
  | side z => exact .of (n := 0) (w := 0) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, le_rfl⟩) le_rfl
  | pk j => exact .now ⟨rfl, le_rfl⟩
  | fall j => exact pays_fall ..
  | wish i x =>
    rw [mid]; split
    exacts [.now ⟨rfl, le_rfl⟩, @pays_wish G W s (Bad.of s.vault.fallen.toFinset) i x]
theorem spends_leaves {p : Low G α} {T : α → Prop} {U : α → ℕ → Prop} {n l : ℕ} (c : Law.Calls watched p n) (t : Leaves T p) (le : n ≤ l)
    (u : ∀ a m, T a → l - n ≤ m → U a m) : Law.Spends (onSide watched) (lower p) l U := by
  induction p generalizing n l with
  | ret a => exact u a l t (Nat.sub_le ..)
  | draw d f ih => exact fun x m => ih x (c x m) (t x) le u
  | ask x f ih =>
    exact ⟨c.1.trans le, fun r => ih r (c.2 r) (t r) (Nat.sub_le_sub_right le _) fun a m w b =>
      u a m w (le_trans (by have := c.1; show _ ≤ l - (watched x).toNat - _; omega) b)⟩
def costly : Svc G → Bool | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false
theorem cost_eq (x : Svc G) : cost x = 2 * (costly x).toNat := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _ | _⟩
  any_goals cases x
  all_goals rfl
/-- The keys and the seeds of the start. -/
def drawn (G : Setup) : Low G (Unit × Mid G) := do
  let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
  pure ((), { vault := { keys := k }, ring := { seeds := x } })
theorem collide_chance (B : Caller (Svc.Ans (G := G))) (v : Gains) (M : ℕ) (mono : Mono v) (hv : v.Bounds Svc.marked B) (tame : Tame B M) :
    (Game.on (belowLaw G) (drawn G) (mid W true true false) fun _ s => pure (!decide s.Clean)).chance B ≤ v.collide 1 (inside G M) (1 / 2 ^ 512) := by
  refine (collide_le (belowLaw G) (drawn G) (mid W true true false) B watched Svc.marked (fun _ s => pure (!decide s.Clean)) valueAt Noted
    (fun _ _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L o u => (pays_mid W s x o).noted L u) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 512) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (fun _ K _ x _ => ?_)).trans (mono.collide (2 * ((6 * G.n + 2 ^ 10) * M)) _ _ ?_ (by positivity))
  · cases x with
    | ora z => exact fun _ => u
    | ask x | more x => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u
    | _ => cases o
  · refine (show ¬ s.Clean from by simpa using e) fun a ma b mb ab => ?_
    obtain ⟨y, my, e₁, e₂⟩ := u a ma; obtain ⟨y', my', e₃, e₄⟩ := u b mb
    exact e₁.symm.trans ((congrArg ridOf (A y my y' my' (e₂.trans (ab.trans e₄.symm)))).trans e₃)
  · cases x with
    | ora z => exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | ask x =>
      obtain ⟨a, e⟩ | ⟨c, k, e⟩ := @ask_once G W s true (Bad.of s.vault.fallen.toFinset) x
      · exact ⟨.ret a, congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => trivial⟩
      · exact ⟨.ask (.inr (.inl c)) fun y => .ret (k y), congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | more x =>
      obtain ⟨a, e⟩ | ⟨c, k, e⟩ := more_once s.toChest x
      · exact ⟨.ret a, congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => trivial⟩
      · exact ⟨.ask (.inr (.inl c)) fun y => .ret (k y), congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · have mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
      rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
    rcases z with (c | c) | z
    · cases c with
      | key => exact mass _
      | base x =>
        cases x with
        | keyed _ u =>
          cases u with
          | run => exact mass _
          | _ => cases w
        | _ => cases w
      | _ => cases w
    · cases c with
      | run => exact mass _
      | _ => cases w
    · cases w
  · have (p : Served G Bool) : ∀ (s : (Game.on (belowLaw G) (drawn G) (mid W true true false) fun (_ : Bool) s => pure (!decide s.Clean)).σ) n m,
        Law.Calls costly p n → 2 * n + 2 * waiting (Mid.toChest s) ≤ m →
        Common.Layer.Mine (Game.on (belowLaw G) (drawn G) (mid W true true false) fun _ s => pure (!decide s.Clean)) Svc.marked (onSide watched) p s m := by
      induction p with
      | ret a => exact fun _ _ _ _ _ => trivial
      | draw q k ih => exact fun s n m c l b u => ih b s n m (c b u) l
      | ask x k ih =>
        intro s n m c l
        unfold Common.Layer.Mine
        split
        · rename_i o
          exact fun r => ih r s n m (by have := c.2 r; rwa [show costly x = false by cases x <;> first | rfl | cases o] at this) l
        · rename_i o
          obtain ⟨a, u, w, t⟩ := (pays_mid W s x o).paid
          have := c.1
          rw [cost_eq] at w t
          exact spends_leaves u t (by omega) fun r m' e b => ih r.1 r.2 _ m' (c.2 r.1) (by omega)
    exact this _ _ _ _ tame.wishes le_rfl
  · unfold inside; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
end Clean
theorem toCleaned : ToCleaned := fun G W B v M mono hv tame => by
  have split := tools.splits _ _ _ _ (flowing W) B _ (fun b s => pure (b && decide (Mid.Apart s), decide (Mid.Clean s))) (·.1) (fun r => r.1 && r.2) (fun r => !r.2)
    fun r e => by rcases r with ⟨_ | _, _ | _⟩ <;> simp_all
  have e₀ : flowing W = { flowing W with last := fun b s => (·.1) <$> pure (b && decide (Mid.Apart s), decide (Mid.Clean s)) } := by
    simp only [staged, Game.on, Bool.false_eq_true, false_imp_iff, and_true, if_true]; rfl
  have e₁ : cleaned W = { flowing W with last := fun b s => (fun r => r.1 && r.2) <$> pure (b && decide (Mid.Apart s), decide (Mid.Clean s)) } := by
    simp only [staged, Game.on, if_true, true_imp_iff, Bool.decide_and, ← Bool.and_assoc]; rfl
  rw [e₀, e₁]
  exact split.trans (add_le_add le_rfl (Clean.collide_chance W B v M mono hv tame))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
