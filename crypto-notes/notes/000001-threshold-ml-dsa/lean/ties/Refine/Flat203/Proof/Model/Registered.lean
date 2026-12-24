import Refine.Flat203.Proof.Model.Check
import Refine.Flat203.Proof.Model.Joined
import Refine.Flat203.Proof.Model.RegMost
import Refine.Flat203.Proof.Model.RegPrimes
import Refine.Flat203.Proof.Model.RegTrees
import Refine.Flat203.Statement.Registration
import Aggregate.Registered.Proof.Join
/-! # The check on registered keys in the order of the code passes exactly if the model's run accepts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203.Reg
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Iop.Inner Refine.Flat Refine.Flat.Tape
open Aggregate.Registered (Coins Sys Pub OnEntries Fits frame classes3 classes1 three one front back early frontSteps frontGrinds
  backSteps backGrinds pubOf position)
open Aggregate.Flat3 (Frame Srt Val Tx Act Plan nine five andThen playOn cv)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Aggregate.Reader (cut)
open Refine.Flat.Soft (Tracks)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] (c : Coins E) [Fact (c.hw ≤ 8)]
/-- The data with the sizes of y and all slots in use. -/
def full (y : Sys) : Pub := pubOf (y, false) (2 ^ y.n) 0 []
/-- What both suites meet. -/
def Suited : Prop := c.Ok ∧ c.limbs (fun _ => 0) = 0 ∧ ∀ y ∈ c.classes, let P := full y; let p := Aggregate.Registered.trees c y P
  y ∈ classes3 ++ classes1 ∧ (3 ≤ y.r ∧ y.gr ≠ 0 ∧ y.top - c.less ≠ 0 ∧
    fine true ((frontSteps c P).map shapeOf) (frontGrinds c y P) = true ∧
    fine true ((backSteps c y P).map shapeOf) (backGrinds c y P) = true) ∧ (∀ i < p.trees, 2 * p.queries i ≤ 2 ^ p.depth i) ∧
    4 + c.hw + (messageWords (frontSteps c P) + nonceWords (frontGrinds c y P) +
      (messageWords (backSteps c y P) + nonceWords (backGrinds c y P) + treeWords c.hw p 0)) ≤ most c.d c.hw y
theorem suited_three : Suited three := ⟨Aggregate.Registered.three_ok, limbs_three, fun y hy =>
  ⟨List.mem_append_left _ hy, by revert y; decide +kernel⟩⟩
theorem suited_one : Suited one := ⟨Aggregate.Registered.one_ok, limbs_one, fun y hy =>
  ⟨List.mem_append_right _ hy, by revert y; decide +kernel⟩⟩

/-! ## Steps -/

section
variable [F : Frame] (g : Cell Srt → Val)
/-- No word is left. -/
def ended : Soft St Unit := fun s => Flat.Soft.need (s.rest = []) s
theorem tracks_ended {s : St} {t : Tx} (h : Like s t) :
    Tracks Like Eq (ended s) (on g (fun t => Aggregate.Flat3.need (t.rest = []) t) t) := by
  show Tracks _ _ (Flat.Soft.need _ s) (on g (Aggregate.Flat3.need _) t)
  rw [on_need, h.2, Flat.Soft.need]
  split
  · exact ⟨_, _, _, rfl, id, rfl, h⟩
  · exact Tracks.none
end
theorem many_past {σ A B : Type} [Zero A] (a : Soft σ A) : ∀ (m : ℕ) {k k' : (ℕ → A) → Soft σ B},
    (∀ x : ℕ → A, (∀ i, m ≤ i → x i = 0) → k x = k' x) → (Flat.many a m >>= k) = Flat.many a m >>= k'
  | 0, _, _, h => by rw [Flat.many, pure_bind, pure_bind, h 0 fun _ _ => rfl]
  | m + 1, _, _, h => by
    simp only [Flat.many, LawfulMonad.bind_assoc, pure_bind]
    exact many_past a m fun x hx => bind_congr fun y => h _ fun i hi => by
      rw [Function.update_of_ne (by omega)]; exact hx i (by omega)
theorem draws_two [F : Frame] {g : Cell Srt → Val} (d : Coder E) {B : Type} (m n : ℕ) {k : (Fin (m + n) → E) → Soft St B}
    {k' : (ℕ → E) → (ℕ → E) → Soft St B} (h : ∀ v x y, point v = cat m x y → k v = k' x y) :
    (via (bare g) (Decode.pi (m + n) d.el) >>= k) =
      Flat.many (d.tape g).drawE m >>= fun x => Flat.many (d.tape g).drawE n >>= fun y => k' x y := by
  rw [d.draws_eq (m + n) (k' := fun q => k fun i => q i) fun v => by rw [point_fin], many_add]
  refine bind_congr fun x => many_past _ n fun y hy => h _ x y (funext fun i => ?_)
  unfold point
  split
  · rfl
  · rw [cat, if_neg (by omega), hy _ (by omega)]
section
variable [F : Frame] {g : Cell Srt → Val} {A B : Type}
theorem takes_end : Takes g (fun t => Aggregate.Flat3.need (t.rest = []) t : Act Unit) 0 := fun t x t' o => by
  change on g (Aggregate.Flat3.need (t.rest = [])) t = _ at o
  rw [on_need] at o
  split at o <;> cases o
  exact le_rfl
variable (g) in
/-- The step leaves no word. -/
def Emptied (a : Act A) : Prop := ∀ t x t', on g a t = some (x, t') → t'.rest = []
theorem emptied_end : Emptied g (fun t => Aggregate.Flat3.need (t.rest = []) t : Act Unit) := fun t x t' o => by
  change on g (Aggregate.Flat3.need (t.rest = [])) t = _ at o
  rw [on_need] at o
  split at o <;> cases o
  assumption
theorem emptied_refuse : Emptied g (Aggregate.Flat3.refuse : Act A) := fun _ _ _ o => nomatch o
theorem emptied_bind {a : Act A} {k : A → Act B} (h : ∀ x, Emptied g (k x)) : Emptied g (a >>= k) := fun t y t' o => by
  rw [on_bind] at o
  obtain ⟨x, -, o⟩ := Option.bind_eq_some_iff.1 o
  exact h _ _ _ _ o
theorem emptied_on (p : Plan) {next : A → (ℕ → Aggregate.Flat3.Dig) → Act B} (hn : ∀ a r, Emptied g (next a r)) :
    ∀ (q : Iop F.Row A) ss gs roots, Emptied g (playOn p next q ss gs roots) := by
  intro q
  induction q with
  | done o => intro ss gs roots; rw [playOn]; cases o; exacts [emptied_refuse, hn _ _]
  | read i t xs k ih => intro ss gs roots; rw [playOn]; exact emptied_bind fun _ => emptied_bind fun _ => ih _ _ _ _
  | send M k ih =>
    intro ss gs roots
    rw [playOn.eq_def]
    split <;> first | exact emptied_refuse | contradiction | skip
    rename_i h; cases h
    split; exacts [emptied_bind fun _ => ih _ _ _ _, emptied_refuse]
  | commit i M k ih =>
    intro ss gs roots
    rw [playOn.eq_def]
    split <;> first | exact emptied_refuse | contradiction | skip
    rename_i h; cases h
    split; exacts [emptied_bind fun _ => ih _ _ _ _, emptied_refuse]
  | chal C μ k ih =>
    intro ss gs roots
    rw [playOn.eq_def]
    split <;> first | exact emptied_refuse | contradiction | skip
    rename_i h; cases h
    split; exacts [emptied_bind fun _ => ih _ _ _ _, emptied_refuse]
end
theorem inside_first {Row A B : Type} {p : Plan} {k : A → Iop Row B} :
    ∀ {q : Iop Row A} {r c o}, p.Keeps (andThen q k) r c o → Inside p q
  | .done none, _, _, _, _ => trivial
  | .done (some _), _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun m => inside_first (h m)
  | .commit _ _ _, _, _, _, h => fun m => inside_first (h.2.2.2 m)
  | .chal _ _ _, _, _, _, h => fun x => inside_first (h x)
  | .read _ _ _ _, _, _, _, h => ⟨h.2.2.2.1, fun rows => inside_first (h.2.2.2.2 rows)⟩

variable {y : Sys} {P : Pub}
theorem steps_full (hP : Fits y P) : frontSteps c P = frontSteps c (full y) ∧ frontGrinds c y P = frontGrinds c y (full y) ∧
    backSteps c y P = backSteps c y (full y) ∧ backGrinds c y P = backGrinds c y (full y) := by
  obtain ⟨n, r, top, tq, _, _, _, _⟩ := P
  obtain ⟨-, h1, h2, h3, h4⟩ := hP
  cases h1; cases h2; cases h3; cases h4
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem middle_eq {T M : Type} {B : Bool8 K E} {n ro skip sum sum' moved moved'}
    {next next' : (rt zo zt zy : ℕ → E) → (Fin 4 → E) → E → M → Aggregate.Circuit.Rounds.Prot T} (h1 : sum = sum')
    (h2 : moved = moved') (h3 : next = next') :
    Aggregate.Flat.middle B n ro skip sum moved next = Aggregate.Flat.middle B n ro skip sum' moved' next' := by
  rw [h1, h2, h3]
theorem ending_eq {T : Type} {B : Bool8 K E} {n D zo sum sum' wt msg} {coin : E × E → E} {out : (ℕ → E) → E → T}
    (h : sum = sum') : Aggregate.Flat.ending B n D zo sum wt msg coin out = Aggregate.Flat.ending B n D zo sum' wt msg coin out := by
  rw [h]
theorem boolean_eq (Y : E) (n s lo : ℕ) (w l u v) : Aggregate.Registered.boolean Y n s lo w l u v =
    halfProt (Aggregate.Registered.bool8 Y s w) n { carry Y n s w l u v [] with absorbed := [] }
      fun zo p v => ⟨drop lo zo, drop 13 p, cat lo zo p, v⟩ := by
  rw [Aggregate.Registered.boolean, halfProt]
  refine congrArg (draw (Fin (n + 7) → E)) (funext fun r => congrArg (Aggregate.Circuit.Rounds.Prot.send (Fin 63 → E))
    (funext fun gs => congrArg (draw (E × (Fin 2 → E))) (funext fun zu => middle_eq ?_ ?_ ?_)))
  · simp [carry, Carry.count, Finset.sum_range_succ, point]
  · funext q m
    simp [carry, Carry.count, Finset.sum_range_succ, point]
  · funext rt zo zt zy f cb mv
    rw [Aggregate.Registered.closing]
    refine congrArg (draw (Fin 7 → E)) (funext fun a => ending_eq ?_)
    simp [carry, Carry.count, Finset.sum_range_succ, point]
theorem runs_boolean [F : Frame] {g : Cell Srt → Val} (d : Coder E) (Y : E) (n s lo : ℕ) (w l u v) :
    Runs g (Aggregate.Registered.boolean Y n s lo w l u v) (halfSteps d n 2 1) (List.replicate (rounds (halfSteps d n 2 1)) 0)
      ((d.tape g).half (Aggregate.Registered.bool8 Y s w) n { carry Y n s w l u v [] with absorbed := [] } 0 0 >>= fun x =>
        (d.tape g).drawE >>= fun _ => pure ⟨drop lo x.1, drop 13 x.2.1, cat lo x.1 x.2.1, x.2.2⟩) := by
  rw [boolean_eq]
  exact quiet_half d _ n _ rfl _
theorem aligned_congr {σ : Type} (T : Tape σ E) (y : Layout) (n : ℕ) {a b : ℕ → Claim E} (u : E)
    (h : ∀ t, (a t).value = (b t).value ∧ (a t).bits = (b t).bits ∧ (∀ i < y.rows, y.rowOf (a t) i = y.rowOf (b t) i) ∧
      ∀ i < y.columns, y.columnOf (a t) i = y.columnOf (b t) i) : aligned T y n a u = aligned T y n b u := by
  simp only [aligned, fun t => (h t).1, fun t => (h t).2.1, fun t r => eqPt_agree (r := r) (h t).2.2.1 fun _ _ => rfl,
    fun t r => eqPt_agree (r := r) (h t).2.2.2 fun _ _ => rfl]

variable (g : HashOf c) (w : ℕ → BitVec 64) (rg : DigOf c)
theorem back_walk (hc : Suited c) (hy : y ∈ c.classes) (s₁ s₂ : DigOf c × (ℕ → E) × (ℕ → E) × E)
    (l : Grown E) (roots : ℕ → DigOf c) (h1 : roots 1 = s₁.1) (h2 : roots 2 = s₂.1) : letI := frame c
    (absorb (c.absorbed P.n (l.planes P.r (P.e - 4))) >>= fun _ =>
      walkOn g (Aggregate.Registered.trees c y P) (fun _ _ => ended) (back c y P w ⟨cat P.n s₁.2.1 s₁.2.2.1, cat (y.n + 6) s₂.2.1 s₂.2.2.1,
        s₁.2.2.2, s₂.2.2.2, l.planes P.r (P.e - 4), l.entries (P.e - 4), l.records (P.e - 4)⟩) (backSteps c y P) (backGrinds c y P) roots) =
      rest c y P g w s₁ s₂ l := by
  let _ := frame c
  obtain ⟨-, hz, hs⟩ := hc
  have hm := (hs y hy).1
  obtain ⟨v, vs, hv⟩ : ∃ v vs, y.levels = v :: vs := by
    simp only [classes3, classes1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have f3 := (class_facts c P hm hv).1.2.2.1
  have e : Aggregate.Registered.booleanSteps P.n c.el c.list = halfSteps (coderOf c) P.n 2 1 := by
    simp only [Aggregate.Registered.booleanSteps, halfSteps, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [back, backSteps, backGrinds, e, runs_boolean, rest, half_absorbed _ _ (tapeOf c g) (carry _ _ _ _ _ _ _ (c.absorbed _ _)), hv]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [show ∀ C : Carry E, C.absorbed = [c.absorbed P.n (l.planes P.r (P.e - 4))] → List.forM C.absorbed (tapeOf c g).absorb =
    absorb (c.absorbed P.n (l.planes P.r (P.e - 4))) from fun C e => by rw [e]; exact bind_pure_unit]
  swap
  · rfl
  refine bind_congr fun _ => bind_congr fun x => ?_
  rw [walk_joined c P hz hm hv g ended roots, h1, h2]
  refine congrArg (· >>= _) ?_
  simp only [openingJoined, group, List.headD_cons, List.tail_cons, show (3 : ℕ) ≠ 1 by decide, if_false]
  refine bind_congr fun _ => congrArg (· >>= _) (bind_congr fun u => congrArg (· >>= _) (aligned_congr _ _ _ _ fun t => ?_))
  unfold foldClaims secondClaims
  split
  · refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩
    · replace hi : i < y.second.n + 3 - 3 := hi
      simp only [Layout.rowOf, cat]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    · replace hi : i < y.n + 6 + 3 - (y.second.n + 3 - 3) := hi
      simp only [Layout.columnOf, cat, drop]
      split
      · rw [if_neg (by omega), Nat.add_sub_cancel_left]
      · rw [if_pos (by omega)]
  · exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem whole_walk (hc : Suited c) (hy : y ∈ c.classes) (hP : Fits y P) : letI := frame c
    (words (4 + c.hw) >>= fun m => walkOn g (Aggregate.Registered.trees c y P) (fun a roots =>
      absorb (c.absorbed P.n a.link.1) >>= fun _ => walkOn g (Aggregate.Registered.trees c y P) (fun _ _ => ended)
        (back c y P w a) (backSteps c y P) (backGrinds c y P) roots) (front c y P) (frontSteps c P) (frontGrinds c y P)
      fun i j => if i = 0 then rg j else m.getD (4 + j) 0) = check c y P g w rg := by
  let _ := frame c
  obtain ⟨-, ⟨f1, f2, f3, -⟩, -⟩ := hc.2.2 y hy
  obtain ⟨-, hn, hr, ht, -⟩ := id hP
  have r1 : Runs g (draw (Fin (P.n + 13) → E) fun p₁ => .send E fun v₁ => (P.first nine five c.nonce).map fun o => (p₁, v₁, o))
      (early c P) (0 :: c.g₂ :: List.replicate (rounds (early c P) - 2) 0) _ :=
    (Runs.draw (Decode.pi (P.n + 13) c.el) fun p₁ => Runs.send c.el fun v₁ =>
      (runs_first (coderOf c) nine five P c.g₂).map _).steps rfl (by unfold early Coins.nonce; split <;> rfl)
  have r2 : Runs g (draw (Fin (P.n + 6 + 3) → E) fun p₂ => .send E fun v₂ =>
      ground y.gr (P.Query nine five) fun d => .ret (p₂, v₂, d))
      [.draw (Decode.pi (P.n + 6 + 3) c.el), .msg c.el, .draw (Decode.word.pair (P.queryDec nine five))] [0, y.gr] _ :=
    Runs.draw _ fun p₂ => Runs.send c.el fun v₂ => Runs.ground _ f2 fun d => .ret _
  have e : frontGrinds c y P = (0 :: c.g₂ :: List.replicate (rounds (early c P) - 2) 0) ++ ([0, y.gr] ++
      ((List.replicate (rounds (P.secondSteps nine five)) 0 ++ (P.top - c.less) ::
        List.replicate (rounds (Aggregate.Registered.treeSteps c.el P.r (P.e - 4)) - 1) 0) ++ [])) := by
    rw [show rounds (P.secondSteps nine five) = P.n + 6 from
      (rounds_append (bothSteps nine five (P.n + 6)) _).trans (by rw [rounds_both]; rfl)]
    simp [frontGrinds]
  rw [check, source_words.add, LawfulMonad.bind_assoc]
  refine source_words.congr 4 fun salt hs => ?_
  simp only [sample, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun root => ?_
  rw [front, Aggregate.Registered.frontSteps, e, r1]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine draws_two (coderOf c) _ _ fun p₁ slot word e₁ => ?_
  rw [show via words c.el = (tapeOf c g).readE from (coderOf c).read_eq]
  refine bind_congr fun v₁ => bind_congr fun x => bind_congr fun pl => ?_
  rw [walk_commit, show c.root.w = c.hw from Nat.mul_one _]
  refine bind_congr fun root₂ => ?_
  rw [r2]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine draws_two (coderOf c) _ _ fun p₂ slot₂ word₂ e₂ => ?_
  rw [show via words c.el = (tapeOf c g).readE from (coderOf c).read_eq]
  refine bind_congr fun v₂ => ?_
  simp only [folds, Pub.queryDec, via_pair (source_bare g), LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun _ => ?_
  rw [via, show (Decode.pi P.tq Decode.word).w = P.tq from Nat.mul_one _, LawfulMonad.bind_assoc]
  refine (source_bare g).congr _ fun q hq => ?_
  rw [pure_bind, rd_words]
  refine Eq.trans (bind_congr fun γ => ?_) (drawOf_eq (coderOf c) nine _)
  refine Eq.trans (bind_congr fun γ' => ?_) (drawOf_eq (coderOf c) five _)
  have ex : (q.map fun v => position v.val) = List.ofFn fun i : Fin P.tq => position (q.getD i 0).val :=
    List.ext_getElem (by simp [hq]) fun i h1 h2 => by simp [List.getElem?_eq_getElem (show i < q.length by simpa using h1)]
  rw [walk_read, ← distinct_ofFn, ← ex, opened]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun rows => bind_congr fun sibs => ?_
  have hx : ∀ i : Fin P.tq, position (q.getD i 0).val = (q.map fun v => position v.val).getD i 0 := fun i => by
    simp [List.getElem?_eq_getElem (i.2.trans_eq hq.symm)]
  have r3 := Runs.bind (quiet_second (g := g) (coderOf c) nine five P (mid nine five P x pl)
    ⟨q.map fun v => position v.val, nine.draw γ, five.draw γ', rows, sibs⟩ (fun i : Fin P.tq => q.getD i 0, γ, γ')
    (fun i j => ((((rowsAt (distinct (q.map fun v => position v.val)) 136 rows).lookup
      (position (q.getD i 0).val)).getD []).getD j 0).val) rfl rfl (fun i => funext fun j => by
        rw [lookup_rows 136 _ _ _ (by
          rw [distinct, mem_sort, List.mem_toFinset, ex]; exact List.mem_ofFn.2 ⟨i, rfl⟩), hx]
        rfl) hx)
    (ss₂ := Aggregate.Registered.treeSteps c.el P.r (P.e - 4)) (gs₂ := (P.top - c.less) ::
      List.replicate (rounds (Aggregate.Registered.treeSteps c.el P.r (P.e - 4)) - 1) 0)
    fun u => runs_trees (g := g) (coderOf c) (P.rows nine five u) (hr ▸ f1 : 3 ≤ P.r) (ht ▸ f3 : P.top - c.less ≠ 0)
  rw [← List.append_nil (P.secondSteps nine five ++ _)]
  refine (bind_congr fun _ => r3 ..).trans ?_
  simp only [LawfulMonad.bind_assoc, pure_bind, walk_done, trees_eq]
  refine need_step fun t => need_step fun low => need_step fun high => ?_
  rw [Soft.need_and_bind, Soft.need_comm]
  refine treesFrom_congr _ _ _ _ _ fun l hl => ?_
  rw [Soft.need_and_bind, ← Soft.need_last]
  refine Soft.need_congr_bind ?_ fun _ => ?_
  · rw [Ends, show l.V = sumsOf P low high from hl]
    rfl
  · rw [e₁, e₂, show cat (P.n + 6) slot₂ word₂ = cat (y.n + 6) slot₂ word₂ by rw [hn]]
    refine (walk_done ..).trans (back_walk c g w hc hy (digOf root, slot, word, v₁) (digOf root₂, slot₂, word₂, v₂) l _ ?_ ?_)
    · rw [Function.update_of_ne (by decide)]
      funext j
      simp [digOf, List.getD_eq_getElem?_getD, List.getElem?_append_right, hs]
    · exact Function.update_self ..

theorem tracks_two [F : Frame] (g : Cell Srt → Val) {A : Type} (p : Plan) (n : ℕ) (q : Iop F.Row A) (k : A → Iop F.Row Unit)
    (ss gs ss' gs') (roots : List Word → ℕ → Aggregate.Flat3.Dig) (ab : A → List Word) (h1 : 1 ≤ n) (h2 : ∀ a, ab a ≠ []) (i1 : Inside p q)
    (i2 : ∀ a, Inside p (k a)) (f1 : Fine true ss gs) (f2 : Fine true ss' gs') {s : St} {t : Tx} (h : Like s t) :
    (words n >>= fun m => walkOn g p (fun a r => absorb (ab a) >>= fun _ => walkOn g p (fun _ _ => ended) (k a) ss' gs' r)
      q ss gs (roots m)).Passes s ↔ (on g (Aggregate.Flat3.recv n >>= fun m => playOn p (fun a r =>
        Aggregate.Flat3.absorb (ab a) >>= fun _ => playOn p (fun _ _ t => Aggregate.Flat3.need (t.rest = []) t) (k a) ss' gs' r)
        q ss gs (roots m)) t).isSome := by
  refine Tracks.passes (S := Like) (R := Eq) (tracks_bind g (tracks_words g _ h) ?_)
  rintro m _ s t rfl ⟨e, f⟩
  refine tracks_walk g (climbs g) _ (fun a roots s t e => ?_) _ _ _ _ true s t i1 f1 (fun _ => f (.inl h1)) e
  refine tracks_bind g (tracks_absorb g _ e) ?_
  rintro _ _ s t - ⟨e, f⟩
  exact tracks_walk g (climbs g) _ (fun _ _ _ _ e => tracks_ended g e) _ _ _ _ true s t (i2 a) f2 (fun _ => f (.inl (h2 a))) e
theorem check_passes (hc : Suited c) (hy : y ∈ c.classes) (hP : Fits y P) {s : StOf c} {t : Tx (F := frame c)}
    (h : Like (F := frame c) s t) :
    (check c y P g w rg).Passes s ↔ (on (F := frame c) g (Aggregate.Registered.run c y P w rg) t).isSome := by
  obtain ⟨-, ⟨-, -, -, f1, f2⟩, -⟩ := hc.2.2 y hy
  obtain ⟨e1, e2, e3, e4⟩ := steps_full c hP
  rw [← e1, ← e2] at f1
  rw [← e3, ← e4] at f2
  rw [← whole_walk c g w rg hc hy hP]
  exact tracks_two (F := frame c) g _ _ (front c y P) (back c y P w) _ _ _ _ (fun m i j => if i = 0 then rg j else m.getD (4 + j) 0)
    (fun a => c.absorbed P.n a.link.1) (by omega) (fun _ => List.cons_ne_nil _ _)
    (inside_first (Aggregate.Registered.keeps_whole hc.1 hy hP w))
    (fun a => inside_of_keeps (Aggregate.Registered.keeps_back hc.1 hy w a)) (fine_of _ _ _ f1) (fine_of _ _ _ f2) h
theorem check_length (hc : Suited c) (hy : y ∈ c.classes) (hP : Fits y P) {s : StOf c}
    (h : (check c y P g w rg).Passes s) : (St.rest (F := frame c) s).length ≤ most c.d c.hw y := by
  let _ := frame c
  obtain ⟨-, -, h1, h3⟩ := hc.2.2 y hy
  obtain ⟨e1, e2, e3, e4⟩ := steps_full c hP
  obtain ⟨x, o⟩ := Option.isSome_iff_exists.1 ((check_passes c g w rg hc hy hP
    (t := ⟨s.link, s.rest, fun _ _ => none, fun _ => none⟩) ⟨rfl, rfl⟩).1 h)
  have hp : ∀ i < (Aggregate.Registered.trees c y P).trees,
      2 * (Aggregate.Registered.trees c y P).queries i ≤ 2 ^ (Aggregate.Registered.trees c y P).depth i := fun i hi => by
    have := h1 i hi
    simp only [Aggregate.Registered.trees, hP.2.2.2.2] at this ⊢
    exact this
  have hs : P.slots ≤ 2 ^ y.n := hP.2.1 ▸ hP.1.2.2.1
  have wd := treeWords_mono (hw := c.hw) (p := Aggregate.Registered.trees c y P) (p' := Aggregate.Registered.trees c y (full y))
    rfl rfl (by simp only [Aggregate.Registered.trees, hP.2.2.2.2]; rfl) (fun i => by
      show ite _ _ (ite _ _ _) ≤ ite _ _ (ite _ _ _)
      split_ifs
      exacts [le_rfl, Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hs _) _), le_rfl, le_rfl, le_rfl]) 0
  have a := fun roots => takes_on (g := g) hp (k := back c y P w) (q := front c y P) (ss := frontSteps c P)
    (gs := frontGrinds c y P) (roots := roots) (n := messageWords (backSteps c y P) + nonceWords (backGrinds c y P))
    (next := fun a r => Aggregate.Flat3.absorb (c.absorbed P.n a.link.1) >>= fun _ => playOn (Aggregate.Registered.trees c y P)
      (fun _ _ t => Aggregate.Flat3.need (t.rest = []) t) (back c y P w a) (backSteps c y P) (backGrinds c y P) r)
    (fun a r _ _ _ hK hn => ((Takes.absorb _).bind fun _ => takes_on (g := g) hp (k := fun u => .done (some u)) (n := 0)
      (fun _ _ _ _ _ _ _ => takes_end.mono (Nat.zero_le _)) (by rwa [Aggregate.Flat3.andThen_done]) hn).mono (by omega))
    (Aggregate.Registered.keeps_whole hc.1 hy hP w) (show 2 ≤ 3 + _ by omega)
  have e := ((Takes.recv (g := g) (4 + c.hw)).bind fun m => a _) _ x.1 x.2 o
  have z : x.2.rest = [] := (emptied_bind fun _ => emptied_on _ (fun _ _ => emptied_bind fun _ =>
    emptied_on _ (fun _ _ => emptied_end) _ _ _ _) _ _ _ _) _ x.1 x.2 o
  rw [z, e1, e2, e3, e4] at e
  refine e.trans (le_trans ?_ h3)
  show 0 + (_ + (_ + (_ + treeWords c.hw _ 0))) ≤ _
  omega

theorem mem_classes {b : ℕ} {y : Sys × Bool} (hy : c.systems.lookup b = some y) : y.1 ∈ c.classes := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hy
  obtain ⟨x, hx, m⟩ := List.mem_flatMap.1 (show (b, y) ∈ c.systems by rw [e]; simp)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hx
theorem plain_listed (y : Sys) (P : Pub) (w) (rg : DigOf c) : PlainAct (F := frame c) (Aggregate.Registered.run c y P w rg) :=
  letI := frame c
  (PlainAct.recv _).bind fun _ => PlainAct.playOn _ (fun _ _ => (PlainAct.absorb _).bind fun _ =>
    PlainAct.playOn _ (fun _ _ t => PlainAct.need _ t) _ _ _ _) _ _ _ _

variable (G : Aggregate.Registered.In c → Val) (v : Aggregate.Registered.Claim) (cb π : List Word)
/-- The known words, the hash under the two keys, and the first state of the check of v under the header cb. -/
def knownOf : List Word := v.known ((cb.drop 1).take (8 + c.hw))
@[inherit_doc knownOf]
def hashOf : HashOf c := G ∘ Aggregate.Outer.twoKeys (T := Srt (F := frame c))
  (cv (G (none, .round (Aggregate.Registered.byte c v) 0 0 (cut (knownOf c v cb))))) fun j => cb.getD (1 + j) 0
@[inherit_doc knownOf]
def startOf : StOf c := St.mk (F := frame c) (Aggregate.Flat3.Link.mk (F := frame c) (Aggregate.Registered.byte c v) none 0
  (knownOf c v cb)) 0 π
theorem accepts_iff (hc : Suited c) {y : Sys × Bool} (hy : c.systems.lookup (Aggregate.Registered.byte c v).val = some y)
    (hP : Fits y.1 (pubOf y #v.signers v.index v.ct)) (id : Fin 8 → Word) :
    Accepts G (Aggregate.Registered.checked c id v (cb, π)) ↔
      (Aggregate.Registered.Tests c v cb ∧ cv (G (none, .keys (cut (1 :: cb)))) = id) ∧
        (check c y.1 (pubOf y #v.signers v.index v.ct) (hashOf c G v cb) (MessageClaim.sw v.message)
          fun j => cb.getD (9 + j) 0).Passes (startOf c v cb π) := by
  rw [check_passes c _ _ _ hc (mem_classes c hy) hP (t := Aggregate.Flat3.Tx.mk (F := frame c) (Aggregate.Flat3.Link.mk
    (F := frame c) (Aggregate.Registered.byte c v) none 0 (knownOf c v cb)) π (fun _ _ => none) fun _ => none) ⟨rfl, rfl⟩,
    Aggregate.Registered.checked, hy]
  show Leaves _root_.id (Prog.via _ (ite _ _ _)) ↔ _
  split
  · rw [and_iff_right ‹_›]
    exact leaves_iff _ G (plain_listed c _ _ _ _ _)
  · exact iff_of_false _root_.id fun h => ‹¬ _› h.1

end Refine.Flat203.Reg
