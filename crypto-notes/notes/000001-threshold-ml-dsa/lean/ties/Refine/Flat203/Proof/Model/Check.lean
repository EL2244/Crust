import Refine.Flat203.Proof.Model.Boolean
import Refine.Flat203.Proof.Model.Climb
import Refine.Flat203.Proof.Model.Link
import Refine.Flat203.Proof.Model.Open
import Aggregate.Half.Proof.Sound
/-! # The check in the order of the code passes exactly if the model's check accepts -/
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Fields (K E4)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Flat (cat Digested)
open Refine.Flat.Soft (Tracks)

/-! ## Steps -/

/-- Whether a step is a message, and its words. -/
def shapeOf : Step → Bool × ℕ
  | .msg d => (true, d.w)
  | .draw d => (false, d.w)
/-- The test Fine on shapes. -/
def fine : Bool → List (Bool × ℕ) → List ℕ → Bool
  | _, [], _ => true
  | f, (true, w) :: ss, gs => fine (f || decide (1 ≤ w)) ss gs
  | _, (false, _) :: _, [] => true
  | f, (false, w) :: ss, b :: gs => (f || decide (b ≠ 0)) && decide (1 ≤ w) && fine false ss gs
theorem fine_of : ∀ (ss : List Step) f gs, fine f (ss.map shapeOf) gs = true → Fine f ss gs
  | [], _, _, _ => by unfold Fine; trivial
  | .msg _ :: ss, _, _, h => by unfold Fine; exact fine_of ss _ _ h
  | .draw _ :: _, _, [], _ => by unfold Fine; trivial
  | .draw d :: ss, f, b :: gs, h => by
    simp only [List.map_cons, shapeOf, fine, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    unfold Fine
    exact ⟨h.1.1, h.1.2, fine_of ss _ _ h.2⟩
theorem inside_after {Row S T : Type} {p : Plan} {k : S → Iop Row T} (h : ∀ x, Inside p (k x)) :
    ∀ q : Prot S, Inside p (.after q k)
  | .done none => trivial
  | .done (some x) => h x
  | .send _ c => fun m => inside_after h (c m)
  | .chal _ _ c => fun m => inside_after h (c m)
theorem many_add {σ A B : Type} [Zero A] (a : Soft σ A) (m : ℕ) : ∀ (n : ℕ) (k : (ℕ → A) → Soft σ B),
    (many a (m + n) >>= k) = many a m >>= fun x => many a n >>= fun y => k (cat m x y) := by
  have z : ∀ (m : ℕ) {k k' : (ℕ → A) → Soft σ B}, (∀ x : ℕ → A, (∀ i, m ≤ i → x i = 0) → k x = k' x) →
      (many a m >>= k) = many a m >>= k' := fun m => by
    induction m with
    | zero => intro k k' h; rw [Flat.many, pure_bind, pure_bind, h 0 fun _ _ => rfl]
    | succ m ih =>
      intro k k' h
      simp only [Flat.many, LawfulMonad.bind_assoc, pure_bind]
      exact ih fun x hx => bind_congr fun y => h _ fun i hi => by
        rw [Function.update_of_ne (by omega)]; exact hx i (by omega)
  intro n
  induction n with
  | zero =>
    intro k
    simp only [Flat.many, pure_bind]
    exact z m fun x hx => congrArg k (funext fun i => by unfold cat; split; exacts [rfl, hx i (by omega)])
  | succ n ih =>
    intro k
    rw [← Nat.add_assoc, Flat.many, LawfulMonad.bind_assoc, ih]
    simp only [Flat.many, LawfulMonad.bind_assoc, pure_bind]
    refine bind_congr fun x => bind_congr fun y => bind_congr fun v => congrArg k (funext fun i => ?_)
    unfold cat
    by_cases e : i = m + n
    · subst e; simp
    · rw [Function.update_of_ne e]
      split
      · rfl
      · rw [Function.update_of_ne (by omega)]
theorem linkFrom_congr {σ E B : Type} [Field E] [Fintype E] (T : Tape σ E) (d r w b : ℕ) (V) {k k' : Linked E → Soft σ B}
    (h : ∀ l, l.V = V → k l = k' l) : (linkFrom T d r w b V >>= k) = linkFrom T d r w b V >>= k' := by
  simp only [linkFrom, LawfulMonad.bind_assoc, pure_bind]
  exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => h _ rfl

variable (g : Cell Srt → Val) {b : ℕ} {y : Sys}
theorem tracks_finished {s : St} {t : Tx} (h : Like s t) :
    Tracks Like Eq (finished s) (on g (fun t => need (t.rest = []) t) t) := by
  show Tracks _ _ (Flat.Soft.need _ s) (on g (need _) t)
  rw [on_need, h.2, Flat.Soft.need]
  split
  · exact ⟨_, _, _, rfl, id, rfl, h⟩
  · exact Tracks.none
theorem first_eq {B : Type} (n wb : ℕ) (k : Dig × (ℕ → E4) × (ℕ → E4) × E4 → Soft St B) : (sampled g n wb >>= k) =
    words 10 >>= fun w => many (tapeThree g).drawE n >>= fun slot => many (tapeThree g).drawE wb >>= fun word =>
      (tapeThree g).readE >>= fun v => k (fun j => w.getD (4 + j) 0, slot, word, v) := by
  simp only [sampled, LawfulMonad.bind_assoc, pure_bind]
  rw [show (10 : ℕ) = 4 + 6 from rfl, source_words.add, LawfulMonad.bind_assoc]
  refine source_words.congr 4 fun x hx => ?_
  rw [LawfulMonad.bind_assoc]
  refine bind_congr fun r => ?_
  rw [pure_bind, show digOf r = fun j => (x ++ r).getD (4 + j.val) 0 from funext fun j => by
    simp [digOf, List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]]

/-! ## The whole form -/

theorem whole_facts : ∀ x ∈ systems, 3 ≤ x.2.r ∧
    fine true (x.2.before.map shapeOf) (firstGrinds nine five (digestOf x.2 0 0 (fun _ => []) 0 [])) = true ∧
    fine true (x.2.after.map shapeOf) (secondGrinds (Aggregate.Flat.pub (x.2.n, x.2.r, []) 0 (fun _ => []) 0) ++
      openGrinds x.2) = true := by
  decide +kernel

section
variable (S : Digested)
/-- The first two tests, and what the model's link reads. -/
def wholeTail (x : Points F9 G5) (V : ℕ → ℕ → ℕ) : Prot (Aggregate.Flat.Sums F9 G5) :=
  let w := S.weight nine x.rho x.xs x.xu
  check (rowsF nine S x (⟨V, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, id⟩ : Linked E4) = wholeRing S x w) <|
  check (sideG five S x * rowsG nine five S x (⟨V, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, id⟩ : Linked E4) = x.claim') <|
  ret ⟨V, w, x.xs, x.xu, x.ys, x.yu, x.yg⟩
theorem link_steps : linkSteps nine five S =
    .draw (Decode.word.pair ((Decode.pi (nine.d + five.d) el).pair (Decode.pi S.r el))) ::
      linkRest coderFour S.r S.wide ((els S.n).pair (els 4)) := by
  simp only [linkSteps, linkRest, Aggregate.Bottom.bottomSteps, Aggregate.Bottom.fourSteps, leavesSteps, List.append_assoc, List.cons_append, List.nil_append]
  rfl
theorem runs_first (hr : 3 ≤ S.r) : Runs g (first nine five S) (firstSteps nine five S) (firstGrinds nine five S)
    (many (tapeThree g).drawE (S.n + 13) >>= fun pt => (tapeThree g).readE >>= fun v =>
      heldFront (tapeThree g) nine five true S 11 0 12 >>= fun o => Flat.Soft.need (WholeTests nine five true S o.1 o.2) >>= fun _ =>
      many (tapeThree g).drawE S.n >>= fun cs => many (tapeThree g).drawE 4 >>= fun cw =>
      pure ⟨o.2.planes S.r S.high, Flat.onMu S cs cw, pt, v⟩) := by
  refine ((Runs.draw (els (S.n + 13)) fun pt => Runs.send el fun v =>
    (runs_primes coderFour nine five S.n S.r (b := 11) (by decide) (shownAt five S) (tail := wholeTail S)
      fun x V => .check (.check (.ret _))).bind fun o =>
    (runs_link coderFour nine.d five.d hr S.wide (n := 12) (by decide) o.V (S.power nine five o) ((els S.n).pair (els 4))
      _).map _).steps ?_ ?_).congr ?_
  · rw [firstSteps, link_steps]
    rfl
  · rw [firstGrinds, link_steps]
    rfl
  · refine coderFour.draws_eq _ fun pt => ?_
    rw [show via words el = (tapeThree g).readE from coderFour.read_eq, heldFront]
    simp only [LawfulMonad.bind_assoc, pure_bind, if_true]
    refine bind_congr fun v => bind_congr fun x => ?_
    rw [show (tapeThree g).link _ _ _ _ true = _ from link_eq coderFour _ _ _ _, LawfulMonad.bind_assoc]
    refine bind_congr fun w => ?_
    rw [Soft.need_and_bind, Soft.need_comm]
    refine linkFrom_congr _ _ _ _ _ _ fun l hl => ?_
    rw [Soft.need_and_bind, via_pair (source_bare g)]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    refine Soft.need_congr_bind ?_ fun _ => coderFour.draws_eq _ fun cs => coderFour.draws_eq _ fun cw => rfl
    simp only [WholeTests, Tests, rowsF, rowsG, Flat.sums, hl, and_assoc, forall_const]
theorem middle_congr {T M : Type} {B : Bool8 K E4} {n ro skip sum sum' moved moved'}
    {next next' : (rt zo zt zy : ℕ → E4) → (Fin 4 → E4) → E4 → M → Prot T} (h1 : sum = sum') (h2 : moved = moved')
    (h3 : next = next') : Aggregate.Flat.middle B n ro skip sum moved next = Aggregate.Flat.middle B n ro skip sum' moved' next' := by
  rw [h1, h2, h3]
theorem ending_congr {T : Type} {B : Bool8 K E4} {n D zo sum sum' wt msg msg'} {coin : E4 × E4 → E4} {out : (ℕ → E4) → E4 → T}
    (h1 : sum = sum') (h2 : msg = msg') :
    Aggregate.Flat.ending B n D zo sum wt msg coin out = Aggregate.Flat.ending B n D zo sum' wt msg' coin out := by
  rw [h1, h2]
theorem steps_congr {S' : Digested} (hn : S.n = S'.n) (hr : S.r = S'.r) : firstSteps nine five S = firstSteps nine five S' ∧
    firstGrinds nine five S = firstGrinds nine five S' ∧ secondSteps S.toPub = secondSteps S'.toPub := by
  obtain ⟨⟨n, r, _, _, _, _⟩, _, _, _⟩ := S
  obtain ⟨⟨n', r', _, _, _, _⟩, _, _, _⟩ := S'
  cases hn
  cases hr
  exact ⟨rfl, rfl, rfl⟩
theorem second_eq (lo : ℕ) (c : Carried) : second S.toPub lo c = halfProt (constants S Fields.Y) S.n
    (wholeCarry S c.planes c.mu (some (c.point, c.value)) [] Fields.Y) fun zo p v => ⟨drop lo zo, drop 13 p, cat lo zo p, v⟩ := by
  rw [second, halfProt]
  refine congrArg (draw (Fin (S.n + 7) → E4)) (funext fun r => congrArg (Prot.send (Fin 63 → E4)) (funext fun gs =>
    congrArg (draw (E4 × (Fin 3 → E4))) (funext fun zu => ?_)))
  refine middle_congr ?_ ?_ ?_
  · simp [wholeCarry, Carry.count, Finset.sum_range_succ, point]
  · funext q m
    simp [wholeCarry, Carry.count, Finset.sum_range_succ, point]
  · funext rt zo zt zy f cb mv
    rw [closing]
    refine congrArg (draw (Fin 8 → E4)) (funext fun a => ?_)
    refine ending_congr ?_ ?_
    · simp [wholeCarry, Carry.count, Finset.sum_range_succ, point]
    · funext q x
      simp [wholeCarry]
theorem second_steps : secondSteps S.toPub = halfSteps coderFour S.n 3 2 := by
  simp only [secondSteps, halfSteps, List.append_assoc, List.cons_append, List.nil_append]
  rfl
theorem runs_second (lo : ℕ) (c : Carried) : Runs g (second S.toPub lo c) (secondSteps S.toPub) (secondGrinds S.toPub)
    ((tapeThree g).half (constants S Fields.Y) S.n (wholeCarry S c.planes c.mu (some (c.point, c.value)) [] Fields.Y) 0 0 >>=
      fun x => (tapeThree g).drawE >>= fun _ => pure ⟨drop lo x.1, drop 13 x.2.1, cat lo x.1 x.2.1, x.2.2⟩) := by
  rw [second_eq, secondGrinds, second_steps]
  exact quiet_half coderFour (constants S Fields.Y) S.n _ rfl _
end

theorem whole_walk (hm : (b, y) ∈ systems) {S : Digested} (h : Fits S y) (hr : S.r = y.r) :
    (words 10 >>= fun w => walkOn g (y.trees S.s) (fun a _ => pure a) (.after (first nine five S) fun c => .done (some c))
      y.before (firstGrinds nine five S) (fun _ j => w.getD (4 + j) 0) >>= fun c => absorb (absorbed S.n c) >>= fun _ =>
      walkOn g (y.trees S.s) (fun a _ => pure a) (rest y S c) y.after (secondGrinds S.toPub ++ openGrinds y)
        (fun _ j => w.getD (4 + j) 0) >>= fun _ => finished) = checkWhole g y S := by
  obtain ⟨-, hn, -, hs⟩ := h
  have h3 : 3 ≤ S.r := hr ▸ (whole_facts _ hm).1
  obtain ⟨e1, -, e2⟩ := steps_congr (digestOf y 0 0 (fun _ => []) 0 []) hn.symm hr.symm
  replace e1 : y.before = firstSteps nine five S ++ [] := e1.trans (List.append_nil _).symm
  replace e2 : y.after = secondSteps S.toPub ++ openSteps y := congrArg (· ++ openSteps y) e2
  rw [checkWhole, first_eq]
  refine bind_congr fun w => ?_
  rw [e1, ← List.append_nil (firstGrinds _ _ _), runs_first g S h3]
  simp only [walk_done, LawfulMonad.bind_assoc, pure_bind, many_add]
  refine bind_congr fun slot => bind_congr fun word => bind_congr fun v => bind_congr fun o => ?_
  rw [← Soft.need_last]
  refine bind_congr fun _ => ?_
  simp only [restWhole, wholeBoolean, show ∀ x, (tapeThree g).grindSub x = pure () from fun _ => rfl, LawfulMonad.bind_assoc,
    pure_bind]
  refine bind_congr fun cs => bind_congr fun cw => ?_
  rw [half_absorbed, LawfulMonad.bind_assoc, rest, e2, runs_second]
  rw [show List.forM (wholeCarry S _ _ _ [linkWords S.n 7168 10 (o.2.planes S.r S.high), linkWords S.n 8176 4 (Flat.onMu S cs cw)]
      Fields.Y).absorbed (tapeThree g).absorb = absorb (absorbed S.n ⟨o.2.planes S.r S.high, Flat.onMu S cs cw, cat S.n slot word, v⟩) from by
    show (absorb _ >>= fun _ => absorb _ >>= fun _ => pure ()) = _
    rw [bind_pure_unit, absorb_add]
    simp [absorbed, linkWords]]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun c => ?_
  have := walk_whole g (pure ()) (fun _ j => w.getD (4 + j) 0) (r₀ := rounds y.before +
    rounds (secondSteps (Aggregate.Flat.pub (y.n, y.r, []) 0 (fun _ => []) 0))) hm hs c.1 c.2.1 c.2.2
  rw [← LawfulMonad.bind_assoc]
  exact (congrArg (· >>= _) this).trans (by rw [bind_pure_unit])

theorem checkWhole_iff (hm : (b, y) ∈ systems) {S : Digested} (h : Fits S y) (hr : S.r = y.r) {s : St} {t : Tx}
    (e : Like s t) : (checkWhole g y S).Passes s ↔ (on g (run y S) t).isSome := by
  obtain ⟨-, f1, f2⟩ := whole_facts _ hm
  obtain ⟨-, e1, e2⟩ := steps_congr (digestOf y 0 0 (fun _ => []) 0 []) h.2.1.symm hr.symm
  rw [← whole_walk g hm h hr]
  refine Tracks.passes (S := Like) (R := Eq) (tracks_bind g (tracks_words g 10 e) ?_)
  rintro w _ s t rfl ⟨e, f⟩
  refine tracks_bind g (tracks_walk g (climbs g) _ (fun _ _ _ _ e => Tracks.pure rfl e) _ _ _ _ true s t
    (inside_after (fun _ => by unfold Inside; trivial) _) (e1 ▸ fine_of _ _ _ f1) (fun _ => f (.inl (by decide))) e) ?_
  rintro c _ s t rfl e
  refine tracks_bind g (tracks_absorb g _ e) ?_
  rintro _ _ s t - ⟨e, f⟩
  refine tracks_bind g (tracks_walk g (climbs g) _ (fun _ _ _ _ e => Tracks.pure rfl e) _ _ _ _ true s t
    (inside_after (fun c => inside_of_keeps (keeps_opening y S.s _ c)) _) ?_ (fun _ => f (.inl (by simp [absorbed]))) e) ?_
  · rw [secondGrinds, ← e2]
    exact fine_of _ _ _ f2
  · rintro _ _ s t - e
    exact tracks_finished g e

/-! ## The half form -/

theorem half_facts : ∀ x ∈ Aggregate.Half.systems, 4 ≤ x.2.r ∧
    fine true ((Aggregate.Half.before x.2 ++ Aggregate.Half.openSteps x.2).map shapeOf)
      (firstGrinds nine five (digestOf x.2 0 0 (fun _ => []) 0 []) ++ Aggregate.Half.openGrinds x.2) = true := by
  decide +kernel

section
variable (H : Aggregate.Half.Data)
/-- The first two tests, and what the model's link reads. -/
def halfTail (x : Points F9 G5) (V : ℕ → ℕ → ℕ) : Prot (Aggregate.Flat.Sums F9 G5) :=
  check (rowsF nine H.toDigested x (⟨V, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, id⟩ : Linked E4) = halfRing H x) <|
  check (sideG five H.toDigested x * rowsG nine five H.toDigested x (⟨V, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, id⟩ : Linked E4) =
    x.claim') <|
  ret ⟨V, halfWeight H x, x.xs, x.xu, x.ys, x.yu, x.yg⟩
/-- The two claims of the opening. -/
def halfClaims (slot word : ℕ → E4) (v : E4) (l : Linked E4) (t : ℕ) : Claim E4 :=
  if t = 0 then ⟨slot, word, fun b => algebraMap K E4 (Fields.word (2 ^ b)), v⟩
  else ⟨cat (H.r - 4) (drop 4 l.bits.row) l.bits.word, cat 4 l.bits.row (drop H.high l.bits.word), eqv 6 l.bits.bit, l.bits.value⟩
theorem half_link_steps : (linkSteps nine five H.toDigested).dropLast ++ [.draw two4] =
    .draw (Decode.word.pair ((Decode.pi (nine.d + five.d) el).pair (Decode.pi H.r el))) ::
      linkRest coderFour H.r H.wide el := by
  rw [link_steps, linkRest, linkRest, leavesSteps, leavesSteps]
  simp only [← List.cons_append, ← List.append_assoc]
  rw [List.dropLast_append_of_ne_nil (by simp), List.append_assoc]
  rfl
theorem half_rounds : rounds (linkSteps nine five H.toDigested) - 1 = rounds (linkRest coderFour H.r H.wide el) := by
  rw [link_steps, linkRest, linkRest, leavesSteps, leavesSteps]
  simp only [WordReading.rounds, rounds_append, Nat.add_sub_cancel]
theorem ground_bind {S T C : Type} [Fintype C] [Nonempty C] (n : ℕ) (k : C → Prot S) (q : S → Prot T) :
    (ground n C k).bind q = ground n C fun c => (k c).bind q :=
  congrArg (Prot.chal _ _) (funext fun c => by
    show (check _ _).bind q = check _ _
    unfold check
    split <;> rfl)
theorem claim_cat {n : ℕ} (hn : n = y.n) (hl : y.lo ≤ y.n) (slot word bits : ℕ → E4) (v : E4) :
    Aggregate.Half.claim y (cat n slot word) (drop n (cat n slot word)) bits v = Aggregate.Half.claim y slot word bits v := by
  subst hn
  rw [show drop y.n (cat y.n slot word) = word from funext fun i => by simp [drop, cat]]
  unfold Aggregate.Half.claim
  congr 1
  · funext j
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i < 3 + (y.n - y.lo) := mem_range.1 hi
    rw [show cat 3 (drop 7 word) (drop y.lo (cat y.n slot word)) i = cat 3 (drop 7 word) (drop y.lo slot) i by
      unfold cat drop
      split
      · rfl
      · exact if_pos (by omega)]
  · funext i
    unfold cat
    split
    · exact if_pos (by omega)
    · rfl
theorem runs_front (hr : 3 ≤ H.r) : Runs g (H.front nine five y) (H.steps nine five) (H.grinds nine five)
    (many (tapeThree g).drawE (H.n + 10) >>= fun pt => (tapeThree g).readE >>= fun v =>
      heldFront (tapeThree g) nine five true H.toDigested 11 0 12 >>= fun o => Flat.Soft.need (HalfTests H o.1 o.2) >>= fun _ =>
      (tapeThree g).drawE >>= fun u => pure (fun t => let c := halfClaims H pt (drop H.n pt) v o.2 t
        Aggregate.Half.claim y c.slot c.word c.bits c.value, u)) := by
  rw [Aggregate.Half.Data.front]
  simp only [← ground_bind]
  refine ((Runs.draw (els (H.n + 10)) fun pt => Runs.send el fun v =>
    (runs_primes coderFour nine five H.n H.r (b := 11) (by decide) (shownAt five H.toDigested) (tail := halfTail H)
      fun x V => .check (.check (.ret _))).bind fun o =>
    (runs_link coderFour nine.d five.d hr H.wide (n := 12) (by decide) o.V (H.power nine five o) el _).map _).steps ?_ ?_).congr ?_
  · rw [Aggregate.Half.Data.steps, List.append_assoc, half_link_steps]
    rfl
  · rw [Aggregate.Half.Data.grinds, firstGrinds, half_rounds]
    rfl
  · refine coderFour.draws_eq _ fun pt => ?_
    rw [show via words el = (tapeThree g).readE from coderFour.read_eq, heldFront]
    simp only [LawfulMonad.bind_assoc, pure_bind, if_true]
    refine bind_congr fun v => bind_congr fun x => ?_
    rw [show (tapeThree g).link _ _ _ _ true = _ from link_eq coderFour _ _ _ _, LawfulMonad.bind_assoc]
    refine bind_congr fun w => ?_
    rw [Soft.need_and_bind, Soft.need_comm]
    refine linkFrom_congr _ _ _ _ _ _ fun l hl => ?_
    rw [Soft.need_and_bind, show via (bare g) el = (tapeThree g).drawE from coderFour.draw_eq]
    refine Soft.need_congr_bind ?_ fun _ => bind_congr fun u => congrArg pure (Prod.ext (funext fun t => ?_) rfl)
    · simp only [HalfTests, Tests, rowsF, rowsG, Flat.sums, hl, and_assoc, forall_const]
    · fin_cases t <;> rfl
end

theorem half_walk (hm : (b, y) ∈ Aggregate.Half.systems) {H : Aggregate.Half.Data} (h : Fits H.toDigested y) (hr : H.r = y.r) :
    (words 10 >>= fun w => walkOn g (Aggregate.Half.trees y H.s) (fun a _ => pure a) (Aggregate.Half.whole y H)
      (Aggregate.Half.before y ++ Aggregate.Half.openSteps y) (H.grinds nine five ++ Aggregate.Half.openGrinds y)
      (fun _ j => w.getD (4 + j) 0) >>= fun _ => finished) = checkHalf g y H := by
  obtain ⟨-, hn, hl, hs⟩ := h
  have h4 : 4 ≤ H.r := hr ▸ (half_facts _ hm).1
  have e : Aggregate.Half.before y = H.steps nine five := by
    obtain ⟨⟨⟨n, r, _, _, _, _⟩, _, _, _⟩, _, _⟩ := H
    cases hn
    cases hr
    rfl
  rw [checkHalf, first_eq]
  refine bind_congr fun w => ?_
  rw [e, Aggregate.Half.whole, runs_front g H (by omega)]
  simp only [LawfulMonad.bind_assoc, pure_bind, many_add]
  refine bind_congr fun slot => bind_congr fun word => bind_congr fun v => bind_congr fun o => ?_
  rw [← Soft.need_last]
  refine bind_congr fun _ => ?_
  have := walk_half g (pure ()) (fun _ j => w.getD (4 + j) 0) (r₀ := rounds (Aggregate.Half.before y)) hm hs
    (halfClaims H slot word v o.2)
  rw [← LawfulMonad.bind_assoc, show (fun t : Fin 2 => Aggregate.Half.claim y
      (halfClaims H (cat H.n slot word) (drop H.n (cat H.n slot word)) v o.2 t).slot
      (halfClaims H (cat H.n slot word) (drop H.n (cat H.n slot word)) v o.2 t).word
      (halfClaims H (cat H.n slot word) (drop H.n (cat H.n slot word)) v o.2 t).bits
      (halfClaims H (cat H.n slot word) (drop H.n (cat H.n slot word)) v o.2 t).value) = fun t : Fin 2 => Aggregate.Half.claim y
      (halfClaims H slot word v o.2 t).slot (halfClaims H slot word v o.2 t).word (halfClaims H slot word v o.2 t).bits
      (halfClaims H slot word v o.2 t).value from funext fun t => by
    fin_cases t
    exacts [claim_cat hn hl _ _ _ _, rfl]]
  exact (congrArg (· >>= _) this).trans (by rw [bind_pure_unit]; rfl)

theorem checkHalf_iff (hm : (b, y) ∈ Aggregate.Half.systems) {H : Aggregate.Half.Data} (h : Fits H.toDigested y)
    (hr : H.r = y.r) {s : St} {t : Tx} (e : Like s t) :
    (checkHalf g y H).Passes s ↔ (on g (Aggregate.Half.run y H) t).isSome := by
  obtain ⟨-, e1, -⟩ := steps_congr (digestOf y 0 0 (fun _ => []) 0 []) h.2.1.symm hr.symm
  rw [← half_walk g hm h hr]
  refine Tracks.passes (S := Like) (R := Eq) (tracks_bind g (tracks_words g 10 e) ?_)
  rintro w _ s t rfl ⟨e, f⟩
  refine tracks_bind g (tracks_walk g (climbs g) _ (fun _ _ _ _ e => Tracks.pure rfl e) _ _ _ _ true s t
    (inside_after (fun c => inside_of_keeps (Aggregate.Half.keeps_opening y H.s _ c)) _) ?_ (fun _ => f (.inl (by decide))) e) ?_
  · rw [Aggregate.Half.Data.grinds, ← e1]
    exact fine_of _ _ _ (half_facts _ hm).2
  · rintro _ _ s t - e
    exact tracks_finished g e

/-! ## The runs draw no coin -/

theorem plain_run (y : Sys) (S : Digested) : PlainAct (run y S) :=
  (PlainAct.recv _).bind fun _ => (PlainAct.playOn _ (fun _ _ => .pure _) _ _ _ _).bind fun _ => (PlainAct.absorb _).bind fun _ =>
    (PlainAct.playOn _ (fun _ _ => .pure _) _ _ _ _).bind fun _ t => PlainAct.need _ t
theorem plain_half (y : Sys) (H : Aggregate.Half.Data) : PlainAct (Aggregate.Half.run y H) :=
  (PlainAct.recv _).bind fun _ => (PlainAct.playOn _ (fun _ _ => .pure _) _ _ _ _).bind fun _ t => PlainAct.need _ t

end Refine.Flat203
