import Refine.MoulinSealedBound.Moves.Filed.RunsStatement
import Refine.MoulinSealedBound.Moves.Filed.RunsBids
import Refine.MoulinSealedBound.Moves.Witness.Stores
import Refine.MoulinSealedBound.Moves.Filed.Proof
/-! # The runs to the last reply and to a key file, carried to the code -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Filed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.MoulinSealedBound.Keys (upper_above)
open scoped ENNReal
variable {G : Setup} {α : Type}
variable {T : Site} {X : Tables} {e : (z : Spare G) → Spare.Ans G z} {seeds hedge : Party G → Dig} {spare : Party G × Party G → Dig}

/-! ## What a word of the code shows of its calls -/
theorem after_ok' {β γ : Type} {r : Aeneas.Std.Result β} {f : β → Option γ} {y} (h : MoulinSealedBound.after r f = some y) : ∃ x, r = .ok x ∧ f x = some y := by
  unfold MoulinSealedBound.after at h; split at h
  · rename_i u; exact ⟨_, u.choose_spec, h⟩
  · cases h
theorem move_some {i run x} {w : World G} {y} (h : (World.move T X (.step i run x) w).1 = some y) :
    ∃ d, step T X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) x = some (y, d) ∧ (World.move T X (.step i run x) w).2.bench i = d := by
  simp only [World.move] at h ⊢
  split at h
  swap; · cases h
  rename_i c
  rw [if_pos c]
  split at h
  swap; · cases h
  rename_i z e
  cases h
  exact ⟨z.2, e, by simp⟩
theorem stored_seat {pk i seed hedge} {d : Bench G} {p y z S key ρ rid n} (h : step T X pk i seed hedge d (.inr (.feed p (.reply y))) = some z) (a : z.1.stored.isSome)
    (m : z.1.mark = some (.reshare S key ρ, rid, n)) : ∃ s age, z.2.procs p = some (.moving s (.reshare S key ρ) true (some rid) age) := by
  simp only [step] at h
  rcases e : d.procs p with _ | s <;> rw [e] at h
  · cases h; cases a
  simp only [Option.elim] at h
  cases s <;> simp only [feeds] at h
  all_goals repeat' first | (replace h := after_ok' h; obtain ⟨_, -, h⟩ := h) | (replace h := Option.map_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := h) | split at h |
    (cases h; first | (cases a; done) | (cases m; done) | (cases m; exact ⟨_, _, update_self ..⟩))
theorem confirm_of {pk i seed hedge} {d : Bench G} {p y z s t rid age} (e : d.procs p = some (.moving s t true rid age)) (h : step T X pk i seed hedge d (.inr (.feed p (.reply y))) = some z) :
    letI := X.ext; ∃ r, sealed.party.Reshare.confirm s (slice y) = .ok r ∧ z.1.word = verdict r := by
  simp only [step, e, Option.elim, feeds, if_true] at h
  obtain ⟨r, a, h⟩ := after_ok' h
  cases h; exact ⟨r, a, rfl⟩
theorem signed_of {pk i seed hedge} {d : Bench G} {p k report y z w t rid n} (h : step T X pk i seed hedge d (.inr (.file p k report y)) = some z) (a : z.1.word = .octets w) (m : z.1.mark = some (t, rid, n)) :
    letI := X.ext; ∃ e share b phases s u b', d.procs p = some (.using e (some share)) ∧ e.t = t ∧ e.stands = .ready b phases ∧
      key_file.sign b share (slice (part report 5)) (slice y) = .ok (.Ok (s, u), b') ∧ z.1.word = .octets (bytes u.val) := by
  simp only [step] at h
  rcases e : d.procs p with _ | s <;> rw [e] at h
  · cases h; cases a
  simp only [Option.elim, files] at h
  split at h
  swap; · cases h; cases a
  split at h
  swap; · cases h; cases a
  rename_i st _
  split at h
  swap; · cases h; cases a
  obtain ⟨_, -, h⟩ := after_ok' h
  split at h
  · cases h; cases a
  obtain ⟨r, c, h⟩ := after_ok' h
  split at h
  swap; · cases h; cases a
  cases h
  obtain ⟨_, -, v⟩ := Option.map_eq_some_iff.1 m
  exact ⟨_, _, _, _, _, _, _, rfl, congrArg Prod.fst v, st, c, rfl⟩

/-! ## The code follows the game on bytes along a list of commands and bids -/
abbrev Told (G : Setup) := Party G × (Command (types G Unit) ⊕ Bid)
abbrev saying (x : Told G) : Call G := .step x.1 0 x.2
variable (T X e seeds hedge spare) in
def along (l : List (Told G)) (c : Config (onBytes T X.K G)) : Config (onBytes T X.K G) := l.foldl (fun c x => (next T X e seeds hedge spare (saying x) c).2) c
theorem along_base (l) {c} (h : Base T X e seeds hedge spare c) :
    Base T X e seeds hedge spare (along T X e seeds hedge spare l c) ∧ (Doubled c → Doubled (along T X e seeds hedge spare l c)) := by
  induction l generalizing c with
  | nil => exact ⟨h, id⟩
  | cons x l ih => have n := next_base wishes h (saying x); exact ⟨(ih n.1).1, fun t => (ih n.1).2 (n.2 t)⟩
theorem related (hT : Suits T G X.K) : ∃ R : World G → Config (onBytes T X.K G) → Prop, (∀ w c, R w c → w.log = (seen c).log ∧ w.broke = false ∧ Base T X e seeds hedge spare c) ∧
    (∀ x w c, R w c → ¬ Doubled (next T X e seeds hedge spare x c).2 → (World.move T X x w).1 = (next T X e seeds hedge spare x c).1 ∧ R (World.move T X x w).2 (next T X e seeds hedge spare x c).2) ∧
    ∀ l, ¬ Doubled (along T X e seeds hedge spare l (first T X seeds hedge spare)) → R (told T X l seeds hedge) (along T X e seeds hedge spare l (first T X seeds hedge spare)) := by
  choose At l₁ h₁ using fun i => making_holds G (at' T X e seeds hedge spare i) hT
  choose Mv l₂ h₃ using fun i => moving_holds G (at' T X e seeds hedge spare i) hT
  have all (i) (k) (m : k ∈ [0, 1, 3]) : (at' T X e seeds hedge spare i).Opens (At i) (Mv i) k ∧ (at' T X e seeds hedge spare i).Feeds (At i) (Mv i) k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [using_holds G _ hT _ _ (l₁ i) (l₂ i), h₁ i _ (l₂ i), h₃ i _ (l₁ i)]
  have mv (x w c) (h : Rel T X e seeds hedge spare At Mv w c) := moved wishes l₁ l₂ (fun i k m => (all i k m).1) (fun i k m => (all i k m).2) x h
  refine ⟨Rel T X e seeds hedge spare At Mv, fun _ _ h => ⟨h.log, h.sound, h.base⟩, mv, fun l => ?_⟩
  have go (l : List (Told G)) : ∀ w c, Rel T X e seeds hedge spare At Mv w c → ¬ Doubled (along T X e seeds hedge spare l c) →
      Rel T X e seeds hedge spare At Mv (l.foldl (fun w x => (World.move T X (saying x) w).2) w) (along T X e seeds hedge spare l c) := by
    induction l with
    | nil => exact fun _ _ h _ => h
    | cons x l ih => exact fun w c h n => ih _ _ (mv (saying x) w c h fun t => n ((along_base l (next_base wishes h.base (saying x)).1).2 t)).2 n
  exact go l _ _ ⟨first_base, by simp [first, seen, asRead, RealKem.plain, List.map_map, Function.comp_def], rfl, rfl, rfl, fun _ => ⟨rfl, .nil, fun _ => .none⟩⟩
def asking : List (Told G) → Prog (Call G) Call.Reply Unit | [] => .ret () | x :: l => .ask (saying x) fun _ => asking l
theorem fixed_along (l) {c} (h : Base T X e seeds hedge spare c) :
    fixed (tab X e) (((asking l).via (passed T X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c) = .pure ((), along T X e seeds hedge spare l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    exact (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next h (saying x))).trans ((PMF.pure_bind ..).trans
      (ih (next_base wishes h (saying x)).1))))
theorem next_is {c} (h : Base T X e seeds hedge spare c) (x : Told G) (s : Short x.2) : next T X e seeds hedge spare (saying x) c =
    (Hop.eval (tab X e) ((Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer (.step x.1 0 x.2) c)).map (·.map (·.1)) id := by
  have := Sealed.OnBytes.Keys.Making.Seen.eval_mem (tab X e) ((passed T X.K (saying x)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c)
  rw [fixed_next h, PMF.mem_support_pure_iff] at this
  rw [← this, passed, if_pos s]
  exact Hop.eval_bind ..
theorem fixed_ask {c} (h : Base T X e seeds hedge spare c) (x : Call G) (k : x.Reply → Prog (Call G) Call.Reply α) :
    fixed (tab X e) (((Prog.ask x k).via (passed T X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c) =
      fixed (tab X e) (((k (next T X e seeds hedge spare x c).1).via (passed T X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer (next T X e seeds hedge spare x c).2) :=
  (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next h x)).trans (PMF.pure_bind ..)))
theorem doubled_stays (p : Prog (Call G) Call.Reply α) : ∀ c, Base T X e seeds hedge spare c → Doubled c →
    ∀ y ∈ (fixed (tab X e) ((p.via (passed T X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c)).support, Doubled y.2 := by
  induction p with
  | ret a => intro c _ d y m; cases (PMF.mem_support_pure_iff ..).1 m; exact d
  | draw q k ih => intro c b d y m; obtain ⟨u, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih u c b d y m
  | ask x k ih => intro c b d y m; rw [fixed_ask b] at m; exact ih _ _ (next_base wishes b x).1 ((next_base wishes b x).2 d) y m
theorem path {R : World G → Config (onBytes T X.K G) → Prop} (rd : ∀ w c, R w c → Base T X e seeds hedge spare c)
    (mv : ∀ x w c, R w c → ¬ Doubled (next T X e seeds hedge spare x c).2 → (World.move T X x w).1 = (next T X e seeds hedge spare x c).1 ∧ R (World.move T X x w).2 (next T X e seeds hedge spare x c).2)
    (p : Prog (Call G) Call.Reply α) : ∀ w c, R w c → ∀ y ∈ (fixed (tab X e) ((p.via (passed T X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c)).support, ¬ Doubled y.2 →
      ∃ w', (y.1, w') ∈ (lawWith (fun x w => .pure (World.move T X x w)) p w).support ∧ R w' y.2 := by
  induction p with
  | ret a => intro w c h y m _; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨w, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | draw q k ih =>
    intro w c h y m n
    obtain ⟨u, mu, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨w', a, b⟩ := ih u w c h y m n
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨u, mu, a⟩, b⟩
  | ask x k ih =>
    intro w c h y m n
    rw [fixed_ask (rd w c h)] at m
    obtain ⟨e₁, h'⟩ := mv x w c h fun d => n (doubled_stays _ _ (next_base wishes (rd w c h) x).1 d y m)
    obtain ⟨w', a, b⟩ := ih _ _ _ h' y m n
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, e₁ ▸ a⟩, b⟩

/-! ## From one path to a chance above 0 -/
open MoulinMajority.Sealed.OnBytes.Moves.Making.Seen hiding told along
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH Kind zeros privateOf)
theorem above (l : List (Told Tri)) (x₀ x x' : Told Tri) (s : ∀ y ∈ l, Short y.2) (s₀ : Short x₀.2) (s₁ : Short x.2) (s₂ : Short x'.2) (g f sp)
    (E : (_ _ _ : Option (Said Tri) × Board) → Prop) (C : Tables → (Sit → Dig) → (Sit → Dig) → Prop)
    (h : let o := tableWith g f sp 0; let by' (x : Told Tri) (c : Board) := (Hop.eval o (rule.answer (.step x.1 0 x.2) c)).map (·.map (·.1)) id
      let r := by' x₀ (Seen.told o l start); E r (by' x r.2) (by' x' r.2))
    (imp : ∀ r d e, let X := tablesOf Seen.kem r d; let by' (x : Told Tri) := next Seen.site X e seed 0 0 (saying x)
      let r := by' x₀ (along Seen.site X e seed 0 0 l (first Seen.site X seed 0 0)); E r (by' x r.2) (by' x' r.2) → C X seed 0) (r) :
    0 < upper fun d => ((unif (Sit → Dig)).bind fun hedge => (unif (Sit → Dig)).map fun seed => C (tablesOf Seen.kem r d) seed hedge) True := by
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun x => tableWith g f sp 0 (.inr (.inr x))
  let d₀ : Refine.Moulin.Drawn := fun | .inl z => g z | .inr x => f x
  let by' (x : Told Tri) (c : Board) := (passed Seen.site Seen.kem (saying x)).serve rule.answer c
  let q := ((((asking l).via (passed Seen.site Seen.kem)).serve rule.answer start >>= fun y => by' x₀ y.2 >>= fun r => by' x r.2 >>= fun a => by' x' r.2 >>= fun b => pure (E r a b)) : Making.Octets Tri Prop).via (drawn e)
  let V (d) : Prop := let X := tablesOf Seen.kem r d; let by' (x : Told Tri) := next Seen.site X e seed 0 0 (saying x)
    let r := by' x₀ (along Seen.site X e seed 0 0 l (first Seen.site X seed 0 0)); E r (by' x r.2) (by' x' r.2)
  have st (d) : start = first Seen.site (tablesOf Seen.kem r d) seed 0 0 := by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  have eq (d) : fixed d q = .pure (V d) := by
    have b := (along_base (X := tablesOf Seen.kem r d) (e := e) l (first_base (T := Seen.site) (seeds := seed) (hedge := 0) (spare := 0))).1
    have b' := (next_base wishes b (saying x₀)).1
    rw [fixed_drawn Seen.kem r d, Hop.fixed_bind, st d]
    refine (congrArg (PMF.bind · _) (fixed_along (X := tablesOf Seen.kem r d) l first_base)).trans ((PMF.pure_bind ..).trans ((Hop.fixed_bind ..).trans ?_))
    refine (congrArg (PMF.bind · _) (fixed_next b (saying x₀))).trans ((PMF.pure_bind ..).trans ((Hop.fixed_bind ..).trans ?_))
    refine (congrArg (PMF.bind · _) (fixed_next b' (saying x))).trans ((PMF.pure_bind ..).trans ((Hop.fixed_bind ..).trans ?_))
    exact (congrArg (PMF.bind · _) (fixed_next b' (saying x'))).trans (PMF.pure_bind ..)
  have low {β γ : Type} (p : PMF β) (f : β → PMF γ) (b a) : p b * f b a ≤ p.bind f a := by rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b a) b
  refine upper_above _ (unif (Sit → Dig) 0 * unif (Sit → Dig) seed) (mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))
    ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))) q d₀ ?_ (fun d => ?_) fun d => PMF.coe_le_one _ _
  · rw [eq, PMF.mem_support_pure_iff]
    refine (eq_true ?_).symm
    have t : tab (tablesOf Seen.kem r d₀) e = tableWith g f sp 0 := funext fun z => by rcases z with z | z | z <;> rfl
    have same (l : List (Told Tri)) (s : ∀ x ∈ l, Short x.2) (c) (b : Base Seen.site (tablesOf Seen.kem r d₀) e seed 0 0 c) :
        along Seen.site (tablesOf Seen.kem r d₀) e seed 0 0 l c = Seen.told (tableWith g f sp 0) l c := by
      induction l generalizing c with
      | nil => rfl
      | cons x l ih =>
        refine (ih (fun y m => s y (by simp [m])) _ (next_base wishes b (saying x)).1).trans (Eq.trans ?_ (told_cons _ x l c).symm)
        exact congrArg (Seen.told _ l) ((congrArg Prod.snd (next_is b x (s x (by simp)))).trans (by rw [t]; rfl))
    have b := (along_base (X := tablesOf Seen.kem r d₀) (e := e) l (first_base (T := Seen.site) (seeds := seed) (hedge := 0) (spare := 0))).1
    have b' := (next_base wishes b (saying x₀)).1
    dsimp only [V]
    rw [next_is b' x s₁, next_is b' x' s₂, next_is b x₀ s₀, same l s _ first_base, ← st d₀, t]
    exact h
  · rw [eq, mul_assoc]
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ 0 True)
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ (fun seed => .pure (C (tablesOf Seen.kem r d) seed 0)) seed True)
    by_cases c : V d
    · rw [eq_true c, eq_true (imp r d e c)]
    · rw [eq_false c, PMF.pure_apply_of_ne _ _ (by simp)]; exact zero_le

/-! ## The strings are short -/
theorem private_le {t : MoulinMajority.Task Tri} (F b ct i) (hc : ∀ a a', (ct a a').length ≤ 1568)
    (h : F.length ≤ 8 ∧ ∀ f ∈ F, (Field.senders t f).length ≤ 6 ∧ Form.size (f.piece t).1 ≤ 2 ^ 30 ∧ ¬ (f matches .packed _)) : (privateOf t F b ct i).length < 2 ^ 40 := by
  obtain ⟨a, h⟩ := h
  have flat {β : Type} (l : List β) (u : β → Bytes) (k m : ℕ) (hl : l.length ≤ k) (hu : ∀ x ∈ l, (u x).length ≤ m) : (l.flatMap u).length ≤ k * m := by
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ m fun y my => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my; exact hu x mx).trans (by
      rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ hl)
  refine (flat _ _ 8 (6 * 2 ^ 31) a fun f m => ?_).trans_lt (by norm_num)
  obtain ⟨s, p, k⟩ := h f m
  refine flat _ _ 6 _ (by cases f <;> first | exact (k rfl).elim | exact (List.length_filter_le ..).trans s) fun j _ => ?_
  have := hc j i
  cases f <;> first | exact (k rfl).elim | (simp only [zeros, List.length_append, List.length_replicate, Byte.pack_length _, List.length_nil, Field.piece] at p ⊢; omega)
theorem last_short (key : KeyInfo) (home : key.committee = 0) (b j) : Short (G := Tri) (.inr (.feed 1 (.reply (replyTo (tH key) b 6 j)))) := by
  show (replyTo ..).length < _
  have a : (common (tH key) b 6).length < 256 ^ 4 := short (.inr ⟨key, home, rfl⟩) b (fun _ => zeros 64) (fun _ => List.length_replicate) (show 6 < 7 by decide)
  have q := private_le (t := tH key) (F (tH key) 6) b (fun _ _ => zeros 1568) j (fun _ _ => List.length_replicate.le) (by
    simp [F, MoulinMajority.ByteMove.Hand.at', Task.rounds, Field.senders, Field.piece, olds', news', Form.size])
  simp only [replyTo, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le], zeros, List.length_replicate, Seen.places, show ¬ 6 ≤ 1 by decide, if_false] at q ⊢
  omega
theorem batch_short (U n j) (hn : n < 20) : Short (G := Tri) (moveAt U n j) := by
  unfold moveAt
  split_ifs with h₀ h₁
  · exact ⟨by decide +kernel, nofun⟩
  · omega
  have lt : ageAt n < 19 := by unfold ageAt; split_ifs <;> omega
  rw [feedB, if_pos lt]
  generalize ageAt n = m at lt
  show (replyB ..).length < _
  have a := fb_short U.key (U.B m) (fun _ => zeros 64) (fun _ => List.length_replicate) lt
  have d : ∀ b, Form.size (dealForm (tB U.key) b) ≤ 2 ^ 30 := by
    have w : (tB U.key).width = 2 := by rw [Task.width, fb_dealers, fb_f]; rfl
    have e (b) : (tB U.key).plan.count (tB U.key) b = (tB ⟨0, 0, 0, 0, 0⟩).plan.count (tB ⟨0, 0, 0, 0, 0⟩) b := by cases b <;> rfl
    simp only [dealForm, w, e]; decide +kernel
  have q := private_le (t := tB U.key) (FB U.key m) (U.B m) (fun _ _ => []) j (fun _ _ => Nat.zero_le _) (by
    clear a
    interval_cases m <;> simp [FB, MoulinMajority.ByteMove.Hand.at', Task.rounds, checkRounds, Field.senders, Field.piece, fb_olds, fb_dealers, fb_groups, fb_news, fb_k] <;>
      first | exact ⟨d _, d _⟩ | exact d _ | (simp [Form.size, MoulinMajority.width] <;> first | exact ⟨d false, d true⟩ | exact card_le_univ _))
  have z : (if m ≤ 1 then [] else zeros 48).length ≤ 48 := by split_ifs <;> simp [zeros]
  simp only [replyB, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le], show (zeros 192).length = 192 from List.length_replicate]
  omega
theorem suits (wide : System.Platform.numBits = 64) : Suits Seen.site Tri Seen.kem :=
  have len (x : Dig) : (Seen.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  ⟨tri_laid, fun _ => by simp [zeros], ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
theorem told_last (l : List (Told G)) (x seed hedge) : told T X (l ++ [x]) seed hedge = (World.move T X (saying x) (told T X l seed hedge)).2 := List.foldl_append ..

/-! ## The two runs -/
theorem confirms_holds : Confirms := fun wide => by
  obtain ⟨f, s, l, y', b, key, home, p, h⟩ := lastS (P := fun x => Short (G := Tri) (.inr x.2)) (fun _ => open_short) fun t b n j p => feed_short t b n j p
  let j : Sit := ⟨3, by decide⟩; let l' : List (Told Tri) := l.map fun x => (x.1, .inr x.2); let y := replyTo (tH key) b 6 j
  let x (y : Bytes) : Told Tri := (j, .inr (.feed 1 (.reply y)))
  have ht : tH key = .reshare (Tri.members key.committee) key 1 := by rw [home]
  have lt : (y.take (y.length - 384)).length = y.length - 384 := List.length_take_of_le (Nat.sub_le ..)
  have ly : (falsely y).length = y.length := by have := last_long key b j; rw [falsely, List.length_append, lt, List.length_replicate]; show _ = y.length; dsimp only [y]; omega
  refine ⟨Tri, Seen.site, Seen.kem, l' ++ [x y'], j, 1, y, falsely y, key, 1, one, suits wide, site_codes, by rw [home]; decide, by decide, ly, rfl, by rw [home, show 64 * #(Tri.members 0 ∪ Tri.members 1) = 384 by decide]; exact ⟨by have := last_long key b j; dsimp only [y]; omega, by rw [falsely, List.take_left' lt]⟩, above l' (x y') (x y) (x (falsely y))
    (fun z m => by obtain ⟨u, mu, rfl⟩ := List.mem_map.1 m; exact p u (List.mem_append_left _ mu)) (p (j, .feed 1 (.reply y')) (by simp [j])) (last_short key home b j) (lt_of_eq_of_lt ly (last_short key home b j)) MoulinMajority.Witness.More.fineTable f s
    (fun r a a' => (∃ z n, r.1 = some z ∧ z.stored.isSome ∧ z.mark = some (tH key, one, n)) ∧ (a.1.map (·.word) = some (.octets [1]) ∧ Settled key a.2) ∧
      a'.1.map (·.word) = some .nothing ∧ ¬ RealKem.Twice Seen.kem W (asRead a'.2) ∧ ¬ Split a'.2)
    (fun X seed hedge => Confirmed Seen.site X (told Seen.site X (l' ++ [x y']) seed hedge) j 1 y (falsely y) key 1 one) ?_ fun r d e => ?_⟩
  · dsimp only at h ⊢
    rw [told_bids]
    obtain ⟨⟨z, n, u₁, u₂⟩, ⟨v₁, v₂⟩, w₁, w₂⟩ := h
    exact ⟨⟨z, n, congrArg (Option.map Prod.fst) u₁, u₂⟩, ⟨(Option.map_map ..).trans v₁, v₂⟩, (Option.map_map ..).trans w₁, w₂⟩
  intro X by' r₀ ⟨⟨z, n, u₁, u₂, u₃⟩, ⟨v₁, v₂⟩, w₁, w₂⟩
  obtain ⟨R, rd, mv, go⟩ := related (X := X) (e := e) (seeds := seed) (hedge := 0) (spare := 0) (suits wide)
  have b₀ := (along_base (X := X) (e := e) l' (first_base (T := Seen.site) (seeds := seed) (hedge := 0) (spare := 0))).1
  have b₁ := next_base wishes b₀ (saying (x y'))
  have n₂ : ¬ Doubled (X := X) (by' (x y) r₀.2).2 := fun u => u.elim v₂.2.2.2.1 v₂.2.2.2.2
  have n₁ : ¬ Doubled (X := X) r₀.2 := fun u => n₂ ((next_base wishes b₁.1 (saying (x y))).2 u)
  obtain ⟨e₁, R₁⟩ := mv (saying (x y')) _ _ (go l' fun u => n₁ (b₁.2 u)) n₁
  obtain ⟨e₂, R₂⟩ := mv (saying (x y)) _ _ R₁ n₂
  obtain ⟨e₃, -⟩ := mv (saying (x (falsely y))) _ _ R₁ fun u => u.elim w₂.1 w₂.2
  obtain ⟨d₁, s₁, a₁⟩ := move_some (e₁.trans u₁)
  obtain ⟨sx, age, seat⟩ := stored_seat s₁ u₂ (ht ▸ u₃)
  rw [told_last]
  generalize (World.move Seen.site X (saying (x y')) (told Seen.site X l' seed 0)).2 = w at *
  have seat' : (w.bench j).procs 1 = _ := (congrArg (·.procs 1) a₁).trans seat
  obtain ⟨z₂, c₂, o₂⟩ := Option.map_eq_some_iff.1 v₁
  obtain ⟨z₃, c₃, o₃⟩ := Option.map_eq_some_iff.1 w₁
  obtain ⟨_, s₂, -⟩ := move_some (e₂.trans c₂)
  obtain ⟨_, s₃, -⟩ := move_some (e₃.trans c₃)
  obtain ⟨r₂, k₂, q₂⟩ := confirm_of seat' s₂
  obtain ⟨r₃, k₃, q₃⟩ := confirm_of seat' s₃
  refine ⟨sx, age, seat', ?_, (congrArg _ e₂).trans v₁, ⟨(rd _ _ R₂).2.1, (rd _ _ R₂).1 ▸ v₂.1, (rd _ _ R₂).1 ▸ v₂.2.1, (rd _ _ R₂).1 ▸ v₂.2.2.1⟩, ?_, (congrArg _ e₃).trans w₁⟩
  · cases r₂ with
    | Ok => exact k₂
    | Err => cases o₂.symm.trans q₂
  · cases r₃ with
    | Ok => cases o₃.symm.trans q₃
    | Err => exact ⟨_, k₃⟩
theorem file_opens_holds : FileOpens := fun wide => by
  obtain ⟨f, s, l, key, home, -, p, h⟩ := fileS (Q := fun x => Short (G := Tri) x.2) (fun _ => open_short) (fun t b n j p => feed_short t b n j p) batch_short
  let j : Sit := ⟨3, by decide⟩; let key' : KeyInfo := { key with runNo := 1, committee := 1 }; let y := encode [List.ofFn Seen.two, counted [0], 255 :: zeros 64]
  let x₀ : Told Tri := (j, .inl (.sign (filing key'))); let x : Told Tri := (j, .inr (.file 2 0 (reported key') y))
  have ly : y.length ≤ 200 := by decide +kernel
  have sx : Short (G := Tri) x.2 := ⟨(reported_short key').trans (by norm_num), ly.trans_lt (by norm_num)⟩
  refine ⟨Tri, Seen.site, Seen.kem, l ++ [x₀], j, 2, 0, reported key', y, key, 1, one, suits wide, site_codes, by rw [home]; decide, by decide, rfl, above l x₀ x x p trivial sx sx MoulinMajority.Witness.More.fineTable f s
    (fun r a _ => (Seen.seen r.2).Started j 0 (.sign (filing key')) ∧ (∃ z w, a.1 = some z ∧ z.word = .octets w ∧ z.mark = some (tB key', Seen.two, 19)) ∧ Settled key a.2)
    (fun X seed hedge => Opened Seen.site X (told Seen.site X (l ++ [x₀]) seed hedge) j 2 0 (reported key') y key 1 one) ?_ fun r d e => ?_⟩
  · dsimp only at h ⊢
    obtain ⟨-, u, ⟨z, w, v₁, v₂, v₃, -⟩, k⟩ := h
    exact ⟨u, ⟨z, w, congrArg (Option.map Prod.fst) v₁, v₂, v₃⟩, k⟩
  intro X by' r₀ ⟨u, ⟨z, w, v₁, v₂, v₃⟩, k⟩
  obtain ⟨R, rd, mv, go⟩ := related (X := X) (e := e) (seeds := seed) (hedge := 0) (spare := 0) (suits wide)
  have b₀ := (along_base (X := X) (e := e) l (first_base (T := Seen.site) (seeds := seed) (hedge := 0) (spare := 0))).1
  have b₁ := next_base wishes b₀ (saying x₀)
  have n₂ : ¬ Doubled (X := X) (by' x r₀.2).2 := fun u => u.elim k.2.2.2.1 k.2.2.2.2
  have n₁ : ¬ Doubled (X := X) r₀.2 := fun u => n₂ ((next_base wishes b₁.1 (saying x)).2 u)
  obtain ⟨-, R₁⟩ := mv (saying x₀) _ _ (go l fun u => n₁ (b₁.2 u)) n₁
  obtain ⟨e₂, R₂⟩ := mv (saying x) _ _ R₁ n₂
  rw [told_last]
  generalize (World.move Seen.site X (saying x₀) (told Seen.site X l seed 0)).2 = c at *
  obtain ⟨_, s₂, -⟩ := move_some (e₂.trans v₁)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, c₁, c₂, c₃, c₄, c₅⟩ := signed_of s₂ v₂ v₃
  refine ⟨⟨filing key', rfl, ?_, (rd _ _ R₁).1 ▸ u⟩, a₁, a₂, a₃, a₄, a₅, a₆, a₇, c₁, by rw [c₂, code_one], c₃, c₄, (congrArg _ (e₂.trans v₁)).trans (congrArg some c₅),
    (rd _ _ R₂).2.1, (rd _ _ R₂).1 ▸ k.1, (rd _ _ R₂).1 ▸ k.2.1, (rd _ _ R₂).1 ▸ k.2.2.1⟩
  rw [Refine.Moulin.part, Byte.decode_encode _ (ly.trans_lt ((show 200 < 2 ^ 8 by norm_num).trans (Nat.pow_lt_pow_right (by decide) (by decide))))]; rfl

/-! ## The second run behind the caller -/
def askOf (report report' : Bytes) (σ : Sig) : Told Tri → Ask Tri
  | (i, .inr (.open p task period seed (some key))) => .join i 0 p task period seed key key report σ
  | (i, .inl (.sign r)) => .approve i 0 r report'
  | (i, x) => .call (.step i 0 x)
theorem offered_eq {report report' σ} (l : List (Told Tri)) (s : ∀ x ∈ l, Short x.2) :
    (sends (l.map (askOf report report' σ))).via (offer Seen.site Seen.kem) = offering report report' σ l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have a := s x (.head _); have ih := ih fun y m => s y (.tail _ m)
    rcases x with ⟨i, (r | r | r | r) | ⟨p, task, period, seed, _ | key⟩ | _ | _ | _⟩ <;>
      simp only [List.map_cons, askOf, sends, Prog.via, offer, if_pos a, offering] <;> exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem table_low {β : Type} (p : Moulin.Proof.Box.X β) : fixed (table (G := G) X) (p.via fun z => (.ask (.inl (.inl z)) .ret : Prog (Oracle G) (Oracle.Ans G) _)) = fixed X.ora p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem passes_holds : Passes := fun wide => by
  obtain ⟨f, s, l, key, home, ⟨σ', val⟩, p, ⟨report, σ, via⟩, -, ⟨z, w, -, v₂, mk, rest, v₃⟩, k⟩ := fileS (Q := fun x => Short (G := Tri) x.2) (fun _ => open_short) (fun t b n j p => feed_short t b n j p) batch_short
  let j : Sit := ⟨3, by decide⟩; let key' : KeyInfo := { key with runNo := 1, committee := 1 }; let y := encode [List.ofFn Seen.two, counted [0], 255 :: zeros 64]
  let x₀ : Told Tri := (j, .inl (.sign (filing key'))); let x : Told Tri := (j, .inr (.file 2 0 (reported key') y))
  have ly : y.length ≤ 200 := by decide +kernel
  have sx : Short (G := Tri) x.2 := ⟨(reported_short key').trans (by norm_num), ly.trans_lt (by norm_num)⟩
  refine ⟨Tri, Seen.site, Seen.kem, l.map (askOf report (reported key') σ), seed, 0, j, filing key', 2, 0, reported key', y, key, 1, one, suits wide, site_codes, fun _ => (by decide : 0 < 3),
    by rw [home]; decide, by decide, rfl, sx, by rw [Refine.Moulin.part, Byte.decode_encode _ (ly.trans_lt ((show 200 < 2 ^ 8 by norm_num).trans (Nat.pow_lt_pow_right (by decide) (by decide))))]; rfl, rfl, fun r => ?_⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun x => tableWith MoulinMajority.Witness.More.fineTable f s 0 (.inr (.inr x))
  let d₀ : Refine.Moulin.Drawn := fun | .inl z => MoulinMajority.Witness.More.fineTable z | .inr x => f x
  let X := tablesOf Seen.kem r d₀
  have t : tab X e = tableWith MoulinMajority.Witness.More.fineTable f s 0 := funext fun z => by rcases z with z | z | z <;> rfl
  have st : start = first Seen.site X seed 0 0 := by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  let B : Client Tri Unit := fun _ => sends ((l ++ [x₀, x]).map (askOf report (reported key') σ))
  have eq : (behind Seen.site Seen.kem B fun _ => none).via (passed Seen.site Seen.kem) = Making.Filed.behind (fun _ => offering report (reported key') σ (l ++ [x₀, x])) (([], ()), fun _ => none) :=
    (lift_eq _ (([], ()), fun _ => none)).symm.trans ((congrFun (lifts ..) _).trans (congrArg (Making.Filed.behind · _) (funext fun _ => offered_eq _ fun u m =>
      (List.mem_append.1 m).elim (p u) fun m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl; exacts [trivial, sx])))
  obtain ⟨R, rd, mv, go⟩ := related (X := X) (e := e) (seeds := seed) (hedge := 0) (spare := 0) (suits wide)
  have m := Sealed.OnBytes.Keys.Making.Seen.eval_mem (tab X e) (((behind Seen.site Seen.kem B fun _ => none).via (passed Seen.site Seen.kem)).serve rule.answer (first Seen.site X seed 0 0))
  obtain ⟨c, m, k, v₃⟩ : ∃ c ∈ (fixed (tab X e) (((behind Seen.site Seen.kem B fun _ => none).via (passed Seen.site Seen.kem)).serve rule.answer (first Seen.site X seed 0 0))).support,
      Settled key c.2 ∧ (Seen.seen c.2).events = .step j 0 (.inr (.copy 0 0)) z [] :: .step j 0 (.inl (.sign (filing key'))) {} [] :: rest := ⟨_, m, by rw [eq, t, ← st]; erw [via]; exact ⟨k, v₃⟩⟩
  have n : ¬ Doubled (X := X) c.2 := fun u => u.elim k.2.2.2.1 k.2.2.2.2
  obtain ⟨w', a, b⟩ := path (fun w c h => (rd w c h).2.2) mv _ _ _ (go [] fun u => n (doubled_stays _ _ first_base u c m)) c m n
  have lg := (rd _ _ b).1
  have won : ∃ f : Claim, fixed (table X) (forgedHereFree f w'.read) = .pure True := by
    let L : List Bytes := w'.log.events.filterMap fun | .step _ _ (.inl (.sign r)) _ _ => some r.msg | _ => none
    obtain ⟨msg, fresh⟩ := Infinite.exists_notMem_finset L.toFinset
    have hand : Handover w'.log key 1 one := lg ▸ k.1
    obtain ⟨l₁, i₁, r₁, x₁, y₁, n₁, l₂, _, ev, sto, -⟩ := hand
    refine ⟨({ key with runNo := code one, committee := 1 }, msg, σ'), ?_⟩
    have v : fixed (table (G := Tri) X) ((layered (wire Tri)).verify w'.log.pub (key.rho, high key.t) msg σ') = .pure True := (table_low _).trans (val msg)
    refine (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) v).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨trivial, ⟨i₁, r₁, x₁, y₁, n₁, ?_, sto⟩, ?_, ?_, ?_⟩))))
    · show _ ∈ w'.log.events
      rw [ev]; simp
    · rintro ⟨key₂, S, ts, -, -, -, -, thr, all⟩
      obtain ⟨j₂, hj⟩ : S.Nonempty := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) thr)
      obtain ⟨i₂, -, run, o, nn, mem⟩ := all j₂ (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
      exact fresh (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, mem, rfl⟩))
    · exact (lg ▸ k.2.1 : Budget w'.log)
    · exact (lg ▸ k.2.2.1 : Capped w'.log).1
  refine ⟨d₀, (c.1, w'), ?_, ⟨(rd _ _ b).2.1, lg ▸ k.1, lg ▸ k.2.1, lg ▸ k.2.2.1⟩, won, _, z, w, rest, (congrArg (·.events) lg).trans v₃, v₂, _, _, by rw [mk, code_one]⟩
  have : l.map (askOf report (reported key') σ) ++ [.approve j 0 (filing key') (reported key'), .call (.step j 0 (.inr (.file 2 0 (reported key') y)))] = (l ++ [x₀, x]).map (askOf report (reported key') σ) := by
    rw [List.map_append]; rfl
  rw [this]; exact a
end Refine.MoulinSealedBound.Moves.Filed
