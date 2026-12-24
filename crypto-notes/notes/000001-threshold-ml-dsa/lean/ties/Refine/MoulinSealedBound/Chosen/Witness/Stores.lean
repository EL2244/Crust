import Refine.MoulinSealedBound.Chosen.Witness
import Refine.MoulinSealedBound.Chosen.Proof.Whole
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresRun
/-! # A run on the code that stores -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}
variable {T : Site} {X : Tables} {e : (z : Spare G) → Spare.Ans G z} {seeds hedge : Party G → Dig} {spare : Party G × Party G → Dig}

/-! ## The code follows the game on bytes along a list of bids -/
abbrev bidding (x : Party G × Bid) : Call G := .step x.1 0 (.inr x.2)
variable (T X e seeds hedge spare) in
def nexts (l : List (Party G × Bid)) (c : Config (onBytes T X.K G)) : Config (onBytes T X.K G) := l.foldl (fun c x => (next T X e seeds hedge spare (bidding x) c).2) c
theorem nexts_base (l) {c} (h : Base T X seeds hedge spare c) :
    Base T X seeds hedge spare (nexts T X e seeds hedge spare l c) ∧ (Doubled c → Doubled (nexts T X e seeds hedge spare l c)) := by
  induction l generalizing c with
  | nil => exact ⟨h, id⟩
  | cons x l ih => have n := next_base (e := e) wishes h (bidding x); exact ⟨(ih n.1).1, fun t => (ih n.1).2 (n.2 t)⟩
theorem follows {At} (hO : ∀ i k, (at' T X e seeds hedge spare i).Opens (At i) k) (hF : ∀ i k, (at' T X e seeds hedge spare i).Feeds (At i) k) (l) {w c}
    (h : Rel T X e seeds hedge spare At w c) (n : ¬ Doubled (nexts T X e seeds hedge spare l c)) :
    Rel T X e seeds hedge spare At (l.foldl (fun w x => (World.move X (bidding x) w).2) w) (nexts T X e seeds hedge spare l c) := by
  induction l generalizing w c with
  | nil => exact h
  | cons x l ih => exact ih (moved wishes hO hF (bidding x) h fun t => n ((nexts_base (x :: l) h.base).2 t)).2 n
variable (T X seeds hedge spare) in
/-- The start of the game on bytes. -/
def first : Config (onBytes T X.K G) := ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩,
  fun i => ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seeds i, pk := RealKem.publicKeys X.K seeds }), []), RealKem.publicKeys X.K seeds⟩
theorem first_base : Base T X seeds hedge spare (first T X seeds hedge spare) :=
  ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => by simpa [first, Log.Corrupt] using m⟩
/-- The end of the run on bytes. -/
def Ends {K : MoulinMajority.Kem} (key : KeyInfo) (c : Config (onBytes T K G)) : Prop := Budget (seen c).log ∧ Capped (seen c).log ∧ Stored (seen c).log key ∧
  ¬ RealKem.Twice K (T.wire K) (asRead c) ∧ ∀ i ∉ G.corrupt, ∃ r ∈ ((seen c).state i).2.records, r.1 = key
theorem kept (hT : Suits T G X.K) (l key) (h : Ends key (nexts T X e seeds hedge spare l (first T X seeds hedge spare))) : Chosen.Kept (ends T X l seeds hedge) key := by
  choose At _ hO hF using fun i => making_holds G (at' T X e seeds hedge spare i) hT
  have hU (i) := using_holds G (at' T X e seeds hedge spare i) hT (At i)
  have R := follows (At := At) (fun i k => by cases k; exacts [(hU i).1, hO i]) (fun i k => by cases k; exacts [(hU i).2, hF i]) l
    (w := ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seeds, hedge, fun _ => {}, false⟩)
    ⟨first_base, by simp [first, seen, asRead, RealKem.plain, List.map_map, Function.comp_def], rfl, rfl, rfl, fun _ => ⟨rfl, .nil, rfl, fun _ => .none⟩, fun _ => rfl⟩ h.2.2.2.1
  refine ⟨R.sound, R.log ▸ h.1, R.log ▸ h.2.1, R.log ▸ h.2.2.1, fun i hi => ?_⟩
  obtain ⟨r, m, er⟩ := h.2.2.2.2 i hi
  have q := records_eq (R.desks i)
  rw [List.map_map, List.map_map] at q
  obtain ⟨x, m', e'⟩ := List.mem_map.1 (q.symm ▸ (List.mem_map_of_mem (f := fun y : Record G => (y.1, y.2.1)) m :) : (r.1, r.2.1) ∈ List.map _ _)
  exact ⟨x, m', (congrArg Prod.fst e').trans er⟩

/-! ## The run on bytes as a program over the drawn tables -/
def asking : List (Party G × Bid) → Prog (Call G) Call.Reply Unit | [] => .ret () | x :: l => .ask (bidding x) fun _ => asking l
theorem fixed_asking (l) {c} (h : Base T X seeds hedge spare c) :
    fixed (tab X e) (((asking l).via (passed T X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c) = .pure ((), nexts T X e seeds hedge spare l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    exact (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next (e := e) h (bidding x))).trans ((PMF.pure_bind ..).trans
      (ih (next_base (e := e) wishes h (bidding x)).1))))
variable (e) in
def drawn : (z : Making.Octet G) → Prog Refine.Moulin.Point Refine.Moulin.Point.Ans (Making.Octet.Ans G z)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr (.inl f)) => .ask (.inr f) .ret | .inl (.inr (.inr x)) => .ret (e (.inl x)) | .inr x => .ret (e (.inr x))
theorem fixed_drawn (K r d) (p : Making.Octets G α) : fixed d (p.via (drawn e)) = fixed (tab (tablesOf K r d) e) p := by
  induction p with
  | ret a => rfl
  | draw u k ih => exact congrArg u.bind (funext ih)
  | ask z k ih => rcases z with (z | z | z) | z <;> exact ih _
theorem lazy_has {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o : (z : Z) → V z} (ho : ∀ z, o z ∈ (ν z).support) (p : Prog Z V α) {a} :
    a ∈ (fixed o p).support → ∀ U : (z : Z) → Option (V z), (∀ z v, U z = some v → v = o z) → a ∈ (lazy ν p U).support := by
  induction p with
  | ret b => exact fun h _ _ => h
  | draw q k ih => exact fun h U u => let ⟨b, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h; (PMF.mem_support_bind_iff ..).2 ⟨b, m, ih b h U u⟩
  | ask z k ih =>
    intro h U u
    rcases c : U z with _ | v
    · simp only [lazy, c]
      refine (PMF.mem_support_bind_iff ..).2 ⟨o z, ho z, ih _ h _ fun y v ev => ?_⟩
      by_cases q : y = z
      · subst q; simp only [update_self] at ev; exact (Option.some.inj ev).symm
      · simp only [update_of_ne q] at ev; exact u y v ev
    · simp only [lazy, c]
      obtain rfl := u z v c
      exact ih _ h U u
/-- A bound from below by a program that some table makes true gives a chance above 0. -/
theorem upper_above (f : Refine.Moulin.Drawn → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ 0) (q : Prog Refine.Moulin.Point Refine.Moulin.Point.Ans Prop) (d₀) (h₀ : True ∈ (fixed d₀ q).support)
    (h : ∀ d, c * fixed d q True ≤ f d) (h' : ∀ d, f d ≤ 1) : 0 < upper f := by
  have : IsProbabilityMeasure Refine.Moulin.Drawn.dist := by unfold Refine.Moulin.Drawn.dist; infer_instance
  have := countable_drawn
  have _ : ∀ z : Refine.Moulin.Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have pos : lazy Refine.Moulin.Point.dist q (fun _ => none) True ≠ 0 := (PMF.mem_support_iff _ _).1 (lazy_has (fun z => by
    rcases z with z | z <;> cases z <;> exact PMF.mem_support_uniformOfFintype _) q h₀ _ nofun)
  rw [← avg_true, lazy_eq_integral] at pos
  refine ENNReal.toReal_pos (fun e => mul_ne_zero hc pos (le_zero_iff.1 (le_of_le_of_eq (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_) e))) (ne_top_of_le_ne_top
    ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le h' (by simp)))))
  refine (lintegral_const_mul c (measurable_fixed q _)).symm.trans_le ?_
  exact lintegral_mono fun d => ((congrArg (c * ·) (avg_true _)).trans_le (h d)).trans (hu d)

/-! ## The run of three machines -/
open MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen MoulinMajority.ByteMove.Run
theorem next_eq {c} (h : Base T X seeds hedge spare c) (x : Party G × Bid) (s : Brief (G := G) (.inr x.2)) :
    (next T X e seeds hedge spare (bidding x) c).2 = (Hop.eval (tab X e) ((Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer (.step x.1 0 (.inr x.2)) c)).2 := by
  have := eval_mem (tab X e) ((passed T X.K (bidding x)).serve (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer c)
  rw [fixed_next (e := e) h, PMF.mem_support_pure_iff] at this
  rw [← this, passed, if_pos s]
  exact congrArg Prod.snd (Hop.eval_bind ..)
theorem pieces : ∀ n < 27, (F n).length ≤ 8 ∧ ∀ f ∈ F n, (f.senders tK).length ≤ 3 ∧ Form.size (f.piece tK).1 ≤ 2 ^ 30 ∧ ¬ (f matches .packed _) := by
  have d : ∀ b, Form.size (dealForm tK b) ≤ 2 ^ 30 := by
    have w : tK.width = 2 := by rw [Task.width, dealers, kind.f]; rfl
    simp only [dealForm, w]; decide +kernel
  intro n hn
  interval_cases n <;> simp [F, MoulinMajority.ByteMove.Run.at', Task.rounds, checkRounds, Field.senders, Field.piece, olds, dealers, Seen.groups, shaped.news] <;>
    first | exact ⟨d _, d _⟩ | simp [Form.size, width]
theorem private_short (b i) {n} (hn : n < 27) : (privateOf tK (F n) b (fun _ _ => zeros 1568) i).length < 2 ^ 40 := by
  obtain ⟨a, h⟩ := pieces n hn
  have flat {β : Type} (l : List β) (u : β → Bytes) (k m : ℕ) (hl : l.length ≤ k) (hu : ∀ x ∈ l, (u x).length ≤ m) : (l.flatMap u).length ≤ k * m := by
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ m fun y my => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my; exact hu x mx).trans (by
      rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ hl)
  refine (flat _ _ 8 (3 * 2 ^ 31) a fun f m => ?_).trans_lt (by norm_num)
  obtain ⟨s, p, k⟩ := h f m
  refine flat _ _ 3 _ (by cases f <;> first | exact (k rfl).elim | exact (List.length_filter_le ..).trans s) fun j _ => ?_
  cases f <;> first | exact (k rfl).elim | (simp only [zeros, List.length_append, List.length_replicate, Byte.pack_length _, List.length_nil, Field.piece] at p ⊢; omega)
theorem about_short : about.length < 2 ^ 60 := by
  rw [about, MoulinMajority.Witness.trio_on_zero, show (univ : Finset Sit).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]; decide +kernel
theorem bid_short (S n j) (hn : n < 28) : Brief (G := Tri) (.inr (bid S n j)) := by
  unfold bid; split_ifs with c
  · exact ⟨by rw [parts_eq]; decide +kernel, about_short⟩
  · show (replyTo ..).length < _
    have a := short (S.B (n - 1)) (fun _ => zeros 64) (fun _ => List.length_replicate) (n := n - 1) (by omega)
    have p := private_short (S.B (n - 1)) j (n := n - 1) (by omega)
    have z : (if n - 1 ≤ 1 then [] else zeros 48).length ≤ 48 := by split_ifs <;> simp [zeros]
    simp only [replyTo, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le], show (zeros 192).length = 192 from List.length_replicate]
    omega
theorem run : ∃ g f l key, (∀ x ∈ l, Brief (G := Tri) (.inr x.2)) ∧ Ends key (Seen.after (tableAt g f 0) l start) := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, tb⟩ := tablePart S.g S.T ok.plain
  obtain ⟨a, q, -, st⟩ := tb 0
  obtain ⟨l, s, h⟩ := all_rounds (N := 28)
    (X := fun n D => ∃ l, (∀ x ∈ l, Brief (G := Tri) (.inr x.2)) ∧ Seen.Stands S n D (Seen.after (tableAt S.g f 0) l start))
    (fun n hn D j hj ⟨l, s, h⟩ => ⟨l ++ [(j, bid S n j)], fun x m => (List.mem_append.1 m).elim (s x) fun m => by rw [List.mem_singleton.1 m]; exact bid_short S n j hn, by
      rw [after_snoc]
      generalize Seen.after (tableAt S.g f 0) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (bid S n j) h.clear (by unfold bid; split_ifs; exacts [.inl rfl, .inr ⟨_, rfl⟩])
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃⟩ := steps ok formPart (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃⟩)
    (fun n _ ⟨l, s, h⟩ => ⟨l, s, h.clear, fun j => lvl_next n j ▸ h.desk j, h.marks, fun j => lvl_next n j ▸ h.line j, fun ⟨j, v⟩ => h.stored ⟨j, lvl_next n j ▸ v⟩⟩)
    ⟨[], nofun, stands_start S⟩ 28 le_rfl
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := h.ends
  exact ⟨S.g, f, l, S.key, s, e₁, e₂, e₃, e₄, fun i _ => e₅ i⟩
theorem tri_laid : Laid Tri := ⟨MoulinMajority.Witness.trio_ok 1, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, MoulinMajority.Witness.trio_on_zero]; decide
  · rw [show Tri.members ρ = ∅ from eq_empty_of_forall_notMem fun j m => h ((mem_filter.1 m).2.symm.trans (Nat.div_eq_of_lt j.2))]; simp⟩
theorem stores_holds : Stores := fun wide => by
  obtain ⟨g, f, l, key, s, h⟩ := run
  have len (x : Dig) : (Seen.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have suits : Suits Seen.site Tri Seen.kem := ⟨tri_laid, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
  refine ⟨Tri, Seen.site, Seen.kem, l, key, suits, MoulinMajority.Witness.trio_on_zero, by decide, rfl, fun r => ?_⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun | .inl x => tableAt g f 0 (.inl (.inr (.inr x))) | .inr x => tableAt g f 0 (.inr x)
  let d₀ : Refine.Moulin.Drawn := fun | .inl z => g z | .inr x => f x
  let q := ((fun y => Ends key y.2) <$> ((asking l).via (passed Seen.site Seen.kem)).serve rule.answer start).via (drawn e)
  have eq (d) : fixed d q = .pure (Ends key (nexts Seen.site (tablesOf Seen.kem r d) e seed 0 0 l (first Seen.site (tablesOf Seen.kem r d) seed 0 0))) := by
    rw [fixed_drawn Seen.kem r d, Hop.fixed_map]
    have : start = first Seen.site (tablesOf Seen.kem r d) seed 0 0 := by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
    rw [this]
    exact (congrArg (PMF.map _) (fixed_asking (X := tablesOf Seen.kem r d) l first_base)).trans (PMF.pure_map ..)
  have low {β γ : Type} (p : PMF β) (f : β → PMF γ) (b a) : p b * f b a ≤ p.bind f a := by rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b a) b
  refine upper_above _ (unif (Sit → Dig) 0 * unif (Sit → Dig) seed) (mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))
    ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))) q d₀ ?_ (fun d => ?_) fun d => PMF.coe_le_one _ _
  · rw [eq, PMF.mem_support_pure_iff]
    refine (eq_true ?_).symm
    have t : tab (tablesOf Seen.kem r d₀) e = tableAt g f 0 := funext fun z => by rcases z with (z | z | z) | z <;> rfl
    have same (l : List (Sit × Bid)) (s : ∀ x ∈ l, Brief (G := Tri) (.inr x.2)) (c) (b : Base Seen.site (tablesOf Seen.kem r d₀) seed 0 0 c) :
        nexts Seen.site (tablesOf Seen.kem r d₀) e seed 0 0 l c = Seen.after (tableAt g f 0) l c := by
      induction l generalizing c with
      | nil => rfl
      | cons x l ih =>
        refine (ih (fun y m => s y (by simp [m])) _ (next_base (e := e) wishes b (bidding x)).1).trans (Eq.trans ?_ (after_cons _ x l c).symm)
        exact congrArg (Seen.after _ l) ((next_eq b x (s x (by simp))).trans (by rw [t]; rfl))
    rw [same l s _ first_base, show first Seen.site (tablesOf Seen.kem r d₀) seed 0 0 = start by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl]
    exact h
  · rw [eq, mul_assoc]
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ 0 True)
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ (fun seed => .pure (Chosen.Kept (ends Seen.site (tablesOf Seen.kem r d) l seed 0) key)) seed True)
    by_cases c : Ends key (nexts Seen.site (tablesOf Seen.kem r d) e seed 0 0 l (first Seen.site (tablesOf Seen.kem r d) seed 0 0))
    · rw [eq_true c, eq_true (kept (X := tablesOf Seen.kem r d) suits l key c)]
    · rw [eq_false c, PMF.pure_apply_of_ne _ _ (by simp)]; exact zero_le
end Refine.MoulinSealedBound.Chosen
