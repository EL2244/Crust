import MoulinHelped.Sealed.OnBytes.Proof.CountsBooks
/-! # The counts of the books and of the reduction, and their gains -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {u : Call G → ℕ} {Kn Kn' : Sown G → Prop} {o m e : ℕ}

def mendedDesk (b : Books D) (i : Party G) : Desk G V := { b.desk i with procs := fun p => ((b.desk i).procs p).map (b.mended i) }
def shadow (b : Books D) (i : Party G) (x : Command (types G V) ⊕ Order G V) : Calls G (Said G × Desk G V) :=
  ((mendedDesk b i).step i D (b.kept.map fun z => (z.1, z.2, 0)) x).via (b.mock i)
def afterShadow (b : Books D) (i : Party G) (x : Command (types G V) ⊕ Order G V) (y : Said G × Desk G V) : Act D (Said G) := match x with
  | .inr (.give p z) => match (mendedDesk b i).procs p, y.2.procs p with
    | some a, some a' => (·, y.1.2) <$> truly i a a' z y.1.1
    | _, _ => pure y.1
  | _ => pure y.1
theorem giving_run (b : Books D) (i x) : (giving i x).run b =
    shadow b i x >>= fun y => (afterShadow b i x y).run { b with desk := update b.desk i y.2 } := by
  show (shadow b i x >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]; rfl
theorem mended_fit {b : Books D} (hb : b.Fit Kn) (i p) : ∀ a ∈ (mendedDesk b i).procs p, a.Fit i ∧ (a.memory = {} ∨ Kn (a.sown i)) := fun a v => by
  obtain ⟨a₀, v₀, rfl⟩ := Option.map_eq_some_iff.1 v
  obtain ⟨f, k⟩ := hb.1 i p a₀ v₀
  refine ⟨⟨f.1, fun j y w => ?_, f.2.2.1, fun j z => ?_⟩, k.imp_left fun w => by simp only [Books.mended, w]; rfl⟩
  · obtain ⟨y₀, w₀, rfl⟩ := Option.map_eq_some_iff.1 w
    exact f.2.1 j y₀ w₀
  obtain ⟨hi, r, w, s⟩ := f.2.2.2 j z
  refine ⟨hi, _, congrArg (Option.map _) w, s.1, fun κ m x m' => s.2 κ m x ?_⟩
  revert m'; unfold told; dsimp only; split <;> simp_all
/-- The weight of the answer to a shadow. -/
def mockFee (u : Call G → ℕ) (o m e : ℕ) : Want G → ℕ
  | .verdict .. => m | .ora _ => o | .hash _ | .nonce _ | .check .. | .expects .. => e | .due _ s _ => #s * e
  | .pub (.streams ..) | .pub (.bindKey ..) | .pub (.bindSeed ..) | .pub (.dither ..) => 0 | .pub x => u (.inr (.cell (.base x))) | _ => 0
theorem mock_rates {tk} (h : Fees u Kn o m e tk) (i : Party G) : Rates i (mockFee u o tk e) o e 0 e 0 0 e 0 (128 * e) e 0 tk := by
  constructor <;> intros <;> first | exact le_rfl | exact Nat.zero_le _ | exact Nat.mul_le_mul_right _ ‹_› | exact h.cell _ trivial
theorem pay_mock {tk} (h : Fees u Kn o m e tk) (b : Books D) (i y) : Pay u (b.mock i y) (mockFee u o tk e y) fun _ => True := by
  cases y with
  | ora z => exact .ask (Sum.inl (Move.online (.ora z), none)) id (h.ora z) fun _ => trivial
  | hash => exact pay_cell h _ trivial
  | nonce => exact pay_cell h _ trivial
  | check => rw [Books.mock]; split_ifs; exacts [.map _ (pay_echo h ..), .ret trivial]
  | due => rw [Books.mock]; split_ifs; exacts [.map _ (pay_sum h _ _ le_rfl), .ret trivial]
  | expects => rw [Books.mock]; split_ifs; exacts [.map _ (pay_mark h ..), .ret trivial]
  | verdict => rw [Books.mock]; split; exacts [.ret trivial, .map _ (.ask (Sum.inl (Move.online (.peek ..), none)) id (h.peek ..) fun _ => trivial), .ret trivial]
  | pub x => cases x <;> first | exact .ret trivial | exact .ask (Sum.inr _) id le_rfl fun _ => trivial
  | _ => exact .ret trivial
/-- The input that the shadow reads from bytes. -/
def readBy (b : Books D) (i : Party G) (p : ℕ) (y : Feed) : Calls G (Input G V) :=
  (((b.desk i).procs p).elim (pure .pass) fun a => (b.mended i a).reads i D (b.kept.map fun z => (z.1, z.2, 0)) y).via (b.mock i)
theorem pay_readBy {tk} (h : Fees u Kn o m e tk) (b : Books D) (i p y) : Pay u (readBy b i p y) e fun _ => True := by
  refine Pay.via (w := mockFee u o tk e) ?_ (pay_mock h b i)
  cases (b.desk i).procs p
  exacts [.ret trivial, pay_reads (mock_rates h i) y]
/-- The word in bytes, and the books after a failed step has erased the batch. -/
def afterFeed (b : Books D) (i : Party G) (p : ℕ) (y : Feed) (x : Input G V) (r : Said G × Books D) : Said G × Books D :=
  ((printed i D ((r.2.desk i).face p y) r.1.1, r.1.2), if ((b.desk i).procs p).any fun a => (b.mended i a).falls i D x r.1.1 then
    { r.2 with desk := update r.2.desk i ((r.2.desk i).erase p) } else r.2)
theorem feed_run (b : Books D) (i p y) : (stepping i (.inr (.feed p y))).run b = readBy b i p y >>= fun x =>
    afterFeed b i p y x <$> (giving i (.inr (.give p x))).run b := by
  show (readBy b i p y >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  rw [pure_bind, map_eq_pure_bind]
  show (giving i (.inr (.give p x))).run b >>= _ = _
  refine congrArg _ (funext fun ⟨z, s⟩ => ?_)
  unfold afterFeed; split_ifs with c
  · exact (congrArg (fun z : Act D (Said G) => z.run s) (if_pos c)).trans rfl
  · exact (congrArg (fun z : Act D (Said G) => z.run s) (if_neg c)).trans rfl
theorem fit_feed {b : Books D} {i p y x r} (h : r.2.Fit Kn) : (afterFeed b i p y x r).2.Fit Kn := by
  unfold afterFeed; dsimp only; split
  swap; · exact h
  refine ⟨fun j => ?_, h.2⟩
  by_cases e : j = i
  · subst e; simp only [update_self]
    exact erase_keeps (P := fun _ a => a.Fit j ∧ (a.memory = {} ∨ Kn (a.sown j))) (h.1 j) (fun _ _ u => u) p
  · simp only [update_of_ne e]; exact h.1 j
theorem step_cases' (i : Party G) (x : Command (types G V) ⊕ Order G V) :
    (∃ p y, x = .inr (.feed p y)) ∨ (∀ p y, x ≠ .inr (.feed p y)) ∧ stepping (D := D) i x = giving i x := by
  rcases x with x | _ | _ | _ | ⟨p, y⟩
  exacts [.inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inl ⟨p, y, rfl⟩]
/-- What the step of a shadow keeps. -/
def Shadowed (b : Books D) (i : Party G) (x : Command (types G V) ⊕ Order G V) (y : Said G × Desk G V) : Prop := (mendedDesk b i).After i x y.2 ∧
  ∀ p z, x = .inr (.give p z) → y.1.1 = .nothing ∨ ∃ a a', (mendedDesk b i).procs p = some a ∧ y.2.procs p = some a' ∧
    (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i)
theorem pay_shadow {tk} (h : Fees u Kn o m e tk) (hG : G.Ok) {b : Books D} (hb : b.Fit Kn) (i x) (nf : ∀ p y, x ≠ .inr (.feed p y)) :
    Pay u (shadow b i x) (1024 * o + tk + (G.n * e + 261 * e)) (Shadowed b i x) := by
  exact ((pay_desk (mock_rates h i) hG (fun p a v => (mended_fit hb i p a v).1) x nf).via (pay_mock h b i)).up (by unfold rate; omega)
theorem pay_after {tk} (h : Fees u Kn' o m e tk) (hG : G.Ok) {b : Books D} (hb : b.Fit Kn) {i x y} (hy : Shadowed b i x y) (up : ∀ s, Kn s → Kn' s)
    (new : ∀ p z a', x = .inr (.give p z) → z matches .first .. → y.2.procs p = some a' → Kn' (a'.sown i)) :
    Pay u ((afterShadow b i x y).run { b with desk := update b.desk i y.2 }) (387 * m + (129 * (G.n * e) + 33666 * e)) fun r => r.2.Fit Kn' := by
  have old {p a} (v : (mendedDesk b i).procs p = some a) (w : a.memory ≠ {}) : Kn' (a.sown i) := up _ ((mended_fit hb i p a v).2.resolve_left w)
  have fit : Books.Fit { b with desk := update b.desk i y.2 } Kn' := by
    refine ⟨fun j p a v => ?_, fun z v => (hb.2.1 z v).imp_right (up _), hb.2.2⟩
    by_cases w : j = i
    swap; · simp only [update_of_ne w] at v; exact (hb.1 j p a v).imp_right (·.imp_right (up _))
    subst w; simp only [update_self] at v
    obtain ⟨f, w | ⟨⟨q, w⟩, -⟩ | ⟨z, a₀, rfl, w, -, w' | ⟨w₁, w₂⟩⟩⟩ := hy.1 p a v
    exacts [⟨f, .inl w⟩, ⟨f, (mended_fit hb j q a w).2.imp_right (up _)⟩, ⟨f, .inr (new p z a rfl w' v)⟩, ⟨f, .inr (w₂ j ▸ old w w₁)⟩]
  refine Pay.mono (P := fun r => r.2.Fit Kn' ∧ True) (Does.out (T := fun _ => True) ?_ _ fit) le_rfl fun _ v => v.1
  unfold afterShadow; split
  swap; · exact .ret trivial
  rename_i p z; split
  swap; · exact .ret trivial
  rename_i a a' v v'
  refine .map _ (does_truly h hG (mended_fit hb i p a v).1.1 (hy.1 p a' v').1.1 z _ ((hy.2 p z rfl).imp_right fun ⟨a₀, a₁, w, w', k⟩ => ?_))
  cases v.symm.trans w; cases v'.symm.trans w'
  exact k.elim (fun k => ⟨new p z _ rfl k v', .inl k⟩) fun k => ⟨k.2 i ▸ old v k.1, .inr (old v k.1)⟩
/-- The weight of one step of the books. -/
def fee (G : Setup) (o m e : ℕ) : ℕ := 1024 * o + 388 * m + (130 * (G.n * e) + 33928 * e)
theorem pay_front (h : Fees u (fun _ => True) o m e) (hG : G.Ok) (x) {b : Books D} (nx : ¬ Threshold.Move.isOracle x) (hb : b.Fit fun _ => True) :
    Pay u (front x b) (fee G o m e) fun r => r.2.Fit fun _ => True := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt => exact .ret hb
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [front]; split_ifs
    swap; · exact .ret hb
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay u ((giving i x).run b) (1024 * o + m + (G.n * e + 261 * e) + (387 * m + (129 * (G.n * e) + 33666 * e))) fun r => r.2.Fit fun _ => True := by
      rw [giving_run]; exact Pay.bind (pay_shadow h hG hb i x nf) fun y hy => pay_after h hG hb hy (fun _ => id) fun _ _ _ _ _ _ => trivial
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (D := D) i x
    · rw [feed_run]
      exact Pay.map _ ((Pay.bind (pay_readBy h b i p y) fun z _ => Pay.map _ ((give (.inr (.give p z)) fun _ _ e => nomatch e).mono le_rfl fun _ => fit_feed)).up (by unfold fee; omega))
    · rw [e]; exact Pay.map _ ((give x nf).up (by unfold fee; omega))
theorem pay_tests (h : Fees u (fun _ => True) 0 0 0 1) (hG : G.Ok) (x) {b : Books D} (nx : ¬ Threshold.Move.isOracle x) (hb : b.Fit fun _ => True) :
    Pay u (front x b) 1 fun r => r.2.Fit fun _ => True := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt => exact .ret hb
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [front]; split_ifs
    swap; · exact .ret hb
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay u ((giving i x).run b) 1 fun r => r.2.Fit fun _ => True := by
      rw [giving_run]; exact (Pay.bind (pay_shadow h hG hb i x nf) fun y hy => pay_after h hG hb hy (fun _ => id) fun _ _ _ _ _ _ => trivial).up (by omega)
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (D := D) i x
    · rw [feed_run]
      exact Pay.map _ ((Pay.bind (pay_readBy h b i p y) fun z _ => Pay.map _ ((give (.inr (.give p z)) fun _ _ e => nomatch e).mono le_rfl fun _ => fit_feed)).up (by omega))
    · rw [e]; exact Pay.map _ (give x nf)
theorem pay_first {tk} (h : Fees u Kn o m e tk) {n} (hD : Pay (fun x => u (.inl (x, none))) D.driver n fun _ => True) :
    Pay u (first D) (n + m) fun r => r.2.Fit Kn := by
  refine Pay.up (n := n + (m + (_ * 0 + (0 + 0)))) (Pay.bind (hD.via fun x => .ask (Sum.inl (x, none)) id le_rfl fun _ => trivial) fun _ _ =>
    Pay.bind (pay_move h (.online .look) nofun) fun _ _ => Pay.bind (.mapM _ fun _ _ => .map _ fun _ _ => trivial) fun _ _ =>
    Pay.bind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => .ret ⟨fun _ _ _ v => (by cases v), fun _ v => (by cases v), fun _ v => by cases v⟩) (by omega)
variable {ω : Type} {pick : Pick D α ω}
theorem pay_last {tk} (h : Fees u Kn o m e tk) (f) (b : Books D) : Pay u (lastBy pick f b) m fun _ => True :=
  Pay.bind (m := 0) (pay_move h (.online .look) nofun) fun _ _ => .ret trivial
/-- A call of the adversary costs one call below. -/
theorem pay_oracle {k} (z) (b : Books D) {P : Books D → Prop} (hb : P b) (h₁ : ∀ z, u (.inl (.online (.ora z), none)) ≤ k) (h₂ : ∀ x, u (.inr (.ask x)) ≤ k)
    (h₃ : ∀ c, Cell.Plain c → u (.inr (.cell c)) ≤ k) : Pay u (front (.oracle z) b) k fun r => P r.2 := by
  rcases z with z | x
  · exact .map _ (.ask (Sum.inl (Move.online (.ora z), none)) id (h₁ z) fun _ => hb)
  refine .map _ ?_
  cases x with
  | cover l y v i => rw [Books.ask]; cases b.pads.lookup (l, y, v, i); exacts [.ask (Sum.inr _) id (h₃ _ trivial) fun _ => hb, .ret hb]
  | markHash => rw [Books.ask]; split_ifs <;> exact .ask (Sum.inr _) id (h₃ _ trivial) fun _ => hb
  | _ => exact .ask (Sum.inr (Aid.ask _)) id (h₂ _) fun _ => hb

/-! ## The books are blind -/
theorem books_few {β : Type} (hG : G.Ok) (f : Call G → Option β) (g : Sown G → β) (h : ∀ K, Fees (outside f K) (g · ∈ K) 0 0 0) (h₀ : ∀ x, f (.inl (x, none)) = none)
    (h₁ : ∀ x, f (.inr (.ask x)) = none) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Few f ((booksBy D pick).run A ()) ∅ M := by
  rw [books_play]
  refine Lists.play (Inv := fun b K => b.Fit (g · ∈ K)) (pay_first (n := 0) (h ∅) ?_) (fun x b K S hb l => ?_) (fun y b K => pay_last (h K) y b) hM
  · simp only [outside, h₀]; exact Pay.free _
  have same {y : Threshold.Move.Reply x × Books D} (w : y.2.Fit (g · ∈ K)) {S} (l : S ⊆ K) :
      ∃ K', y.2.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat := ⟨K, w, l, Nat.le_add_right ..⟩
  cases x with
  | oracle z => exact ((pay_oracle z b (P := (·.Fit (g · ∈ K))) hb (h K).ora (fun x => by simp [outside, h₁]) (h K).cell).named l).mono fun _ _ v => same v.1 v.2
  | corrupt => exact same hb l
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [front]; split_ifs
    swap; · exact same hb l
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) {S} (l : S ⊆ K) : Lists f ((giving i x).run b) S fun r S =>
        ∃ K', r.2.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + 1 := by
      rw [giving_run]
      refine (((pay_shadow (h K) hG hb i x nf).up (m := 0) (by omega)).named l).bind fun y S ⟨hy, l⟩ => ?_
      obtain ⟨K', up, new, c⟩ : ∃ K' : Finset β, K ⊆ K' ∧ (∀ p z a', x = .inr (.give p z) → y.2.procs p = some a' → z matches .first .. → g (a'.sown i) ∈ K') ∧ #K' ≤ #K + 1 := by
        by_cases v : ∃ p z a', x = .inr (.give p z) ∧ y.2.procs p = some a'
        · obtain ⟨p, z, a', rfl, v⟩ := v
          exact ⟨insert (g (a'.sown i)) K, subset_insert .., fun _ _ _ w w' _ => by cases w; cases v.symm.trans w'; exact mem_insert_self .., card_insert_le ..⟩
        · exact ⟨K, Subset.refl _, fun p z a' w w' _ => (v ⟨p, z, a', w, w'⟩).elim, Nat.le_succ _⟩
      exact (((pay_after (h K') hG hb hy (fun _ v => up v) fun p z a' w k w' => new p z a' w w' k).up (m := 0) (by omega)).named (l.trans up)).mono
        fun r S v => ⟨K', v.1, v.2, c⟩
    rw [map_eq_pure_bind]
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (D := D) i x
    · rw [feed_run, LawfulMonad.bind_assoc]
      refine ((pay_readBy (h K) b i p y).named l).bind fun z S ⟨_, l⟩ => ?_
      rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
      exact (give (.inr (.give p z)) (fun _ _ e => nomatch e) l).bind fun r S ⟨K', v, v'⟩ => ⟨K', fit_feed v, v'⟩
    · rw [e]; exact (give x nf l).bind fun r S v => v
theorem books_calls (hG : G.Ok) (c : Call G → Bool) (h : Fees (fun x => (c x).toNat) (fun _ => True) o m e) {n₀ j q A M}
    (hD : Law.Calls (fun x => c (.inl (x, none))) D.driver n₀) (h₁ : ∀ z, (c (.inl (.online (.ora z), none))).toNat ≤ j) (h₂ : ∀ x, (c (.inr (.ask x))).toNat ≤ j)
    (h₃ : ∀ y, Cell.Plain y → (c (.inr (.cell y))).toNat ≤ j) (hM : Common.Sends Threshold.Move.isOracle A M)
    (hq : j = 0 ∨ ∀ i, Law.Calls Threshold.Move.isOracle (A i) q) : Law.Calls c ((booksBy D pick).run A ()) (n₀ + m + (fee G o m e * M + j * q + m)) := by
  rw [books_play]
  refine (Pay.play (o := Threshold.Move.isOracle) (Inv := (·.Fit fun _ => True)) (k := fee G o m e) (pay_first h (by simpa using Pay.ofCalls (k := 1) hD fun _ => by simp)) (fun x b hb => ?_)
    (fun y b _ => pay_last h y b) hM hq).calls
  by_cases v : x.isOracle
  · rw [if_pos v]
    rcases x with z | _ | _ | _
    exacts [pay_oracle z b (P := (·.Fit fun _ => True)) hb h₁ h₂ h₃, (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact pay_front h hG x v hb
theorem books_tests (hG : G.Ok) {n₀ A M} (hD : Law.Calls Move.isPeek D.driver n₀) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Law.Calls (Sum.elim (fun y => y.1.isPeek) fun _ => false) ((booksBy D pick).run A ()) (n₀ + M) := by
  have no (x : Move G) (v : ¬ apart x) : x.isPeek = false := Bool.eq_false_iff.2 fun w => v (by simp [apart, w])
  have h : Fees (G := G) (fun x => (Sum.elim (fun y => y.1.isPeek) (fun _ => false) x).toNat) (fun _ => True) 0 0 0 1 :=
    ⟨fun _ => le_rfl, fun x v => by simp [no x v], fun x s y v _ => by simp [no x v], fun _ _ => le_rfl,
      fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => rfl,
      fun _ _ => le_rfl⟩
  rw [books_play]
  refine Law.calls_mono (Pay.play (o := Threshold.Move.isOracle) (Inv := (·.Fit fun _ => True)) (k := 1) (j := 0) (q := 0)
    (pay_first h (by simpa using Pay.ofCalls (k := 1) hD fun _ => by simp)) (fun x b hb => ?_) (fun y b _ => pay_last h y b) hM (.inl rfl)).calls (by omega)
  by_cases v : x.isOracle
  · rw [if_pos v]
    rcases x with z | _ | _ | _
    exacts [pay_oracle z b (P := (·.Fit fun _ => True)) hb (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => le_rfl, (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact pay_tests h hG x v hb
theorem books_blind (hG : G.Ok) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Blind ((booksBy D pick).run A) M where
  cells := by
    refine Law.calls_mono (books_calls (o := 0) (m := 0) (e := 0) (j := 0) (q := 0) (n₀ := 0) hG _ ?_ (Pay.calls (P := fun _ => True) (Pay.free _)) (fun _ => le_rfl) (fun _ => le_rfl) ?_ hM (.inl rfl)) (by simp [fee])
    · refine ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun c p => ?_, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => rfl, fun _ _ => le_rfl⟩
      rcases c with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · cases x <;> first | exact le_rfl | exact p.elim | simp [show ¬ _ from p]
      all_goals first | exact le_rfl | exact p.elim
    · intro c p
      rcases c with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · cases x <;> first | exact le_rfl | exact p.elim | simp [show ¬ _ from p]
      all_goals first | exact le_rfl | exact p.elim
  rids := books_few hG _ (·.rid) (fun K => by constructor <;> intros <;> simp [outside, *]) (fun _ => rfl) (fun _ => rfl) hM
  sown := books_few hG _ id (fun K => by constructor <;> intros <;> simp_all [outside]) (fun _ => rfl) (fun _ => rfl) hM
end MoulinHelped.Sealed.OnBytes
