import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsFall
/-! # The counts of the books -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {u : Call G → ℕ} {Kn Kn' : Sown G → Prop} {o m e c : ℕ} {F : List (Party G)}

def mendedDesk (b : Books D) (i : Party G) : Desk G V := { b.desk i with procs := fun p => ((b.desk i).procs p).map (b.mended i) }
/-- The draw that a step notes. -/
def drewBy (i : Party G) (x : Command (types G V) ⊕ Order G V) (y : Said G) : List (Party G × Source) :=
  match x, y.1 with | .inr (.start _ _ s _), .nonce _ => [(i, s)] | _, _ => []
section
variable [Bad]
def shadow (b : Books D) (i : Party G) (x : Command (types G V) ⊕ Order G V) : Calls G (Said G × Desk G V) :=
  ((mendedDesk b i).step i D (b.kept.map fun z => (z.1, z.2, 0)) x).via (b.mock i)
def afterShadow (b : Books D) (i : Party G) (x : Command (types G V) ⊕ Order G V) (y : Said G × Desk G V) : Deed D (Said G) := match x with
  | .inr (.give p z) => match (mendedDesk b i).procs p, y.2.procs p with
    | some a, some a' => (·, y.1.2) <$> truly i a a' z y.1.1
    | _, _ => pure y.1
  | _ => pure y.1
theorem giving_run (b : Books D) (i x) : (giving i x).run b =
    shadow b i x >>= fun y => (afterShadow b i x y).run { b with desk := update b.desk i y.2, vault.sources := drewBy i x y.1 ++ b.vault.sources } := by
  show (shadow b i x >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]; rfl
end
theorem mended_fit {b : Books D} (hb : Fit Kn o m e F c b) (i p) : ∀ a ∈ (mendedDesk b i).procs p, a.Fit ∧ (a.memory = {} ∨ Kn (a.sown i)) := fun a v => by
  obtain ⟨a₀, v₀, rfl⟩ := Option.map_eq_some_iff.1 v
  obtain ⟨f, k⟩ := hb.1 i p a₀ v₀
  refine ⟨⟨f.1, fun j y w => ?_⟩, k.imp_left fun w => by simp only [Books.mended, w]; rfl⟩
  obtain ⟨y₀, w₀, rfl⟩ := Option.map_eq_some_iff.1 w
  exact f.2 j y₀ w₀
/-- The weight of the answer to a shadow. -/
def mockFee (u : Call G → ℕ) (o e : ℕ) : Want G → ℕ
  | .ora _ => o | .hash _ | .nonce _ | .check .. | .expects .. => e | .due _ s _ => #s * e
  | .pub (.streams ..) | .pub (.bindKey ..) | .pub (.bindSeed ..) | .pub (.dither ..) => 0 | .pub x => u (.inr (.cell (.base x))) | _ => 0
theorem mock_rates (h : Fees u Kn o m e) : Rates (mockFee u o e) o e 0 e 0 0 e 0 (128 * e) e := by
  constructor <;> intros <;> first | exact le_rfl | exact Nat.zero_le _ | exact Nat.mul_le_mul_right _ ‹_› | exact h.cell _ trivial
section
variable [Bad]
theorem pay_mock (h : Fees u Kn o m e) (b : Books D) (i y) : Pay u (b.mock i y) (mockFee u o e y) fun _ => True := by
  cases y with
  | ora z => exact .ask (Sum.inl (Act.move (.online (.ora z)), none)) id (h.ora z) fun _ => trivial
  | hash => exact pay_cell h _ trivial
  | nonce => exact pay_cell h _ trivial
  | check => rw [Books.mock]; split_ifs; exacts [.map _ (pay_echo h ..), .ret trivial]
  | due => rw [Books.mock]; split_ifs; exacts [.map _ (pay_sum h _ _ le_rfl), .ret trivial]
  | expects => rw [Books.mock]; split_ifs; exacts [.map _ (pay_mark h ..), .ret trivial]
  | pub x => cases x <;> first | exact .ret trivial | exact .ask (Sum.inr _) id le_rfl fun _ => trivial
  | _ => exact .ret trivial
/-- The input that the shadow reads from bytes. -/
def readBy (b : Books D) (i : Party G) (p : ℕ) (y : Feed) : Calls G (Input G V) :=
  (((b.desk i).procs p).elim (pure .pass) fun a => (b.mended i a).reads i D (b.kept.map fun z => (z.1, z.2, 0)) y).via (b.mock i)
theorem pay_readBy (h : Fees u Kn o m e) (b : Books D) (i p y) : Pay u (readBy b i p y) e fun _ => True := by
  refine Pay.via (w := mockFee u o e) ?_ (pay_mock h b i)
  cases (b.desk i).procs p
  exacts [.ret trivial, pay_reads (mock_rates h) y]
theorem feed_run (b : Books D) (i p y) : (stepping i (.inr (.feed p y))).run b = readBy b i p y >>= fun x =>
    (fun r => ((printed i D ((r.2.desk i).face p y) r.1.1, r.1.2), r.2)) <$> (giving i (.inr (.give p x))).run b := by
  show (readBy b i p y >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  rw [pure_bind, map_eq_pure_bind]; rfl
theorem step_cases' (i : Party G) (x : Command (types G V) ⊕ Order G V) :
    (∃ p y, x = .inr (.feed p y)) ∨ (∀ p y, x ≠ .inr (.feed p y)) ∧ stepping (D := D) i x = giving i x := by
  rcases x with x | _ | _ | _ | ⟨p, y⟩
  exacts [.inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inl ⟨p, y, rfl⟩]
/-- What the step of a shadow keeps. -/
def Shadowed (b : Books D) (i : Party G) (x : Command (types G V) ⊕ Order G V) (y : Said G × Desk G V) : Prop := (mendedDesk b i).After x y.2 ∧
  ∀ p z, x = .inr (.give p z) → y.1.1 = .nothing ∨ ∃ a a', (mendedDesk b i).procs p = some a ∧ y.2.procs p = some a' ∧
    (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i)
theorem pay_shadow (h : Fees u Kn o m e) (hG : G.Fit) {b : Books D} (hb : Fit Kn o m e F c b) (i x) (nf : ∀ p y, x ≠ .inr (.feed p y)) :
    Pay u (shadow b i x) (1024 * o + (G.n * e + 261 * e)) (Shadowed b i x) := by
  exact ((pay_desk (mock_rates h) hG (fun p a v => (mended_fit hb i p a v).1) x nf).via (pay_mock h b i)).up (by unfold rate; omega)
theorem pay_after (h : Fees u Kn' o m e) (hG : G.Fit) {b : Books D} (hb : Fit Kn o m e F c b) {i x y} (hy : Shadowed b i x y) (up : ∀ s, Kn s → Kn' s)
    (new : ∀ p z a', x = .inr (.give p z) → z matches .first .. → y.2.procs p = some a' → Kn' (a'.sown i)) :
    Pay u ((afterShadow b i x y).run { b with desk := update b.desk i y.2, vault.sources := drewBy i x y.1 ++ b.vault.sources })
      (387 * m + (129 * (G.n * e) + 33537 * e)) fun r => Fit Kn' o m e F (c + 2 * e + (retold G o e + ripened G m e + 16384 * e)) r.2 := by
  have old {p a} (v : (mendedDesk b i).procs p = some a) (w : a.memory ≠ {}) : Kn' (a.sown i) := up _ ((mended_fit hb i p a v).2.resolve_left w)
  have fit : Fit Kn' o m e F (c + 2 * e) { b with desk := update b.desk i y.2, vault.sources := drewBy i x y.1 ++ b.vault.sources } := by
    refine ⟨fun j p a v => ?_, fun z v => (hb.2.1 z v).imp_right (up _), hb.2.2.1, hb.2.2.2.1, ?_⟩
    swap
    · have := sum_cap (l := drewBy i x y.1) (f := fun x => if x.1 ∈ F then 0 else 2 * e) (k := 2 * e) (n := 1) (fun _ => by split_ifs <;> omega)
        (by unfold drewBy; split <;> simp)
      have := hb.2.2.2.2
      simp only [saved, List.map_append, List.sum_append] at *; omega
    by_cases w : j = i
    swap; · simp only [update_of_ne w] at v; exact (hb.1 j p a v).imp_right (·.imp_right (up _))
    subst w; simp only [update_self] at v
    obtain ⟨f, w | ⟨⟨q, w⟩, -⟩ | ⟨z, a₀, rfl, w, -, w' | ⟨w₁, w₂⟩⟩⟩ := hy.1 p a v
    exacts [⟨f, .inl w⟩, ⟨f, (mended_fit hb j q a w).2.imp_right (up _)⟩, ⟨f, .inr (new p z a rfl w' v)⟩, ⟨f, .inr (w₂ j ▸ old w w₁)⟩]
  refine Pay.mono (Does.out (T := fun _ => True) ?_ _ fit) le_rfl fun _ v => v.1
  unfold afterShadow; split
  swap; · exact Does.grow (n := 0) (.ret trivial) (Nat.zero_le _) (Nat.le_add_right ..)
  rename_i p z; split
  swap; · exact Does.grow (n := 0) (.ret trivial) (Nat.zero_le _) (Nat.le_add_right ..)
  rename_i a a' v v'
  refine .map _ (does_truly h hG (mended_fit hb i p a v).1.1 (hy.1 p a' v').1.1 z _ ((hy.2 p z rfl).imp_right fun ⟨a₀, a₁, w, w', k⟩ => ?_))
  cases v.symm.trans w; cases v'.symm.trans w'
  exact k.elim (fun k => ⟨new p z _ rfl k v', .inl k⟩) fun k => ⟨k.2 i ▸ old v k.1, .inr (old v k.1)⟩
end
/-- The weight of one step of the books, with what it saves for later falls. -/
def fee (G : Setup) (o m e : ℕ) : ℕ := 34816 * o + 391 * m + (135 * (G.n * e) + 50700 * e)
/-- The books are fit, c pays for later falls, and each party that has fallen stands in the log. -/
def Rich (Kn : Sown G → Prop) (o m e : ℕ) (b : Books D) (c : ℕ) : Prop := ∃ F, Fit Kn o m e F c b ∧ ∀ j ∈ F, b.log.Corrupt j
theorem Rich.up {b : Books D} {c'} (h : Rich Kn o m e b c) (l : c ≤ c') : Rich Kn o m e b c' := let ⟨F, u, v⟩ := h; ⟨F, u.up l, v⟩
theorem owe_corrupt (h : Fees u Kn o m e) (hG : G.Fit) (j) {b : Books D} (hb : Rich Kn o m e b c) :
    Owe u (front (.corrupt j) b) (c + m) fun r => Rich Kn o m e r.2 := by
  obtain ⟨F, hb, log⟩ := hb
  rw [front]; split_ifs with v
  · exact ⟨F, hb.up (Nat.le_add_right ..), log⟩
  refine Owe.map _ ((owe_falling h hG hb fun w => v (log j w)).imp fun r k w => w.elim (fun w => ⟨F, w, fun i x => .tail _ (log i x)⟩)
    fun w => ⟨_, w, fun i x => (List.mem_append.1 x).elim (fun x => .tail _ (log i x)) fun x => ?_⟩)
  cases List.mem_singleton.1 x; exact .head _
theorem owe_front (h : Fees u (fun _ => True) o m e) (hG : G.Fit) (x) {b : Books D} (nx : ¬ Threshold.Move.isOracle x) (hb : Rich (fun _ => True) o m e b c) :
    Owe u (front x b) (c + fee G o m e) fun r => Rich (fun _ => True) o m e r.2 := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt j => exact (owe_corrupt h hG j hb).up (by unfold fee; omega) fun _ _ _ v e => v.up (by omega)
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [front]; split_ifs
    swap; · exact hb.up (Nat.le_add_right ..)
    obtain ⟨F, hb, log⟩ := hb
    let _ := Bad.of b.vault.fallen.toFinset
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay u ((giving i x).run b) (1024 * o + (G.n * e + 261 * e) + (387 * m + (129 * (G.n * e) + 33537 * e)))
        fun r => Fit (fun _ => True) o m e F (c + 2 * e + (retold G o e + ripened G m e + 16384 * e)) r.2 := by
      rw [giving_run]; exact Pay.bind (pay_shadow h hG hb i x nf) fun y hy => pay_after h hG hb hy (fun _ => id) fun _ _ _ _ _ _ => trivial
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (D := D) i x
    · rw [feed_run]
      refine Owe.map _ (Pay.owe (P := fun r => Fit (fun _ => True) o m e F (c + 2 * e + (retold G o e + ripened G m e + 16384 * e)) r.2)
        (Pay.bind (pay_readBy h b i p y) fun z _ => Pay.map _ (give (.inr (.give p z)) fun _ _ e => nomatch e)) (by unfold fee; omega)
        fun r k v l => ⟨F, v.up (by unfold fee at l; unfold retold ripened; omega), fun j w => .tail _ (log j w)⟩)
    · rw [e]; exact Owe.map _ ((give x nf).owe (by unfold fee; omega)
        fun r k v l => ⟨F, v.up (by unfold fee at l; unfold retold ripened; omega), fun j w => .tail _ (log j w)⟩)
theorem pay_first (h : Fees u Kn o m e) {n} (hD : Pay (fun x => u (.inl (x, none))) D.driver n fun _ => True) :
    Pay u (first D) (n + m) fun r => Rich Kn o m e r.2 0 := by
  refine (Pay.bind (hD.serve (fun x l => ?_) []) fun ⟨⟨_, _⟩, F⟩ _ => Pay.up (n := m + (0 + (F.length * 0 + 0))) (
    Pay.bind (pay_move h (.online .look) nofun) fun _ _ => Pay.bind (P := fun _ => True) (fun _ _ => trivial) fun _ _ =>
    Pay.bind (.mapM F fun j _ => pay_aid _ (h.fall j)) fun _ _ => .ret ⟨F, ⟨fun _ _ _ v => (by cases v), nofun, nofun, rfl, le_rfl⟩,
      fun j v => List.mem_map.2 ⟨j, v, rfl⟩⟩) (by omega))
  cases x with
  | move x => exact .map _ (.ask (Sum.inl (Act.move x, none)) id le_rfl fun _ => trivial)
  | fall j => exact .map _ (.ask (Sum.inl (Act.fall j, none)) id le_rfl fun _ => trivial)
variable {ω : Type} {pick : Pick D α ω}
theorem pay_last (h : Fees u Kn o m e) (f) (b : Books D) : Pay u (lastBy pick f b) m fun _ => True :=
  Pay.bind (m := 0) (pay_move h (.online .look) nofun) fun _ _ => .ret trivial
/-- The calls by which the books answer a call of the adversary. -/
def Aid.Answers : Aid G → Prop | .cell c => c.Plain | .ask _ | .runKey .. | .seedsOf .. => True | _ => False
/-- The books answer a call by a value or by one call. -/
theorem ask_single (b : Books D) (x : Point G) : (∃ r, b.ask x = .ret r) ∨
    ∃ (y : Aid G) (e : y.Ans = x.Ans), y.Answers ∧ b.ask x = .ask (.inr y) fun r => .ret (cast e r) := by
  cases x with
  | cover l y v i =>
    simp only [Books.ask, Vault.ask]
    cases b.pads.lookup (l, y, v, i); exacts [.inr ⟨.cell (.base (.cover l y v i)), rfl, trivial, rfl⟩, .inl ⟨_, rfl⟩]
  | markHash v j i y =>
    simp only [Books.ask, Vault.ask]; split_ifs
    exacts [.inr ⟨.cell (.markHash v j i), rfl, trivial, rfl⟩, .inr ⟨.cell (.base (.markHash v j i y)), rfl, trivial, rfl⟩]
  | keyed y k =>
    simp only [Books.ask, Vault.ask]; split_ifs
    swap; · exact .inr ⟨.ask _, rfl, trivial, rfl⟩
    cases k
    exacts [.inr ⟨.runKey .., rfl, trivial, rfl⟩, .inr ⟨.cell (.echo ..), rfl, trivial, rfl⟩, .inr ⟨.cell (.mark ..), rfl, trivial, rfl⟩]
  | draw y s =>
    simp only [Books.ask, Vault.ask]; cases List.find? _ _
    exacts [.inr ⟨.ask _, rfl, trivial, rfl⟩, .inr ⟨.cell (.drawn ..), rfl, trivial, rfl⟩]
  | nonce y i n =>
    simp only [Books.ask, Vault.ask]; cases List.find? _ _
    · exact .inr ⟨.ask _, rfl, trivial, rfl⟩
    dsimp only [Option.elim]; split_ifs
    exacts [.inr ⟨.cell (.nonce ..), rfl, trivial, rfl⟩, .inr ⟨.cell (.beside _ _ (.nonce y i n)), rfl, trivial, rfl⟩]
  | secret y i n =>
    simp only [Books.ask, Vault.ask]; cases List.find? _ _
    · exact .inr ⟨.ask _, rfl, trivial, rfl⟩
    dsimp only [Option.elim]; split_ifs
    exacts [.inr ⟨.cell (.secret ..), rfl, trivial, rfl⟩, .inr ⟨.cell (.beside _ _ (.secret y i n)), rfl, trivial, rfl⟩]
  | seeds y v i =>
    simp only [Books.ask, Vault.ask]; cases List.find? _ _
    · exact .inr ⟨.ask _, rfl, trivial, rfl⟩
    dsimp only [Option.elim]; split_ifs
    exacts [.inr ⟨.seedsOf .., rfl, trivial, rfl⟩, .inr ⟨.cell (.beside _ _ (.seeds y v i)), rfl, trivial, rfl⟩]
  | _ => exact .inr ⟨.ask _, rfl, trivial, rfl⟩
/-- A call of the adversary costs one call below. -/
theorem pay_oracle {k} (z) (b : Books D) (h₁ : ∀ z, u (.inl (.move (.online (.ora z)), none)) ≤ k) (h₂ : ∀ y : Aid G, y.Answers → u (.inr y) ≤ k) :
    Pay u (front (.oracle z) b) k fun r => r.2 = b := by
  rcases z with z | x
  · exact .map _ (.ask (Sum.inl (Act.move (.online (.ora z)), none)) id (h₁ z) fun _ => rfl)
  refine .map _ ?_
  obtain ⟨_, e⟩ | ⟨y, _, a, e⟩ := ask_single b x <;> rw [e]
  exacts [.ret rfl, .ask (Sum.inr y) _ (h₂ y a) fun _ => rfl]
theorem Fees.answers (h : Fees u Kn o m e) (y : Aid G) (a : y.Answers) : u (.inr y) ≤ e := by
  cases y <;> first | exact h.cell _ a | exact h.ask _ | exact h.runKey .. | exact h.seedsOf .. | exact a.elim
theorem owe_alone {Q : Type} {R : Q → Type} {w : Q → ℕ} {w' : Q ⊕ Empty → ℕ} {p : Prog Q R α} {n U} (h : Owe w p n U) (e : ∀ x, w' (.inl x) ≤ w x)
    (up : ∀ a j k, U a j → j ≤ k → U a k) : Owe w' (alone p) n U := h.via (fun x => .ask (Sum.inl x) id (e x) fun _ => trivial) up
theorem books_saves (h : Fees u (fun _ => True) o m e) (hG : G.Fit) {n} (hD : Pay (fun x => u (.inl (x, none))) D.driver n fun _ => True)
    {w : Call G ⊕ Empty → ℕ} (l : ∀ x, w (.inl x) ≤ u x) : Saves (booksBy D pick) Threshold.Move.isOracle w (Rich (fun _ => True) o m e) (n + m) (fee G o m e) m :=
  ⟨fun _ => owe_alone ((pay_first h hD).owe le_rfl fun _ _ v _ => v.up (Nat.zero_le _)) l fun _ _ _ => Rich.up,
    fun x _ _ nx hb => owe_alone (owe_front h hG x nx hb) l fun _ _ _ => Rich.up,
    fun f b _ _ => Pay.up (Pay.via (pay_last h f b) fun x => .ask (Sum.inl x) id (l x) fun _ => trivial) (Nat.le_add_left ..), fun _ _ _ => Rich.up⟩

/-! ## The books are blind -/
theorem books_few {β : Type} (hG : G.Fit) (f : Call G → Option β) (g : Sown G → β) (h : ∀ K, Fees (outside f K) (g · ∈ K) 0 0 0) (h₀ : ∀ x, f (.inl (x, none)) = none)
    {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Few f ((booksBy D pick).run A ()) ∅ M := by
  rw [books_play]
  refine Lists.play (Inv := fun b K => Rich (g · ∈ K) 0 0 0 b 0) (pay_first (n := 0) (h ∅) ?_) (fun x b K S hb l => ?_) (fun y b K => pay_last (h K) y b) hM
  · simp only [outside, h₀]; exact Pay.free _
  have same {y : Threshold.Move.Reply x × Books D} (w : Rich (g · ∈ K) 0 0 0 y.2 0) {S} (l : S ⊆ K) :
      ∃ K', Rich (g · ∈ K') 0 0 0 y.2 0 ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat := ⟨K, w, l, Nat.le_add_right ..⟩
  cases x with
  | oracle z => exact ((pay_oracle z b (h K).ora (h K).answers).named l).mono fun _ _ v => same (v.1 ▸ hb) v.2
  | corrupt j => exact (((owe_corrupt (h K) hG j hb).pay fun _ _ v l => v.up l).named l).mono fun _ _ v => same v.1 v.2
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [front]; split_ifs
    swap; · exact same hb l
    obtain ⟨F, hb, log⟩ := hb
    let _ := Bad.of b.vault.fallen.toFinset
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) {S} (l : S ⊆ K) : Lists f ((giving i x).run b) S fun r S =>
        ∃ K', Fit (g · ∈ K') 0 0 0 F 0 r.2 ∧ S ⊆ K' ∧ #K' ≤ #K + 1 := by
      rw [giving_run]
      refine (((pay_shadow (h K) hG hb i x nf).up (m := 0) (by omega)).named l).bind fun y S ⟨hy, l⟩ => ?_
      obtain ⟨K', up, new, c⟩ : ∃ K' : Finset β, K ⊆ K' ∧ (∀ p z a', x = .inr (.give p z) → y.2.procs p = some a' → z matches .first .. → g (a'.sown i) ∈ K') ∧ #K' ≤ #K + 1 := by
        by_cases v : ∃ p z a', x = .inr (.give p z) ∧ y.2.procs p = some a'
        · obtain ⟨p, z, a', rfl, v⟩ := v
          exact ⟨insert (g (a'.sown i)) K, subset_insert .., fun _ _ _ w w' _ => by cases w; cases v.symm.trans w'; exact mem_insert_self .., card_insert_le ..⟩
        · exact ⟨K, Subset.refl _, fun p z a' w w' _ => (v ⟨p, z, a', w, w'⟩).elim, Nat.le_succ _⟩
      exact (((pay_after (h K') hG hb hy (fun _ v => up v) fun p z a' w k w' => new p z a' w w' k).up (m := 0) (by omega)).named (l.trans up)).mono
        fun r S v => ⟨K', v.1.up (by simp [retold, ripened]), v.2, c⟩
    rw [map_eq_pure_bind]
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (D := D) i x
    · rw [feed_run, LawfulMonad.bind_assoc]
      refine ((pay_readBy (h K) b i p y).named l).bind fun z S ⟨_, l⟩ => ?_
      rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
      exact (give (.inr (.give p z)) (fun _ _ e => nomatch e) l).bind fun r S ⟨K', v, w⟩ => ⟨K', ⟨F, v, fun j w => .tail _ (log j w)⟩, w⟩
    · rw [e]; exact (give x nf l).bind fun r S ⟨K', v, w⟩ => ⟨K', ⟨F, v, fun j w => .tail _ (log j w)⟩, w⟩
theorem books_blind (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Blind ((booksBy D pick).run A) M where
  cells := by
    refine Pay.calls (P := fun _ => True) (Pay.up (Saves.run (w := Sum.elim _ fun _ => 0) (j := 0) (q := 0) (books_saves (o := 0) (m := 0) (e := 0) (n := 0) ?h hG (Pay.free _) fun _ => le_rfl)
      (fun x b v => ?_) hM (.inl rfl) ()) (by simp [fee]))
    case h =>
      refine ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun c p => ?_, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl,
        fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
      cases c with
      | base x => cases x <;> first | exact le_rfl | exact p.elim
      | _ => first | exact le_rfl | exact p.elim
    cases x with
    | oracle z =>
      refine (pay_oracle z b (fun _ => le_rfl) fun y a => ?_).via fun x => .ask (Sum.inl x) id le_rfl fun _ => trivial
      cases y with
      | cell c => cases c with
        | base x => cases x <;> first | exact le_rfl | exact a.elim
        | _ => first | exact le_rfl | exact a.elim
      | _ => exact le_rfl
    | _ => cases v
  rids := books_few hG _ (·.rid) (fun K => by constructor <;> intros <;> simp [outside, *]) (fun _ => rfl) hM
  sown := books_few hG _ id (fun K => by constructor <;> intros <;> simp_all [outside]) (fun _ => rfl) hM
end MoulinMajority.Adaptive.Sealed.OnBytes
