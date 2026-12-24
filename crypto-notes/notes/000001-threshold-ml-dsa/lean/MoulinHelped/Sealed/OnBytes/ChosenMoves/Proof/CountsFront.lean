import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsBooks
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsWorld
import MoulinHelped.Sealed.Proof.Inner.World
/-! # The counts of the books and of the reduction -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Wire G} {u : Deed G → ℕ} {Kn Kn' : Sown G → Prop} {o m e tk : ℕ}

def mendedDesk (b : Books W) (i : Party G) : Desk G := { b.desk i with procs := fun p => ((b.desk i).procs p).map (b.mended i) }
def shadow (b : Books W) (i : Party G) (x : Command (types G Unit) ⊕ Order G) : Deeds G (Said G × Desk G) :=
  let c : (Task G × List Bytes) × (Party G → Dig) := match x with
    | .inr (.give p (.greet nonces ..)) => (((mendedDesk b i).procs p).elim (.keygen 0, []) fun a => (bare a.proc.t, a.proc.parts), nonces) | _ => ((.keygen 0, []), 0)
  ((mendedDesk b i).step i W x).via (b.mock i c.1 c.2)
def afterShadow (b : Books W) (i : Party G) (x : Command (types G Unit) ⊕ Order G) (y : Said G × Desk G) : Act W (Said G) := match x, y.1.word with
  | .inr (.start _ t s parts about), .nonce u => do modify fun b => { b with drawn := b.drawn ++ [((i, u, bare t, parts), s, about)] }; pure y.1
  | .inr (.give p z), w => match (mendedDesk b i).procs p, y.2.procs p with
    | some a, some a' => (fun w => { y.1 with word := w }) <$> truly i a a' y.1.stored z w
    | _, _ => pure y.1
  | _, _ => pure y.1
theorem giving_run (b : Books W) (i x) : (giving i x).run b =
    shadow b i x >>= fun y => (afterShadow b i x y).run { b with desk := update b.desk i y.2 } := by
  show (shadow b i x >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]; rfl
theorem mended_fit {b : Books W} (hb : b.Fit Kn) (i) : (mendedDesk b i).Fit (fun _ _ => True) i ∧
    ∀ p, ∀ a ∈ (mendedDesk b i).procs p, a.proc.memory = {} ∨ Kn (a.proc.sown i) := by
  refine ⟨⟨fun p a v => ?_, fun _ _ _ => trivial⟩, fun p a v => ?_⟩ <;> obtain ⟨a₀, v₀, rfl⟩ := Option.map_eq_some_iff.1 v
  · have f := ((hb.1 i).1.1 p a₀ v₀).1
    refine ⟨⟨f.1, fun j y w => ?_, fun bt => ⟨bt, fun j z => ?_⟩⟩, fun _ => trivial, fun _ _ _ _ _ _ => trivial⟩
    · obtain ⟨y₀, w₀, rfl⟩ := Option.map_eq_some_iff.1 w
      exact f.2.1 j y₀ w₀
    obtain ⟨hi, r, w, s⟩ := (f.2.2 bt).2 j z
    refine ⟨hi, _, congrArg (Option.map _) w, s.1, fun κ m x m' => s.2 κ m x ?_⟩
    revert m'; unfold told; dsimp only; split <;> simp_all
  · exact ((hb.1 i).2 p a₀ v₀).imp_left fun w => by simp only [Books.mended, w]; rfl
/-- The weight of the answer to a shadow. -/
def mockFee (o t e : ℕ) : Wish G → ℕ
  | .old _ (.verdict ..) => t | .old _ (.ora _) => o | .old _ (.hash _) | .old _ (.nonce _) | .cts _ | .send .. | .context .. | .cohort .. => e | .old _ (.check ..) | .old _ (.expects ..) => 3 * e
  | .old _ (.due _ s _) => #s * (3 * e) | .flow .. => 7 * e
  | .old _ (.pub (.streams ..)) | .old _ (.pub (.bindKey ..)) | .old _ (.pub (.bindSeed ..)) | .old _ (.pub (.dither ..)) => 0
  | .old _ (.pub _) => e | _ => 0
theorem mock_prices (i) : Prices (G := G) i (mockFee o tk e) (fun _ _ => True) o e 0 e 0 0 (3 * e) 0 (256 * (3 * e)) (3 * e) e e (7 * e) 0 tk := by
  refine ⟨fun _ => trivial, fun _ _ => ?_, fun _ _ _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ v => Nat.mul_le_mul_right _ v, fun _ => le_rfl,
    fun _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ => Nat.zero_le _, fun _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  constructor <;> intros <;> first | exact le_rfl | exact Nat.zero_le _ | exact Nat.mul_le_mul_right _ (by omega)
theorem pay_mock (h : Fees u Kn o m e tk) (b : Books W) (i t nonces y) : Pay u (b.mock i t nonces y) (mockFee o tk e y) fun _ => True := by
  rcases y with ⟨κ, y⟩ | _ | _ | ⟨j, x, rid, out, R⟩ | _ | _ | _
  · cases y with
    | ora z => exact .ask (Sum.inl (Step.ora z)) id (h.ora z) fun _ => trivial
    | hash => exact pay_cell h _ trivial
    | nonce => exact pay_cell h _ trivial
    | check => exact pay_ite (fun _ => .map _ (pay_echo h ..)) fun _ => .ret trivial
    | due => exact pay_ite (fun _ => .map _ (pay_sum h _ _ le_rfl)) fun _ => .ret trivial
    | expects => exact pay_ite (fun _ => .map _ (pay_mark h ..)) fun _ => .ret trivial
    | verdict => rw [Books.mock]; split; exacts [.ret trivial, .ask (Sum.inl (Step.test ..)) id (h.test ..) fun _ => trivial, .ret trivial]
    | pub x => cases x <;> first | exact .ret trivial | exact .map _ (pay_cell h _ trivial)
    | _ => exact .ret trivial
  · exact pay_cell h _ trivial
  · exact pay_extra h _
  · refine pay_ite (fun v => Pay.up (n := 3 * e + (e + (2 * e + (e + 0)))) (Pay.bind (pay_open h v) fun _ _ => Pay.bind (pay_named _ (h.ask _)) fun _ _ =>
      Pay.bind (pay_key h ..) fun _ _ => Pay.bind (pay_cell h _ trivial) fun _ _ => .ret trivial) (by simp only [mockFee]; omega)) fun _ =>
      Pay.up (n := e + e) (Pay.bind (P := fun _ => True) ?_ fun _ _ => pay_ite (fun _ => .ret trivial) fun _ => pay_extra h _) (by simp only [mockFee]; omega)
    refine pay_ite (fun _ => .ret trivial) fun _ => ?_
    split
    exacts [.map _ (pay_extra h _), .ret trivial]
  · exact .ret trivial
  · exact pay_extra h _
  · exact pay_extra h _
theorem pay_shadow (h : Fees u Kn o m e tk) (hG : G.Ok) {b : Books W} (hb : b.Fit Kn) (i x) (nf : ∀ p y, x ≠ .inr (.feed p y)) :
    Pay u (shadow b i x) (1024 * o + tk + (17 * (G.n * e) + 1414 * e)) (Stepped (fun _ _ => True) i (mendedDesk b i) x) :=
  ((pay_desk (mock_prices i) hG (mended_fit hb i).1 x nf).via (pay_mock h b i _ _)).up (by unfold price rate; ring_nf; omega)
/-- The input that the shadow reads from bytes. -/
def readBy (b : Books W) (i : Party G) (p : ℕ) (y : Feed) : Deeds G (Given G) :=
  (((b.desk i).procs p).elim (pure (.layer .pass)) fun a => (b.mended i a).reads i W y).via (b.mock i (.keygen 0, []) 0)
theorem pay_readBy (h : Fees u Kn o m e tk) (b : Books W) (i p y) : Pay u (readBy b i p y) e fun _ => True := by
  refine Pay.via (w := mockFee o tk e) ?_ (pay_mock h b i _ _)
  cases (b.desk i).procs p
  exacts [.ret trivial, pay_read (mock_prices i) (fun _ => trivial) y]
/-- The word in bytes, and the books after a failed step has erased the batch. -/
def afterFeed (b : Books W) (i : Party G) (p : ℕ) (y : Feed) (x : Given G) (r : Said G × Books W) : Said G × Books W :=
  ({ r.1 with word := printed i (formOf W) ((r.2.desk i).face p y) ((r.2.desk i).byPlace i p r.1.word) }, if ((b.desk i).procs p).any fun a => (b.mended i a).falls i W x r.1.word then
    { r.2 with desk := update r.2.desk i ((r.2.desk i).erase p) } else r.2)
theorem feed_run (b : Books W) (i p y) : (stepping i (.inr (.feed p y))).run b = readBy b i p y >>= fun x =>
    afterFeed b i p y x <$> (giving i (.inr (.give p x))).run b := by
  show (readBy b i p y >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  rw [pure_bind, map_eq_pure_bind]
  show (giving i (.inr (.give p x))).run b >>= _ = _
  refine congrArg _ (funext fun ⟨z, s⟩ => ?_)
  unfold afterFeed; split_ifs with c
  · exact (congrArg (fun z : Act W (Said G) => z.run s) (if_pos c)).trans rfl
  · exact (congrArg (fun z : Act W (Said G) => z.run s) (if_neg c)).trans rfl
theorem fit_feed {b : Books W} {i p y x r} (h : r.2.Fit Kn) : (afterFeed b i p y x r).2.Fit Kn := by
  unfold afterFeed; dsimp only; split
  swap; · exact h
  refine ⟨fun j => ?_, h.2⟩
  by_cases e : j = i
  swap; · simp only [update_of_ne e]; exact h.1 j
  subst e; simp only [update_self]
  refine ⟨(h.1 j).1.erase p, fun q a m => ?_⟩
  by_cases e : q = p
  · subst e; simp only [Desk.erase, update_self] at m
    obtain ⟨a₀, v, rfl⟩ := Option.map_eq_some_iff.1 m; exact (h.1 j).2 q a₀ v
  · simp only [Desk.erase, update_of_ne e] at m; exact (h.1 j).2 q a m
theorem step_cases' (i : Party G) (x : Command (types G Unit) ⊕ Order G) :
    (∃ p y, x = .inr (.feed p y)) ∨ (∀ p y, x ≠ .inr (.feed p y)) ∧ stepping (W := W) i x = giving i x := by
  rcases x with x | _ | _ | _ | ⟨p, y⟩
  exacts [.inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inr ⟨nofun, rfl⟩, .inl ⟨p, y, rfl⟩]
theorem pay_after (h : Fees u Kn' o m e tk) (hG : G.Ok) {b : Books W} (hb : b.Fit Kn) {i x y} (hy : Stepped (fun _ _ => True) i (mendedDesk b i) x y) (up : ∀ s, Kn s → Kn' s)
    (new : ∀ p z a', x = .inr (.give p z) → z.First → y.2.procs p = some a' → Kn' (a'.proc.sown i)) :
    Pay u ((afterShadow b i x y).run { b with desk := update b.desk i y.2 }) (642 * m + (771 * (G.n * e) + 298370 * e)) fun r => r.2.Fit Kn' := by
  have old {p a} (v : (mendedDesk b i).procs p = some a) (w : a.proc.memory ≠ {}) : Kn' (a.proc.sown i) := up _ (((mended_fit hb i).2 p a v).resolve_left w)
  have good := hy.1 (.inr fun _ _ => trivial)
  have fit : Books.Fit { b with desk := update b.desk i y.2 } Kn' := by
    refine ⟨fun j => ?_, fun z v => (hb.2.1 z v).imp_right (up _), hb.2.2⟩
    by_cases w : j = i
    swap; · simp only [update_of_ne w]; exact ⟨(hb.1 j).1, fun p a v => ((hb.1 j).2 p a v).imp_right (up _)⟩
    subst w; simp only [update_self]
    refine ⟨good, fun p a v => ?_⟩
    obtain w | ⟨⟨q, w⟩, -⟩ | ⟨z, a₀, rfl, w, w' | ⟨w₁, w₂⟩⟩ := hy.2.1 p a v
    exacts [.inl w, ((mended_fit hb j).2 q a w).imp_right (up _), .inr (new p z a rfl w' v), .inr (w₂ j ▸ old w w₁)]
  refine Pay.mono (P := fun r => r.2.Fit Kn' ∧ True) (Does.out (T := fun _ => True) ?_ _ fit) le_rfl fun _ v => v.1
  unfold afterShadow; split
  · exact Does.up (n := 0 + 0) (Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
  swap; · exact .ret trivial
  rename_i p z; split
  swap; · exact .ret trivial
  rename_i a a' v v'
  refine .map _ (does_truly h hG ((mended_fit hb i).1.1 p a v).1.1 (good.1 p a' v').1.1 _ z _ ((hy.2.2.2 p z rfl).imp_right fun ⟨a₀, a₁, w, w', k⟩ => ?_))
  cases v.symm.trans w; cases v'.symm.trans w'
  exact k.elim (fun k => ⟨new p z _ rfl k v', .inl k⟩) fun k => ⟨k.2 i ▸ old v k.1, .inr (old v k.1)⟩
/-- The weight of one step of the books. -/
def fee (G : Setup) (o m e t : ℕ) : ℕ := 1024 * o + 642 * m + t + (788 * (G.n * e) + 299785 * e)
theorem pay_kem (h : Fees u Kn o m e tk) {b : Books W} (hb : b.Fit Kn) (c x) : Pay u (b.kem c x) e fun r => r.2.Fit Kn := by
  cases x
  exacts [.map _ ((pay_extra h _).mono le_rfl fun _ _ => hb), pay_ite (fun _ => .map _ ((pay_extra h _).mono le_rfl fun _ _ => hb)) fun _ => .ret hb]
theorem pay_inFront (h : Fees u (fun _ => True) o m e tk) (hG : G.Ok) (x) {b : Books W} (nx : ¬ Threshold.Move.isOracle x) (hb : b.Fit fun _ => True) :
    Pay u (inFront x b) (fee G o m e tk) fun r => r.2.Fit fun _ => True := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt => exact .ret hb
  | ideal c x => exact pay_ite (fun _ => .map _ ((pay_kem h hb c x).up (by unfold fee; omega))) fun _ => .ret hb
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret hb
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay u ((giving i x).run b) (1024 * o + tk + (17 * (G.n * e) + 1414 * e) + (642 * m + (771 * (G.n * e) + 298370 * e)))
        fun r => r.2.Fit fun _ => True := by
      rw [giving_run]; exact Pay.bind (pay_shadow h hG hb i x nf) fun y hy => pay_after h hG hb hy (fun _ => id) fun _ _ _ _ _ _ => trivial
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (W := W) i x
    · rw [feed_run]
      exact Pay.map _ ((Pay.bind (pay_readBy h b i p y) fun z _ => Pay.map _ ((give (.inr (.give p z)) fun _ _ e => nomatch e).mono le_rfl fun _ => fit_feed)).up (by unfold fee; omega))
    · rw [e]; exact Pay.map _ ((give x nf).up (by unfold fee; omega))
theorem pay_atFirst : Pay u (atFirst W) 0 fun r => r.2.Fit Kn :=
  Pay.up (n := _ * 0 + (0 + 0)) (Pay.bind (.mapM _ fun _ _ => .map _ fun _ _ => trivial) fun _ _ => Pay.bind (P := fun _ => True) (fun _ _ => trivial) fun _ _ =>
    .ret ⟨fun _ => ⟨⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩, fun _ _ v => by cases v⟩, fun _ v => (by cases v), fun _ v => by cases v⟩) (by omega)
theorem pay_oracle {k} (z) (b : Books W) {P : Books W → Prop} (hb : P b) (h₁ : ∀ z, u (.inl (.ora z)) ≤ k) (h₂ : ∀ x, u (.inr (.inl (.ask x))) ≤ k)
    (h₃ : ∀ c, Cell.Plain c → u (.inr (.inl (.cell c))) ≤ k) (h₄ : ∀ c, u (.inr (.inr c)) ≤ k) : Pay u (inFront (.oracle z) b) k fun r => P r.2 := by
  rcases z with (z | x) | x
  · exact .map _ (.ask (Sum.inl (Step.ora z)) id (h₁ z) fun _ => hb)
  · refine .map _ ?_
    cases x with
    | cover l y v i => rw [Books.ask]; cases (b.who v i).bind fun i => b.pads.lookup (l, y, v, i); exacts [.ask (Sum.inr (Sum.inl _)) id (h₃ _ trivial) fun _ => hb, .ret hb]
    | markHash => rw [Books.ask]; split <;> (try split_ifs) <;> exact .ask (Sum.inr (Sum.inl _)) id (h₃ _ trivial) fun _ => hb
    | _ => exact .ask (Sum.inr (Sum.inl (Aid.ask _))) id (h₂ _) fun _ => hb
  · refine .map _ ?_
    cases x with
    | half => rw [Books.more]; split_ifs <;> exact .ask (Sum.inr (Sum.inr _)) id (h₄ _) fun _ => hb
    | _ => exact .ask (Sum.inr (Sum.inr _)) id (h₄ _) fun _ => hb

/-! ## In the words of the game -/
/-- The weight of a deed from the weights of calls, where m bounds a move with no context and t a test. -/
def deedFee (w : Call G → ℕ) (m t : ℕ) : Deed G → ℕ
  | .inl (.test ..) => t | .inl (.ora z) => w (.inl (.online (.ora z), none)) | .inl (.reply c r p x) => 2 * m + w (.inl (.reply c r p, x)) | .inl _ => 3 * m | .inr x => w (.inr x)
variable {w : Call G → ℕ} {same : Bool}
theorem pay_move (h : ∀ x, ¬ apart x → w (.inl (x, none)) ≤ m) (x : Move G) (p : ¬ apart x) : Pay w (move x) m fun _ => True :=
  .ask (Sum.inl (x, none)) id (h x p) fun _ => trivial
theorem pay_translate (h : (∀ x, ¬ apart x → w (.inl (x, none)) ≤ m) ∧ ∀ c r, w (.inl (.online (.peek c r), none)) ≤ tk) (x d) :
    Pay w (translate same x d) (deedFee w m tk x) fun _ => True := by
  obtain ⟨h, ht⟩ := h
  have l : Pay w (lateRuns (G := G)) m fun _ => True := .map _ (pay_move h (.online .look) nofun)
  have s : Pay w (stores (G := G)) m fun _ => True := .map _ (pay_move h (.online .look) nofun)
  rcases x with (z | ⟨j, t⟩ | ⟨c, r, p, x⟩ | _ | _ | c | _ | _ | ⟨c, r⟩) | x
  · exact .map _ (.ask (Sum.inl (Move.online (.ora z), none)) id le_rfl fun _ => trivial)
  · exact pay_ite (fun _ => Pay.up (n := m + (m + (m + 0))) (Pay.bind (pay_move h .look nofun) fun _ _ => Pay.bind (pay_move h (.start j _) nofun) fun _ _ =>
      Pay.bind (pay_move h .look nofun) fun _ _ => .ret trivial) (by simp only [deedFee]; omega)) fun _ => .ret trivial
  · rw [translate, Step.translate]; split
    swap; · exact .ret trivial
    exact pay_ite (fun _ => .ret trivial) fun _ => Pay.up (n := m + (w (.inl (.reply c r p, x)) + (m + 0))) (Pay.bind l fun _ _ =>
      Pay.bind (P := fun _ => True) (.ask (Sum.inl (Move.reply c r p, x)) id le_rfl fun _ => trivial) fun _ _ => Pay.bind l fun _ _ => .ret trivial) (by simp only [deedFee]; omega)
  · exact Pay.up (n := m + (m + (m + 0))) (Pay.bind s fun _ _ => Pay.bind (pay_move h _ (by nofun)) fun _ _ => Pay.bind s fun _ _ => .ret trivial) (by simp only [deedFee]; omega)
  · exact Pay.up (n := m + (m + 0)) (Pay.bind l fun _ _ => Pay.bind (pay_move h _ (by nofun)) fun _ _ => .ret trivial) (by simp only [deedFee]; omega)
  · exact .map _ ((pay_move h (.abort c) nofun).up (by simp only [deedFee]; omega))
  · exact Pay.up (n := m + (m + 0)) (Pay.bind l fun _ _ => Pay.bind (pay_move h _ (by nofun)) fun _ _ => .ret trivial) (by simp only [deedFee]; omega)
  · exact .map _ ((pay_move h _ (by nofun)).up (by simp only [deedFee]; omega))
  · exact .map _ (.ask (Sum.inl (Move.online (.peek c r), none)) id (ht c r) fun _ => trivial)
  · exact .ask (Sum.inr x) _ le_rfl fun _ => trivial
/-- Bounds on the weights of calls. -/
structure Dues (w : Call G → ℕ) (Kn : Sown G → Prop) (o m e t : ℕ) : Prop where
  (move : (∀ x, ¬ apart x → w (.inl (x, none)) ≤ m) ∧ ∀ c r, w (.inl (.online (.peek c r), none)) ≤ t)
  (reply : ∀ c r p y, Kn y.1 → w (.inl (.reply c r p, some y)) ≤ m)
  (rest : Fees (fun | .inl (.ora z) => w (.inl (.online (.ora z), none)) | .inl _ => 0 | .inr x => w (.inr x)) Kn o 0 e)
theorem Dues.fees (h : Dues w Kn o m e tk) : Fees (deedFee w m tk) Kn o (3 * m) e tk :=
  ⟨h.rest.ora, fun x n => by
    rcases x with _ | _ | ⟨c, r, p, _ | y⟩ | _ | _ | _ | _ | _ | _ <;> first | exact n.elim | exact le_rfl | skip
    exacts [by have := h.move.1 (.reply c r p) nofun; simp only [deedFee]; omega, by have := h.reply c r p y (n y rfl); simp only [deedFee]; omega],
    h.rest.cell, h.rest.extra, h.rest.bindSeed, h.rest.bindKey, h.rest.showKey, h.rest.showSeed, h.rest.addSeeds, h.rest.dither, h.rest.setStreams, h.rest.setDither,
    fun _ _ => le_rfl, h.rest.ask⟩
theorem pay_first (h : Dues w Kn o m e tk) : Pay w (first W same) 0 fun r => r.2.1.Fit Kn := .map _ (pay_atFirst.serve (pay_translate h.move) _)
theorem pay_front (h : Dues w (fun _ => True) o m e tk) (hG : G.Ok) (x) {b : Books W × Dict G} (nx : ¬ Threshold.Move.isOracle x) (hb : b.1.Fit fun _ => True) :
    Pay w (front x b same) (fee G o (3 * m) e tk) fun r => r.2.1.Fit fun _ => True := .map _ ((pay_inFront h.fees hG x nx hb).serve (pay_translate h.move) _)
variable {pick : Pick G α}
theorem pay_last (h : Dues w Kn o m e tk) (f) (b : Dict G) : Pay w (lastBy pick f b same) m fun _ => True := .map _ (.map _ (pay_move h.move.1 (.online .look) nofun))
theorem books_play (A) : (booksBy W pick).run A () = Hop.play (first W) (fun x s => front x s) (fun f s => lastBy pick f s.2) A := by
  rw [← alone_aside (booksBy W pick).ν (Hop.play ..), alone, via_play]; rfl

/-! ## The books are blind -/
theorem books_few (hG : G.Ok) (f : Call G → Option β) (g : Sown G → β) (h : ∀ K, Dues (outside f K) (g · ∈ K) 0 0 0 0)
    (h₁ : ∀ x, f (.inr (.inl (.ask x))) = none) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Few f ((booksBy W pick).run A ()) ∅ M := by
  rw [books_play]
  refine Lists.play (Inv := fun b K => b.1.Fit (g · ∈ K)) (pay_first (h ∅)) (fun x b K S hb l => ?_) (fun y b K => pay_last (h K) y b.2) hM
  have same {y : Threshold.Move.Reply x × Books W × Dict G} (w : y.2.1.Fit (g · ∈ K)) {S} (l : S ⊆ K) :
      ∃ K', y.2.1.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat := ⟨K, w, l, Nat.le_add_right ..⟩
  have once {p : Deeds G (Threshold.Move.Reply x × Books W)} (v : Pay (deedFee (outside f K) 0 0) p 0 fun r => r.2.Fit (g · ∈ K)) :
      Lists f ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (translate false) b.2) S fun y S =>
        ∃ K', y.2.1.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat :=
    ((Pay.map (T := fun y => y.2.1.Fit (g · ∈ K)) _ (v.serve (pay_translate (h K).move) _)).named l).mono fun _ _ v => same v.1 v.2
  cases x with
  | oracle z => exact once (pay_oracle z b.1 (P := (·.Fit (g · ∈ K))) hb (h K).fees.ora (fun x => by simp [deedFee, outside, h₁]) (h K).fees.cell (h K).fees.extra)
  | corrupt => exact same hb l
  | ideal c x => exact once (pay_ite (fun _ => .map _ (pay_kem (h K).fees hb c x)) fun _ => .ret hb)
  | step i run x =>
    rw [front, inFront]; split_ifs
    swap; · exact same hb l
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) (d₀) {S} (l : S ⊆ K) : Lists f (((giving i x).run b.1).serve (translate false) d₀) S fun r S =>
        ∃ K', r.1.2.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + 1 := by
      rw [giving_run, Sessions.serve_bind']
      refine ((((pay_shadow (h K).fees hG hb i x nf).up (m := 0) (by omega)).serve (pay_translate (h K).move) _).named l).bind fun ⟨y, d⟩ S ⟨hy, l⟩ => ?_
      obtain ⟨K', up, new, c⟩ : ∃ K' : Finset β, K ⊆ K' ∧ (∀ p z a', x = .inr (.give p z) → y.2.procs p = some a' → g (a'.proc.sown i) ∈ K') ∧ #K' ≤ #K + 1 := by
        by_cases v : ∃ p z a', x = .inr (.give p z) ∧ y.2.procs p = some a'
        · obtain ⟨p, z, a', rfl, v⟩ := v
          exact ⟨insert (g (a'.proc.sown i)) K, subset_insert .., fun _ _ _ w w' => by cases w; cases v.symm.trans w'; exact mem_insert_self .., card_insert_le ..⟩
        · exact ⟨K, Subset.refl _, fun p z a' w w' => (v ⟨p, z, a', w, w'⟩).elim, Nat.le_succ _⟩
      exact ((((pay_after (h K').fees hG hb hy (fun _ v => up v) fun p z a' w _ w' => new p z a' w w').up (m := 0) (by omega)).serve (pay_translate (h K').move) _).named
        (l.trans up)).mono fun r S v => ⟨K', v.1, v.2, c⟩
    rw [map_eq_pure_bind, map_eq_pure_bind, Sessions.serve_bind', LawfulMonad.bind_assoc]
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (W := W) i x
    · rw [feed_run, Sessions.serve_bind', LawfulMonad.bind_assoc]
      refine (((pay_readBy (h K).fees b.1 i p y).serve (pay_translate (h K).move) _).named l).bind fun ⟨z, d⟩ S ⟨_, l⟩ => ?_
      dsimp only
      rw [map_eq_pure_bind, Sessions.serve_bind', LawfulMonad.bind_assoc]
      exact (give (.inr (.give p z)) (fun _ _ e => nomatch e) d l).bind fun r S ⟨K', v, v'⟩ => ⟨K', fit_feed v, v'⟩
    · rw [e]; exact (give x nf _ l).bind fun r S v => v
theorem books_calls (hG : G.Ok) (c : Call G → Bool) (h : Dues (fun x => (c x).toNat) (fun _ => True) o m e tk) {j q A M}
    (h₁ : ∀ z, (c (.inl (.online (.ora z), none))).toNat ≤ j) (h₂ : ∀ x, (c (.inr (.inl (.ask x)))).toNat ≤ j)
    (h₃ : ∀ y, Cell.Plain y → (c (.inr (.inl (.cell y)))).toNat ≤ j) (h₄ : ∀ y, (c (.inr (.inr y))).toNat ≤ j) (hM : Common.Sends Threshold.Move.isOracle A M)
    (hq : j = 0 ∨ ∀ i, Law.Calls Threshold.Move.isOracle (A i) q) : Law.Calls c ((booksBy W pick).run A ()) (0 + (fee G o (3 * m) e tk * M + j * q + m)) := by
  rw [books_play]
  refine (Pay.play (o := Threshold.Move.isOracle) (Inv := (·.1.Fit fun _ => True)) (k := fee G o (3 * m) e tk) (pay_first h) (fun x b hb => ?_)
    (fun y b _ => pay_last h y b.2) hM hq).calls
  by_cases v : x.isOracle
  · rw [if_pos v]
    rcases x with z | _ | _ | _
    exacts [.map _ ((pay_oracle (u := deedFee _ m tk) z b.1 (P := (·.Fit fun _ => True)) hb h₁ h₂ h₃ h₄).serve (pay_translate h.move) _), (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact pay_front h hG x v hb
theorem books_blind (hG : G.Ok) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Blind ((booksBy W pick).run A) M where
  cells := by
    refine Law.calls_mono (books_calls (o := 0) (m := 0) (e := 0) (tk := 0) (j := 0) (q := 0) hG _ ⟨⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, fun _ _ _ _ _ => le_rfl, fun _ => le_rfl,
      fun x _ => by cases x <;> exact le_rfl, fun c p => ?_, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => rfl, fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ => le_rfl) (fun _ => le_rfl) (fun c p => ?_) (fun _ => le_rfl) hM (.inl rfl)) (by simp [fee])
    all_goals
      rcases c with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · cases x <;> first | exact le_rfl | exact p.elim
      all_goals first | exact le_rfl | exact p.elim
  rids := books_few hG _ (·.rid) (fun K => ⟨⟨fun _ _ => by simp [outside], fun _ _ => by simp [outside]⟩, fun _ _ _ ⟨_, _, b⟩ k => by cases b <;> simp_all [outside],
    ⟨fun _ => by simp [outside], fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => by simp [outside], fun _ => by simp [outside],
      fun _ _ _ => by simp [outside], fun _ _ _ => by simp [outside, *], fun _ _ _ => by simp [outside, *], fun _ _ => by simp [outside], fun _ _ _ => by simp [outside],
      fun _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ => le_rfl, fun _ => by simp [outside]⟩⟩) (fun _ => rfl) hM
  sown := books_few hG _ id (fun K => ⟨⟨fun _ _ => by simp [outside], fun _ _ => by simp [outside]⟩, fun _ _ _ _ _ => by simp [outside],
    ⟨fun _ => by simp [outside], fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => by simp [outside], fun _ => by simp [outside],
      fun _ _ k => by simpa [outside] using k, fun _ _ _ => by simp [outside], fun _ _ _ => by simp [outside], fun _ _ => by simp [outside], fun _ _ _ => by simp [outside],
      fun _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ => le_rfl, fun _ => by simp [outside]⟩⟩) (fun _ => rfl) hM
end MoulinHelped.Sealed.OnBytes.ChosenMoves
