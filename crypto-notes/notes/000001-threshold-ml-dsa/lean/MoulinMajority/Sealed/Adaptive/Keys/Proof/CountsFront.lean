import MoulinMajority.Sealed.Adaptive.Keys.Proof.CountsFall
/-! # The counts of the books -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Gear G} {u : Deed G → ℕ} {Kn Kn' : Sown G → Prop} {o m e c : ℕ} {F : List (Party G)}

def mendedDesk (b : Books W) (i : Party G) : Desk G := { b.desk i with procs := fun p => ((b.desk i).procs p).map (b.mended i) }
section
variable [Bad]
def shadow (b : Books W) (i : Party G) (x : Command (types G Unit) ⊕ Order G) : Deeds G ((Said G × Desk G) × Chest G) :=
  ((mendedDesk b i).step W i x).serve (b.mock i) b.chest
def afterShadow (b : Books W) (i : Party G) (x : Command (types G Unit) ⊕ Order G) (y : Said G × Desk G) : Work W (Said G) := match x, y.1.word with
  | .inr (.give p z), w => match (mendedDesk b i).procs p, y.2.procs p with
    | some a, some a' => (fun w => { y.1 with word := w }) <$> truly i a a' y.1.stored z w
    | _, _ => pure y.1
  | _, _ => pure y.1
theorem stepping_run (b : Books W) (i x) : (stepping i x).run b =
    shadow b i x >>= fun y => (afterShadow b i x y.1).run { b with desk := update b.desk i y.1.2, chest := y.2 } := by
  show (shadow b i x >>= fun y => pure (y, b)) >>= _ = _
  rw [LawfulMonad.bind_assoc]; rfl
end
theorem mended_fit {b : Books W} (hb : Solvent Kn o m e F c b) (i) : (mendedDesk b i).Fit (anyName G) i ∧
    ∀ p, ∀ a ∈ (mendedDesk b i).procs p, a.proc.memory = {} ∨ Kn (a.proc.sown i) := by
  refine ⟨⟨fun p a v => ?_, fun _ _ _ => trivial⟩, fun p a v => ?_⟩ <;> obtain ⟨a₀, v₀, rfl⟩ := Option.map_eq_some_iff.1 v
  · have f := ((hb.1 i).1.1 p a₀ v₀).1
    refine ⟨⟨f.1, fun j y w => ?_⟩, fun _ => trivial, fun _ _ _ => trivial⟩
    obtain ⟨y₀, w₀, rfl⟩ := Option.map_eq_some_iff.1 w
    exact f.2 j y₀ w₀
  · exact ((hb.1 i).2 p a₀ v₀).imp_left fun w => by simp only [Books.mended, w]; rfl
/-- The weight of the answer to a shadow, with what it saves for later falls. -/
def mockFee (u : Deed G → ℕ) (o e : ℕ) : Wish G → ℕ
  | .old _ (.ora _) => o | .old _ (.hash _) | .cts _ | .send .. => e | .old _ (.nonce _) | .old _ (.check ..) | .old _ (.expects ..) => 3 * e
  | .old _ (.due _ s _) => #s * (3 * e) | .flow .. => 13 * e | .wide .. => 2 * e
  | .old _ (.pub (.streams ..)) | .old _ (.pub (.bindKey ..)) | .old _ (.pub (.bindSeed ..)) | .old _ (.pub (.dither ..)) => 0
  | .old _ (.pub x) => u (.inr (.inl (.cell (.base x)))) | _ => 0
/-- The parties of F have fallen, and c pays for what later falls show of the chest. -/
def Stocked (e : ℕ) (F : List (Party G)) (s : Chest G) (c : ℕ) : Prop := s.vault.fallen = F ∧ kept e F s ≤ c
theorem Stocked.enter {s : Chest G} (h : Stocked e F s c) (i j x) : Stocked e F (s.enter W i j x) (c + 2 * e) := by
  cases x with
  | none => exact ⟨h.1, h.2.trans (Nat.le_add_right ..)⟩
  | some x =>
    rw [Chest.enter]; split
    · exact ⟨h.1, h.2.trans (Nat.le_add_right ..)⟩
    refine ⟨h.1, ?_⟩
    have := h.2
    simp only [kept, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    split_ifs <;> omega
theorem Stocked.judge {s : Chest G} (h : Stocked e F s c) (i j x rid) : Stocked e F (s.judge i j x rid).2 (c + 7 * e) := by
  have := h.2
  unfold Chest.judge; dsimp only; split <;> refine ⟨h.1, ?_⟩ <;>
    simp only [kept, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at * <;> split_ifs <;> omega
theorem owe_noting {γ : Type} {p : Deeds G β} {n d k} {f : β → γ × Chest G} (hp : Pay u p n fun _ => True) (hf : ∀ a, Stocked e F (f a).2 (c + d)) (l : n + d ≤ k) :
    Owe u (f <$> p) (c + k) fun y => Stocked e F y.2 := .map _ (hp.owe (by omega) fun a _ _ v => ⟨(hf a).1, (hf a).2.trans (by omega)⟩)
section
variable [Bad]
theorem owe_mock (h : Fees u Kn o m e) (b : Books W) (i x s c) (hs : Stocked e F s c) : Owe u (b.mock i x s) (c + mockFee u o e x) fun y => Stocked e F y.2 := by
  have same {k} : Stocked e F s (c + k) := ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
  have more {l : List ℕ} {a k} (v : a ≤ k) : (a :: l).sum ≤ l.sum + k := by rw [List.sum_cons]; omega
  rcases x with ⟨κ, y⟩ | _ | ⟨x, t, j⟩ | ⟨j, x, rid, out⟩ | _
  · cases y with
    | ora z => exact owe_noting (d := 0) (.ask (Sum.inl (Step.ora z)) id (h.ora z) fun _ => trivial) (fun _ => hs) le_rfl
    | hash => exact owe_noting (d := 0) (pay_cell h _ trivial) (fun _ => hs) le_rfl
    | nonce =>
      refine owe_noting (d := 2 * e) (pay_cell h _ trivial) (fun _ => ⟨hs.1, ?_⟩) (by simp only [mockFee]; omega)
      have := hs.2; simp only [kept, List.map_cons, List.sum_cons] at *; split_ifs <;> omega
    | check => exact owe_noting (d := 0) (pay_ite (fun _ => .map _ (pay_echo h ..)) fun _ => .ret trivial) (fun _ => hs) le_rfl
    | due => exact owe_noting (d := 0) (pay_ite (fun _ => .map _ (pay_sum h _ _ le_rfl)) fun _ => .ret trivial) (fun _ => hs) le_rfl
    | expects => exact owe_noting (d := 0) (pay_ite (fun _ => .map _ (pay_mark h ..)) fun _ => .ret trivial) (fun _ => hs) le_rfl
    | runKey => show Stocked _ _ (ite ..) _; split_ifs <;> exact same
    | pub x => cases x <;> first | exact same | exact owe_noting (d := 0) (.ask (Sum.inr _) id le_rfl fun _ => trivial) (fun _ => hs) le_rfl
    | _ => exact same
  · exact owe_noting (d := 0) (pay_extra h _) (fun _ => hs) le_rfl
  · rw [Books.mock, Chest.send]; cases s.sends.lookup _
    exacts [owe_noting (d := 0) (pay_extra h _) (fun _ => by dsimp only; split_ifs <;> exact hs) le_rfl, same]
  · rw [Books.mock]; dsimp only; split
    · exact ((pay_under h _ (.run ..)).bind (T := fun y : PairStreams × Chest G => y.2 = s.enter W i j x) fun _ _ => (pay_ask h (.streams ..)).bind (m := 0) fun _ _ => .ret rfl).owe
        (by simp only [mockFee]; omega) fun y _ v l => v ▸ ⟨(hs.enter i j x).1, (hs.enter i j x).2.trans (by simp only [mockFee] at l; omega)⟩
    · exact owe_noting (d := 2 * e + 7 * e) (pay_ite (fun _ => .ret trivial) fun _ => pay_extra h _) (fun _ => Nat.add_assoc .. ▸ (hs.enter i j x).judge ..) (by simp only [mockFee]; omega)
  · refine ⟨hs.1, ?_⟩
    have := hs.2; simp only [kept, mockFee, List.map_cons, List.sum_cons] at *; split_ifs <;> omega
theorem owe_shadow (h : Fees u Kn o m e) (hG : G.Fit) {b : Books W} (hb : Solvent Kn o m e F c b) (i x) :
    Owe u (shadow b i x) (kept e F b.chest + (1024 * o + (29 * (G.n * e) + 1418 * e))) fun y k => Stepped (anyName G) i (mendedDesk b i) x y.1 ∧ Stocked e F y.2 k := by
  refine (((pay_desk (w := mockFee u o e) (L := True) (o := o) (a := e) (p := 0) (d := 3 * e) (k := 0) (t := 0) (c := 3 * e) (s := 0) (u := 256 * (3 * e)) (e := 3 * e)
    (y := e) (z := e) (f := fun _ => 13 * e) ⟨fun _ => trivial, fun _ _ => ?_, fun _ _ _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ v => Nat.mul_le_mul_right _ v, fun _ => le_rfl,
      fun _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ => by simp only [mockFee]; omega, fun _ _ _ _ => trivial⟩ hG (mended_fit hb i).1 x (.inr trivial)).owe
      (by rw [sum_flat]; unfold price rate; ring_nf; omega) fun _ _ v _ => v).serve (owe_mock h b i) ⟨hb.2.2.2.1, le_rfl⟩).imp
    fun y k ⟨_, _, v, w, l⟩ => ⟨v, w.1, w.2.trans (by omega)⟩
  constructor <;> intros <;> first | exact le_rfl | exact Nat.zero_le _ | exact Nat.mul_le_mul_right _ (by omega)
theorem pay_after (h : Fees u Kn' o m e) (hG : G.Fit) {b : Books W} (hb : Solvent Kn o m e F c b) {i x y s c'} (hy : Stepped (anyName G) i (mendedDesk b i) x y)
    (hs : s.vault.fallen = F) (l : kept e F s + saved W o m e F b.roots b.fresh b.formed ≤ c') (up : ∀ s, Kn s → Kn' s)
    (new : ∀ p z a', x = .inr (.give p z) → z.First → y.2.procs p = some a' → Kn' (a'.proc.sown i)) :
    Pay u ((afterShadow b i x y).run { b with desk := update b.desk i y.2, chest := s }) (642 * m + (771 * (G.n * e) + 215873 * e))
      fun r => Solvent Kn' o m e F (c' + (retold G o e + ripened G m e + 16384 * e)) r.2 := by
  have old {p a} (v : (mendedDesk b i).procs p = some a) (w : a.proc.memory ≠ {}) : Kn' (a.proc.sown i) := up _ (((mended_fit hb i).2 p a v).resolve_left w)
  have fit : Solvent Kn' o m e F c' { b with desk := update b.desk i y.2, chest := s } := by
    refine ⟨fun j => ?_, fun z v => (hb.2.1 z v).imp_right (up _), hb.2.2.1, hs, l⟩
    by_cases w : j = i
    swap; · simp only [update_of_ne w]; exact ⟨(hb.1 j).1, fun p a v => ((hb.1 j).2 p a v).imp_right (up _)⟩
    subst w; simp only [update_self]
    refine ⟨hy.1, fun p a v => ?_⟩
    obtain w | ⟨⟨q, w⟩, -⟩ | ⟨z, a₀, rfl, w, w' | ⟨w₁, w₂⟩⟩ := hy.2.1 p a v
    exacts [.inl w, ((mended_fit hb j).2 q a w).imp_right (up _), .inr (new p z a rfl w' v), .inr (w₂ j ▸ old w w₁)]
  refine Pay.mono (Does.out (T := fun _ => True) ?_ _ fit) le_rfl fun _ v => v.1
  unfold afterShadow; split
  swap; · exact Does.grow (n := 0) (.ret trivial) (Nat.zero_le _) (Nat.le_add_right ..)
  rename_i p z; split
  swap; · exact Does.grow (n := 0) (.ret trivial) (Nat.zero_le _) (Nat.le_add_right ..)
  rename_i a a' v v'
  refine .map _ (does_truly h hG ((mended_fit hb i).1.1 p a v).1.1 (hy.1.1 p a' v').1.1 _ z _ ((hy.2.2 p z rfl).imp_right fun ⟨a₀, a₁, w, w', k⟩ => ?_))
  cases v.symm.trans w; cases v'.symm.trans w'
  exact k.elim (fun k => ⟨new p z _ rfl k v', .inl k⟩) fun k => ⟨k.2 i ▸ old v k.1, .inr (old v k.1)⟩
end
/-- The weight of one step of the books, with what it saves for later falls. -/
def fee (G : Setup) (o m e : ℕ) : ℕ := 34816 * o + 645 * m + (811 * (G.n * e) + 235982 * e)
/-- The books are fit, c pays for later falls, and each party that has fallen stands in the log. -/
def Rich (Kn : Sown G → Prop) (o m e : ℕ) (b : Books W) (c : ℕ) : Prop := ∃ F, Solvent Kn o m e F c b ∧ ∀ j ∈ F, b.log.Corrupt j
theorem Rich.up {b : Books W} {c'} (h : Rich Kn o m e b c) (l : c ≤ c') : Rich Kn o m e b c' := let ⟨F, u, v⟩ := h; ⟨F, u.up l, v⟩
theorem owe_corrupt (h : Fees u Kn o m e) (hG : G.Fit) (j) {b : Books W} (hb : Rich Kn o m e b c) :
    Owe u (inFront (.corrupt j) b) (c + m) fun r => Rich Kn o m e r.2 := by
  obtain ⟨F, hb, log⟩ := hb
  rw [inFront]; split_ifs with v
  · exact ⟨F, hb.up (Nat.le_add_right ..), log⟩
  refine Owe.map _ ((owe_falling h hG hb fun w => v (log j w)).imp fun r k w => w.elim (fun w => ⟨F, w, fun i x => .tail _ (log i x)⟩)
    fun w => ⟨_, w, fun i x => (List.mem_append.1 x).elim (fun x => .tail _ (log i x)) fun x => ?_⟩)
  cases List.mem_singleton.1 x; exact .head _
theorem owe_inFront (h : Fees u (fun _ => True) o m e) (hG : G.Fit) (x) {b : Books W} (nx : ¬ Threshold.Move.isOracle x) (hb : Rich (fun _ => True) o m e b c) :
    Owe u (inFront x b) (c + fee G o m e) fun r => Rich (fun _ => True) o m e r.2 := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt j => exact (owe_corrupt h hG j hb).up (by unfold fee; omega) fun _ _ _ v e => v.up (by omega)
  | ideal => exact hb.up (Nat.le_add_right ..)
  | step i run x =>
    rw [inFront]; split_ifs
    swap; · exact hb.up (Nat.le_add_right ..)
    obtain ⟨F, hb, log⟩ := hb
    let _ := Bad.of b.chest.vault.fallen.toFinset
    have l := hb.2.2.2.2
    rw [stepping_run]
    refine Owe.map _ (Owe.bind ((owe_shadow h hG hb i x).up (by unfold fee; omega) fun y j k ⟨hy, hs⟩ q => ?_))
    exact (pay_after h hG hb hy hs.1 (Nat.add_le_add_right hs.2 _) (fun _ => id) fun _ _ _ _ _ _ => trivial).owe (by unfold fee at q; omega)
      fun r k v l => ⟨F, v.up (by unfold fee at q; unfold retold ripened; omega), fun j w => .tail _ (log j w)⟩
theorem pay_atFirst : Pay u (atFirst W) 0 fun r => Rich Kn o m e r.2 0 :=
  fun _ _ _ _ => ⟨[], ⟨fun _ => ⟨⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩, fun _ _ v => by cases v⟩, nofun, nofun, rfl, le_rfl⟩, nofun⟩

/-! ## In the words of the game -/
/-- The weight of a deed from the weights of calls, where m bounds an act. -/
def deedFee (w : Call G → ℕ) (m : ℕ) : Deed G → ℕ | .inl (.ora z) => w (.inl (.move (.online (.ora z)), none)) | .inl _ => 3 * m | .inr x => w (.inr x)
variable {w : Call G → ℕ} {same : Bool}
theorem pay_move (h : ∀ x y, ¬ Act.isOra x → w (.inl (x, y)) ≤ m) (x : Move G) (p : ¬ x.isOra) (y) : Pay w (move x y) m fun _ => True :=
  .ask (Sum.inl (Act.move x, y)) id (h _ _ p) fun _ => trivial
theorem pay_translate (h : ∀ x y, ¬ Act.isOra x → w (.inl (x, y)) ≤ m) (x d) : Pay w (translate same x d) (deedFee w m x) fun _ => True := by
  have l : Pay w (lateRuns (G := G)) m fun _ => True := .map _ (pay_move h (.online .look) nofun _)
  have s : Pay w (stores (G := G)) m fun _ => True := .map _ (pay_move h (.online .look) nofun _)
  have e : m + (m + (m + 0)) ≤ 3 * m := by omega
  rcases x with (z | ⟨j, t⟩ | ⟨c, r, p, x⟩ | _ | _ | c | j) | x
  · exact .map _ (.ask (Sum.inl (Act.move (.online (.ora z)), none)) id le_rfl fun _ => trivial)
  · exact pay_ite (fun _ => Pay.up (Pay.bind (pay_move h .look nofun _) fun _ _ => Pay.bind (pay_move h (.start j _) nofun _) fun _ _ =>
      Pay.bind (pay_move h .look nofun _) fun _ _ => .ret trivial) e) fun _ => .ret trivial
  · rw [translate, Step.translate]; split
    swap; · exact .ret trivial
    exact pay_ite (fun _ => .ret trivial) fun _ => Pay.up (Pay.bind l fun _ _ => Pay.bind (pay_move h (.reply c r p) nofun x) fun _ _ => Pay.bind l fun _ _ => .ret trivial) e
  · exact Pay.up (Pay.bind s fun _ _ => Pay.bind (pay_move h _ (by nofun) _) fun _ _ => Pay.bind s fun _ _ => .ret trivial) e
  · exact Pay.up (Pay.bind l fun _ _ => Pay.bind (pay_move h _ (by nofun) _) fun _ _ => Pay.bind l fun _ _ => .ret trivial) e
  · exact .map _ ((pay_move h (.abort c) nofun _).up (by simp only [deedFee]; omega))
  · exact .ask (Sum.inl (Act.fall j, none)) _ ((h (.fall j) _ nofun).trans (by simp only [deedFee]; omega)) fun _ => trivial
  · exact .ask (Sum.inr x) _ le_rfl fun _ => trivial
/-- Bounds on the weights of calls. -/
structure Dues (w : Call G → ℕ) (Kn : Sown G → Prop) (o m e : ℕ) : Prop where
  (act : ∀ x y, ¬ Act.isOra x → w (.inl (x, y)) ≤ m) (fees : Fees (deedFee w m) Kn o (3 * m) e)
theorem step_fee (x : Step G) (n : ¬ x matches .ora _) : deedFee w m (.inl x) ≤ 3 * m := by cases x <;> first | exact le_rfl | exact (n rfl).elim
theorem pay_first (h : Dues w Kn o m e) : Pay w (first W same) 0 fun r => Rich Kn o (3 * m) e r.2.1 0 := .map _ (pay_atFirst.serve (pay_translate h.act) _)
theorem owe_front (h : Dues w (fun _ => True) o m e) (hG : G.Fit) (x) {b : Books W × Dict G} (nx : ¬ Threshold.Move.isOracle x) (hb : Rich (fun _ => True) o (3 * m) e b.1 c) :
    Owe w (front x b same) (c + fee G o (3 * m) e) fun r => Rich (fun _ => True) o (3 * m) e r.2.1 :=
  .map _ ((owe_inFront h.fees hG x nx hb).passOn (pay_translate h.act) (fun _ _ _ => Rich.up) _)
variable {pick : Pick G α}
theorem pay_last (h : Dues w Kn o m e) (f) (b : Books W × Dict G) : Pay w (last pick f b same) m fun _ => True := .map _ (.map _ (pay_move h.act (.online .look) nofun _))
theorem books_play (A) : (booksBy W pick).run A () = Hop.play (first W) (fun x s => front x s) (fun f s => last pick f s) A := by
  rw [← alone_aside (booksBy W pick).ν (Hop.play ..), alone, via_play]; rfl
/-- The calls by which the books answer a call of the adversary. -/
def Call.Answers : Call G → Prop | .inl x => ∃ z, x = (.move (.online (.ora z)), none) | .inr (.inl y) => y.Answers | .inr (.inr c) => Even c
/-- The books answer a call by a value or by one call, and stay as they are. -/
theorem front_forwards (x) (s : Books W × Dict G) (v : Threshold.Move.isOracle x) : (∃ r, front x s = .ret (r, s)) ∨
    ∃ (y : Call G) (e : y.Ans = x.Reply), y.Answers ∧ front x s = .ask y fun r => .ret (cast e r, s) := by
  let P (γ : Type) (p : Deeds G γ) := (∃ r, ((·, s.1) <$> p).serve (translate false) s.2 = .ret ((r, s.1), s.2)) ∨
    ∃ (y : Call G) (e : y.Ans = γ), y.Answers ∧ ((·, s.1) <$> p).serve (translate false) s.2 = .ask y fun r => .ret ((cast e r, s.1), s.2)
  have h (c : Extra G) (v : Even c) : P _ (extra c) := .inr ⟨.inr (.inr c), rfl, v, rfl⟩
  have ret (γ a) : P γ (pure a) := .inl ⟨a, rfl⟩
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases v
  · exact .inr ⟨.inl (.move (.online (.ora z)), none), rfl, ⟨z, rfl⟩, rfl⟩
  · exact (ask_leaf s.1 P (fun y a => .inr ⟨.inr (.inl y), rfl, a, rfl⟩) h ret x).imp (fun ⟨r, e⟩ => ⟨r, congrArg (_ <$> ·) e⟩) fun ⟨y, e', a, e⟩ => ⟨y, e', a, congrArg (_ <$> ·) e⟩
  · exact (more_leaf s.1.chest P h ret x).imp (fun ⟨r, e⟩ => ⟨r, congrArg (_ <$> ·) e⟩) fun ⟨y, e', a, e⟩ => ⟨y, e', a, congrArg (_ <$> ·) e⟩
theorem pay_oracle {k} (x) (s : Books W × Dict G) (v : Threshold.Move.isOracle x) (h : ∀ y : Call G, y.Answers → w y ≤ k) : Pay w (front x s) k fun r => r.2 = s := by
  obtain ⟨_, e⟩ | ⟨y, _, a, e⟩ := front_forwards x s v <;> rw [e]
  exacts [.ret rfl, .ask y _ (h y a) fun _ => rfl]
theorem books_saves (h : Dues w (fun _ => True) o m e) (hG : G.Fit) {w' : Call G ⊕ Empty → ℕ} (l : ∀ x, w' (.inl x) ≤ w x) :
    Saves (booksBy W pick) Threshold.Move.isOracle w' (fun s => Rich (fun _ => True) o (3 * m) e s.1) 0 (fee G o (3 * m) e) m :=
  ⟨fun _ => owe_alone ((pay_first h).owe le_rfl fun _ _ v _ => v.up (Nat.zero_le _)) l fun _ _ _ => Rich.up,
    fun x _ _ nx hb => owe_alone (owe_front h hG x nx hb) l fun _ _ _ => Rich.up,
    fun f b _ _ => Pay.up (Pay.via (pay_last h f b) fun x => .ask (Sum.inl x) id (l x) fun _ => trivial) (Nat.le_add_left ..), fun _ _ _ => Rich.up⟩

/-! ## The books are blind -/
theorem serve_then {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (k : α → Prog Q R β) (s : σ) :
    (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := Law.serve_bind ..
theorem books_few (hG : G.Fit) (f : Call G → Option β) (g : Sown G → β) (h : ∀ K, Dues (Sealed.outside f K) (g · ∈ K) 0 0 0)
    {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Few f ((booksBy W pick).run A ()) ∅ M := by
  rw [books_play]
  refine Lists.play (Inv := fun b K => Rich (g · ∈ K) 0 0 0 b.1 0) (pay_first (h ∅)) (fun x b K S hb l => ?_) (fun y b K => pay_last (h K) y b) hM
  have same {y : Threshold.Move.Reply x × Books W × Dict G} (w : Rich (g · ∈ K) 0 0 0 y.2.1 0) {S} (l : S ⊆ K) :
      ∃ K', Rich (g · ∈ K') 0 0 0 y.2.1 0 ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat := ⟨K, w, l, Nat.le_add_right ..⟩
  cases x with
  | oracle z =>
    refine ((pay_oracle (.oracle z) b rfl fun y a => ?_).named l).mono fun _ _ v => same (v.1 ▸ hb) v.2
    rcases y with _ | y | y
    exacts [by obtain ⟨z, rfl⟩ := a; exact (h K).fees.ora z, (h K).fees.answers y a, (h K).fees.extra y]
  | corrupt j => exact ((Pay.map (T := fun y => Rich (g · ∈ K) 0 0 0 y.2.1 0) _ (((owe_corrupt (h K).fees hG j hb).pay fun _ _ v l => v.up l).serve
      (pay_translate (h K).act) _)).named l).mono fun _ _ v => same v.1 v.2
  | ideal => exact same hb l
  | step i run x =>
    rw [front, inFront]; split_ifs
    swap; · exact same hb l
    obtain ⟨F, hb, log⟩ := hb
    let _ := Bad.of b.1.chest.vault.fallen.toFinset
    have z := hb.2.2.2.2
    rw [stepping_run, map_eq_pure_bind, map_eq_pure_bind, LawfulMonad.bind_assoc, serve_then, LawfulMonad.bind_assoc]
    refine (((((owe_shadow (h K).fees hG hb i x).pay (P := fun y => Stepped (anyName G) i (mendedDesk b.1 i) x y.1 ∧ Stocked 0 F y.2 0)
      fun _ _ v l => ⟨v.1, v.2.1, v.2.2.trans (by omega)⟩).up (m := 0) (by omega)).serve (pay_translate (h K).act) _).named l).bind fun ⟨⟨y, s⟩, d⟩ S ⟨⟨hy, hs⟩, l⟩ => ?_
    obtain ⟨K', up, new, c⟩ : ∃ K' : Finset β, K ⊆ K' ∧ (∀ p z a', x = .inr (.give p z) → y.2.procs p = some a' → g (a'.proc.sown i) ∈ K') ∧ #K' ≤ #K + 1 := by
      by_cases v : ∃ p z a', x = .inr (.give p z) ∧ y.2.procs p = some a'
      · obtain ⟨p, z, a', rfl, v⟩ := v
        exact ⟨insert (g (a'.proc.sown i)) K, subset_insert .., fun _ _ _ w w' => by cases w; cases v.symm.trans w'; exact mem_insert_self .., card_insert_le ..⟩
      · exact ⟨K, Subset.refl _, fun p z a' w w' => (v ⟨p, z, a', w, w'⟩).elim, Nat.le_succ _⟩
    dsimp only
    rw [serve_then, LawfulMonad.bind_assoc]
    exact ((((pay_after (c' := 0) (h K').fees hG hb hy hs.1 (add_le_add hs.2 (le_of_add_le_right z)) (fun _ v => up v) fun p z a' w _ w' => new p z a' w w').up (m := 0) (by omega)).serve
      (pay_translate (h K').act) _).named (l.trans up)).bind fun r S v => ⟨K', ⟨F, v.1.up (by simp [retold, ripened]), fun j w => .tail _ (log j w)⟩, v.2, c⟩
theorem books_blind (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Blind ((booksBy W pick).run A) M where
  cells := by
    refine Pay.calls (P := fun _ => True) (Pay.up (Saves.run (w := Sum.elim _ fun _ => 0) (j := 0) (q := 0) (books_saves (o := 0) (m := 0) (e := 0) ⟨fun _ _ _ => le_rfl, ?h⟩ hG fun _ => le_rfl)
      (fun x b v => (pay_oracle x b v fun y a => ?_).via fun x => .ask (Sum.inl x) id le_rfl fun _ => trivial) hM (.inl rfl) ()) (by simp [fee]))
    case h =>
      refine ⟨fun _ => le_rfl, step_fee, fun y a => ?_, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl,
        fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
      cases y with
      | cell c => cases c with
        | base x => cases x <;> first | exact le_rfl | exact a.elim
        | _ => first | exact le_rfl | exact a.elim
      | _ => exact le_rfl
    rcases y with _ | y | _
    · exact le_rfl
    · cases y with
      | cell c => cases c with
        | base x => cases x <;> first | exact le_rfl | exact a.elim
        | _ => first | exact le_rfl | exact a.elim
      | _ => exact le_rfl
    · exact le_rfl
  rids := books_few hG _ (·.rid) (fun K => ⟨fun _ _ _ => by simp [Sealed.outside], by
    constructor <;> intros <;> first | exact step_fee _ ‹_› | (simp [deedFee, Sealed.outside, *]; done) | (rename_i y a; cases y <;> first | exact a.elim | simp [deedFee, Sealed.outside])⟩) hM
  sown := books_few hG _ id (fun K => ⟨fun _ _ _ => by simp [Sealed.outside], by
    constructor <;> intros <;> first | exact step_fee _ ‹_› | (simp_all [deedFee, Sealed.outside]; done) | (rename_i y a; cases y <;> first | exact a.elim | simp [deedFee, Sealed.outside])⟩) hM
end MoulinMajority.Adaptive.Sealed.Keys
