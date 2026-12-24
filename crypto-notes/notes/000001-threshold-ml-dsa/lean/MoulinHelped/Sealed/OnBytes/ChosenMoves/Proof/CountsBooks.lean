import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsStep
/-! # The calls of one step of the books, with key runs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β γ : Type} {W : Wire G}

/-- The seeds that a step names meet Kn. -/
def Step.Names (Kn : Sown G → Prop) : Step G → Prop
  | .ora _ | .test .. => False
  | .reply _ _ _ o => ∀ y ∈ o, Kn y.1
  | _ => True
/-- The cells that the books read themselves. -/
def Cell.Plain : Cell G → Prop
  | .base (.streams ..) | .base (.bindKey ..) | .base (.bindSeed ..) | .base (.dither ..) => False
  | .base _ | .nonce .. | .cover .. | .markHash .. | .string .. => True | _ => False
/-- Bounds on weights: o for a call of H, t for a test, m for another step and e for a cell or a value under a name. -/
structure Fees (u : Deed G → ℕ) (Kn : Sown G → Prop) (o m e : ℕ) (t : ℕ := m) : Prop where
  (ora : ∀ z, u (.inl (.ora z)) ≤ o) (step : ∀ x : Step G, x.Names Kn → u (.inl x) ≤ m) (cell : ∀ c, Cell.Plain c → u (.inr (.inl (.cell c))) ≤ e)
  (extra : ∀ c, u (.inr (.inr c)) ≤ e) (bindSeed : ∀ s c, Kn s → u (.inr (.inl (.bindSeed s c))) ≤ e)
  (bindKey : ∀ s p, Kn s → u (.inr (.inl (.bindKey s.rid p))) ≤ e) (showKey : ∀ s p, Kn s → u (.inr (.inl (.showKey s.rid p))) ≤ e)
  (showSeed : ∀ s c, u (.inr (.inl (.showSeed s c))) = 0) (addSeeds : ∀ s s' c, u (.inr (.inl (.addSeeds s s' c))) = 0)
  (dither : ∀ s y c, u (.inr (.inl (.dither s y c))) ≤ e) (setStreams : ∀ r a b y, u (.inr (.inl (.setStreams r a b y))) ≤ if a < b then e else 0)
  (setDither : ∀ s y c d, u (.inr (.inl (.setDither s y c d))) = 0) (test : ∀ c r, u (.inl (.test c r)) ≤ t) (ask : ∀ x, u (.inr (.inl (.ask x))) ≤ e)
def Books.Fit (b : Books W) (Kn : Sown G → Prop) : Prop :=
  (∀ i, (b.desk i).Fit (fun _ _ => True) i ∧ ∀ p, ∀ a ∈ (b.desk i).procs p, a.proc.memory = {} ∨ Kn (a.proc.sown i)) ∧
  (∀ y ∈ b.formed, y.2.seat.proc.t.Ok ∧ Kn (y.2.seat.proc.sown y.1.2.2)) ∧ ∀ y ∈ b.spoke, y.2.1.proc.t.Ok
structure Does (u : Deed G → ℕ) (Kn : Sown G → Prop) (p : Act W α) (n : ℕ) (T : α → Prop) : Prop where
  out : ∀ b : Books W, b.Fit Kn → Pay u (p.run b) n fun r => r.2.Fit Kn ∧ T r.1
variable {u : Deed G → ℕ} {Kn : Sown G → Prop} {o m e n n' : ℕ} {T : α → Prop} {T' : β → Prop}
theorem Does.up {p : Act W α} (h : Does u Kn p n T) (l : n ≤ n') : Does u Kn p n' T := ⟨fun b hb => (h.1 b hb).up l⟩
theorem Does.ret {a : α} (h : T a) : Does (W := W) u Kn (pure a) n T := ⟨fun _ hb => ⟨hb, h⟩⟩
theorem Does.bind {p : Act W α} {f : α → Act W β} (h : Does u Kn p n T) (h' : ∀ a, T a → Does u Kn (f a) n' T') : Does u Kn (p >>= f) (n + n') T' :=
  ⟨fun b hb => Pay.bind (h.1 b hb) fun r hr => (h' r.1 hr.2).1 r.2 hr.1⟩
theorem Does.map {p : Act W α} (f : α → β) (h : Does u Kn p n T) : Does u Kn (f <$> p) n fun _ => True :=
  ⟨fun b hb => Pay.bind (m := 0) (h.1 b hb) fun _ hr => .ret ⟨hr.1, trivial⟩⟩
theorem Does.lift {p : Deeds G α} (h : Pay u p n T) : Does (W := W) u Kn (liftM p) n T := ⟨fun _ hb => Pay.bind (m := 0) h fun _ v => .ret ⟨hb, v⟩⟩
theorem Does.get {f : Books W → Act W β} (h : ∀ b, b.Fit Kn → Does u Kn (f b) n T') : Does u Kn (get >>= f) n T' := ⟨fun b hb => (h b hb).1 b hb⟩
theorem Does.set {b : Books W} (h : b.Fit Kn) : Does u Kn (set b : Act W PUnit) n fun _ => True := ⟨fun _ _ => ⟨h, trivial⟩⟩
theorem Does.modify {f : Books W → Books W} (h : ∀ b, b.Fit Kn → (f b).Fit Kn) : Does u Kn (modify f : Act W PUnit) n fun _ => True :=
  ⟨fun b hb => ⟨h b hb, trivial⟩⟩
theorem Does.ite {c : Prop} [Decidable c] {p q : Act W α} (h₁ : c → Does u Kn p n T) (h₂ : ¬ c → Does u Kn q n T) : Does u Kn (if c then p else q) n T := by
  split_ifs with v; exacts [h₁ v, h₂ v]
theorem Does.mapM (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Deeds G β} (h : ∀ j ∈ l, Pay u (f j) n fun _ => True) :
    Does (W := W) u Kn (l.mapM fun j => liftM (f j)) (k * n) fun _ => True := by
  induction l generalizing k with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Does.up (n := n + (k * n + 0)) (Does.bind (.lift (h a (.head _))) fun y _ => Does.bind (ih (by simpa using hk) fun j v => h j (.tail _ v)) fun _ _ => .ret trivial)
      (by rw [Nat.succ_mul]; omega)
theorem Does.mapAct (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Act W β} (h : ∀ j ∈ l, Does u Kn (f j) n fun _ => True) :
    Does u Kn (l.mapM f) (k * n) fun _ => True := by
  induction l generalizing k with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Does.up (n := n + (k * n + 0)) (Does.bind (h a (.head _)) fun y _ => Does.bind (ih (by simpa using hk) fun j v => h j (.tail _ v)) fun _ _ => .ret trivial)
      (by rw [Nat.succ_mul]; omega)
theorem Does.loop (l : List γ) {k} (hk : l.length ≤ k) {f : γ → β → Act W (ForInStep β)} (h : ∀ j ∈ l, ∀ s, Does u Kn (f j s) n fun _ => True) (s) :
    Does u Kn (forIn l s f) (k * n) fun _ => True := by
  induction l generalizing k s with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.forIn_cons]
    refine Does.up (n := n + k * n) (Does.bind (h a (.head _) s) fun y _ => ?_) (by rw [Nat.succ_mul]; omega)
    cases y with
    | done => exact .ret trivial
    | yield y => exact ih (by simpa using hk) (fun j v => h j (.tail _ v)) y

section
variable {tk : ℕ} (h : Fees u Kn o m e tk) {b : Books W} {i j : Party G} {κ : Ring G}
include h
theorem pay_cell (c : Cell G) (p : c.Plain) : Pay u (cell c) e fun _ => True := .ask (Sum.inr (Sum.inl (Aid.cell c))) id (h.cell c p) fun _ => trivial
theorem pay_extra (c : Extra G) : Pay u (extra c) e fun _ => True := .ask (Sum.inr (Sum.inr c)) id (h.extra c) fun _ => trivial
omit h in
theorem pay_aid (x : Aid G) (p : u (.inr (.inl x)) = 0) : Pay u (aid x) n fun _ => True := .ask (Sum.inr (Sum.inl x)) id (p ▸ Nat.zero_le _) fun _ => trivial
omit h in
theorem pay_named (x : Aid G) (p : u (.inr (.inl x)) ≤ n) : Pay u (aid x) n fun _ => True := .ask (Sum.inr (Sum.inl x)) id p fun _ => trivial
theorem pay_deed (x : Step G) (p : x.Names Kn) : Pay u (deed x) m fun _ => True := .ask (Sum.inl x) id (h.step x p) fun _ => trivial
theorem pay_next (c r x) : Pay u (deed (.next c r x)) m fun _ => True := pay_deed h _ trivial
theorem pay_reply (c r x) {s y} (k : Kn s) : Pay u (deed (.reply c r x (some (s, y)))) m fun _ => True := pay_deed h _ fun _ v => by cases v; exact k
theorem pay_key (x) : Pay u (b.key i j x) (2 * e) fun _ => True := by
  cases x
  exacts [.ret trivial, Pay.up (n := e + (e + 0)) (Pay.bind (pay_extra h _) fun _ _ => Pay.bind (pay_extra h _) fun _ _ => .ret trivial) (by omega)]
theorem pay_mark (l out v) : Pay u (b.mark i κ l j out v) (3 * e) fun _ => True := by
  exact pay_ite (fun _ => Pay.up (n := 2 * e + e) (Pay.bind (pay_key h _) fun _ _ => pay_cell h _ trivial) (by omega)) fun _ => (pay_extra h _).up (by omega)
theorem pay_echo (out v y) : Pay u (b.echo i κ j out v y) (3 * e) fun _ => True := by
  exact pay_ite (fun _ => Pay.up (n := 2 * e + e) (Pay.bind (pay_key h _) fun _ _ => pay_cell h _ trivial) (by omega)) fun _ => (pay_extra h _).up (by omega)
theorem pay_open {rid} (k : j ∈ G.corrupt) : Pay u (b.runKey i κ j rid) (3 * e) fun _ => True := by
  rw [Books.runKey, if_pos k]; exact Pay.up (n := 2 * e + e) (Pay.bind (pay_key h _) fun _ _ => pay_cell h _ trivial) (by omega)
theorem pay_runKey {s : Sown G} (k : Kn s) : Pay u (b.runKey i κ j s.rid) (3 * e) fun _ => True := by
  by_cases v : j ∈ G.corrupt
  · exact pay_open h v
  rw [Books.runKey, if_neg v]; split_ifs
  exacts [pay_named _ ((h.showKey _ _ k).trans (by omega)), .ret trivial]
theorem pay_sum (l v) {s : Finset (Party G)} {k} (hs : #s ≤ k) : Pay u (b.sum i κ l v s) (k * (3 * e)) fun _ => True :=
  .map _ ((Pay.mapM' _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..).mono le_rfl fun _ _ => trivial)
theorem pay_pad (l v) {s : Finset (Party G)} (hs : #s ≤ 256) : Pay u (b.pad l v s i κ) (769 * e) fun _ => True :=
  (Pay.bind (m := e) (pay_sum h l v hs) fun y _ => by cases b.pads.lookup (l, y, v, i); exacts [pay_cell h _ trivial, .ret trivial]).up (by omega)
theorem pay_known (v) {s : Finset (Party G)} (hs : #s ≤ 128) : Pay u (b.known i κ v s) (384 * e) fun _ => True :=
  Pay.up (n := 128 * (3 * e)) (.map _ ((Pay.mapM' _ ((others_card ..).trans hs) fun _ _ => .map _ (by
    exact pay_ite (fun _ => Pay.up (n := 2 * e + e) (Pay.bind (pay_key h _) fun _ _ => pay_cell h _ trivial) (by omega)) fun _ => .ret trivial)).mono le_rfl fun _ _ => trivial)) (by omega)
theorem does_readying (a : Proc G) : Does (W := W) u Kn (readying j a) m fun _ => True := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  split
  · exact .ret trivial
  exact Does.up (n := m + (0 + 0)) (Does.bind (.lift (pay_next h ..)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
theorem does_tagged (v s y) : Does (W := W) u Kn (tagged i κ v s y) (3 * (G.n * e)) fun _ => True := by
  refine Does.get fun b hb => ?_
  split
  · exact Does.up (n := G.n * (3 * e) + (0 + 0)) (Does.bind (.lift (.each fun _ => pay_echo h ..)) fun _ _ => Does.bind (.set (by exact hb)) fun _ _ => .ret trivial)
      (by ring_nf; omega)
  · exact Does.up (n := 0 + (0 + 0)) (Does.bind (T := fun _ => True) (.ret trivial) fun _ _ => Does.bind (.set (by exact hb)) fun _ _ => .ret trivial) (by omega)
theorem does_firstReply {a : Proc G} (k : Kn (a.sown i)) (x) : Does (W := W) u Kn (firstReply i a x) m fun _ => True := by
  refine Does.get fun b hb => ?_
  split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  exact Does.bind (n' := 0) (.lift (pay_reply h _ _ _ k)) fun _ _ => .set (by exact hb)
theorem does_marking (l v) {s : Finset (Party G)} (hs : #s ≤ 256) (last) {x : Formed G} (hx : x.seat.proc.t.Ok) (k : Kn (x.seat.proc.sown i)) :
    Does (W := W) u Kn (marking i l v s last x) (1792 * e) fun _ => True := by
  have tail (give : List Mark) : Does (W := W) u Kn (do
      let b ← get
      let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v (number x.seat.ring.new j) (number x.seat.ring.new i) (← b.mark i x.seat.ring l j false v))) : Deeds G _) else pure []
      pure (give, hashes)) (1024 * e) fun _ => True := by
    refine Does.get fun b _ => ?_
    split
    swap; · exact .ret trivial
    refine Does.up (n := 256 * (3 * e + e) + 0) (Does.bind (.mapM _ ((others_card ..).trans hs) fun j _ => ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [(pay_cell h (.markHash v j i) trivial).up (by omega), Pay.bind (pay_mark h ..) fun _ _ => pay_cell h _ trivial]
  refine Does.get fun b hb => Does.up (n := 256 * (3 * e) + (0 + 1024 * e)) (Does.bind (.mapM _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..) fun give _ => ?_) (by omega)
  dsimp only; split
  · refine Does.bind (.set ?_) fun _ _ => tail give
    refine ⟨hb.1, fun y m => ?_, hb.2.2⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨hx, k⟩, hb.2.1 y m]
  · exact (tail give).up (by omega)
theorem does_opening (l v) {s : Finset (Party G)} (hs : #s ≤ 256) (y) : Does (W := W) u Kn (opening l v s j κ y) (769 * e) fun _ => True :=
  Does.up (n := 256 * (3 * e) + (e + 0)) (Does.get fun _ hb => Does.bind (.lift (pay_sum h l v hs)) fun _ _ => Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .set (by exact hb))
    (by omega)
theorem does_keyMessage {x : Formed G} (k : Kn (x.seat.proc.sown j)) : Does (W := W) u Kn (keyMessage j x) (2 * m) fun _ => True := by
  unfold keyMessage; split
  · exact .ret trivial
  refine Does.up (n := m + m) (Does.bind (does_firstReply h k _) fun _ _ => Does.get fun b _ => ?_) (by omega)
  split
  swap; · exact .ret trivial
  split
  · exact .ret trivial
  split
  · split
    swap; · exact Does.map _ (.lift (pay_deed h _ trivial))
    refine Does.get fun _ _ => ?_
    split
    · exact Does.bind (n' := 0) (Does.map _ (.lift (pay_deed h _ trivial))) fun _ _ => Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => .ret trivial
    · exact Does.get fun _ _ => .ret trivial
  · exact Does.bind (n' := 0) (.lift (pay_reply h _ _ _ k)) fun _ _ => Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => .ret trivial
theorem pay_owed (hG : G.Ok) {a : Seat G} (ha : a.proc.t.Ok) : Pay u (b.owed j a) (385 * e) fun _ => True := by
  unfold Books.owed; cases pool a.proc.memory
  exacts [.ret trivial, Pay.up (n := e + (384 * e + 0)) (Pay.bind (pay_cell h _ trivial) fun _ _ => Pay.bind (pay_known h _ (holders_le hG ha)) fun _ _ => .ret trivial) (by omega)]
theorem does_message (hG : G.Ok) {x : Formed G} (hx : x.seat.proc.t.Ok) (k : Kn (x.seat.proc.sown j)) :
    Does (W := W) u Kn (message j x) (2 * m + 385 * e) fun _ => True := by
  refine Does.get fun b hb => ?_
  refine Does.ite (fun _ => .map _ ((does_keyMessage h k).up (by omega))) fun _ => Does.ite (fun _ => ?_) fun _ => ?_
  · refine Does.up (n := m + (385 * e + 0)) (Does.bind (does_readying h _) fun _ _ => ?_) (by omega)
    exact Does.ite (fun _ => .ret trivial) fun _ => Does.bind (.lift (pay_owed h hG hx)) fun _ _ => .ret trivial
  split
  · refine Does.up (n := 64 * e + 0) (Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [.map _ (.each fun _ => .map _ (pay_named _ (h.dither ..))), .ret trivial]
  · split
    · exact (Does.map _ (.lift (pay_next h ..))).up (by omega)
    · exact Does.up (n := e + (m + (0 + 0))) (Does.bind (.lift (pay_named _ (h.bindSeed _ _ k))) fun _ _ => Does.bind
        (.lift (pay_reply h _ _ _ k)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
  · exact .ret trivial
theorem does_plain (hG : G.Ok) {x : Formed G} (hx : x.seat.proc.t.Ok) (k : Kn (x.seat.proc.sown j)) :
    Does (W := W) u Kn (plain j x) (2 * m + 385 * e + 3 * (G.n * e)) fun _ => True := by
  refine Does.up (n := 2 * m + 385 * e + (3 * (G.n * e) + (64 * 0 + 0))) (Does.bind (does_message h hG hx k) fun y _ => Does.bind (does_tagged h ..) fun _ _ =>
    Does.bind (.lift (.each fun c => ?_)) fun _ _ => .ret trivial) (by omega)
  split
  exacts [Pay.bind (n := 0) (m := 0) (pay_aid _ (h.setDither ..)) fun _ _ => pay_aid _ (h.showSeed ..), pay_aid _ (h.showSeed ..), .ret trivial]
theorem does_ending (rid) : Does (W := W) u Kn (ending rid j) (m + G.n * e) fun _ => True := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.bind (n' := G.n * e) (.lift (pay_deed h (.abort _) trivial)) fun y _ => ?_
  beta_reduce; split
  swap; · exact .ret trivial
  refine Does.up (n := G.n * e + (64 * 0 + 0)) (Does.bind (.lift (.each fun k => (Pay.bind (pay_named _ (h.setStreams ..)) fun _ _ => pay_named _ (h.setStreams ..)).up
    (by split_ifs with v w; exacts [absurd v (lt_asymm w), le_rfl, (Nat.zero_add _).le, Nat.zero_le _])))
    fun _ _ => Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .modify fun _ v => v) (by omega)
  cases Option.filter _ _
  exacts [.ret trivial, .each fun _ => pay_aid _ (h.setDither ..)]
variable (hG : G.Ok)
include hG
theorem does_starting {a : Proc G} (ha : a.t.Ok) : Does (W := W) u Kn (starting a) (256 * m) fun _ => True := by
  refine Does.get fun b hb => ?_
  split
  swap; · exact .ret trivial
  exact Does.bind (n' := 0) (.mapM _ ((honest_le _).trans (everyone_le hG ha)) fun j _ => .map _ (pay_deed h _ trivial)) fun _ _ => .set (by exact hb)
theorem does_dealing {a : Seat G} (ha : a.proc.t.Ok) (k : Kn (a.proc.sown i)) :
    Does (W := W) u Kn (dealing i a) (257 * m + (5 * (G.n * e) + 576 * e)) fun _ => True := by
  refine Does.up (n := 256 * m + (G.n * (3 * e + (e + (e + 0))) + (m + (64 * e + (128 * (3 * e + e) + (0 + 0)))))) (Does.bind (does_starting h hG ha) fun _ _ =>
    Does.get fun b _ => Does.bind (.lift (.each fun j => ?_)) fun _ _ => Does.bind (does_firstReply h k _) fun _ _ => Does.get fun _ _ =>
    Does.bind (.mapM _ (places_le ..) fun c _ => pay_named _ (h.bindSeed _ c k)) fun _ _ => Does.bind (.mapM _ (partners_le hG ha i) fun j _ => ?_) fun _ _ =>
    Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by ring_nf; omega)
  · split_ifs with v
    exacts [Pay.bind (pay_open h v) fun _ _ => Pay.bind (pay_named _ (h.ask _)) fun _ _ => Pay.bind (pay_named _ (h.ask _)) fun _ _ => .ret trivial,
      .ret trivial]
  · split_ifs with v
    exacts [Pay.bind (pay_open h v) fun _ _ => pay_named _ (h.ask _), pay_named _ ((h.bindKey _ _ k).trans (by omega))]
theorem does_greeting {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) (d) : Does (W := W) u Kn (greeting i a d) (257 * m) fun _ => True := by
  have tail : Does (W := W) u Kn (do
      let y : Message G := { deal := (((← get).dealt.lookup (a.rid, i)).getD {}).deal + d.deal }
      modify fun b => { b with said := ((a.th, i), y) :: b.said }
      pure (Word.deal y [] [])) 0 fun _ => True := Does.get fun _ _ => Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => .ret trivial
  unfold greeting; split
  exacts [Does.up (n := 256 * m + (m + 0)) (Does.bind (does_starting h hG ha) fun _ _ => Does.bind (does_firstReply h k _) fun _ _ => tail) (by omega), tail.up (by omega)]
theorem does_storing (a : Proc G) (key) : Does (W := W) u Kn (storing a key) (128 * m) fun _ => True := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.bind (n' := 0) (Does.loop _ ((honest_le _).trans (Packed.card_on_le hG _)) (fun j _ _ => Does.get fun b _ => ?_) _) fun _ _ => .modify fun _ v => v
  split
  exacts [Does.bind (n' := 0) (.lift (pay_deed h _ trivial)) fun _ _ => .ret trivial, .ret trivial]
theorem does_sealing {x : Formed G} (hx : x.seat.proc.t.Ok) (k : Kn (x.seat.proc.sown i)) :
    Does (W := W) u Kn (sealing i x) (514 * m + (771 * (G.n * e) + 298370 * e)) fun _ => True := by
  have hs := tagging_le hG hx x.seat.proc.depth
  refine Does.get fun _ _ => Does.up (n := 1792 * e + (256 * (2 * m + 385 * e + 3 * (G.n * e) + (769 * e + 0)) + (2 * m + 385 * e + 3 * (G.n * e) + (769 * e + 0))))
    (Does.bind (does_marking h _ _ hs _ hx k) fun y _ => Does.ite (fun _ => ?_) fun _ => Does.get fun _ _ => .ret trivial) (by omega)
  have rest : Does (W := W) u Kn (do
      let a := x.seat.proc; let v := a.th; let s := tagging a.t a.depth
      let b ← get
      for j in (honest s).erase i do
        let some y := b.formed.lookup (.view, v, j) | pure ()
        if b.Out .view v s j y.seat.ring ∧ (b.said.lookup (v, j)).isNone then opening .view v s j y.seat.ring (← plain j y)
      let body ← if b.Out .view v s i x.seat.ring then do
          let m ← plain i x
          pure (under (← (← get).pad .view v s i x.seat.ring) (List.replicate 48 0 ++ m))
        else (fun c => under c (List.replicate (48 + W.size a.t i a.past) 0)) <$> (cell (.cover .view v i) : Deeds G _)
      modify fun b => { b with sent := ((v, i), body) :: b.sent }
      pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (v, i)).getD [])))
      (256 * (2 * m + 385 * e + 3 * (G.n * e) + (769 * e + 0)) + (2 * m + 385 * e + 3 * (G.n * e) + (769 * e + 0))) fun _ => True := by
    refine Does.get fun b hb => Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j _ _ => ?_) _) fun _ _ => ?_
    · split
      swap; · exact .ret trivial
      rename_i z hz
      exact Does.ite (fun _ => Does.bind (does_plain h hG (hb.2.1 _ (pair_mem hz)).1 (hb.2.1 _ (pair_mem hz)).2) fun _ _ => Does.bind (does_opening h _ _ hs _) fun _ _ => .ret trivial) fun _ => .ret trivial
    have tail (body : Bytes) : Does (W := W) u Kn (do
        modify fun b => { b with sent := ((x.seat.proc.th, i), body) :: b.sent }
        pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (x.seat.proc.th, i)).getD []))) 0 fun _ => True :=
      Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => Does.get fun _ _ => .ret trivial
    exact Does.ite (fun _ => Does.bind (does_plain h hG hx k) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs)) fun _ _ => tail _)
      fun _ => Does.up (n := e + 0) (Does.bind (.map _ (.lift (pay_cell h _ trivial))) fun _ _ => tail _) (by omega)
  refine Does.ite (fun _ => Does.up (Does.bind (n := 0) (T := fun _ => True) ?_ fun _ _ => rest) (Nat.zero_add _).le) fun _ => rest
  exact .modify fun _ v => v
theorem does_shownBy {a : Seat G} (ha : a.proc.t.Ok) {i} (k : Kn (a.proc.sown i)) : Does (W := W) u Kn (shownBy j a) (384 * e) fun _ => True := by
  refine Does.get fun b _ => Does.up (n := 64 * 0 + (128 * (3 * e) + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => ?_) fun _ _ =>
    Does.bind (.mapM _ (partners_le hG ha j) fun _ _ => pay_runKey h k) fun _ _ => .ret trivial) (by omega)
  split_ifs
  exacts [pay_aid _ (h.showSeed ..), .ret trivial]
theorem does_stopping {a : Seat G} (ha : a.proc.t.Ok) (k : Kn (a.proc.sown i)) : Does (W := W) u Kn (stopping i a) (128 * m + 128 * (G.n * e) + 150529 * e) fun _ => True := by
  have hs := parties_le hG ha; have hs' : #a.proc.t.parties ≤ 256 := hs.trans (by omega)
  refine Does.get fun _ _ => Does.up (n := 1792 * e + (128 * (m + G.n * e + 0) + (128 * (384 * e + (769 * e + 0)) + (384 * e + (769 * e + 0)))))
    (Does.bind (does_marking (x := { seat := a }) h _ _ hs' _ ha k) fun y _ => Does.get fun b hb => ?_) (by omega)
  have tail : Does (W := W) u Kn (do
      let m ← shownBy i a
      pure (Word.sealed (G := G) (y.1, y.2, under (← (← get).pad .failed a.proc.rid a.proc.t.parties i a.ring) (List.replicate 48 0 ++ m)))) (384 * e + (769 * e + 0)) fun _ => True :=
    Does.bind (does_shownBy h hG ha k) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs')) fun _ _ => .ret trivial
  dsimp only; split
  · split
    swap; · exact tail.up (by omega)
    refine Does.bind (Does.loop _ ((honest_le _).trans hs) (fun j _ _ => Does.bind (does_ending h _) fun _ _ => .ret trivial) _) fun _ _ =>
      Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j v _ => ?_) _) fun _ _ => tail
    refine Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_opening h _ _ hs' _) fun _ _ => .ret trivial
    cases hz : b.formed.lookup (.failed, a.proc.rid, j)
    exacts [does_shownBy h hG ha k, does_shownBy h hG (hb.2.1 _ (pair_mem hz)).1 (hb.2.1 _ (pair_mem hz)).2]
  · exact Does.up (n := 64 * 0 + (e + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => pay_aid _ (h.addSeeds ..)) fun _ _ =>
      Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .ret trivial) (by omega)
theorem does_beginning {a : Proc G} (ha : a.t.Ok) (v r) : Does (W := W) u Kn (beginning a v r) (128 * (2 * m)) fun _ => True := by
  refine Does.bind (n' := 0) (Does.loop _ ((honest_le _).trans (holders_le hG ha)) (fun j _ _ => ?_) _) fun _ _ => .ret trivial
  refine Does.up (n := m + (m + (0 + 0))) (Does.bind (does_readying h _) fun _ _ => ?_) (by omega)
  beta_reduce; split
  swap; · exact .ret trivial
  exact Does.bind (T := fun _ => True) (.lift (pay_deed h _ trivial)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial
theorem does_speaking {a : Seat G} (ha : a.proc.t.Ok) (k x) : Does (W := W) u Kn (speaking i a k x) (257 * m + 3 * (G.n * e)) fun _ => True := by
  unfold speaking; dsimp only; split
  swap; · exact .ret trivial
  rename_i run _
  have tail : Does (W := W) u Kn (do
      let b ← get
      let y ← (b.said.lookup ((a.proc.phase k).2, i)).elim (bodyOf <$> (deed (.next ((b.phases.lookup ((a.proc.phase k).1, i)).getD 0) x.1 x.2) : Deeds G _)) pure
      pure (Word.clear y (← tagged i a.ring (a.proc.phase k).2 (faceAt run) y))) (m + (3 * (G.n * e) + 0)) fun _ => True := by
    refine Does.get fun b _ => Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_tagged h ..) fun _ _ => .ret trivial
    cases b.said.lookup ((a.proc.phase k).2, i)
    exacts [.map _ (.lift (pay_deed h _ trivial)), .ret trivial]
  refine Does.get fun b _ => ?_
  split
  exacts [(Does.bind (does_beginning h hG ha ..) fun _ _ => tail).up (by omega), tail.up (by omega)]
theorem does_feeding {a : Seat G} (ha : a.proc.t.Ok) (k v) : Does (W := W) u Kn (feeding j a k v) (2 * m + 769 * e) fun _ => True := by
  unfold feeding; dsimp only; split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  refine Does.get fun b _ => Does.up (n := 384 * e + (385 * e + 0) + 2 * m) (Does.bind (T := fun _ => True) (.lift
    (Pay.bind (pay_known h _ (signers_le hG ha)) fun _ _ => Pay.bind (pay_owed h hG ha) fun _ _ => .ret trivial)) fun _ _ => ?_) (by omega)
  split
  · refine Does.up (n := m + (m + (0 + 0))) (Does.bind (does_readying h _) fun _ _ => ?_) (by omega)
    beta_reduce; split
    swap; · exact .ret trivial
    exact Does.bind (T := fun _ => True) (.lift (pay_deed h _ trivial)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial
  · exact Does.up (n := m + (0 + 0)) (Does.bind (.lift (pay_deed h _ trivial)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
theorem does_summing {a : Seat G} (ha : a.proc.t.Ok) (k v) : Does (W := W) u Kn (summing i a k v) (256 * m + 98433 * e) fun _ => True := by
  unfold summing; dsimp only; split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  refine Does.get fun b hb => ?_
  split
  swap; · exact .ret trivial
  have tail (y : Vals) : Does (W := W) u Kn (do
      modify fun b => { b with spoke := (((a.proc.phase k).2, i), a, k, v, y) :: b.spoke }
      pure (Word.summed (G := G) y)) (0 + 0) fun _ => True :=
    Does.bind (.modify fun _ w => ⟨w.1, w.2.1, fun z m => by rcases List.mem_cons.1 m with rfl | m; exacts [ha, w.2.2 z m]⟩) fun _ _ => .ret trivial
  refine Does.up (n := e + (128 * (2 * m + 769 * e) + (0 + (0 + (0 + 0))))) (Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => ?_) (by omega)
  beta_reduce; split
  swap; · exact (Does.bind (n := 0) (T := fun _ => True) (.ret trivial) fun _ _ => tail _).up (by omega)
  refine Does.bind (.map _ (.mapAct _ ((honest_le _).trans (signers_le hG ha)) fun j _ => ?_)) fun _ _ =>
    Does.bind (.modify fun _ w => w) fun _ _ => Does.bind (T := fun _ => True) (.ret trivial) fun _ _ => tail _
  cases hz : b.spoke.lookup ((a.proc.phase k).2, j)
  exacts [does_feeding h hG ha .., does_feeding h hG (hb.2.2 _ (pair_mem hz)) ..]
theorem does_truly {a a' : Seat G} (ha : a.proc.t.Ok) (ha' : a'.proc.t.Ok) (key) (x : Given G) (w)
    (k : w = .nothing ∨ Kn (a'.proc.sown i) ∧ (x.First ∨ Kn (a.proc.sown i))) :
    Does (W := W) u Kn (truly i a a' key x w) (642 * m + (771 * (G.n * e) + 298370 * e)) fun _ => True := by
  unfold truly; split
  · exact (does_greeting h hG ha' (k.resolve_left nofun).1 _).up (by omega)
  · exact (does_dealing h hG ha' (k.resolve_left nofun).1).up (by omega)
  · refine Does.up (n := 128 * m + (514 * m + (771 * (G.n * e) + 298370 * e))) (Does.bind (T := fun _ => True) ?_ fun _ _ =>
      does_sealing (x := ⟨a', _, _⟩) h hG ha' (k.resolve_left nofun).1) (by omega)
    cases key
    exacts [.ret trivial, does_storing h hG ..]
  · exact (does_stopping h hG ha ((k.resolve_left nofun).2.resolve_left nofun)).up (by omega)
  · exact (Does.map _ (does_tagged h ..)).up (by omega)
  · exact (does_speaking h hG ha' ..).up (by omega)
  · exact (does_summing h hG ha' ..).up (by omega)
  · exact (does_summing h hG ha' ..).up (by omega)
  · exact .ret trivial
end
end MoulinHelped.Sealed.OnBytes.ChosenMoves
