import MoulinHelped.Sealed.OnBytes.Proof.CountsWorld
/-! # The calls of one step of the books -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V}

/-- The cells that the books read themselves. -/
def Cell.Plain : Cell G → Prop
  | .base (.hash _) | .base (.keyed ..) | .base (.markHash ..) | .base (.cover ..) | .base (.audit ..) | .echo .. | .mark .. | .nonce .. | .cover .. | .markHash .. | .string .. => True
  | .base (.streams _ a b) => ¬ Shut (pairOf a b) | .base (.bindKey _ _ p) => ¬ Shut p | _ => False
def apart (x : Move G) : Bool := x.isOra || x.isPeek
/-- Bounds on weights: o for a call of H, m for another move and e for a cell or a value under a name. Kn holds of the seeds that may be named. -/
structure Fees (u : Call G → ℕ) (Kn : Sown G → Prop) (o m e : ℕ) (t : ℕ := m) : Prop where
  (ora : ∀ z, u (.inl (.online (.ora z), none)) ≤ o) (move : ∀ x, ¬ apart x → u (.inl (x, none)) ≤ m)
  (with' : ∀ x s y, ¬ apart x → Kn s → u (.inl (x, some (s, y))) ≤ m) (cell : ∀ c, Cell.Plain c → u (.inr (.cell c)) ≤ e)
  (bindSeed : ∀ s c, Kn s → u (.inr (.bindSeed s c)) ≤ e) (bindKey : ∀ s p, Kn s → u (.inr (.bindKey s.rid p)) ≤ e)
  (showKey : ∀ s p, Kn s → u (.inr (.showKey s.rid p)) ≤ e) (showSeed : ∀ s c, u (.inr (.showSeed s c)) = 0)
  (addSeeds : ∀ s s' c, u (.inr (.addSeeds s s' c)) = 0) (dither : ∀ s y c, u (.inr (.dither s y c)) ≤ e)
  (setStreams : ∀ r a b y, u (.inr (.setStreams r a b y)) ≤ if a < b then e else 0) (setDither : ∀ s y c d, u (.inr (.setDither s y c d)) = 0)
  (peek : ∀ c r, u (.inl (.online (.peek c r), none)) ≤ t)
def Books.Fit (b : Books D) (Kn : Sown G → Prop) : Prop := (∀ i p, ∀ a ∈ (b.desk i).procs p, a.Fit i ∧ (a.memory = {} ∨ Kn (a.sown i))) ∧
  (∀ y ∈ b.formed, y.2.1.t.Ok ∧ Kn (y.2.1.sown y.1.2.2)) ∧ ∀ y ∈ b.spoke, y.2.1.t.Ok
/-- A step on the books keeps them fit, pays at most n, and gives a result that meets T. -/
structure Does (u : Call G → ℕ) (Kn : Sown G → Prop) (p : Act D α) (n : ℕ) (T : α → Prop) : Prop where
  out : ∀ b : Books D, b.Fit Kn → Pay u (p.run b) n fun r => r.2.Fit Kn ∧ T r.1
variable {u : Call G → ℕ} {Kn : Sown G → Prop} {o m e n n' : ℕ} {T : α → Prop} {T' : β → Prop}
theorem Does.up {p : Act D α} (h : Does u Kn p n T) (l : n ≤ n') : Does u Kn p n' T := ⟨fun b hb => (h.1 b hb).up l⟩
theorem Does.ret {a : α} (h : T a) : Does (D := D) u Kn (pure a) n T := ⟨fun _ hb => ⟨hb, h⟩⟩
theorem Does.bind {p : Act D α} {f : α → Act D β} (h : Does u Kn p n T) (h' : ∀ a, T a → Does u Kn (f a) n' T') : Does u Kn (p >>= f) (n + n') T' :=
  ⟨fun b hb => Pay.bind (h.1 b hb) fun r hr => (h' r.1 hr.2).1 r.2 hr.1⟩
theorem Does.map {p : Act D α} (f : α → β) (h : Does u Kn p n T) : Does u Kn (f <$> p) n fun _ => True :=
  ⟨fun b hb => Pay.bind (m := 0) (h.1 b hb) fun _ hr => .ret ⟨hr.1, trivial⟩⟩
theorem Does.lift {p : Calls G α} (h : Pay u p n T) : Does (D := D) u Kn (liftM p) n T := ⟨fun _ hb => Pay.bind (m := 0) h fun _ v => .ret ⟨hb, v⟩⟩
theorem Does.get {f : Books D → Act D β} (h : ∀ b, b.Fit Kn → Does u Kn (f b) n T') : Does u Kn (get >>= f) n T' := ⟨fun b hb => (h b hb).1 b hb⟩
theorem Does.set {b : Books D} (h : b.Fit Kn) : Does u Kn (set b : Act D PUnit) n fun _ => True := ⟨fun _ _ => ⟨h, trivial⟩⟩
theorem Does.modify {f : Books D → Books D} (h : ∀ b, b.Fit Kn → (f b).Fit Kn) : Does u Kn (modify f : Act D PUnit) n fun _ => True :=
  ⟨fun b hb => ⟨h b hb, trivial⟩⟩
theorem Does.mapM (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Calls G β} (h : ∀ j ∈ l, Pay u (f j) n fun _ => True) :
    Does (D := D) u Kn (l.mapM fun j => liftM (f j)) (k * n) fun _ => True := by
  induction l generalizing k with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Does.up (n := n + (k * n + 0)) (Does.bind (.lift (h a (.head _))) fun y _ => Does.bind (ih (by simpa using hk) fun j v => h j (.tail _ v)) fun _ _ => .ret trivial)
      (by rw [Nat.succ_mul]; omega)
theorem Does.mapAct (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Act D β} (h : ∀ j ∈ l, Does u Kn (f j) n fun _ => True) :
    Does u Kn (l.mapM f) (k * n) fun _ => True := by
  induction l generalizing k with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Does.up (n := n + (k * n + 0)) (Does.bind (h a (.head _)) fun y _ => Does.bind (ih (by simpa using hk) fun j v => h j (.tail _ v)) fun _ _ => .ret trivial)
      (by rw [Nat.succ_mul]; omega)
theorem Does.loop (l : List γ) {k} (hk : l.length ≤ k) {f : γ → β → Act D (ForInStep β)} (h : ∀ j ∈ l, ∀ s, Does u Kn (f j s) n fun _ => True) (s) :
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
theorem open_pair' {i j : Party G} (h : j ∈ G.corrupt) : ¬ Shut (pairOf i j) ∧ ¬ Shut (pairOf j i) := by
  constructor <;> (rintro ⟨x, y⟩; rcases le_total i j with v | v <;> simp [pairOf, v] at x y <;> contradiction)
theorem honest_le (s : Finset (Party G)) : (honest s).length ≤ #s := by rw [honest, length_sort]; exact card_le_card sdiff_subset
theorem pair_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨x, y⟩ := x
    rw [List.lookup_cons] at h
    cases v : a == x <;> simp only [v] at h
    · exact .tail _ (ih h)
    · cases h; cases eq_of_beq v; exact .head _

section
variable {tk : ℕ} (h : Fees u Kn o m e tk) {b : Books D} {i j : Party G}
include h
theorem pay_cell (c : Cell G) (p : c.Plain) : Pay u (cell c) e fun _ => True := .ask (Sum.inr _) id (h.cell c p) fun _ => trivial
omit h in
theorem pay_aid (x : Aid G) (p : u (.inr x) = 0) : Pay u (aid x) n fun _ => True := .ask (Sum.inr x) id (p ▸ Nat.zero_le _) fun _ => trivial
omit h in
theorem pay_name (x : Aid G) (p : u (.inr x) ≤ n) : Pay u (aid x) n fun _ => True := .ask (Sum.inr x) id p fun _ => trivial
theorem pay_move (x : Move G) (p : ¬ apart x) : Pay u (move x) m fun _ => True := .ask (Sum.inl (x, none)) id (h.move x p) fun _ => trivial
theorem pay_with (x : Move G) (p : ¬ apart x) {s y} (k : Kn s) : Pay u (move x (some (s, y))) m fun _ => True :=
  .ask (Sum.inl (x, some (s, y))) id (h.with' x s y p k) fun _ => trivial
theorem pay_late : Pay u (lateRuns (G := G)) m fun _ => True := .map _ (pay_move h (.online .look) nofun)
theorem pay_mark (l v) : Pay u (b.mark l i j v) e fun _ => True := by unfold Books.mark; split_ifs <;> exact pay_cell h _ trivial
theorem pay_echo (v y) : Pay u (b.echo i j v y) e fun _ => True := by unfold Books.echo; split_ifs <;> exact pay_cell h _ trivial
theorem pay_runKey {s : Sown G} (k : Kn s) : Pay u (b.runKey i j s.rid) e fun _ => True := by
  unfold Books.runKey; split_ifs
  exacts [pay_cell h _ trivial, pay_name _ (h.showKey _ _ k), .ret trivial]
theorem pay_sum (l v) {s : Finset (Party G)} {k} (hs : #s ≤ k) : Pay u (b.sum l v s i) (k * e) fun _ => True :=
  .map _ ((Pay.mapM' _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..).mono le_rfl fun _ _ => trivial)
theorem pay_pad (l v) {s : Finset (Party G)} (hs : #s ≤ 128) : Pay u (b.pad l v s i) (128 * e + e) fun _ => True :=
  Pay.bind (pay_sum h l v hs) fun y _ => by cases b.pads.lookup (l, y, v, i); exacts [pay_cell h _ trivial, .ret trivial]
theorem pay_known (v) {s : Finset (Party G)} (hs : #s ≤ 128) : Pay u (b.known i v s) (128 * e) fun _ => True :=
  .map _ ((Pay.mapM' _ ((others_card ..).trans hs) fun _ _ => .map _ (by split_ifs; exacts [pay_cell h _ trivial, .ret trivial])).mono le_rfl fun _ _ => trivial)
theorem does_readying (a : Proc G) : Does (D := D) u Kn (readying j a) m fun _ => True := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  split
  · exact .ret trivial
  exact Does.up (n := m + (0 + 0)) (Does.bind (.lift (pay_move h _ (by nofun))) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
theorem does_tagged (v s y) : Does (D := D) u Kn (tagged i v s y) (G.n * e) fun _ => True := by
  refine Does.get fun b hb => ?_
  split
  · exact Does.bind (n' := 0) (.lift (.each fun _ => pay_echo h ..)) fun _ _ => Does.bind (n := 0) (n' := 0) (.set (by exact hb)) fun _ _ => .ret trivial
  · exact Does.up (n := 0 + (0 + 0)) (Does.bind (T := fun _ => True) (.ret trivial) fun _ _ => Does.bind (.set (by exact hb)) fun _ _ => .ret trivial) (by omega)
variable (hG : G.Ok)
include hG
theorem pay_owed {a : Proc G} (ha : a.t.Ok) : Pay u (b.owed j a) (e + (128 * e + 0)) fun _ => True := by
  unfold Books.owed; cases pool a.memory
  exacts [.ret trivial, Pay.bind (pay_cell h _ trivial) fun _ _ => Pay.bind (pay_known h _ (holders_le hG ha)) fun _ _ => .ret trivial]
theorem does_dealing {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) :
    Does (D := D) u Kn (dealing i a) (385 * m + (3 * (G.n * e) + 320 * e)) fun _ => True := by
  have tail (b : Books D) : Does (D := D) u Kn (do
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) (320 * e) fun _ => True := by
    refine Does.up (n := 64 * e + (128 * (e + e) + 0)) (Does.get fun _ _ => Does.bind (.mapM _ (places_le ..) fun c _ => pay_name _ (h.bindSeed _ c k)) fun _ _ =>
      Does.bind (.mapM _ (partners_le hG ha i) fun j _ => ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs with v
    exacts [Pay.bind (pay_runKey h k) fun _ _ => pay_cell h _ (open_pair' v).1, pay_name _ ((h.bindKey _ _ k).trans (Nat.le_add_right ..))]
  have mid : Does (D := D) u Kn (do
      let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
      match b.dealt.lookup (a.rid, i), root i with
      | none, .inl no => do
        let named ← (each G.n fun j => if j ∈ G.corrupt then do
          let k ← b.runKey i j a.rid
          pure (some (update (← cell (.base (.streams k i j))) .online 0, update (← cell (.base (.streams k j i))) .online 0)) else pure none : Calls G _)
        let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
        modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders, none, false, none, 0⟩) :: b.base }
      | _, _ => pure ()
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) (m + (3 * (G.n * e) + 320 * e)) fun _ => True := by
    refine Does.get fun b hb => ?_
    dsimp only; split
    swap; · exact (tail b).up (by omega)
    refine Does.up (n := G.n * (e + (e + (e + 0))) + (m + (0 + 320 * e))) (Does.bind (.lift (.each fun j => ?_)) fun _ _ =>
      Does.bind (.lift (pay_with h _ (by nofun) k)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => tail b) (by ring_nf; omega)
    split_ifs with v
    exacts [Pay.bind (pay_runKey h k) fun _ _ => Pay.bind (pay_cell h _ (open_pair' v).1) fun _ _ => Pay.bind (pay_cell h _ (open_pair' v).2) fun _ _ => .ret trivial,
      .ret trivial]
  refine Does.get fun b hb => ?_
  split
  swap; · exact mid.up (by omega)
  exact Does.up (n := 128 * (m + (m + (m + 0))) + (0 + (m + (3 * (G.n * e) + 320 * e)))) (Does.bind (.mapM _ ((honest_le _).trans (parties_le hG ha)) fun j _ =>
    Pay.bind (pay_move h .look nofun) fun _ _ => Pay.bind (pay_move h (.start j _) nofun) fun _ _ => Pay.bind (pay_move h .look nofun) fun _ _ => .ret trivial) fun _ _ =>
    Does.bind (.modify fun _ v => v) fun _ _ => mid) (by omega)
omit hG in
theorem does_marking (l v) {s : Finset (Party G)} (hs : #s ≤ 128) (last) {x : Formed G} (hx : x.1.t.Ok) (k : Kn (x.1.sown i)) :
    Does (D := D) u Kn (marking i l v s last x) (384 * e) fun _ => True := by
  have tail (give : List Mark) : Does (D := D) u Kn (do
      let b ← get
      let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v j i (← b.mark l j i v))) : Calls G _) else pure []
      pure (give, hashes)) (256 * e) fun _ => True := by
    refine Does.get fun b _ => ?_
    split
    swap; · exact .ret trivial
    refine Does.up (n := 128 * (e + e) + 0) (Does.bind (.mapM _ ((others_card ..).trans hs) fun j _ => ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [(pay_cell h (.markHash v j i) trivial).up (by omega), Pay.bind (pay_mark h ..) fun _ _ => pay_cell h _ trivial]
  refine Does.get fun b hb => Does.up (n := 128 * e + (0 + 256 * e)) (Does.bind (.mapM _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..) fun give _ => ?_) (by omega)
  dsimp only; split
  · refine Does.bind (.set ?_) fun _ _ => tail give
    refine ⟨hb.1, fun y m => ?_, hb.2.2⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨hx, k⟩, hb.2.1 y m]
  · exact (tail give).up (by omega)
omit hG in
theorem does_opening (l v) {s : Finset (Party G)} (hs : #s ≤ 128) (y) : Does (D := D) u Kn (opening l v s j y) (128 * e + (e + 0)) fun _ => True :=
  Does.get fun _ hb => Does.bind (.lift (pay_sum h l v hs)) fun _ _ => Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .set (by exact hb)
theorem does_message {x : Formed G} (hx : x.1.t.Ok) (k : Kn (x.1.sown j)) : Does (D := D) u Kn (message j x) (3 * m + 129 * e) fun _ => True := by
  refine Does.get fun b hb => ?_
  dsimp only; split
  · refine Does.up (n := m + (e + (128 * e + 0) + 0)) (Does.bind (does_readying h _) fun _ _ => ?_) (by omega)
    split
    exacts [.ret trivial, Does.bind (.lift (pay_owed h hG hx)) fun _ _ => .ret trivial]
  split
  · refine Does.up (n := 64 * e + 0) (Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [.map _ (.each fun _ => .map _ (pay_name _ (h.dither ..))), .ret trivial]
  · split
    · exact (Does.map _ (.lift (pay_move h _ (by nofun)))).up (by omega)
    · exact Does.up (n := e + (m + (m + (m + 0)) + (0 + 0))) (Does.bind (.lift (pay_name _ (h.bindSeed _ _ k))) fun _ _ => Does.bind (T := fun _ => True) (.lift
        (Pay.bind (pay_late h) fun _ _ => Pay.bind (pay_with h _ (by nofun) k) fun _ _ => Pay.bind (pay_late h) fun _ _ => .ret trivial)) fun _ _ =>
        Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
  · exact .ret trivial
theorem does_plain {x : Formed G} (hx : x.1.t.Ok) (k : Kn (x.1.sown j)) : Does (D := D) u Kn (plain j x) (3 * m + G.n * e + 129 * e) fun _ => True := by
  refine Does.up (n := 3 * m + 129 * e + (G.n * e + (64 * 0 + 0))) (Does.bind (does_message h hG hx k) fun y _ => Does.bind (does_tagged h ..) fun _ _ =>
    Does.bind (.lift (.each fun c => ?_)) fun _ _ => .ret trivial) (by omega)
  split
  exacts [Pay.bind (n := 0) (m := 0) (pay_aid _ (h.setDither ..)) fun _ _ => pay_aid _ (h.showSeed ..), pay_aid _ (h.showSeed ..), .ret trivial]
theorem does_sealing {x : Formed G} (hx : x.1.t.Ok) (k : Kn (x.1.sown i)) :
    Does (D := D) u Kn (sealing i x) (387 * m + (129 * (G.n * e) + 33666 * e)) fun _ => True := by
  have hs := taggers_le hG hx x.1.depth
  refine Does.get fun _ _ => Does.up (n := 384 * e + (128 * (3 * m + G.n * e + 129 * e + (128 * e + (e + 0) + 0)) + (3 * m + G.n * e + 129 * e + (128 * e + e + 0))))
    (Does.bind (does_marking h _ _ hs _ hx k) fun y _ => ?_) (by omega)
  dsimp only; split
  swap; · exact Does.get fun _ _ => .ret trivial
  refine Does.get fun b hb => ?_
  have tail (body : Bytes) : Does (D := D) u Kn (do
      modify fun b => { b with sent := ((x.1.th, i), body) :: b.sent }
      pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (x.1.th, i)).getD []))) 0 fun _ => True :=
    Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => Does.get fun _ _ => .ret trivial
  split
  · rename_i whole
    refine Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j v _ => ?_) _) fun _ _ =>
      Does.bind (does_plain h hG hx k) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs)) fun _ _ => tail _
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (whole j ((mem_sort _).1 (List.mem_of_mem_erase v)))
    rw [hz]
    exact Does.bind (does_plain h hG (hb.2.1 _ (pair_mem hz)).1 (hb.2.1 _ (pair_mem hz)).2) fun _ _ => Does.bind (does_opening h _ _ hs _) fun _ _ => .ret trivial
  · exact Does.up (n := e + 0) (Does.bind (.map _ (.lift (pay_cell h _ trivial))) fun _ _ => tail _) (by omega)
theorem does_shownBy {a : Proc G} (ha : a.t.Ok) {i} (k : Kn (a.sown i)) : Does (D := D) u Kn (shownBy j a) (128 * e) fun _ => True := by
  refine Does.get fun b _ => Does.up (n := 64 * 0 + (128 * e + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => ?_) fun _ _ =>
    Does.bind (.mapM _ (partners_le hG ha j) fun _ _ => pay_runKey h k) fun _ _ => .ret trivial) (by omega)
  split_ifs
  exacts [pay_aid _ (h.showSeed ..), .ret trivial]
omit hG in
theorem does_ending (rid) : Does (D := D) u Kn (ending rid j) (m + G.n * e) fun _ => True := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.bind (n' := G.n * e) (.lift (pay_move h (.abort _) nofun)) fun y _ => ?_
  beta_reduce; split
  swap; · exact .ret trivial
  refine Does.up (n := G.n * e + (64 * 0 + 0)) (Does.bind (.lift (.each fun k => (Pay.bind (pay_name _ (h.setStreams ..)) fun _ _ => pay_name _ (h.setStreams ..)).up
    (by split_ifs with v w; exacts [absurd v (lt_asymm w), le_rfl, (Nat.zero_add _).le, Nat.zero_le _])))
    fun _ _ => Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .modify fun _ v => v) (by omega)
  cases Option.filter _ _
  exacts [.ret trivial, .each fun _ => pay_aid _ (h.setDither ..)]
theorem does_stopping {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) : Does (D := D) u Kn (stopping i a) (128 * m + 128 * (G.n * e) + 33537 * e) fun _ => True := by
  have hs := parties_le hG ha
  refine Does.get fun _ _ => Does.up (n := 384 * e + (128 * (m + G.n * e + 0) + (128 * (128 * e + (128 * e + (e + 0) + 0)) + (128 * e + (128 * e + e + 0)))))
    (Does.bind (does_marking (x := (a, 0)) h _ _ hs _ ha k) fun y _ => Does.get fun b hb => ?_) (by omega)
  have tail : Does (D := D) u Kn (do
      let m ← shownBy i a
      pure (Word.sealed (G := G) (y.1, y.2, under (← (← get).pad .failed a.rid a.t.parties i) (List.replicate 48 0 ++ m)))) (128 * e + (128 * e + e + 0)) fun _ => True :=
    Does.bind (does_shownBy h hG ha k) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs)) fun _ _ => .ret trivial
  split
  · split
    swap; · exact tail.up (by omega)
    refine Does.bind (Does.loop _ ((honest_le _).trans hs) (fun j _ _ => Does.bind (does_ending h _) fun _ _ => .ret trivial) _) fun _ _ =>
      Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j v _ => ?_) _) fun _ _ => tail
    refine Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_opening h _ _ hs _) fun _ _ => .ret trivial
    cases hz : b.formed.lookup (.failed, a.rid, j)
    exacts [does_shownBy h hG ha k, does_shownBy h hG (hb.2.1 _ (pair_mem hz)).1 (hb.2.1 _ (pair_mem hz)).2]
  · exact Does.up (n := 64 * 0 + (e + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => pay_aid _ (h.addSeeds ..)) fun _ _ =>
      Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .ret trivial) (by omega)
theorem does_beginning {a : Proc G} (ha : a.t.Ok) (v r) : Does (D := D) u Kn (beginning a v r) (128 * (3 * m)) fun _ => True := by
  refine Does.bind (n' := 0) (Does.loop _ ((honest_le _).trans (holders_le hG ha)) (fun j _ _ => ?_) _) fun _ _ => .ret trivial
  refine Does.up (n := m + (m + (m + 0) + (0 + 0))) (Does.bind (does_readying h _) fun _ _ => ?_) (by omega)
  beta_reduce; split
  swap; · exact .ret trivial
  exact Does.bind (T := fun _ => True) (.lift (Pay.bind (pay_late h) fun _ _ => Pay.bind (pay_move h _ (by nofun)) fun _ _ => .ret trivial)) fun _ _ =>
    Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial
theorem does_speaking {a : Proc G} (ha : a.t.Ok) (k x) : Does (D := D) u Kn (speaking i a k x) (385 * m + G.n * e) fun _ => True := by
  unfold speaking; split
  swap; · exact .ret trivial
  rename_i run _
  have tail : Does (D := D) u Kn (do
      let b ← get
      let y ← (b.said.lookup ((a.phase k).2, i)).elim (bodyOf <$> (move (.online (.next ((b.phases.lookup ((a.phase k).1, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
      pure (Word.clear y (← tagged i (a.phase k).2 (faceAt run) y))) (m + (G.n * e + 0)) fun _ => True := by
    refine Does.get fun b _ => Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_tagged h ..) fun _ _ => .ret trivial
    cases b.said.lookup ((a.phase k).2, i)
    exacts [.map _ (.lift (pay_move h _ (by nofun))), .ret trivial]
  refine Does.get fun b _ => ?_
  split
  exacts [(Does.bind (does_beginning h hG ha ..) fun _ _ => tail).up (by omega), tail.up (by omega)]
theorem does_feeding {a : Proc G} (ha : a.t.Ok) (k v) : Does (D := D) u Kn (feeding j a k v) (3 * m + 257 * e) fun _ => True := by
  unfold feeding; split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  refine Does.get fun b _ => Does.up (n := 128 * e + (e + (128 * e + 0) + 0) + 3 * m) (Does.bind (T := fun _ => True) (.lift
    (Pay.bind (pay_known h _ (signers_le hG ha)) fun _ _ => Pay.bind (pay_owed h hG ha) fun _ _ => .ret trivial)) fun _ _ => ?_) (by omega)
  split
  · refine Does.up (n := m + (m + (m + 0) + (0 + 0))) (Does.bind (does_readying h _) fun _ _ => ?_) (by omega)
    beta_reduce; split
    swap; · exact .ret trivial
    exact Does.bind (T := fun _ => True) (.lift (Pay.bind (pay_late h) fun _ _ => Pay.bind (pay_move h _ (by nofun)) fun _ _ => .ret trivial)) fun _ _ =>
      Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial
  · exact Does.up (n := m + (0 + 0)) (Does.bind (.lift (pay_move h _ (by nofun))) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
theorem does_summing {a : Proc G} (ha : a.t.Ok) (k v) : Does (D := D) u Kn (summing i a k v) (384 * m + 32897 * e) fun _ => True := by
  unfold summing; split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  refine Does.get fun b hb => ?_
  dsimp only; split
  swap; · exact .ret trivial
  have tail (y : Vals) : Does (D := D) u Kn (do
      modify fun b => { b with spoke := (((a.phase k).2, i), a, k, v, y) :: b.spoke }
      pure (Word.summed (G := G) y)) (0 + 0) fun _ => True :=
    Does.bind (.modify fun _ w => ⟨w.1, w.2.1, fun z m => by rcases List.mem_cons.1 m with rfl | m; exacts [ha, w.2.2 z m]⟩) fun _ _ => .ret trivial
  refine Does.up (n := e + (128 * (3 * m + 257 * e) + (0 + (0 + (0 + 0))))) (Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => ?_) (by omega)
  beta_reduce; split
  swap; · exact (Does.bind (n := 0) (T := fun _ => True) (.ret trivial) fun _ _ => tail _).up (by omega)
  refine Does.bind (.map _ (.mapAct _ ((honest_le _).trans (signers_le hG ha)) fun j _ => ?_)) fun _ _ =>
    Does.bind (.modify fun _ w => w) fun _ _ => Does.bind (T := fun _ => True) (.ret trivial) fun _ _ => tail _
  cases hz : b.spoke.lookup ((a.phase k).2, j)
  exacts [does_feeding h hG ha .., does_feeding h hG (hb.2.2 _ (pair_mem hz)) ..]
theorem does_truly {a a' : Proc G} (ha : a.t.Ok) (ha' : a'.t.Ok) (x : Input G V) (w) (k : w = .nothing ∨ Kn (a'.sown i) ∧ (x matches .first .. ∨ Kn (a.sown i))) :
    Does (D := D) u Kn (truly i a a' x w) (387 * m + (129 * (G.n * e) + 33666 * e)) fun _ => True := by
  unfold truly; split
  · exact Does.up (n := 385 * m + (3 * (G.n * e) + 320 * e) + (0 + 0)) (Does.bind (does_dealing h hG ha' (k.resolve_left nofun).1) fun _ _ =>
      Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
  · exact (does_sealing (x := (a', _)) h hG ha' (k.resolve_left nofun).1).up (by omega)
  · exact (does_stopping h hG ha ((k.resolve_left nofun).2.resolve_left nofun)).up (by omega)
  · exact (Does.map _ (does_tagged h ..)).up (by omega)
  · exact (does_speaking h hG ha' ..).up (by omega)
  · exact (does_summing h hG ha' ..).up (by omega)
  · exact (does_summing h hG ha' ..).up (by omega)
  · exact .ret trivial
end
end MoulinHelped.Sealed.OnBytes
