import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsWorld
/-! # The calls of one step of the books -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V}

/-- The cells that the books read themselves. -/
def Cell.Plain : Cell G → Prop
  | .base (.streams ..) | .base (.bindKey ..) | .base (.bindSeed ..) | .base (.dither ..) | .key .. | .bindKey .. | .streams .. | .seeds .. | .bindSeed ..
  | .dither .. => False
  | _ => True
/-- Bounds on weights: o for a call of H, m for another act and e for a cell or a value under a name. Kn holds of the seeds that may be named. -/
structure Fees (u : Call G → ℕ) (Kn : Sown G → Prop) (o m e : ℕ) : Prop where
  (ora : ∀ z, u (.inl (.move (.online (.ora z)), none)) ≤ o) (act : ∀ x y, ¬ Act.isOra x → u (.inl (x, y)) ≤ m)
  (cell : ∀ c, Cell.Plain c → u (.inr (.cell c)) ≤ e) (ask : ∀ x, u (.inr (.ask x)) ≤ e) (list : ∀ s t, Kn s → u (.inr (.list s.rid t)) ≤ e)
  (bindSeed : ∀ s c, Kn s → u (.inr (.bindSeed s c)) ≤ e) (bindKey : ∀ r p, u (.inr (.bindKey r p)) ≤ e) (showKey : ∀ r p, u (.inr (.showKey r p)) ≤ e)
  (runKey : ∀ r p, u (.inr (.runKey r p)) ≤ e) (seedsOf : ∀ i s v, u (.inr (.seedsOf i s v)) ≤ e) (dither : ∀ s y c, u (.inr (.dither s y c)) ≤ e)
  (showSeed : ∀ s c, u (.inr (.showSeed s c)) = 0) (addSeeds : ∀ s s' c, u (.inr (.addSeeds s s' c)) = 0)
  (setStreams : ∀ r a b y, u (.inr (.setStreams r a b y)) = 0) (setDither : ∀ s y c d, u (.inr (.setDither s y c d)) = 0) (fall : ∀ j, u (.inr (.fall j)) = 0)

/-! ## What the books save for later falls -/
abbrev Record (G : Setup) := (Label × Dig × Party G) × Formed G
/-- Each party among which z was sealed has fallen or has a record on this hash. -/
def Full (l : List (Record G)) (F : List (Party G)) (z : Record G) : Prop :=
  ∀ j ∈ among z.2 z.1.1 \ @Setup.corrupt (Bad.of F.toFinset) G, (l.lookup (z.1.1, z.1.2.1, j)).isSome
/-- The cost of a shut record at the fall of its party. -/
def retold (G : Setup) (o e : ℕ) : ℕ := 33792 * o + (4 * (G.n * e) + 258 * e)
/-- The cost of a record that opens at the fall of another party. -/
def ripened (G : Setup) (m e : ℕ) : ℕ := 4 * m + (G.n * e + 257 * e)
/-- A party falls once, and a record opens once. -/
def saved (o m e : ℕ) (F : List (Party G)) (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (sources : List (Party G × Source))
    (fresh : List (Dig × Party G × Party G)) (formed : List (Record G)) : ℕ :=
  (roots.map fun r => #(r.2.1.parties \ F.toFinset) * (128 * e)).sum + (sources.map fun x => if x.1 ∈ F then 0 else 2 * e).sum +
    (fresh.map fun z => (if z.2.1 ∈ F then 0 else e) + if z.2.2 ∈ F then 0 else e).sum +
    (formed.map fun z => if z.1.2.2 ∈ F then 0 else retold G o e).sum + (formed.map fun z => if Full formed F z then 0 else ripened G m e).sum
/-- Processes and records are fit, the parties of F have fallen, and c pays for later falls. -/
def Fit (Kn : Sown G → Prop) (o m e : ℕ) (F : List (Party G)) (c : ℕ) (b : Books D) : Prop :=
  (∀ i p, ∀ a ∈ (b.desk i).procs p, a.Fit ∧ (a.memory = {} ∨ Kn (a.sown i))) ∧ (∀ y ∈ b.formed, y.2.1.t.Ok ∧ Kn (y.2.1.sown y.1.2.2)) ∧
    (∀ r ∈ b.roots, r.2.1.Ok) ∧ b.vault.fallen = F ∧ saved o m e F b.roots b.vault.sources b.fresh b.formed ≤ c
variable {u : Call G → ℕ} {Kn : Sown G → Prop} {o m e n n' c c' : ℕ} {T : α → Prop} {T' : β → Prop} {F : List (Party G)} {P P' P'' : Books D → Prop}
theorem Fit.up {b : Books D} (h : Fit Kn o m e F c b) (l : c ≤ c') : Fit Kn o m e F c' b := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans l⟩
theorem sum_drop {l l' : List γ} {f g : γ → ℕ} {k} (s : l'.Sublist l) (h : ∀ z ∈ l, g z ≤ f z) (h' : ∀ z ∈ l', g z + k ≤ f z) :
    (l.map g).sum + l'.length * k ≤ (l.map f).sum := by
  induction s with
  | slnil => simp
  | cons a _ ih =>
    have := ih (fun z v => h z (.tail _ v)) h'; have := h a (.head _)
    simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih =>
    have := ih (fun z v => h z (.tail _ v)) fun z v => h' z (.tail _ v); have := h' a (.head _)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
theorem sum_cap {l : List γ} {f : γ → ℕ} {k n} (h : ∀ z, f z ≤ k) (l' : l.length ≤ n) : (l.map f).sum ≤ n * k := by
  refine le_trans ?_ (Nat.mul_le_mul_right k l')
  simpa using List.sum_le_card_nsmul (l.map f) k fun x v => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 v; exact h z
theorem saved_mark {roots sources fresh new} {formed : List (Record G)} (z) (l : new.length ≤ 128) :
    saved o m e F roots sources (new ++ fresh) (z :: formed) ≤ saved o m e F roots sources fresh formed + (retold G o e + ripened G m e + 256 * e) := by
  have a := sum_cap (f := fun z : Dig × Party G × Party G => (if z.2.1 ∈ F then 0 else e) + if z.2.2 ∈ F then 0 else e) (k := 2 * e)
    (fun _ => by split_ifs <;> omega) l
  have b := sum_drop (l := formed) (f := fun y => if Full formed F y then 0 else ripened G m e) (g := fun y => if Full (z :: formed) F y then 0 else ripened G m e)
    (k := 0) (List.nil_sublist _) (fun y _ => ?_) nofun
  · simp only [saved, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    split_ifs <;> omega
  split_ifs with v w w <;> try omega
  refine (v fun j x => ?_).elim
  obtain ⟨y₁, y₂⟩ := z
  rw [List.lookup_cons]; split
  exacts [rfl, w j x]

/-- A step on books that meet P pays at most n, leaves books that meet P' and gives a result that meets T. -/
structure Does (u : Call G → ℕ) (P : Books D → Prop) (p : Deed D α) (n : ℕ) (P' : Books D → Prop) (T : α → Prop) : Prop where
  out : ∀ b : Books D, P b → Pay u (p.run b) n fun r => P' r.2 ∧ T r.1
theorem Does.up {p : Deed D α} (h : Does u P p n P' T) (l : n ≤ n') : Does u P p n' P' T := ⟨fun b hb => (h.1 b hb).up l⟩
theorem Does.grow {p : Deed D α} (h : Does u P p n (Fit Kn o m e F c) T) (l : n ≤ n') (l' : c ≤ c') : Does u P p n' (Fit Kn o m e F c') T :=
  ⟨fun b hb => (h.1 b hb).mono l fun _ v => ⟨v.1.up l', v.2⟩⟩
theorem Does.ret {a : α} (h : T a) : Does u P (pure a) n P T := ⟨fun _ hb => ⟨hb, h⟩⟩
theorem Does.bind {p : Deed D α} {f : α → Deed D β} (h : Does u P p n P' T) (h' : ∀ a, T a → Does u P' (f a) n' P'' T') : Does u P (p >>= f) (n + n') P'' T' :=
  ⟨fun b hb => Pay.bind (h.1 b hb) fun r hr => (h' r.1 hr.2).1 r.2 hr.1⟩
theorem Does.map {p : Deed D α} (f : α → β) (h : Does u P p n P' T) : Does u P (f <$> p) n P' fun _ => True :=
  ⟨fun b hb => Pay.bind (m := 0) (h.1 b hb) fun _ hr => .ret ⟨hr.1, trivial⟩⟩
theorem Does.lift {p : Calls G α} (h : Pay u p n T) : Does u P (liftM p) n P T := ⟨fun _ hb => Pay.bind (m := 0) h fun _ v => .ret ⟨hb, v⟩⟩
theorem Does.get {f : Books D → Deed D β} (h : ∀ b, P b → Does u P (f b) n P' T') : Does u P (get >>= f) n P' T' := ⟨fun b hb => (h b hb).1 b hb⟩
theorem Does.set {b : Books D} (h : P' b) : Does u P (set b : Deed D PUnit) n P' fun _ => True := ⟨fun _ _ => ⟨h, trivial⟩⟩
theorem Does.change {f : Books D → Books D} (h : ∀ b, P b → P' (f b)) : Does u P (modify f : Deed D PUnit) n P' fun _ => True :=
  ⟨fun b hb => ⟨h b hb, trivial⟩⟩
theorem Does.modify {f : Books D → Books D} (h : ∀ b, P b → P (f b)) : Does u P (modify f : Deed D PUnit) n P fun _ => True := .change h
theorem Does.mapM (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Calls G β} (h : ∀ j ∈ l, Pay u (f j) n fun _ => True) :
    Does u P (l.mapM fun j => liftM (f j)) (k * n) P fun _ => True := by
  induction l generalizing k with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Does.up (n := n + (k * n + 0)) (Does.bind (.lift (h a (.head _))) fun y _ => Does.bind (ih (by simpa using hk) fun j v => h j (.tail _ v)) fun _ _ => .ret trivial)
      (by rw [Nat.succ_mul]; omega)
theorem Does.loop (l : List γ) {k} (hk : l.length ≤ k) {f : γ → β → Deed D (ForInStep β)} (h : ∀ j ∈ l, ∀ s, Does u P (f j s) n P fun _ => True) (s) :
    Does u P (forIn l s f) (k * n) P fun _ => True := by
  induction l generalizing k s with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.forIn_cons]
    refine Does.up (n := n + k * n) (Does.bind (h a (.head _) s) fun y _ => ?_) (by rw [Nat.succ_mul]; omega)
    cases y with
    | done => exact .ret trivial
    | yield y => exact ih (by simpa using hk) (fun j v => h j (.tail _ v)) y
/-- A step that pays at most n and saves nothing more. -/
abbrev Spares (_ : Fees u Kn o m e) (F : List (Party G)) (c : ℕ) (p : Deed D α) (n : ℕ) : Prop :=
  Does u (Fit Kn o m e F c) p n (Fit Kn o m e F c) fun _ => True
/-- A step that pays at most n and saves d more. -/
abbrev Adds (_ : Fees u Kn o m e) (F : List (Party G)) (c : ℕ) (p : Deed D α) (n d : ℕ) : Prop :=
  Does u (Fit Kn o m e F c) p n (Fit Kn o m e F (c + d)) fun _ => True
theorem honest_le [Bad] (s : Finset (Party G)) : (honest s).length ≤ #s := by rw [honest, length_sort]; exact card_le_card sdiff_subset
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
variable (h : Fees u Kn o m e) {b : Books D} {i j : Party G}
include h
theorem pay_cell (c : Cell G) (p : c.Plain) : Pay u (cell c) e fun _ => True := .ask (Sum.inr _) id (h.cell c p) fun _ => trivial
omit h in
theorem pay_aid (x : Aid G) (p : u (.inr x) = 0) : Pay u (aid x) n fun _ => True := .ask (Sum.inr x) id (p ▸ Nat.zero_le _) fun _ => trivial
omit h in
theorem pay_name (x : Aid G) (p : u (.inr x) ≤ n) : Pay u (aid x) n fun _ => True := .ask (Sum.inr x) id p fun _ => trivial
theorem pay_move (x : Move G) (p : ¬ x.isOra) : Pay u (move x) m fun _ => True := .ask (Sum.inl (Act.move x, none)) id (h.act (.move x) _ p) fun _ => trivial
theorem pay_with (x : Move G) (p : ¬ x.isOra) (y) : Pay u (move x y) m fun _ => True := .ask (Sum.inl (Act.move x, y)) id (h.act (.move x) _ p) fun _ => trivial
theorem pay_late : Pay u (lateRuns (G := G)) m fun _ => True := .map _ (pay_move h (.online .look) nofun)
theorem pay_mark (l v) : Pay u (b.mark l i j v) e fun _ => True := pay_cell h _ trivial
theorem pay_echo (v y) : Pay u (b.echo i j v y) e fun _ => True := pay_cell h _ trivial
theorem pay_sum (l v) {s : Finset (Party G)} {k} (hs : #s ≤ k) : Pay u (b.sum l v s i) (k * e) fun _ => True :=
  .map _ ((Pay.mapM' _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..).mono le_rfl fun _ _ => trivial)
theorem pay_pad (l v) {s : Finset (Party G)} (hs : #s ≤ 128) : Pay u (b.pad l v s i) (128 * e + e) fun _ => True :=
  Pay.bind (pay_sum h l v hs) fun y _ => by cases b.pads.lookup (l, y, v, i); exacts [pay_cell h _ trivial, .ret trivial]
theorem does_tagged (v s y) : Spares (D := D) h F c (tagged i v s y) (G.n * e) := by
  refine Does.get fun b hb => ?_
  split
  · exact Does.bind (n' := 0) (.lift (.each fun _ => pay_echo h ..)) fun _ _ => Does.bind (n := 0) (n' := 0) (.set (by exact hb)) fun _ _ => .ret trivial
  · exact Does.up (n := 0 + (0 + 0)) (Does.bind (T := fun _ => True) (.ret trivial) fun _ _ => Does.bind (.set (by exact hb)) fun _ _ => .ret trivial) (by omega)
variable [Bad]
theorem pay_runKey (rid) : Pay u (b.runKey i j rid) e fun _ => True := by
  unfold Books.runKey; split_ifs
  exacts [pay_name _ (h.runKey ..), pay_name _ (h.showKey ..), .ret trivial]
variable (hG : G.Fit)
include hG
theorem does_dealing {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) :
    Adds (D := D) h F c (dealing i a) (385 * m + (3 * (G.n * e) + 321 * e)) (16384 * e) := by
  have tail (c) (b : Books D) : Spares (D := D) h F c (do
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do aid (.ask (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) (320 * e) := by
    refine Does.up (n := 64 * e + (128 * (e + e) + 0)) (Does.get fun _ _ => Does.bind (.mapM _ (places_le ..) fun c _ => pay_name _ (h.bindSeed _ c k)) fun _ _ =>
      Does.bind (.mapM _ (partners_le hG ha i) fun j _ => ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs with v
    exacts [Pay.bind (pay_runKey h _) fun _ _ => pay_name _ (h.ask _), pay_name _ ((h.bindKey ..).trans (Nat.le_add_right ..))]
  have mid (c) : Spares (D := D) h F c (do
      let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
      match b.dealt.lookup (a.rid, i), root i with
      | none, .inl no => do
        let named ← (each G.n fun j => if j ∈ G.corrupt then do
          let k ← b.runKey i j a.rid; pure (some (← aid (.ask (.streams k i j)), ← aid (.ask (.streams k j i)))) else pure none : Calls G _)
        let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
        modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders ∧ t.attempts ≠ 0, none, false, none⟩) :: b.base }
      | _, _ => pure ()
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do aid (.ask (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) (m + (3 * (G.n * e) + 320 * e)) := by
    refine Does.get fun b hb => ?_
    dsimp only; split
    swap; · exact (tail c b).up (by omega)
    refine Does.up (n := G.n * (e + (e + (e + 0))) + (m + (0 + 320 * e))) (Does.bind (.lift (.each fun j => ?_)) fun _ _ =>
      Does.bind (.lift (pay_with h _ (by nofun) _)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => tail c b) (by ring_nf; omega)
    split_ifs with v
    exacts [Pay.bind (pay_runKey h _) fun _ _ => Pay.bind (pay_name _ (h.ask _)) fun _ _ => Pay.bind (pay_name _ (h.ask _)) fun _ _ => .ret trivial, .ret trivial]
  refine Does.get fun b hb => ?_
  split
  swap; · exact (mid c).grow (by omega) (by omega)
  refine Does.up (n := e + (128 * (m + (m + (m + 0))) + (0 + (m + (3 * (G.n * e) + 320 * e))))) (Does.bind (.lift (pay_name _ (h.list _ _ k))) fun _ _ =>
    Does.bind (.mapM _ ((honest_le _).trans (parties_le hG ha)) fun j _ =>
    Pay.bind (pay_move h .look nofun) fun _ _ => Pay.bind (pay_move h (.start j _) nofun) fun _ _ => Pay.bind (pay_move h .look nofun) fun _ _ => .ret trivial) fun _ _ =>
    Does.bind (.change fun b v => ⟨v.1, v.2.1, List.forall_mem_cons.2 ⟨ha, v.2.2.1⟩, v.2.2.2.1, ?_⟩) fun _ _ => mid _) (by omega)
  have := v.2.2.2.2; have := Nat.mul_le_mul_right (128 * e) ((card_le_card (sdiff_subset (t := F.toFinset))).trans (parties_le hG ha))
  simp only [saved, List.map_cons, List.sum_cons] at *; omega
omit hG in
theorem does_marking (l v) {s : Finset (Party G)} (hs : #s ≤ 128) (last) {x : Formed G} (hx : x.1.t.Ok) (k : Kn (x.1.sown i)) :
    Adds (D := D) h F c (marking i l v s last x) (384 * e) (retold G o e + ripened G m e + 256 * e) := by
  have tail (c) (give : List Mark) : Spares (D := D) h F c (do
      let b ← get
      let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v j i (← b.mark l j i v))) : Calls G _) else pure []
      pure (give, hashes)) (256 * e) := by
    refine Does.get fun b _ => ?_
    split
    swap; · exact .ret trivial
    refine Does.up (n := 128 * (e + e) + 0) (Does.bind (.mapM _ ((others_card ..).trans hs) fun j _ => ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [(pay_cell h (.markHash v j i) trivial).up (by omega), Pay.bind (pay_mark h ..) fun _ _ => pay_cell h _ trivial]
  refine Does.get fun b hb => Does.up (n := 128 * e + (0 + 256 * e)) (Does.bind (.mapM _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..) fun give _ => ?_) (by omega)
  dsimp only; split
  · exact Does.bind (.set ⟨hb.1, List.forall_mem_cons.2 ⟨⟨hx, k⟩, hb.2.1⟩, hb.2.2.1, hb.2.2.2.1, (saved_mark _ ((List.length_map _).trans_le
      ((List.length_filter_le ..).trans ((others_card ..).trans hs)))).trans (Nat.add_le_add_right hb.2.2.2.2 _)⟩) fun _ _ => tail _ give
  · exact (tail c give).grow (by omega) (by omega)
omit hG [Bad] in
theorem does_opening (l v) {s : Finset (Party G)} (hs : #s ≤ 128) (y) : Spares (D := D) h F c (opening l v s j y) (128 * e + (e + 0)) :=
  Does.get fun _ hb => Does.bind (.lift (pay_sum h l v hs)) fun _ _ => Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .set (by exact hb)
omit hG [Bad] in
theorem does_message {x : Formed G} (k : Kn (x.1.sown j)) : Spares (D := D) h F c (message j x) (3 * m + 64 * e) := by
  refine Does.get fun b hb => ?_
  dsimp only; split
  · refine Does.up (n := 64 * e + 0) (Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [.map _ (.each fun _ => .map _ (pay_name _ (h.dither ..))), .ret trivial]
  · split
    · exact (Does.map _ (.lift (pay_move h _ (by nofun)))).up (by omega)
    · exact Does.up (n := e + (m + (m + (m + 0)) + (0 + 0))) (Does.bind (.lift (pay_name _ (h.bindSeed _ _ k))) fun _ _ => Does.bind (T := fun _ => True) (.lift
        (Pay.bind (pay_late h) fun _ _ => Pay.bind (pay_with h _ (by nofun) _) fun _ _ => Pay.bind (pay_late h) fun _ _ => .ret trivial)) fun _ _ =>
        Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
  · exact .ret trivial
omit hG [Bad] in
theorem does_plain {x : Formed G} (k : Kn (x.1.sown j)) : Spares (D := D) h F c (plain j x) (3 * m + 64 * e + G.n * e) := by
  refine Does.up (n := 3 * m + 64 * e + (G.n * e + (64 * 0 + 0))) (Does.bind (does_message h k) fun y _ => Does.bind (does_tagged h ..) fun _ _ =>
    Does.bind (.lift (.each fun c => ?_)) fun _ _ => .ret trivial) (by omega)
  split
  exacts [Pay.bind (n := 0) (m := 0) (pay_aid _ (h.setDither ..)) fun _ _ => pay_aid _ (h.showSeed ..), pay_aid _ (h.showSeed ..), .ret trivial]
theorem does_sealing {x : Formed G} (hx : x.1.t.Ok) (k : Kn (x.1.sown i)) :
    Adds (D := D) h F c (sealing i x) (387 * m + (129 * (G.n * e) + 25281 * e)) (retold G o e + ripened G m e + 256 * e) := by
  have hs := taggers_le hG hx x.1.depth
  refine Does.get fun _ _ => Does.up (n := 384 * e + (128 * (3 * m + 64 * e + G.n * e + (128 * e + (e + 0) + 0)) + (3 * m + 64 * e + G.n * e + (128 * e + e + 0))))
    (Does.bind (does_marking h _ _ hs _ hx k) fun y _ => ?_) (by omega)
  dsimp only; split
  swap; · exact Does.get fun _ _ => .ret trivial
  refine Does.get fun b hb => ?_
  have tail (c) (body : Bytes) : Spares (D := D) h F c (do
      modify fun b => { b with sent := ((x.1.th, i), body) :: b.sent }
      pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (x.1.th, i)).getD []))) 0 :=
    Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => Does.get fun _ _ => .ret trivial
  split
  · rename_i whole
    refine Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j v _ => ?_) _) fun _ _ =>
      Does.bind (does_plain h k) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs)) fun _ _ => tail ..
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (whole j ((mem_sort _).1 (List.mem_of_mem_erase v)))
    rw [hz]
    exact Does.bind (does_plain h (hb.2.1 _ (pair_mem hz)).2) fun _ _ => Does.bind (does_opening h _ _ hs _) fun _ _ => .ret trivial
  · exact Does.up (n := e + 0) (Does.bind (.map _ (.lift (pay_cell h _ trivial))) fun _ _ => tail ..) (by omega)
theorem does_shownBy {a : Proc G} (ha : a.t.Ok) : Spares (D := D) h F c (shownBy j a) (128 * e) := by
  refine Does.get fun b _ => Does.up (n := 64 * 0 + (128 * e + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => ?_) fun _ _ =>
    Does.bind (.mapM _ (partners_le hG ha j) fun _ _ => pay_runKey h _) fun _ _ => .ret trivial) (by omega)
  split_ifs
  exacts [pay_aid _ (h.showSeed ..), .ret trivial]
omit hG in
theorem does_ending (rid) : Spares (D := D) h F c (ending rid j) m := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.bind (n' := 0) (.lift (pay_move h (.abort _) nofun)) fun y _ => ?_
  beta_reduce; split
  swap; · exact .ret trivial
  refine Does.up (n := G.n * 0 + (64 * 0 + 0)) (Does.bind (.lift (.each fun _ => ?_))
    fun _ _ => Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .modify fun _ v => v) (by omega)
  · split_ifs
    exacts [.ret trivial, Pay.bind (n := 0) (m := 0) (pay_aid _ (h.setStreams ..)) fun _ _ => pay_aid _ (h.setStreams ..)]
  cases Option.filter _ _
  exacts [.ret trivial, .each fun _ => pay_aid _ (h.setDither ..)]
theorem does_stopping {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) :
    Adds (D := D) h F c (stopping i a) (128 * m + 33537 * e) (retold G o e + ripened G m e + 256 * e) := by
  have hs := parties_le hG ha
  refine Does.get fun _ _ => Does.up (n := 384 * e + (128 * (m + 0) + (128 * (128 * e + (128 * e + (e + 0) + 0)) + (128 * e + (128 * e + e + 0)))))
    (Does.bind (does_marking (x := (a, 0, [])) h _ _ hs _ ha k) fun y _ => Does.get fun b hb => ?_) (by omega)
  have tail : Spares (D := D) h F (c + (retold G o e + ripened G m e + 256 * e)) (do
      let m ← shownBy i a
      pure (Word.sealed (G := G) (y.1, y.2, under (← (← get).pad .failed a.rid a.t.parties i) (List.replicate 48 0 ++ m)))) (128 * e + (128 * e + e + 0)) :=
    Does.bind (does_shownBy h hG ha) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs)) fun _ _ => .ret trivial
  split
  · split
    swap; · exact tail.up (by omega)
    refine Does.bind (Does.loop _ ((honest_le _).trans hs) (fun j _ _ => Does.bind (does_ending h _) fun _ _ => .ret trivial) _) fun _ _ =>
      Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j v _ => ?_) _) fun _ _ => tail
    refine Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_opening h _ _ hs _) fun _ _ => .ret trivial
    cases hz : b.formed.lookup (.failed, a.rid, j)
    exacts [does_shownBy h hG ha, does_shownBy h hG (hb.2.1 _ (pair_mem hz)).1]
  · exact Does.up (n := 64 * 0 + (e + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => pay_aid _ (h.addSeeds ..)) fun _ _ =>
      Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .ret trivial) (by omega)
theorem does_beginning {a : Proc G} (ha : a.t.Ok) (v r) : Spares (D := D) h F c (beginning a v r) (128 * (3 * m)) := by
  refine Does.bind (n' := 0) (Does.loop _ ((honest_le _).trans ((card_le_card (signers_in _)).trans (parties_le hG ha))) (fun j _ _ => Does.get fun b _ => ?_) _)
    fun _ _ => .ret trivial
  split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  rename_i d _
  have tail : Spares (D := D) h F c (do
      let n ← (do let n ← lateRuns; let _ ← move (.online (.sign d r.1 r.2)); pure n : Calls G _)
      modify fun b => { b with phases := ((v, j), n) :: b.phases }
      pure (ForInStep.yield PUnit.unit)) (m + (m + 0) + (0 + 0)) :=
    Does.bind (T := fun _ => True) (.lift (Pay.bind (pay_late h) fun _ _ => Pay.bind (pay_move h _ (by nofun)) fun _ _ => .ret trivial)) fun _ _ =>
      Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial
  split
  · exact Does.up (n := m + (0 + (m + (m + 0) + (0 + 0)))) (Does.bind (.lift (pay_move h _ (by nofun))) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => tail) (by omega)
  · exact tail.up (by omega)
theorem does_speaking {a : Proc G} (ha : a.t.Ok) (k x) : Spares (D := D) h F c (speaking i a k x) (385 * m + G.n * e) := by
  unfold speaking; split
  swap; · exact .ret trivial
  rename_i run _
  have tail : Spares (D := D) h F c (do
      let b ← get
      let y ← (b.said.lookup ((a.phase k).2, i)).elim (bodyOf <$> (move (.online (.next ((b.phases.lookup ((a.phase k).1, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
      pure (Word.clear y (← tagged i (a.phase k).2 (faceAt run) y))) (m + (G.n * e + 0)) := by
    refine Does.get fun b _ => Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_tagged h ..) fun _ _ => .ret trivial
    cases b.said.lookup ((a.phase k).2, i)
    exacts [.map _ (.lift (pay_move h _ (by nofun))), .ret trivial]
  refine Does.get fun b _ => ?_
  split
  exacts [(Does.bind (does_beginning h hG ha ..) fun _ _ => tail).up (by omega), tail.up (by omega)]
theorem does_truly {a a' : Proc G} (ha : a.t.Ok) (ha' : a'.t.Ok) (x : Input G V) (w) (k : w = .nothing ∨ Kn (a'.sown i) ∧ (x matches .first .. ∨ Kn (a.sown i))) :
    Adds (D := D) h F c (truly i a a' x w) (387 * m + (129 * (G.n * e) + 33537 * e)) (retold G o e + ripened G m e + 16384 * e) := by
  unfold truly; split
  · exact Does.grow (n := 385 * m + (3 * (G.n * e) + 321 * e) + (0 + 0)) (Does.bind (does_dealing h hG ha' (k.resolve_left nofun).1) fun _ _ =>
      Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega) (by omega)
  · exact Does.get fun _ _ => (does_sealing (x := (a', _)) h hG ha' (k.resolve_left nofun).1).grow (by omega) (by omega)
  · exact (does_stopping h hG ha ((k.resolve_left nofun).2.resolve_left nofun)).grow (by omega) (by omega)
  · exact (Does.map _ (does_tagged h ..)).grow (by omega) (by omega)
  · exact (does_speaking h hG ha' ..).grow (by omega) (by omega)
  · exact Does.grow (n := 0) (.ret trivial) (by omega) (by omega)
end
end MoulinMajority.Adaptive.Sealed.OnBytes
