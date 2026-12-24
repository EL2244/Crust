import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsWorld
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsLeaf
/-! # The calls of one step of the books, with key runs -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β γ : Type} {W : Gear G}

/-- Bounds on weights: o for a call of H, m for another step and e for a cell or a value under a name. Kn holds of the seeds that may be named. -/
structure Fees (u : Deed G → ℕ) (Kn : Sown G → Prop) (o m e : ℕ) : Prop where
  (ora : ∀ z, u (.inl (.ora z)) ≤ o) (step : ∀ x : Step G, ¬ x matches .ora _ → u (.inl x) ≤ m) (answers : ∀ y : Aid G, y.Answers → u (.inr (.inl y)) ≤ e)
  (extra : ∀ c, u (.inr (.inr c)) ≤ e) (list : ∀ s t, Kn s → u (.inr (.inl (.list s.rid t))) ≤ e) (bindSeed : ∀ s c, Kn s → u (.inr (.inl (.bindSeed s c))) ≤ e)
  (bindKey : ∀ r p, u (.inr (.inl (.bindKey r p))) ≤ e) (showKey : ∀ r p, u (.inr (.inl (.showKey r p))) ≤ e) (dither : ∀ s y c, u (.inr (.inl (.dither s y c))) ≤ e)
  (showSeed : ∀ s c, u (.inr (.inl (.showSeed s c))) = 0) (addSeeds : ∀ s s' c, u (.inr (.inl (.addSeeds s s' c))) = 0)
  (setStreams : ∀ r a b y, u (.inr (.inl (.setStreams r a b y))) = 0) (setDither : ∀ s y c d, u (.inr (.inl (.setDither s y c d))) = 0) (fall : ∀ j, u (.inr (.inl (.fall j))) = 0)

/-! ## What the books save for later falls -/
abbrev Entry (G : Setup) := (Label × Dig × Party G) × Formed G
/-- Books that hold the records l and nothing else. -/
def blank (W : Gear G) (l : List (Entry G) := []) : Books W := { log := ⟨([], ()), []⟩, chest := { vault := { keys := 0 }, ring := { seeds := 0 } }, formed := l }
/-- The key of the record z is out, when the parties of F have fallen. -/
def Full (W : Gear G) (l : List (Entry G)) (F : List (Party G)) (z : Entry G) : Prop := @Books.Free G W (blank W l) (Bad.of F.toFinset) z
theorem Full.mono {l l' : List (Entry G)} {F F' : List (Party G)} {z} (h : Full W l F z) (u : ∀ k x, l.lookup k = some x → l'.lookup k = some x) (v : F ⊆ F') : Full W l' F' z := by
  have sub {s : Finset (Party G)} {j} (m : j ∈ s \ @Setup.corrupt (Bad.of F'.toFinset) G) : j ∈ s \ @Setup.corrupt (Bad.of F.toFinset) G := by
    rw [corrupt_is] at m ⊢
    exact sdiff_subset_sdiff subset_rfl (fun i w => List.mem_toFinset.2 (v (List.mem_toFinset.1 w))) m
  have out {a b s i κ} (w : @Books.Out G W (blank W l) (Bad.of F.toFinset) a b s i κ) : @Books.Out G W (blank W l') (Bad.of F'.toFinset) a b s i κ :=
    fun j m => let ⟨x, e, r⟩ := w j (sub m); ⟨x, u _ _ e, r⟩
  obtain ⟨⟨_ | _, _⟩, _⟩ := z
  exacts [out h, fun j m => let ⟨x, e, r⟩ := h j (sub m); ⟨x, u _ _ e, out r⟩]
/-- The cost of a shut record at the fall of its party. -/
def retold (G : Setup) (o e : ℕ) : ℕ := 33792 * o + (17 * (G.n * e) + 1154 * e)
/-- The cost of a record that opens at the fall of another party. -/
def ripened (G : Setup) (m e : ℕ) : ℕ := 3 * m + (3 * (G.n * e) + 1153 * e)
/-- A draw, a name and a call for wide integers show once. -/
def kept (e : ℕ) (F : List (Party G)) (s : Chest G) : ℕ :=
  (s.vault.sources.map fun x => if x.1 ∈ F then 0 else 2 * e).sum + (s.named.map fun z => if Opened F (pairOf z.i z.j) then 0 else 2 * e).sum +
    (s.truth.map fun z => if Opened F z.1.2 then 0 else 9 * e).sum + (s.offs.map fun z => if Opened F z.2.1 then 0 else 9 * e).sum +
    (s.asked.map fun x => if x.1 ∈ F then 0 else 3 * e).sum
/-- A party falls once, and a record opens once. -/
def saved (W : Gear G) (o m e : ℕ) (F : List (Party G)) (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (fresh : List (Dig × Party G × Party G)) (formed : List (Entry G)) : ℕ :=
  (roots.map fun r => #(r.2.1.parties \ F.toFinset) * (128 * e)).sum + (fresh.map fun z => (if z.2.1 ∈ F then 0 else 3 * e) + if z.2.2 ∈ F then 0 else 3 * e).sum +
    (formed.map fun z => if z.1.2.2 ∈ F then 0 else retold G o e).sum + (formed.map fun z => if Full W formed F z then 0 else ripened G m e).sum
/-- Processes and records are fit, the parties of F have fallen, and c pays for later falls. -/
def Solvent (Kn : Sown G → Prop) (o m e : ℕ) (F : List (Party G)) (c : ℕ) (b : Books W) : Prop :=
  (∀ i, (b.desk i).Fit (anyName G) i ∧ ∀ p, ∀ a ∈ (b.desk i).procs p, a.proc.memory = {} ∨ Kn (a.proc.sown i)) ∧
  (∀ y ∈ b.formed, y.2.seat.proc.t.Ok ∧ Kn (y.2.seat.proc.sown y.1.2.2)) ∧ (∀ r ∈ b.roots, r.2.1.Ok) ∧ b.chest.vault.fallen = F ∧
  kept e F b.chest + saved W o m e F b.roots b.fresh b.formed ≤ c
variable {u : Deed G → ℕ} {Kn : Sown G → Prop} {o m e n n' c c' : ℕ} {T : α → Prop} {T' : β → Prop} {F : List (Party G)} {P P' P'' : Books W → Prop}
theorem Solvent.up {b : Books W} (h : Solvent Kn o m e F c b) (l : c ≤ c') : Solvent Kn o m e F c' b := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans l⟩
theorem saved_mark {roots fresh new} {formed : List (Entry G)} (z) (l : new.length ≤ 256) (first : ¬ (formed.lookup z.1).isSome) :
    saved W o m e F roots (new ++ fresh) (z :: formed) ≤ saved W o m e F roots fresh formed + (retold G o e + ripened G m e + 1536 * e) := by
  have a := sum_cap (f := fun z : Dig × Party G × Party G => (if z.2.1 ∈ F then 0 else 3 * e) + if z.2.2 ∈ F then 0 else 3 * e) (k := 6 * e)
    (fun _ => by split_ifs <;> omega) l
  have b := sum_drop (l := formed) (f := fun y => if Full W formed F y then 0 else ripened G m e) (g := fun y => if Full W (z :: formed) F y then 0 else ripened G m e)
    (k := 0) (List.nil_sublist _) (fun y _ => ?_) nofun
  · simp only [saved, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    split_ifs <;> omega
  split_ifs with v w w <;> try omega
  refine (v (w.mono (fun k x q => ?_) fun _ => id)).elim
  obtain ⟨y₁, y₂⟩ := z
  rw [List.lookup_cons]; split
  · rename_i r; cases eq_of_beq r; exact (first (q ▸ rfl)).elim
  · exact q

/-- A step on books that meet P pays at most n, leaves books that meet P' and gives a result that meets T. -/
structure Does (u : Deed G → ℕ) (P : Books W → Prop) (p : Work W α) (n : ℕ) (P' : Books W → Prop) (T : α → Prop) : Prop where
  out : ∀ b : Books W, P b → Pay u (p.run b) n fun r => P' r.2 ∧ T r.1
theorem Does.up {p : Work W α} (h : Does u P p n P' T) (l : n ≤ n') : Does u P p n' P' T := ⟨fun b hb => (h.1 b hb).up l⟩
theorem Does.grow {p : Work W α} (h : Does u P p n (Solvent Kn o m e F c) T) (l : n ≤ n') (l' : c ≤ c') : Does u P p n' (Solvent Kn o m e F c') T :=
  ⟨fun b hb => (h.1 b hb).mono l fun _ v => ⟨v.1.up l', v.2⟩⟩
theorem Does.ret {a : α} (h : T a) : Does u P (pure a) n P T := ⟨fun _ hb => ⟨hb, h⟩⟩
theorem Does.bind {p : Work W α} {f : α → Work W β} (h : Does u P p n P' T) (h' : ∀ a, T a → Does u P' (f a) n' P'' T') : Does u P (p >>= f) (n + n') P'' T' :=
  ⟨fun b hb => Pay.bind (h.1 b hb) fun r hr => (h' r.1 hr.2).1 r.2 hr.1⟩
theorem Does.map {p : Work W α} (f : α → β) (h : Does u P p n P' T) : Does u P (f <$> p) n P' fun _ => True :=
  ⟨fun b hb => Pay.bind (m := 0) (h.1 b hb) fun _ hr => .ret ⟨hr.1, trivial⟩⟩
theorem Does.lift {p : Deeds G α} (h : Pay u p n T) : Does u P (liftM p) n P T := ⟨fun _ hb => Pay.bind (m := 0) h fun _ v => .ret ⟨hb, v⟩⟩
theorem Does.get {f : Books W → Work W β} (h : ∀ b, P b → Does u P (f b) n P' T') : Does u P (get >>= f) n P' T' := ⟨fun b hb => (h b hb).1 b hb⟩
theorem Does.set {b : Books W} (h : P' b) : Does u P (set b : Work W PUnit) n P' fun _ => True := ⟨fun _ _ => ⟨h, trivial⟩⟩
theorem Does.modify {f : Books W → Books W} (h : ∀ b, P b → P (f b)) : Does u P (modify f : Work W PUnit) n P fun _ => True :=
  ⟨fun b hb => ⟨h b hb, trivial⟩⟩
theorem Does.ite {c : Prop} [Decidable c] {p q : Work W α} (h₁ : c → Does u P p n P' T) (h₂ : ¬ c → Does u P q n P' T) : Does u P (if c then p else q) n P' T := by
  split_ifs with v; exacts [h₁ v, h₂ v]
theorem Does.mapM (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Deeds G β} (h : ∀ j ∈ l, Pay u (f j) n fun _ => True) :
    Does u P (l.mapM fun j => liftM (f j)) (k * n) P fun _ => True := by
  induction l generalizing k with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Does.up (n := n + (k * n + 0)) (Does.bind (.lift (h a (.head _))) fun y _ => Does.bind (ih (by simpa using hk) fun j v => h j (.tail _ v)) fun _ _ => .ret trivial)
      (by rw [Nat.succ_mul]; omega)
theorem Does.loop (l : List γ) {k} (hk : l.length ≤ k) {f : γ → β → Work W (ForInStep β)} (h : ∀ j ∈ l, ∀ s, Does u P (f j s) n P fun _ => True) (s) :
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
abbrev Spares (_ : Fees u Kn o m e) (F : List (Party G)) (c : ℕ) (p : Work W α) (n : ℕ) : Prop :=
  Does u (Solvent Kn o m e F c) p n (Solvent Kn o m e F c) fun _ => True
/-- A step that pays at most n and saves d more. -/
abbrev Adds (_ : Fees u Kn o m e) (F : List (Party G)) (c : ℕ) (p : Work W α) (n d : ℕ) : Prop :=
  Does u (Solvent Kn o m e F c) p n (Solvent Kn o m e F (c + d)) fun _ => True
theorem shelved_leaf (P : (γ : Type) → Deeds G γ → Prop) (h : ∀ y : Aid G, y.Answers → P _ (aid y)) (c : Cell G) (l : Leaf c) : P _ (shelved c) := by
  cases c with
  | key => exact h (.runKey ..) trivial
  | seeds => exact h (.seedsOf ..) trivial
  | drawn => exact h (.cell (.drawn ..)) trivial
  | nonce => exact h (.cell (.nonce ..)) trivial
  | secret => exact h (.cell (.secret ..)) trivial
  | beside => exact h (.cell (.beside ..)) trivial
  | _ => exact l.elim
/-- The books answer a call by a value or by one call. -/
theorem ask_leaf (b : Books W) (P : (γ : Type) → Deeds G γ → Prop) (h : ∀ y : Aid G, y.Answers → P _ (aid y)) (h' : ∀ c, Even c → P _ (extra c)) (ret : ∀ γ a, P γ (pure a)) (x) :
    P _ (b.ask x) := by
  refine chest_leaf b.chest P (shelved_leaf P h) h' ret true x ?_
  split
  · cases Option.bind _ _
    exacts [h (.cell (.base (.cover ..))) trivial, ret _ _]
  · split
    exacts [by split; exacts [h (.cell (.markHash ..)) trivial, h (.cell (.base (.markHash ..))) trivial], h (.cell (.base (.markHash ..))) trivial]
  · exact h (.ask _) trivial

section
variable (h : Fees u Kn o m e) {b : Books W} {i j : Party G} {κ : Ring G}
include h
omit h in
theorem pay_aid (x : Aid G) (p : u (.inr (.inl x)) = 0) : Pay u (aid x) n fun _ => True := .ask (Sum.inr (Sum.inl x)) id (p ▸ Nat.zero_le _) fun _ => trivial
omit h in
theorem pay_named (x : Aid G) (p : u (.inr (.inl x)) ≤ n) : Pay u (aid x) n fun _ => True := .ask (Sum.inr (Sum.inl x)) id p fun _ => trivial
theorem pay_cell (c : Cell G) (p : c.Plain) : Pay u (cell c) e fun _ => True := pay_named _ (h.answers (.cell c) p)
theorem pay_extra (c : Extra G) : Pay u (extra c) e fun _ => True := .ask (Sum.inr (Sum.inr c)) id (h.extra c) fun _ => trivial
theorem pay_deed (x : Step G) (p : ¬ x matches .ora _) : Pay u (deed x) m fun _ => True := .ask (Sum.inl x) id (h.step x p) fun _ => trivial
theorem pay_next (c r x) : Pay u (deed (.next c r x)) m fun _ => True := pay_deed h _ nofun
theorem pay_reply (c r x y) : Pay u (deed (.reply c r x y)) m fun _ => True := pay_deed h _ nofun
theorem pay_ask (x) : Pay u (b.ask x) e fun _ => True :=
  ask_leaf b (fun _ p => Pay u p e fun _ => True) (fun y a => pay_named y (h.answers y a)) (fun c _ => pay_extra h c) (fun _ _ => .ret trivial) x
theorem pay_value (z : Named G) : Pay u (Chest.value extra z) (2 * e) fun _ => True :=
  have one := read_leaf (m := Deeds G) (fun _ p => Pay u p e fun _ => True) fun c _ => pay_extra h c
  Pay.up (n := e + (e + 0)) ((one _).bind fun _ _ => (one _).bind fun _ _ => .ret trivial) (by omega)
theorem pay_under (x R y) : Pay u (b.under i j x R y) (3 * e) fun _ => True := by
  have own := (own_leaf (m := Deeds G) b.chest (fun _ p => Pay u p e fun _ => True) (shelved_leaf (fun _ p => Pay u p e fun _ => True) fun y a => pay_named y (h.answers y a))
    (fun c _ => pay_extra h c) true x R y).up (show e ≤ 3 * e by omega)
  unfold Books.under Chest.under; split
  exacts [pay_ite (fun _ => own) fun _ => Pay.up (n := 2 * e + e) ((pay_value h _).bind fun _ _ =>
    locked_leaf (a := b.ask) (fun _ p => Pay u p e fun _ => True) (fun _ _ => pay_ask h _) ..) (by omega), own]
theorem pay_padded (s : Chest G) (x R rid y) : Pay u (s.padded W extra i j x R rid y) (3 * e) fun _ => True := by
  have late (o rid y n) := (late_leaf (m := Deeds G) s (fun _ p => Pay u p e fun _ => True) (fun c _ => pay_extra h c) (fun _ _ => .ret trivial) o rid y n).up (show e ≤ 3 * e by omega)
  unfold Chest.padded; dsimp only; split
  exacts [pay_ite (fun _ => late ..) fun _ => Pay.up (n := 2 * e + e) ((pay_value h _).bind fun _ _ =>
    more_leaf (m := Deeds G) s (fun _ p => Pay u p e fun _ => True) (fun c _ => pay_extra h c) (fun _ _ => .ret trivial) (.pad ..)) (by omega), late ..]
theorem pay_flow (x R rid y) : Pay u (b.flow i j x R rid y) (7 * e) fun _ => True :=
  Pay.up (n := 3 * e + (e + (3 * e + 0))) ((pay_under h _ _ (.run ..)).bind fun _ _ => (pay_ask h (.streams ..)).bind fun _ _ => (pay_padded h ..).bind fun _ _ => .ret trivial) (by omega)
theorem pay_mark (l out v) : Pay u (b.mark i κ l j out v) (3 * e) fun _ => True := pay_under h _ _ (.mark ..)
theorem pay_echo (out v y) : Pay u (b.echo i κ j out v y) (3 * e) fun _ => True := pay_under h _ _ (.echo ..)
theorem pay_sum (l v) {s : Finset (Party G)} {k} (hs : #s ≤ k) : Pay u (b.sum i κ l v s) (k * (3 * e)) fun _ => True :=
  .map _ ((Pay.mapM' _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..).mono le_rfl fun _ _ => trivial)
theorem pay_pad (l v) {s : Finset (Party G)} (hs : #s ≤ 256) : Pay u (b.pad l v s i κ) (769 * e) fun _ => True :=
  (Pay.bind (m := e) (pay_sum h l v hs) fun y _ => by cases b.pads.lookup (l, y, v, i); exacts [pay_cell h _ trivial, .ret trivial]).up (by omega)
theorem does_tagged (v s y) : Spares (W := W) h F c (tagged i κ v s y) (3 * (G.n * e)) := by
  refine Does.get fun b hb => ?_
  split
  · exact Does.up (n := G.n * (3 * e) + (0 + 0)) (Does.bind (.lift (.each fun _ => pay_echo h ..)) fun _ _ => Does.bind (.set (by exact hb)) fun _ _ => .ret trivial)
      (by ring_nf; omega)
  · exact Does.up (n := 0 + (0 + 0)) (Does.bind (T := fun _ => True) (.ret trivial) fun _ _ => Does.bind (.set (by exact hb)) fun _ _ => .ret trivial) (by omega)
theorem does_firstReply (a : Proc G) (x) : Spares (W := W) h F c (firstReply i a x) m := by
  refine Does.get fun b hb => ?_
  split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  exact Does.bind (n' := 0) (.lift (pay_reply h ..)) fun _ _ => .set (by exact hb)
theorem does_opening (l v) {s : Finset (Party G)} (hs : #s ≤ 256) (y) : Spares (W := W) h F c (opening l v s j κ y) (769 * e) :=
  Does.up (n := 256 * (3 * e) + (e + 0)) (Does.get fun _ hb => Does.bind (.lift (pay_sum h l v hs)) fun _ _ => Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .set (by exact hb))
    (by omega)
variable [ι : Bad]
theorem pay_runKey (rid) : Pay u (b.runKey i κ j rid) (3 * e) fun _ => True := by
  unfold Books.runKey; split_ifs
  exacts [pay_under h _ _ (.run ..), pay_named _ ((h.showKey ..).trans (by omega)), .ret trivial]
theorem does_marking (l v) {s : Finset (Party G)} (hs : #s ≤ 256) (last) {x : Formed G} (hx : x.seat.proc.t.Ok) (k : Kn (x.seat.proc.sown i)) :
    Adds (W := W) h F c (marking i l v s last x) (1792 * e) (retold G o e + ripened G m e + 1536 * e) := by
  have tail (c) (give : List Mark) : Spares (W := W) h F c (do
      let b ← get
      let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v (number x.seat.ring.new j) (number x.seat.ring.new i) (← b.mark i x.seat.ring l j false v))) : Deeds G _) else pure []
      pure (give, hashes)) (1024 * e) := by
    refine Does.get fun b _ => ?_
    split
    swap; · exact .ret trivial
    refine Does.up (n := 256 * (3 * e + e) + 0) (Does.bind (.mapM _ ((others_card ..).trans hs) fun j _ => ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [(pay_cell h (.markHash v j i) trivial).up (by omega), Pay.bind (pay_mark h ..) fun _ _ => pay_cell h _ trivial]
  refine Does.get fun b hb => Does.up (n := 256 * (3 * e) + (0 + 1024 * e)) (Does.bind (.mapM _ ((others_card ..).trans hs) fun _ _ => pay_mark h ..) fun give _ => ?_) (by omega)
  dsimp only; split
  · rename_i first
    refine Does.bind (.set ⟨hb.1, List.forall_mem_cons.2 ⟨⟨hx, k⟩, hb.2.1⟩, hb.2.2.1, hb.2.2.2.1, (Nat.add_le_add_left (saved_mark ((l, v, i), x) ((List.length_map _).trans_le
      ((List.length_filter_le ..).trans ((others_card ..).trans hs))) first) _).trans ?_⟩) fun _ _ => tail _ give
    have := hb.2.2.2.2; dsimp only; omega
  · exact (tail c give).grow (by omega) (by omega)
theorem does_keyMessage (x : Formed G) : Spares (W := W) h F c (keyMessage j x) (2 * m) := by
  unfold keyMessage; split
  · exact .ret trivial
  refine Does.up (n := m + m) (Does.get fun _ _ => Does.bind (does_firstReply h ..) fun _ _ => Does.get fun b _ => ?_) (by omega)
  split
  swap; · exact .ret trivial
  split
  · exact .ret trivial
  split
  · exact Does.map _ (.lift (pay_deed h _ nofun))
  · exact Does.get fun _ _ => Does.bind (n' := 0) (.lift (pay_reply h ..)) fun _ _ => Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => .ret trivial
theorem does_message {x : Formed G} (k : Kn (x.seat.proc.sown j)) : Spares (W := W) h F c (message j x) (2 * m + 64 * e) := by
  refine Does.get fun b hb => ?_
  refine Does.ite (fun _ => .map _ ((does_keyMessage h x).up (by omega))) fun _ => ?_
  split
  · refine Does.up (n := 64 * e + 0) (Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .ret trivial) (by omega)
    split_ifs
    exacts [.map _ (.each fun _ => .map _ (pay_named _ (h.dither ..))), .ret trivial]
  · split
    · exact (Does.map _ (.lift (pay_next h ..))).up (by omega)
    · exact Does.up (n := e + (m + (0 + 0))) (Does.bind (.lift (pay_named _ (h.bindSeed _ _ k))) fun _ _ => Does.bind
        (.lift (pay_reply h ..)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by omega)
  · exact .ret trivial
theorem does_plain {x : Formed G} (k : Kn (x.seat.proc.sown j)) : Spares (W := W) h F c (plain j x) (2 * m + 64 * e + 3 * (G.n * e)) := by
  refine Does.up (n := 2 * m + 64 * e + (3 * (G.n * e) + (64 * 0 + 0))) (Does.bind (does_message h k) fun y _ => Does.bind (does_tagged h ..) fun _ _ =>
    Does.bind (.lift (.each fun c => ?_)) fun _ _ => .ret trivial) (by omega)
  split
  exacts [Pay.bind (n := 0) (m := 0) (pay_aid _ (h.setDither ..)) fun _ _ => pay_aid _ (h.showSeed ..), pay_aid _ (h.showSeed ..), .ret trivial]
theorem does_ending (rid) : Spares (W := W) h F c (ending rid j) m := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.bind (n' := 0) (.lift (pay_deed h (.abort _) nofun)) fun y _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.up (n := G.n * 0 + (64 * 0 + 0)) (Does.bind (.lift (.each fun _ => pay_ite (fun _ => .ret trivial) fun _ =>
    Pay.bind (n := 0) (m := 0) (pay_aid _ (h.setStreams ..)) fun _ _ => pay_aid _ (h.setStreams ..)))
    fun _ _ => Does.bind (T := fun _ => True) (.lift ?_) fun _ _ => .modify fun _ v => v) (by omega)
  cases Option.filter _ _
  exacts [.ret trivial, .each fun _ => pay_aid _ (h.setDither ..)]
variable (hG : G.Fit)
include hG
theorem does_starting {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) : Adds (W := W) h F c (starting a) (256 * m + e) (16384 * e) := by
  refine Does.get fun b hb => ?_
  split
  swap; · exact Does.grow (n := 0) (.ret trivial) (Nat.zero_le _) (Nat.le_add_right ..)
  refine Does.up (n := e + (256 * m + 0)) (Does.bind (.lift (pay_named _ (h.list _ _ k))) fun _ _ => Does.bind (.mapM _ ((honest_le _).trans (everyone_le hG ha))
    fun j _ => .map _ (pay_deed h _ nofun)) fun _ _ => .set ⟨hb.1, hb.2.1, List.forall_mem_cons.2 ⟨ha, hb.2.2.1⟩, hb.2.2.2.1, ?_⟩) (by omega)
  have := hb.2.2.2.2; have := Nat.mul_le_mul_right (128 * e) ((card_le_card (sdiff_subset (t := F.toFinset))).trans (parties_le hG ha))
  simp only [saved, List.map_cons, List.sum_cons] at *; omega
theorem does_dealing {a : Seat G} (ha : a.proc.t.Ok) (k : Kn (a.proc.sown i)) :
    Adds (W := W) h F c (dealing i a) (257 * m + (5 * (G.n * e) + 577 * e)) (16384 * e) := by
  refine Does.up (n := 256 * m + e + (G.n * (3 * e + (e + (e + 0))) + (m + (64 * e + (128 * (3 * e + e) + (0 + 0)))))) (Does.bind (does_starting h hG ha k) fun _ _ =>
    Does.get fun b _ => Does.bind (.lift (.each fun j => ?_)) fun _ _ => Does.bind (does_firstReply h ..) fun _ _ => Does.get fun _ _ =>
    Does.bind (.mapM _ (places_le ..) fun c _ => pay_named _ (h.bindSeed _ c k)) fun _ _ => Does.bind (.mapM _ (partners_le hG ha i) fun j _ => ?_) fun _ _ =>
    Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial) (by ring_nf; omega)
  · exact pay_ite (fun _ => Pay.bind (pay_runKey h _) fun _ _ => Pay.bind (pay_ask h (.streams ..)) fun _ _ => Pay.bind (pay_ask h (.streams ..)) fun _ _ => .ret trivial)
      fun _ => .ret trivial
  · exact pay_ite (fun _ => Pay.bind (pay_runKey h _) fun _ _ => pay_named _ (h.answers (.ask _) trivial)) fun _ => pay_named _ ((h.bindKey ..).trans (by omega))
theorem does_greeting {a : Proc G} (ha : a.t.Ok) (k : Kn (a.sown i)) (d) : Adds (W := W) h F c (greeting i a d) (257 * m + e) (16384 * e) := by
  have tail (c) : Spares (W := W) h F c (do
      let y : Message G := { deal := (((← get).dealt.lookup (a.rid, i)).getD {}).deal + d.deal }
      modify fun b => { b with said := ((a.th, i), y) :: b.said }
      pure (Word.deal y [] [])) 0 := Does.get fun _ _ => Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => .ret trivial
  unfold greeting; split
  exacts [Does.up (n := 256 * m + e + (m + 0)) (Does.bind (does_starting h hG ha k) fun _ _ => Does.get fun _ _ => Does.bind (does_firstReply h ..) fun _ _ => tail _) (by omega),
    (tail c).grow (by omega) (by omega)]
theorem does_storing (a : Proc G) (key) : Spares (W := W) h F c (storing a key) (128 * m) := by
  refine Does.get fun b _ => ?_
  split
  swap; · exact .ret trivial
  refine Does.bind (n' := 0) (Does.loop _ ((honest_le _).trans (@Packed.card_on_le (Bad.of (G := G) ∅) G hG _)) (fun j _ _ => Does.get fun b _ => ?_) _) fun _ _ => .modify fun _ v => v
  split
  exacts [Does.bind (n' := 0) (.lift (pay_deed h _ nofun)) fun _ _ => .ret trivial, .ret trivial]
theorem does_sealing {x : Formed G} (hx : x.seat.proc.t.Ok) (k : Kn (x.seat.proc.sown i)) :
    Adds (W := W) h F c (sealing i x) (514 * m + (771 * (G.n * e) + 215873 * e)) (retold G o e + ripened G m e + 1536 * e) := by
  have hs := tagging_le hG hx x.seat.proc.depth
  refine Does.get fun _ _ => Does.up (n := 1792 * e + (256 * (2 * m + 64 * e + 3 * (G.n * e) + (769 * e + 0)) + (2 * m + 64 * e + 3 * (G.n * e) + (769 * e + 0))))
    (Does.bind (does_marking h _ _ hs _ hx k) fun y _ => Does.ite (fun _ => ?_) fun _ => Does.get fun _ _ => .ret trivial) (by omega)
  generalize c + _ = c
  have rest : Spares (W := W) h F c (do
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
      (256 * (2 * m + 64 * e + 3 * (G.n * e) + (769 * e + 0)) + (2 * m + 64 * e + 3 * (G.n * e) + (769 * e + 0))) := by
    refine Does.get fun b hb => Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j _ _ => ?_) _) fun _ _ => ?_
    · split
      swap; · exact .ret trivial
      rename_i z hz
      exact Does.ite (fun _ => Does.bind (does_plain h (hb.2.1 _ (pair_mem hz)).2) fun _ _ => Does.bind (does_opening h _ _ hs _) fun _ _ => .ret trivial) fun _ => .ret trivial
    have tail (body : Bytes) : Spares (W := W) h F c (do
        modify fun b => { b with sent := ((x.seat.proc.th, i), body) :: b.sent }
        pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (x.seat.proc.th, i)).getD []))) 0 :=
      Does.bind (n := 0) (n' := 0) (.modify fun _ v => v) fun _ _ => Does.get fun _ _ => .ret trivial
    exact Does.ite (fun _ => Does.bind (does_plain h k) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs)) fun _ _ => tail _)
      fun _ => Does.up (n := e + 0) (Does.bind (.map _ (.lift (pay_cell h _ trivial))) fun _ _ => tail _) (by omega)
  refine Does.ite (fun _ => Does.up (Does.bind (n := 0) (T := fun _ => True) ?_ fun _ _ => rest) (Nat.zero_add _).le) fun _ => rest
  exact .modify fun _ v => v
theorem does_shownBy {a : Seat G} (ha : a.proc.t.Ok) : Spares (W := W) h F c (shownBy j a) (384 * e) := by
  refine Does.get fun b _ => Does.up (n := 64 * 0 + (128 * (3 * e) + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => ?_) fun _ _ =>
    Does.bind (.mapM _ (partners_le hG ha j) fun _ _ => pay_runKey h _) fun _ _ => .ret trivial) (by omega)
  split_ifs
  exacts [pay_aid _ (h.showSeed ..), .ret trivial]
theorem does_stopping {a : Seat G} (ha : a.proc.t.Ok) (k : Kn (a.proc.sown i)) :
    Adds (W := W) h F c (stopping i a) (128 * m + 150529 * e) (retold G o e + ripened G m e + 1536 * e) := by
  have hs := parties_le hG ha; have hs' : #a.proc.t.parties ≤ 256 := hs.trans (by omega)
  refine Does.get fun _ _ => Does.up (n := 1792 * e + (128 * (m + 0) + (128 * (384 * e + (769 * e + 0)) + (384 * e + (769 * e + 0)))))
    (Does.bind (does_marking (x := { seat := a }) h _ _ hs' _ ha k) fun y _ => Does.get fun b hb => ?_) (by omega)
  have tail : Spares (W := W) h F (c + (retold G o e + ripened G m e + 1536 * e)) (do
      let m ← shownBy i a
      pure (Word.sealed (G := G) (y.1, y.2, under (← (← get).pad .failed a.proc.rid a.proc.t.parties i a.ring) (List.replicate 48 0 ++ m)))) (384 * e + (769 * e + 0)) :=
    Does.bind (does_shownBy h hG ha) fun _ _ => Does.get fun _ _ => Does.bind (.lift (pay_pad h _ _ hs')) fun _ _ => .ret trivial
  dsimp only; split
  · split
    swap; · exact tail.up (by omega)
    refine Does.bind (Does.loop _ ((honest_le _).trans hs) (fun j _ _ => Does.bind (does_ending h _) fun _ _ => .ret trivial) _) fun _ _ =>
      Does.bind (Does.loop _ (List.length_erase_le.trans ((honest_le _).trans hs)) (fun j v _ => ?_) _) fun _ _ => tail
    refine Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_opening h _ _ hs' _) fun _ _ => .ret trivial
    cases hz : b.formed.lookup (.failed, a.proc.rid, j)
    exacts [does_shownBy h hG ha, does_shownBy h hG (hb.2.1 _ (pair_mem hz)).1]
  · exact Does.up (n := 64 * 0 + (e + 0)) (Does.bind (.mapM _ (places_le ..) fun c _ => pay_aid _ (h.addSeeds ..)) fun _ _ =>
      Does.bind (.lift (pay_cell h _ trivial)) fun _ _ => .ret trivial) (by omega)
theorem does_beginning {a : Proc G} (ha : a.t.Ok) (v r) : Spares (W := W) h F c (beginning a v r) (128 * (2 * m)) := by
  refine Does.bind (n' := 0) (Does.loop _ ((honest_le _).trans ((card_le_card (signers_in _)).trans (parties_le hG ha))) (fun j _ _ => Does.get fun b _ => ?_) _)
    fun _ _ => .ret trivial
  split
  swap; · exact .ret trivial
  split
  swap; · exact .ret trivial
  rename_i d _
  have tail : Spares (W := W) h F c (do
      let n ← (deed (.sign d r.1 r.2) : Deeds G _)
      modify fun b => { b with phases := ((v, j), n) :: b.phases }
      pure (ForInStep.yield PUnit.unit)) (m + (0 + 0)) :=
    Does.bind (.lift (pay_deed h _ nofun)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => .ret trivial
  split
  · exact Does.up (n := m + (0 + (m + (0 + 0)))) (Does.bind (.lift (pay_deed h _ nofun)) fun _ _ => Does.bind (.modify fun _ v => v) fun _ _ => tail) (by omega)
  · exact tail.up (by omega)
theorem does_speaking {a : Seat G} (ha : a.proc.t.Ok) (k x) : Spares (W := W) h F c (speaking i a k x) (257 * m + 3 * (G.n * e)) := by
  unfold speaking; dsimp only; split
  swap; · exact .ret trivial
  rename_i run _
  have tail : Spares (W := W) h F c (do
      let b ← get
      let y ← (b.said.lookup ((a.proc.phase k).2, i)).elim (bodyOf <$> (deed (.next ((b.phases.lookup ((a.proc.phase k).1, i)).getD 0) x.1 x.2) : Deeds G _)) pure
      pure (Word.clear y (← tagged i a.ring (a.proc.phase k).2 (faceAt run) y))) (m + (3 * (G.n * e) + 0)) := by
    refine Does.get fun b _ => Does.bind (T := fun _ => True) ?_ fun _ _ => Does.bind (does_tagged h ..) fun _ _ => .ret trivial
    cases b.said.lookup ((a.proc.phase k).2, i)
    exacts [.map _ (.lift (pay_deed h _ nofun)), .ret trivial]
  refine Does.get fun b _ => ?_
  split
  exacts [(Does.bind (does_beginning h hG ha ..) fun _ _ => tail).up (by omega), tail.up (by omega)]
theorem does_truly {a a' : Seat G} (ha : a.proc.t.Ok) (ha' : a'.proc.t.Ok) (key) (x : Given G) (w)
    (k : w = .nothing ∨ Kn (a'.proc.sown i) ∧ (x.First ∨ Kn (a.proc.sown i))) :
    Adds (W := W) h F c (truly i a a' key x w) (642 * m + (771 * (G.n * e) + 215873 * e)) (retold G o e + ripened G m e + 16384 * e) := by
  unfold truly; split
  · exact (does_greeting h hG ha' (k.resolve_left nofun).1 _).grow (by omega) (by omega)
  · exact (does_dealing h hG ha' (k.resolve_left nofun).1).grow (by omega) (by omega)
  · refine Does.grow (n := 128 * m + (514 * m + (771 * (G.n * e) + 215873 * e))) (Does.bind (T := fun _ => True) ?_ fun _ _ => Does.get fun _ _ =>
      does_sealing (x := ⟨a', _, _, _⟩) h hG ha' (k.resolve_left nofun).1) (by omega) (show c + _ ≤ _ by omega)
    cases key
    exacts [.ret trivial, does_storing h hG ..]
  · exact (does_stopping h hG ha ((k.resolve_left nofun).2.resolve_left nofun)).grow (by omega) (by omega)
  · exact (Does.map _ (does_tagged h ..)).grow (by omega) (by omega)
  · exact (does_speaking h hG ha' ..).grow (by omega) (by omega)
  · exact Does.grow (n := 0) (.ret trivial) (by omega) (by omega)
end
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
