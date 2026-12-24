import RobustTables.Proof.Batches.Over.Basic

/-! # What is drawn when a name appears -/
noncomputable section
namespace RobustTables.Batch.Over.Early
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Over (nonceDraw kitDraw)
open MoulinTables.Run.Laws (ForNonce ForKit mean_nonceFrom mean_kitFrom)
open MoulinCores.Circuits (mean_each_map)

/-- Calls that each draw one value and change a part of the state of their own. -/
theorem each_law {Q σ β γ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (out : γ → β) : ∀ {n : ℕ} (k : Fin n → Prog Q R β) (d : Fin n → PMF γ)
    (upd : Fin n → γ → σ → σ) (I : Fin n → σ → Prop),
    (∀ a w, I a w → lawWith h (k a) w = (d a).map fun v => (out v, upd a v w)) → (∀ a b v w, a ≠ b → I b w → I b (upd a v w)) →
    ∀ w, (∀ a, I a w) → lawWith h (each n k) w = (each n d).map fun v => (fun a => out (v a), (List.finRange n).foldl (fun w a => upd a (v a) w) w)
  | 0, _, _, _, _, _, _, w, _ => by
    show PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map]; exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | n + 1, k, d, upd, I, step, keep, w, hw => by
    rw [each, each, lawWith_seq, step _ _ (hw 0), PMF.bind_map]
    show _ = ((d 0).bind _).map _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    simp only [comp, lawWith_seq, lawWith_pure]
    rw [each_law h out (fun i => k i.succ) (fun i => d i.succ) (fun i => upd i.succ) (fun i => I i.succ) (fun a => step a.succ)
      (fun a b v w e => keep _ _ v w fun e' => e (Fin.succ_injective _ e')) _ fun a => keep _ _ _ _ (Fin.succ_ne_zero a).symm (hw _), PMF.bind_map]
    show _ = (PMF.bind _ _).map _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    show PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map, List.finRange_succ, List.foldl_cons, List.foldl_map]
    refine congrArg PMF.pure (Prod.ext (funext fun a => ?_) rfl)
    refine Fin.cases rfl (fun _ => rfl) a

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key}
/-- The state with more items, and another vault. -/
def adds (w : Y.firm.State) (S : Set Item) (V : Vault p) : Y.firm.State :=
  (w.1, { w.2.1 with desk := { w.2.1.desk with book := { w.2.1.desk.book with made := S ∪ w.2.1.desk.book.made } } }, V)
theorem foldl_adds {ι : Type} (y : ι → Item) (u : ι → Vault p → Vault p) : ∀ (l : List ι) (w : Y.firm.State),
    l.foldl (fun w a => adds w {y a} (u a w.2.2)) w = adds w {z | ∃ a ∈ l, z = y a} (l.foldl (fun V a => u a V) w.2.2)
  | [], w => by simp [adds]
  | a :: l, w => by
    rw [List.foldl_cons, foldl_adds y u l, List.foldl_cons]
    have e (M : Set Item) : {z | ∃ b ∈ l, z = y b} ∪ ({y a} ∪ M) = {z | ∃ b ∈ a :: l, z = y b} ∪ M := by
      ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, List.mem_cons, exists_eq_or_imp]
      rw [← or_assoc, or_comm (a := ∃ _, _)]
    simp only [adds, e]
/-- A call that makes an item sends no message. -/
theorem make_law (x : MoulinTables.Call p) (hx : (∃ a k, x = .nonce a k) ∨ (∃ a k, x = .kit a k) ∨ ∃ a, x = .coin a) (w : Y.firm.State) :
    runR N g key (ideal' x) w = (fixed (fun z => g.right (.inl (.inl z))) (booked C N key C'.1 x (w.2.1.desk, w.2.2))).map fun r =>
      (r.1.1, w.1, { w.2.1 with desk := { w.2.1.desk with book := r.1.2 } }, r.2) := by
  obtain ⟨G, W, V⟩ := w
  rcases hx with ⟨a, k, rfl⟩ | ⟨a, k, rfl⟩ | ⟨a, rfl⟩
  all_goals
    rw [ideal', runR_map]
    refine (congrArg (PMF.map _) (runR_relay _ _)).trans ?_
    simp only [Firm.move, fixed_map, fixed_lift, step, Desk.Admits, Allows, and_self, if_true, fixed_bind, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [Core.note, Desk.note, fixed_pure, PMF.pure_map, Front.note, comp]
    simp
theorem nonce_law (n : Name) (k) (w : Y.firm.State) (h : w.2.1.desk.book.key ≠ none ∧ .attempt n ∉ w.2.1.desk.book.made) :
    runR N g key ((·.getD 0) <$> ideal' (.nonce n k) : Relay Y E (Fin 256 → Short)) w = (nonceDraw key.2 k).map fun v =>
      (v.reply, adds w {.attempt n} { w.2.2 with nonces := update w.2.2.nonces n v }) := by
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  rw [runR_map, make_law _ (.inl ⟨_, _, rfl⟩)]
  simp only [booked, Book.step, hk, Book.act, h.2, if_false, vault, serve_map, serve_call, Wire.Stays, if_true, fixed_map, fixed_sample, Vault.answer]
  simp only [nonceDraw, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [adds, hk, Option.getD_some]
  rfl
theorem kit_law (n : Name) (k) (w : Y.firm.State) (h : w.2.1.desk.book.key ≠ none ∧ .kit n ∉ w.2.1.desk.book.made) :
    runR N g key ((·.getD 0) <$> ideal' (.kit n k) : Relay Y E ((Fin p.seeds → Fp) × Dial)) w = (kitDraw k).map fun v =>
      ((fun i => (v.known i).2, v.reply), adds w {.kit n} { w.2.2 with kits := update w.2.2.kits n v }) := by
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  rw [runR_map, make_law _ (.inr (.inl ⟨_, _, rfl⟩))]
  simp only [booked, Book.step, hk, Book.act, h.2, if_false, vault, serve_map, serve_call, Wire.Stays, if_true, fixed_map, fixed_sample, Vault.answer]
  simp only [kitDraw, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [adds, hk, Option.getD_some]
  rfl
theorem coin_law (n : Name) (w : Y.firm.State) (h : w.2.1.desk.book.key ≠ none ∧ .coin n ∉ w.2.1.desk.book.made) :
    runR N g key (ideal' (.coin n) : Relay Y E Unit) w = (unif Toss).map fun v =>
      ((), adds w {.coin n} { w.2.2 with coins := update w.2.2.coins n v }) := by
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  rw [make_law _ (.inr (.inr ⟨_, rfl⟩))]
  simp only [booked, Book.step, hk, Book.act, h.2, if_false, vault, serve_map, serve_call, Wire.Stays, if_true, fixed_map, fixed_sample, Vault.answer]
  simp only [bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [adds, hk]
  rfl
/-- One family of calls, under the names of a batch. -/
theorem family {β γ : Type} {nm : F.Index → Name} (one : Injective nm) (item : Name → Item) (inj : Injective item) (k : F.Index → Relay Y E β)
    (d : F.Index → PMF γ) (out : γ → β) (u : F.Index → γ → Vault p → Vault p)
    (step : ∀ a (w : Y.firm.State), w.2.1.desk.book.key ≠ none ∧ item (nm a) ∉ w.2.1.desk.book.made →
      runR N g key (k a) w = (d a).map fun v => (out v, adds w {item (nm a)} (u a v w.2.2)))
    (w : Y.firm.State) (hk : w.2.1.desk.book.key ≠ none) (new : ∀ a, item (nm a) ∉ w.2.1.desk.book.made) :
    runR N g key (each F.most k) w = (each F.most d).map fun v => (fun a => out (v a),
      adds w {z | ∃ a, z = item (nm a)} ((List.finRange F.most).foldl (fun V a => u a (v a) V) w.2.2)) := by
  rw [runR, each_law _ out k d (fun a v w => adds w {item (nm a)} (u a v w.2.2)) _ step
    (fun a b v w e h => ⟨h.1, fun m => m.elim (fun e' => e (one (inj e')).symm) h.2⟩) w fun a => ⟨hk, new a⟩]
  refine congrArg (PMF.map · _) (funext fun v => ?_)
  rw [foldl_adds (fun a => item (nm a)) fun a => u a (v a)]
  simp only [List.mem_finRange, true_and]
/-- The law of a first appearance. -/
theorem touch_law (ok : F.Ok) (names : Y.Ok) (s : Copy Y E) (w : Y.firm.State) (rid : F.Dg) (S : Finset p.Party) (hk : w.2.1.desk.book.key ≠ none)
    (fresh : s.rounds rid S = none → ∀ a y, Y.At rid S a y → y ∉ w.2.1.desk.book.made) :
    runR N g key (s.touch rid S) w = (unif (Raw F)).map fun v => touched key false v (s, w) rid S := by
  letI := plain
  cases new : s.rounds rid S with
  | some z =>
    simp only [Copy.touch, touched, new, Option.isSome_some, if_true, runR_pure]
    exact (PMF.map_const ..).symm
  | none =>
  have fr := fresh new
  have one := name_one names rid S
  refine ext_mean fun φ => ?_
  rw [Copy.touch, if_neg (by simp [new])]
  simp only [runR_bind, runR_sample, runR_pure]
  rw [family one .attempt (fun _ _ => Item.attempt.inj) _ (fun a => nonceDraw key.2 _) (·.reply)
    (fun a v V => { V with nonces := update V.nonces (Y.name rid S a) v }) (fun a w h => nonce_law _ _ w h) w hk fun a => fr a _ (.inl rfl)]
  rw [mean_map, mean_unif_prod, mean_unif_prod, unif_pi (α := ForNonce F), mean_bind, mean_map]
  refine Eq.trans (mean_each_map _ (fun _ => unif (ForNonce F)) _ (fun a => nonceFrom (F := F) key.2 _) (fun a g => mean_nonceFrom ok ..) _).symm
    (mean_congr _ fun x _ => ?_)
  rw [mean_bind, family one .kit (fun _ _ => Item.kit.inj) _ (fun a => kitDraw _) (fun v => (fun i => (v.known i).2, v.reply))
    (fun a v V => { V with kits := update V.kits (Y.name rid S a) v }) (fun a w h => kit_law _ _ w h) (adds w _ _) hk
    fun a h => by rcases h with ⟨_, ⟨⟩⟩ | h; exact fr a _ (.inr (.inl rfl)) h, mean_map, mean_unif_prod, unif_pi (α := ForKit F)]
  refine Eq.trans (mean_each_map _ (fun _ => unif (ForKit F)) _ (fun a => kitFrom (F := F) _) (fun a g => mean_kitFrom ok ..) _).symm
    (mean_congr _ fun y _ => ?_)
  rw [mean_bind, family one .coin (fun _ _ => Item.coin.inj) _ (fun _ => unif Toss) (fun _ => ())
    (fun a v V => { V with coins := update V.coins (Y.name rid S a) v }) (fun a w h => coin_law _ w h) (adds (adds w _ _) _ _) hk
    fun a h => by rcases h with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | h; exact fr a _ (.inr (.inr rfl)) h, mean_map, unif_pi (α := Toss)]
  refine mean_congr _ fun c _ => ?_
  rw [mean_bind, mean_map]
  refine mean_congr _ fun u _ => ?_
  rw [mean_pure, touched, if_neg (by simp [new])]
  refine congrArg φ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)))
  · have e (v : F.Index → Fin 256 → Short) : (fun n => if h : ∃ a, n = Y.name rid S a then v h.choose else s.replies n) = setAt (Y.name rid S) v s.replies :=
      funext fun n => by unfold setAt; congr
    exact congrArg (fun z => enter { s with
      rounds := update s.rounds rid (update (s.rounds rid) S (some (roundsOf C' ((x, y, c), u), fun a => (kitsOf C' _ ((x, y, c), u) a).reply)))
      replies := z } rid S (roundsOf C' ((x, y, c), u))) (e fun a => (noncesOf (Y := Y) C' key (s.home.fixed.getD 0).1 rid S ((x, y, c), u) a).reply)
  · have e (M : Set Item) : {z | ∃ a, z = Item.coin (Y.name rid S a)} ∪ ({z | ∃ a, z = Item.kit (Y.name rid S a)} ∪
        ({z | ∃ a, z = Item.attempt (Y.name rid S a)} ∪ M)) = {y | ∃ a, Y.At rid S a y} ∪ M := by
      ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Yard.At, exists_or]
      rw [← or_assoc, ← or_assoc, or_comm (a := ∃ a, z = Item.coin _), or_comm (b := ∃ a, z = Item.attempt _)]
    simp only [adds, e]
  · simp only [adds, Run.Touch.foldl_nonces, Run.Touch.foldl_kits, Run.Touch.foldl_coins, Run.Touch.foldl_all one]
    rfl

end RobustTables.Batch.Over.Early
