import OutsideTables.Proof.Engine.Over.Relation
import MoulinTables.Proof.Engine.Touch.Law

/-! # What both sides draw when a name first appears -/
noncomputable section
namespace OutsideTables.Run.Touch
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)

open MoulinTables.Run.Touch (each_pure each_serve setAt setAt_at setAt_off foldl_all)
attribute [local instance] MoulinTables.Run.exactDraws

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ) (g : (z : Z F C C') → ZV F C C' z)
omit [Draws] in
theorem name_inj {rid rid' : F.Dg} {a a' : F.Index} (e : item rid a = item rid' a') : rid = rid' ∧ a = a' :=
  have := Nat.pair_eq_pair.1 e
  ⟨(Fintype.equivFin _).injective (Fin.ext this.1), Fin.ext this.2⟩
omit [Draws] in
theorem name_one (rid : F.Dg) : Injective (item (F := F) rid) := fun _ _ e => (name_inj e).2

/-- The functionality with new streams under a name. -/
def renew (f : (F.setting C C').Func) (rid : F.Dg) (h : F.Sources × F.Values) (υ : F.Rounds) : (F.setting C C').Func :=
  { f with hid := update f.hid rid h, known := f.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) }
theorem touchL_law (s : Left F C C') (rid : F.Dg) (new : s.2.2 rid = none) : fixed g (touchL s rid) =
    ((do pure (← unif (F.Sources × F.Values), ← unif F.Rounds)) : PMF _).map fun l => (s.1, renew s.2.1 rid (keyed C' (under s.2.1 rid)
      (fun a => g (.inr (.guards (item rid a)))) l.1) l.2, update s.2.2 rid (some l.2)) := by
  rw [touchL, if_neg (by simp [new]), fixed_bind, each_pure g _ (fun a => g (.inr (.guards (item rid a)))) fun _ => rfl, PMF.pure_bind]
  simp only [fixed_bind, fixed_sample, fixed_pure]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun h => ?_)
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun υ => ?_)
  show _ = (PMF.pure _).map _
  rw [PMF.pure_map]; rfl

/-- The desk with one more item, or a list of them. -/
def add (W : Desk F.R) (y : Item) : Desk F.R := { W with book := { W.book with made := insert y W.book.made } }
def adds (W : Desk F.R) (S : Set Item) : Desk F.R := { W with book := { W.book with made := S ∪ W.book.made } }
theorem foldl_add {ι β : Type} (y : ι → Item) (u : ι → β → β) : ∀ (l : List ι) (W : Desk F.R) (V : β),
    l.foldl (fun (w : Desk F.R × β) a => (add w.1 (y a), u a w.2)) (W, V) = (adds W {z | ∃ a ∈ l, z = y a}, l.foldl (fun V a => u a V) V)
  | [], W, V => by simp [adds]
  | a :: l, W, V => by
    rw [List.foldl_cons, foldl_add y u l, List.foldl_cons]
    refine Prod.ext ?_ rfl
    simp only [adds, add]
    congr 2
    ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons, exists_eq_or_imp]
    rw [← or_assoc, or_comm (a := ∃ _, _)]
/-- The code that answers the translator. -/
def wireCode (key : Key) : (x : (Bytes ⊕ Wire.Move F.R) ⊕ (F.setting C C').Hash) → Desk F.R × Vault p →
    O F C C' (Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _) x × Desk F.R × Vault p)
  | .inl (.inl z), w => (·, w) <$> hashed z
  | .inl (.inr x), w => (moveBy C C'.1 Cs cap key x w).via fun | .inl z => hashed z | .inr z => look z
  | .inr z, w => (·, w) <$> port (call z)
theorem serveWire_eq {α : Type} (key : Key) (x : F.Relay C C' α) (w) : serveWire Cs cap key x w = x.serve (wireCode Cs cap key) w := rfl

variable (key : Key)
theorem nonce_law (n : Name) (k) (w : Desk F.R × Vault p) (h : w.1.book.key ≠ none ∧ .attempt n ∉ w.1.book.made) :
    fixed g ((((·.getD 0) <$> ideal' (.nonce n k) : F.Relay C C' (Fin 256 → Short))).serve (wireCode Cs cap key) w) = (nonceDraw key.2 k).map fun v =>
      (v.reply, add w.1 (.attempt n), { w.2 with items := { w.2.items with nonces := update w.2.items.nonces n v } }) := by
  obtain ⟨W, V⟩ := w
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  have hm : .attempt n ∉ W.book.made := h.2
  dsimp only at hk
  simp only [ideal', Frame.relay, serve_map, serve_call, wireCode, moveBy, Wire.move, Wire.Plain, Wire.sending, Wire.sends, if_true, booked, Book.step, hk, Book.act, hm, if_false,
    vault, Stays, via_bind, via_map, via_sample, via_pure, fixed_map, fixed_bind, fixed_sample, Vault.answer, MoulinTables.Vault.answer, PMF.monad_map_eq_map, Option.elim,
    fixed_pure]
  simp only [nonceDraw, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [add, hk, Option.getD_some]
theorem kit_law (n : Name) (k) (w : Desk F.R × Vault p) (h : w.1.book.key ≠ none ∧ .kit n ∉ w.1.book.made) :
    fixed g ((((·.getD 0) <$> ideal' (.kit n k) : F.Relay C C' ((Fin p.seeds → Fp) × Dial))).serve (wireCode Cs cap key) w) = (kitDraw k).map fun v =>
      ((fun i => (v.known i).2, v.reply), add w.1 (.kit n), { w.2 with items := { w.2.items with kits := update w.2.items.kits n v } }) := by
  obtain ⟨W, V⟩ := w
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  have hm : .kit n ∉ W.book.made := h.2
  dsimp only at hk
  simp only [ideal', Frame.relay, serve_map, serve_call, wireCode, moveBy, Wire.move, Wire.Plain, Wire.sending, Wire.sends, if_true, booked, Book.step, hk, Book.act, hm, if_false,
    vault, Stays, via_bind, via_map, via_sample, via_pure, fixed_map, fixed_bind, fixed_sample, Vault.answer, MoulinTables.Vault.answer, PMF.monad_map_eq_map, Option.elim,
    fixed_pure]
  simp only [kitDraw, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [add, hk, Option.getD_some]

/-- The items under a name. -/
def items (rid : F.Dg) : Set Item := {y | ∃ a, Under' y rid a}
/-- The vault with the items under a name. -/
def fill (V : Vault p) (rid : F.Dg) (n : F.Index → Nonce p.seeds) (w : F.Index → Kit p.seeds) : Vault p :=
  { V with items := { V.items with nonces := setAt (item rid) n V.items.nonces, kits := setAt (item rid) w V.items.kits } }
omit [Draws] in
theorem foldl_nonces {ι : Type} (nm : ι → ℕ) (v : ι → Nonce p.seeds) : ∀ (l : List ι) (V : Vault p),
    l.foldl (fun V a => { V with items := { V.items with nonces := update V.items.nonces (nm a) (v a) } }) V =
      { V with items := { V.items with nonces := l.foldl (fun f a => update f (nm a) (v a)) V.items.nonces } }
  | [], _ => rfl | _ :: l, _ => foldl_nonces nm v l _
omit [Draws] in
theorem foldl_kits {ι : Type} (nm : ι → ℕ) (v : ι → Kit p.seeds) : ∀ (l : List ι) (V : Vault p),
    l.foldl (fun V a => { V with items := { V.items with kits := update V.items.kits (nm a) (v a) } }) V =
      { V with items := { V.items with kits := l.foldl (fun f a => update f (nm a) (v a)) V.items.kits } }
  | [], _ => rfl | _ :: l, _ => foldl_kits nm v l _
/-- One family of calls, under the names of a batch. -/
theorem family {β γ : Type} (rid : F.Dg) (kind : Name → Item) (inj : Injective kind) (k : F.Index → F.Relay C C' β) (d : F.Index → PMF γ) (out : γ → β)
    (u : F.Index → γ → Vault p → Vault p) (step : ∀ a w, w.1.book.key ≠ none ∧ kind (item rid a) ∉ w.1.book.made →
      fixed g ((k a).serve (wireCode Cs cap key) w) = (d a).map fun v => (out v, add w.1 (kind (item rid a)), u a v w.2))
    (W : Desk F.R) (V : Vault p) (hk : W.book.key ≠ none) (new : ∀ a, kind (item rid a) ∉ W.book.made) :
    fixed g ((each p.most k).serve (wireCode Cs cap key) (W, V)) = (each p.most d).map fun v => (fun a => out (v a),
      adds W {z | ∃ a, z = kind (item rid a)}, (List.finRange p.most).foldl (fun V a => u a (v a) V) V) := by
  rw [each_serve g _ out k d (fun a v w => (add w.1 (kind (item rid a)), u a v w.2)) _ step
    (fun a b v w e h => ⟨h.1, fun m => m.elim (fun e' => e (name_one rid (inj e')).symm) h.2⟩) (W, V) fun a => ⟨hk, new a⟩]
  refine congrArg (PMF.map · _) (funext fun v => ?_)
  rw [foldl_add (fun a => kind (item rid a)) fun a => u a (v a)]
  simp only [List.mem_finRange, true_and]
theorem touchR_law (c : F.Copy C C') (rid : F.Dg) (W : Desk F.R) (V : Vault p) (new : c.rounds rid = none) (hk : W.book.key ≠ none)
    (fresh : ∀ y ∈ items rid, y ∉ W.book.made) : let k := under c.func rid
    fixed g (serveWire Cs cap key (c.touch rid) (W, V)) = ((do
      let n ← each p.most fun a => nonceDraw key.2 (spread (C' := C') fun U => (k U).1.r a)
      let w ← each p.most fun a => kitDraw (spread (C' := C') fun U => (k U).1.mask a)
      pure (n, w, ← unif (F.Sources × F.Values), ← unif (F.Index → Fp))) : PMF _).map fun r =>
        let y := copied C' k r.1 r.2.1 r.2.2.1 r.2.2.2
        ({ c with rounds := update c.rounds rid (some y.1), func := renew c.func rid y.2 y.1 }, adds W (items rid), fill V rid r.1 r.2.1) := by
  intro k
  rw [serveWire_eq, Copy.touch, if_neg (by simp [new])]
  simp only [serve_seq, fixed_bind, serve_sample, serve_pure, fixed_map, fixed_sample, fixed_pure]
  rw [family Cs cap g key rid .attempt (fun _ _ => Item.attempt.inj) _ (fun a => nonceDraw key.2 (spread (C' := C') fun U => (k U).1.r a)) (·.reply)
    (fun a v V => { V with items := { V.items with nonces := update V.items.nonces (item rid a) v } }) (fun a w h => nonce_law Cs cap g key _ _ w h) W V hk
    fun a => fresh _ ⟨a, .inl rfl⟩, PMF.bind_map]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun n => ?_)
  simp only [comp]
  rw [family Cs cap g key rid .kit (fun _ _ => Item.kit.inj) _ (fun a => kitDraw (spread (C' := C') fun U => (k U).1.mask a))
    (fun v => (fun i => (v.known i).2, v.reply)) (fun a v V => { V with items := { V.items with kits := update V.items.kits (item rid a) v } }) (fun a w h => kit_law Cs cap g key _ _ w h) (adds W {z | ∃ a, z = .attempt (item rid a)}) _ hk
    fun a h => Or.elim h (fun ⟨_, e⟩ => nomatch e) (fresh _ ⟨a, .inr rfl⟩), PMF.bind_map]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  simp only [comp, PMF.bind_map]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun h => ?_)
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  show _ = (PMF.pure _).map _
  rw [PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
  · simp only [adds, items, Under']
    congr 2
    ext z; simp only [Set.mem_union, Set.mem_setOf_eq, exists_or]
    rw [← or_assoc, or_comm (a := ∃ a, z = Item.kit _)]
  · simp only [foldl_nonces, foldl_kits, foldl_all (name_one rid), fill]

end OutsideTables.Run.Touch
