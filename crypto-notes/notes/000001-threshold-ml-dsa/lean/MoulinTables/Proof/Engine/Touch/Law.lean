import MoulinTables.Proof.Engine.Relation
import Common.KeyOnly.Proof.Fixed

/-! # What both sides draw when a name first appears -/
noncomputable section
namespace MoulinTables.Run.Touch
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over

section General
variable {Q Z σ β γ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z)
theorem each_pure : ∀ {n : ℕ} (k : Fin n → Prog Z V β) (v : Fin n → β), (∀ a, fixed g (k a) = .pure (v a)) → fixed g (each n k) = .pure v
  | 0, _, v, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, k, v, e => by
    rw [each, fixed_bind, e, PMF.pure_bind, fixed_bind, each_pure _ (fun i => v i.succ) fun i => e _, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
/-- Calls that each draw one value and change a part of the state of their own. -/
theorem each_serve (h : (x : Q) → σ → Prog Z V (R x × σ)) (out : γ → β) : ∀ {n : ℕ} (k : Fin n → Prog Q R β) (d : Fin n → PMF γ)
    (upd : Fin n → γ → σ → σ) (I : Fin n → σ → Prop),
    (∀ a w, I a w → fixed g ((k a).serve h w) = (d a).map fun v => (out v, upd a v w)) → (∀ a b v w, a ≠ b → I b w → I b (upd a v w)) →
    ∀ w, (∀ a, I a w) → fixed g ((each n k).serve h w) =
      (each n d).map fun v => (fun a => out (v a), (List.finRange n).foldl (fun w a => upd a (v a) w) w)
  | 0, _, _, _, _, _, _, w, _ => by
    show PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map]; exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | n + 1, k, d, upd, I, step, keep, w, hw => by
    rw [each, each, serve_seq, fixed_bind, step _ _ (hw 0), PMF.bind_map]
    show _ = ((d 0).bind _).map _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    simp only [comp, serve_seq, serve_pure, fixed_bind, fixed_pure]
    rw [each_serve h out (fun i => k i.succ) (fun i => d i.succ) (fun i => upd i.succ) (fun i => I i.succ) (fun a => step a.succ)
      (fun a b v w e => keep _ _ v w fun e' => e (Fin.succ_injective _ e')) _ fun a => keep _ _ _ _ (Fin.succ_ne_zero a).symm (hw _), PMF.bind_map]
    show _ = (PMF.bind _ _).map _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    show PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map, List.finRange_succ, List.foldl_cons, List.foldl_map]
    refine congrArg PMF.pure (Prod.ext (funext fun a => ?_) rfl)
    refine Fin.cases rfl (fun _ => rfl) a
/-- A function with new values at the names `nm a`. -/
def setAt {ι : Type} (nm : ι → ℕ) (v : ι → β) (f : ℕ → β) : ℕ → β := fun m => if h : ∃ a, m = nm a then v h.choose else f m
theorem setAt_at {ι : Type} {nm : ι → ℕ} (i : Injective nm) (v : ι → β) (f) (a : ι) : setAt nm v f (nm a) = v a := by
  have h : ∃ b, nm a = nm b := ⟨a, rfl⟩
  rw [setAt, dif_pos h, ← i h.choose_spec]
theorem setAt_off {ι : Type} {nm : ι → ℕ} (v : ι → β) (f) {m : ℕ} (h : ∀ a, m ≠ nm a) : setAt nm v f m = f m :=
  dif_neg fun ⟨a, e⟩ => h a e
theorem foldl_update {ι : Type} {nm : ι → ℕ} (i : Injective nm) (v : ι → β) (m : ℕ) : ∀ (l : List ι) (f : ℕ → β),
    l.foldl (fun f a => update f (nm a) (v a)) f m = if ∃ a ∈ l, m = nm a then setAt nm v f m else f m
  | [], f => by simp
  | a :: l, f => by
    rw [List.foldl_cons, foldl_update i v m l]
    by_cases h : ∃ b, m = nm b
    · obtain ⟨b, rfl⟩ := h
      simp only [setAt_at i, i.eq_iff, List.mem_cons, exists_eq_or_imp]
      by_cases e : b = a
      · subst e; simp
      · simp only [e, false_or, update_of_ne (i.ne e)]
    · have h' : ∀ b, m ≠ nm b := fun b e => h ⟨b, e⟩
      simp [h', update_of_ne (h' a)]
theorem foldl_all {n : ℕ} {nm : Fin n → ℕ} (i : Injective nm) (v : Fin n → β) (f : ℕ → β) :
    (List.finRange n).foldl (fun f a => update f (nm a) (v a)) f = setAt nm v f := funext fun m => by
  rw [foldl_update i]
  split_ifs with h
  · rfl
  · exact (setAt_off v f fun a e => h ⟨a, List.mem_finRange a, e⟩).symm
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (g : (z : Z F C C') → ZV F C C' z)
theorem name_inj {rid rid' : F.Dg} {a a' : F.Index} (e : F.name rid a = F.name rid' a') : rid = rid' ∧ a = a' := by
  have m : 0 < F.most := a.pos
  have e1 := congrArg (· % F.most) e; have e2 := congrArg (· / F.most) e
  simp only [Frame.name, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at e1
  simp only [Frame.name, Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ m, Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt a'.2, zero_add] at e2
  exact ⟨(Fintype.equivFin _).injective (Fin.ext e2), Fin.ext e1⟩
theorem name_one (rid : F.Dg) : Injective (F.name rid) := fun _ _ e => (name_inj e).2

/-- The functionality with new streams under a name. -/
def renew (f : (F.setting C C').Func) (rid : F.Dg) (h : F.Sources × F.Values) (υ : F.Rounds) : (F.setting C C').Func :=
  { f with hid := update f.hid rid h, known := f.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) }
theorem touchL_law (s : Left F C C') (rid : F.Dg) (new : s.2.2 rid = none) : fixed g (touchL s rid) =
    ((do pure (← unif (F.Sources × F.Values), ← unif F.Rounds)) : PMF _).map fun l => (s.1, renew s.2.1 rid (keyed C' (under s.2.1 rid)
      (fun a => g (.inr (.coinKeys (F.name rid a)))) (fun a => g (.inr (.kitKeys (F.name rid a)))) l.1) l.2, update s.2.2 rid (some l.2)) := by
  rw [touchL, if_neg (by simp [new]), fixed_bind, each_pure g _ (fun a => g (.inr (.coinKeys (F.name rid a)))) fun _ => rfl, PMF.pure_bind,
    fixed_bind, each_pure g _ (fun a => g (.inr (.kitKeys (F.name rid a)))) fun _ => rfl, PMF.pure_bind]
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
  | .inl (.inr x), w => (moveBy C C'.1 N key x w).via fun | .inl z => hashed z | .inr z => look z
  | .inr z, w => (·, w) <$> port (call z)
theorem serveWire_eq {α : Type} (key : Key) (x : F.Relay C C' α) (w) : serveWire N key x w = x.serve (wireCode N key) w := rfl

variable (key : Key)
theorem nonce_law (n : Name) (k) (w : Desk F.R × Vault p) (h : w.1.book.key ≠ none ∧ .attempt n ∉ w.1.book.made) :
    fixed g ((((·.getD 0) <$> ideal' (.nonce n k) : F.Relay C C' (Fin 256 → Short))).serve (wireCode N key) w) = (nonceDraw key.2 k).map fun v =>
      (v.reply, add w.1 (.attempt n), { w.2 with nonces := update w.2.nonces n v }) := by
  obtain ⟨W, V⟩ := w
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  have hm : .attempt n ∉ W.book.made := h.2
  dsimp only at hk
  simp only [ideal', Frame.relay, serve_map, serve_call, wireCode, moveBy, Desk.Admits, if_true, booked, Book.step, hk, Book.act, hm, if_false,
    vault, Stays, via_bind, via_map, via_sample, via_pure, fixed_map, fixed_bind, fixed_sample, Vault.answer, Desk.note, fixed_pure]
  simp only [nonceDraw, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [add, hk, Option.getD_some]
theorem kit_law (n : Name) (k) (w : Desk F.R × Vault p) (h : w.1.book.key ≠ none ∧ .kit n ∉ w.1.book.made) :
    fixed g ((((·.getD 0) <$> ideal' (.kit n k) : F.Relay C C' ((Fin p.seeds → Fp) × Dial))).serve (wireCode N key) w) = (kitDraw k).map fun v =>
      ((fun i => (v.known i).2, v.reply), add w.1 (.kit n), { w.2 with kits := update w.2.kits n v }) := by
  obtain ⟨W, V⟩ := w
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  have hm : .kit n ∉ W.book.made := h.2
  dsimp only at hk
  simp only [ideal', Frame.relay, serve_map, serve_call, wireCode, moveBy, Desk.Admits, if_true, booked, Book.step, hk, Book.act, hm, if_false,
    vault, Stays, via_bind, via_map, via_sample, via_pure, fixed_map, fixed_bind, fixed_sample, Vault.answer, Desk.note, fixed_pure]
  simp only [kitDraw, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [add, hk, Option.getD_some]
theorem coin_law (n : Name) (w : Desk F.R × Vault p) (h : w.1.book.key ≠ none ∧ .coin n ∉ w.1.book.made) :
    fixed g ((ideal' (.coin n) : F.Relay C C' Unit).serve (wireCode N key) w) = (unif Toss).map fun v =>
      ((), add w.1 (.coin n), { w.2 with coins := update w.2.coins n v }) := by
  obtain ⟨W, V⟩ := w
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  have hm : .coin n ∉ W.book.made := h.2
  dsimp only at hk
  simp only [ideal', Frame.relay, serve_map, serve_call, wireCode, moveBy, Desk.Admits, if_true, booked, Book.step, hk, Book.act, hm, if_false,
    vault, Stays, via_bind, via_map, via_sample, via_pure, fixed_map, fixed_bind, fixed_sample, Vault.answer, Desk.note, fixed_pure]
  simp only [bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, comp_def]
  simp only [add, hk]
  rfl

/-- The items under a name. -/
def batch (rid : F.Dg) : Set Item := {y | ∃ a, Under' y rid a}
/-- The vault with the items under a name. -/
def fill (V : Vault p) (rid : F.Dg) (n : F.Index → Nonce p.seeds) (w : F.Index → Kit p.seeds) (c : F.Index → Toss) : Vault p :=
  { V with nonces := setAt (F.name rid) n V.nonces, kits := setAt (F.name rid) w V.kits, coins := setAt (F.name rid) c V.coins }
theorem foldl_nonces {ι : Type} (nm : ι → ℕ) (v : ι → Nonce p.seeds) : ∀ (l : List ι) (V : Vault p),
    l.foldl (fun V a => { V with nonces := update V.nonces (nm a) (v a) }) V = { V with nonces := l.foldl (fun f a => update f (nm a) (v a)) V.nonces }
  | [], _ => rfl | _ :: l, _ => foldl_nonces nm v l _
theorem foldl_kits {ι : Type} (nm : ι → ℕ) (v : ι → Kit p.seeds) : ∀ (l : List ι) (V : Vault p),
    l.foldl (fun V a => { V with kits := update V.kits (nm a) (v a) }) V = { V with kits := l.foldl (fun f a => update f (nm a) (v a)) V.kits }
  | [], _ => rfl | _ :: l, _ => foldl_kits nm v l _
theorem foldl_coins {ι : Type} (nm : ι → ℕ) (v : ι → Toss) : ∀ (l : List ι) (V : Vault p),
    l.foldl (fun V a => { V with coins := update V.coins (nm a) (v a) }) V = { V with coins := l.foldl (fun f a => update f (nm a) (v a)) V.coins }
  | [], _ => rfl | _ :: l, _ => foldl_coins nm v l _
/-- One family of calls, under the names of a batch. -/
theorem family {β γ : Type} (rid : F.Dg) (item : Name → Item) (inj : Injective item) (k : F.Index → F.Relay C C' β) (d : F.Index → PMF γ) (out : γ → β)
    (u : F.Index → γ → Vault p → Vault p) (step : ∀ a w, w.1.book.key ≠ none ∧ item (F.name rid a) ∉ w.1.book.made →
      fixed g ((k a).serve (wireCode N key) w) = (d a).map fun v => (out v, add w.1 (item (F.name rid a)), u a v w.2))
    (W : Desk F.R) (V : Vault p) (hk : W.book.key ≠ none) (new : ∀ a, item (F.name rid a) ∉ W.book.made) :
    fixed g ((each F.most k).serve (wireCode N key) (W, V)) = (each F.most d).map fun v => (fun a => out (v a),
      adds W {z | ∃ a, z = item (F.name rid a)}, (List.finRange F.most).foldl (fun V a => u a (v a) V) V) := by
  rw [each_serve g _ out k d (fun a v w => (add w.1 (item (F.name rid a)), u a v w.2)) _ step
    (fun a b v w e h => ⟨h.1, fun m => m.elim (fun e' => e (name_one rid (inj e')).symm) h.2⟩) (W, V) fun a => ⟨hk, new a⟩]
  refine congrArg (PMF.map · _) (funext fun v => ?_)
  rw [foldl_add (fun a => item (F.name rid a)) fun a => u a (v a)]
  simp only [List.mem_finRange, true_and]
theorem touchR_law (c : F.Copy C C') (rid : F.Dg) (W : Desk F.R) (V : Vault p) (new : c.rounds rid = none) (hk : W.book.key ≠ none)
    (fresh : ∀ y ∈ batch rid, y ∉ W.book.made) : let k := under c.func rid
    fixed g (serveWire N key (c.touch rid) (W, V)) = ((do
      let n ← each F.most fun a => nonceDraw key.2 (spread (C' := C') fun U => (k U).1.r a)
      let w ← each F.most fun a => kitDraw (spread (C' := C') fun U => (k U).1.mask a)
      let t ← each F.most fun _ => unif Toss
      pure (n, w, t, ← unif (F.Sources × F.Values), ← unif (F.Index → Fp))) : PMF _).map fun r =>
        let y := copied C' k r.1 r.2.1 r.2.2.2.1 r.2.2.2.2
        ({ c with rounds := update c.rounds rid (some y.1), func := renew c.func rid y.2 y.1 }, adds W (batch rid), fill V rid r.1 r.2.1 r.2.2.1) := by
  intro k
  rw [serveWire_eq, Copy.touch, if_neg (by simp [new])]
  simp only [serve_seq, fixed_bind, serve_sample, serve_pure, fixed_map, fixed_sample, fixed_pure]
  rw [family N g key rid .attempt (fun _ _ => Item.attempt.inj) _ (fun a => nonceDraw key.2 (spread (C' := C') fun U => (k U).1.r a)) (·.reply)
    (fun a v V => { V with nonces := update V.nonces (F.name rid a) v }) (fun a w h => nonce_law N g key _ _ w h) W V hk
    fun a => fresh _ ⟨a, .inl rfl⟩, PMF.bind_map]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun n => ?_)
  simp only [comp]
  rw [family N g key rid .kit (fun _ _ => Item.kit.inj) _ (fun a => kitDraw (spread (C' := C') fun U => (k U).1.mask a))
    (fun v => (fun i => (v.known i).2, v.reply)) (fun a v V => { V with kits := update V.kits (F.name rid a) v }) (fun a w h => kit_law N g key _ _ w h) (adds W {z | ∃ a, z = .attempt (F.name rid a)}) _ hk
    fun a h => Or.elim h (fun ⟨_, e⟩ => nomatch e) (fresh _ ⟨a, .inr (.inl rfl)⟩), PMF.bind_map]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  simp only [comp]
  rw [family N g key rid .coin (fun _ _ => Item.coin.inj) _ (fun _ => unif Toss) (fun _ => ())
    (fun a v V => { V with coins := update V.coins (F.name rid a) v }) (fun a w h => coin_law N g key _ w h) (adds (adds W {z | ∃ a, z = .attempt (F.name rid a)}) {z | ∃ a, z = .kit (F.name rid a)}) _ hk
    fun a h => Or.elim h (fun ⟨_, e⟩ => nomatch e) fun h => Or.elim h (fun ⟨_, e⟩ => nomatch e) (fresh _ ⟨a, .inr (.inr rfl)⟩), PMF.bind_map]
  show _ = (PMF.bind _ _).map _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun t => ?_)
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
  · simp only [adds, batch, Under']
    congr 2
    ext z; simp only [Set.mem_union, Set.mem_setOf_eq, exists_or]
    rw [← or_assoc, ← or_assoc, or_comm (a := ∃ a, z = Item.coin _), or_comm (b := ∃ a, z = Item.attempt _)]
  · simp only [foldl_nonces, foldl_kits, foldl_coins, foldl_all (name_one rid), fill]

end MoulinTables.Run.Touch
