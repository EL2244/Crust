import Ogive.Proof.Three.HideCalls
/-! # Three signers on the box of terms: honest code and public code -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
open scoped ENNReal
variable {Γ : Setting} {α : Type} {G : Tb Γ} {β β' : Books Γ} {e e' : Extra Γ} {s s' s'' : St Γ} {l : List (Hd Γ)} {A : Mat} {a : Rho × Mat}

/-! ## Changes that the books do not see -/
/-- The books hold no record of such a handle. -/
def Hd.Light : Hd Γ → Prop | cmt .. | shf .. | msk .. | bld .. => False | _ => True
variable (s s') in
/-- No new point of a Commit was called, only light handles were named, and none was unlocked. -/
structure Mild : Prop where
  later : s.Later s'
  commits : ∀ pid a K i sd, atH (.commit pid a K i sd) ∈ s'.asked → atH (.commit pid a K i sd) ∈ s.asked
  made : ∀ h ∈ s'.made, h ∈ s.made ∨ h.Light
  shut : ∀ h ∈ s.shut, h ∈ s'.shut
theorem Mild.refl : Mild s s := ⟨.refl s, fun _ _ _ _ _ => id, fun _ => .inl, fun _ => id⟩
theorem Mild.trans (x : Mild s s') (y : Mild s' s'') : Mild s s'' :=
  ⟨x.later.trans y.later, fun _ _ _ _ _ m => x.commits _ _ _ _ _ (y.commits _ _ _ _ _ m), fun h m => (y.made h m).elim (x.made h) .inr, fun h m => y.shut h (x.shut h m)⟩
theorem Still.mild (k : Still s s') : Mild s s' := ⟨k.later, fun _ _ _ _ _ m => k.asked ▸ m, fun _ m => .inl (k.made ▸ m), fun _ m => k.shut ▸ m⟩
theorem Entered.mild (k : Entered s s' l) (n : ∀ h ∈ l, h.Light) : Mild s s' :=
  ⟨k.later, fun _ _ _ _ _ m => k.asked ▸ m, fun h m => ((k.made h).1 m).imp_right (n h), fun h m => (k.shut h).2 (.inl m)⟩
theorem Asked.mild {z} (k : Asked G s s' z) (n : ∀ pid a K i sd, z ≠ atH (.commit pid a K i sd)) : Mild s s' :=
  ⟨k.later, fun _ _ _ _ _ m => (List.mem_cons.1 (k.asked ▸ m)).resolve_left (n _ _ _ _ _).symm, fun _ m => .inl (k.made ▸ m), fun _ m => k.shut ▸ m⟩
theorem Asked.has {z} (k : Asked G s s' z) : Has G s' z (G.pub z) := ⟨k.asked ▸ List.mem_cons_self .., rfl⟩
theorem filed_light {h : Hd Γ} (n : h.Light) : Filed β e h := by cases h <;> first | exact n.elim | trivial
theorem filed_mild (f : ∀ h ∈ s.made, Filed β e h) (k : Mild s s') : ∀ h ∈ s'.made, Filed β e h := fun h m => (k.made h m).elim (f h) filed_light
theorem WiredBlocks.mild (w : WiredBlocks G β e s) (k : Mild s s') : WiredBlocks G β e s' where
  sent i pid a K x m := ⟨k.later.made _ (w.sent i pid a K x m).1, (w.sent i pid a K x m).2⟩
  opens i pid a o P m m' := ⟨(w.opens i pid a o P m m').1.later k.later, fun l => k.later.noted _ ((w.opens i pid a o P m m').2 l)⟩
  unlocked pid a K i m n := w.unlocked pid a K i ((k.made _ m).resolve_right id) fun x => n (k.shut _ x)
  reads y m := (w.reads y m).later k.later
  read pid a K i sd m := w.read pid a K i sd (k.commits _ _ _ _ _ m)
  plan pid a K x P cm sum m m' m'' := by
    obtain ⟨pad, p, q⟩ := w.plan pid a K x P cm sum m m' m''
    exact ⟨pad, p, fun l => ⟨(q l).1, fun c sd y h => (q l).2 c sd y ⟨k.commits _ _ _ _ _ h.1, h.2⟩⟩⟩
theorem WiredLists.later (w : WiredLists G β e s a) (k : s.Later s') : WiredLists G β e s' a where
  lists y l x m m' := by obtain ⟨p, o, q, r⟩ := w.lists y l x m m'; exact ⟨p.later k, o, q.later k, r⟩
  digs y l x t z m m' m'' := by
    obtain ⟨p, d, q, r⟩ := w.digs y l x t z m m' m''
    refine ⟨p, d, q.later k, ?_⟩
    cases t
    · exact r.later k
    · obtain ⟨z', u, c, v, r⟩ := r; exact ⟨z', u, c, v, r.later k⟩
  pbs y t z m := (w.pbs y t z m).later k
  gave y z m := (w.gave y z m).later k
  lbs y c m := by obtain ⟨z, u, d, p, q⟩ := w.lbs y c m; exact ⟨z, u, d, p.later k, q.later k⟩
  masked i d c y l P m₁ m₂ m₃ m₄ := k.made _ (w.masked i d c y l P m₁ m₂ m₃ m₄)
theorem Inv.mild (i : Inv G β e s a) (g : Guard G β e s') (k : Mild s s') : Inv G β e s' a := ⟨g, filed_mild i.filed k, i.blocks.mild k, i.lists.later k.later⟩
theorem blocks_of (t : TidyBlocks β e) : Blocks β e where
  pools pid P m := (t.pools pid P m).1
  opens i pid a o m := by
    obtain ⟨x, -, m, -⟩ := t.opens i pid a o m; obtain ⟨P, p, q, -⟩ := t.sent _ _ _ _ _ m; exact ⟨P, p, q⟩
  contents := t.contents
  planned pid a P K cm sum m c := by
    obtain ⟨⟨K', w⟩, p⟩ := Option.isSome_iff_exists.1 (t.planned pid a P K cm sum m c)
    obtain ⟨-, P', m', cm', sum', c'⟩ := t.plan _ _ _ _ p
    obtain rfl : P = P' := Option.mem_unique m m'
    have h := (hidden_iff _ _).1 (hidden_last (t.pools pid P m).1)
    obtain ⟨o, x, rfl, -⟩ := c _ h.1; obtain ⟨o', x', rfl, -⟩ := c' _ h.1
    exact ⟨w, Option.mem_unique x x' ▸ p⟩
/-- After light handles were named, each shut handle still has its reason. -/
theorem Guard.entered (g : Guard G β e s) (c : Core G β e s') (k : Entered s s' l) (n : ∀ h ∈ l, Hid e h) : Guard G β e s' :=
  c.guard fun h m => ((k.shut h).1 m).elim (fun m => (g.shut h m).2) fun m => n h m.1
theorem Guard.still (g : Guard G β e s) (c : Core G β e s') (k : Still s s') : Guard G β e s' := c.guard fun h m => (g.shut h (k.shut ▸ m)).2

/-! ## Handles that are always good -/
theorem good_key (X pid) : Good β e (.key X pid) := ⟨trivial, fun k => ⟨k, nofun⟩, fun _ m => (m rfl).elim⟩
theorem good_str {pid X x} (n : Γ.u ∉ X) : Good β e (.str pid X x) := ⟨fun c => (n c).elim, fun c => (n c).elim, fun _ _ _ f _ => price_str f n⟩
theorem good_half (pid X d j) : Good β e (.str pid X (.half d j)) :=
  ⟨fun _ => ⟨d, j, rfl⟩, fun k => ⟨.inl k, List.forall_mem_singleton.2 k⟩, fun n _ _ f _ => price_str f n⟩
theorem good_seal (l m lb) : Good β e (.seal l m lb) := ⟨trivial, fun k => ⟨.inl k, nofun⟩, fun _ m => (m rfl).elim⟩
theorem good_gate (l m ct) : Good β e (.gate l m ct) := ⟨trivial, fun k => ⟨.inl k, nofun⟩, fun _ m => (m rfl).elim⟩
theorem good_tok (pid a K i) : Good β e (.tok pid a K i) := ⟨trivial, fun _ => ⟨trivial, nofun⟩, fun _ m => (m rfl).elim⟩
theorem good_sd {pid a K i} (n : i ≠ Γ.u) : Good β e (.sd pid a K i) := ⟨n, False.elim, fun _ m => (m rfl).elim⟩
theorem good_toss (pid) : Good β e (.toss pid) := ⟨trivial, False.elim, fun _ m => (m rfl).elim⟩
theorem good_cmn {X pid} (n : Γ.u ∉ X) : Good β e (.cmn X pid) := ⟨n, False.elim, fun _ m => (m rfl).elim⟩
/-- Names light handles that may stay shut. -/
theorem run_light (g : Guard G β e s) (k : ∀ h ∈ l, Good β e h ∧ h.Light ∧ Hid e h) (o : Ordered s.made l) :
    Run G (enter l) s fun _ s' => Guard G β e s' ∧ Mild s s' ∧ Entered s s' l :=
  (run_enter g.core (fun h m => .inr (k h m).1) o (lean_named g.lean fun h m => by have := (k h m).2.1; cases h <;> first | exact this | trivial)).mono
    fun _ _ _ _ ⟨c, x⟩ => ⟨g.entered c x fun h m => (k h m).2.2, x.mild fun h m => (k h m).2.1, x⟩
/-- The keys and halves of a list. -/
theorem run_halves (g : Guard G β e s) (pid S d₁) : Run G (enter (groupKeys pid S ++ Hd.halves pid S d₁)) s fun _ s' =>
    Guard G β e s' ∧ Mild s s' ∧ Entered s s' (groupKeys pid S ++ Hd.halves pid S d₁) := by
  refine run_light g (fun h m => ?_) (Ordered.append (ordered_of fun h m => ?_) fun h m => ?_) <;>
    simp only [groupKeys, Hd.halves, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at m
  · rcases m with ⟨_, -, rfl⟩ | ⟨_, -, rfl | rfl⟩
    exacts [⟨good_key .., trivial, trivial⟩, ⟨good_half .., trivial, trivial⟩, ⟨good_half .., trivial, trivial⟩]
  · obtain ⟨_, -, rfl⟩ := m; nofun
  · obtain ⟨x, -, rfl | rfl⟩ := m <;> exact List.forall_mem_singleton.2 (.inr (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩))

/-! ## Code -/
variable (β e) in
/-- The calls that honest code may make. -/
def May : Ora .three Γ → Prop
  | .inr (.inl (.stream _ pid X x)) => Γ.u ∈ X ∨ Open β e (.str pid X x) | .inr (.inl (.commit ..)) => False | .inr (.inr (.pool ..)) => True
  | .inr (.inr (.seal l m lb)) => Open β e (.seal l m lb) | z => Tame (.ora z)
/-- The calls that public code may make, but for those at points of Commit. -/
def MayPub (z : Ora .three Γ) : Prop := Tame (.ora z) ∧ ∀ pid a K i sd, z ≠ pt (.commit pid a K i sd)
variable (g : Guard G β e s) (bl : Blocks β e)
include g bl
theorem run_pub {z : Ora .three Γ} (m : MayPub z) : Run G (ask (.ora z)) s fun y s' => y = G.pub (.ora z) ∧ Guard G β e s' ∧ Mild s s' ∧ .ora z ∈ s'.asked :=
  (run_ask g bl m.1).mono fun _ _ _ _ ⟨x, y, k⟩ => ⟨x, y, k.mild fun _ _ _ _ _ c => m.2 _ _ _ _ _ (Cell.ora.inj c), k.has.1⟩
theorem run_lookX {z : Ora .three Γ} (m : May β e z) : Run G (lookX z) s fun y s' => y = inner G A z ∧ Guard G β e s' ∧ Mild s s' := by
  have get {h : Hd Γ} {l : List (Hd Γ)} (k : ∀ h ∈ l, Good β e h ∧ h.Light ∧ Hid e h) (o : Ordered s.made l) (mem : h ∈ l) (op : Open β e h) :
      Run G (enter l >>= fun _ => fetch h) s fun y s' => y = vl G h ∧ Guard G β e s' ∧ Mild s s' :=
    run_bind (run_light g k o) fun _ _ _ _ ⟨g', x, y⟩ => (run_fetch g'.core ((y.made h).2 (.inr mem)) op).mono
      fun _ _ _ _ ⟨p, c, r⟩ => ⟨p, g'.still c r, x.trans r.mild⟩
  unfold lookX; split
  · rename_i key pid X x
    refine run_ite (fun c => (run_pub g bl (z := pt (.stream key pid X x)) ⟨trivial, nofun⟩).mono fun _ _ _ _ k => ⟨?_, k.2.1, k.2.2.1⟩) fun c =>
      (get (h := .str pid X x) (by simp [good_key, good_str c, Hd.Light, Hid]) (by simp [Ordered, Hd.needs]) (by simp) (m.resolve_left c)).mono fun _ _ _ _ k => ⟨?_, k.2⟩
    · rw [inner_stream, if_pos c]; exact k.1
    · rw [inner_stream, if_neg c]; exact k.1.trans (val_str ..)
  · rename_i X pid
    refine run_ite (fun c => (run_pub g bl (z := ky (.pool X pid)) ⟨c, nofun⟩).mono fun _ _ _ _ k => ⟨?_, k.2.1, k.2.2.1⟩) fun c => run_pure fun _ _ => ⟨?_, g, .refl⟩
    · rw [inner_pool, if_pos c]; exact k.1
    · rw [inner_pool, if_neg c]
  · rename_i x y lb
    exact (get (h := .seal x y lb) (by simp [good_seal, Hd.Light, Hid]) (by simp [Ordered, Hd.needs]) (by simp) m).mono fun _ _ _ _ k => ⟨k.1.trans (val_seal ..), k.2⟩
  · rename_i n₁ n₂ n₃
    have t : MayPub z := by
      refine ⟨?_, fun _ _ _ _ _ c => by subst c; exact m⟩
      unfold May at m; split at m
      exacts [(n₁ _ _ _ _ rfl).elim, m.elim, (n₂ _ _ rfl).elim, (n₃ _ _ _ rfl).elim, m]
    exact (run_pub g bl t).mono fun _ _ _ _ k => ⟨k.1.trans (inner_other G A n₁ n₂).symm, k.2.1, k.2.2.1⟩
/-- **Honest code.** -/
theorem run_run {p : Three.Code Γ α} (m : Only (May β e) p) : Run G ((run p).via tr) s fun y s' => y = Hop.eval (inner G A) p ∧ Guard G β e s' ∧ Mild s s' := by
  rw [via_run]
  induction p generalizing s with
  | ret y => exact run_pure fun _ _ => ⟨rfl, g, .refl⟩
  | draw q k ih => exact m.elim
  | ask z k ih =>
    refine run_bind (run_lookX (A := A) g bl m.1) ?_
    rintro _ s' - - ⟨rfl, g', x⟩
    exact (ih _ g' (m.2 _)).mono fun _ _ _ _ r => ⟨r.1, r.2.1, x.trans r.2.2⟩
/-- **Public code.** -/
theorem run_open {p : Three.Code Γ α} (m : Only MayPub p) : Run G ((open' p).via tr) s fun y s' =>
    y = Hop.eval (outer G) p ∧ Guard G β e s' ∧ Mild s s' ∧ ∀ z ∈ Hop.asked (outer G) p, .ora z ∈ s'.asked := by
  rw [via_open]
  induction p generalizing s with
  | ret y => exact run_pure fun _ _ => ⟨rfl, g, .refl, nofun⟩
  | draw q k ih => exact m.elim
  | ask z k ih =>
    refine run_bind (run_pub g bl m.1) ?_
    rintro _ s' - - ⟨rfl, g', x, y⟩
    refine (ih _ g' (m.2 _)).mono fun _ _ _ _ r => ⟨r.1, r.2.1, x.trans r.2.2.1, fun z' c => ?_⟩
    rcases List.mem_append.1 c with c | c
    exacts [r.2.2.2 z' c, List.mem_singleton.1 c ▸ r.2.2.1.later.asked _ y]
/-- One call of the hash with names by honest code, at a point of no stream and no Commit. -/
theorem run_H (x : Point .three Γ) (n : ∀ k pid X y, x ≠ .stream k pid X y) (n' : ∀ pid a K i sd, x ≠ .commit pid a K i sd) :
    Run G ((run (H x)).via tr) s fun y s' => Has G s' (atH x) y ∧ Guard G β e s' ∧ Mild s s' := by
  have : (run (H x)).via tr = ask (atH x) := by
    rw [via_run, H, Common.via_call]
    cases x <;> first | rfl | exact (n _ _ _ _ rfl).elim
  rw [this]
  exact (run_pub g bl (z := pt x) ⟨by cases x <;> trivial, fun _ _ _ _ _ c => n' _ _ _ _ _ (Sum.inl.inj (Sum.inr.inj c))⟩).mono
    fun _ _ _ _ k => ⟨⟨k.2.2.2, k.1.symm⟩, k.2.1, k.2.2.1⟩
end Ogive.Three.Proof.Hide
