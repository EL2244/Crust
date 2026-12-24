import NistP.GoSmall.Check.Pieces
import NistP.GoSmall.Asm.Turns
import NistP.Arith.Link
/-! # Functions on elements with limbs between bounds -/
namespace NistP.GoSmall.Asm
open Isa NistP.Arith NistP.Word

def pick (x : List W) (l : List ℕ) : List W := l.map (x.getD · 0)

theorem calls_eval (F : Calls) (σ : ℕ → W) (k : ℕ) : ∀ (l : List Piece) (n : ℕ), Sat F σ n (calls n l).1 →
    (calls n l).2.map (·.eval σ) = l.flatMap fun c => pick (F.fn c.id (c.ins.flatten.map σ)) (List.range c.out.length)
  | [], _, _ => rfl
  | c :: r, n, h => by
    rw [calls, List.map_append, calls_eval F σ k r (n + c.out.length) h.2, List.flatMap_cons]
    congr 1
    rw [List.map_map, List.range'_eq_map_range, List.map_map]
    exact List.map_congr_left fun j hj => (h.1 j (List.mem_range.1 hj)).trans (by simp [List.map_map, Function.comp_def, Atom.eval])

theorem calls_wf {k} : ∀ (l : List Piece) (n : ℕ), k ≤ n → l.all (·.ins.flatten.all (· < k)) → wfBody n (calls n l).1
  | [], _, _, _ => rfl
  | c :: r, n, h, a => by
    simp only [List.all_cons, Bool.and_eq_true] at a
    simp only [calls, wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true]
    exact ⟨List.all_eq_true.2 fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; simpa [Atom.lt] using (of_decide_eq_true (List.all_eq_true.1 a.1 i hi)).trans_le h, calls_wf r _ (by omega) a.2⟩

theorem flat_inj {α β} (f g : α → List β) : ∀ (l : List α) {a b}, (∀ c ∈ l, (f c).length = (g c).length) → l.flatMap f ++ a = l.flatMap g ++ b → (∀ c ∈ l, f c = g c) ∧ a = b
  | [], _, _, _, e => ⟨nofun, e⟩
  | c :: r, _, _, h, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (h c (.head _))
    have := flat_inj f g r (fun c m => h c (.tail _ m)) e2
    exact ⟨List.forall_mem_cons.2 ⟨e1, this.1⟩, this.2⟩

theorem cut_sound {F t l o keep f} (ht : Inlines F t) (h : cut t l o keep f) (x : List W) :
    (∀ c ∈ l.map (·.shift o), pick (f.eval F x) c.out = pick (F.fn c.id (c.ins.map (pick x)).flatten) (List.range c.out.length)) ∧ pick (f.eval F x) keep = pick x (keep.map (o + ·)) := by
  simp only [cut, Bool.and_eq_true] at h
  generalize keep.map (o + ·) = kept at h ⊢
  generalize l.map (·.shift o) = l at h ⊢
  have e := sameFn_sound ht h.2 x
  have inp := (wrap f.nIn l kept).nodes_in F x
  have := calls_eval F _ 0 l f.nIn ((wrap f.nIn l kept).nodes_sat F x (calls_wf l _ le_rfl h.1.1))
  rw [pick_eval, List.map_append, List.map_flatMap] at e
  simp only [Fn.eval] at e
  rw [show (wrap f.nIn l kept).outs = (calls f.nIn l).2 ++ kept.map .n from rfl, List.map_append, this] at e
  obtain ⟨a, b⟩ := flat_inj _ _ l (fun c _ => by simp [pick]) e
  refine ⟨fun c hc => (a c hc).trans ?_, b.trans ?_⟩
  · rw [show (c.ins.map (pick x)).flatten = pick x c.ins.flatten from (List.map_flatten ..).symm]
    exact congrArg (fun z => pick (F.fn c.id z) _) (List.map_congr_left fun i hi => inp i (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h.1.1 c hc) i hi)))
  · rw [List.map_map]; exact List.map_congr_left fun i hi => inp i (of_decide_eq_true (List.all_eq_true.1 h.1.2 i hi))

/-- From z to z', which agree from n on. -/
def Moves (F : Calls) (n : ℕ) (d : List Piece × List ℕ) (z z' : List W) : Prop :=
  (∀ c ∈ d.1, pick z' c.out = pick (F.fn c.id (c.ins.map (pick z)).flatten) (List.range c.out.length)) ∧ ∀ i, i ∈ d.2 ∨ n ≤ i → z'.getD i 0 = z.getD i 0
def Goes (F : Calls) (n : ℕ) : List (List Piece × List ℕ) → List W → List W → Prop
  | [], z, z' => z' = z
  | d :: ds, z, z' => ∃ y, Moves F n d z y ∧ Goes F n ds y z'
def Part (F : Calls) (o n : ℕ) (d : List Piece × List ℕ) (x y : List W) : Prop :=
  ∀ c a cols : List W, c.length = o → a.length = n → x = c ++ a ++ cols → Moves F n d (a ++ cols) (Turns.fit n y ++ cols)

theorem fit_get {n i} (y r : List W) (h : i < n) : (Turns.fit n y ++ r).getD i 0 = y.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [Turns.fit])]; simp [Turns.fit, h]
theorem far_get {a b r : List W} {i} (e : a.length = b.length) (h : a.length ≤ i) : (a ++ r).getD i 0 = (b ++ r).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right h, List.getElem?_append_right (e ▸ h), e]

theorem part_of {F t o n f} {d : List Piece × List ℕ} (ht : Inlines F t) (h : cut t d.1 o d.2 f) (b : (d.1.flatMap (·.out) ++ d.2).all (· < n)) (x) : Part F o n d x (f.eval F x) := by
  rintro c a cols rfl rfl rfl
  have ⟨h1, h2⟩ := cut_sound ht h (c ++ a ++ cols)
  have s (l : List ℕ) : pick (c ++ a ++ cols) (l.map (c.length + ·)) = pick (a ++ cols) l := by
    simp [pick, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  simp only [List.all_eq_true, List.mem_append, List.mem_flatMap, decide_eq_true_eq] at b
  refine ⟨fun k hk => ?_, fun i hi => ?_⟩
  · have := h1 _ (List.mem_map_of_mem hk)
    simp only [Piece.shift, List.map_map, Function.comp_def, s] at this
    exact (List.map_congr_left fun i hi => fit_get _ _ (b i (.inl ⟨k, hk, hi⟩))).trans this
  · rcases hi with hi | hi
    · rw [fit_get _ _ (b i (.inr hi))]; exact List.map_inj_left.1 (h2.trans (s _)) i hi
    · exact far_get (by simp [Turns.fit]) (by simpa [Turns.fit])

theorem goes_of {F o n cols} : ∀ (ds : List (List Piece × List ℕ)) {a b : List W}, a.length = n → Turns.Through o n cols (ds.map (Part F o n)) a b → Goes F n ds (a ++ cols) (b ++ cols) ∧ b.length = n
  | [], _, _, l, h => by cases h; exact ⟨rfl, l⟩
  | _ :: ds, _, _, l, ⟨c, _, hc, h, r⟩ => have := goes_of ds (by simp [Turns.fit]) r; ⟨⟨_, h c _ _ hc l rfl, this.1⟩, this.2⟩

theorem Moves.kept {F n d z z'} (h : Moves F n d z z') {l : List ℕ} (k : l.all fun i => d.2.contains i || n ≤ i) : pick z' l = pick z l :=
  List.map_congr_left fun i hi => h.2 i (by simpa using List.all_eq_true.1 k i hi)
theorem Moves.made {F n d z z'} (h : Moves F n d z z') (j : ℕ) {c} (e : d.1[j]? = some c) {g : List W → List W} (q : F.fn c.id = g) (l : ∀ x, (g x).length = c.out.length) :
    pick z' c.out = g (c.ins.map (pick z)).flatten := by
  rw [h.1 c (List.mem_of_getElem? e), q, ← l (c.ins.map (pick z)).flatten]
  exact List.ext_getElem (by simp [pick]) fun i h1 h2 => by simp [pick, List.getD_eq_getElem?_getD, h2]

def wsum (at' : List ℕ) (x : List W) : ℕ := ((at'.zip x).map fun e => 2 ^ e.1 * e.2.toNat).sum
def Inside {p : ℕ} (at' : List ℕ) (span : List (ℕ × ℕ)) (l : List W) (v : ZMod p) : Prop :=
  l.length = span.length ∧ (∀ e ∈ l.zip span, e.2.1 ≤ e.1.toNat ∧ e.1.toNat ≤ e.2.2) ∧ (wsum at' l : ZMod p) = v

variable {p : ℕ} {at' : List ℕ}

def within (a b : List (ℕ × ℕ)) : Bool := a.length == b.length && (a.zip b).all fun e => e.2.1 ≤ e.1.1 && e.1.2 ≤ e.2.2
theorem Inside.mono {a b l} {v : ZMod p} (w : Inside at' a l v) (h : within a b) : Inside at' b l v := by
  simp only [within, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨w.1.trans h.1, fun e he => ?_, w.2.2⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have n : i < l.length ∧ i < a.length ∧ i < b.length := by have := w.1; simp at hi; omega
  have u := w.2.1 (l[i]'n.1, a[i]'n.2.1) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  have v := h.2 (a[i]'n.2.1, b[i]'n.2.2) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  simp only [List.getElem_zip] at *; omega

/-- The side is these groups of places with their spans. -/
def sideIs (S : Side) (at' : List ℕ) (gs : List (List ℕ × List (ℕ × ℕ))) : Bool :=
  S == ⟨gs.flatMap fun g => (g.1.zip g.2).map fun e => (e.1, ⟨e.2.1, e.2.2⟩), [], gs.map fun g => (g.1.zip at').map fun e => (e.1, 2 ^ e.2), [], []⟩ &&
    gs.all fun g => g.1.length == g.2.length && (g.1.zip g.2).all fun e => e.1 < vbase && S.words.get e.1 == ⟨e.2.1, e.2.2⟩ && e.2.2 < 2 ^ 64

theorem dec_within {lo hi : ℕ} {w : W} (h : hi < 2 ^ 64) : dec lo w ≤ hi ∧ dec lo w = w.toNat ∨ ¬dec lo w ≤ hi ∧ ¬(lo ≤ w.toNat ∧ w.toNat ≤ hi) := by
  have := w.isLt; unfold dec; omega

theorem fe_sum {rs : Ranges} {x : List W} : ∀ (pos at' : List ℕ), (∀ i ∈ pos, rs.int x i = (x.getD i 0).toNat) →
    Fe.val rs x ((pos.zip at').map fun e => (e.1, 2 ^ e.2)) = wsum at' (pick x pos)
  | [], _, _ => by simp [Fe.val, wsum, pick]
  | _ :: _, [], _ => by simp [Fe.val, wsum]
  | i :: pos, a :: at', h => by
    have := fe_sum pos at' fun j hj => h j (.tail _ hj)
    simp only [List.zip_cons_cons, List.map_cons, Fe.val, this, h i (.head _), wsum, pick, List.sum_cons]
    push_cast; ring

theorem side_iff {S gs} (h : sideIs S at' gs) (x : List W) :
    (S.InRange x ↔ ∀ g ∈ gs, Inside (p := p) at' g.2 (pick x g.1) (wsum at' (pick x g.1))) ∧ (S.InRange x → S.res p x = gs.map fun g => (wsum at' (pick x g.1) : ZMod p)) := by
  simp only [sideIs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, k⟩ := h
  have one : ∀ g ∈ gs, ∀ z ∈ g.1.zip g.2, S.words.int x z.1 = dec z.2.1 (x.getD z.1 0) ∧ (S.words.get z.1).hi = z.2.2 := fun g hg z hz => by
    obtain ⟨⟨a, b⟩, -⟩ := (k g hg).2 z hz
    rw [Ranges.int_lt _ _ a, b]; exact ⟨rfl, rfl⟩
  have range : S.InRange x ↔ ∀ g ∈ gs, ∀ z ∈ g.1.zip g.2, dec z.2.1 (x.getD z.1 0) ≤ z.2.2 := by
    have w : ∀ a ∈ S.words, ∃ g ∈ gs, ∃ z ∈ g.1.zip g.2, z.1 = a.1 := by rw [e]; simp only [List.mem_flatMap, List.mem_map]; rintro _ ⟨g, hg, z, hz, rfl⟩; exact ⟨g, hg, z, hz, rfl⟩
    refine ⟨fun r g hg z hz => ?_, fun r => ⟨fun a ha => ?_, by rw [e]; nofun, by rw [e]; nofun, by rw [e]; nofun⟩⟩
    · have := r.1 (z.1, ⟨z.2.1, z.2.2⟩) (by rw [e]; exact List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hz⟩)
      rwa [(one g hg z hz).1, (one g hg z hz).2] at this
    · obtain ⟨g, hg, z, hz, q⟩ := w a ha
      rw [← q, (one g hg z hz).1, (one g hg z hz).2]; exact r g hg z hz
  refine ⟨range.trans (forall₂_congr fun g hg => ?_), fun r => ?_⟩
  · simp only [Inside, pick, List.length_map, (k g hg).1, List.zip_map_left, List.forall_mem_map, Prod.map, id, true_and, and_true]
    refine forall₂_congr fun z hz => ?_
    have := dec_within (lo := z.2.1) (w := x.getD z.1 0) ((k g hg).2 z hz).2
    have lo : (z.2.1 : ℤ) ≤ dec z.2.1 (x.getD z.1 0) := by unfold dec; omega
    omega
  · have el : S.elems = gs.map fun g => (g.1.zip at').map fun e => (e.1, 2 ^ e.2) := by rw [e]
    rw [Side.res, Side.vals, el, List.map_map, List.map_map]
    refine List.map_congr_left fun g hg => ?_
    simp only [Function.comp]
    rw [fe_sum g.1 at' fun i hi => ?_, Int.cast_natCast]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hz : (g.1[j], g.2[j]'((k g hg).1 ▸ hj)) ∈ g.1.zip g.2 := List.mem_iff_getElem.2 ⟨j, by have := (k g hg).1; simp; omega, by simp⟩
    have := dec_within (lo := (g.2[j]'((k g hg).1 ▸ hj)).1) (w := x.getD g.1[j] 0) ((k g hg).2 _ hz).2
    have b := range.1 r g hg _ hz
    rw [(one g hg _ hz).1]; dsimp only at *; omega

/-- Groups of places, one after the other from n on. -/
def places : ℕ → List (List (ℕ × ℕ)) → List (List ℕ × List (ℕ × ℕ))
  | _, [] => []
  | n, s :: r => (List.range' n s.length, s) :: places (n + s.length) r

theorem pick_places : ∀ (l : List (List W × List (ℕ × ℕ) × ZMod p)) (z : List W), (∀ a ∈ l, a.1.length = a.2.1.length) →
    (places z.length (l.map (·.2.1))).map (fun g => (pick (z ++ (l.map (·.1)).flatten) g.1, g.2)) = l.map fun a => (a.1, a.2.1)
  | [], _, _ => rfl
  | a :: l, z, h => by
    have := pick_places l (z ++ a.1) fun b m => h b (.tail _ m)
    simp only [List.length_append, List.append_assoc, h a (.head _)] at this
    simp only [List.map_cons, places, List.flatten_cons, this, List.cons.injEq, Prod.mk.injEq, and_true]
    rw [← h a (.head _)]
    refine List.ext_getElem (by simp [pick]) fun i h1 h2 => ?_
    simp only [pick, List.getElem_map, List.getElem_range', Nat.one_mul, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]; rfl

theorem inside {I O f P g o v} (h : Refines p I O f P g) (l : List (List W × List (ℕ × ℕ) × ZMod p)) (i : sideIs I at' (places 0 (l.map (·.2.1)))) (so : sideIs O at' (places 0 [o]))
    (len : (f (l.map (·.1)).flatten).length = o.length) (hl : ∀ a ∈ l, Inside at' a.2.1 a.1 a.2.2) (e : g (l.map (·.2.2)) = [v]) : Inside at' o (f (l.map (·.1)).flatten) v := by
  have q := pick_places l [] fun a m => (hl a m).1
  rw [List.nil_append, List.length_nil] at q
  generalize (l.map (·.1)).flatten = x at *
  have ri := ((side_iff (p := p) i x).1).2 fun z hz => by
    obtain ⟨a, m, e⟩ := List.mem_map.1 (q ▸ List.mem_map_of_mem (f := fun g : List ℕ × List (ℕ × ℕ) => (pick x g.1, g.2)) hz)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1, ← e2]; exact ⟨(hl a m).1, (hl a m).2.1, rfl⟩
  obtain ⟨-, ro, u⟩ := h x ri
  have vals : (places 0 (l.map (·.2.1))).map (fun g => (wsum at' (pick x g.1) : ZMod p)) = l.map (·.2.2) := by
    have := congrArg (List.map fun a => (wsum at' a.1 : ZMod p)) q
    simp only [List.map_map, Function.comp_def] at this
    exact this.trans (List.map_congr_left fun a m => (hl a m).2.2)
  rw [(side_iff i x).2 ri, (side_iff so _).2 ro, vals, e] at u
  have w := (side_iff (p := p) so _).1.1 ro _ (.head _)
  have s : pick (f x) (List.range' 0 o.length) = f x := List.ext_getElem (by simp [pick, len]) fun i h1 h2 => by simp [pick, List.getD_eq_getElem?_getD, h2]
  simp only [places, List.map, s, List.cons.injEq, and_true] at u w
  exact ⟨w.1, w.2.1, u⟩

theorem Inside.as {s x y} {v u : ZMod p} (h : Inside at' s x v) (a : y = x) (b : u = v) : Inside at' s y u := a ▸ b ▸ h

/-- For plain limbs. -/
theorem holds_iff {V : Trace.Vector} {c span x} {v : ZMod p} (k : V.limbs = .plain ∧ V.scale = 1 ∧ V.range c = span.map (fun e => ((e.1 : ℤ), (e.2 : ℤ))) ∧ span.length = V.planes) :
    V.Holds p c x v ↔ Inside V.bits span x v := by
  have s : ((V.bits.zip (x.map fun w => (w.toNat : ℤ))).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum = wsum V.bits x := by
    simp only [wsum, List.zip_map_right, List.map_map, Function.comp_def]
    induction V.bits.zip x <;> simp_all
  simp only [Trace.Vector.Holds, Trace.Vector.read, k.1, k.2.1, k.2.2.1, s, Inside, Nat.cast_one, one_mul, List.forall₂_map_left_iff, List.forall₂_map_right_iff, Nat.cast_le, ← k.2.2.2]
  rw [List.forall₂_iff_zip]
  exact ⟨fun h => ⟨h.1, fun e m => h.2.1.2 m, h.2.2⟩, fun h => ⟨h.1, ⟨h.1, fun m => h.2.1 _ m⟩, h.2.2⟩⟩

end NistP.GoSmall.Asm
