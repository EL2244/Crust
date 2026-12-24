import MoulinMajority.Sealed.Adaptive.Moves.Proof.NamingLists
/-! # Names: world false is the late game

Private cells under numbers stand for the cells under identifiers and draws. With unequal names a call meets one released name at most. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ}

/-! ## The cells that stand for each other -/
/-- No name owns the cell, now or later. -/
def Apart (l : Listing G) : Cell G → Prop
  | .streams rid a b => (l.lookup rid).isSome ∧ ¬ Within l rid (pairOf a b) | .bindKey .. | .bindSeed .. | .dither .. => False | _ => True
inductive Mate (G : Setup) (M : ℕ)
  | ora (z : Ora) | other (c : Cell G) | streams (k : Fin M) (rid : Dig) (a b : Party G) | bindKey (k : Fin M) (o rid : Dig) (p : Party G × Party G)
  | bindSeed (k : Fin M) (x : Sown G) (n : Dig) (c : Fin 64) | dither (k : Fin M) (x : Sown G) (rid salt : Dig) (c : Fin 64)
def Mate.left : Mate G M → (Cell G ⊕ Ora) ⊕ Handle G M × Rest G
  | ora z => .inl (.inr z) | other c => .inl (.inl c) | streams k _ a b => .inr (.inl (k, pairOf a b), .streams (nums none ∅ a b))
  | bindKey k _ rid p => .inr (.inl (k, p), .bindKey rid (nums none ∅ p.1 p.2))
  | bindSeed k x n c => .inr (.inr (k, x.i, c), .bindSeed n (G.point x.i) c)
  | dither k x rid salt c => .inr (.inr (k, x.i, c), .dither rid salt (G.point x.i) c)
def Mate.right : Mate G M → Cell G ⊕ Ora
  | ora z => .inr z | other c => .inl c | streams _ rid a b => .inl (.streams rid a b) | bindKey _ o rid p => .inl (.bindKey o rid p)
  | bindSeed _ x n c => .inl (.bindSeed { x with nonce := n } c) | dither _ x rid salt c => .inl (.dither { x with rid := rid } salt c)
def Mate.Holds (u : Pub G) : Mate G M → Prop
  | ora _ => True | other c => Apart u.listed c | streams k rid a b => u.rids[k.1]? = some rid ∧ Within u.listed rid (pairOf a b)
  | bindKey k o .. => u.rids[k.1]? = some o | bindSeed k x .. | dither k x .. => u.sown[k.1]? = some x
def Mates (M : ℕ) (u : Pub G) (z : (Cell G ⊕ Ora) ⊕ Handle G M × Rest G) (z' : Cell G ⊕ Ora) : Prop :=
  ∃ j : Mate G M, j.Holds u ∧ j.left = z ∧ j.right = z'
theorem mates_once {u : Pub G} (h : u.Sound) : Once (Wide G M) (Below₀ G) (Mates M u) := by
  have same {k k' : Fin M} {x y : Sown G} (a : u.sown[k.1]? = some x) (b : u.sown[k'.1]? = some y) (e : (x.i, x.s, x.th) = (y.i, y.s, y.th)) :
      x = y ∧ k = k' := by
    obtain rfl := h.apart x (List.mem_of_getElem? a) y (List.mem_of_getElem? b) e
    exact ⟨rfl, get_inj h.sown a b⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ ⟨j, a, rfl, rfl⟩ ⟨j', b, e, rfl⟩
    cases j <;> cases j' <;> simp only [Mate.left, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Rest.streams.injEq, Rest.bindKey.injEq,
      Rest.bindSeed.injEq, Rest.dither.injEq, reduceCtorEq, and_false] at e
    · rw [e]
    · rw [e]
    · rename_i a₁ b₁ _ _ a₂ b₂
      obtain ⟨⟨rfl, e₁⟩, e₂⟩ := e; cases a.1.symm.trans b.1
      have := (way_pair a₂ b₂).symm.trans ((congrArg₂ way e₁ e₂).trans (way_pair a₁ b₁))
      cases this; rfl
    · obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := e; cases a.symm.trans b; rfl
    · obtain ⟨⟨rfl, -⟩, rfl, -, rfl⟩ := e; cases a.symm.trans b; rfl
    · obtain ⟨⟨rfl, -⟩, rfl, rfl, -, rfl⟩ := e; cases a.symm.trans b; rfl
  · rintro _ _ _ ⟨j, a, rfl, rfl⟩ ⟨j', b, rfl, e⟩
    cases j <;> cases j' <;> simp only [Mate.right, Sum.inl.injEq, Sum.inr.injEq, Cell.streams.injEq, Cell.bindKey.injEq,
      Cell.bindSeed.injEq, Cell.dither.injEq, Sown.mk.injEq, reduceCtorEq] at e
    all_goals first
      | (subst e; first | rfl | exact absurd b.2 a.2 | exact False.elim a | exact absurd a.2 b.2 | exact False.elim b)
      | skip
    · obtain ⟨rfl, rfl, rfl⟩ := e; rw [get_inj h.rids a.1 b.1]
    · obtain ⟨rfl, rfl, rfl⟩ := e; rw [get_inj h.rids a b]
    · obtain ⟨⟨e₁, e₂, e₃, -, rfl⟩, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := same a b (by rw [e₁, e₂, e₃]); rfl
    · obtain ⟨⟨e₁, e₂, e₃, rfl, -⟩, rfl, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := same a b (by rw [e₁, e₂, e₃]); rfl
  · rintro _ _ ⟨j, -, rfl, rfl⟩; cases j <;> rfl
theorem mates_mono {u u' : Pub G} (a : ∀ (k : ℕ) x, u.rids[k]? = some x → u'.rids[k]? = some x)
    (b : ∀ (k : ℕ) x, u.sown[k]? = some x → u'.sown[k]? = some x) (c : ∀ r, (u.listed.lookup r).isSome → u'.listed.lookup r = u.listed.lookup r)
    (z z') : Mates M u z z' → Mates M u' z z' := by
  rintro ⟨j, h, e⟩
  refine ⟨j, ?_, e⟩
  cases j with
  | ora => exact h
  | other x =>
    cases x with
    | streams r a b => simp only [Mate.Holds, Apart, Within, c r h.1]; exact h
    | _ => exact h
  | streams k r x y => exact ⟨a _ _ h.1, by simp only [Within, c r h.2.some]; exact h.2⟩
  | bindKey => exact a _ _ h
  | bindSeed => exact b _ _ h
  | dither => exact b _ _ h
theorem rest_streams (a : Labels G) : (Rest.streams a).law = unif PairStreams := map_cast (A := PairStreams) rfl (by simp only [Rest.point, Spot.law])
theorem rest_key (r : Dig) (p : Labels G) : (Rest.bindKey r p).law = unif Bind := map_cast (A := Bind) rfl (by simp only [Rest.point, Spot.law])
theorem rest_seed (r : Dig) (i : ℕ) (c) : (Rest.bindSeed (G := G) r i c).law = unif Bind := map_cast (A := Bind) rfl (by simp only [Rest.point, Spot.law])
theorem rest_dither (r s : Dig) (i : ℕ) (c) : (Rest.dither (G := G) r s i c).law = unif Eight :=
  map_cast (A := Eight) rfl (by simp only [Rest.point, Spot.law])
theorem cell_dither (x : Sown G) (s c) : (Cell.dither x s c).law = unif Eight := by simp only [Cell.law]
theorem wide_own (z : Handle G M × Rest G) : wideLaw G M (.inr z) = z.2.law := rfl
theorem wide_low (z : Cell G ⊕ Ora) : wideLaw G M (.inl z) = law₀ G z := rfl
theorem below_cell (c : Cell G) : law₀ G (.inl c) = c.law := rfl
theorem mate_law (j : Mate G M) (e : Wide G M j.left = Below₀ G j.right) : (wideLaw G M j.left).map (cast e) = law₀ G j.right := by
  cases j with
  | ora z => exact map_cast (A := z.Ans) e (wide_low (M := M) (.inr z))
  | other c => exact map_cast (A := c.Ans) e (wide_low (M := M) (.inl c))
  | streams k rid a b => exact map_cast (A := PairStreams) e (((wide_own (_, _)).trans (rest_streams _)).trans (by simp only [Mate.right, below_cell, Cell.law]))
  | bindKey k o rid p => exact map_cast (A := Bind) e (((wide_own (_, _)).trans (rest_key rid _)).trans (by simp only [Mate.right, below_cell, Cell.law]))
  | bindSeed k x n c => exact map_cast (A := Bind) e (((wide_own (_, _)).trans (rest_seed n _ c)).trans (by simp only [Mate.right, below_cell, Cell.law]))
  | dither k x rid salt c =>
    have a := (wide_own (M := M) (.inr (k, x.i, c), .dither rid salt (G.point x.i) c)).trans (rest_dither rid salt _ c)
    have b := (below_cell (.dither { x with rid := rid } salt c)).trans (cell_dither { x with rid := rid } salt c)
    exact map_cast (A := Eight) e (a.trans b.symm)

/-! ## Released names -/
variable {f : Names G M} {u : Pub G} {w : Shelf G} (h : Like f u w)
include h
theorem Like.key (inj : Injective f) (P : Party G × Party G → Prop) (n : Dig) (r : Rest G) (hr : ∀ g : Handle G M, may g r ↔ ∃ k p, g = .inl (k, p) ∧ P p)
    (q : Dig × (Party G × Party G) × Dig → Bool) (hq : ∀ z, q z ↔ z.2.2 = n ∧ P z.2.1) :
    reader false (f, u) n r = none ∧ w.keys.find? q = none ∨
    ∃ k z, reader false (f, u) n r = some (.inl (k, z.2.1)) ∧ w.keys.find? q = some z ∧ u.rids[k.1]? = some z.1 ∧ P z.2.1 ∧ Within u.listed z.1 z.2.1 := by
  unfold reader
  by_cases e : ∃ g, u.Out g ∧ f g = n ∧ may g r
  · obtain ⟨o, a, m⟩ := e.choose_spec
    obtain ⟨k, p, b, t⟩ := (hr _).1 m
    rw [dif_pos e, b]; rw [b] at o a
    obtain ⟨rid, c, d⟩ := o
    obtain ⟨n', m'⟩ := h.shown _ d
    obtain ⟨-, -, k', c', d'⟩ := h.keys _ m'
    cases get_inj h.sound.rids c c'
    obtain rfl : n' = n := d'.trans a
    cases o : w.keys.find? q with
    | none => exact absurd ((hq _).2 ⟨rfl, t⟩) (List.find?_eq_none.1 o _ m')
    | some z =>
      obtain ⟨-, s', k', c₁, d₁⟩ := h.keys _ (List.mem_of_find?_eq_some o)
      obtain ⟨v, v'⟩ := (hq _).1 (List.find?_some o)
      have := inj (a.trans (v.symm.trans d₁))
      exact .inr ⟨k', z, congrArg some this, rfl, c₁, v', s'⟩
  · refine .inl ⟨by rw [dif_neg e, dif_neg fun v => by cases v.1], List.find?_eq_none.2 fun z m v => e ?_⟩
    obtain ⟨a, -, k, c, d⟩ := h.keys z m
    obtain ⟨v, v'⟩ := (hq _).1 v
    exact ⟨.inl (k, z.2.1), ⟨_, c, a⟩, d.symm.trans v, (hr _).2 ⟨k, _, rfl, v'⟩⟩
theorem Like.seed (inj : Injective f) (i c) (n : Dig) (r : Rest G) (hr : ∀ g : Handle G M, may g r ↔ ∃ k j, g = .inr (k, j, c) ∧ G.point j = i) :
    reader false (f, u) n r = none ∧ w.seed n i c = none ∨
    ∃ k x, reader false (f, u) n r = some (.inr (k, x.i, c)) ∧ w.seed n i c = some x ∧ u.sown[k.1]? = some x ∧ G.point x.i = i := by
  unfold reader Shelf.seed
  rw [h.released, h.fallen]
  by_cases e : ∃ g, u.Out g ∧ f g = n ∧ may g r
  · obtain ⟨o, a, m⟩ := e.choose_spec
    obtain ⟨k, j, b, t⟩ := (hr _).1 m
    rw [dif_pos e, b]; rw [b] at o a
    obtain ⟨x, c', d, d'⟩ := o
    obtain ⟨y, m'⟩ := h.held x (List.mem_of_getElem? c')
    obtain ⟨k', c'', e'⟩ := h.seeds _ m'
    cases get_inj h.sound.sown c' c''
    obtain rfl : x.i = j := d
    cases o : w.sown.find? (fun z => G.point z.1.i = i ∧ z.2 c = n ∧ ((z.1.i, z.1.rid, c) ∈ u.released ∨ z.1.i ∈ u.fallen)) with
    | none => exact absurd (decide_eq_true ⟨t, (congrFun e' c).trans a, d'⟩) (List.find?_eq_none.1 o _ m')
    | some z =>
      obtain ⟨k', c'', e''⟩ := h.seeds _ (List.mem_of_find?_eq_some o)
      have v₀ := List.find?_some o
      obtain ⟨v, v', -⟩ := of_decide_eq_true v₀
      have := inj (a.trans (v'.symm.trans (congrFun e'' c)))
      obtain ⟨rfl, v''⟩ := Prod.mk.inj (Sum.inr.inj this)
      exact .inr ⟨k, z.1, by rw [(Prod.mk.inj v'').1], rfl, c'', v⟩
  · refine .inl ⟨by rw [dif_neg e, dif_neg fun v => by cases v.1], congrArg _ (List.find?_eq_none.2 fun z m v => e ?_)⟩
    obtain ⟨k, a, b⟩ := h.seeds z m
    obtain ⟨t, v, v'⟩ := of_decide_eq_true v
    exact ⟨.inr (k, z.1.i, c), ⟨_, a, rfl, v'⟩, (congrFun b c).symm.trans v, (hr _).2 ⟨k, _, rfl, t⟩⟩
omit h
theorem may_streams (n : Labels G) (g : Handle G M) : may g (.streams n) ↔ ∃ k p, g = .inl (k, p) ∧
    (p = pairOf p.1 p.2 ∧ (n = nums none ∅ p.1 p.2 ∨ n = nums none ∅ p.2 p.1)) := by
  rcases g with ⟨k, p⟩ | _
  · exact ⟨fun e => ⟨k, p, rfl, e⟩, fun ⟨_, _, e, s⟩ => by cases e; exact s⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
theorem may_key (rid) (n : Labels G) (g : Handle G M) : may g (.bindKey rid n) ↔ ∃ k p, g = .inl (k, p) ∧ n = nums none ∅ p.1 p.2 := by
  rcases g with ⟨k, p⟩ | _
  · exact ⟨fun e => ⟨k, p, rfl, e⟩, fun ⟨_, _, e, s⟩ => by cases e; exact s⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
theorem may_seed (n i c) (g : Handle G M) : may g (.bindSeed n i c) ↔ ∃ k j, g = .inr (k, j, c) ∧ G.point j = i := by
  rcases g with _ | ⟨k, j, d⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
  · exact ⟨fun ⟨e, e'⟩ => by cases e'; exact ⟨k, j, rfl, e⟩, fun ⟨_, _, e, t⟩ => by cases e; exact ⟨t, rfl⟩⟩
theorem may_dither (r s i c) (g : Handle G M) : may g (.dither r s i c) ↔ ∃ k j, g = .inr (k, j, c) ∧ G.point j = i := by
  rcases g with _ | ⟨k, j, d⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
  · exact ⟨fun ⟨e, e'⟩ => by cases e'; exact ⟨k, j, rfl, e⟩, fun ⟨_, _, e, t⟩ => by cases e; exact ⟨t, rfl⟩⟩

theorem apart_free (l : Listing G) (c : Cell G) : ¬ Barred c → Apart l c := by cases c <;> first | exact fun _ => trivial | exact fun o => (o trivial).elim
theorem late_le (inj : Injective f) (p : Prog (Ser G) Ser.Ans Bool) : ∀ u w T T', Like f u w → Paired (Mates M u) T T' →
    Law.Calls Ser.barred p 0 → worth (wideLaw G M) (veiled false) (fun a _ => indB a) p (f, u) T ≤
      worth (law₀ G) (numbered true) (fun a _ => indB a) p ⟨f, w, u.rids, u.sown⟩ T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => by rw [worth_ret, worth_ret]
  | draw q k ih => exact fun u w T T' L t c => by rw [worth_draw, worth_draw]; exact avg_le_avg fun b m => ih b u w T T' L t (c b m)
  | ask x k ih =>
    rintro u ⟨ks, sw, rl, st, di, li, fa⟩ T T' L t hc
    obtain ⟨rfl, rfl⟩ : li = u.listed ∧ fa = u.fallen := ⟨L.listed, L.fallen⟩
    have look (x) : sw.lookup x = _ := L.lookup x
    have bar : x.barred = false := by simpa using hc.1
    have c' (r) : Law.Calls Ser.barred (k r) 0 := by simpa using hc.2 r
    clear hc
    rw [worth_ask, worth_ask]
    have now (r) {u' w'} (L' : Like f u' w') (t' : Paired (Mates M u') T T') := ih r u' w' T T' L' t' (c' r)
    have read {u' w'} (L' : Like f u' w') (t' : Paired (Mates M u') T T') (j : Mate G M) (hj : j.Holds u') (g : Wide G M j.left → x.Ans)
        (g' : Below₀ G j.right → x.Ans) (e : ∀ v a, g v = g' (cast a v)) :
        (Op.one j.left fun y => (g y, f, u')).val (wideLaw G M) T (fun r T => worth (wideLaw G M) (veiled false) (fun a _ => indB a) (k r.1) r.2 T) ≤
        (Op.one j.right fun y => (g' y, (⟨f, w', u'.rids, u'.sown⟩ : Held G M))).val (law₀ G) T'
          fun r T => worth (law₀ G) (numbered true) (fun a _ => indB a) (k r.1) r.2 T :=
      t'.cell (mates_once L'.sound) ⟨j, hj, rfl, rfl⟩ (mate_law j _) fun v T T' t => by
        show worth _ _ _ (k (g v)) _ _ ≤ worth _ _ _ (k (g' _)) _ _
        rw [← e]; exact ih _ u' w' T T' L' t (c' _)
    have same {u' w'} (L' : Like f u' w') (a : u'.rids = u.rids) (b : u'.sown = u.sown) (c : u'.listed = u.listed) : Paired (Mates M u') T T' :=
      t.grow (mates_mono (fun _ _ => a ▸ id) (fun _ _ => b ▸ id) fun _ _ => by rw [c]) (mates_once L'.sound)
    rcases x with x | ⟨rid, a, b⟩ | rid | x | z | z
    · cases x with
      | cell c => exact read L t (.other c) (apart_free _ c (of_decide_eq_false bar)) id id fun _ _ => rfl
      | ask x =>
        cases x with
        | streams n m =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, ⟨r, p, y⟩, e, e', v, o, s⟩ := L.key inj _ n _ (may_streams m) _ (fun _ => decide_eq_true_iff) <;> rw [e, e']
          · exact read L t (.other (.base (.streams n m))) trivial _ id fun _ _ => rfl
          obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, p = pairOf a b ∧ m = nums none ∅ a b :=
            o.2.elim (fun c => ⟨_, _, o.1, c⟩) fun c => ⟨_, _, o.1.trans (pair_turn ..), c⟩
          simp only [Option.elim]; rw [way_pair]
          exact read L t (.streams k₁ r a b) ⟨v, s⟩ id id fun _ _ => rfl
        | bindKey n rid p =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, z, e, e', v, rfl, s⟩ := L.key inj _ n _ (may_key rid p) _ (fun _ => decide_eq_true_iff) <;> rw [e, e']
          exacts [read L t (.other (.base (.bindKey n rid p))) trivial _ id fun _ _ => rfl, read L t (.bindKey k₁ z.1 rid z.2.1) v id id fun _ _ => rfl]
        | bindSeed n y i c =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, x, e, e', v, rfl⟩ := L.seed inj i c n _ (may_seed y i c) <;> rw [e, e']
          exacts [read L t (.other (.base (.bindSeed n y i c))) trivial _ id fun _ _ => rfl, read L t (.bindSeed k₁ x y c) v id id fun _ _ => rfl]
        | dither n rid salt i c =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, x, e, e', v, rfl⟩ := L.seed inj i c n _ (may_dither rid salt i c) <;> rw [e, e']
          exacts [read L t (.other (.base (.dither n rid salt i c))) trivial _ id fun _ _ => rfl, read L t (.dither k₁ x rid salt c) v id id fun _ _ => rfl]
        | hash a => exact read L t (.other (.base (.hash a))) trivial id id fun _ _ => rfl
        | audit a b => exact read L t (.other (.base (.audit a b))) trivial id id fun _ _ => rfl
        | keyed a b => exact read L t (.other (.base (.keyed a b))) trivial id id fun _ _ => rfl
        | draw a b => exact read L t (.other (.base (.draw a b))) trivial id id fun _ _ => rfl
        | nonce a b c => exact read L t (.other (.base (.nonce a b c))) trivial id id fun _ _ => rfl
        | secret a b c => exact read L t (.other (.base (.secret a b c))) trivial id id fun _ _ => rfl
        | seeds a b c => exact read L t (.other (.base (.seeds a b c))) trivial id id fun _ _ => rfl
        | markHash a b c d => exact read L t (.other (.base (.markHash a b c d))) trivial id id fun _ _ => rfl
        | cover a b c d => exact read L t (.other (.base (.cover a b c d))) trivial id id fun _ _ => rfl
      | list rid S =>
        simp only [veiled, numbered]
        exact now _ (L.list rid S) (t.grow (mates_mono (fun _ _ => enter_get) (fun _ _ => id) fun _ => listing_old) (mates_once (L.list rid S).sound))
      | bindKey rid p =>
        simp only [veiled, numbered, if_true]
        split_ifs
        swap; · exact now _ L t
        cases e : num M u.rids rid with
        | none => exact now _ L t
        | some k => exact read L t (.bindKey k rid rid p) (num_get e) id id fun _ _ => rfl
      | showKey rid p =>
        simp only [veiled, numbered]
        split_ifs with s
        swap; · exact now _ L t
        cases e : num M u.rids rid with
        | none => exact now _ L t
        | some k => exact now _ (L.show s e) (same (L.show s e) rfl rfl rfl)
      | runKey rid p =>
        have key := L.runKey rid p
        simp only [veiled, numbered, ← key]
        split
        · exact now _ L t
        split
        exacts [read L t (.other (.key rid p)) trivial id id fun _ _ => rfl, now _ L t]
      | bindSeed x c =>
        simp only [veiled, numbered, L.free, if_true]
        split_ifs with s
        swap; · exact now _ L t
        cases e : num M (enter M u.sown x) x with
        | none => exact now _ L t
        | some k =>
          exact read (L.sow s.1 e) (t.grow (mates_mono (fun _ _ => id) (fun _ _ => enter_get) fun _ _ => rfl) (mates_once (L.sow s.1 e).sound))
            (.bindSeed k x x.nonce c) (num_get e) id id fun _ _ => rfl
      | showSeed x c =>
        simp only [veiled, numbered, look]
        cases num M u.sown x with
        | none => exact now _ L t
        | some k => exact now _ (L.release _) (same (L.release _) rfl rfl rfl)
      | addSeeds x y c =>
        simp only [veiled, numbered, look]
        cases num M u.sown x <;> cases num M u.sown y <;> exact now _ L t
      | seedsOf i r th =>
        simp only [veiled, numbered]
        split
        swap; · exact now _ L t
        cases sownAt M u.sown i r th
        exacts [read L t (.other (.seeds i r th)) trivial id id fun _ _ => rfl, now _ L t]
      | dither x salt c =>
        simp only [veiled, numbered, look, if_true]
        cases e : num M u.sown x with
        | none => exact now _ L t
        | some k => exact read L t (.dither k x x.rid salt c) (num_get e) id id fun _ _ => rfl
      | setStreams => exact now _ L t
      | setDither => exact now _ L t
      | fall j => simp only [veiled, numbered]; exact now _ (L.fall j) (same (L.fall j) rfl rfl rfl)
    · simp only [veiled, numbered, if_true]
      split_ifs with s s'
      · cases e : num M u.rids rid with
        | none => exact now _ L t
        | some k => exact read L t (.streams k rid a b) ⟨num_get e, s⟩ id id fun _ _ => rfl
      exacts [read L t (.other (.streams rid a b)) ⟨s', s⟩ id id fun _ _ => rfl, now _ L t]
    · simp only [veiled, numbered]
      exact now _ L t
    · simp only [veiled, numbered, look, Option.isSome_map]
      exact now _ L t
    · exact read L t (.ora z) trivial id id fun _ _ => rfl
    · exact read L t (.ora z) trivial id id fun _ _ => rfl
theorem lateIs : LateIs := fun G M B f inj c => late_le inj (B ()) {} {} _ _ (like_nil f)
  ⟨fun _ _ p => heq_none ((mates_once (M := M) (sound_nil (G := G))).type _ _ p), fun _ _ => rfl, fun _ _ => rfl⟩ c
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
