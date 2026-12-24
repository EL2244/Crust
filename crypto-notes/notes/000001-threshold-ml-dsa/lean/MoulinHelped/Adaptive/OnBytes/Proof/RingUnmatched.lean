import MoulinHelped.Adaptive.OnBytes.Proof.RingPlan
import MoulinHelped.Proof.SharpTie
/-! # Reads are matched unless a secret is met, Decaps fails or two ciphertexts are equal -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Function Shared.Games Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {k : Kit G}

theorem fair_zero {Z σ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f : Prog Z V ((Party G → Bytes) × σ)}
    {h : (x : RingCall G) → σ → Prog Z V (x.Reply × σ)} {o : Bool → σ → Bool} (Inv : List (Bytes × ℕ) → σ → Prop)
    (first : Leaves (fun y => Inv [] y.2) f)
    (step : ∀ x l s, Inv l s → Rg.fair l x → Leaves (fun y => Rg.sized x y.1 ∧ Inv (Rg.got l x y.1) y.2) (h x s))
    (last : ∀ b l s, Inv l s → o b s = false) {B : RingCaller G} (fair : ∀ pk, RingFair [] (B pk)) :
    (Game.on ν f h fun b s => pure (o b s)).chance B = 0 := by
  have run (p : Prog (RingCall G) RingCall.Reply Bool) : ∀ l s U, RingFair l p → Inv l s →
      lazy ν (p.serve h s >>= fun r => pure (o r.1 r.2)) U true = 0 := by
    induction p with
    | ret a => exact fun l s U _ d => by show (PMF.pure (o a s)) true = 0; simp [last a l s d]
    | draw q k ih =>
      exact fun l s U c d => (bind_true _ _).trans
        (le_antisymm ((avg_le_avg fun b m => (ih b l s U (c b m) d).le).trans (Key.avg_const ..).le) zero_le)
    | ask x k ih =>
      intro l s U c d
      rw [MoulinHelped.Sharp.lazy_step (l := fun a s => pure (o a s))]
      refine le_antisymm ((avg_le_avg fun y m => ?_).trans (Key.avg_const ..).le) zero_le
      have := leaves_of_path (step x l s d c.1) y m
      exact (ih _ _ _ _ (c.2 _ this.1) this.2).le
  rw [chance_on, play, lazy_bind, bind_true]
  rw [le_antisymm ((avg_le_avg fun y m => (run (B y.1.1) [] y.1.2 y.2 (fair _) (leaves_of_path first y m)).le).trans (Key.avg_const ..).le) zero_le]
  rfl

/-- The secret behind the first part of a point. -/
def keyOf (s : Ring G) (x : Bytes ⊕ ℕ) : Bytes := x.elim id (s.made[·]?.elim [] (·.key))
/-- Capsule n has this secret, and the input holds its ciphertext. -/
def Hits (s : Ring G) (key y : Bytes) (n : ℕ) : Prop := ∃ c ∈ s.made[n]?, c.key = key ∧ c.ct ∈ tails y
def Good (k : Kit G) (σ : Seen G) : Prop := ¬ Failed k σ.s ∧ Spread σ.s ∧ ∀ p ∈ k.pairs, ¬ Found p (σ.snap p)
/-- What is known of one read. -/
def Entry (k : Kit G) (s : Ring G) (e : PairPoint × PairPoint) : Prop := ∃ key, e.2 = (.inl key, e.1.2) ∧ (¬ Failed k s → keyOf s e.1.1 = key) ∧
  ∀ n, e.1.1 = .inr n → ∃ c ∈ s.made[n]?, c.ct ∈ tails e.1.2
structure Inv (k : Kit G) (L : List (Bytes × ℕ)) (σ : Seen G) : Prop where
  listed : ∀ x ∈ L, ∃ c ∈ σ.s.made[x.2]?, c.ct = x.1
  shown : ∀ n, n ∈ σ.s.shown ↔ ∃ c ∈ σ.s.made[n]?, c.sender ∈ σ.s.down ∨ c.host ∈ σ.s.down
  pairs : ∀ c ∈ σ.s.made, (c.sender, c.host) ∈ k.pairs
  snap : ∀ p : Party G × Party G, p.1 ∉ σ.s.down → p.2 ∉ σ.s.down → σ.snap p = (σ.s, σ.l.map (·.1))
  entries : ∀ e ∈ σ.l, Entry k σ.s e
  tried : ∀ x ∈ σ.s.tried, ∃ e ∈ σ.l, x.2 ∈ tails e.1.2 ∧ keyOf σ.s e.1.1 = σ.s.decaps k x.1 x.2
  settled : Good k σ → ∀ e ∈ σ.l, (∀ n, e.1.1 = .inr n → n ∈ σ.s.shown) → σ.s.point true (keyOf σ.s e.1.1) e.1.2 = e.1

theorem point_false (s : Ring G) (key y) : s.point false key y = (.inl key, y) := by
  rw [Ring.point, List.find?_eq_none.2 (by simp)]; rfl
theorem point_true (s : Ring G) (key y) : s.point true key y = (((s.shown.find? fun n => Hits s key y n).map .inr).getD (.inl key), y) := by
  unfold Ring.point
  exact congrArg (fun z : Option ℕ => ((z.map Sum.inr).getD (.inl _), _)) (List.find?_congr fun n _ => by simp [Hits])
theorem point_snd (s : Ring G) (b key y) : (s.point b key y).2 = y := rfl
theorem point_cases (s : Ring G) (key y) : s.point true key y = (.inl key, y) ∧ (∀ n ∈ s.shown, ¬ Hits s key y n) ∨
    ∃ n ∈ s.shown, Hits s key y n ∧ s.point true key y = (.inr n, y) := by
  rw [point_true]
  cases e : s.shown.find? fun n => Hits s key y n with
  | none => exact .inl ⟨rfl, fun n m => by simpa using List.find?_eq_none.1 e n m⟩
  | some n => exact .inr ⟨n, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, rfl⟩
theorem point_key (s : Ring G) (key y) : keyOf s (s.point true key y).1 = key := by
  rcases point_cases s key y with ⟨e, -⟩ | ⟨n, -, ⟨c, hc, e', -⟩, e⟩ <;> rw [e]
  · rfl
  · simp only [keyOf, Sum.elim_inr, Option.mem_def.1 hc, Option.elim_some, e']
theorem point_shown (s : Ring G) (key y) {n} (e : (s.point true key y).1 = .inr n) : n ∈ s.shown ∧ ∃ c ∈ s.made[n]?, c.ct ∈ tails y := by
  rcases point_cases s key y with ⟨e', -⟩ | ⟨n', m, ⟨c, hc, -, t⟩, e'⟩ <;> rw [e'] at e <;> cases e
  exact ⟨m, c, hc, t⟩

variable {L : List (Bytes × ℕ)} {σ : Seen G}
/-- A capsule that is not shown is not met while the run is good. -/
theorem Inv.unmet (i : Inv k L σ) (g : Good k σ) {n c} (hc : σ.s.made[n]? = some c) (hn : n ∉ σ.s.shown) : ¬ σ.s.Met (σ.l.map (·.1)) n := fun m => by
  have u : ¬ (c.sender ∈ σ.s.down ∨ c.host ∈ σ.s.down) := fun u => hn ((i.shown n).2 ⟨c, hc, u⟩)
  refine g.2.2 (c.sender, c.host) (i.pairs c (List.mem_of_getElem? hc)) ?_
  rw [i.snap (c.sender, c.host) (fun a => u (.inl a)) fun a => u (.inr a)]
  exact ⟨g.2.1, n, ⟨c, hc, rfl⟩, m⟩
/-- A read whose secret and input fit a capsule that is not shown reads the table of that capsule. -/
theorem Inv.own (i : Inv k L σ) (g : Good k σ) {e} (m : e ∈ σ.l) {n} (hn : n ∉ σ.s.shown) (h : Hits σ.s (keyOf σ.s e.1.1) e.1.2 n) : e.1.1 = .inr n := by
  obtain ⟨c, hc, ek, t⟩ := h
  by_contra ne
  exact i.unmet g hc hn ⟨c, hc, e.1, List.mem_map_of_mem m, t, by rw [if_neg ne]; exact ek.symm⟩
/-- A read of the table of such a capsule fits no other capsule. -/
theorem Inv.alone (i : Inv k L σ) (g : Good k σ) {e} (m : e ∈ σ.l) {n} (hn : n ∉ σ.s.shown) (en : e.1.1 = .inr n) {n'}
    (h : Hits σ.s (keyOf σ.s e.1.1) e.1.2 n') : n' = n := by
  obtain ⟨-, -, -, t⟩ := i.entries e m
  obtain ⟨c, hc, t⟩ := t n en
  obtain ⟨c', hc', ek, t'⟩ := h
  by_contra ne
  refine i.unmet g hc hn ⟨c, hc, e.1, List.mem_map_of_mem m, t, ?_⟩
  rw [if_pos en]
  exact ⟨n', ne, c', hc', t', by rw [ek, en]; simp only [keyOf, Sum.elim_inr, Option.mem_def.1 hc, Option.elim_some]⟩
theorem Inv.matched (i : Inv k L σ) (g : Good k σ) : Matched σ.l := by
  intro a ha b hb
  obtain ⟨ka, ea, qa, ta⟩ := i.entries a ha
  obtain ⟨kb, eb, qb, tb⟩ := i.entries b hb
  replace qa := qa g.1; replace qb := qb g.1
  rw [ea, eb]
  refine ⟨fun e => by rw [← qa, ← qb, e], fun e => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  replace e1 : keyOf σ.s a.1.1 = keyOf σ.s b.1.1 := by rw [qa, qb]; exact Sum.inl.inj e1
  have side {a b : PairPoint × PairPoint} (hb : b ∈ σ.l) (e1 : keyOf σ.s a.1.1 = keyOf σ.s b.1.1) (e2 : a.1.2 = b.1.2)
      (ta : ∀ n, a.1.1 = .inr n → ∃ c ∈ σ.s.made[n]?, c.ct ∈ tails a.1.2) {n} (en : a.1.1 = .inr n) (hn : n ∉ σ.s.shown) : a.1 = b.1 := by
    obtain ⟨c, hc, t⟩ := ta n en
    refine Prod.ext (en.trans (i.own g hb hn ⟨c, hc, ?_, e2 ▸ t⟩).symm) e2
    rw [← e1, en]; simp only [keyOf, Sum.elim_inr, Option.mem_def.1 hc, Option.elim_some]
  by_cases sa : ∀ n, a.1.1 = .inr n → n ∈ σ.s.shown
  · by_cases sb : ∀ n, b.1.1 = .inr n → n ∈ σ.s.shown
    · rw [← i.settled g a ha sa, ← i.settled g b hb sb, e1, e2]
    · push Not at sb
      obtain ⟨n, en, hn⟩ := sb
      exact (side ha e1.symm e2.symm tb en hn).symm
  · push Not at sa
    obtain ⟨n, en, hn⟩ := sa
    exact side hb e1 e2 ta en hn

/-! ## Growth -/
theorem get_pre {A : Type} {l l' : List A} (h : l <+: l') {n : ℕ} {a : A} (e : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨m, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
structure Grows (s s' : Ring G) : Prop where
  seeds : s'.seeds = s.seeds
  made : s.made <+: s'.made
  down : s.down ⊆ s'.down
variable {s s' : Ring G}
theorem Grows.failed (h : Grows s s') (f : Failed k s) : Failed k s' := by
  obtain ⟨c, m, e⟩ := f
  exact ⟨c, h.made.subset m, by unfold Ring.decaps at *; rwa [h.seeds]⟩
theorem Grows.spread (h : Grows s s') (f : Spread s') : Spread s := f.sublist (h.made.sublist.map _)
theorem Grows.key (h : Grows s s') {e} (q : Entry k s e) : keyOf s' e.1.1 = keyOf s e.1.1 := by
  obtain ⟨-, -, -, t⟩ := q
  cases en : e.1.1 with
  | inl b => rfl
  | inr n =>
    obtain ⟨c, hc, -⟩ := t n en
    simp only [keyOf, Sum.elim_inr, Option.mem_def.1 hc, get_pre h.made (Option.mem_def.1 hc)]
theorem Grows.entry (h : Grows s s') {e} (q : Entry k s e) : Entry k s' e := by
  have := h.key q
  obtain ⟨key, a, b, t⟩ := q
  exact ⟨key, a, fun f => this.trans (b fun u => f (h.failed u)), fun n en => let ⟨c, hc, t⟩ := t n en; ⟨c, get_pre h.made hc, t⟩⟩
theorem Grows.met (h : Grows s s') {l l' : List (PairPoint × PairPoint)} (q : ∀ e ∈ l, Entry k s e) (sub : l ⊆ l') {n}
    (m : s.Met (l.map (·.1)) n) : s'.Met (l'.map (·.1)) n := by
  obtain ⟨c, hc, x, mx, t, u⟩ := m
  obtain ⟨e, me, rfl⟩ := List.mem_map.1 mx
  refine ⟨c, get_pre h.made hc, e.1, List.mem_map_of_mem (sub me), t, ?_⟩
  split_ifs at u ⊢
  · obtain ⟨n', ne, c', hc', v⟩ := u; exact ⟨n', ne, c', get_pre h.made hc', v⟩
  · exact (h.key (q e me)).trans u
theorem after_s (x : RingCall G) : (σ.after k x s').s = s' := rfl
theorem after_sub (x : RingCall G) : σ.l ⊆ (σ.after k x s').l := List.subset_append_right ..
theorem Inv.good (i : Inv k L σ) {x} (h : Grows σ.s s') (g : Good k (σ.after k x s')) : Good k σ := by
  refine ⟨fun f => g.1 (h.failed f), h.spread g.2.1, fun p m f => g.2.2 p m ?_⟩
  show Found p (if p.1 ∈ s'.down ∨ p.2 ∈ s'.down then σ.snap p else (s', (σ.after k x s').l.map (·.1)))
  split_ifs with d
  · exact f
  · rw [i.snap p (fun a => d (.inl (h.down a))) fun a => d (.inr (h.down a))] at f
    obtain ⟨-, n, ⟨c, hc, e⟩, u⟩ := f
    exact ⟨g.2.1, n, ⟨c, get_pre h.made hc, e⟩, h.met i.entries (after_sub x) u⟩
theorem after_snap (x : RingCall G) (p : Party G × Party G) (a : p.1 ∉ s'.down) (b : p.2 ∉ s'.down) :
    (σ.after k x s').snap p = (s', (σ.after k x s').l.map (·.1)) := if_neg fun u => u.elim a b

/-! ## The steps -/
/-- A read adds an entry whose point is the table of a hidden capsule, or the point of its secret. -/
theorem Inv.read (i : Inv k L σ) {x a key} (ea : pointOf k true σ.s x = some a) (eb : pointOf k false σ.s x = some (.inl key, a.2))
    (q : ¬ Failed k σ.s → keyOf σ.s a.1 = key) (t : ∀ n, a.1 = .inr n → ∃ c ∈ σ.s.made[n]?, c.ct ∈ tails a.2)
    (u : (∀ n, a.1 = .inr n → n ∈ σ.s.shown) → σ.s.point true (keyOf σ.s a.1) a.2 = a) {T}
    (hT : ∀ z ∈ T, z ∈ σ.s.tried ∨ z.2 ∈ tails a.2 ∧ keyOf σ.s a.1 = σ.s.decaps k z.1 z.2) : Inv k L (σ.after k x { σ.s with tried := T }) := by
  have el : (σ.after k x { σ.s with tried := T }).l = (a, (.inl key, a.2)) :: σ.l := by simp only [Seen.after, ea, eb]; rfl
  refine ⟨i.listed, i.shown, i.pairs, after_snap x, fun e m => ?_, fun z m => ?_, fun g e m => ?_⟩
  · rw [el] at m
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨key, rfl, q, t⟩, i.entries e m]
  · rw [el]
    rcases hT z m with m | m
    · obtain ⟨e, me, v⟩ := i.tried z m; exact ⟨e, List.mem_cons_of_mem _ me, v⟩
    · exact ⟨_, List.mem_cons_self, m⟩
  · rw [el] at m
    rcases List.mem_cons.1 m with rfl | m
    exacts [u, i.settled (i.good (s' := { σ.s with tried := T }) ⟨rfl, List.prefix_rfl, List.Subset.refl _⟩ g) e m]
theorem Inv.atPoint (i : Inv k L σ) {x key key' y} (ea : pointOf k true σ.s x = some (σ.s.point true key y))
    (eb : pointOf k false σ.s x = some (.inl key', y)) (q : ¬ Failed k σ.s → key = key') {T}
    (hT : ∀ z ∈ T, z ∈ σ.s.tried ∨ z.2 ∈ tails y ∧ key = σ.s.decaps k z.1 z.2) : Inv k L (σ.after k x { σ.s with tried := T }) :=
  i.read ea eb (fun f => (point_key ..).trans (q f)) (fun _ e => (point_shown _ _ _ e).2) (fun _ => by rw [point_key]; rfl)
    fun z m => (hT z m).imp_right fun v => ⟨v.1, (point_key ..).trans v.2⟩
theorem Inv.under (i : Inv k L σ) {x n c key' y} (hc : σ.s.made[n]? = some c) (t : c.ct ∈ tails y)
    (ea : pointOf k true σ.s x = some (σ.s.under true n y)) (eb : pointOf k false σ.s x = some (.inl key', y))
    (q : ¬ Failed k σ.s → c.key = key') : Inv k L (σ.after k x σ.s) := by
  by_cases hn : n ∈ σ.s.shown
  · rw [Ring.under, if_neg fun u => u.2 hn, hc] at ea
    exact i.atPoint ea eb q fun _ => .inl
  · rw [Ring.under, if_pos ⟨rfl, hn⟩] at ea
    refine i.read ea eb (fun f => ?_) (fun n' e => ?_) (fun u => absurd (u n rfl) hn) fun _ => .inl
    · simp only [keyOf, Sum.elim_inr, hc, Option.elim_some, q f]
    · cases e; exact ⟨c, hc, t⟩
theorem after_l {x : RingCall G} (e : pointOf k true σ.s x = none) : (σ.after k x s').l = σ.l := by simp only [Seen.after, e]; rfl
theorem Inv.idle (i : Inv k L σ) {x} (e : pointOf k true σ.s x = none) : Inv k L (σ.after k x σ.s) := by
  refine ⟨i.listed, i.shown, i.pairs, after_snap x, fun e' m => ?_, fun z m => ?_, fun g e' m => ?_⟩
  · rw [after_l e] at m; exact i.entries e' m
  · rw [after_l e]; exact i.tried z m
  · rw [after_l e] at m; exact i.settled (i.good ⟨rfl, List.prefix_rfl, List.Subset.refl _⟩ g) e' m
theorem Inv.enc (i : Inv k L σ) {g h co} (may : σ.s.May k g h) (ct key coins : Bytes) :
    Inv k ((ct, σ.s.made.length) :: L) (σ.after k (.enc g h co) { σ.s with made := σ.s.made ++ [⟨g, h, ct, key, coins⟩] }) := by
  have gr : Grows σ.s { σ.s with made := σ.s.made ++ [⟨g, h, ct, key, coins⟩] } := ⟨rfl, List.prefix_append .., List.Subset.refl _⟩
  have old {n} (m : n ∈ σ.s.shown) : (σ.s.made ++ [⟨g, h, ct, key, coins⟩])[n]? = σ.s.made[n]? := by
    obtain ⟨c, hc, -⟩ := (i.shown n).1 m
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 hc).1
  refine ⟨fun x m => ?_, fun n => ⟨fun m => ?_, fun ⟨c, hc, u⟩ => ?_⟩, fun c m => ?_, after_snap _, fun e m => ?_, fun z m => ?_, fun gd e m u => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨⟨g, h, ct, key, coins⟩, by simp [after_s], rfl⟩
    · obtain ⟨c, hc, e⟩ := i.listed x m; exact ⟨c, get_pre gr.made hc, e⟩
  · obtain ⟨c, hc, u⟩ := (i.shown n).1 m; exact ⟨c, get_pre gr.made hc, u⟩
  · rcases lt_or_ge n σ.s.made.length with lt | ge
    · exact (i.shown n).2 ⟨c, (List.getElem?_append_left lt).symm.trans hc, u⟩
    · have : c ∈ [(⟨g, h, ct, key, coins⟩ : Capsule G)] := List.mem_of_getElem? ((List.getElem?_append_right ge).symm.trans hc)
      rw [List.mem_singleton.1 this] at u
      exact (u.elim may.2.2.1 may.2.2.2.1).elim
  · rcases List.mem_append.1 m with m | m
    · exact i.pairs c m
    · rw [List.mem_singleton.1 m]; exact may.1
  · rw [after_l rfl] at m; exact gr.entry (i.entries e m)
  · rw [after_l rfl]
    obtain ⟨e, me, v, w⟩ := i.tried z m
    exact ⟨e, me, v, (gr.key (i.entries e me)).trans w⟩
  · rw [after_l rfl] at m
    refine Eq.trans ?_ (i.settled (i.good gr gd) e m u)
    rw [after_s, gr.key (i.entries e m), point_true, point_true]
    refine congrArg (fun z : Option ℕ => ((z.map Sum.inr).getD (.inl _), _)) (List.find?_congr fun n m => ?_)
    exact decide_eq_decide.2 (by simp only [Hits, old m])
theorem find_only {l : List ℕ} {P : ℕ → Prop} {n} (m : n ∈ l) (p : P n) (u : ∀ n', P n' → n' = n) : l.find? (fun n => P n) = some n := by
  cases e : l.find? fun n => P n with
  | none => exact absurd p (by simpa using List.find?_eq_none.1 e n m)
  | some n' => rw [u n' (by simpa using List.find?_some e)]
theorem Inv.fall (i : Inv k L σ) (h : Party G) : Inv k L (σ.after k (.fall h) { σ.s with
    down := σ.s.down ++ [h]
    shown := σ.s.shown ++ (List.range σ.s.made.length).filter fun n => n ∉ σ.s.shown ∧ ∃ c ∈ σ.s.made[n]?, c.sender = h ∨ c.host = h }) := by
  set new := (List.range σ.s.made.length).filter fun n => n ∉ σ.s.shown ∧ ∃ c ∈ σ.s.made[n]?, c.sender = h ∨ c.host = h with hnew
  have gr : Grows σ.s { σ.s with down := σ.s.down ++ [h], shown := σ.s.shown ++ new } := ⟨rfl, List.prefix_rfl, List.subset_append_left ..⟩
  have mem {n} : n ∈ new ↔ n ∉ σ.s.shown ∧ ∃ c ∈ σ.s.made[n]?, c.sender = h ∨ c.host = h := by
    simp only [hnew, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun u => u.2, fun u => ⟨let ⟨_, hc, _⟩ := u.2; (List.getElem?_eq_some_iff.1 hc).1, u⟩⟩
  refine ⟨i.listed, fun n => ?_, i.pairs, after_snap _, fun e m => ?_, fun z m => ?_, fun gd e m u => ?_⟩
  · show n ∈ σ.s.shown ++ new ↔ ∃ c ∈ σ.s.made[n]?, c.sender ∈ σ.s.down ++ [h] ∨ c.host ∈ σ.s.down ++ [h]
    simp only [List.mem_append, List.mem_singleton, mem]
    constructor
    · rintro (m | ⟨-, c, hc, u⟩)
      · obtain ⟨c, hc, u⟩ := (i.shown n).1 m; exact ⟨c, hc, u.imp .inl .inl⟩
      · exact ⟨c, hc, u.imp .inr .inr⟩
    · rintro ⟨c, hc, u⟩
      by_cases m : n ∈ σ.s.shown
      · exact .inl m
      · have : ¬ (c.sender ∈ σ.s.down ∨ c.host ∈ σ.s.down) := fun v => m ((i.shown n).2 ⟨c, hc, v⟩)
        exact .inr ⟨m, c, hc, by tauto⟩
  · rw [after_l rfl] at m; exact i.entries e m
  · rw [after_l rfl]; exact i.tried z m
  · rw [after_l rfl] at m
    have g := i.good gr gd
    rw [point_true]
    show ((((σ.s.shown ++ new).find? fun n => Hits σ.s (keyOf σ.s e.1.1) e.1.2 n).map Sum.inr).getD (.inl (keyOf σ.s e.1.1)), e.1.2) = e.1
    by_cases old : ∀ n, e.1.1 = .inr n → n ∈ σ.s.shown
    · have := i.settled g e m old
      rw [point_true] at this
      rw [List.find?_append]
      cases f : σ.s.shown.find? fun n => Hits σ.s (keyOf σ.s e.1.1) e.1.2 n with
      | some n => rw [f] at this; exact this
      | none =>
        rw [f] at this
        rw [Option.none_or, List.find?_eq_none.2 fun n mn => ?_]
        · exact this
        · simp only [decide_eq_true_eq]
          exact fun hit => (mem.1 mn).1 (old n (i.own g m (mem.1 mn).1 hit))
    · push Not at old
      obtain ⟨n, en, hn⟩ := old
      obtain ⟨-, -, -, t⟩ := i.entries e m
      obtain ⟨c, hc, t⟩ := t n en
      rw [find_only (l := σ.s.shown ++ new) (u n en) ⟨c, hc, by rw [en]; simp only [keyOf, Sum.elim_inr, Option.mem_def.1 hc, Option.elim_some], t⟩
        fun n' hit => i.alone g m hn en hit]
      exact Prod.ext en.symm rfl

/-- Decaps has not run on a ciphertext that Encaps gave later. -/
def Whole (k : Kit G) (L : List (Bytes × ℕ)) (σ : Seen G) : Prop := Inv k L σ ∧ (Good k σ → ¬ Tried σ.s)
theorem Whole.keep (w : Whole k L σ) {L' x} (i : Inv k L' (σ.after k x s')) (gr : Grows σ.s s') (e : s'.made = σ.s.made) (e' : s'.tried = σ.s.tried) :
    Whole k L' (σ.after k x s') := ⟨i, fun g u => w.2 (w.1.good gr g) (by unfold Tried at *; rwa [after_s, e, e'] at u)⟩
theorem Whole.enc (w : Whole k L σ) {g h co} (may : σ.s.May k g h) (ct key coins : Bytes) :
    Whole k ((ct, σ.s.made.length) :: L) (σ.after k (.enc g h co) { σ.s with made := σ.s.made ++ [⟨g, h, ct, key, coins⟩] }) := by
  have i := w.1.enc (co := co) may ct key coins
  refine ⟨i, fun gd ⟨c, m, u⟩ => ?_⟩
  rcases List.mem_append.1 m with m' | m'
  · exact w.2 (w.1.good (s' := { σ.s with made := σ.s.made ++ [⟨g, h, ct, key, coins⟩] }) ⟨rfl, List.prefix_append .., List.Subset.refl _⟩ gd) ⟨c, m', u⟩
  · obtain ⟨e, me, v, q⟩ := i.tried _ u
    have hc : (σ.s.made ++ [⟨g, h, ct, key, coins⟩])[σ.s.made.length]? = some c := by rw [List.mem_singleton.1 m']; simp
    have hn : σ.s.made.length ∉ σ.s.shown := fun a => let ⟨_, b, _⟩ := (w.1.shown _).1 a; lt_irrefl _ (List.getElem?_eq_some_iff.1 b).1
    have en := i.own gd me hn ⟨c, hc, by rw [q]; by_contra ne; exact gd.1 ⟨c, m, fun b => ne b.symm⟩, v⟩
    rw [after_l rfl] at me
    obtain ⟨-, -, -, t⟩ := w.1.entries e me
    obtain ⟨_, b, _⟩ := t _ en
    exact lt_irrefl _ (List.getElem?_eq_some_iff.1 b).1

theorem unmatched : Unmatched := fun G k B len fair => by
  refine fair_zero (Whole k) (fun x => ?_) (fun x L σ w f => ?_) (fun b L σ w => ?_) fair
  · exact ⟨⟨nofun, fun n => ⟨nofun, fun ⟨_, hc, _⟩ => nomatch hc⟩, nofun, fun _ _ _ => rfl, nofun, nofun, fun _ => nofun⟩, fun _ ⟨_, m, _⟩ => nomatch m⟩
  · have i := w.1
    have same : Grows σ.s σ.s := ⟨rfl, List.prefix_rfl, List.Subset.refl _⟩
    cases x with
    | ask key y => exact fun _ => ⟨trivial, w.keep (i.atPoint (x := .ask key y) rfl (congrArg some (point_false ..)) (fun _ => rfl) fun _ => .inl) same rfl rfl⟩
    | mine n y =>
      obtain ⟨ct, m, t⟩ := f
      obtain ⟨c, hc, rfl⟩ := i.listed _ m
      refine fun _ => ⟨trivial, w.keep (i.under (x := .mine n y) hc t rfl ?_ fun _ => rfl) same rfl rfl⟩
      simp only [pointOf, Ring.under, Bool.false_eq_true, false_and, if_false, point_false, Option.mem_def.1 hc, Option.elim_some]
    | theirs h ct y =>
      have eb : pointOf k false σ.s (.theirs h ct y) = some (.inl (σ.s.decaps k h ct), y) := by
        have : (σ.s.made.findIdx? fun c => decide (false = true ∧ c.host = h ∧ c.ct = ct)) = none := by simp
        simp only [pointOf, this, point_false]
      show Leaves _ (_ <$> Ring.step ..)
      unfold Ring.step
      dsimp only
      split
      · rename_i n e
        obtain ⟨lt, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
        simp only [true_and, decide_eq_true_eq] at p
        refine fun _ => ⟨trivial, w.keep (i.under (List.getElem?_eq_getElem lt) (p.2 ▸ f) (by unfold pointOf; dsimp only; rw [e]) eb fun nf => ?_) same rfl rfl⟩
        by_contra ne
        exact nf ⟨_, List.getElem_mem lt, by rw [p.1, p.2]; exact fun u => ne u.symm⟩
      · rename_i e
        refine fun _ => ⟨trivial, i.atPoint (by unfold pointOf; dsimp only; rw [e]) eb (fun _ => rfl) fun z m => ?_, fun g ⟨c, m, u⟩ => ?_⟩
        · exact (List.mem_append.1 m).imp_right fun m => by rw [List.mem_singleton.1 m]; exact ⟨f, rfl⟩
        · rcases List.mem_append.1 u with u | u
          · exact w.2 (i.good (s' := { σ.s with tried := σ.s.tried ++ [(h, ct)] }) ⟨rfl, List.prefix_rfl, List.Subset.refl _⟩ g) ⟨c, m, u⟩
          · have := List.findIdx?_eq_none_iff.1 e c m
            cases List.mem_singleton.1 u
            simp at this
    | enc g h c =>
      show Leaves _ (_ <$> Ring.step ..)
      unfold Ring.step
      dsimp only
      split_ifs with may
      · obtain rfl : c = none := f
        exact fun m => ⟨fun y e => by cases e; exact len .., w.enc may ..⟩
      · exact ⟨nofun, w.keep (i.idle rfl) same rfl rfl⟩
    | fall h => exact ⟨trivial, w.keep (i.fall h) ⟨rfl, List.prefix_rfl, List.subset_append_left ..⟩ rfl rfl⟩
  · exact @decide_eq_false _ (_) fun u => u.1.elim (fun v => v (w.1.matched u.2)) (w.2 u.2)
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
