import MoulinMajority.Strong.Proof.Undo
/-! # A state of the first simulator, the states of the second that it stands for, and the calls other than a commitment -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open Moulin.IdealSigner.Released (draws mean_draws_cons mean_draws_at mean_draws_show draws_update)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first

/-! ## Values that stay hidden -/
abbrev Slot := ℕ × Fin 4
/-- The test value, the accept bit, and the value of the hash under the written one. -/
abbrev Hidden := Moulin.Fp × Bool × Out
abbrev Verdicts := Slot → Hidden
def blank (x : Hidden) (τ : Attempt) : Attempt := match τ.stage with
  | .made => τ
  | .opened _ _ p | .gated _ _ p _ _ => { τ with gn := x.2.1.toNat, gr := x.1, y := if x.2.1 ∧ p.isSome then τ.y else 0 }
  | .done => { τ with gn := x.2.1.toNat, gr := x.1, y := if x.2.1 then τ.y else 0 }
def zero (V : Verdicts) (t : Attempts) : Attempts := { t with blocks := t.blocks.map fun b => (b.1, fun k => blank (V (b.1, k)) (b.2 k)) }
theorem lookup_map {β γ : Type} (l : List (ℕ × β)) (f : ℕ → β → γ) (no : ℕ) :
    (l.map fun b => (b.1, f b.1 b.2)).lookup no = (l.lookup no).map (f no) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : no = k <;> simp_all [List.lookup_cons, beq_eq_false_iff_ne.2]
section
variable {V : Verdicts} {t : Attempts} {no : ℕ} {k : Fin 4} {τ : Attempt}
theorem zero_lookup : (zero V t).blocks.lookup no = (t.blocks.lookup no).map fun x k => blank (V (no, k)) (x k) :=
  lookup_map t.blocks (fun n x k => blank (V (n, k)) (x k)) no
theorem zero_get : (zero V t).get no k = (t.get no k).map (blank (V (no, k))) := by
  rw [Attempts.get, zero_lookup, Attempts.get, Option.map_map, Option.map_map]; rfl
theorem zero_put (x) : zero (update V (no, k) x) (t.put no k τ) = (zero V t).put no k (blank x τ) := by
  simp only [zero, Attempts.put, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [comp]
  split_ifs with e
  · refine Prod.ext rfl (funext fun i => ?_)
    by_cases c : i = k
    · subst c; simp only [update_self]
    · simp only [update_of_ne c, update_of_ne fun h : (no, i) = (no, k) => c (Prod.mk.inj h).2, e]
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [update_of_ne fun h : (b.1, i) = (no, k) => e (Prod.mk.inj h).1]
theorem zero_put' : zero V (t.put no k τ) = (zero V t).put no k (blank (V (no, k)) τ) := by
  have := zero_put (V := V) (t := t) (no := no) (k := k) (τ := τ) (V (no, k))
  rwa [update_eq_self] at this
theorem stage_blank (x) : (blank x τ).stage = τ.stage := by unfold blank; split <;> simp [*]
theorem blank_made (x) (h : τ.stage = .made) : blank x τ = τ := by simp only [blank, h]
theorem zero_opening (C : Caps) : opening C (zero V t) no k = opening C t no k := by
  rcases h : opening C t no k with _ | τ
  · rcases h' : opening C (zero V t) no k with _ | τ'
    · rfl
    obtain ⟨b, c, d⟩ := opening_some h'
    rw [zero_get, Option.map_eq_some_iff] at b
    obtain ⟨τ, b, rfl⟩ := b
    rw [opening_of (t := t) b ((stage_blank _).symm.trans c) d] at h; cases h
  · obtain ⟨b, c, d⟩ := opening_some h
    exact opening_of (by rw [zero_get, b, Option.map_some, blank_made _ c]) c d
end

/-! ## The table in two layers -/
abbrev Owner := Bytes → Option Slot
def upper (own : Owner) (V : Verdicts) (T : Cover) : Cover := fun y => (own y).elim none fun a => if (V a).2.1 then T y else none
def under (own : Owner) (V : Verdicts) (T : Cover) : Cover := fun y => (own y).elim (T y) fun a => if (V a).2.1 then some (V a).2.2 else T y
theorem seen_layers (g : Bytes → Out) {own : Owner} {T : Cover} (h : ∀ y a, own y = some a → T y ≠ none) (V) :
    rd (rd g (under own V T)) (upper own V T) = rd g T := by
  funext y; simp only [rd, upper, under]
  rcases e : own y with _ | a
  · rfl
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (h y a e)
    simp only [Option.elim, ho]; split_ifs <;> rfl

/-! ## The link -/
structure Ghost where (s : Chain.State) (B : Book) (l : List Slot) (law : Slot → PMF Hidden) (own : Owner)
def Ghost.left (j : Ghost) : Chain.State × Book := (j.s, j.B)
def Ghost.at (j : Ghost) (V : Verdicts) : Mid :=
  ({ j.s with tries := zero V j.s.tries, set := upper j.own V j.s.set }, j.s.tries.mus.length, under j.own V j.s.set)
def Ghost.right (j : Ghost) : PMF Mid := (draws (0, false, 0) j.law j.l).map j.at
variable (C : Caps) (g : Bytes → Out)
def settled (v : Moulin.Fp) (b : Bool) : PMF Hidden := (passing g).map (v, b, ·)
def tested (r : Row) (v : Moulin.Fp) : PMF Hidden := (coin (rate r v)).bind (settled g v)
def joint (r : Row) : PMF Hidden := (unif Moulin.Fp).bind (tested g r)
def Fits (r : Row) (B : Book) (a : Slot) (p : PMF Hidden) : Box.Stage → Prop
  | .made => False
  | .opened .. => p = joint g r
  | .gated _ _ _ _ v => p = tested g r v
  | .done => ∃ v b, p = settled g v b ∧ (b = true → ∀ e ∈ B.opened a, e ∈ B.released)
structure Ghost.Inv (j : Ghost) : Prop where
  good : ∀ n ∈ j.s.named, Chain.Good n.1 j.s.A
  short : ∀ o : Out, j.s.set (take 48 o) = none
  few : {x | j.s.set x ≠ none}.encard ≤ (16 * j.s.tries.mus.length : ℕ)
  nodup : j.l.Nodup
  inside : ∀ a ∈ j.l, ∃ n ∈ j.s.named, ∃ τ, j.s.tries.get a.1 a.2 = some τ ∧ Fits g n.1.row j.B a (j.law a) τ.stage
  outside : ∀ a ∉ j.l, ∀ τ, j.s.tries.get a.1 a.2 = some τ → τ.stage = .made
  owned : ∀ y a, j.own y = some a → a ∈ j.l ∧ j.B.opened a = some y ∧ j.s.set y ≠ none
def factor (n : ℕ) : ℝ≥0∞ := (ENNReal.ofReal 0.393)⁻¹ * .ofReal swapped ^ (C.opens - n)
def slack (n : ℕ) : ℝ≥0∞ := (C.opens - n : ℕ) * (.ofReal swapped * ((16 * C.opens : ℕ) * .ofReal eCell) + factor C 0 * miss g)
def bookHost (x : Reduction.Ask) (σ : Chain.State × Book) : P (x.Reply × Chain.State × Book) :=
  (fun y => (y.1, y.2, σ.2.note y.2 x y.1)) <$> reply (simulate C) x σ.1
/-- The bound that the link carries, for tests F on the left and F' on the right. -/
def Carried {β : Type} (F : β × Chain.State × Book → ℝ≥0∞) (F' : β × Mid → ℝ≥0∞) : Prop := ∀ y (j : Ghost), j.Inv g →
  F (y, j.left) ≤ factor C j.s.tries.mus.length * mean j.right (fun t => F' (y, t)) + slack C g j.s.tries.mus.length
def Steps (x : Reduction.Ask) : Prop := ∀ (F : x.Reply × Chain.State × Book → ℝ≥0∞) (F' : x.Reply × Mid → ℝ≥0∞), (∀ r, F r ≤ 1) →
  (∀ r, F' r ≤ 1) → (∀ r, Dead r.2.1 → F r = 0) → Carried C g F F' → ∀ j : Ghost, j.Inv g → mean (fixed g (bookHost C x j.left)) F ≤
    factor C j.s.tries.mus.length * mean j.right (fun t => mean (mid C g true x t) F') + slack C g j.s.tries.mus.length
theorem mean_book (x) (j : Ghost) (F) : mean (fixed g (bookHost C x j.left)) F =
    mean (fixed g (reply (simulate C) x j.s)) fun y => F (y.1, y.2, j.B.note y.2 x y.1) := by
  simp only [bookHost, fixed_map, mean_map, Ghost.left]
theorem mean_right (j : Ghost) (φ) : mean j.right φ = mean (draws (0, false, 0) j.law j.l) fun V => φ (j.at V) := mean_map ..
theorem Ghost.Inv.seen {g} {j : Ghost} (I : j.Inv g) (V) : rd (rd g (under j.own V j.s.set)) (upper j.own V j.s.set) = rd g j.s.set :=
  seen_layers g (fun y a e => (I.owned y a e).2.2) V

theorem steps_hash (y) : Steps C g (.hashCall y) := fun F F' _ _ _ H j I => by
  have := H (rd g j.s.set y) j I
  rw [mean_book]
  simp only [mean_right, Ghost.at, mid_other C g true (x := .hashCall y) nofun, reply, fixed_map, fixed_read', mean_map,
    mean_pure, I.seen] at this ⊢
  exact this
theorem steps_publish (cls rho) : Steps C g (.publish cls rho) := fun F F' _ _ dead H j I => by
  rw [mean_book]
  simp only [mean_right, Ghost.at, mid_other C g true (x := .publish cls rho) nofun, mean_map]
  by_cases e : j.s.named = none
  swap
  · have a (code) (t set) : reply code (.publish cls rho) { j.s with tries := t, set := set } = pure (none, { j.s with tries := t, set := set }) :=
      congrArg pure (if_neg e)
    rw [show reply (simulate C) (.publish cls rho) j.s = _ from a _ j.s.tries j.s.set]
    simp only [a, fixed_pure, mean_pure]; exact (H none j I).trans_eq (by rw [mean_right]; rfl)
  have a (code) (t set) : reply code (.publish cls rho) { j.s with tries := t, set := set } =
      pure (some j.s.T, { j.s with named := some (cls, rho), tries := t, set := set }) := congrArg pure (if_pos e)
  rw [show reply (simulate C) (.publish cls rho) j.s = _ from a _ j.s.tries j.s.set]
  simp only [a, fixed_pure, mean_pure]
  by_cases G : Chain.Good cls j.s.A
  swap; · exact (dead (_, { j.s with named := some (cls, rho) }, _) ⟨(cls, rho), rfl, G⟩).trans_le zero_le
  exact (H (some j.s.T) { j with s := { j.s with named := some (cls, rho) } } ⟨by rintro _ ⟨⟩; exact G, I.short, I.few, I.nodup,
    fun a ha => (let ⟨_, h, _⟩ := I.inside a ha; nomatch e.symm.trans h), I.outside, I.owned⟩).trans_eq (by rw [mean_right]; rfl)
theorem other_block (no a) : Other (.use (.block no a)) := nofun
theorem other_test (no k c) : Other (.use (.test no k c)) := nofun
theorem other_release (no k) : Other (.use (.release no k)) := nofun
variable {C g}
theorem unnamed {u} (hx : Other (.use u)) {F F'} (H : Carried C g F F') {j : Ghost} (I : j.Inv g) (e : j.s.named = none) :
    mean (fixed g (bookHost C (.use u) j.left)) F ≤ factor C j.s.tries.mus.length *
      mean j.right (fun t => mean (mid C g true (.use u) t) F') + slack C g j.s.tries.mus.length := by
  have := H none j I
  rw [mean_book]
  simp only [mean_right, Ghost.at, mid_other C g true hx, reply, e, fixed_pure, mean_map, mean_pure] at this ⊢
  cases u <;> exact this
theorem mean_at {u} (hx : Other (.use u)) {j : Ghost} {n} (e : j.s.named = some n) (F' V) : mean (mid C g true (.use u) (j.at V)) F' =
    mean (fixed (rd g (under j.own V j.s.set)) (sparse C n.1.row (j.s.pk n.2) j.s.T u (zero V j.s.tries, upper j.own V j.s.set))) fun y =>
      y.elim (F' (none, j.at V)) fun x => F' (some x.1, { j.s with tries := x.2.1, set := x.2.2 }, (j.at V).2) := by
  rw [Ghost.at, mid_other C g true hx, mean_map, mean_reply (s := { j.s with tries := zero V j.s.tries, set := upper j.own V j.s.set }) _ _ e]
  exact congrArg _ (funext fun y => by cases y <;> rfl)
variable (C g)
theorem steps_block (no a) : Steps C g (.use (.block no a)) := fun F F' _ _ _ H j I => by
  rcases e : j.s.named with _ | n
  · exact unnamed (other_block no a) H I e
  rw [mean_book, mean_reply g _ e]
  simp only [mean_right, mean_at (other_block no a) e, sparse, simulate, zero_lookup,
    Option.map_eq_none_iff, show ∀ V, (zero V j.s.tries).blocks.length = _ from fun V => List.length_map ..]
  split_ifs with c
  swap; · simp only [fixed_pure, mean_pure, Option.elim]; exact (H none j I).trans_eq (by rw [mean_right])
  simp only [fixed_map, Shared.Gauss.Core.Anew.fixed_sample, mean_map, Option.elim]
  rw [mean_comm, ← mean_mul, ← mean_add_const]
  refine mean_mono _ fun τ hτ => ?_
  have made (k) : (τ k).stage = .made := (Chain.Dither.made_blank hτ k).2
  have get (m k) : Attempts.get { j.s.tries with blocks := j.s.tries.blocks ++ [(no, τ)] } m k = j.s.tries.get m k ∨
      j.s.tries.get m k = none ∧ ∀ x, Attempts.get { j.s.tries with blocks := j.s.tries.blocks ++ [(no, τ)] } m k = some x → x.stage = .made := by
    simp only [Attempts.get, List.lookup_append]
    rcases j.s.tries.blocks.lookup m with _ | b
    · refine .inr ⟨rfl, fun x h => ?_⟩
      simp only [Option.none_or, List.lookup_cons, List.lookup_nil] at h
      split at h
      · cases h; exact made k
      · cases h
    · exact .inl rfl
  have := H (some fun i => (τ i).e) { j with s := { j.s with tries := { j.s.tries with blocks := j.s.tries.blocks ++ [(no, τ)] } } }
    ⟨I.good, I.short, I.few, I.nodup, fun a ha => ?_, fun a ha x h => ?_, I.owned⟩
  · simp only [mean_right, Ghost.at, zero, List.map_append, List.map_cons, List.map_nil, blank_made _ (made _)] at this ⊢
    exact this
  · obtain ⟨m, hm, x, hx, f⟩ := I.inside a ha
    exact ⟨m, hm, x, (get _ _).elim (·.trans hx) fun z => (nomatch hx.symm.trans z.1), f⟩
  · exact (get _ _).elim (fun z => I.outside a ha x (z ▸ h)) fun z => z.2 x h

variable {C g}
/-- An opened attempt moves to a new stage. -/
theorem Ghost.Inv.move {j : Ghost} (I : j.Inv g) {n no k} {τ : Attempt} (hn : j.s.named = some n) (m : (no, k) ∈ j.l)
    (s : Box.Stage) (p) (B : Book) (e : B.opened = j.B.opened) (sub : j.B.released ⊆ B.released) (f : Fits g n.1.row B (no, k) p s) :
    Ghost.Inv g { j with s := { j.s with tries := j.s.tries.put no k { τ with stage := s } }, B := B, law := update j.law (no, k) p } := by
  refine ⟨I.good, I.short, I.few, I.nodup, fun a ha => ?_, fun a ha x hx => ?_, fun y a o => e ▸ I.owned y a o⟩
  · obtain ⟨n', hn', x, hx, fx⟩ := I.inside a ha
    obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
    by_cases c : a = (no, k)
    · subst c; exact ⟨n, hn, _, by rw [get_put, hx, Option.map_some, if_pos rfl], by dsimp only; rwa [update_self]⟩
    · refine ⟨n, hn, x, by rw [get_put, hx, Option.map_some, if_neg c], ?_⟩
      dsimp only; rw [update_of_ne c]
      revert fx; cases x.stage <;> try exact id
      exact fun ⟨v, z, a, b⟩ => ⟨v, z, a, fun t d hd => sub (b t d (e ▸ hd))⟩
  · rw [get_put, Option.map_eq_some_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [if_neg fun c : a = (no, k) => ha (c ▸ m)]; exact I.outside a ha z hz
theorem Ghost.Inv.held {j : Ghost} (I : j.Inv g) {n no k τ} (hn : j.s.named = some n) (h : j.s.tries.get no k = some τ)
    (ne : τ.stage ≠ .made) : (no, k) ∈ j.l ∧ Fits g n.1.row j.B (no, k) (j.law (no, k)) τ.stage := by
  have m : (no, k) ∈ j.l := by_contra fun c => ne (I.outside _ c τ h)
  obtain ⟨n', hn', x, hx, f⟩ := I.inside _ m
  obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
  exact ⟨m, Option.some.inj (hx.symm.trans h) ▸ f⟩
theorem of_settled {v b x} (h : x ∈ (settled g v b).support) : x.1 = v ∧ x.2.1 = b := by
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨rfl, rfl⟩
theorem of_tested {r v x} (h : x ∈ (tested g r v).support) : x.1 = v := by
  obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (of_settled h).1
variable (C g)
theorem steps_test (no k c) : Steps C g (.use (.test no k c)) := fun F F' _ _ _ H j I => by
  rcases hn : j.s.named with _ | n
  · exact unnamed (other_test no k c) H I hn
  have same := H none j I
  rw [mean_book, mean_reply g _ hn]
  simp only [mean_right, mean_at (other_test no k c) hn, sparse, simulate, zero_get, fixed_pure,
    mean_pure] at same ⊢
  rcases h : j.s.tries.get no k with _ | ⟨x, E, r, a, e, y, _ | ⟨mu, w, p⟩ | _ | _⟩ <;>
    simp only [Option.map_some, Option.map_none, blank, fixed_map, Shared.Gauss.Core.Anew.fixed_sample, fixed_pure, mean_pure, mean_map,
      Option.elim] <;> try exact same
  obtain ⟨m, f⟩ := I.held hn h nofun
  let j' (v) : Ghost := { j with
    s := { j.s with tries := j.s.tries.put no k ⟨x, E, r, a, e, y, .gated mu w p c v⟩ }, law := update j.law (no, k) (tested g n.1.row v) }
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) ((mean_draws_show (0, false, 0) I.nodup m f Prod.fst (fun _ _ => of_tested)
    fun v V => F' (some v, (j' v).at V)).symm.trans (congrArg _ (funext fun V => ?_))))
  · rw [← mean_mul, ← mean_add_const]
    refine mean_mono _ fun v _ => ?_
    have := H (some v) (j' v) (I.move (τ := ⟨x, E, r, a, e, y, .made⟩) hn m (.gated mu w p c v) _ j.B rfl (fun _ => id) rfl)
    rw [mean_right] at this; exact this
  · simp only [j', Ghost.at, zero_put', blank]; rfl
theorem steps_release (no k) : Steps C g (.use (.release no k)) := fun F F' _ _ _ H j I => by
  rcases hn : j.s.named with _ | n
  · exact unnamed (other_release no k) H I hn
  have same := H none j I
  rw [mean_book, mean_reply g _ hn]
  simp only [mean_right, mean_at (other_release no k) hn, sparse, simulate, zero_get, fixed_pure,
    mean_pure] at same ⊢
  rcases h : j.s.tries.get no k with _ | ⟨x, E, r, a, e, y, _ | _ | ⟨mu, w, _ | p, c, v⟩ | _⟩ <;>
    simp only [Option.map_some, Option.map_none, blank, fixed_pure, mean_pure, Option.elim] <;> try exact same
  obtain ⟨m, f⟩ := I.held hn h nofun
  by_cases hc : p.c = c
  swap; · simp only [if_neg hc, fixed_pure, mean_pure]; exact same
  simp only [if_pos hc, fixed_map, Shared.Gauss.Core.Anew.fixed_sample, mean_map]
  let s' : Chain.State := { j.s with tries := j.s.tries.put no k ⟨x, E, r, a, e, y, .done⟩ }
  let j' (z : Bool) : Ghost := { j with
    s := s', law := update j.law (no, k) (settled g v z)
    B := j.B.note s' (.use (.release no k)) (some (if z then some (modq y.1) else none)) }
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) ((mean_draws_show (0, false, 0) I.nodup m (f := settled g v) f (·.2.1)
    (fun _ _ h => (of_settled h).2)
    fun z V => F' (some (if z then some (modq y.1) else none), (j' z).at V)).symm.trans (congrArg _ (funext fun V => ?_))))
  · rw [← mean_mul, ← mean_add_const]
    refine mean_mono _ fun z _ => ?_
    have := H (some (if z then some (modq y.1) else none)) (j' z) (I.move (τ := ⟨x, E, r, a, e, y, .made⟩) hn m .done _ _ ?_ ?_ ⟨_, _, rfl, ?_⟩)
    · rw [mean_right] at this; exact this
    · cases z <;> rfl
    · cases z; exacts [fun _ => id, List.subset_append_right ..]
    · rintro (rfl : z = true) d hd; exact List.mem_append_left _ (Option.mem_toList.2 hd)
  · simp only [j', s', Ghost.at, zero_put', blank]
    cases (V (no, k)).2.1 <;> simp <;> rfl
end MoulinMajority.Strong.Spare
