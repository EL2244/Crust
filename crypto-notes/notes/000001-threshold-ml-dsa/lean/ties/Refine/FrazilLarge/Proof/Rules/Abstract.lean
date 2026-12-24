import Refine.FrazilLarge.Statement.Rules
/-! # The rules on sets of free names -/
noncomputable section
namespace Refine.FrazilLarge.Holder.Rule
open Classical
open Common (Bytes)
open Refine.Frazil (Ident)

structure Row where (n : Ident) (S : List ℕ) (μ : Bytes) (l k : List Ident) (num : Prop) (sent : ℕ)
structure St where (C K A : Ident → Prop) (rows : List Row)
def Q (before : List Event) (e : Event) : Prop := let Open (n : Ident) := ∀ j, Event.shown n j ∉ before
  match e with
  | .listed _ _ _ l _ => l.Nodup ∧ ∀ early n S μ l' k late, before = early ++ .listed n S μ l' k :: late →
      ∀ i, ∀ a ∈ l'[i]?, a ∈ l → ∃ j < i, .shown n j ∈ late
  | .numbered n => Open n ∧ ∃ S μ l k, .listed n S μ l k ∈ before
  | .sent n i a => Open n ∧ .numbered n ∈ before ∧ (∃ S μ l k, .listed n S μ l k ∈ before ∧ l[i]? = some a) ∧ (i = 0 ∨ ∃ a', .sent n (i - 1) a' ∈ before)
  | .shown n i => Open n ∧ ∃ a, .sent n i a ∈ before
def coinOf : Event → Option Ident | .listed n .. => some n | _ => none
def kitsOf : Event → List Ident | .listed _ _ _ _ k => k | _ => []
def sentOf : Event → Option (Ident × ℕ) | .sent n i _ => some (n, i) | _ => none
def numOf : Event → Option Ident | .numbered n => some n | _ => none
structure Good (log : List Event) : Prop where
  coins : (log.filterMap coinOf).Nodup
  kits : (log.flatMap kitsOf).Nodup
  sents : (log.filterMap sentOf).Nodup
  nums : (log.filterMap numOf).Nodup
  order : ∀ before e after, log = before ++ e :: after → Q before e

variable {log : List Event} {e : Event}
theorem nodup_snoc {β : Type} (f : Event → Option β) (h : (log.filterMap f).Nodup) (h' : ∀ x ∈ f e, ∀ e' ∈ log, f e' ≠ some x) :
    ((log ++ [e]).filterMap f).Nodup := by
  rw [List.filterMap_append, List.nodup_append]
  refine ⟨h, by cases hf : f e <;> simp [hf], fun a ha b hb => ?_⟩
  obtain ⟨e', h1, h2⟩ := List.mem_filterMap.1 ha
  rintro rfl
  exact h' a (by simpa using hb) e' h1 h2
theorem Good.snoc (h : Good log) (q : Q log e) (c : ∀ x ∈ coinOf e, ∀ e' ∈ log, coinOf e' ≠ some x)
    (k : (kitsOf e).Nodup ∧ ∀ x ∈ kitsOf e, ∀ e' ∈ log, x ∉ kitsOf e') (s : ∀ x ∈ sentOf e, ∀ e' ∈ log, sentOf e' ≠ some x)
    (n : ∀ x ∈ numOf e, ∀ e' ∈ log, numOf e' ≠ some x) : Good (log ++ [e]) := by
  refine ⟨nodup_snoc _ h.coins c, ?_, nodup_snoc _ h.sents s, nodup_snoc _ h.nums n, fun before x after hx => ?_⟩
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨h.kits, by simpa using k.1, fun a ha b hb => ?_⟩
    obtain ⟨e', h1, h2⟩ := List.mem_flatMap.1 ha
    rintro rfl
    exact k.2 a (by simpa using hb) e' h1 h2
  · rcases List.eq_nil_or_concat after with rfl | ⟨a, y, rfl⟩
    · obtain ⟨rfl, h2⟩ := List.append_inj' hx rfl
      obtain rfl : e = x := by simpa using h2
      exact q
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hx
      exact h.order _ _ _ (List.append_inj' hx rfl).1
theorem Good.prefix (h : Good log) {a b} (e : log = a ++ b) : Good a := by
  subst e
  refine ⟨?_, ?_, ?_, ?_, fun x y z hx => h.order x y (z ++ b) (by simp [hx])⟩
  · have := h.coins; rw [List.filterMap_append] at this; exact this.of_append_left
  · have := h.kits; rw [List.flatMap_append] at this; exact this.of_append_left
  · have := h.sents; rw [List.filterMap_append] at this; exact this.of_append_left
  · have := h.nums; rw [List.filterMap_append] at this; exact this.of_append_left
/-- A step stands after its List. -/
theorem Good.needs (h : Good log) {n} (e : .numbered n ∈ log ∨ (∃ i a, .sent n i a ∈ log) ∨ ∃ i, .shown n i ∈ log) :
    ∃ S μ l k, .listed n S μ l k ∈ log := by
  have s : ∀ {log : List Event}, Good log → ∀ i a, .sent n i a ∈ log → ∃ S μ l k, .listed n S μ l k ∈ log := fun h i a e => by
    obtain ⟨x, y, rfl⟩ := List.append_of_mem e
    obtain ⟨-, -, ⟨S, μ, l, k, m, -⟩, -⟩ := h.order _ _ _ rfl
    exact ⟨S, μ, l, k, by simp [m]⟩
  rcases e with e | ⟨i, a, e⟩ | ⟨i, e⟩
  · obtain ⟨x, y, rfl⟩ := List.append_of_mem e
    obtain ⟨-, S, μ, l, k, m⟩ := h.order _ _ _ rfl
    exact ⟨S, μ, l, k, by simp [m]⟩
  · exact s h i a e
  · obtain ⟨x, y, rfl⟩ := List.append_of_mem e
    obtain ⟨-, a, m⟩ := h.order _ _ _ rfl
    exact s h i a (by simp [m])
theorem Good.same (h : Good log) {n S μ l k S' μ' l' k'} (a : .listed n S μ l k ∈ log) (b : .listed n S' μ' l' k' ∈ log) : l = l' := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem a
  have := h.coins
  rw [List.filterMap_append, List.nodup_append, List.filterMap_cons] at this
  simp only [coinOf, List.nodup_cons] at this
  rcases List.mem_append.1 b with b | b
  · exact absurd rfl (this.2.2 n (List.mem_filterMap.2 ⟨_, b, rfl⟩) n (by simp))
  · rcases List.mem_cons.1 b with b | b
    · cases b; rfl
    · exact (this.2.1.1 (List.mem_filterMap.2 ⟨_, b, rfl⟩)).elim
theorem Good.late (h : Good log) {early n S μ l k late j} (e : log = early ++ .listed n S μ l k :: late) (s : .shown n j ∈ log) : .shown n j ∈ late := by
  subst e
  rcases List.mem_append.1 s with s | s
  · obtain ⟨S', μ', l', k', m⟩ := (h.prefix rfl).needs (.inr (.inr ⟨j, s⟩))
    have := h.coins
    rw [List.filterMap_append, List.nodup_append] at this
    exact absurd rfl (this.2.2 n (List.mem_filterMap.2 ⟨_, m, rfl⟩) n (by simp [coinOf]))
  · simpa using s

structure Fits (r : Row) (log : List Event) : Prop where
  listed : .listed r.n r.S r.μ r.l r.k ∈ log
  num : .numbered r.n ∈ log ↔ r.num
  sent : ∀ i, (∃ a, .sent r.n i a ∈ log) ↔ i < r.sent
  open' : ∀ j, .shown r.n j ∉ log
  own : ∀ x ∈ r.l, ∀ n S μ l k j, .listed n S μ l k ∈ log → n ≠ r.n → l[j]? = some x → ∃ j' < j, .shown n j' ∈ log
structure Inv (σ : St) (seen : List Bytes) (log : List Event) : Prop where
  good : Good log
  names : ∀ n S μ l k, .listed n S μ l k ∈ log → ∀ x ∈ n :: l ++ k, x.1 ∈ seen
  free : ∀ x, σ.C x ∨ σ.K x ∨ σ.A x → x.1 ∈ seen
  final : ∀ n S μ l k, .listed n S μ l k ∈ log → ¬ σ.C n ∧ (∀ x ∈ k, ¬ σ.K x) ∧ ∀ j x, l[j]? = some x → (∀ j' < j, .shown n j' ∉ log) → ¬ σ.A x
  apart : (σ.rows.map (·.n)).Nodup
  rows : ∀ r ∈ σ.rows, Fits r log

variable {σ σ' : St} {seen : List Bytes}
theorem Inv.new : Inv ⟨fun _ => False, fun _ => False, fun _ => False, []⟩ [] [] :=
  ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp, by simp⟩
/-- Items are erased or come with a new digest, and lists close. -/
theorem Inv.less (h : Inv σ seen log) (γ : Option Bytes) (new : ∀ x ∈ γ, x ∉ seen) (c : ∀ x, σ'.C x → σ.C x ∨ γ = some x.1)
    (k : ∀ x, σ'.K x → σ.K x ∨ γ = some x.1) (a : ∀ x, σ'.A x → σ.A x ∨ γ = some x.1) (r : σ'.rows.Sublist σ.rows) :
    Inv σ' (seen ++ γ.toList) log := by
  have old {x : Ident} (hx : x.1 ∈ seen) : γ ≠ some x.1 := fun e => new _ e hx
  refine ⟨h.good, fun n S μ l k m x hx => List.mem_append_left _ (h.names _ _ _ _ _ m x hx), fun x hx => ?_, fun n S μ l k' m => ?_,
    h.apart.sublist (r.map _), fun x hx => h.rows x (r.subset hx)⟩
  · by_cases e : γ = some x.1
    · simp [e]
    · exact List.mem_append_left _ (h.free x (hx.imp (fun z => (c x z).resolve_right e)
        (Or.imp (fun z => (k x z).resolve_right e) fun z => (a x z).resolve_right e)))
  · obtain ⟨f1, f2, f3⟩ := h.final _ _ _ _ _ m
    have s := h.names _ _ _ _ _ m
    exact ⟨fun x => (c _ x).elim f1 (old (s _ (by simp))), fun x hx y => (k _ y).elim (f2 x hx) (old (s _ (by simp [hx]))),
      fun j x hx u y => (a _ y).elim (f3 j x hx u) (old (s _ (by simp [List.mem_of_getElem? hx])))⟩
theorem Fits.other {r : Row} (h : Fits r log) (l : ∀ n S μ l k, e ≠ .listed n S μ l k) (n : e ≠ .numbered r.n) (s : ∀ i a, e ≠ .sent r.n i a)
    (o : ∀ j, e ≠ .shown r.n j) : Fits r (log ++ [e]) :=
  ⟨by simp [h.listed], by simp [h.num, n.symm], fun i => by rw [← h.sent]; simp [fun a => (s i a).symm], fun j => by simp [h.open' j, (o j).symm],
    fun x hx n S μ l' k j m u v => by
      obtain ⟨j', a, b⟩ := h.own x hx n S μ l' k j (by simpa [(l n S μ l' k).symm] using m) u v
      exact ⟨j', a, by simp [b]⟩⟩
theorem ne_of_apart {a b : List Row} {r x : Row} (h : ((a ++ r :: b).map (·.n)).Nodup) (hx : x ∈ a ∨ x ∈ b) : x.n ≠ r.n := by
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
  rcases hx with hx | hx
  · exact h.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
  · intro e; exact h.2.1.1 (e ▸ List.mem_map_of_mem hx)
/-- An event that lists nothing, shows nothing and moves the row r. -/
theorem Inv.moves {C K A a b} {r r' : Row} (h : Inv ⟨C, K, A, a ++ r :: b⟩ seen log) (g : Good (log ++ [e])) (e1 : r'.n = r.n)
    (ev : e = .numbered r.n ∨ ∃ i x, e = .sent r.n i x) (f : Fits r' (log ++ [e])) : Inv ⟨C, K, A, a ++ r' :: b⟩ seen (log ++ [e]) := by
  have nl : ∀ n S μ l k, e ≠ .listed n S μ l k := by rcases ev with rfl | ⟨i, x, rfl⟩ <;> simp
  have ns : ∀ n j, e ≠ .shown n j := by rcases ev with rfl | ⟨i, x, rfl⟩ <;> simp
  refine ⟨g, fun n S μ l k m => h.names n S μ l k (by simpa [(nl n S μ l k).symm] using m), h.free, fun n S μ l k m => ?_, by simpa [e1] using h.apart, fun x hx => ?_⟩
  · obtain ⟨f1, f2, f3⟩ := h.final n S μ l k (by simpa [(nl n S μ l k).symm] using m)
    exact ⟨f1, f2, fun j x hx u => f3 j x hx fun j' hj v => u j' hj (by simp [v])⟩
  · by_cases c : x = r'
    · exact c ▸ f
    · have hx : x ∈ a ∨ x ∈ b := by simpa [c] using hx
      have ne := ne_of_apart h.apart hx
      refine (h.rows x (by simp; tauto)).other nl ?_ ?_ (ns _) <;> rcases ev with rfl | ⟨i, y, rfl⟩ <;> simp [ne.symm]
theorem Inv.number {C K A a b} {r : Row} (h : Inv ⟨C, K, A, a ++ r :: b⟩ seen log) (u : ¬ r.num) {p : Prop} (hp : p) :
    Inv ⟨C, K, A, a ++ { r with num := p } :: b⟩ seen (log ++ [.numbered r.n]) := by
  have f := h.rows r (by simp)
  refine h.moves (h.good.snoc ⟨f.open', _, _, _, _, f.listed⟩ (by simp [coinOf]) (by simp [kitsOf]) (by simp [sentOf]) ?_) rfl (.inl rfl)
    ⟨by simp [f.listed], by simp [hp], fun i => by simpa using f.sent i, by simpa using f.open', fun x hx n S μ l k j m v w => ?_⟩
  · rintro x hx e' he h'
    obtain rfl : r.n = x := by simpa [numOf] using hx
    cases e' <;> simp [numOf] at h'
    exact u (f.num.1 (h' ▸ he))
  · simpa using f.own x hx n S μ l k j (by simpa using m) v w
theorem Inv.send {C K A a b} {r : Row} (h : Inv ⟨C, K, A, a ++ r :: b⟩ seen log) (u : r.num) {x} (hx : r.l[r.sent]? = some x) :
    Inv ⟨C, K, A, a ++ { r with sent := r.sent + 1 } :: b⟩ seen (log ++ [.sent r.n r.sent x]) := by
  have f := h.rows r (by simp)
  refine h.moves (h.good.snoc ⟨f.open', f.num.2 u, ⟨_, _, _, _, f.listed, hx⟩, ?_⟩ (by simp [coinOf]) (by simp [kitsOf]) ?_ (by simp [numOf])) rfl
    (.inr ⟨_, _, rfl⟩) ⟨by simp [f.listed], by simpa using f.num, fun i => ?_, by simpa using f.open', fun y hy n S μ l k j m v w => ?_⟩
  · rcases Nat.eq_zero_or_pos r.sent with z | z
    exacts [.inl z, .inr ((f.sent _).2 (by omega))]
  · rintro y hy e' he h'
    obtain rfl : (r.n, r.sent) = y := by simpa [sentOf] using hy
    cases e' <;> simp [sentOf] at h'
    exact absurd ((f.sent r.sent).1 ⟨_, h'.1 ▸ h'.2 ▸ he⟩) (lt_irrefl _)
  · have := f.sent i
    simp only [List.mem_append, List.mem_singleton, Event.sent.injEq, true_and, exists_or, this]
    constructor
    · rintro (c | ⟨_, c, -⟩) <;> omega
    · intro c
      rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | c
      exacts [.inl c, .inr ⟨x, c, rfl⟩]
  · simpa using f.own y hy n S μ l k j (by simpa using m) v w
/-- A true showing frees the attempts at later positions. -/
theorem Inv.show {C K A A' a b} {r : Row} (h : Inv ⟨C, K, A, a ++ r :: b⟩ seen log) {i} (u : i < r.sent)
    (hA : ∀ x, A' x → A x ∨ ∃ j > i, r.l[j]? = some x) : Inv ⟨C, K, A', a ++ b⟩ seen (log ++ [.shown r.n i]) := by
  have f := h.rows r (by simp)
  have nd : r.l.Nodup := by
    obtain ⟨x, y, e⟩ := List.append_of_mem f.listed
    exact (h.good.order _ _ _ e).1
  refine ⟨h.good.snoc ⟨f.open', (f.sent i).2 u⟩ (by simp [coinOf]) (by simp [kitsOf]) (by simp [sentOf]) (by simp [numOf]),
    fun n S μ l k m => h.names n S μ l k (by simpa using m), fun x hx => ?_, fun n S μ l k m => ?_, h.apart.sublist (by simp), fun x hx => ?_⟩
  · rcases hx with hx | hx | hx
    · exact h.free x (.inl hx)
    · exact h.free x (.inr (.inl hx))
    · rcases hA x hx with c | ⟨j, -, c⟩
      exacts [h.free x (.inr (.inr c)), h.names _ _ _ _ _ f.listed x (by simp [List.mem_of_getElem? c])]
  · have m : Event.listed n S μ l k ∈ log := by simpa using m
    obtain ⟨f1, f2, f3⟩ := h.final n S μ l k m
    refine ⟨f1, f2, fun j x hx v w => ?_⟩
    rcases hA x w with c | ⟨j', lt, c⟩
    · exact f3 j x hx (fun j' hj z => v j' hj (by simp [z])) c
    · by_cases e : n = r.n
      · subst e
        obtain rfl := h.good.same m f.listed
        obtain rfl : j = j' := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hx).1 nd).1 (hx.trans c.symm)
        exact v i lt (by simp)
      · obtain ⟨z, z1, z2⟩ := f.own x (List.mem_of_getElem? c) n S μ l k j m e hx
        exact v z z1 (by simp [z2])
  · have hx : x ∈ a ∨ x ∈ b := by simpa using hx
    exact (h.rows x (by simp; tauto)).other (by simp) (by simp) (by simp) (by simp [(ne_of_apart h.apart hx).symm])
/-- List takes free items. -/
theorem Inv.list {C K A C' K' A' rows} {r : Row} (h : Inv ⟨C, K, A, rows⟩ seen log) (c : C r.n) (k : ∀ x ∈ r.k, K x) (a : ∀ x ∈ r.l, A x)
    (nd : r.l.Nodup ∧ r.k.Nodup) (u : ¬ r.num ∧ r.sent = 0) (c' : ∀ x, C' x → C x ∧ x ≠ r.n) (k' : ∀ x, K' x → K x ∧ x ∉ r.k)
    (a' : ∀ x, A' x → A x ∧ x ∉ r.l) : Inv ⟨C', K', A', rows ++ [r]⟩ seen (log ++ [.listed r.n r.S r.μ r.l r.k]) := by
  have new : ∀ S μ l k, Event.listed r.n S μ l k ∉ log := fun S μ l k m => (h.final _ _ _ _ _ m).1 c
  have shown : ∀ x ∈ r.l, ∀ n S μ l k j, Event.listed n S μ l k ∈ log → l[j]? = some x → ∃ j' < j, Event.shown n j' ∈ log :=
    fun x hx n S μ l k j m v => by
      by_contra z
      exact (h.final _ _ _ _ _ m).2.2 j x v (fun j' hj w => z ⟨j', hj, w⟩) (a x hx)
  have none (z) : False := let ⟨_, _, _, _, m⟩ := h.good.needs (n := r.n) z; new _ _ _ _ m
  refine ⟨h.good.snoc ⟨nd.1, fun early n S μ l k late e i x hx hl => ?_⟩ ?_ ⟨nd.2, fun x hx e' he h' => ?_⟩ (by simp [sentOf]) (by simp [numOf]),
    fun n S μ l k₀ m x hx => ?_, fun x hx => h.free x (hx.imp (fun z => (c' x z).1) (Or.imp (fun z => (k' x z).1) fun z => (a' x z).1)),
    fun n S μ l k₀ m => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨j, j1, j2⟩ := shown x hl n S μ l k i (by simp [e]) hx
    exact ⟨j, j1, h.good.late e j2⟩
  · rintro x hx e' he h'
    obtain rfl : r.n = x := by simpa [coinOf] using hx
    cases e' <;> simp [coinOf] at h'
    exact new _ _ _ _ (h' ▸ he)
  · cases e' <;> simp [kitsOf] at h'
    exact (h.final _ _ _ _ _ he).2.1 x h' (k x hx)
  · rcases List.mem_append.1 m with m | m
    · exact h.names _ _ _ _ _ m x hx
    · obtain ⟨rfl, -, -, rfl, rfl⟩ : n = r.n ∧ S = r.S ∧ μ = r.μ ∧ l = r.l ∧ k₀ = r.k := by simpa using m
      rcases (by simpa using hx : x = r.n ∨ x ∈ r.l ∨ x ∈ r.k) with rfl | hx | hx
      exacts [h.free _ (.inl c), h.free _ (.inr (.inr (a x hx))), h.free _ (.inr (.inl (k x hx)))]
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨f1, f2, f3⟩ := h.final _ _ _ _ _ m
      exact ⟨fun z => f1 (c' _ z).1, fun x hx z => f2 x hx (k' _ z).1, fun j x hx v z => f3 j x hx (fun j' hj w => v j' hj (by simp [w])) (a' _ z).1⟩
    · obtain ⟨rfl, -, -, rfl, rfl⟩ : n = r.n ∧ S = r.S ∧ μ = r.μ ∧ l = r.l ∧ k₀ = r.k := by simpa using m
      exact ⟨fun z => (c' _ z).2 rfl, fun x hx z => (k' _ z).2 hx, fun j x hx _ z => (a' _ z).2 (List.mem_of_getElem? hx)⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.apart, by simp, fun x hx y hy e => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain rfl : y = r.n := by simpa using hy
    exact new _ _ _ _ (e ▸ (h.rows z hz).listed)
  · rcases List.mem_append.1 hx with hx | hx
    · have f := h.rows x hx
      refine ⟨by simp [f.listed], by simpa using f.num, by simpa using f.sent, by simpa using f.open', fun y hy n S μ l k₀ j m v w => ?_⟩
      rcases List.mem_append.1 m with m | m
      · obtain ⟨j', j1, j2⟩ := f.own y hy n S μ l k₀ j m v w
        exact ⟨j', j1, by simp [j2]⟩
      · obtain ⟨rfl, -, -, rfl, rfl⟩ : n = r.n ∧ S = r.S ∧ μ = r.μ ∧ l = r.l ∧ k₀ = r.k := by simpa using m
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
        exact absurd (a y (List.mem_of_getElem? w)) ((h.final _ _ _ _ _ f.listed).2.2 i y hi fun j' _ => f.open' j')
    · obtain rfl : x = r := by simpa using hx
      refine ⟨by simp, ⟨fun z => (none (.inl (by simpa using z))).elim, fun z => (u.1 z).elim⟩, fun i => ⟨fun ⟨y, z⟩ => (none (.inr (.inl ⟨i, y, by simpa using z⟩))).elim,
        fun z => by omega⟩, fun j z => none (.inr (.inr ⟨j, by simpa using z⟩)), fun y hy n S μ l k₀ j m v w => ?_⟩
      obtain ⟨j', j1, j2⟩ := shown y hy n S μ l k₀ j (by simpa [v] using m) w
      exact ⟨j', j1, by simp [j2]⟩

end Refine.FrazilLarge.Holder.Rule
