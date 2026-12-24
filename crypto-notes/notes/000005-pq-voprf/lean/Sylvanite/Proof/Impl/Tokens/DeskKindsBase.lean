import Sylvanite.Spec.Tokens.DeskKinds
import Sylvanite.Proof.Impl.Tokens.DeskFactsSpread
import Sylvanite.Proof.Impl.Tokens.DirKeys
/-! Moves of the ideal client; keys and counts. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate Impl.Tok.Cl
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} {Λ : Keys.Lists} {F : Feed Λ} {l : Limits}
  {D P w o : ℕ} {k : Kind} {Y : Simulation M G RG} {s s' : Scene Λ Y} {q : Query Λ} {h : ℕ} {j : Job}

theorem Yields.bis {Q : Type} {R : Q → Type} {α β} {Φ : α → β → Prop} {c : Comp Q R α} {c' a} (b : Bis Φ c c') (y : Yields c a) :
    ∃ a', Φ a a' := by
  induction b with
  | pure e => cases y; exact ⟨_, e⟩
  | query _ _ ih => cases y; exact ih _ ‹_›
  | sample _ _ ih => cases y; exact ih _ ‹_›

theorem Moves.step (m : Moves F l D P k Y s q s') : Step F D P k s.1 q s'.1 :=
  let ⟨_, y⟩ := m; let ⟨_, _, e⟩ := y.bis (step_bis q s.1 s.2); e

theorem go_fin {s : Ideal Λ} {x c} (σ) (e : s.jobs h = some j) (f : s.clients j.owner = some c) (it : InTime j s.now.1 x)
    (n : j.phase ≠ .list) : Bis (fun o _ => ∃ p' key, Follows j.phase p' (Good P c.2 j s.now.1 x) (s.issued (era P s.now.1 + 1)).isSome ∧
      o.2.1 = s.fin P k h j c x p' key) (ideal F l D P k Y (.go h x) (s, σ)) (ideal F l D P k Y (.go h x) (s, σ)) := by
  obtain ⟨o₀, op, site, used, ph, bg, sh, ce, fr⟩ := j
  have n₁ : ¬ (ph = .idle ∨ 300 < x.jitter ∨ ph = .list ∧ ¬ F.Admits s.now x) := by
    rintro (z | z | z); exacts [it.1 z, z.not_ge it.2.1, n z.1]
  have n₂ : ¬ bg + (if op = 1#u8 then 3600 else 300) < s.now.1 + x.jitter := not_lt.2 it.2.2
  dsimp only at f
  simp only [ideal, e, f, Option.bind_some, Option.map_some, if_neg n₁, if_neg n₂, Ideal.fin, Good, Follows]
  generalize bit P c.2 _ s.now.1 x.jitter = β
  by_cases g : (x.fault = none ∨ ph = .list) ∧ ph.wants β = true
  all_goals cases ph
  case pos.idle | neg.idle => exact (n₁ (.inl rfl)).elim
  case pos.take =>
    simp only [if_pos g]
    exact (Bis.refl _).map fun _ _ _ => ⟨.idle, none, .inl rfl, rfl⟩
  case pos.look | pos.bar | pos.read => simp only [if_pos g]; refine .pure ?_; exact ⟨_, none, .inr ⟨g, rfl⟩, rfl⟩
  case pos.clear => simp only [if_pos g]; refine .pure ?_; exact ⟨.idle, none, .inl rfl, rfl⟩
  case neg.look | neg.take | neg.bar | neg.read | neg.clear =>
    simp only [if_neg g]; refine .pure ?_; exact ⟨.idle, none, .inl rfl, rfl⟩
  all_goals
    refine (Bis.refl _).map ?_
    rintro ⟨o, p', key, τ⟩ _ rfl
    exact ⟨_, key, next_or _, rfl⟩

/-- A write takes effect. -/
theorem Writes.fin (a : Writes P s.1 q h j) (n : j.phase.writes ≠ none) (m : Moves F l D P k Y s q s') : ∃ x c p' key,
    s.1.jobs h = some j ∧ s.1.clients j.owner = some c ∧ InTime j s.1.now.1 x ∧ Wrote P c.2 j s.1.now.1 x ∧
    s'.1 = s.1.fin P k h j c x p' key := by
  obtain ⟨x, c, rfl, e, f, a₁, a₂, a₃⟩ := a
  have it : InTime j s.1.now.1 x := ⟨fun z => n (by rw [z]; rfl), a₁, a₂⟩
  obtain ⟨_, y⟩ := m
  obtain ⟨_, p', key, -, z⟩ := y.bis (go_fin s.2 e f it fun z => n (by rw [z]; rfl))
  exact ⟨x, c, p', key, e, f, it, a₃, z⟩

theorem writes_of {s : Ideal Λ} {x c} (e : s.jobs h = some j) (f : s.clients j.owner = some c) (it : InTime j s.now.1 x)
    (a : Wrote P c.2 j s.now.1 x) : Writes P s (.go h x) h j := ⟨x, c, rfl, e, f, it.2.1, it.2.2, a⟩

theorem Later.ind {I : Ideal Λ → Prop} (st : ∀ s q u, I s → Step F D P k s q u → I u) (a : Later F l D P k Y s s') (b : I s.1) : I s'.1 := by
  induction a with
  | refl => exact b
  | tail _ m ih => obtain ⟨q, m⟩ := m; exact st _ q _ ih m.step

theorem Reached.wf (hP : 86400 ≤ P) (r : Reached F l D P k Y s) : Wf D P k s.1 :=
  Later.ind (fun _ _ _ y st => y.step hP st) r .init
theorem Reached.moves (r : Reached F l D P k Y s) (m : Moves F l D P k Y s q s') : Reached F l D P k Y s' := .tail r ⟨q, m⟩
theorem Reached.later (r : Reached F l D P k Y s) (m : Later F l D P k Y s s') : Reached F l D P k Y s' := .trans r m

/-! ### Keys -/

theorem fin_issued {s : Ideal Λ} {c x p' key} : let u := s.fin P k h j c x p' key
    u.issued = s.issued ∨ ∃ r, Selects P k s.now.2 (era P s.now.1) r ∧ s.issued (era P s.now.1 + 1) = none ∧
      u.issued = update s.issued (era P s.now.1 + 1) (some r) := by
  unfold Ideal.fin
  dsimp only
  split
  · cases key with
    | none => exact .inl rfl
    | some r =>
      simp only [Option.elim_some, Ideal.issue]
      split
      · rename_i z; exact .inr ⟨r, z.1, z.2, rfl⟩
      · exact .inl rfl
  · exact .inl rfl

theorem Step.issued {s u : Ideal Λ} (st : Step F D P k s q u) {m r} (e : s.issued m = some r) : u.issued m = some r := by
  cases st <;> try exact e
  rcases fin_issued with z | ⟨r', -, a, z⟩ <;> rw [z]
  · exact e
  · rw [update_of_ne (by rintro rfl; rw [a] at e; cases e), e]

def Keyed (P : ℕ) (k : Kind) (s : Ideal Λ) : Prop := Λ.Reached s.now.2 ∧ ∀ m r, s.issued (m + 1) = some r → Selects P k s.now.2 m r

theorem Keyed.step (hc : Λ.Sound w o (typ k)) (s : Ideal Λ) (q u) (y : Keyed P k s) (st : Step F D P k s q u) : Keyed P k u := by
  cases st <;> try exact y
  case go h x j c p' key _ _ _ _ =>
    have nw := (wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := c) (x := x) (p' := p') (key := key)).1
    rw [Keyed, nw]
    refine ⟨y.1, fun m r e => ?_⟩
    rcases fin_issued with z | ⟨r', b, a, z⟩ <;> rw [z] at e
    · exact y.2 m r e
    · rw [update_apply] at e
      split at e
      · rename_i v; cases e; cases Nat.succ.inj v; exact b
      · exact y.2 m r e
  case ask x =>
    have nx : ∀ z t, Keyed P k { s with now := (t, Λ.next z t s.now.2) } := fun z t => ⟨y.1.next .., fun m r e =>
      let ⟨d, n, e, a, b, c⟩ := y.2 m r e; ⟨d, n, e, a, ((hc _ y.1).2 z t).1 d n b, c⟩⟩
    cases x with
    | inr z => exact nx z _
    | inl t =>
      simp only [Keyed, Feed.pass, Sum.elim_inl]
      split
      · cases F.tick; exacts [y, nx _ t]
      · exact y

theorem selects_le {H : Λ.H} (c : Keys.Common w o (typ k) (Λ.Read H) (Λ.S H)) (hP : 86400 ≤ P) (ho : o ≤ P) {m m' r r'}
    (a : Selects P k H m r) (b : Selects P k H m' r') (le : m ≤ m') : ∃ e e', Λ.S H e ∧ Λ.S H e' ∧ r = vV e.key ∧ r' = vV e'.key ∧
      e.not_before ≤ e'.not_before ∧ e.kind = typ k ∧ e'.kind = typ k ∧ (m = m' → e = e') := by
  obtain ⟨d, n, e, t, a, rfl, p, b₁, z, rfl⟩ := a
  obtain ⟨d', n', e', t', a', rfl, p', b', z', rfl⟩ := b
  have u := c.back d _ d' _ t t' e a a' (p ▸ Nat.div_mul_le_self ..) (p' ▸ Nat.div_mul_le_self ..) b₁
  refine ⟨e, e', c.mem d _ a _ (Impl.Tok.waiting _ _ _ _ b₁).2.1, c.mem d' _ a' _ (Impl.Tok.waiting _ _ _ _ b').2.1, rfl, rfl,
    u.2 _ (show t.val ≤ t'.val by rw [p, p']; exact Nat.mul_le_mul_right _ le) b', (Impl.Tok.waiting _ _ _ _ b₁).1,
    (Impl.Tok.waiting _ _ _ _ b').1, fun x => ?_⟩
  have := Nat.lt_div_mul_add (a := n') (show 0 < P by omega)
  rw [x, add_mul] at z
  cases Result.ok_injective ((u.1 (UScalar.eq_of_val_eq (by rw [p, p', x])) (by omega)).symm.trans b'); rfl

theorem key_inj {a b : List U8} (e : Impl.bytesV a = Impl.bytesV b) : a = b := by
  refine List.map_injective_iff.2 ?_ e
  rintro ⟨_⟩ ⟨_⟩ ⟨⟩; rfl

theorem oneKey (hP : 86400 ≤ P) : OneKey F l D P k Y w o := by
  intro hc ho s r m x e
  have y : Keyed P k s.1 := Later.ind (Keyed.step hc) r ⟨.init, nofun⟩
  have c := (hc _ y.1).1
  refine ⟨fun s' a => a.ind (I := fun u => u.issued (m + 1) = some x) (fun _ _ _ b st => st.issued b) e, fun x' => ⟨fun a => ?_, ?_⟩,
    fun m' x' le e' => ?_⟩
  · obtain ⟨_, _, -, -, rfl, rfl, -, -, -, z⟩ := selects_le c hP ho a (y.2 m x e) le_rfl; rw [z rfl]
  · rintro rfl; exact y.2 m _ e
  obtain ⟨a, b, a₁, a₂, a₃, a₄, a₅, a₆, a₇, -⟩ := selects_le c hP ho (y.2 m x e) (y.2 m' x' e') le
  refine ⟨⟨a, b, a₁, a₂, a₃, a₄, a₅⟩, fun m'' le' e'' => ?_⟩
  obtain ⟨b', a', b₁, b₂, b₃, b₄, b₅, -⟩ := selects_le c hP ho (y.2 m' x' e') (y.2 m'' x e'') le'
  cases c.rules.kid a a' a₁ b₂ (by rw [key_inj (a₃.symm.trans b₄)])
  cases c.rules.kid b b' a₂ b₁ (by rw [key_inj (a₄.symm.trans b₃)])
  by_cases z : a = b
  · rw [a₃, a₄, z]
  · have := c.rules.gap a b a₁ a₂ (a₆.trans a₇.symm) z
    have : a.not_before.val ≤ b.not_before.val := a₅
    have : b.not_before.val ≤ a.not_before.val := b₅
    omega

/-! ### Counts -/

theorem later_two (hP : 86400 ≤ P) (m : Mem) {t t'} (h : era P t + 2 ≤ era P t') : m.later P t t' = { lead := m.lead, kept := m.kept } := by
  have h₁ := wf_era_le (P := P) t'
  have h₂ := wf_era_lt (show 0 < P by omega) t
  have h₃ := Nat.mul_le_mul_right P h
  have b : m.lease.val - (t' - t) = 0 := by have := m.lease.isLt; simp only [add_mul] at *; omega
  simp [Mem.later, b, show era P t' ≠ era P t by omega, show era P t' ≠ era P t + 1 by omega]

open _root_.Classical in
theorem crowd {α} {T : Finset ℕ} (ne : T.Nonempty) (f : ℕ → α) {U : Finset α} {K} (a : ∀ n ∈ T, f n ∈ U) (b : U.card ≤ K) :
    ∃ n ∈ T, T.card ≤ K * (T.filter fun x => f x = f n).card := by
  obtain ⟨n, m, z⟩ := T.exists_max_image (fun n => (T.filter fun x => f x = f n).card) ne
  refine ⟨n, m, (Finset.card_le_mul_card_image (f := f) T (T.filter fun x => f x = f n).card fun y e => ?_).trans ?_⟩
  · obtain ⟨x, e', rfl⟩ := Finset.mem_image.1 e; exact z x e'
  · rw [mul_comm]; exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.image_subset_iff.2 a)).trans b)

theorem crowds (hP : 86400 ≤ P) : Crowds F l D P k Y := fun s r c T a ne e => by
  have sh : ∀ n ∈ T, Shape D P c.cells.length (batch k c) s.1.now.1 (a n) := fun n m => (r.wf hP).shape n _ (e n m)
  refine ⟨fun q => ?_, fun u v => ?_⟩
  · obtain ⟨n, m, z⟩ := crowd (U := nows c.cells.length (batch k c) q) ne (fun n => (a n).now q) (fun n m => Shape.now (m := a n) (sh n m) q) (card_nows q)
    exact ⟨n, m, by convert z⟩
  · obtain ⟨n, m, z⟩ := crowd (U := rests c.cells.length (batch k c)) ne (fun n => (a n).rest) (fun n m => Shape.rest (m := a n) (sh n m) (calm hP u) (v n m)) card_rests
    exact ⟨n, m, by convert z⟩

/-- At most `b`. -/
def atMost (n : ℕ) [NeZero n] (b : ℕ) : Finset (Fin n) := (Finset.range (b + 1)).image (.ofNat _)
abbrev upTo := atMost 32
theorem card_upTo {n} [NeZero n] (b) : (atMost n b).card ≤ b + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
theorem mem_upTo {n} [NeZero n] {b} {x : Fin n} (e : x.val ≤ b) : x ∈ atMost n b :=
  Finset.mem_image.2 ⟨x.val, Finset.mem_range.2 (by omega), Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩

def build (x : (Fin 3001 × Fin 4202 × Bool) × (Fin 16 → Fin 32 × Bool × Fin 32)) : Mem :=
  ⟨x.1.1, fun i => (x.2 i).2.1, x.1.2.2, fun β i => if β then (x.2 i).2.2 else (x.2 i).1, x.1.2.1⟩

theorem build_eq (a : Mem) : build ((a.lead, a.lease, a.kept), fun i => (a.purse false i, a.tried i, a.purse true i)) = a := by
  obtain ⟨_, _, _, p, _⟩ := a
  simp only [build, Mem.mk.injEq, true_and, and_true]
  funext β i; cases β <;> rfl

theorem mem_three {α β γ} [Fintype β] [Fintype γ] {A : Finset α} {a} {b : β} {c : γ} (h : a ∈ A) :
    (a, b, c) ∈ A ×ˢ (Finset.univ : Finset β) ×ˢ (Finset.univ : Finset γ) := by simpa using h

open _root_.Classical in
theorem kinds_counted (hP : 86400 ≤ P) : Counted F l D P k Y := fun c => by
  intro z b
  let V : Finset (Bool × Fin 32) := insert (false, 0) ({true} ×ˢ upTo b)
  refine ⟨((atMost 3001 D ×ˢ Finset.univ ×ˢ Finset.univ) ×ˢ cellwise z (upTo b ×ˢ V) (0, false, 0)).image build,
    (({0} ×ˢ {0} ×ˢ Finset.univ) ×ˢ cellwise z (upTo b ×ˢ three b) (0, false, 0)).image build, ?_, ?_, fun s r n a e => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product]
    refine Nat.mul_le_mul ?_ (card_cellwise _ ?_ (Nat.mul_pos (by omega) (by omega)))
    · rw [mul_assoc]; exact Nat.mul_le_mul (card_upTo D) (by simp)
    · rw [Finset.card_product]
      refine Nat.mul_le_mul (card_upTo b) ((Finset.card_insert_le ..).trans ?_)
      have : (upTo b).card ≤ _ := card_upTo b; simp only [Finset.card_product, Finset.card_singleton]; omega
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    refine Nat.mul_le_mul (by simp) (card_cellwise _ ?_ (by omega))
    rw [Finset.card_product, mul_comm]
    exact Nat.mul_le_mul Finset.card_le_three (card_upTo b)
  have y := (r.wf hP).shape n _ e
  have out (i : Fin 16) (e : ¬ i.val < z) : (a.purse false i, a.tried i, a.purse true i) = (0, false, 0) := by
    rw [y.zero _ e, y.zero _ e, y.untried e]
  refine ⟨Finset.mem_image.2 ⟨((a.lead, a.lease, a.kept), fun i => (a.purse false i, a.tried i, a.purse true i)),
    Finset.mem_product.2 ⟨mem_three ?_, mem_cellwise (fun i _ =>
      Finset.mem_product.2 ⟨mem_upTo (y.most ..), ?_⟩) out⟩, build_eq a⟩,
    fun u => Finset.mem_image.2 ⟨((0, 0, a.kept), fun i => (a.purse false i, a.tried i, a.purse true i)), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩⟩, mem_cellwise (fun i lt =>
      Finset.mem_product.2 ⟨mem_upTo (y.most ..), ?_⟩) out⟩, build_eq { a with lead := 0, lease := 0 }⟩⟩
  · exact mem_upTo y.lead
  · have := y.asked i
    have := mem_upTo (y.most true i)
    cases r : a.tried i <;> simp_all [V, b]
  · simpa only [if_pos (show i.val < c.cells.length from lt)] using Fintype.mem_piFinset.1 (y.three (calm hP u)) i

end Sylvanite.Tok.Desk
