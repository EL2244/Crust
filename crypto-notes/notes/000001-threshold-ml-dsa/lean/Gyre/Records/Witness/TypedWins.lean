import Gyre.Records.Witness.TypedMove
import Gyre.Records.Witness.TypedToys
import Gyre.Band.Engine.Proof.Good
/-! # Witnesses for the parties with typed inputs: a key is made and moves to another record, and the game can be won under the new name

Each run is a fixed list of moves with no call of the oracle, on the real or on the ideal service. The chance is over the seeds, the
oracle and the parties' draws, and it is very small: the moves name the digests, headers, tags, sums and polynomials that one outcome of these
makes true. Each sum follows the parts of a group, which add up to it. The run exists on each table whose streams carry chosen polynomials, whose challenges are 1, and on which the two
purposes and the two names differ (`carried`). The table that is written out here lets other digests collide. -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Suite Ext trim gyre gyreGood)
open Gyre.Reshare (Committee Short)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Key Digest dist inlay)
open Gyre.Records.Witness (Fine chance_pos key_fits)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- For each key there is a tape on which key generation gives it. -/
theorem key_tape (κ : KeyDraw) : ∃ (τ : ℕ → Fq) (o : List (List Fq)), (keyPrepare fun i => τ (2944 + i)).run = (o, some κ.material) ∧
    (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10 := by
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  have hκ := hΨ (fun _ => Engine.Witness.low) κ
  rw [hk₀] at hκ
  refine ⟨fun y => nth (Ψ (fun _ => Engine.Witness.low, κ)).1 (y - 2944), o, Eq.trans ?_ hκ, ho⟩
  exact congrArg (fun κ => (keyPrepare κ).run) (funext fun i => by simp only [Nat.add_sub_cancel_left, nth_val])
/-- Two fit committees with at most one corrupt member each, and room for a key, its move, the link keys and the processes. -/
structure Both (π : Primitives) (c₁ c₂ : Committee p) (r r' : ℕ) : Prop where
  (ok₁ : c₁.Ok) (one₁ : 1 ≤ c₁.f) (few₁ : #(p.C ∩ c₁.members) ≤ 1) (ok₂ : c₂.Ok) (one₂ : 1 ≤ c₂.f) (few₂ : #(p.C ∩ c₂.members) ≤ 1)
  (quorum : Quorum c₁ (p.C ∩ c₁.members)) (some : (honest c₂).Nonempty) (key : Room (.keygen 0) c₁ c₁ r 14488)
  (move : ∀ name, Room (.reshare name 0) c₁ c₂ r' (1280 * c₂.f)) (slots : #(honest c₁) + #(honest c₂) ≤ π.slots) (procs : 2 * #(honest c₁) ≤ p.procs)
/-- Purposes with labels of no byte and of one byte have different digests, and so have names from key generations and from resharings. -/
structure Tells (w : Scene p π) : Prop where
  purposes : ∀ o a c o' a' c', w.aim [] o a c ≠ w.aim [0] o' a' c'
  names : ∀ a M O V d name a' k n M' O' V' d', w.hash (.name (w.hash (.list (w.hash (.task (.keygen 0) a none none)) M O)) V d) ≠
    w.hash (.name (w.hash (.list (w.hash (.task (.reshare name 0) a' k n)) M' O')) V' d')
variable (E) in
/-- The disk holds the shares of `key` that the honest members of `c₁` made, and then those of the honest members of `c₂` under a new fit
name, whose record names the first sharing and the first record. A resharing has sent its shares, and no mark breaks. -/
def Stored (key : Rho × Pair) (c₁ c₂ : Committee p) (s : State p π) (name : Digest) : Prop := ∃ (k₁ k₂ : Held p π) (K₁ K₂ : Vec 5 Fq[X]),
  s.disk = entries k₁ K₁ ++ entries k₂ K₂ ∧ k₁.record.com = c₁ ∧ k₂.record.com = c₂ ∧ k₂.name = name ∧ k₁.name ≠ name ∧
  k₁.root = k₁.name ∧ k₂.root = k₁.name ∧ k₂.record.origin = k₁.name ∧ k₂.record.parent = k₁.committee ∧ k₁.fit ∧ k₂.fit ∧
  (k₁.rho, k₁.t) = (key.1, image (E key.1) key.2) ∧ (k₂.rho, k₂.t) = (key.1, image (E key.1) key.2) ∧
  (∀ i, (K₁ i).natDegree ≤ c₁.f ∧ (K₁ i).eval 0 = modq key.2.1 i ∧ (K₂ i).natDegree ≤ c₂.f ∧ (K₂ i).eval 0 = modq key.2.1 i) ∧
  (∃ x ∈ s.first, x.job = .reshare k₁.name 0) ∧ ∀ x ∈ s.first, ¬ x.breaks
variable (E) in
/-- The same after one key generation, with no attempt to sign and no approval. -/
def Carried (key : Rho × Pair) (c₁ c₂ : Committee p) (s : State p π) (name : Digest) : Prop :=
  Stored E key c₁ c₂ s name ∧ (∃ sid, ∀ x ∈ s.first, (∀ n, x.job = .keygen n → x.sid = sid) ∧ x.count = 0) ∧ s.approved = []
/-- An honest party drew the link key `ek` for the record of the sharing `root`, which has no record before it. -/
def Drew (s : State p π) (root : Digest) (ek : π.kem.EK) : Prop := ∃ y ∈ s.disk, y.1.name = root ∧ ∃ i ∉ p.C, (i, y.1.purpose, none, ek) ∈ s.seeds
/-- The honest members of `c₂` hold the key under the name, and `n` processes have started. -/
def Ready (c : Cfg w Γ H E) (key : Rho × Pair) (c₂ : Committee p) (n : ℕ) (name : Digest) : Prop := ∃ o k K, Holds c o k K ∧ k.name = name ∧
  k.record.com = c₂ ∧ k.fit ∧ (k.rho, k.t) = (key.1, image (E key.1) key.2) ∧ (fun i => (K i).eval 0) = modq key.2.1 ∧ c.s.procs.length = n
attribute [local irreducible] keyPrepare keyFinish in
/-- The first committee draws link keys and makes the key, in a batch that lists its corrupt member. The second
committee draws its keys, the holders run a resharing, and each honest newcomer stores its share. The corrupt member of the first record lists `e₁`,
the key of no slot, and that of the second lists `e₂`, which may be a key of the first record. -/
theorem carried (G : Γ.Good) {c₁ c₂ : Committee p} {r r'} (b : Both π c₁ c₂ r r') (st : Seated w.z.public c₁ ∧ Seated w.z.public c₂)
    (κ : KeyDraw) {τ o J} (tapes : Tapes w J c₁ r τ) (hJ : ∀ a M O, w.hash (.list (w.hash (.task (.keygen 0) a none none)) M O) ∈ J)
    (hκ : (keyPrepare fun i => τ (2944 + i)).run = (o, some κ.material)) (ho : (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10)
    (tells : Tells w) {e₁ e₂ : π.kem.EK} (h₁ : ∀ a, (w.z.kem a).1 ≠ e₁) (h₂ : ∀ a, (w.z.kem a).1 = e₂ → a.val < #(honest c₁)) :
    ∃ (c : Cfg w Γ H E) (name : Digest), c.log.length ≤ 72 * #(honest c₁) + 2 * #(honest c₂) ∧ Carried E (κ.2.2, κ.key) c₁ c₂ c.s name ∧
      (∀ j ∈ honest c₂, Received c.log j) ∧ (∀ x ∈ c.s.disk, x.1.name = name → (∀ l ∈ p.C ∩ c₂.members, x.1.record.keys l = e₂) ∧
        ∀ a : Slot π, a.val < #(honest c₁) → Drew c.s x.1.root (w.z.kem a).1) ∧
      Ready c (κ.2.2, κ.key) c₂ (2 * #(honest c₁)) name := by
  have := b.slots; have := b.procs
  have f₁ : c₁.Fit := b.few₁.trans b.one₁
  have f₂ : c₂.Fit := b.few₂.trans b.one₂
  obtain ⟨c₀, h₀, n₀⟩ : ∃ c : Cfg w Γ H E, c.s = empty ∧ c.log.length = 0 := ⟨.start, rfl, rfl⟩
  obtain ⟨d, k₁, a₁, s₁, p₁, d₁, n₁, u₁, l₁, -⟩ := makes_record (T := ∅) c₀ (by rw [h₀]; nofun) [] 0 none b.ok₁ b.one₁ st.1 (by rw [h₀]; nofun)
    (by rw [h₀]; show 0 + _ ≤ _; omega) (fun _ => e₁) (fun i hi j hj _ => card_le_one.1 b.few₁ i hi j hj) fun _ _ a e => (h₁ a e).elim
  rw [h₀] at p₁ d₁ n₁ u₁
  obtain ⟨e, k, K, M, O, V, a₂, hold, s₂, n₂, d₂, rc, rt, ft, nm, key, z⟩ := makes_key G d _ b.quorum s₁ l₁ rfl rfl b.key
    (by rw [p₁]; show 0 + #(honest c₁) ≤ _; omega) d₁ tapes (hJ _) hκ ho.1 ho.2
  replace n₁ : d.s.seeds.length = #(honest c₁) := n₁.trans (zero_add _)
  have com : k.record.com = c₁ := by rw [rc]; rfl
  obtain ⟨f, k₂, a₃, s₃, p₃, d₃, -, -, l₃, hk⟩ := makes_record (T := ∅) e hold.seeded [0] k.name (some (k.purpose, k.record.links)) b.ok₂ b.one₂ st.2
    (fun x hx => by rw [((u₁ x (s₂ ▸ hx)).resolve_left nofun).1]; exact tells.purposes _ none _ _ _ _) (by rw [s₂, n₁]; omega) (fun _ => e₂)
    (fun i hi j hj _ => card_le_one.1 b.few₂ i hi j hj) fun _ _ a x => by rw [s₂, n₁]; exact h₂ a x
  have par : w.parent (some (k.purpose, k.record.links)) = k.committee := by rw [hold.committee, hold.purpose]; rfl
  subst com
  obtain ⟨g, sid, V', K', a₄, hold', -, n₄, d₄, new, z', mark, got⟩ := (hold.mono a₃ s₃).moves G b.quorum l₃ rfl par (b.move _)
    (by rw [p₃, n₂, p₁]; show 0 + #(honest k.record.com) + _ ≤ _; omega) f₁ fun M' O' V' x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (d₂ ▸ d₃ ▸ hx)
      exact nm ▸ tells.names _ _ _ _ _ _ _ _ _ _ _ _ _
  have kept := (a₂.seeds.trans (a₃.seeds.trans a₄.seeds)).subset
  obtain ⟨sid₁, a₂⟩ : ∃ sid, After _ {x | (∀ n, x.job = .keygen n → x.sid = sid) ∧ x.count = 0 ∧ ¬ x.breaks} d e :=
    ⟨_, a₂.mono le_rfl fun x h => ⟨fun _ _ => h.2.1, h.2.2⟩⟩
  have all := (((a₁.mono le_rfl (Set.empty_subset _)).trans a₂).trans
    (a₃.mono le_rfl (Set.empty_subset _))).trans (a₄.mono le_rfl fun x h => ⟨fun _ e => (nomatch h.1.symm.trans e), h.2.2.1, fun e => (h.2.2.2.1 e).2 f₂⟩)
  obtain ⟨l, lg, n⟩ := all.log
  obtain ⟨j₀, hj₀⟩ : (honest k.record.com).Nonempty := card_pos.1 (by have := b.quorum.quorum; have := b.ok₁.2.1; omega)
  have key' := key.trans (Main.generates.2 E κ)
  rw [d₃, d₂] at d₄ new
  have marks := fun x hx => (all.new x hx).resolve_left (by rw [h₀]; nofun)
  refine ⟨g, _, ?_, ⟨⟨k, _, K, K', d₄, rfl, rfl, rfl, new (entry k K j₀) (List.mem_map.2 ⟨_, mem_toList.2 hj₀, rfl⟩), rt, rt, rfl, par, ft ▸ rc ▸ f₁,
    ⟨ft ▸ rc ▸ f₁, f₂⟩, key', key', fun i => ⟨hold.low i, congrFun z i, hold'.low i, (z' i).trans (congrFun z i)⟩, mark,
    fun x hx => (marks x hx).2.2⟩, ⟨_, fun x hx => ⟨(marks x hx).1, (marks x hx).2.1⟩⟩, by rw [all.approved fun _ h => h.2.1, h₀]; rfl⟩,
    got, fun x hx e => ?_, _, _, K', hold', rfl, rfl, ⟨ft ▸ rc ▸ f₁, f₂⟩, key', funext fun i => (z' i).trans (congrFun z i),
    by rw [n₄, p₃, n₂, p₁]; show 0 + #(honest k.record.com) + _ = _; omega⟩
  · rw [lg, List.length_append, n₀]
    replace n : l.length ≤ #(honest k.record.com) + 63 * #(honest k.record.com) + #(honest c₂) + (8 * #(honest k.record.com) + #(honest c₂)) := n
    omega
  · rcases List.mem_append.1 (d₄ ▸ hx) with hx | hx
    · exact (new x hx e).elim
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine ⟨hk, fun a ha => ⟨entry k K j₀, d₄ ▸ List.mem_append_left _ (List.mem_map.2 ⟨_, mem_toList.2 hj₀, rfl⟩), rt.symm, ?_⟩⟩
    obtain ⟨⟨i, u, v, ek⟩, hx⟩ : ∃ x, d.s.seeds[a.val]? = some x := ⟨_, List.getElem?_eq_getElem (n₁ ▸ ha)⟩
    obtain ⟨_, rfl, -, hi, -⟩ := s₁ _ _ hx
    obtain ⟨e₁, rfl⟩ := (u₁ _ (List.mem_of_getElem? hx)).resolve_left nofun
    exact ⟨i, hi, by rw [show (entry k K j₀).1.purpose = u from hold.purpose.trans (rc ▸ e₁.symm)]; exact kept (List.mem_of_getElem? hx)⟩
theorem one_value {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a} (h : ∀ x ∈ l, x = a) : l.eraseDups.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x l =>
    rw [List.eraseDups_cons, List.filter_eq_nil_iff.2 fun y hy => by simp [h x (by simp), h y (by simp [hy])]]; simp
/-- With a signature under the key, all clauses of a win hold under the new name, for one key generation and no attempt to sign. -/
theorem Carried.won {key} {c₁ c₂ : Committee p} {r r' name} {s : State p π} (h : Carried E key c₁ c₂ s name) (b : Both π c₁ c₂ r r') {m σ}
    (hσ : Accepts H E key.1 (image (E key.1) key.2) m σ) : Won H E 1 0 (name, m, σ) s := by
  obtain ⟨⟨k₁, k₂, K₁, K₂, d, rfl, rfl, rfl, ne, -, -, -, -, -, fit, -, e, -, -, whole⟩, ⟨sid, marks⟩, none⟩ := h
  obtain ⟨j, hj⟩ := b.some
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨entry k₂ K₂ j, d ▸ List.mem_append_right _
    (List.mem_map.2 ⟨j, mem_toList.2 hj, rfl⟩), by simp [entry]⟩ : (s.disk.find? (·.1.name = k₂.name)).isSome)
  obtain ⟨i, rfl⟩ : ∃ i, entry k₂ K₂ i = x := by
    rcases List.mem_append.1 (d ▸ List.mem_of_find?_eq_some hx) with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    · have := List.find?_some hx; exact (ne (of_decide_eq_true this)).elim
    · exact ⟨i, rfl⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  refine ⟨_, hx, by simpa only [entry, e₁, e₂] using hσ, fit, fun x hx _ => whole x hx, ?_, one_value (a := sid) fun y hy => ?_,
    (List.sum_eq_zero fun n hn => ?_).le⟩
  · rintro ⟨y, hy, -, -, many⟩
    simp only [none, List.not_mem_nil, filter_false, card_empty, add_zero] at many
    have := b.ok₁.2.1; have := b.ok₂.2.1; have := b.one₁; have := b.one₂; have := b.few₁; have := b.few₂
    rcases List.mem_append.1 (d ▸ hy) with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h <;> dsimp only [entry] at many <;> omega
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hy
    split at e <;> cases e
    exact (marks x (List.mem_reverse.1 hx)).1 _ ‹_›
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn; exact (marks x hx).2

/-! ## A table, and ten parties -/
/-- The stream from member number `i` to member number `l` that carries the polynomials `d`. -/
def carrier (c : Committee p) (r : ℕ) (d : Party p → Rows p (Poly p)) (i l : ℕ) : Keyed.Long :=
  (both c c i l).elim 0 fun y => inlay r (fun t => c.at (trim r (d y.1) t) y.2) 0
/-- Streams that carry `d'` in batches that sign and `d` in all others, challenges 1, and digests that tell labels and kinds of tasks apart. -/
def table (c c' : Committee p) (r r' : ℕ) (d d' : Party p → Rows p (Poly p)) : (x : In p π) → x.Out
  | .stream _ sid i l => if sid = fun _ => 3 then carrier c' r' d' i l else carrier c r d i l
  | .coin _ => Ext.of 1
  | .hash (.purpose label ..) => fun _ => label.length + 1
  | .hash (.task job ..) => fun _ => match job with | .keygen _ => 1 | .reshare .. => 2 | .sign .. => 3
  | .hash (.record u _) | .hash (.list u ..) | .hash (.name u ..) => u
  | .hash _ | .mask .. | .half .. | .tagKey .. | .tag .. | .kappa .. | .pad .. | .give .. | .nonce .. => 0
variable (Γ H E) in
/-- The client that makes the moves `l` against the parties, and then tests the moves with their replies and the state. -/
def watch (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (l : List (Move p π)) (P : List (Move p π × Sent p π) → State p π → Prop) :
    Client p.N π := fun keys => (fun r => P (l.zip r.1) r.2) <$> aside In.law ((plays l).serve (answer enc mat Γ H E keys) empty)
theorem Cfg.watch (c : Cfg w Γ H E) (hz : w.z ∈ (dist (seeds π)).support) {P} (h : P c.log c.s) :
    0 < chance p.C w.ideal (watch Γ H E w.enc w.mat (c.log.map (·.1)) P) := by
  obtain ⟨T, hT⟩ := Keyed.Witness.occurs (ν := In.law) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none)
    nofun _ _ c.occurs
  exact chance_pos hz (mem_lawWith_map.2 ⟨_, mem_lawWith_map.2 ⟨_, hT, rfl⟩, rfl⟩) (by simpa [List.zip_map'] using h)
/-- The run on this table. A later batch of the second committee that signs with `r₂` rows extracts the values `τ₂`. -/
theorem run (G : Γ.Good) {z : Seeds p.N π} (hz : Fine z) (hp : p.rows + 16 ≤ 2 ^ 25) {c₁ c₂ : Committee p} {r r'} (b : Both π c₁ c₂ r r')
    (st : Seated z.public c₁ ∧ Seated z.public c₂) (κ : KeyDraw) {e₁ e₂ : π.kem.EK} (h₁ : ∀ a, (z.kem a).1 ≠ e₁)
    (h₂ : ∀ a, (z.kem a).1 = e₂ → a.val < #(honest c₁)) (ideal enc mat H E) (r₂ : ℕ := 0) (τ₂ : ℕ → Fq := 0) :
    ∃ w : Scene p π, w.ideal = ideal ∧ w.z = z ∧ w.enc = enc ∧ w.mat = mat ∧ ∃ (c : Cfg w Γ H E) (name : Digest),
      c.log.length ≤ 72 * #(honest c₁) + 2 * #(honest c₂) ∧ Carried E (κ.2.2, κ.key) c₁ c₂ c.s name ∧
      (∀ j ∈ honest c₂, Received c.log j) ∧ (∀ x ∈ c.s.disk, x.1.name = name → (∀ l ∈ p.C ∩ c₂.members, x.1.record.keys l = e₂) ∧
        ∀ a : Slot π, a.val < #(honest c₁) → Drew c.s x.1.root (w.z.kem a).1) ∧
      Ready c (κ.2.2, κ.key) c₂ (2 * #(honest c₁)) name ∧ ∃ J, Tapes w J c₂ r₂ τ₂ ∧
        ∀ name u B a k n M O, w.hash (.list (w.hash (.task (.sign name u B) a k n)) M O) ∈ J := by
  obtain ⟨τ, o, hκ, ho⟩ := key_tape κ
  obtain ⟨d, hd⟩ := realize hp b.ok₁ τ
  obtain ⟨d', hd'⟩ := realize hp b.ok₂ τ₂
  obtain ⟨w, rfl, rfl, hg, rfl, rfl⟩ := scene hz ideal (table c₁ c₂ r r₂ d d') enc mat
  have three : (fun _ => 1 : Digest) ≠ fun _ => 3 := fun e => absurd (congrFun e 0) (by decide)
  have two : (fun _ => 1 : Digest) ≠ fun _ => 2 := fun e => absurd (congrFun e 0) (by decide)
  obtain ⟨c, name, h1, h2, h3, h4, h5⟩ := carried (H := H) (E := E) G b st κ (hd w {fun _ => 1} r (hg ▸ ⟨by
      rintro _ rfl _ hi _ hl; simp only [table, if_neg three, carrier, both_of b.ok₁ b.ok₁ hi hl, Option.elim_some], fun _ => rfl⟩))
    (fun _ _ _ => by simp only [Scene.hash, hg, table]; rfl) hκ ho ⟨fun _ _ _ _ _ _ e => by
      simp only [Scene.aim, Scene.hash, hg, table] at e; exact absurd (congrFun e 0) (by decide),
    by intros; simp only [Scene.hash, hg, table]; exact two⟩ h₁ h₂
  exact ⟨w, rfl, rfl, rfl, rfl, c, name, h1, h2, h3, h4, h5, {fun _ => 3}, hd' w _ r₂ (hg ▸ ⟨by
    rintro _ rfl _ hi _ hl; simp only [table, if_true, carrier, both_of b.ok₂ b.ok₂ hi hl, Option.elim_some], fun _ => rfl⟩),
    by intros; simp only [Scene.hash, hg, table]; rfl⟩

/-- With the rows of the code, the dealings of a quorum hold the values of a key generation and of a resharing. -/
theorem room_coded (h : p.used = coded Γ) {c : Committee p} (ok : c.Ok) (q : c.T ≤ #(honest c)) :
    ((2944 + 11544) ⌈/⌉ (c.T - c.f) ≤ p.rows → Room (.keygen 0) c c ((2944 + 11544) ⌈/⌉ (c.T - c.f)) 14488) ∧ ∀ c' : Committee p,
      (c'.f * 1280) ⌈/⌉ (c.T - c.f) ≤ p.rows → ∀ name, Room (.reshare name 0) c c' ((c'.f * 1280) ⌈/⌉ (c.T - c.f)) (1280 * c'.f) := by
  have := ok.2.1
  exact ⟨fun hr => ⟨fun n => by rw [h, coded_keygen, min_eq_right hr], ceil_room (by omega) (by omega)⟩, fun c' hr name =>
    ⟨fun n => by rw [h, coded_reshare, min_eq_right hr], (mul_comm ..).trans_le (ceil_room (by omega) (by omega))⟩⟩
/-- The committee whose members stand in the list `L`, each at its place from 1 on. -/
def row (L : List (Party p)) (T f : ℕ) : Committee p := ⟨L.toFinset, fun j => if j ∈ L then (L.idxOf j + 1 : ℕ) else 0, T, f⟩
section Row
variable {L : List (Party p)} {T f : ℕ} {j : Party p}
theorem num_row (len : L.length < q) (hj : j ∈ L) : num (row L T f) j = L.idxOf j + 1 := by
  simp only [num, row, if_pos hj]
  exact ZMod.val_natCast_of_lt (by have := List.idxOf_lt_length_of_mem hj; omega)
theorem row_inj (len : L.length < q) {i} (hi : i ∈ L) (hj : j ∈ L) (e : num (row L T f) i = num (row L T f) j) : i = j := by
  rw [num_row len hi, num_row len hj] at e
  exact (List.idxOf_inj hi).1 (Nat.succ.inj e)
theorem row_ok (nd : L.Nodup) (len : L.length < q) (h₁ : L.length ≤ p.T) (h₂ : 2 * f + 1 ≤ T) (h₃ : T ≤ L.length) (h₄ : f ≤ p.f) : (row L T f).Ok :=
  have e : #(row L T f).members = L.length := List.toFinset_card_of_nodup nd
  ⟨e ▸ h₁, h₂, e ▸ h₃, h₄, fun _ hi _ hj e => row_inj len (List.mem_toFinset.1 hi) (List.mem_toFinset.1 hj) (congrArg ZMod.val e), fun j hj e => by
    have := num_row (T := T) (f := f) len (List.mem_toFinset.1 hj)
    rw [num, e, ZMod.val_zero] at this; omega⟩
theorem everyone_row (nd : L.Nodup) (len : L.length < q) : everyone (row L T f) = L := by
  have mem {i} : i ∈ everyone (row L T f) ↔ i ∈ L := mem_everyone.trans List.mem_toFinset
  refine List.Perm.eq_of_pairwise (le := fun a b => num (row L T f) a ≤ num (row L T f) b)
    (fun a b ha hb x y => row_inj len (mem.1 ha) hb (le_antisymm x y)) ?_ (List.pairwise_iff_getElem.2 fun a b ha hb lt => ?_)
    ((List.perm_ext_iff_of_nodup (everyone_nodup _) nd).2 fun _ => mem)
  · exact (List.pairwise_mergeSort (fun a b c x y => decide_eq_true ((of_decide_eq_true x).trans (of_decide_eq_true y)))
      (fun a b => by simpa using le_total _ _) _).imp of_decide_eq_true
  · rw [num_row len (List.getElem_mem _), num_row len (List.getElem_mem _), nd.idxOf_getElem, nd.idxOf_getElem]; omega
/-- Distinct identity keys name the committee, if each corrupt member stands at its place among the corrupt parties. -/
theorem seated_row {pub : Public p.N π} (h : pub.Injective) (nd : L.Nodup) (len : L.length < q)
    (places : ∀ (k : ℕ) l, L[k]? = some l → l ∈ p.C → p.C.toList[k]? = some l) : Seated pub (row L T f) := by
  have at' (k : ℕ) : seat pub (L.map pub) k = L[k]? := by
    rw [seat, List.getElem?_map]
    rcases e : L[k]? with _ | l; · rfl
    rcases a : (List.finRange p.N).find? fun j => j ∉ p.C ∧ pub j = pub l with _ | i <;> simp only [Option.map_some, Option.bind_some, a]
    · exact places k l e (by_contra fun x => by simpa [x] using List.find?_eq_none.1 a l (List.mem_finRange _))
    · have := List.find?_some a
      exact congrArg some (h (of_decide_eq_true this).2)
  have idx (j) : ((List.range L.length).find? fun k => L[k]? = some j) = if j ∈ L then some (L.idxOf j) else none := by
    rcases a : (List.range L.length).find? fun k => L[k]? = some j with _ | k
    · refine (if_neg fun hj => ?_).symm
      simpa [List.getElem?_idxOf hj] using List.find?_eq_none.1 a _ (List.mem_range.2 (List.idxOf_lt_length_of_mem hj))
    · have := List.find?_some a
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (of_decide_eq_true this)
      rw [if_pos (List.getElem_mem _), nd.idxOf_getElem]
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [idsOf, everyone_row nd len, seats, at', List.length_map, idx]
    refine congrArg₂ (Committee.mk · · T f) (Finset.ext fun j => ?_) (funext fun j => ?_) <;> by_cases hj : j ∈ L <;> simp [hj]
  · rw [everyone_row nd len, num_row len (List.mem_toFinset.1 hj)]; exact List.getElem?_idxOf (List.mem_toFinset.1 hj)
end Row
/-- Ten parties, of which 8 and 9 are corrupt, with the rows of the code for the circuit `Γ`. -/
abbrev ten (Γ : Suite) : Setup := ⟨10, 6, 2, 2 ^ 23, 11, {8, 9}, coded Γ⟩
/-- The corrupt party that sits at place `k`. -/
def corrupt (k : Fin 2) : Party (ten Γ) := (ten Γ).C.toList[k.val]'(by rw [length_toList]; exact k.2)
theorem corrupt_mem (k) : corrupt (Γ := Γ) k ∈ ({8, 9} : Finset (Fin 10)) := mem_toList.1 (List.getElem_mem _)
/-- A corrupt member and three honest members, with threshold 3 and bound 1. -/
def first : Committee (ten Γ) := row [corrupt 0, 0, 1, 2] 3 1
/-- Five honest members and the other corrupt party, with threshold 5 and bound 2. Party 2 is in both committees, at the points 4 and 1. -/
def second : Committee (ten Γ) := row [2, corrupt 1, 3, 4, 5, 6] 5 2
theorem first_facts : ∀ x ∈ ({8, 9} : Finset (Fin 10)), [x, 0, 1, 2].Nodup ∧ #([x, 0, 1, 2].toFinset \ {8, 9}) = 3 ∧
    #({8, 9} ∩ [x, 0, 1, 2].toFinset) = 1 := by decide
theorem second_facts : ∀ x ∈ ({8, 9} : Finset (Fin 10)), [2, x, 3, 4, 5, 6].Nodup ∧ #([2, x, 3, 4, 5, 6].toFinset \ {8, 9}) = 5 ∧
    #({8, 9} ∩ [2, x, 3, 4, 5, 6].toFinset) = 1 := by decide
theorem honest_first : #(honest (first (Γ := Γ))) = 3 := (first_facts _ (corrupt_mem 0)).2.1
theorem honest_second : #(honest (second (Γ := Γ))) = 5 := (second_facts _ (corrupt_mem 1)).2.1
theorem first_ok : (first (Γ := Γ)).Ok :=
  row_ok (first_facts _ (corrupt_mem 0)).1 (show 4 < q by decide) (show 4 ≤ 6 by decide) le_rfl (show 3 ≤ 4 by decide) one_le_two
attribute [local irreducible] coded in
theorem both_ten (hs : 8 ≤ π.slots) : Both π (first (Γ := Γ)) second ((2944 + 11544) ⌈/⌉ (3 - 1)) ((2 * 1280) ⌈/⌉ (3 - 1)) :=
  ⟨first_ok, le_rfl, (first_facts _ (corrupt_mem 0)).2.2.le,
    row_ok (second_facts _ (corrupt_mem 1)).1 (show 6 < q by decide) le_rfl le_rfl (show 5 ≤ 6 by decide) le_rfl, one_le_two,
    (second_facts _ (corrupt_mem 1)).2.2.le,
    ⟨Subset.rfl, honest_first.ge, (congrArg₂ (· + ·) honest_first (first_facts _ (corrupt_mem 0)).2.2).le⟩,
    card_pos.1 (by rw [honest_second]; omega), (room_coded rfl first_ok honest_first.ge).1 (show (2944 + 11544) ⌈/⌉ (3 - 1) ≤ 2 ^ 23 by decide),
    (room_coded rfl first_ok honest_first.ge).2 second (show (2 * 1280) ⌈/⌉ (3 - 1) ≤ 2 ^ 23 by decide),
    by rw [honest_first, honest_second]; exact hs, by rw [honest_first]; exact (by decide : 2 * 3 ≤ 11)⟩
/-- If identity keys differ, they name both committees. -/
theorem seated_ten {pub : Public (ten Γ).N π} (h : pub.Injective) : Seated pub first ∧ Seated pub second := by
  have no {x : Fin 10} {P : Prop} (hx : x ∈ ({8, 9} : Finset (Fin 10))) (h : x.val < 8 := by decide) : P := by
    have : ∀ y ∈ ({8, 9} : Finset (Fin 10)), ¬ y.val < 8 := by decide
    exact (this x hx h).elim
  refine ⟨seated_row h (first_facts _ (corrupt_mem 0)).1 (show 4 < q by decide) fun k l e hl => ?_,
    seated_row h (second_facts _ (corrupt_mem 1)).1 (show 6 < q by decide) fun k l e hl => ?_⟩
  · rcases k with _ | _ | _ | _ | k <;> cases e
    exacts [List.getElem?_eq_getElem _, no (x := 0) hl, no (x := 1) hl, no (x := 2) hl]
  · rcases k with _ | _ | _ | _ | _ | _ | k <;> cases e
    exacts [no (x := 2) hl, List.getElem?_eq_getElem _, no (x := 3) hl, no (x := 4) hl, no (x := 5) hl, no (x := 6) hl]
variable (G : Γ.Good) {z : Seeds (ten Γ).N π} (hz : Fine z) (hi : z.public.Injective) (hs : 8 ≤ π.slots) {e : π.kem.EK} (he : ∀ a, (z.kem a).1 ≠ e)
  (κ : KeyDraw) (ideal : Prop)
include G hz hi hs he
/-- Witness, for any good circuit and any key. The parties draw link keys and make the key at 3 of 4. They move it to a record at 5 of 6 with
another bound and other points, and with one party in both. Each honest newcomer stores a share of the key's secret and says so. -/
theorem moves_key (enc mat H E) : ∃ l : List (Move (ten Γ) π), l.length ≤ 226 ∧ 0 < chance (ten Γ).C ideal (watch Γ H E enc mat l fun log s =>
    (∃ name, Carried E (κ.2.2, κ.key) first second s name) ∧ ∀ j ∈ honest second, Received log j) := by
  obtain ⟨w, rfl, rfl, rfl, rfl, c, name, n, car, got, -⟩ := run G hz (show 2 ^ 23 + 16 ≤ 2 ^ 25 by decide) (both_ten hs) (seated_ten hi) κ he (fun a x => (he a x).elim) ideal enc mat H E
  rw [honest_first, honest_second] at n
  exact ⟨_, by rw [List.length_map]; exact n, c.watch hz.drawn ⟨⟨_, car⟩, got⟩⟩
/-- Control. The corrupt member of the second record lists the copy of a key that an honest party drew for the first record. The key still moves. -/
theorem copied (enc mat H E) : ∃ l : List (Move (ten Γ) π), l.length ≤ 226 ∧ 0 < chance (ten Γ).C ideal (watch Γ H E enc mat l fun log s =>
    ∃ name, Carried E (κ.2.2, κ.key) first second s name ∧ (∀ j ∈ honest second, Received log j) ∧
      ∀ x ∈ s.disk, x.1.name = name → Drew s x.1.root (x.1.record.keys (corrupt 1))) := by
  obtain ⟨w, rfl, rfl, rfl, rfl, c, name, n, car, got, cp, -⟩ := run G hz (show 2 ^ 23 + 16 ≤ 2 ^ 25 by decide) (both_ten hs) (seated_ten hi) κ he (e₂ := (z.kem ⟨0, by omega⟩).1)
    (fun a x => by rw [hz.apart x, honest_first]; exact Nat.zero_lt_succ _) ideal enc mat H E
  rw [honest_first, honest_second] at n
  exact ⟨_, by rw [List.length_map]; exact n, c.watch hz.drawn ⟨_, car, got, fun x hx y =>
    (cp x hx y).1 _ (mem_inter.2 ⟨corrupt_mem 1, by simp [second, row]⟩) ▸ (cp x hx y).2 _ (by rw [honest_first]; exact Nat.zero_lt_succ _)⟩⟩
set_option exponentiation.threshold 300 in
/-- Control. An adversary that meets the premises of the claims wins with a positive chance on any message, under a name that has moved, with one
key generation and no attempt to sign. It holds a signature under one fixed key, which the parties make by luck. -/
theorem winnable [Countable π.kem.EK] [Countable π.sig.PK] (hs' : π.slots ≤ 2 ^ 40) {enc} {enc₀ : Text (ten Γ) π.bare → Bytes}
    (h : Function.Injective enc) (h₀ : enc₀.Injective) (mat H E m) : ∃ l name σ, l.length ≤ 226 ∧
      Fair (ten Γ) π enc enc₀ mat Γ H E (script l (name, m, σ)) (378 * l.length) l.length ∧
      0 < odds enc mat Γ H E ideal (script l (name, m, σ)) (fun y s => Won H E 1 0 y s ∧ Carried E (κ.2.2, κ.key) first second s y.1) ∧
      0 < chance (ten Γ).C ideal (client enc mat Γ H E 1 0 (script l (name, m, σ))) := by
  obtain ⟨w, rfl, rfl, rfl, rfl, c, name, n, car, -⟩ := run G hz (show 2 ^ 23 + 16 ≤ 2 ^ 25 by decide) (both_ten hs) (seated_ten hi) κ he (fun a x => (he a x).elim) ideal enc mat H E
  rw [honest_first, honest_second] at n
  obtain ⟨σ, hσ⟩ := forges H E κ.2.2 (size_key κ) m
  have won := car.won (both_ten hs) hσ
  have len : (c.log.map (·.1)).length ≤ 226 := by rw [List.length_map]; exact n
  exact ⟨_, name, σ, len, fair_plays _ _ _ _ _ (show 10 ≤ 2 ^ 20 by decide) (show 2 ^ 23 ≤ 2 ^ 24 by decide) hs' (show 6 ≤ 2 ^ 20 by decide) hz.seats rfl h h₀ _ _
    (len.trans ((by decide : 226 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by decide)))),
    c.odds_pos hz.drawn ⟨won, car⟩, c.client_pos hz.drawn won⟩
omit hz hi hs he in
/-- The control on the toy primitives, with no premise left but a good circuit. -/
theorem toy_wins (mat H E m) : ∃ enc enc₀ l name σ, l.length ≤ 226 ∧
    Fair (ten Γ) (toy 8) enc enc₀ mat Γ H E (script l (name, m, σ)) (378 * l.length) l.length ∧
    0 < odds enc mat Γ H E ideal (script l (name, m, σ)) (fun y s => Won H E 1 0 y s ∧ Carried E (κ.2.2, κ.key) first second s y.1) ∧
    0 < chance (ten Γ).C ideal (client enc mat Γ H E 1 0 (script l (name, m, σ))) :=
  let ⟨⟨enc, h⟩, enc₀, h₀⟩ := encodes (p := ten Γ) (π := toy 8)
  ⟨enc, enc₀, winnable G (toy_fine (by decide) (show 6 ≤ 128 by decide)) (toy_apart (show 10 ≤ 256 by decide)) le_rfl (toy_other (by decide) _) κ ideal (by decide) h h₀ mat H E m⟩
omit G hz hi hs he in
/-- For both circuits, with their rows as the code counts them, the premises are met by an adversary that wins with a positive chance. -/
theorem both_suites (mat H E) : ∀ Γ ∈ [gyre, Band.Engine.band], ∃ (enc enc₀ : _) (𝒜 : Adversary (ten Γ) (toy 8)) (Q a : ℕ),
    Fair (ten Γ) (toy 8) enc enc₀ mat Γ H E 𝒜 Q a ∧ 0 < chance (ten Γ).C ideal (client enc mat Γ H E 1 0 𝒜) := fun Γ hΓ => by
  have ⟨G⟩ : Nonempty Γ.Good := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
    rcases hΓ with rfl | rfl
    exacts [⟨gyreGood⟩, ⟨Band.Engine.good⟩]
  obtain ⟨enc, enc₀, _, _, _, -, h, -, h'⟩ := toy_wins G (fun _ => 4, fun _ => 4, fun _ => 0) ideal mat H E []
  exact ⟨enc, enc₀, _, _, _, h, h'⟩
end Gyre.Records.Typed.Witness
