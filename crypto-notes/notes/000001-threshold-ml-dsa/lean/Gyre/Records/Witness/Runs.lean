import Gyre.Records.Witness.Signs
/-! # From the start to a key that has moved -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Suite Ext trim gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee Short)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (dist inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- Seeds that can be drawn, with distinct link keys, links that open to their keys, a valid signature for each text, and enough seats. -/
structure Fine (z : Seeds p.N π) : Prop where
  drawn : z ∈ (dist (seeds π)).support
  apart : Function.Injective fun b => (z.kem b).1
  sound : ∀ t b, π.opens (z.kem b).2 (z.link t b).1 = (z.link t b).2
  signs : ∀ i m, ∃ σ, some σ ∈ (dist (π.sig.sign (z.id i).2 m)).support ∧ π.checks (z.id i).1 m σ
  seats : p.T ≤ π.seats
/-- The table `g`, but with challenges 1 and with streams that carry the polynomials `d₁` in key generation and `d₂` in signing. -/
def table (g : (x : In p π) → x.Out) (d₁ d₂ : Party p → Rows p (Poly p)) : (x : In p π) → x.Out
  | .stream k sid i l => match sid.1 with
    | .keygen .. => inlay sid.rows (fun t => sid.1.com.at (trim sid.rows (d₁ i) t) l) 0
    | .sign .. => inlay sid.rows (fun t => sid.1.com.at (trim sid.rows (d₂ i) t) l) 0
    | .reshare .. => g (.stream k sid i l)
  | .coin .. => Ext.of 1
  | x => g x
theorem scene {z : Seeds p.N π} (hz : Fine z) (hp : p.rows + 16 ≤ 2 ^ 25) {c₁ c₂ : Committee p} (ok₁ : c₁.Ok) (ok₂ : c₂.Ok) (τ₁ τ₂ : ℕ → Fq) :
    ∃ d₁ d₂, ∀ ideal enc g, ∃ w : Scene p π, w.ideal = ideal ∧ w.enc = enc ∧ w.z = z ∧ w.g = table g d₁ d₂ ∧
      Tapes w (∃ R r, · = .keygen R r) c₁ τ₁ ∧ Tapes w (∃ a u B r, · = .sign a u B r) c₂ τ₂ := by
  obtain ⟨d₁, h₁⟩ := realize (π := π) hp ok₁ τ₁
  obtain ⟨d₂, h₂⟩ := realize (π := π) hp ok₂ τ₂
  choose sg h h' using hz.signs
  obtain ⟨e, he⟩ := (dist π.kem.keygen).support_nonempty
  refine ⟨d₁, d₂, fun ideal enc g => ⟨⟨ideal, z, table g d₁ d₂, enc, sg, e, hz.apart, hz.sound, h, h', he, hz.seats⟩, rfl, rfl, rfl, rfl,
    h₁ _ _ ?_, h₂ _ _ ?_⟩⟩
  · rintro ⟨_, M⟩ ⟨R, r, ⟨⟩⟩; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · rintro ⟨_, M⟩ ⟨a, u, B, r, ⟨⟩⟩; exact ⟨fun _ _ => rfl, fun _ => rfl⟩

/-! ## Positive chances -/
variable (Γ H E) in
/-- On the seeds `z` and the table `g`, the moves `l` can get the replies `o` and end in the state `s`. -/
def Occurs (ideal : Prop) (enc : Text p π → Bytes) (z : Seeds p.N π) (g : (x : In p π) → x.Out) (l : List (Move p π)) (o : List (Sent p π))
    (s : State p π) : Prop := ∃ b, ((o, s), b) ∈
  (lawWith (Keyed.Witness.beside (hostOf p.C ideal z) g) ((plays l).serve (answer enc Γ H E) empty) .empty).support
theorem chance_pos {ideal : Prop} {B : Client p.N π} {z} (hz : z ∈ (dist (seeds π)).support) {r}
    (hr : r ∈ (lawWith (hostOf p.C ideal z) (B z.public) .empty).support) (h : r.1) : 0 < chance p.C ideal B := by
  have e : chance p.C ideal B = (mean (dist (seeds π)) fun z =>
      mean (lawWith (hostOf p.C ideal z) (B z.public) .empty) fun r => Common.ind r.1).toReal := by
    rw [chance, Keyed.pr_closed, Keyed.dist_bind, mean_bind]
    simp only [Keyed.dist_map, mean_map, Keyed.dist_serve]; rfl
  rw [e]
  exact ENNReal.toReal_pos (Engine.Witness.mean_ne_zero hz (Engine.Witness.mean_ne_zero hr (by rw [ind_pos h]; exact one_ne_zero)))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
theorem Occurs.oracle {ideal enc z g l o} {s : State p π} (h : Occurs Γ H E ideal enc z g l o s) : ∃ b, ((o, s), b) ∈
    (lawWith (hostOf p.C ideal z) (aside In.law ((plays l).serve (answer enc Γ H E) empty)) .empty).support := by
  obtain ⟨b, h⟩ := h
  obtain ⟨T, hT⟩ := Keyed.Witness.occurs (ν := In.law) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none)
    nofun _ _ h
  exact ⟨b, mem_lawWith_map.2 ⟨_, hT, rfl⟩⟩
variable (Γ H E) in
/-- The client that makes the moves `l` against the parties, and then tests the replies and the state. -/
def watch (enc : Text p π → Bytes) (l : List (Move p π)) (P : List (Sent p π) → State p π → Prop) : Client p.N π := fun _ =>
  (fun r => P r.1 r.2) <$> aside In.law ((plays l).serve (answer enc Γ H E) empty)
theorem Cfg.watch (c : Cfg w Γ H E) (hz : Fine w.z) {P} (h : P (c.log.map (·.2)) c.s) :
    0 < chance p.C w.ideal (watch Γ H E w.enc (c.log.map (·.1)) P) :=
  let ⟨_, hb⟩ := Occurs.oracle ⟨_, c.occurs⟩
  chance_pos hz.drawn (mem_lawWith_map.2 ⟨_, hb, rfl⟩) h

/-! ## A key, and a second record -/
theorem enrols (X : Finset (Party p)) (hX : X ⊆ p.C) : ∃ c : Cfg w Γ H E, c.s = empty ∧ c.log.length = #X ∧
    ∀ l, c.b.enrolled l = if l ∈ X then some (w.z.id l).1 else none := by
  induction X using Finset.induction with
  | empty => exact ⟨.start, rfl, rfl, fun _ => rfl⟩
  | insert i X hi ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hX)
    obtain ⟨c', e1, e2, e3⟩ := c.enrol (hX (mem_insert_self _ _)) (by rw [h3, if_neg hi])
    refine ⟨c', e1.trans h1, by rw [e2, h2, card_insert_of_notMem hi], fun l => ?_⟩
    by_cases d : l = i <;> simp [e3, h3, d]
/-- Two committees, the first with honest members alone, and room for a key, its move and the link keys. -/
structure Both (π : Primitives) (c₁ c₂ : Committee p) (r : ℕ) : Prop where
  (ok₁ : c₁.Ok) (one₁ : 1 ≤ c₁.f) (ok₂ : c₂.Ok) (one₂ : 1 ≤ c₂.f) (clean : p.C ∩ c₁.members = ∅) (quorum : Quorum c₁ ∅)
  (key : Room c₁ r 14488) (move : Room c₁ r (1280 * c₂.f)) (slots : #(honest c₁) + #(honest c₂) ≤ π.slots) (procs : 2 * #(honest c₁) ≤ p.procs)
/-- The jobs whose shares go to the committee `c` at most. -/
def Toward (c : Committee p) : Set (Job p π) := {x | ∀ old R r, x = .reshare old R r → R.com = c}
variable {c₁ c₂ : Committee p} {r : ℕ} (G : Γ.Good) (b : Both π c₁ c₂ r) {τ o} (tapes : Tapes w (∃ R r, · = .keygen R r) c₁ τ)
  (hκ : (keyPrepare fun i => τ (2944 + i)).run = (o, some plainKey.material)) (ho : (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10)
  (c₀ : Cfg w Γ H E) (h₀ : c₀.s = empty) (ck : Party p → π.kem.EK) (inj : Set.InjOn ck (p.C ∩ c₂.members : Finset _))
  (old : ∀ l ∈ p.C ∩ c₂.members, ∀ a, (w.z.kem a).1 = ck l → a.val < #(honest c₁))
  (enr : ∀ l ∈ p.C ∩ c₂.members, c₀.b.enrolled l = some (w.z.id l).1)
include G b tapes hκ ho h₀ inj old enr
/-- The first committee draws link keys and makes a key. Then the honest members of the second draw theirs. -/
theorem armed : ∃ c root K R, After (64 * #(honest c₁) + #(honest c₂)) (Toward c₂) c₀ c ∧ Holds c root K ∧ root.record.com = c₁ ∧
    root.root = root ∧ root.bare.Fit ∧ root.bare.key = (plainKey.2.2, image (E plainKey.2.2) plainKey.key) ∧
    (fun i => (K i).eval 0) = plainKey.material.s1 ∧ (∀ x ∈ c.s.disk, x.2.1 = root) ∧ c.s.procs.length = #(honest c₁) ∧ R.com = c₂ ∧
    Listed w c.s.seeds c.b (some root, R.label, R.com) R ∧ (∀ l ∈ p.C, R.keys l = ck l) ∧
    ∀ a : Slot π, a.val < #(honest c₁) → ∃ i ∉ p.C, (i, root.purpose, (w.z.kem a).1) ∈ c.s.seeds := by
  have := b.slots; have := b.procs
  obtain ⟨d, k₁, a₁, s₁, p₁, d₁, n₁, u₁, l₁, -⟩ := makes_record (T := Toward c₂) c₀ (by rw [h₀]; nofun) none 0 b.ok₁ b.one₁ (by rw [h₀]; nofun)
    (by rw [h₀]; show 0 + _ ≤ _; omega) ck (by simp [b.clean]) (by simp [b.clean]) (by simp [b.clean])
  rw [h₀] at p₁ d₁ n₁ u₁
  obtain ⟨e, V, rho, t, K, a₂, h₂, s₂, n₂, key, z, d₂⟩ := makes_key G d ⟨0, c₁, k₁⟩ r b.quorum s₁ l₁ b.key
    (by rw [p₁]; show 0 + _ ≤ _; dsimp only; omega) d₁ ⟨_, _, rfl⟩ tapes hκ ho.1 ho.2
  replace n₁ : d.s.seeds.length = #(honest c₁) := n₁.trans (zero_add _)
  have pur {x} (hx : x ∈ d.s.seeds) : x.2.1 = (none, 0, c₁) := (u₁ x hx).resolve_left nofun
  obtain ⟨f, k₂, a₃, s₃, p₃, d₃, -, -, l₃, hk⟩ := makes_record (T := Toward c₂) e h₂.seeded (some _) 1 b.ok₂ b.one₂
    (fun x hx => by rw [pur (s₂ ▸ hx)]; nofun) (by rw [s₂, n₁]; omega) ck inj (by rw [s₂, n₁]; exact old)
    fun l hl => by rw [(a₁.book.trans a₂.book).enrolled]; exact enr l hl
  refine ⟨f, _, K, ⟨1, c₂, k₂⟩, ((a₁.trans (a₂.mono le_rfl ?_)).trans a₃).mono (by dsimp only; omega), h₂.mono a₃ s₃, rfl, rfl, ?_,
    key.trans (Main.generates.2 E plainKey), z, d₃ ▸ d₂, by rw [p₃, n₂, p₁]; exact zero_add _, rfl, l₃, hk, fun a ha => ?_⟩
  · rintro _ rfl; nofun
  · show #_ ≤ _; simp [b.clean]
  · have hx := List.getElem?_eq_getElem (n₁ ▸ ha)
    obtain ⟨_, e1, -, e2, -⟩ := s₁ _ _ hx
    refine ⟨_, e2, (a₂.seeds.trans a₃.seeds).subset ?_⟩
    have m := List.mem_of_getElem? hx
    exact (show d.s.seeds[a.val] = (d.s.seeds[a.val].1, (none, 0, c₁), (w.z.kem a).1) from Prod.ext rfl (Prod.ext (pur m) e1)) ▸ m
omit G b tapes hκ ho h₀ inj old enr in
variable (E) in
/-- The name has moved from `c₁` to `c₂` and is protected, and the honest newcomers store shares of the short secret of its key. -/
def Carried (c₁ c₂ : Committee p) (s : State p π) (name : Label p π) : Prop :=
  (∃ root R r M V, name = .moved root R r M V ∧ root.root = root ∧ root.record.com = c₁ ∧ R.com = c₂) ∧ name.bare.Fit ∧
  s.Protects name.root ∧ ∃ (key : Pair) (K : Vec 5 Fq[X]), Short key ∧ name.bare.key.2 = image (E name.bare.key.1) key ∧
    (∀ i, (K i).natDegree ≤ c₂.f ∧ (K i).eval 0 = modq key.1 i) ∧ ∀ j ∈ honest c₂, s.stored j name = some fun i => (K i).eval (c₂.point j)
/-- The key moves to a fit second committee. -/
theorem carried (fit : c₂.Fit) : ∃ c name K, After (72 * #(honest c₁) + 2 * #(honest c₂)) (Toward c₂) c₀ c ∧ Holds c name K ∧
    name.record.com = c₂ ∧ name.bare.key = (plainKey.2.2, image (E plainKey.2.2) plainKey.key) ∧
    (fun i => (K i).eval 0) = plainKey.material.s1 ∧ c.s.procs.length = 2 * #(honest c₁) ∧ (∀ l ∈ p.C, name.record.keys l = ck l) ∧
    (∀ a : Slot π, a.val < #(honest c₁) → ∃ i ∉ p.C, (i, name.root.purpose, (w.z.kem a).1) ∈ c.s.seeds) ∧
    ∀ n c', After n (Toward c₂) c c' → Carried E c₁ c₂ c'.s name := by
  obtain ⟨c, root, K, R, a₁, h, rfl, hr, f₁, key, z, d₁, n₁, rfl, new, hk, sl⟩ := armed G b tapes hκ ho c₀ h₀ ck inj old enr
  obtain ⟨c', M, V, K', a₂, h', s₂, n₂, z'⟩ := h.moves G R r b.quorum (show #_ ≤ _ by simp [b.clean]) new b.move
    (by have := b.procs; omega) d₁
  have a := a₁.trans (a₂.mono le_rfl (T' := Toward R.com) (by rintro _ rfl _ _ _ ⟨⟩; rfl))
  have zero : (fun i => (K' i).eval 0) = plainKey.material.s1 := (funext z').trans z
  refine ⟨c', _, K', a.mono (by omega), h', rfl, key, zero, by omega, hk, fun x hx => by rw [s₂]; simpa only [Label.root, hr] using sl x hx,
    fun n c'' a' => ⟨⟨_, _, _, _, _, rfl, hr, rfl, rfl⟩, ⟨f₁, fit⟩, ⟨by simpa only [Label.root, hr] using f₁, fun x hx _ _ _ e _ _ => ?_⟩,
      plainKey.key, K', size_key _, by rw [show (Label.moved root R r M V).bare.key = _ from key],
      fun i => ⟨h'.low i, congrFun zero i⟩, fun j hj => a'.stored (h'.stored j hj)⟩⟩
  rw [((a.trans a').new x hx).resolve_left (by rw [h₀]; nofun) _ _ _ e]; exact fit
end Gyre.Records.Witness
