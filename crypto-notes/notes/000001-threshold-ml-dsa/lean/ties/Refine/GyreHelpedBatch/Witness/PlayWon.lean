import Refine.GyreHelpedBatch.Witness.PlayPaths
/-! # Scenes exist, and the game on the code can be won -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {O : Oracles} {key : Keys c} {α β : Type}

def bump : Bytes → Bytes | [] => [] | x :: l => (x + 1) :: l
theorem bump_ne (x : Bytes) (h : x.length = 32) : (bump x).length = 32 ∧ bump x ≠ x := by
  cases x with
  | nil => cases h
  | cons a l => exact ⟨h, fun e => absurd (List.cons.inj e).1 (by simp)⟩
/-- A seed for each helper and each nonce: its index, with the kind in the last bit. -/
def seeds (x : ℕ ⊕ ℕ) : Fin 32 → Fin 256 := fix 32 (le 32 (x.elim (2 * ·) (2 * · + 1)))
theorem seeds_new : Set.InjOn seeds {x | x.elim id id < 2 ^ 255} := fun x hx y hy e => by
  have two : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_succ']
  have := congrArg (fun f => number (ofFn f)) e
  simp only [seeds, ofFn_fix 32 _ (le_length _ _), number_le, two] at this
  generalize 2 ^ 255 = B at *
  rcases x with a | a <;> rcases y with b | b <;> simp only [Set.mem_setOf_eq, Sum.elim_inl, Sum.elim_inr, id] at hx hy this <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this <;> first | omega | (congr 1; omega)
/-- Five holders that are their own helpers, three of whom sign, with parties 0 and 3 corrupt. -/
def sceneA : Scene where
  toCommittee := ⟨5, 3, 5, 2, 1, 1, true⟩
  valid := by simp [Committee.Valid]
  Ch := {0, 3}
  Cs := {0, 3}
  runs := 1
  groups := 1
  few := ⟨by decide, by decide, fun _ j i h => by obtain rfl : j = i := Fin.ext h; rfl⟩
  caps := ⟨Nat.one_le_two_pow, by decide⟩
  alt := bump
  alt_ne := bump_ne
  size := fun _ => 1
  seed := seeds
  seed_new := seeds_new
/-- Three holders, two of whom sign, and five helpers apart with two lanes; helper 1 and holder 0 are corrupt. -/
def sceneB : Scene where
  toCommittee := ⟨3, 2, 5, 1, 2, 2, false⟩
  valid := by simp [Committee.Valid]
  Ch := {1}
  Cs := {0}
  runs := 1
  groups := 1
  few := ⟨by decide, by decide, fun h => by cases h⟩
  caps := ⟨Nat.one_le_two_pow, by decide⟩
  alt := bump
  alt_ne := bump_ne
  size := fun _ => 1
  seed := seeds
  seed_new := seeds_new
theorem scenes : (∃ c : Scene, c.shared = true ∧ c.Ch.Nonempty ∧ 1 ≤ c.runs ∧ 1 ≤ c.groups ∧ ∃ τ, (c.size τ).val = 1) ∧
    ∃ c : Scene, c.shared = false ∧ c.Ch.Nonempty ∧ c.Cs.Nonempty ∧ 1 ≤ c.runs ∧ 1 ≤ c.groups ∧ ∃ τ, (c.size τ).val = 1 :=
  ⟨⟨sceneA, rfl, ⟨_, mem_insert_self _ _⟩, le_rfl, le_rfl, 0, rfl⟩,
    sceneB, rfl, ⟨_, mem_singleton_self _⟩, ⟨_, mem_singleton_self _⟩, le_rfl, le_rfl, 0, rfl⟩

def first : State c := ⟨.empty, .empty, ⟨fun _ => none, fun _ _ => none⟩, False⟩
theorem first_quiet {F ω} : Quiet O key F ω (first (c := c)) := ⟨Good.empty, rfl, rfl, id, fun _ h => by cases h⟩
/-- The game in which only a signature wins: a failed call is a loss. -/
def strict (O : Oracles) (key : Keys c) (count n : ℕ) (B : Forger c) : W.Prog Prop := do
  let ω ← sample (tables c.p lock)
  let ((r, m, sig), st) ← aside Raw.law (B.serve (host O key ω) first)
  let pk := keyOf GyreHelped.expand ω st.record r
  pure (¬ st.failed ∧ ((∃ pub, IsPublic pub (c.setting r (pk.1.1, pk.2)) ∧ ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true) ∧ r ∈ st.record.born ∧ ¬ st.record.Signed r m ∧
    st.record.born.length ≤ count ∧ ∀ r' ∈ st.record.born, (st.record.lanes r').length ≤ n))
theorem strict_le (count n : ℕ) (B : Forger c) : W.Pr (strict O key count n B) ≤ W.Pr (game O key count n B) :=
  Prog.Below.pr (.right _ fun _ => .right _ fun _ => .pure fun h => .inr h.2) _

/-- Answers of the oracles: coins off the nodes, and zero elsewhere. -/
def calm : Fixed c
  | .coin _ => fun i => if i = 1 then 1 else 0
  | .g _ => 0 | .stream .. => 0 | .pad1 _ => 0 | .pad2 _ => 0 | .pad3 _ => 0
theorem calm_ok : (cooked (calm (c := c))).Ok := by
  have pad {Γ : Type} [AddCommGroup Γ] [Fintype Γ] (P : Finset (Fin c.N)) : sums P (0 : Pairs c.N Γ) ∈ (Layer.fill P (0 : Γ)).support := by
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, funext fun j => ?_⟩
    simp [sums]
  intro z
  cases z
  case pad1 d => exact pad _
  case pad2 d => exact pad _
  case pad3 d => exact pad _
  all_goals exact PMF.mem_support_uniformOfFintype _
theorem calm_off (z) : Off (cooked (calm (c := c)) (.coin z)) := fun j _ e => by
  have := congrFun e 1
  exact one_ne_zero (α := Fq) this
def own (c : Scene) : Own c.p lock := ⟨0, fun z => cooked calm z, 0, nonceOf []⟩

theorem All.aside {F : Fixed c} {q : Run' c α} {Φ} (h : All F q Φ) : ∃ a, Φ a ∧ Can a (aside Raw.law q) := by
  obtain ⟨a, T, h1, h2⟩ := All.can h (fun _ => none) fun _ _ e => by cases e
  have m {γ δ : Type} {u : Pg γ} {x} (f : γ → δ) (h : Can x u) : Can (f x) (f <$> u) := Can.bind (f := fun y => pure (f y)) h (.pure rfl)
  exact ⟨a, h1, m Prod.fst h2⟩
/-- A play whose paths on some table and answers all meet a property meets it with positive chance. -/
theorem can_play {F : Fixed c} {ω : Table c.p lock} {B : Prog (Ask c) Ask.Reply α} {Φ : α → State c → Prop}
    (h : Plays O key F ω B first Φ) : ∃ y : α × State c, Φ y.1 y.2 ∧ Can y (aside Raw.law (B.serve (host O key ω) first)) :=
  All.aside h
theorem tables_support {p L} (ω : Table p L) : ω ∈ (tables p L).support := PMF.mem_support_uniformOfFintype ω
/-- The published key as a draw, with its signature. -/
theorem drawn [Wide] : ∃ (k : Gyre.Circuit.KeyDraw) (m sig : Bytes), ∀ (c : Scene) (r : Run c.p),
    let P := c.setting r (k.2.2, image (GyreHelped.expand k.2.2) k.key)
    (∃ pub, IsPublic pub P) ∧ ∀ pub, IsPublic pub P → ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true := by
  obtain ⟨k, m, sig, hA, n1, n2, v, sm, ss⟩ := GyreHelped.Witness.published
  have ea : GyreHelped.expand k.rho = Fips204.toMat k.A := by rw [GyreHelped.expand, hA]; rfl
  rw [Fips204.norm_eq_size, ← Fips204.toVec_eq] at n1 n2
  have b1 (i) := size_le_iff.1 n1 i
  have b2 (i) := size_le_iff.1 n2 i
  let d : Gyre.Circuit.KeyDraw := (fun i => ⟨(k.s.1 i + 4).toNat, by have := b1 i; show (Fips204.toVec k.s1 i + 4).toNat < 9; omega⟩,
    fun i => ⟨(k.s.2 i + 4).toNat, by have := b2 i; show (Fips204.toVec k.s2 i + 4).toNat < 9; omega⟩, k.rho)
  have ek : d.key = k.s := Prod.ext (funext fun i => by have := b1 i; show -4 + ((Fips204.toVec k.s1 i + 4).toNat : ℤ) = Fips204.toVec k.s1 i; omega)
    (funext fun i => by have := b2 i; show -4 + ((Fips204.toVec k.s2 i + 4).toNat : ℤ) = Fips204.toVec k.s2 i; omega)
  refine ⟨d, m, sig, fun c r => ⟨GyreHelped.Witness.exists_public _ (Setting.kid_length _) ⟨k.A, hA, ea.symm⟩, fun p hp => ?_⟩⟩
  obtain ⟨u, u1, u2, -⟩ := slice?_small sm
  obtain ⟨w, w1, w2, -⟩ := slice?_small ss
  obtain ⟨y, r1, r2⟩ := WP.spec_imp_exists (Mldsa.verify_internal_spec .MlDsa65 p.pk.deref u w)
  have pk : bytes p.pk.deref.val = k.pk := by
    rw [deref_val, hp.pk, Setting.pk]
    show (PK.of (k.rho, GyreHelped.expand k.rho) (image (GyreHelped.expand k.rho) d.key)).encode = _
    rw [ek, ea]
    show (PK.of k.a (image k.a.2 k.s)).encode = _
    rw [k.image_eq, k.encode_eq]
  rw [pk, u2, w2] at r2
  exact ⟨u, w, u2, w2, by rw [r1, r2.2 v]⟩

/-- The relay of one key generation, by the forger's own moves. -/
theorem key_played {F : Fixed c} (hF : (cooked F).Ok) (off : ∀ z, Off (cooked F (.coin z))) (w : Own c.p lock) (r : Run c.p) {ω k}
    (hk : DrawsKey (w.lanes ω 1 r (.inr ()) 1) k) : Plays O key F ω ((relayKey GyreHelped.expand slots w r).via pass) first
      fun K st => KeyDone GyreHelped.expand slots w ω r k K st.record ∧ Quiet O key F ω st := by
  refine plays_free (relayKey_free w r) (Engine.Witness.key_relays H _ slots w c.ok ?_ (by decide) r ω k _ hk hF off) first_quiet
  have := c.valid.1.2.2
  have := c.valid.2.2.1.2
  exact le_trans (show c.M + c.N ≤ 2 ^ 11 by omega) (Nat.pow_le_pow_right (by decide) (by decide))

/-- **The game can be won** by a signature that the translated verifier accepts, with no failed call: a forger that relays one key
generation and hands in a published signature does so with positive chance. -/
theorem winnable [Wide] (c : Scene) (O : Oracles) (key : Keys c) (r : Run c.p) (g : 1 ≤ c.groups) (n : ℕ) :
    ∃ B : Forger c, 0 < W.Pr (strict O key 1 n B) ∧ W.Pr (strict O key 1 n B) ≤ W.Pr (game O key 1 n B) := by
  obtain ⟨k, m, sig, hk⟩ := drawn
  obtain ⟨ω, -, hd, -⟩ := Engine.Witness.exists_table (own c) c.ok 0 ⟨r, ⟨1, by show 1 < c.groups + 1; omega⟩, 0⟩ rfl GyreHelped.expand k
    (0, 0, 0, 0)
  refine ⟨(relayKey GyreHelped.expand slots (own c) r).via pass >>= fun _ => pure (r, m, sig),
    ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _), strict_le _ _ _⟩
  obtain ⟨⟨_, st⟩, ⟨rfl, K, done, quiet⟩, can⟩ := can_play (Φ := fun y st => y = (r, m, sig) ∧ ∃ K,
    KeyDone GyreHelped.expand slots (own c) ω r k K st.record ∧ Quiet O key calm ω st)
    ((key_played (O := O) (key := key) calm_ok calm_off (own c) r hd).bind fun K st h => plays_pure ⟨rfl, K, h⟩)
  refine (PMF.mem_support_iff _ _).1 (Can.bind (.sample (tables_support ω)) (Can.bind can (.pure (eq_true ?_).symm)))
  obtain ⟨⟨pub, hp⟩, ver⟩ := hk c r
  refine ⟨quiet.fine, ?_, by rw [done.rest]; simp, ?_, by rw [done.rest]; simp, by rw [done.rest]; simp [State.lanes, State.empty]⟩
  · simp only [done.key]; exact ⟨pub, hp, ver pub hp⟩
  · rintro ⟨a, -, ⟨j, hj⟩, h⟩
    have := h j hj
    rw [done.rest] at this; cases this
end Refine.GyreHelpedBatch.Play.Witness
