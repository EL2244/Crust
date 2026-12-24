import Refine.GyreHelpedBatch.Witness.HashedBatch
/-! # The crate's helpers pass an honest batch and hand off -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg KeyDone DrawsKey Off relayKey Fix)
open Refine.GyreHelped.Witness (Can)
open Refine.GyreHelpedBatch.Play.Witness (calm calm_ok calm_off cooked nothing tables_support)
open _root_.GyreHelped.Engine.Witness (rank rank_zero rank_succ rank_lt rank_lt_card)
variable {c : Scene} {key : Keys c} {g : (z : Point) → z.V} {ω : Table c.p lock} {st : State c} {r : Run c.p} {K : Query c → Prop}

theorem keys_symm {named : Keys c} (h : ∀ r x y, named r x y = named r y x) (u) (r x y) : keysOf named u r x y = keysOf named u r y x := by
  simp only [keysOf, h r x y, or_comm (a := x.Bad), min_comm (party c x), max_comm (party c x)]
theorem fold_together {γ : Geometry} {α : Type} (O : Oracles) (w : Fin γ.M → Part γ α) (s : Meeting γ) (a) (n : ℕ) :
    ((List.range n).map fun k => ((together O w)^[k] s).2 a).foldl (fun y b => (y.round O (w a) b).2) (s.1 a) = ((together O w)^[n] s).1 a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.foldl_append, ih, iterate_succ_apply']; rfl
/-- Helper `j` under the task name `τ`, with the number that it gets when the honest helpers start in turn. -/
def seat (r : Run c.p) (τ : TaskName) (j : Fin c.M) : Entry c := ⟨j, r, c.size τ, 0, .new _, [], [], rank c.Ch j, τ⟩
/-- No coin of the function is one of the nodes. -/
def OffNodes (g : (z : Point) → z.V) : Prop := ∀ l p, ∀ j ≤ 32, (fun i : Fin 16 => (oraclesOf g).values l p i) ≠ Ext.of ((j : ℕ) : Fq)
theorem messages (sym : ∀ x y, key r x y = key r y x) (off : OffNodes g) {τ} (ht : (c.size τ).val = 1) (A : Mat) (j : Fin c.M) :
    ∃ bs : List Bytes, (bs.foldl (fun (y : Helper c.g) b => (y.round (oraclesOf g) ((seat r τ j).part key A) b).2) (Helper.new c.g)).stage = .passed := by
  have hκ : c.k ≤ 33 := by obtain ⟨-, ⟨b1, b2, b3, b4⟩, ⟨-, c2⟩, -⟩ := c.valid; omega
  have h1 : Circuit.size c.k ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  have h2 : Circuit.shows c.k ≤ 136408 := by rw [Circuit.shows_eq]; split_ifs <;> norm_num
  obtain ⟨n, h | ⟨a, y, t, k, -, -, i, hi, e⟩⟩ := honestPasses (oraclesOf g) c.g (valid_g c) (fun a b => ofFn (key r (.inl a) (.inl b))) (ofFn (dig r))
    (ofFn τ) (fun a => ofFn (c.seed (.inl (rank c.Ch a)))) (sizes c.k (c.size τ)) (c.size τ) A (fun a b => by rw [sym]) (sizes_randoms _ _) (sizes_covers _ _)
    (by rw [sizes_randoms, sizes_covers, ht]; omega)
    (by rw [sizes_covers, ht, one_mul]; exact (Nat.mul_le_mul h2 (show 23 * c.k + 23 ≤ 782 by omega)).trans (by norm_num))
  · have := h j
    rw [← fold_together] at this
    exact ⟨_, this⟩
  · cases t <;> exact absurd e (off _ _ i hi)
/-- Requests to helpers and their senders. -/
def ToHelper : Query c → Prop | .inl ⟨.start .., _⟩ | .inl ⟨.round .., _⟩ | .inl ⟨.handOff .., _⟩ => True | _ => False
variable [Wide]
theorem starts {j : Fin c.M} (hj : j ∉ c.Ch) {τ o} (ho : helperKey GyreHelped.expand slots ω st.record j r = some o)
    (hp : ∃ pub, IsPublic pub (c.setting r (o.rho, o.t))) (hn : st.helpers = rank c.Ch j) : ∃ x,
    host key g ω (code (.start j r τ)) st = pure (some st.helpers, { st with
      code := { st.code with procs := update st.code.procs st.helpers (some x) }, helpers := st.helpers + 1,
      void := st.void ∨ update st.code.procs st.helpers (some x) st.helpers = none }) ∧
    ∀ s : State c, s.code.procs st.helpers = some x → At key g (seat r τ j) o s st.helpers (.new _) := by
  obtain ⟨pub, e1, hp'⟩ := some?_exists hp
  obtain ⟨sk, e2, hs⟩ := some?_exists (exists_helperKey (helperOf key j r o) (fun _ => List.length_ofFn) fun _ => List.length_ofFn)
  obtain ⟨x, e3, x1, x2, x3, x4, x5⟩ := WP.spec_imp_exists (begin_spec (key := key) (e := seat r τ j) (O' := oraclesOf g) hp' hs)
  have lt : ¬ 2 ^ 255 ≤ st.helpers := not_le.2 (below_cap (by have := rank_lt_card hj; have := c.valid.2.2.1.2; omega))
  have e5 : @act c key (calls (oraclesOf g)) ω st.record (.helper st.helpers ⟨j, r, c.size τ, 0, .new _, [], [], st.helpers, τ⟩ none []) (.start j r τ) st.code =
      ok (none, { st.code with procs := update st.code.procs st.helpers (some x) }) := by
    simp only [act, ho, e1]
    erw [e2]
    rw [need, bind_tc_ok, hn]
    erw [e3]; simp
  refine ⟨x, ?_, fun s e => ⟨x, e, x1 ▸ hp', x2 ▸ hs, x4, x3, x5⟩⟩
  unfold code
  rw [host, if_neg (by simp only [hj, ho, lt]; simp), perform_ok e5]; rfl

/-- **The crate's helpers play.** On keys that agree and under each draw whose coins are off the nodes, a relayed key generation and
requests that carry the messages of an honest batch of one group end with each request answered, no failed call and no void key.
Each honest helper has passed and has handed off its group. -/
theorem played (c : Scene) (named : Keys c) (sym : ∀ r x y, named r x y = named r y x) (r : Run c.p) (τ : TaskName) (ht : (c.size τ).val = 1)
    (γ : (z : Seat c) → z.V) (off : OffNodes (funAt γ)) : ∃ l y, (∀ q ∈ l, ToHelper q) ∧ Can y (sample (tables c.p lock) >>= fun ω =>
      aside Oracle.law ((relay c r >>= fun _ => asks l).serve (host (keysAt named γ) (funAt γ) ω) first)) ∧ y.1 ∧ ¬ y.2.failed ∧ ¬ y.2.void ∧
      ∀ j ∉ c.Ch, ∃ n x, y.2.code.procs n = some x ∧ x.sk.me.val = j ∧ x.helper.step = .Passed ∧ ∃ z ∈ x.sender, z.spent.val = [true] := by
  obtain ⟨k, _, _, hk⟩ := Play.Witness.drawn
  obtain ⟨ω, hd⟩ := some_table r (by have := (c.size τ).2; omega) k
  refine can_reach (B := fun s => ¬ s.failed ∧ ¬ s.void ∧ ∀ j ∉ c.Ch, ∃ n x, s.code.procs n = some x ∧ x.sk.me.val = j ∧
    x.helper.step = .Passed ∧ ∃ z ∈ x.sender, z.spent.val = [true]) hd fun s E done => ?_
  obtain ⟨o, e1, e2, -, e3⟩ := done.helper
  refine (Reaches.each (n := c.M) (fun m st => st.record = s ∧ ¬ st.failed ∧ ¬ st.void ∧ st.helpers = rank c.Ch m ∧ ∀ j ∉ c.Ch, j.val < m →
    ∃ x, st.code.procs (rank c.Ch j) = some x ∧ x.sk.me.val = j ∧ x.helper.step = .Passed ∧ ∃ z ∈ x.sender, z.spent.val = [true])
    (fun j st ⟨a1, a2, a3, a4, a5⟩ => ?_) ⟨rfl, id, id, (rank_zero _).symm, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩).trans
      fun st h => .here ⟨h.2.1, h.2.2.1, fun j hj => ⟨_, h.2.2.2.2 j hj j.2⟩⟩
  by_cases hj : j ∈ c.Ch
  · refine .here ⟨a1, a2, a3, by rw [rank_succ, if_pos hj]; exact a4, fun i hi lt => a5 i hi ?_⟩
    have : i.val ≠ j.val := fun e => hi (Fin.ext e ▸ hj)
    omega
  obtain ⟨o', ho, ep⟩ : ∃ o', helperKey GyreHelped.expand slots ω st.record j r = some o' ∧
      (o'.rho, o'.t) = (k.2.2, image (GyreHelped.expand k.2.2) k.key) := ⟨_, a1 ▸ (if_neg hj).mp (e3 j), Prod.ext e1 e2⟩
  obtain ⟨x, e4, at'⟩ := starts (key := keysAt named γ) (g := funAt γ) (τ := τ) hj ho (ep ▸ (hk c r).1) a4
  obtain ⟨bs, fin⟩ := messages (keys_symm sym _ r) off ht (GyreHelped.expand o'.rho) j
  refine .cons (q := code (.start j r τ)) trivial e4 rfl ((rounds (fun _ _ => trivial) ht bs (at' _ (update_self ..)) ⟨Nat.zero_le _, Nat.zero_le _, by
    simp [Helper.new]⟩ fin).trans fun s₁ ⟨n1, y, p, h⟩ => (hands (fun _ _ => trivial) ht h p (ν := fun _ => List.replicate 64 0) fun _ => by simp).trans
      fun s₂ ⟨n2, x', h'⟩ => .here ?_)
  obtain ⟨u, rfl⟩ := n1.trans n2
  refine ⟨a1, a2, by simpa using a3, by rw [rank_succ, if_neg hj, ← a4], fun i hi lt => ?_⟩
  by_cases e : i = j
  · subst e; exact ⟨x', a4 ▸ h'.1, h'.2⟩
  · have lt' : i.val < j.val := by have : i.val ≠ j.val := fun n => e (Fin.ext n); omega
    have ne : rank c.Ch i ≠ st.helpers := a4 ▸ (rank_lt hi lt').ne
    obtain ⟨z, hz⟩ := a5 i hi lt'
    exact ⟨z, by simpa [ne] using hz.1, hz.2⟩
omit [Wide] in
/-- Some draw has all coins off the nodes. -/
theorem off_nodes (c : Scene) : ∃ γ : (z : Seat c) → z.V, OffNodes (funAt γ) := by
  refine ⟨fun z => match z with | .inl (.dig _) => 0 | .inl (.mac _) => 0 | .inl (.val _) => 1 | .inr _ => 0, fun l p j _ e => ?_⟩
  have := congrFun e 1
  simp [oraclesOf, Ext.of] at this
  exact one_ne_zero (α := Fq) this
end Refine.GyreHelpedBatch.Play.Hashed.Witness
