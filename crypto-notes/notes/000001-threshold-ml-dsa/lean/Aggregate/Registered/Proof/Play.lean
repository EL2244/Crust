import Aggregate.Flat3.Proof.Play
import Aggregate.Registered.Statement

/-! # Runs of the interpreter in parts, and the registered tree -/

noncomputable section
namespace Aggregate.Registered
export Aggregate.Flat3 (on_read on_send on_commit on_chal on_none spends_on)
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Outer Aggregate.Flat3
open Aggregate.Reader (Nw cut cut_at cut_whole NoSend single_tail lookup_mem treeCost Rising)
variable [F : Flat3.Frame] {A : Type} {D : Log} {p : Plan} {T : Tx} {next : A → (ℕ → Flat3.Dig) → Act Unit}

variable (D p T) in
/-- A run of the step a that ends in T is a run of the listing q, and each tree that it opens is planted under a root that
it was given, or that opens the message of the tree's round. -/
def Runs (a : Act Unit) (q : Iop F.Row Unit) (ss : List Step) (roots : ℕ → Flat3.Dig) : Prop :=
  ∀ (t : Tx) (c o : ℕ), (NoSend ss ∨ t.link.msg = []) → p.Keeps q (hist D t.link).length c o → c ≤ p.trees →
    (∀ i, o ≤ i → i < p.trees → Bare t (F.tree i)) → Yields D a t () T →
    Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 q ss) t.link ∧ Grows D t.link T.link (rounds ss) ∧
      (∀ tree, (∀ i, o ≤ i → i < p.trees → tree ≠ F.tree i) → Same t T tree) ∧
      ∀ i, o ≤ i → i < p.trees → Bare T (F.tree i) ∨ ∃ rt, Planted D T (F.tree i) (p.depth i) (p.width i) rt ∧
        (i < c → rt = roots i) ∧ (c ≤ i → p.round i < (hist D T.link).length →
          ∃ a ∈ (hist D T.link)[p.round i]?, ∀ j : Fin F.hw, a.1.at j = rt j)

theorem runs_end (roots) : Runs D p T (fun t => need (t.rest = []) t) (.done (some ())) [] roots := fun t _ _ _ _ _ hb h => by
  obtain ⟨-, rfl⟩ := yields_need.1 h
  exact ⟨by rw [readQ_done]; exact ok_done, Grows.refl _, fun _ _ => Same.of_eq rfl rfl _, fun i h1 h2 => .inl (hb i h1 h2)⟩
theorem runs_absorb {a q ss roots} (w) (hq : NoSend ss) (h : Runs D p T a q ss roots) :
    Runs D p T (absorb w >>= fun _ => a) q ss roots := fun t c o _ hK hc hb hy => by
  obtain ⟨_, s, h1, h2⟩ := yields_bind.1 hy
  obtain rfl := yields_absorb.1 h1
  obtain ⟨a1, a2, a3⟩ := h { t with link.msg := t.link.msg ++ w } c o (.inl hq) hK hc hb h2
  exact ⟨ok_absorb a1, by simpa using (grows_msg _ _).trans a2, a3⟩

theorem runs_iff {a q ss roots} : Runs D p T a q ss roots ↔ RunsTo D p (fun a => .done (some a)) [] [] () T T a q ss roots := by
  simp only [Runs, RunsTo, andThen_done, List.append_nil]
theorem runs_on (hp : p.Small) {k : A → Iop F.Row Unit} {rest : List Step}
    (hk : ∀ a roots, Runs D p T (next a roots) (k a) rest roots) {q : Iop F.Row A} {ss : List Step} {gs : List ℕ}
    {roots : ℕ → Flat3.Dig} (hf : FollowsQ q ss) (ha : AllFit 8192 208 ss) (hs : Single (ss ++ rest)) :
    Runs D p T (playOn p next q ss gs roots) (andThen q k) (ss ++ rest) roots :=
  runs_iff.2 (runs_to hp (fun _ _ _ h => h) (fun a r => runs_iff.1 (hk a r)) hf ha (by rwa [List.append_nil]))
theorem first_round (hp : p.Small) {k : A → Iop F.Row Unit} {rest : List Step}
    (hk : ∀ a roots, Runs D p T (next a roots) (k a) rest roots) {C μ} {q : C → Iop F.Row A} {ss gs roots t c o}
    (hf : FollowsQ (.chal C μ q) ss) (ha : AllFit 8192 208 ss) (hs : Single (ss ++ rest))
    (hK : p.Keeps (andThen (.chal C μ q) k) (hist D t.link).length c o) (hc : c ≤ p.trees)
    (hb : ∀ i, o ≤ i → i < p.trees → Bare t (F.tree i)) (h : Yields D (playOn p next (.chal C μ q) ss (0 :: gs) roots) t () T) :
    ∃ y, (hist D T.link)[(hist D t.link).length]? = some (cut t.link.msg, y) :=
  first_to hp (fun _ _ _ h => h) (fun a r => runs_iff.1 (hk a r)) hf ha (by rwa [List.append_nil]) hK hc hb h

/-! ## Registration -/

theorem calls_of_register (rows) : ∀ h i, (register rows h i).Calls (fun _ => true) (2 ^ (h + 1) - 1)
  | 0, _ => ⟨le_rfl, fun _ => trivial⟩
  | h + 1, i => by
    have : 0 < 2 ^ (h + 1) := by positivity
    rw [show 2 ^ (h + 1 + 1) - 1 = 2 ^ (h + 1) - 1 + (2 ^ (h + 1) - 1 + 1) by rw [pow_succ 2 (h + 1)]; omega]
    exact Aggregate.calls_bind (calls_of_register rows h _) fun _ =>
      Aggregate.calls_bind (calls_of_register rows h _) fun _ => ⟨le_rfl, fun _ => trivial⟩

/-- Under a pointer to a registered digest, the descent reads each registered row. -/
theorem reads_register {G : Game Srt} (hd : G.dig = dig) {ch : Chain Srt} {rows}
    (hl : ∀ x, G.len (cut (rows x)) = (G.V ch.cls).rowLen ch.start.msg 0) :
    ∀ (h i : ℕ) {d}, h ≤ 32 → i < 2 ^ (32 - h) → Ends D (register rows h i) d →
      (∃ c, G.Reads D ch c ∧ G.field c (.pos ⟨0, .ofNat _ h, leaf i⟩) = some (.inl d)) →
      ∀ x, x / 2 ^ h = i → G.Reads D ch (.leaf 0 (leaf x) (cut (rows x)))
  | 0, i, _, _, _, ⟨u, hu, e⟩, ⟨c, h1, h2⟩, x, hx => by
    obtain rfl : x = i := by simpa using hx
    obtain rfl : dig u = _ := e
    exact .down h1 (hl x) hu (by rw [Game.key, hd]; exact h2)
  | h + 1, i, _, hh, hi, he, ⟨c, h1, h2⟩, x, hx => by
    obtain ⟨a, ha, he⟩ := ends_bind'.1 he
    obtain ⟨b, hb, u, hu, e⟩ := ends_bind'.1 he
    obtain rfl : dig u = _ := e
    have v : (Fin.ofNat 256 (h + 1)).val = h + 1 := Nat.mod_eq_of_lt (by omega)
    have v' : (Fin.ofNat 256 h).val = h := Nat.mod_eq_of_lt (by omega)
    have r : G.Reads D ch (.node ⟨0, .ofNat _ (h + 1), leaf i⟩ a b) :=
      .down h1 (fun e => by have := congrArg Fin.val e; rw [v] at this; cases this) hu (by rw [Game.key, hd]; exact h2)
    have pw : 2 ^ (32 - h) = 2 * 2 ^ (32 - (h + 1)) := by rw [← pow_succ']; congr 1; omega
    have big : 2 ^ (32 - h) ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos (by omega)
    have lf : ∀ j < 2 ^ 32, (leaf j).val = j := fun j hj => Nat.mod_eq_of_lt hj
    have e : x / 2 ^ h / 2 = i := by rw [Nat.div_div_eq_div_mul, ← pow_succ, hx]
    obtain e' | e' : x / 2 ^ h = 2 * i ∨ x / 2 ^ h = 2 * i + 1 := by omega
    · refine reads_register hd hl h _ (by omega) (by omega) ha ⟨_, r, ?_⟩ x e'
      rw [Game.field, if_pos ⟨rfl, by rw [v, v'], by rw [lf, lf] <;> omega⟩, if_pos (by rw [lf] <;> omega)]
    · refine reads_register hd hl h _ (by omega) (by omega) hb ⟨_, r, ?_⟩ x e'
      rw [Game.field, if_pos ⟨rfl, by rw [v, v'], by rw [lf, lf] <;> omega⟩, if_neg (by rw [lf] <;> omega)]

end Aggregate.Registered
