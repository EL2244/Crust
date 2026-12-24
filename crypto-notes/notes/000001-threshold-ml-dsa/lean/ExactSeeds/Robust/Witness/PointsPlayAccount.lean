import ExactSeeds.Robust.Witness.PointsPlayBatch
import RobustTools.Proof.Verdict
import RobustTools.Proof.VerdictAccount
import RobustTools.Proof.FormsAffine
import RobustTools.Proof.Veils
/-! # An account on Top, and its answers

A party that has sent Top gives an account on its bundles. The rows have no product, so the message has two parts and no coin stops it. The
party signs the summary, holders answer on it, and their answers lie on a polynomial of degree `f` that is zero at the point of the party. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls.Account
open Classical Finset Function Common Engine Proof
open SeedEngine.Points (Shares)
open RobustTools (Checks Quad Affine veil)
open RobustTools.Proof
open Shares (Rg Wire)

section Talk
variable {C : Checks} (S : C.Statement) (h : C.Hand)
/-- Each part of the message is the part of the honest code. -/
def Honest (t : C.Talk) : Prop := ∀ n (hn : n < t.length), t[n].1 = Checks.part S (t.take n) h
variable {S h} {Z Z' Dg : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)}
theorem Honest.snoc {t : C.Talk} (k : Honest S h t) (y : C.Coins) : Honest S h (t ++ [(Checks.part S t h, y)]) := fun n hn => by
  rcases Nat.lt_or_ge n t.length with l | l
  · rw [List.getElem_append_left l, List.take_append_of_le_length l.le]; exact k n l
  · obtain rfl : n = t.length := by simp at hn; omega
    simp
/-- With no level the prover sends all parts. -/
theorem talk_leaves (flat : ∀ c, (S c).blocks = []) {hash : ℕ → Dg → C.Part → Prog (Z ⊕ Z') (Two V V') (Dg × C.Coins)}
    (grow : ∀ r g e T, Leaves (fun y => Grows T y.2) ((hash r g e).serve (keeps ν) T)) : ∀ n g t T, Honest S h t →
    Leaves (fun r => Grows T r.2 ∧ ∃ t', r.1 = some t' ∧ t'.length = t.length + n ∧ Honest S h t')
      ((Checks.talk S hash (fun t => pure (Checks.part S t h)) n g t).serve (keeps ν) T)
  | 0, _, t, _, k => ⟨fun _ _ e => e, t, rfl, rfl, k⟩
  | n + 1, g, t, T, k => by
    simp only [Checks.talk, pure_bind, serve_seq]
    refine leaves_bind (grow ..) fun y gy => ?_
    rw [if_neg (by rintro ⟨c, m, l, -⟩; simp [flat] at l)]
    refine ExactSeeds.Proof.leaves_mono (talk_leaves flat grow n _ _ _ (k.snoc _)) fun r ⟨a, t', e, l, k'⟩ => ⟨gy.trans a, t', e, ?_, k'⟩
    rw [l, List.length_append, List.length_singleton]; omega
end Talk

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
section Values
variable (d : Dealt G) (t : G.Streams)
/-- The hand of holder `l` for the account of `j` under `st`. -/
def hand (j : G.H) (st : G.Dg) (S : G.accounts.Statement) (l : G.H) : G.accounts.Hand := fun c => (d.own t l, Engine.masks j st S c (cells t l c))
/-- The answer of holder `l` on a summary with the digest `sm`. -/
def reply (y : G.Summary) (sm : G.Dg) (l : G.H) (c : Rg) : G.K c :=
  y.Δ c (d.own t l, cells t l c) + veil (G.ptsK c) ((G.slotsK c).a 0) y.j (t.veil y.j sm c) l
/-- Answers on a form of degree one share its value at the prover. -/
theorem reply_shares {ok ok'} {y : G.Summary} {c : Rg} (h : Affine (G.forms ok ok' c) (y.Δ c)) (sm : G.Dg) :
    (G.ptsK c).Shares ((G.ptsK c).x y.j) Set.univ Γ.f (reply d t y sm · c) (y.Δ c (d.own t y.j, cells t y.j c)) := by
  have a := affineLies _ _ _ _ (G.ptsK c) _ Set.univ Γ.f _ (fun l => (d.own t l, cells t l c)) h
    ⟨fun _ k => lies_forms d.val d.named t k, lies_cells t c⟩
  have b := ((veilLaw _ _ (G.ptsK c) Γ.f _ ∅ ∅ y.j ((G.slotsK c).slot 0)).1 (t.veil y.j sm c) 0).1
  exact (((readAt _ _ _ _ _ _).2 a y.j trivial).add b).congr (fun _ _ => rfl) (add_zero _)
theorem accounts_ok (V : G.Valid) : G.accounts.toChecks.Ok := fun c => ⟨Submodule.subset_span .one, V.nodes c, V.pairs c⟩
end Values

section Acts
variable (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (m : G.Mem ρ) (x : State Γ (Held ρ) × G.tallies.State)
/-- The values and points in a state of the game. -/
def dealt : Dealt G := ⟨Shares.Wire.value a.2 s x.1.values, m.named⟩
/-- The call of `H'` on the statement of an account. -/
abbrev stating (pk : Online.Key) (j : G.H) (l : G.Items ℕ) : G.Hash :=
  .claim j (fun c => (l c).filterMap fun y => (m.trail j)[y.1]?.map (·.u.g, y.2)) (m.claim pk.1.2 pk.2 j l)
theorem stating_congr {m m' : G.Mem ρ} {j : G.H} (h : m.trail j = m'.trail j) (pk : Online.Key) (l) :
    m.claim pk.1.2 pk.2 j l = m'.claim pk.1.2 pk.2 j l ∧ ∀ (T : (z : G.Hash) → Option z.Ans) (v : G.Dg),
      T (stating m pk j l) = some v → T (stating m' pk j l) = some v := by
  have e : m.claim pk.1.2 pk.2 j l = m'.claim pk.1.2 pk.2 j l := funext fun c => by simp only [Mem.claim, h]
  exact ⟨e, fun T v => (congrArg₂ (fun i S => (T (.claim j i S) : Option G.Dg) = some v) (by simp only [h]) e).mp⟩
/-- The memory after an account. -/
def given (j : G.H) (st sm : G.Dg) (t : G.accounts.Talk) : G.Mem ρ :=
  { m with proved := update m.proved j (update (m.proved j) st (some (some t))), signed := update m.signed j (update (m.signed j) sm True) }
/-- A party gives an account on true rows with no product, and signs the summary. -/
theorem host_account {j : G.H} {l : G.Items ℕ} {S} (e : m.claim a.2 (image a.2 s) j l = S) (tr : m.trail j ≠ [])
    (has : ∀ c, ∀ y ∈ l c, m.Has (image a.2 s) j c y) (cp : Capped S) (fresh : ∀ g, m.proved j g = none) (flat : ∀ c, (S c).blocks = [])
    (sound : ∀ g, let h := hand (dealt a s m x) (hid.mix m.streams) j g S j; Checks.Sound S h (Checks.part S [] h)) (T) :
    Leaves (fun r => ∃ st sm t, r.2 (stating m (a, image a.2 s) j l) = some st ∧ r.2 (.summary (summary j st S t)) = some sm ∧ Grows T r.2 ∧
      t.length = Checks.depth S + 2 ∧ Honest S (hand (dealt a s m x) (hid.mix m.streams) j st S j) t ∧
      r.1 = (.proved (some t), given m j st sm t, x))
    ((acts ρ W cap a s hid (.inr (.account j l)) (m, x)).serve (keeps G.uniform) T) := by
  subst e
  simp only [acts, front, parties]
  rw [if_pos ⟨tr, has, cp⟩]
  refine keeps_then (stating m (a, image a.2 s) j l) T fun st T' e grow => ?_
  simp only [fresh, Checks.prove]
  rw [if_pos (by exact sound st), bind_map_left, serve_seq]
  refine leaves_bind (talk_leaves flat (fun r g p T => ExactSeeds.Proof.leaves_mono (keeps_call (Hash.fold r g p) T) fun _ k => k.2) _ st [] T'
    fun _ h => (Nat.not_lt_zero _ h).elim) ?_
  rintro ⟨_, T''⟩ ⟨grow', t, rfl, len, ok⟩
  exact keeps_then (Hash.summary (summary j st _ t)) T'' fun sm _ e' grow'' =>
    ⟨st, sm, t, grow'' _ _ (grow' _ _ e), e', grow.trans (grow'.trans grow''), by simpa using len, ok, rfl⟩
/-- An honest holder answers on an admitted summary that the prover has signed. -/
theorem host_answer {l : G.H} {y : G.Summary} {sm T} (k : m.known ≠ none) (hl : l ∉ G.corrupt) (adm : m.Admits y)
    (e : T (Hash.summary y) = some sm) (sg : m.signed y.j sm) :
    Leaves (· = ((.value (reply (dealt a s m x) (hid.mix m.streams) y sm l), m, x), T))
      ((acts ρ W cap a s hid (.inr (.answer l y)) (m, x)).serve (keeps G.uniform) T) := by
  simp only [acts, front, parties]
  rw [if_pos ⟨k, hl, adm⟩, serve_seq]
  simp only [serve_call, keeps, e, pure_bind]
  rw [if_pos (.inr sg)]
  rfl
end Acts

/-! ## The statement on bundles of Top -/

section Top
variable {A : Mat} {t₀ : Vec 6 Fq} {u : G.Sight} (top : u.step t₀ = .top) {η : Type} (get : η → G.Store) (wire) (j : G.H) (y : G.Packet)
  (n : Fin G.room)
include top
theorem row_prods : (u.row A t₀ get wire j y (.packed n : G.Elem .two)).prods = [] := by
  refine List.flatMap_eq_nil_iff.2 fun z hz => ?_
  obtain ⟨-, k, i, e⟩ := place_top top (mem_toList.1 hz)
  rw [e]; rfl
theorem row_rest (v : η) : (u.row A t₀ get wire j y (.packed n : G.Elem .two)).rest v =
    G.embE (u.term A t₀ j (get v) (.packed n : G.Elem .two) + u.cover t₀ j (get v) (.packed n : G.Elem .two) - y .two (.packed n)) := by
  rw [add_sub_assoc, map_add]
  refine congrArg₂ (· + ·) (congrArg G.embE (sum_congr rfl fun z hz => congrArg _ (sum_congr rfl fun s _ => congrArg _ ?_))) rfl
  obtain ⟨-, k, i, e⟩ := place_top top hz
  rw [e]
  exact ((congrArg (· + _) (ite_self (0 : G.E))).trans (zero_add _)).symm
omit get wire in
/-- The message at a bundle of Top is a form of degree one in bits of its attempts and in the word of its sender. -/
theorem message_form {ok ok'} (out : ∀ b, u.Active b → ∀ k i, ok .two (.top (u.seen b).name k i)) :
    (fun h => G.embE (u.term A t₀ j h (.packed n : G.Elem .two) + u.cover t₀ j h (.packed n : G.Elem .two) - y .two (.packed n))) ∈
      G.forms ok ok' .two := by
  simp only [map_sub, map_add, Sight.term, Sight.cover, map_sum, map_mul]
  refine Form.mem_sub (Form.mem_add (Form.mem_sum _ fun z hz => Form.mem_mul _ (Form.mem_sum _ fun s _ => Form.mem_mul _ ?_))
    (Form.mem_mul _ (Submodule.subset_span (.word _ _ (.packed n) _ _ _)))) ?_
  · obtain ⟨act, k, i, e⟩ := place_top top hz
    rw [e]
    by_cases p : (u.seen z.1).home .two (.top k i) = s
    · have e (h : G.Store) : (u.seen z.1).part A h u.full .two (.top k i) s = h.wire .two (.top (u.seen z.1).name k i) s := by
        simp [Seen.part, Seen.less, Seen.line, Seen.only, Seen.apart, Seen.products, Seen.count, Seen.known, Hand.masked, p]
      simp only [e]
      exact Submodule.subset_span (.wire (c := .two) _ s (out _ act k i))
    · simp only [part_away A _ _ _ (c := .two) (x := .top k i) (.inl trivial) p, map_zero]
      exact zero_mem _
  · simpa using Form.mem_mul (M := G.forms ok ok' .two) (G.embE (y .two (.packed n))) (Submodule.subset_span .one)
end Top

/-- An account on the bundles `L` of bits of the first round that a party has sent. -/
def items (L : List (Fin G.room)) : G.Items ℕ | .two => L.map fun n => (0, some (.packed n)) | _ => []
section Claim
variable {A : Mat} {t₀ : Vec 6 Fq} {m : G.Mem ρ} {j : G.H} {z : G.Said} (tr : m.trail j = [z]) (top : z.u.step t₀ = .top)
  (few : z.u.full = false) (L : List (Fin G.room))
include tr top few
/-- Its rows are those of the bundles, with no product. -/
theorem claim_rows (c : Rg) : ((m.claim A t₀ j (items L) c).all.length ≤ L.length ∧ (m.claim A t₀ j (items L) c).inner = []) ∧
    (m.claim A t₀ j (items L) c).Plain ∧
    ∀ y ∈ (m.claim A t₀ j (items L) c).all, ∃ e : c = .two, ∃ n ∈ L, y.1.prods = [] ∧ ∀ v, e ▸ y.1.rest v =
      G.embE (z.u.term A t₀ j v.1 (.packed n : G.Elem .two) + z.u.cover t₀ j v.1 (.packed n : G.Elem .two) - z.msg .two (.packed n)) := by
  have it : ((items L .two).filterMap fun y => (m.trail j)[y.1]?.map (y.1, ·, y.2)) = L.map fun n => (0, z, some (.packed n)) := by
    simp [items, tr, List.filterMap_map, comp_def]
  have inner : (m.claim A t₀ j (items L) .two).inner = [] := by
    simp only [Mem.claim, it]
    simp [List.flatMap_map, Sight.needs, few]
  have one : (m.claim A t₀ j (items L) .two).rows.length = L.length ∧ ∀ r ∈ (m.claim A t₀ j (items L) .two).rows,
      ∃ n ∈ L, r.prods = [] ∧ ∀ v, r.rest v =
      G.embE (z.u.term A t₀ j v.1 (.packed n : G.Elem .two) + z.u.cover t₀ j v.1 (.packed n : G.Elem .two) - z.msg .two (.packed n)) := by
    simp only [Mem.claim, it, List.map_map, List.length_map, true_and]
    intro r hr
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hr
    refine ⟨n, hn, ?_⟩
    simp only [comp_apply, Option.elim_some]
    exact ⟨row_prods top _ _ j z.msg n, row_rest top _ _ j z.msg n⟩
  have rows : ∀ y ∈ (m.claim A t₀ j (items L) c).all, ∃ e : c = .two, ∃ n ∈ L, y.1.prods = [] ∧ ∀ v, e ▸ y.1.rest v =
      G.embE (z.u.term A t₀ j v.1 (.packed n : G.Elem .two) + z.u.cover t₀ j v.1 (.packed n : G.Elem .two) - z.msg .two (.packed n)) := by
    cases c
    · intro y hy
      exact ⟨rfl, one.2 y.1 (by simpa [inner] using List.fst_mem_of_mem_zipIdx hy)⟩
    all_goals exact fun _ h => (List.not_mem_nil h).elim
  refine ⟨?_, List.flatMap_eq_nil_iff.2 fun y hy => ?_, rows⟩
  · cases c
    · simp [RobustTools.Claim.all, inner, one.1]
    all_goals exact ⟨Nat.zero_le _, rfl⟩
  · obtain ⟨_, _, -, e, -⟩ := rows y hy
    simp [e]
theorem claim_flat (c : Rg) : (m.claim A t₀ j (items L) c).blocks = [] := if_pos (claim_rows tr top few L c).2.1
theorem claim_capped (l : L.length ≤ G.cap) : Capped (m.claim A t₀ j (items L)) :=
  ⟨fun c => ⟨(claim_rows tr top few L c).1.1.trans l, (if_pos (claim_rows tr top few L c).2.1).mpr (claim_flat tr top few L c)⟩,
    Finset.sup_le fun c _ => by simp [claim_flat tr top few L c], fun c => by simp [(claim_rows tr top few L c).1.2]⟩
/-- The rows are zero on a store that gave the message. -/
theorem claim_sound {h : G.accounts.Hand} (sent : ∀ n ∈ L, z.u.Sends t₀ (.packed n : G.Elem .two)) (e : z.msg = z.u.message A t₀ j (h .two).1)
    (p : G.accounts.Part) : Checks.Sound (m.claim A t₀ j (items L)) h p := fun c y hy => by
  obtain ⟨rfl, n, hn, a, b⟩ := (claim_rows tr top few L c).2.2 y hy
  rw [Quad.eval, a, show y.1.rest _ = _ from b _, e, Sight.message, if_pos (sent n hn)]
  simp [RobustTools.Claim.wires]
/-- The summary is admitted once a preparer of the batch is ready. -/
theorem claim_admitted {m' : G.Mem ρ} (out : ∀ b, z.u.Active b → ∀ k i, m'.Out .two (.top (z.u.seen b).name k i)) (st : G.Dg) (t) :
    m'.Admits (summary j st (m.claim A t₀ j (items L)) t) := fun c => by
  have e : (summary j st (m.claim A t₀ j (items L)) t).Δ c = fun v => ((m.claim A t₀ j (items L) c).all.map fun y =>
      Checks.omega t c y.2 * y.1.rest ((m.claim A t₀ j (items L) c).wires
        (v.1, Engine.masks j st (m.claim A t₀ j (items L)) c v.2) (Checks.said t c 0))).sum := by
    funext v
    simp only [summary, Checks.delta, if_pos (claim_rows tr top few L c).2.1, claim_flat tr top few L c]
    exact neg_neg _
  rw [e]
  refine Form.mem_list (M := Form.affine (G.forms m'.Out m'.shown c) G.Cell) (m.claim A t₀ j (items L) c).all (φ := fun y v =>
    Checks.omega t c y.2 * y.1.rest ((m.claim A t₀ j (items L) c).wires (v.1, Engine.masks j st (m.claim A t₀ j (items L)) c v.2)
      (Checks.said t c 0))) fun y hy => Form.mem_mul _ ?_
  obtain ⟨rfl, n, -, -, b⟩ := (claim_rows tr top few L c).2.2 y hy
  exact ⟨_, message_form top j z.msg n out, 0, fun _ _ => (b _).trans (add_zero _).symm⟩
end Claim
end ExactSeeds.Robust.Witness.Controls.Account
