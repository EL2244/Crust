import Aggregate.Alone.Statement
import Aggregate.Circuit.Proof.Fidelity.ModBuiltReg
import Aggregate.Circuit.Proof.Fidelity.ModDigest
import Aggregate.Circuit.Proof.Fidelity.ModPinnedKind
import Aggregate.Circuit.Proof.Fidelity.ModRows
import Aggregate.Circuit.Proof.Fidelity.ModShownRead
import Aggregate.Circuit.Proof.Fidelity.ModVerifier
import Aggregate.Inner.Proof.Game.Top
import Aggregate.Outer.Proof.Classical
open Aggregate.Iop.Fidelity Aggregate.Iop.Mod.Fidelity.KeyTable Aggregate.Iop.Mod.InnerGame Common Compressed

/-! # The inner proof alone: what an accepting run shows of the database -/

noncomputable section
namespace Aggregate.Alone
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.WalkGame
open Aggregate.Iop.Fidelity.Shown (System sorts cut kindOf texts foldReader base input label digest digests kindOf_mem)
open Aggregate.Iop.Fidelity.Built (cell flat_length flat_digest digests_at locate_head)
open Aggregate.Iop.InnerGame (column wordOfCell nums)
open Aggregate.Outer (Ends)
open Aggregate.Iop.Fields (K)

/-! ## Runs of programs -/
section Ends
variable {C V α γ : Type} {R R' : DB C V}
theorem ends_bind {p : _root_.Common.Prog C (fun _ => V) α} {f : α → _root_.Common.Prog C (fun _ => V) γ} {b : γ} (h : Ends R (p.bind f) b) :
    ∃ a, Ends R p a ∧ Ends R (f a) b := by
  induction p with
  | ret a => exact ⟨a, rfl, h⟩
  | draw μ k ih => obtain ⟨x, hx⟩ := h; obtain ⟨a, h1, h2⟩ := ih x hx; exact ⟨a, ⟨x, h1⟩, h2⟩
  | ask c k ih => obtain ⟨v, hv, hx⟩ := h; obtain ⟨a, h1, h2⟩ := ih v hx; exact ⟨a, ⟨v, hv, h1⟩, h2⟩
theorem ends_mono {p : _root_.Common.Prog C (fun _ => V) α} {a : α} (h : Ends R p a) (hw : R.Within R') : Ends R' p a := by
  induction p with
  | ret a => exact h
  | draw μ k ih => obtain ⟨x, hx⟩ := h; exact ⟨x, ih x hx⟩
  | ask c k ih => obtain ⟨v, hv, hx⟩ := h; exact ⟨v, hw _ _ hv, ih v hx⟩
theorem ends_each : ∀ {n : ℕ} {f : Fin n → _root_.Common.Prog C (fun _ => V) α} {v : Fin n → α}, Ends R (_root_.Common.each n f) v →
    ∀ i, Ends R (f i) (v i)
  | 0, _, _, _, i => i.elim0
  | n + 1, f, v, h, i => by
    obtain ⟨a, h1, h2⟩ := ends_bind h
    obtain ⟨w, h3, h4⟩ := ends_bind h2
    obtain rfl : Fin.cons a w = v := h4
    exact Fin.cases h1 (ends_each h3) i
theorem calls_each {o : C → Bool} {m : ℕ} : ∀ {n : ℕ} {f : Fin n → _root_.Common.Prog C (fun _ => V) α}, (∀ i, (f i).Calls o m) →
    (_root_.Common.each n f).Calls o (n * m)
  | 0, _, _ => trivial
  | n + 1, f, h => calls_mono (calls_bind (h 0) fun _ => calls_bind (b := 0) (calls_each fun i => h i.succ)
      fun _ => trivial) (le_of_eq (by ring))
end Ends

theorem record_within {D R : DB (Cell sorts) sorts.Val} : ∀ {cs}, Ends D (record cs) R → R.Within D
  | [], h => by obtain rfl : (fun _ => none) = R := h; exact fun _ _ e => by cases e
  | c :: cs, h => by
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨R₀, h1, rfl⟩ := ends_bind (p := record cs) (f := fun R₀ => .ret (R₀.put c v)) h
    intro c' u hu
    by_cases e : c' = c
    · subst e; rw [Bridge.put_self] at hu; exact hu ▸ hv
    · exact record_within h1 _ _ (by rwa [DB.put, Function.update_of_ne e] at hu)
theorem record_calls : ∀ cs, (record cs).Calls (fun _ => true) cs.length
  | [] => trivial
  | c :: cs => ⟨by simp, fun v => show ((record cs).bind fun R₀ => .ret (DB.put R₀ c v)).Calls _ (cs.length + 0) from
      calls_bind (record_calls cs) fun _ => trivial⟩

/-! ## Registration -/
variable (D : DB (Cell sorts) sorts.Val) (T : Built.Tree)
/-- The digest that the database holds for an input of the tree. -/
def digAt (rest : List ℕ) (w : List K) : List K :=
  List.ofFn ((base doms).dig ((D (Built.cell T.salt 1 (dom T rest) w)).getD 0))
/-- The input at a place of the tree, on the values of the database. -/
def nodeAt : List ℕ → ℕ → List K
  | [], i => leaf T i
  | a :: rest, i => (List.range (2 ^ a)).flatMap fun j => digAt D T rest (nodeAt rest (2 ^ a * i + j))
/-- The database holds the input at a place and all inputs below it. -/
def Whole : List ℕ → ℕ → Prop
  | [], i => D (Built.cell T.salt 1 (dom T []) (nodeAt D T [] i)) ≠ none
  | a :: rest, i => D (Built.cell T.salt 1 (dom T (a :: rest)) (nodeAt D T (a :: rest) i)) ≠ none ∧
      ∀ j < 2 ^ a, Whole rest (2 ^ a * i + j)
variable {D T}
theorem Whole.top : ∀ {rest i}, Whole D T rest i → D (Built.cell T.salt 1 (dom T rest) (nodeAt D T rest i)) ≠ none
  | [], _, h => h
  | _ :: _, _, h => h.1
theorem flatten_ofFn {n : ℕ} {v : Fin n → List K} {g : ℕ → List K} (h : ∀ j, v j = g j) :
    (List.ofFn v).flatten = (List.range n).flatMap g := by
  rw [funext h, List.flatMap_def, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
theorem ends_hash {rest w d} (h : Ends D (hash T rest w) d) :
    d = digAt D T rest w ∧ D (Built.cell T.salt 1 (dom T rest) w) ≠ none := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨by rw [digAt, hv]; rfl, by simp [hv]⟩
theorem ends_commit : ∀ {rest i d}, Ends D (commit T rest i) d → d = digAt D T rest (nodeAt D T rest i) ∧ Whole D T rest i
  | [], _, _, h => ends_hash h
  | a :: rest, i, d, h => by
    obtain ⟨v, h1, h2⟩ := ends_bind h
    have h3 := fun j => ends_commit (ends_each h1 j)
    rw [flatten_ofFn (g := fun j => digAt D T rest (nodeAt D T rest (2 ^ a * i + j))) fun j => (h3 j).1] at h2
    exact ⟨(ends_hash h2).1, (ends_hash h2).2, fun j hj => (h3 ⟨j, hj⟩).2⟩
theorem ends_cap {com} (h : Ends D (cap T) com) :
    com = ((List.range (2 ^ T.x.pins.capLog)).flatMap fun e => digAt D T T.steps (nodeAt D T T.steps e)) ∧
      ∀ e < 2 ^ T.x.pins.capLog, Whole D T T.steps e := by
  obtain ⟨v, h1, rfl⟩ := ends_bind h
  have h3 := fun j => ends_commit (ends_each h1 j)
  exact ⟨flatten_ofFn fun j => (h3 j).1, fun e he => (h3 ⟨e, he⟩).2⟩
/-- The count of calls below a place. -/
def count : List ℕ → ℕ | [] => 1 | a :: rest => 2 ^ a * count rest + 1
theorem commit_calls : ∀ rest i, (commit T rest i).Calls (fun _ => true) (count rest)
  | [], _ => ⟨le_rfl, fun _ => trivial⟩
  | _ :: rest, _ => calls_bind (calls_each fun _ => commit_calls rest _) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem cap_calls (hx : T.x ∈ classes) : (cap T).Calls (fun _ => true) 6000000 := by
  refine calls_mono (calls_bind (b := 0) (calls_each fun _ => commit_calls _ _) fun _ => trivial) ?_
  rw [Built.Tree.steps]
  rcases (capLog_of hx).1 with a | a <;> rw [a] <;> decide

theorem digAt_length (rest w) : (digAt D T rest w).length = 7 := List.length_ofFn
theorem nodeAt_length (rest : List ℕ) (i : ℕ) : (nodeAt D T rest i).length =
    match rest with | [] => 218 + Inner.np T.x.pins.n | a :: _ => 7 * 2 ^ a := by
  cases rest with
  | nil => exact node_length limbs T [] i
  | cons a r => exact flat_length (fun _ => digAt_length _ _) _
theorem nodeAt_short (h : T.x ∈ classes) {pre rest : List ℕ} (e : T.steps = pre ++ rest) (i : ℕ) :
    (nodeAt D T rest i).length < 2 ^ 24 := by
  have := node_short limbs h e i
  rw [node_length] at this
  rwa [nodeAt_length]

variable (D T) in
/-- The input at a position under the commitment. -/
def comAt (p : Pos) : sorts.Ws :=
  (locate (T := sorts) [⟨0, 0, T.x.pins.capLog, T.steps, label 0 0, label 0 0, 0⟩] p).elim default fun a =>
    input (nodeAt D T a.2.1 a.2.2)
theorem comAt_eq {ts p rest i} (h : locate (shapeOf T :: ts) p = some (0, rest, i)) :
    comAt D T p = input (nodeAt D T rest i) := by
  unfold comAt
  rw [locate_head h, Option.elim_some]

/-- Each position under the commitment resolves to the registered input. -/
theorem com_words {G : Game sorts} {st : Start sorts} {ts : List (WalkGame.Shape sorts)} (hx : T.x ∈ classes)
    (hG : G.dig = (base doms).dig) (hlen : ∀ w, G.len w = w.1.length) (hkids : ∀ w, G.kids w = (digests w.1).take 4)
    (hshape : ∀ p, G.shape st p = shapeAt 7 (shapeOf T :: ts) p)
    (hcaps : ∀ e < 2 ^ T.x.pins.capLog, (G.caps (.first st))[e]? = (digests ((List.range (2 ^ T.x.pins.capLog)).flatMap
      fun e => digAt D T T.steps (nodeAt D T T.steps e)))[e]?)
    (hW : ∀ e < 2 ^ T.x.pins.capLog, Whole D T T.steps e) (hs : st.salt = T.salt) :
    ∀ p rest i, locate (shapeOf T :: ts) p = some (0, rest, i) → Whole D T rest i ∧
      G.Points D (.first st) p (fun k => (digAt D T rest (nodeAt D T rest i)).getD k 0) ∧
      G.Resolves D st p (fun k => (digAt D T rest (nodeAt D T rest i)).getD k 0) (input (nodeAt D T rest i)) := by
  have res : ∀ p rest i, locate (shapeOf T :: ts) p = some (0, rest, i) → Whole D T rest i →
      G.Resolves D st p (fun k => (digAt D T rest (nodeAt D T rest i)).getD k 0) (input (nodeAt D T rest i)) := by
    intro p rest i hl hw
    obtain ⟨t, ht, -, pre, e, -, -⟩ := locate_tree hl
    obtain rfl := Option.some.inj ht
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hw.top
    refine ⟨label 1 (dom T rest), v, ?_, hs ▸ hv, ?_⟩
    · refine (hshape p).trans ?_
      rw [shapeAt, hl, Option.bind_some, List.getElem?_cons_zero, Option.map_some, hlen,
        Shown.input_val (nodeAt_short hx e i), nodeAt_length]
      cases rest <;> rfl
    · funext k
      rw [hG, digAt, hv, Option.getD_some, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  intro p
  induction p with
  | cap r e' =>
    intro rest i hl
    obtain ⟨t, ht, a, -, c, rfl, rfl⟩ := locate_cap hl
    obtain rfl := Option.some.inj ht
    have c' : e' < 2 ^ T.x.pins.capLog := by simpa [shapeOf] using c
    refine ⟨hW _ c', ?_, res _ _ _ hl (hW _ c')⟩
    obtain rfl : 0 = r := a
    refine Game.Points.cap (pre := .first st) (List.mem_singleton_self _) ?_
    rw [hcaps _ c', digests_at (flat_length (fun _ => digAt_length _ _) _) c', flat_digest (fun _ => digAt_length _ _) c']
    rfl
  | kid q k ih =>
    intro rest i hl
    obtain ⟨a, j, hq, hk', rfl⟩ := locate_kid hl
    obtain ⟨w, p1, p2⟩ := ih _ _ hq
    obtain ⟨t, ht, -, pre', e', -, -⟩ := locate_tree hq
    obtain rfl := Option.some.inj ht
    have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num)
      ((steps_sum hx).2 a (by rw [show T.steps = _ from e']; simp))
    refine ⟨w.2 k hk', Game.Points.kid p1 p2 ?_, res _ _ _ hl (w.2 k hk')⟩
    rw [hkids, Shown.input_val (nodeAt_short hx e' j), List.getElem?_take_of_lt (by omega),
      digests_at (nodeAt_length (a :: rest) j) hk', nodeAt, flat_digest (fun _ => digAt_length _ _) hk']

/-! ## The native check, in any game -/
theorem ext_of_native {T : Sorts} [Fintype T.Val] {G : Game T} {N : Nums} {D : DB (Cell T) T.Val} (hR : Rules G N)
    (hpp : ¬ G.system.PP D) {r : Run T} (hl : G.Linked D r.chain) (hr : G.runs r.chain)
    (hn : G.Named D r.chain.start r.named) {com} (hc : G.ComIs D r.chain.start com)
    (ho : ∀ p ws, r.opened p = some ws → ws ∈ G.words D r.chain p) {u} (hu : D r.chain.last = some u)
    (ha : G.accepts r (r.chain.vals D) u) : G.ext (G.view D (.first r.chain.start)) := by
  have hst : ¬ G.system.ST D := fun h => hpp (Or.inl h)
  have hnb : ∀ ch, ¬ G.bad D ch := fun ch h => hpp (Or.inr ⟨hst, ch, h⟩)
  have ready : ∀ pre ∈ r.chain.prefixes, G.Ready D pre := fun pre hpre => by
    have hs := Chain.start_of_mem_prefixes_acc hpre
    refine ⟨Game.linked_of_mem_prefixes_acc hl hpre, (hR.rounds _ hr).2 _ hpre, fun i hi => ?_, com, hs ▸ hc⟩
    rw [hs] at hi ⊢
    have hi' : i < r.named.length := hn.1 ▸ hi
    exact ⟨r.named[i], hn.2 i _ (List.getElem?_eq_getElem hi')⟩
  by_contra hext
  have hready := ready _ r.chain.self_mem_prefixes_acc
  exact hR.doomRefuses D r u hst hready hn ho (Classical.byContradiction fun hna =>
    hnb r.chain ⟨hready, Game.before_along_acc hR hst hnb r.chain hext ready, hext, u, hu, hna⟩) ha

/-! ## The three classes meet the rules -/
variable {β : Type} {ys : List (Shown.System β)}
theorem reader_ok (h : Reads ys) : (innerReader ys doms).Ok (foldReader ys) (base doms) := by
  replace h := h.1
  have ne : ∀ x, (x = doms.leaf ∨ x = doms.node ∨ ∃ n, x = doms.regLeaf n ∨ x = doms.regNode n) →
      label doms.tag x ≠ label doms.tag doms.msgList := fun x hx =>
    Shown.label_ne _ (doms_apart.2 x hx).1 doms_apart.1 (doms_apart.2 x hx).2
  refine ⟨fun n => ⟨ne _ (.inr (.inr ⟨n, .inl rfl⟩)), ne _ (.inr (.inr ⟨n, .inr rfl⟩))⟩,
    ne _ (.inl rfl), ne _ (.inr (.inl rfl)), fun st h' hh => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
  obtain ⟨ha, y, hy, rfl⟩ := kindOf_mem hk
  obtain ⟨c, hc, e⟩ := h y hy
  have ko : KindOk doms y.kind := e ▸ kind_ok Joint.links_all Joint.rows_all Joint.follows_all hc
  have hs := ha.2.2.2
  refine ⟨fun e => ?_, ko.head _ _ hs, fun ρ hρ => Shown.words_code ys doms ρ ?_, fun ρ => ?_⟩
  · exact ko.2.2.2.1 (Shown.word_inj (ko.2.2.1.trans (by norm_num)) (by norm_num) (ha.1.symm.trans e))
  · have : 2 ^ y.kind.cls.pins.n ≤ 2 ^ 12 := Nat.pow_le_pow_right two_pos ko.n_le
    have h2 : ρ.length ≤ 2 ^ y.kind.cls.pins.n - 64 := hρ
    omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, hS, -, hF⟩ := ko
    simp only [innerReader, hk, Option.elim_some]
    have w := Walk.walk_fair K _ _ (innerQ (wordOfCell (foldReader ys)) Ran.e4
      ((headAt y.kind st).on (ρ.map Subtype.val) 0)) _ _
      ((hF _ _ _ (ρ.map Subtype.val) hs).2.2 sorts.Ws (wordOfCell (foldReader ys))) hS
    exact ⟨Shown.reread_fair w.1 _, (Shown.reread_iop _ _).trans w.2⟩
theorem rules [Fintype sorts.Val] (h : Reads ys) : Rules (game ys doms) nums :=
  inner_rules sorts _ _ (innerReader ys doms) (foldReader ys) (base doms) stream_uniform
    ⟨Subtype.val_injective, fun t => t.2⟩ (reader_ok h)

end Aggregate.Alone
