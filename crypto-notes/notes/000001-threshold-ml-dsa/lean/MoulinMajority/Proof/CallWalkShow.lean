import MoulinMajority.Proof.CallWalkSeat
open Moulin
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {z : St G} {l B : Link G} {s : HiddenStore G} {t : Task G} {h : RoundLog G} {i : Party G}
  {own : Private G × (ℕ → Pair)}

theorem map_of_forall₂ {α β : Type} {R : α → β → Prop} {f : α → β} {l x} (u : List.Forall₂ R l x) (e : ∀ a ∈ l, ∀ b, R a b → f a = b) :
    l.map f = x := by
  induction u with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, e _ List.mem_cons_self _ r, ih fun a m => e a (List.mem_cons_of_mem _ m)]
theorem getD_of_forall₂ {α β : Type} {R : α → β → Prop} {l x} (u : List.Forall₂ R l x) {n : ℕ} (lt : n < l.length) (a b) :
    R (l.getD n a) (x.getD n b) := by
  have := u.get lt (u.length_eq ▸ lt)
  rwa [List.getD_eq_getElem _ _ lt, List.getD_eq_getElem _ _ (u.length_eq ▸ lt)]
theorem lookup_map {α β : Type} [DecidableEq α] {l : List α} (f : α → β) {a} (m : a ∈ l) : (l.map fun a => (a, f a)).lookup a = some (f a) := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    by_cases e : a = b
    · simp [e]
    · rw [List.map_cons, List.lookup, beq_eq_false_iff_ne.2 e]; exact ih ((List.mem_cons.1 m).resolve_left e)
theorem pieces_flatten {x : List Bytes} (u : ∀ y ∈ x, y.length = 64) : pieces (.replicate x.length 64) x.flatten = x := by
  induction x with
  | nil => rfl
  | cons y x ih =>
    have e := u y List.mem_cons_self
    simp only [List.length_cons, List.replicate_succ, pieces, List.flatten_cons, List.take_left' e, List.drop_left' e]
    rw [ih fun y m => u y (List.mem_cons_of_mem _ m)]
theorem spot_label {x : StreamId} {y} (e : x.input = some y) : label y.1 ≠ label "tie" ∧ label y.1 ≠ label "audit" := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> cases e <;> exact ⟨by dsimp only; decide, by dsimp only; decide⟩
def arcCode (l : Link G) (key : Bytes) (a b : Party G) : Coordinator G PairStreams := (fun v u => v.getD (uses.idxOf u) 0) <$> uses.mapM fun u =>
  let one (q : Bool) : Coordinator G Stream := (l.streamId a b u q).input.elim (pure 0) fun y => gAt y.1 (key :: y.2)
  (fun s s' n => ((s.draw Moulin.P n : Fp), (s'.draw q n : Fq))) <$> one false <*> one true
def oneAt (g : Fix') (s : HiddenStore G) (l : Link G) (key : Bytes) (a b : Party G) (u : Use) (q : Bool) : Stream :=
  (l.streamId a b u q).input.elim 0 fun y => seen g s y.1 (key :: y.2)
def arcAt (g : Fix') (s : HiddenStore G) (l : Link G) (key : Bytes) (a b : Party G) : PairStreams := fun u n =>
  (((oneAt g s l key a b u false).draw Moulin.P n : Fp), ((oneAt g s l key a b u true).draw q n : Fq))
def dithAt (g : Fix') (s : HiddenStore G) (l : Link G) (i : Party G) (x : Bytes × ℕ) : Pair := if l.ditherSalt = [] then 0 else
  ditherOf l.task.roundingRow (nth fun j : Fin 8 => seen g s "dither" (x.1 :: { l with party := i }.dither x.2 ++ [le 2 j]))
def nonceAt (h : RoundLog G) (i : Party G) : Bytes := h[0]?.elim [] fun y => (y.2.1 i)[0]?.elim [] (·.2.headD [])
theorem octets_mem {p : Parts G} {f} (e : (p.map (·.1)).find? (· matches .octets _) = some f) : (f, p.octets) ∈ p := by
  rw [List.find?_map, Option.map_eq_some_iff] at e
  obtain ⟨x, e, rfl⟩ := e
  have : p.octets = x.2 := congrArg (fun o : Option (Field G × List Bytes) => o.elim [] (·.2)) e
  rw [this]; exact List.mem_of_find?_eq_some e
theorem batch_octets (b : Batch t) : t.rounds.getD 0 [] = [.nonces, .octets (t.rounders.sort (· ≤ ·))] ∧
    (t.rounds.getD 1 []).find? (· matches .octets _) = some (.octets t.partyList) ∧
    (t.rounds.getD 3 []).find? (· matches .octets _) = some (.octets (t.rounders.sort (· ≤ ·))) := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := b.form <;> exact ⟨rfl, rfl, rfl⟩
variable (F : Facts) (cl : Clean s) (b : Batch t) (hi : i ∈ t.parties) (u : Hist g t h i B own s)
include F cl b hi u
theorem seed_meets (ne : h ≠ []) (r : i ∈ t.rounders) {c x} (lt : c < t.candidates) (sh : Shows s (B.seeds.getD c 0) x) :
    (seen g s "seed" [x, nonceAt h i, le 2 (t.number i), le 2 c]).read 0 192 = (h.octets 0 i).getD c [] := by
  obtain ⟨y, hy⟩ : ∃ y, h[0]? = some y := ⟨_, List.getElem?_eq_getElem (List.length_pos_iff.2 ne)⟩
  obtain ⟨l₀, m, a1, a2, a3, a4, a5, a6, -, ⟨w1, w2⟩, -⟩ := u 0 y hy
  have f : (y.2.1 i).map (·.1) = [.nonces, .octets (t.rounders.sort (· ≤ ·))] := by rw [w1, a4, (batch_octets b).1]
  generalize hp : y.2.1 i = p at *
  obtain ⟨⟨_, x₁⟩, _, rfl, rfl, f₁⟩ := List.map_eq_cons_iff.1 f
  obtain ⟨⟨_, x₂⟩, _, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 f₁
  have p1 := w2 _ List.mem_cons_self; have p2 := w2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [if_pos (by simp [Field.senders, a1, a2, mem_olds, hi])] at p1
  rw [if_pos (by simp [Field.senders, a1, r])] at p2
  simp only [Piece, a3, if_true, a1, a2, a6] at p1 p2
  obtain ⟨v, v1, v2⟩ := getD_of_forall₂ p2.2 (n := c) (by simpa [p2.1] using lt) (0, 0) []
  have z : B.seeds.zipIdx.getD c (0, 0) = (B.seeds.getD c 0, c) := by simp [List.getD, List.getElem?_eq_getElem (p2.1 ▸ lt)]
  rw [z] at v1
  simp only [nonceAt, RoundLog.octets, hy, Option.elim, hp, Parts.octets, List.find?, List.getElem?_cons_zero, p1.1, List.headD]
  rw [F.seenOf G g s _ x _ _ v cl sh v1 (by decide), v2]
theorem keys_meet (two : 2 ≤ h.length) (e : l.task = t) (key : Party G → Bytes) (sh : ∀ j ∈ t.partners i, Shows s (B.runs j) (key j)) :
    (t.partners i).map (fun j => (seen g s "key" (key j :: B.sid :: ({ l with party := i }.ends j).map (le 2 ∘ t.number))).read 0 192) =
      h.octets 1 i := by
  obtain ⟨y, hy⟩ : ∃ y, h[1]? = some y := ⟨_, List.getElem?_eq_getElem two⟩
  obtain ⟨l₀, m, a1, a2, a3, a4, -, -, a7, ⟨w1, w2⟩, -⟩ := u 1 y hy
  have p3 := w2 _ (octets_mem (by rw [w1, a4]; exact (batch_octets b).2.1))
  rw [if_pos (by simp [Field.senders, a1, mem_olds, hi])] at p3
  simp only [Piece, a3, one_ne_zero, if_false, if_true, a1, a2, (a7 one_ne_zero).1, (a7 one_ne_zero).2] at p3
  simp only [RoundLog.octets, hy, Option.elim]
  refine map_of_forall₂ p3 fun j hj y ⟨v, v1, v2⟩ => ?_
  rw [F.seenOf G g s _ _ _ _ v cl (sh j hj) (by simpa only [Link.ends, a1, a2, e] using v1) (by decide), v2]
omit cl b hi u
variable (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include ok law hz
omit F ok law hz in
theorem own_eq (seeds : List Bytes) (keys : Party G → Bytes) : h.own l i seeds keys =
    ((l.task.partners i).mapM fun j => (fun x y => (j, x, y)) <$> arcCode l (keys j) i j <*> arcCode l (keys j) j i) >>= fun arcs =>
      (seeds.zipIdx.mapM fun x => dithers l i x.2 x.1) >>= fun d => pure ⟨fun j => (arcs.lookup j).getD 0, handedAt l.task h i, (d.getD · 0)⟩ := rfl
end MoulinMajority.ByteBlame.Road
