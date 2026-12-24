import MoulinMajority.Sealed.Adaptive.Moves.Witness.Plan
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Labels
import MoulinMajority.Sealed.Witness.Eval
/-! # What a machine reads under its pair keys -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Pairs
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.Seen (eval_mapM)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {s : Store G} {κ : Ring G} {pk : Party G → Bytes}

theorem stream_back (u : Stream) : (fun k : Fin (2 ^ 25) => nth u k) = u := funext fun k => dif_pos k.2
theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem joined_swap (u v : Stream) : joined u v = joined v u := funext fun k => Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
variable (T K o i) in
/-- The key of machine i toward j. -/
def keyAt (s : Store G) (j : Party G) (e : Option (Handle G)) : Dig := eval (realAt T K o i s.2) (keyOf i s.1.1 j e)
theorem pairKey_eq (e : Handle G) : pairKey T K o i s j e = .pure (keyAt T K o i s j (some e)) := rfl
theorem point_half (k y) : pointAt T o pk (.inr (.half k y)) = o (.inr (.inl (.prf k (label "pair") y))) := stream_back _
theorem key_some (ne : j ≠ i) (e : Handle G) : keyAt T K o i s j (some e) =
    joined (o (.inr (.inl (.prf (List.ofFn ((s.2.made.lookup (j, e.from i j)).getD 0)) (label "pair") (e.input i j)))))
      (o (.inr (.inl (.prf (List.ofFn (decaps (gear K G) s.2.seed (e.from j i))) (label "pair") (e.input j i))))) := by
  show joined (pointAt T o s.2.pk (.inr (.half (List.ofFn (if j = i then _ else _)) _))) (pointAt T o s.2.pk (.inr (.half (List.ofFn (if i = i then _ else _)) _))) = _
  rw [if_neg ne, if_pos rfl, point_half, point_half]
variable (T o i) in
/-- The calls of OnBytes/Process under the names κ. -/
def innerAt (pk : Party G → Bytes) (κ : Ring G) : (z : OnBytes.Oracle G) → OnBytes.Oracle.Ans G z
  | .inl z => pointAt T o pk (.inl (.inl z)) | .inr y => unspot i κ y (pointAt T o pk (.inl (.inr (spot i κ y))))
theorem answers_old (x) : answers T K o i s (.old κ x) =
    eval (innerAt T o i s.2.pk κ) (x.real i (fun j => (((peers i x).map fun j => (j, keyAt T K o i s j (κ j))).lookup j).getD 0) s.1.2) := by
  unfold answers Wish.real
  rw [eval_bind, eval_mapM, eval_via]
  simp only [eval_map]
  exact congrArg (eval · _) (funext fun z => by cases z <;> rfl)
theorem look_key (f : Party G → Dig) {l : List (Party G)} (m : j ∈ l) : ((l.map fun j => (j, f j)).lookup j).getD 0 = f j := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases u : j = k
    · subst u; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne u]; exact ih ((List.mem_cons.1 m).resolve_left u)
theorem keyed_at (k) (u : Keyed G) (e : peer i u = j) : innerAt T o i pk κ (.inr (.keyed k u)) =
    unspot i ⟨fun _ => κ j, κ.new⟩ (.keyed k u) (pointAt T o pk (.inl (.inr (.keyed k (keying (κ j) κ.new u))))) := by
  subst e; cases u <;> rfl
theorem peer_out (l v) : peer i (.mark l i j v) = j := if_pos rfl
theorem peer_in (ne : j ≠ i) (l v) : peer i (.mark l j i v) = j := if_neg ne
theorem mem_others {S : Finset (Party G)} : j ∈ others S i ↔ j ∈ S.erase i := mem_sort _
theorem point_cover (l y v n) (u : n < 2 ^ 16) : pointAt T o pk (.inl (.inr (.cover l y v n))) = o (.inr (.inl (xofIn l.stream [List.ofFn y, List.ofFn v, le 2 n]))) := by
  show eval o ((T.input pk (.cover l y v n)).elim _ _) = _
  rw [show T.input pk (.cover l y v n) = some (xofIn l.stream [List.ofFn y, List.ofFn v, le 2 n]) from if_pos u]
  exact stream_back _
theorem number_le (hG : G.Fit) (R : Finset (Party G)) (i) : number R i ≤ 256 := by
  have := (hG.1 i).2
  unfold number; split_ifs <;> omega
variable (T o) in
/-- The streams from a to b under the key k and the name e. -/
def flowAt (pk : Party G → Bytes) (k : Dig) (e : Option (Handle G)) (rid : Dig) (R : Finset (Party G)) (a b : Party G) : PairStreams :=
  update (pointAt T o pk (.inl (.inr (.streams (pointAt T o pk (.inl (.inr (.keyed k (.run rid (rising e R (pairOf a b))))))) (nums e R a b)))) : PairStreams) .online
    (pointAt T o pk (.inr (.pad k rid (marks e R a b))))
theorem answers_flow (e rid out R) : answers T K o i s (.flow j e rid out R) =
    if out then flowAt T o s.2.pk (keyAt T K o i s j e) e rid R i j else flowAt T o s.2.pk (keyAt T K o i s j e) e rid R j i := by
  unfold answers Wish.real
  rw [eval_bind]
  cases out
  · show _ = flowAt T o s.2.pk (keyAt T K o i s j e) e rid R j i
    rw [flowAt, pair_swap j i]; rfl
  · rfl
theorem point_wide (k) : pointAt T o pk (.inr (.wide k)) = fun j => o (.inr (.inl (wideIn k j))) := by
  exact eval_each o fun j : Fin 4 => (fn (wideIn k j) : Octets G Stream)
theorem answers_wide (u th) : ∃ k, answers T K o i s (.wide u th) = wideOf fun j => o (.inr (.inl (wideIn k j))) := by
  unfold answers Wish.real
  rw [eval_bind, eval_bind, eval_bind, eval_map]
  exact ⟨_, congrArg wideOf (point_wide (T := T) (pk := s.2.pk) _)⟩
/-- Where both ends of each pair hold one name and form one key, they read the same tags and streams. -/
theorem hears_of (hG : G.Fit) {t : Task G} (rid : Dig) (st : Party G → Store G) (κ : Party G → Ring G) (hp : ∀ i, (st i).2.pk = pk) (new : ∀ i, (κ i).new = t.receivers)
    (sym : ∀ i ∈ everyone t, ∀ j ∈ (everyone t).erase i, κ i j = κ j i ∧ keyAt T K o i (st i) j (κ i j) = keyAt T K o j (st j) i (κ j i))
    (wide : ∀ k, wideOf (fun j => o (.inr (.inl (wideIn k j)))) = 0) :
    ∃ A mac mark, (∀ i ∈ everyone t, ∀ j, A i j = flowAt T o pk (keyAt T K o i (st i) j (κ i j)) (κ i j) rid t.receivers i j) ∧
      ∀ i ∈ everyone t, Hears o i t rid A mac mark (κ i) (answers T K o i (st i)) := by
  let k (a b) := keyAt T K o a (st a) b (κ a b)
  let mac (a b : Party G) (v e) : Mac := pointAt T o pk (.inl (.inr (.keyed (k a b) (.echo (marks (κ a b) t.receivers a b) v e))))
  let mark (a b : Party G) (v) : Mark := pointAt T o pk (.inl (.inr (.keyed (k a b) (.mark .view (nums (κ a b) t.receivers a b) v))))
  refine ⟨fun a b => if a ∈ everyone t then flowAt T o pk (k a b) (κ a b) rid t.receivers a b else flowAt T o pk (k b a) (κ b a) rid t.receivers a b, mac, mark,
    fun i mi j => if_pos mi, fun i mi => ?_⟩
  have marks (v) {S : Finset (Party G)} (sub : S ⊆ everyone t) : let keys j := (((others S i).map fun j => (j, k i j)).lookup j).getD 0
      eval (innerAt T o i pk (κ i)) ((others S i).mapM fun j => at' (.keyed (keys j) (.mark .view i j v))) = (others S i).map (mark i · v) ∧
      eval (innerAt T o i pk (κ i)) ((others S i).mapM fun j => at' (.keyed (keys j) (.mark .view j i v))) = (others S i).map (mark · i v) := by
    intro keys
    rw [eval_mapM, eval_mapM]
    refine ⟨List.map_congr_left fun j m => ?_, List.map_congr_left fun j m => ?_⟩
    · refine (keyed_at _ _ (peer_out ..)).trans ?_
      rw [show keys j = k i j from look_key _ m, new]; rfl
    · have mj := erase_subset_erase i sub (mem_others.1 m)
      refine (keyed_at _ _ (peer_in (ne_of_mem_erase mj) ..)).trans ?_
      rw [show keys j = k j i from (look_key _ m).trans (sym i mi j mj).2, new, (sym i mi j mj).1]; rfl
  refine ⟨fun j mj v e => ?_, fun j mj v e y => ?_, fun v S last m sub => ?_, fun v S y sub => ?_, fun j out => ?_, fun u th => ?_⟩
  · rw [answers_old, hp]
    refine (keyed_at (j := j) _ (.echo i j v e) (if_pos rfl)).trans ?_
    beta_reduce
    rw [show (((peers i (.tag j v e)).map fun j => (j, keyAt T K o i (st i) j (κ i j))).lookup j).getD 0 = k i j from look_key _ (.head _), new]; rfl
  · rw [answers_old, hp]
    refine (eval_map ..).trans (congrArg (fun z => decide (y = z)) ((keyed_at (j := j) _ (.echo j i v e) (if_neg (ne_of_mem_erase mj))).trans ?_))
    beta_reduce
    rw [show (((peers i (.check j v e y)).map fun j => (j, keyAt T K o i (st i) j (κ i j))).lookup j).getD 0 = k j i from (look_key _ (.head _)).trans (sym i mi j mj).2, new,
      (sym i mi j mj).1]; rfl
  · rw [answers_old, hp]
    obtain ⟨m₁, m₂⟩ := marks v sub
    unfold Want.real
    dsimp only [peers]
    rw [eval_bind, m₁, eval_bind, m₂]
    have cover : eval (innerAt T o i pk (κ i)) (at' (.cover .view (total ((others S i).map (mark · i v))) v i)) =
        o (.inr (.inl (xofIn "view stream" [List.ofFn (total ((others S i).map (mark · i v))), List.ofFn v, le 2 (number t.receivers i)]))) := by
      rw [← new i]; exact point_cover _ _ _ _ ((number_le hG ..).trans_lt (by norm_num))
    cases last
    · exact ⟨[], rfl, by rw [if_neg Bool.false_ne_true, eval_bind, eval_bind, cover]; rfl⟩
    · refine ⟨_, ?_, by rw [if_pos rfl, eval_bind, eval_bind, cover]; rfl⟩
      rw [eval_mapM, List.length_map, List.length_zip, List.length_map, min_self, if_pos rfl, others, length_sort]
  · rw [answers_old, hp]
    exact (eval_map ..).trans (congrArg (fun z => decide (y = total z)) (marks v sub).2)
  · rw [answers_flow, hp, new]
    refine ite_congr rfl (fun _ => (if_pos mi).symm) fun _ => ?_
    by_cases mj : j ∈ everyone t
    swap; · exact (if_neg mj).symm
    rw [if_pos mj]
    by_cases e : j = i
    · rw [e]
    · have := sym i mi j (mem_erase.2 ⟨e, mj⟩)
      rw [this.2, this.1]
  · obtain ⟨k, e⟩ := answers_wide (T := T) (K := K) (o := o) (i := i) (s := st i) u th
    rw [e]; exact wide k

/-! ## The values of run keys, streams and pads -/
/-- The values that the stream at an input draws. -/
def drawsAt (o : Tables G) (f : Option Fun) (b : Bool) : Option MoulinMajority.Drawn := f.map fun f n => Stream.draw (lead o _ f) (modulus b) n
theorem eval_drawn (f b) : eval o (drawnAt f b) = drawsAt o f b := by cases f <;> rfl
theorem point_streams (rk n) (u : Use) (m) : let w : PairStreams := o (.inr (.inr (.inl (.streams rk n))))
    (pointAt T o pk (.inl (.inr (.streams rk n))) : PairStreams) u m =
      ((drawsAt o (streamIn rk n u false) false).elim (w u m).1 fun d => (d m : Moulin.Fp), (drawsAt o (streamIn rk n u true) true).elim (w u m).2 fun d => (d m : Fq)) := by
  have mem : u ∈ uses := by simp [uses]
  show eval o (T.value pk (.streams rk n)) u m = _
  rw [Site.value, eval_ask, eval_bind, eval_mapM, eval_pure]
  simp only [seq_eq_bind_map, eval_bind, eval_map, eval_drawn]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf]
theorem point_pad (k rid n m) : let w : Pad := o (.inr (.inr (.inr (.pad k rid n))))
    (pointAt T o pk (.inr (.pad k rid n)) : Pad) m =
      ((drawsAt o (padIn k rid n false) false).elim (w m).1 fun d => (d m : Moulin.Fp), (drawsAt o (padIn k rid n true) true).elim (w m).2 fun d => (d m : Fq)) := by
  show eval o (valueMore pk (eval o (T.cohorts pk)) (.pad k rid n)) m = _
  rw [valueMore, eval_ask, eval_bind, eval_bind, eval_pure, eval_drawn, eval_drawn]
theorem point_run (k rid) {a b : ℕ} (u : a < 256) (v : b < 256) :
    pointAt T o pk (.inl (.inr (.keyed k (.run rid (.inl a, .inl b))))) = lead o 64 (prfIn k "run" [List.ofFn rid, le 1 a, le 1 b]) := by
  show eval o (((inParts (.inl a, .inl b)).map _).elim _ _) = _
  rw [show inParts (G := G) (.inl a, .inl b) = some (le 1 a, le 1 b) from if_pos ⟨u, v⟩]; rfl
theorem draws_p {f v} (h : Draws o f false v) (u : f.isSome) (w m) : ((drawsAt o f false).elim w fun d => (d m : Moulin.Fp)) = (v m).1 := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 u; exact h a rfl m
theorem draws_q {f v} (h : Draws o f true v) (u : f.isSome) (w m) : ((drawsAt o f true).elim w fun d => (d m : Fq)) = (v m).2 := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 u; exact h a rfl m
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Pairs
