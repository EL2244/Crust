import Refine.SeedEngineFirm.Proof.Honest.Rows.Track
import Refine.SeedEngineFirm.Proof.Message.Shape
/-! # Messages as functions of the last memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
open Vectors (IsBundle)
variable {aes : Cipher} {k : keys.Keys} {P Q : Plan} {x x' : Mem} {X X' hd : ℕ → Vec} {d j r p : ℕ} {views views' : List Bytes} {l : Load} {s : Step}

/-- The vectors of a round of a run: bundles, bare places and places under words. -/
theorem load_run (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) :
    (∃ s most, IsBundle P l s most ∧ (s ≠ [] ∧ ∀ a ∈ s, a.1 ∈ places P r) ∧ l.word.isSome) ∨ ∃ p ∈ places P r, let s := step P p
      s.packed = none ∧ l.ring = s.ring ∧ l.senders = s.senders.val ∧ l.slots = (0, 1) ∧ l.count = wordCount (deg P) s.ring s.count.val ∧
      (IsBare P p ∧ l.carry = .bare p ∧ l.word = none ∧ l.bytes = ringBytes s.ring s.count.val ∨ ¬ IsBare P p ∧ l.carry = .plain p ∧ l.word.isSome ∧
        l.bytes = if s.ring = .Bit then (upto s.count.val (deg P) * deg P + 7) / 8 else ringBytes s.ring s.count.val) := by
  rcases Message.mem_loads hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨s, most, a, b⟩ := Message.bundle_is F h1 h2 c
    exact .inl ⟨s, most, a, b, (Message.bundles_word c).trans run⟩
  obtain ⟨a, b, c⟩ := Message.mem_unpacked F h1 h2 hp
  have kind := ((online_of F run).places p b).1.1
  have nl : ¬ IsList (step P p) := fun ⟨j, h⟩ => by rcases kind with q | q <;> simp [q] at h
  have size := Message.size_eq (Message.no_cut F b)
  refine .inr ⟨p, a, c, Message.single_fields.1, Message.single_fields.2, (Vectors.single_is b c).slots, ?_⟩
  by_cases e : IsBare P p
  · unfold single
    unfold IsList at nl
    simp only [nl, e, if_true, if_false, size, true_and, and_self, true_or]
  · obtain ⟨q1, q2, q3, q4⟩ := Message.single_run (w := w) nl e run
    exact ⟨q3, .inr ⟨e, q1, by simp [q2], size ▸ q4⟩⟩
theorem load_places (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) {a} (ha : a ∈ l.places P) :
    a.1 ∈ places P r ∧ a.1 < P.steps.val.length ∧ (step P a.1).senders.val = l.senders ∧ (step P a.1).ring = l.ring := by
  rcases load_run F run h1 h2 hl with ⟨s, most, B, h, -⟩ | ⟨p, hp, -, a1, a2, -, -, h⟩
  · rw [Load.places, B.carry] at ha
    obtain ⟨b1, b2, b3, -⟩ := B.places a ha
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 b3
    exact ⟨h.2 a ha, b1, B.senders ▸ ((F.steps _ b1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).2.2.1, b2⟩
  · obtain rfl : a = (p, (step P p).slot.val, 0) := by rcases h with h | h <;> simpa [Load.places, h.2.1] using ha
    exact ⟨hp, ((F.mem_places h1 h2).1 hp).1, a2.symm, a1.symm⟩
/-- The own words of round r. -/
def wordsAt (aes : Cipher) (k : keys.Keys) (P : Plan) (views : List Bytes) (j r : ℕ) : List Vec :=
  (List.range (asks P r).length).map fun i =>
    let w := wordOf aes k (wordLabel views[0]! r views[r - 1]!) (preparers P) (asks P r) i j
    if i < (worded P r).length then w else wholeOf (deg P) (committed P r)[i - (worded P r).length]! 1 w
/-- The part of a place, the term of a vector under its word, and the bytes of the vector. -/
def partOf (P : Plan) (X : ℕ → Vec) (v : Vec) (j p : ℕ) : Vec :=
  (step P p).parts.val.foldl (fun v a => v.add (further P X (step P p) j a.val)) (term P X (step P p) v j)
def hiddenOf (P : Plan) (X : ℕ → Vec) (j : ℕ) (w : List Vec) (l : Load) : Vec := l.word.elim (termOf P X l j) fun a =>
  (termOf P X l j).add (w[a]!.scale (if l.Plain then weightsAt P.terms l.senders j 0 else 1))
def vecOf (P : Plan) (X hd : ℕ → Vec) (j : ℕ) (w : List Vec) (l : Load) : Bytes :=
  if l.senders.testBit j then match l.carry with
    | .list _ => []
    | .bare p => putPoints (deg P) l.ring (masked X (step P p) .none)
    | .plain p => if l.ring = .Bit then putPoints (deg P) l.ring (hiddenOf P X j w l) else
        encode (deg P) l.ring (l.word.elim (partOf P X (hd p) j p) fun a => (partOf P X (hd p) j p).add
          ((narrowed l.ring (wholeOf (deg P) l.ring (step P p).count.val w[a]!)).scale (weightsAt P.terms l.senders j 0)))
    | .packed _ => putPoints (deg P) l.ring (hiddenOf P X j w l)
  else []
theorem vector_eq {y : Member} (B : Base k y) (h : y.done < rounds y.plan) (w) :
    (List.range (loads y.plan (y.done + 1)).length).flatMap (y.vector w (loads y.plan (y.done + 1))) =
      (loads y.plan (y.done + 1)).flatMap (vecOf y.plan y.mem.points y.mem.handed y.me w) := by
  conv_rhs => rw [← List.map_id (loads ..), List.map_eq_map_iff.2 fun _ _ => rfl]
  rw [List.map_id, List.flatMap_def, List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have hi : i < (loads y.plan (y.done + 1)).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Member.vector, Member.hidden, Member.padded, bang hi, vecOf, hiddenOf, B.empty.2.1, B.run,
    Option.elim_none, true_and]
  rcases load_run B.firm B.run (by omega) h (List.getElem_mem hi) with ⟨s, most, q, -⟩ | ⟨p, hp, -, -, -, -, -, ⟨-, q, -⟩ | ⟨-, q, -⟩⟩
  · simp only [q.carry]
  · simp only [q]
  · have : y.part p = partOf y.plan y.mem.points (y.mem.handed p) y.me p := by
      rcases ((online_of B.firm B.run).places p ((B.firm.mem_places (by omega) h).1 hp).1).1.1 with e | e <;> simp only [Party.part, e, partOf]
    simp only [q, this]
/-- The wires that a place reads. -/
def wiresOf (s : Step) : List ℕ := dotWires s ++ s.form.toList.flatMap reads ++ nats s.mask.toList ++ nats s.parts.val
theorem masked_seen (h : ∀ a ∈ wiresOf s, X' a = X a) (v) : masked X' s v = masked X s v := by
  have f (f) (hf : f ∈ s.form) : pointsAt X' s f = pointsAt X s f := by
    have r (a) (ha : a ∈ reads f) : X' a = X a := h a (by simp [wiresOf, show s.form = some f from hf, ha])
    have e : evaluate X' s.ring s.count.val f = evaluate X s.ring s.count.val f := by
      unfold evaluate
      dsimp only
      rw [List.foldl_ext _ (fun sum p => sum.add ((X p.1.val).mul (X p.2.val))) _ fun _ p hp => by
          rw [r p.1.val (by simp only [reads, formWires, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨p, hp, by simp⟩)),
            r p.2.val (by simp only [reads, formWires, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨p, hp, by simp⟩))],
        elim_congr (o := f.linear) (g := fun a => X a.val) fun a ha => r _ (by simp [reads, formWires, show f.linear = some a from ha])]
      exact elim_congr fun a ha => by
        rw [r a.1.val (by simp [reads, starWires, show f.star = some a from ha]), r a.2.val (by simp [reads, starWires, show f.star = some a from ha])]
    unfold pointsAt
    rw [e]
    refine elim_congr fun d hd => ?_
    have w (a) (ha : a ∈ d.left.wire.val :: s.inner.elim [d.right.wire.val] fun e => [e.left.wire.val, e.right.wire.val]) : X' a = X a :=
      h a (by simp only [wiresOf, dotWires, show s.dot = some d from hd, List.mem_append]; exact .inl (.inl (.inl (by simpa using ha))))
    rw [w _ (by simp)]
    cases e : s.inner <;> simp only [e, Option.elim] at w ⊢
    · rw [w _ (by simp)]
    · rw [w _ (by simp), w _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp)))]
  unfold masked
  rw [elim_congr f]
  exact elim_congr fun a ha => by rw [h a.val (by simp [wiresOf, nats, show s.mask = some a from ha])]
theorem wires_lt (F : Framed P) (hp : p < P.steps.val.length) {a} (ha : a ∈ wiresOf (step P p)) : a < P.nodes.val.length := by
  have ⟨_, _, _, _, _, _, _, _, d, e, pa, _, ma, _, _, f, _⟩ := F.steps p hp
  simp only [wiresOf, dotWires, nats, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at ha
  rcases ha with ((⟨u, hu, ha⟩ | ⟨u, hu, ha⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact (d u hu).1.2.2.2.2.1
    cases q : (step P p).inner <;> simp only [q, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at ha
    · exact ha ▸ ((d u hu).2.2.2 q).1
    · rcases ha with rfl | rfl
      exacts [(e _ q).2.2.1.2.2.2.2.1, (e _ q).2.2.2.1]
  · rcases List.mem_append.1 ha with ha | ha
    · exact ((f u hu).1.2.2 a ha).1
    · obtain ⟨z, hz, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨_, b, c⟩ := (f u hu).1.1 z (by simpa using hz)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact c.elim (·.2.2.1) (·.2.2.2.1)
      · exact List.mem_singleton.1 ha ▸ b.1
  exacts [(ma u hu).1.1, (pa.2 u hu).2.2.2.2.1.1]
theorem term_seen (D : Older Q P d) (h : ∀ a ∈ l.places Q, a.1 < Q.steps.val.length ∧ ∀ w ∈ wiresOf (step Q a.1), w < Q.nodes.val.length ∧ X' w = X w) :
    termOf P X' l j = termOf Q X l j := by
  unfold termOf
  unfold Load.places at h
  cases e : l.carry <;> simp only [e] at h ⊢
  · simp only [D.fixed.1, D.deg_eq]
    refine congrArg _ (funext fun a => congrArg _ (congrArg _ (List.map_congr_left fun u hu => ?_)))
    have := h u (List.mem_of_mem_filter hu)
    rw [(D.step _ this.1).1, masked_seen fun w hw => (this.2 w hw).2]
  · obtain ⟨a, b⟩ := h _ (List.mem_singleton_self _)
    simp only [(D.step _ a).1, D.fixed.1, D.deg_eq, masked_seen fun w hw => (b w hw).2]
    refine List.foldl_ext _ _ _ fun v u hu => ?_
    have := b u.val (List.mem_append_right _ (List.mem_map_of_mem hu))
    rw [this.2, D.slot _ this.1]
theorem vec_seen (D : Older Q P d) (h : ∀ a ∈ l.places Q, a.1 < Q.steps.val.length ∧ ∀ w ∈ wiresOf (step Q a.1), w < Q.nodes.val.length ∧ X' w = X w) (w) :
    vecOf P X' hd j w l = vecOf Q X hd j w l := by
  unfold vecOf hiddenOf
  rw [term_seen D h]
  unfold Load.places at h
  cases e : l.carry <;> simp only [e, D.fixed.1, D.deg_eq] at h ⊢
  all_goals obtain ⟨a, b⟩ := h _ (List.mem_singleton_self _)
  · rename_i p
    have : partOf P X' (hd p) j p = partOf Q X (hd p) j p := by
      simp only [partOf, term, further, (D.step _ a).1, D.fixed.1, D.deg_eq, masked_seen fun w hw => (b w hw).2]
      refine List.foldl_ext _ _ _ fun v u hu => ?_
      have := b u.val (List.mem_append_right _ (List.mem_map_of_mem hu))
      rw [this.2, D.slot _ this.1]
    simp only [this, (D.step _ a).1]
  · simp only [(D.step _ a).1, masked_seen fun w hw => (b w hw).2]
/-- The message b of round r. -/
def Msg (aes : Cipher) (k : keys.Keys) (P : Plan) (x : Mem) (views : List Bytes) (j r : ℕ) (b : Bytes) : Prop :=
  r ≤ rounds P ∧ r ≤ views.length ∧ ∃ hd rest, b = (loads P r).flatMap (vecOf P x.points hd j (wordsAt aes k P views j r)) ++ rest ∧
    (∀ p ∈ places P r, Sends (step P p) j → (∀ a ∈ wiresOf (step P p), (x.points a).There) ∧ ((step P p).form = none → Handing P x views j p (hd p))) ∧
    ∀ c ∈ revealIn P r, Entry P x views j c ((wordsAt aes k P views j (r - 1)).drop (worded P (r - 1)).length) rest
theorem words_seen (F : Framed Q) (D : Older Q P d) (hr : r ≤ d) (h2 : r ≤ rounds Q) (v : views <+: views') (h : r - 1 < views.length) :
    wordsAt aes k P views' j r = wordsAt aes k Q views j r := by
  simp only [wordsAt, D.asks F hr h2, D.worded F hr h2, D.committed hr, D.deg_eq, D.prep, view_at v h, view_at v (show 0 < _ by omega)]
theorem Msg.mono (F : FirmOk Q) (run : Q.run = true) (D : Older Q P d) (le : Le Q x x') (v : views <+: views') (h1 : 1 ≤ r) (hr : r ≤ d)
    (up : rounds Q ≤ rounds P) {b} (h : Msg aes k Q x views j r b) : Msg aes k P x' views' j r b := by
  obtain ⟨h2, h3, hd, rest, e, a, c⟩ := h
  have lt {p} (hp : p ∈ places Q r) := ((F.mem_places h1 h2).1 hp).1
  refine ⟨h2.trans up, h3.trans v.length_le, hd, rest, ?_, fun p hp => ?_, fun u hu => ?_⟩
  · rw [e, D.loads F.toFramed h1 hr h2, words_seen F.toFramed D hr h2 v (by omega)]
    refine congrArg (· ++ rest) (List.flatMap_congr fun l hl => ?_)
    by_cases s : l.senders.testBit j
    · refine (vec_seen D (fun u hu => ?_) _).symm
      obtain ⟨b1, b2, b3, -⟩ := load_places F run h1 h2 hl hu
      exact ⟨b2, fun w hw => have := wires_lt F.toFramed b2 hw; ⟨this, le.1 w this ((a _ b1 (by rwa [Sends, b3])).1 w hw)⟩⟩
    · simp only [vecOf, s, Bool.false_eq_true, if_false]
  · rw [(D.rounds r hr).1 h1] at hp
    rw [(D.step p (lt hp)).1]
    exact fun s => ⟨fun w hw => le.point (wires_lt F.toFramed (lt hp) hw) ((a p hp s).1 w hw), fun n => ((a p hp s).2 n).mono F run D le v⟩
  · rw [D.reveal (by omega)] at hu
    rw [words_seen F.toFramed D (by omega) (by omega) v (by omega), D.worded F.toFramed (by omega) (by omega)]
    exact (c u hu).mono F run D le v (Plans.revealIn_lt hu)

end Refine.SeedEngineFirm.Honest.Rows
