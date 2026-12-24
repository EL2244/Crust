import MoulinHelped.Witness.OnBytes.RunIdealLap
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals MoulinHelped.Byte
open MoulinHelped.Linking (passAt)
variable {o : Oracles} {h : Bytes → Dig} {K : Bytes → Prop} {y : Bytes} {d : Hosts Tri} {x x' : St Tri} {j : Sit}

def Still (K : Bytes → Prop) (y : Bytes) (disk : List (Sit × Report)) (d : Hosts Tri) : Prop :=
  (∀ a ∈ d.seen, K a) ∧ d.approved = [] ∧ d.opened = [] ∧ d.committees = [(0, y)] ∧ d.disk = disk
theorem home_zero (j : Sit) : Tri.committee j = 0 := mem_on.1 (Witness.trio_on_zero ▸ mem_univ j)
theorem decode_short {parts : List Bytes} (u : parts.length ≤ 8) (v : ∀ p ∈ parts, p.length ≤ 64) : decodeParts (encode parts) = some parts := by
  refine decode_encode _ (lt_of_le_of_lt (b := parts.length * 321) ?_ ((Nat.mul_le_mul_right _ u).trans_lt ?_))
  · clear u
    induction parts with
    | nil => simp [encode_nil]
    | cons a p ih =>
      have a1 := v a List.mem_cons_self; have a2 := ih fun _ m => v _ (List.mem_cons_of_mem _ m)
      have a3 := lenBytes_lt (L := a.length) (a1.trans_lt ((show 64 < 2 ^ 7 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
      rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length, Nat.add_mul]; omega
  · exact (show 8 * 321 < 2 ^ 12 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
theorem gate_key {data b} (e : y = hashOf h "cohort" [data]) (k : K (encode [label "cohort", data])) (r : Reach kit o h (d, x)) (s : Still K y [] d)
    (m : Makes kit o h (.start j (encode (keyTask y))) x (some b) x') : ∃ d', Reach kit o h (d', x') ∧ Still K y [] d' ∧
      d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  obtain ⟨d₁, t, t1, t2, l, t3⟩ := Wit.Pass.can_word (k := kit) (o := o) (h := h) (d := d) (z := x) (w := .key j data)
    (Φ := fun d₁ => Still K y [] d₁ ∧ d₁.traces = d.traces ∧ ∃ l, d₁.grants = ⟨j, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: l) fun v => by
      simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_get, wp_need, wp_modify] at v
      exact v.1 (by simp [Hosts.read, Hosts.saw, s5]) ⟨trivial, trivial, ⟨fun a m => (List.mem_cons.1 m).elim (· ▸ k) (s1 a), s2, s3, s4, s5⟩, rfl, _, by rw [e]⟩
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := Wit.Pass.can (p := Approvals.act kit (.start j (encode (keyTask y)))) (d := d₁) (z := x) (k := kit) (o := o) (h := h)
    (Φ := fun a d' z₁ => a = some b ∧ z₁ = x' ∧ Still K y [] d' ∧ d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩]) fun v => by
      simp only [Approvals.act, starting, wp_bind, wp_get, dc] at v
      simp only [keyTask, home_zero, t1.2.2.2.1, t3, kit, id] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, List.mem_singleton, and_self, decide_true, List.find?_cons_of_pos, if_true,
        Option.map_some, not_true_eq_false, wp_bind, wp_need, wp_pass, wp_modify, wp_pure, id] at v
      exact v.1 (.inr ⟨_, rfl, trivial⟩) _ _ m ⟨rfl, rfl, t1, by rw [t2]⟩
  exact ⟨d', (r.step (x := .inl _) (z' := (d₁, x)) t).step (x := .inr (.start ..)) (z' := (d', _)) t', v⟩
theorem gate_batch {r₀ : Report} {disk b} (e : r₀.committee = y) (l : y.length = 64 ∧ r₀.name.length = 64) (k : K (keyIn o h r₀) ∧ K (imageIn o r₀))
    (r : Reach kit o h (d, x)) (s : Still K y disk d) (a : ∀ e ∈ disk, e.2 = r₀) (a' : (j, r₀) ∈ disk)
    (m : Makes kit o h (.start j (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t)))) x (some b) x') : ∃ d', Reach kit o h (d', x') ∧ Still K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩] := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  have dc : decodeParts (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t))) = some _ := decode_short (by simp [batchTask]) (by
    simp only [batchTask, List.forall_mem_cons, l.1, l.2, Approvals.keyOf, hashOf_length]; decide)
  have rd : d.read kit j y = some (j, r₀) := by
    rcases u : d.read kit j y with _ | e'
    · exact (read_none u _ (s5 ▸ a') ⟨rfl, e⟩).elim
    · obtain ⟨b1, b2, -⟩ := read_some u; rw [← a e' (s5 ▸ b1), ← show e'.1 = j from b2]
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := Wit.Pass.can (p := Approvals.act kit (.start j (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t))))) (d := d) (z := x)
    (k := kit) (o := o) (h := h) (Φ := fun a d' z₁ => a = some b ∧ z₁ = x' ∧ Still K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩]) fun v => by
      simp only [Approvals.act, starting, wp_bind, wp_get, dc] at v
      simp only [batchTask, show kit.host j = j from rfl, rd] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, not_true_eq_false, false_and, decide_false, if_true, Bool.false_eq_true, Option.filter_some,
        decide_true, Option.map_some, wp_bind, wp_need, wp_keyHash, wp_pass, wp_modify, wp_pure, id] at v
      exact (v.1 (.inl trivial)).1 ⟨e, trivial, rfl⟩ _ _ m ⟨rfl, rfl, ⟨fun a m => by
        simp only [Hosts.saw, List.cons_append, List.nil_append, List.mem_cons] at m
        rcases m with rfl | rfl | m; exacts [k.1, k.2, s1 a m], s2, s3, s4, s5⟩, rfl⟩
  exact ⟨d', r.step (x := .inr (.start ..)) (z' := (d', _)) t', v⟩

def seats : List Sit := List.finRange Tri.n
theorem seats_length : seats.length = 3 := List.length_finRange
def begun (t : Task Tri) (j : Sit) : PrepRun Tri := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩
def Fresh' (t : Task Tri) (parts : List Bytes) (f : ℕ) (j : Sit) (l : Link Tri) : Prop := l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.runBelow = .inl f ∧
  l.first = f ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = {} ∧ l.isOpen ∧ l.nonce.length = 64 ∧ l.fast = false ∧
  (t.attempts = 0 → l.seeds = [] ∧ ∀ i ≠ j, (l.sent i).1.length = 1568)
theorem start_all (W : Starts) {t : Task Tri} {parts} {Q : Hosts Tri → Prop} {τ : Sit → Trace Tri} {w : Wires Tri} {z : World Tri} {s : State Tri}
    (gate : ∀ j d x b x', Reach kit o h (d, x) → Q d → Makes kit o h (.start j (encode parts)) x (some b) x' →
      ∃ d', Reach kit o h (d', x') ∧ Q d' ∧ d'.traces = d.traces ++ [τ j])
    (r : Reach kit o h (d, w, z, s)) (q : Q d) (nm : ∀ j, Names o h w j parts t) (lw : w.links.length ≤ 3) (lz : z.runs.length ≤ 3)
    (ok : t.Ok) (all : t.parties = univ) (hold : t.holders = univ) (sh : ∀ j, (s.share t j).isSome) (cap : ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) (cap' : t.cap.2 = 1) :
    ∃ (d' : Hosts Tri) (l : Sit → Link Tri), let L := seats.map l
      Reach kit o h (d', { w with links := w.links ++ L }, { z with runs := z.runs ++ seats.map (begun t) }, s) ∧ Q d' ∧
      d'.traces = d.traces ++ seats.map τ ∧ (∀ j : Sit, Fresh' t parts (z.runs.length + j) j (l j)) ∧
      (∀ j, ∀ x ∈ w.links, x.nonce ≠ (l j).nonce) := by
  have one (j : Sit) (d : Hosts Tri) (L : List (Link Tri)) (Z : List (PrepRun Tri)) (lL : L.length ≤ 2) (lZ : Z.length = j) (z0 : j.val = 0 → Z = [])
      (r : Reach kit o h (d, { w with links := w.links ++ L }, { z with runs := z.runs ++ Z }, s)) (q : Q d) :
      ∃ d' l, Reach kit o h (d', { w with links := w.links ++ (L ++ [l]) }, { z with runs := z.runs ++ (Z ++ [begun t j]) }, s) ∧ Q d' ∧
        d'.traces = d.traces ++ [τ j] ∧ Fresh' t parts (z.runs.length + j) j l ∧ ∀ x ∈ w.links, x.nonce ≠ l.nonce := by
    have j3 : j.val < 3 := j.2
    have st : World.Starts { z with runs := z.runs ++ Z } j t (s.share t j).isSome := ⟨ok, by simp [all, show Tri.corrupt = ∅ from rfl],
      by simp only [List.length_append]; show _ < 64; omega, sh j, fun ld => by
        have : j.val = 0 := by
          have : (t.holders \ Tri.corrupt).min = j := ld
          have := Finset.min_le_of_eq (show (⟨0, by decide⟩ : Sit) ∈ _ by simp [hold, show Tri.corrupt = ∅ from rfl]) this
          exact Nat.le_zero.1 this
        rw [z0 this, List.append_nil, cap', List.countP_eq_zero.2 fun a m => by simp [cap a m]]; norm_num⟩
    obtain ⟨b, l, s', mv, e, -, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, fr, l12, l13, -, lsh⟩ := W _ o h (low o h) { w with links := w.links ++ L }
      ({ z with runs := z.runs ++ Z }, s) j parts t {} _ (nm j) (fun _ => by show 2 ≤ 6; norm_num) (does_start st)
    obtain rfl : s' = _ := e
    obtain ⟨d', r', q', t'⟩ := gate j d _ b _ r q mv
    have c : ((low o h).core ({ z with runs := z.runs ++ Z }, s)).1.runs.length = z.runs.length + j := by simp [low, lZ]
    have c0 (t0 : t.attempts = 0) : t.candidates = 0 := by
      rcases t with ρ | ⟨S, key, ⟨K, kk, ww⟩⟩ | ⟨S, key, ρ⟩
      · rfl
      · exact absurd ok.2.2.2.1 (by simp only [Task.attempts] at t0; omega)
      · rfl
    refine ⟨d', l, by simpa only [World.begun, List.append_assoc, begun] using r', q', t', ⟨l1, l2, l3, c ▸ l4, c ▸ l5, l6, l7, l8, l9, l10, l11, lsh,
      fun t0 => ⟨List.length_eq_zero_iff.1 (by simp [l13, c0 t0]), l12 t0⟩⟩, fun x m => fr trivial (by simp; omega) x (List.mem_append_left _ m)⟩
  obtain ⟨d₀, l₀, r₀, q₀, t₀, f₀, n₀⟩ := one ⟨0, by decide⟩ d [] [] (by simp) rfl (fun _ => rfl) (by simpa using r) q
  obtain ⟨d₁, l₁, r₁, q₁, t₁, f₁, n₁⟩ := one ⟨1, by decide⟩ d₀ _ _ (by simp) rfl (by simp) r₀ q₀
  obtain ⟨d₂, l₂, r₂, q₂, t₂, f₂, n₂⟩ := one ⟨2, by decide⟩ d₁ _ _ (by simp) rfl (by simp) r₁ q₁
  refine ⟨d₂, (![l₀, l₁, l₂] : Fin 3 → _), r₂, q₂, by rw [t₂, t₁, t₀]; simp only [List.append_assoc]; rfl, fun j => ?_, fun j => ?_⟩ <;>
    rcases j with ⟨_ | _ | _ | j, hj⟩
  exacts [f₀, f₁, f₂, absurd hj (by show ¬ _ < 3; omega), n₀, n₁, n₂, absurd hj (by show ¬ _ < 3; omega)]
end MoulinHelped.ByteMove.Run.Ideal
