import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Witness.OnBytes.RunBytesLap
import MoulinHelped.Witness.OnBytes.RunIdealStart
import MoulinHelped.Witness.OnBytes.RunWalkAll
import MoulinHelped.Witness.Runs.ReadyAll
import MoulinHelped.Witness.SigningOnBytes.Gate
import MoulinHelped.Witness.SigningOnBytes.Low
import MoulinHelped.Witness.Spec.SigningOnBytes
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.ByteMove.Run.Gate
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.OnBytes (walk_of still_answer does_start WS ws_bind ws_get ws_need ws_down ws_hash ws_set ws_put ws_failure)
open MoulinHelped.ByteMove.Run.Ideal (mark code table code_view home_zero decode_short seats seats_length begun Fresh')

theorem path_map {Q : Type} {R : Q → Type} {σ σ' β : Type} {a : (x : Q) → σ → R x → σ → Prop} {a' : (x : Q) → σ' → R x → σ' → Prop} (φ : σ → σ')
    (u : ∀ x z y z', a x z y z' → a' x (φ z) y (φ z')) : ∀ {p : Prog Q R β} {z b z'}, Approvals.Path a p z b z' → Approvals.Path a' p (φ z) b (φ z')
  | .ret _, _, _, _, ⟨e, e'⟩ => ⟨e, congrArg φ e'⟩
  | .draw .., _, _, _, ⟨c, t⟩ => ⟨c, path_map φ u t⟩
  | .ask .., _, _, _, ⟨y, z₁, m, t⟩ => ⟨y, φ z₁, u _ _ _ _ m, path_map φ u t⟩
theorem still_wave (k : Kit Tri) (c d) (s : Wires Tri) : OnBytes.Still (s.answer k (.sign c d)) := by
  refine (?_ : WS (act k (.sign c d))) s
  refine ws_bind ws_get fun s => ?_
  rcases s.links[c]? with _ | l
  · exact ws_failure
  dsimp only
  split
  swap; · exact ws_failure
  refine ws_bind (ws_need _) fun _ => ws_bind (ws_down _) fun _ => ws_bind (ws_hash _ _) fun _ => ?_
  refine OnBytes.ws_join (ws_down _) (ws_down _) fun y => ?_
  cases y <;> try exact ws_failure
  exact ws_bind (ws_set _) fun _ => ws_put _ _ _
variable {o : Oracles} {h : Bytes → Dig} (L : Low2 Below o h) (tab : Wit.Tab kit)
abbrev Z := Wires Tri × Below
def Mv (x : ByteMove Tri) (z : Z) (y : x.Reply) (z' : Z) : Prop := OnBytes.Still (z.1.answer kit x) ∧ L.Makes x z y z'
theorem mv_of {x z y z'} (m : L.Makes x z y z') (p : OnBytes.Plainly x := by trivial) : Mv L x z y z' := ⟨still_answer kit x p _, m⟩
def Rch (d : Hosts Tri) (z : Z) : Prop := Wit.Gated kit tab (d, (z.1, z.2.1), z.2.2)
variable {L tab} (sd : OnBytes.Sound tab L.toLow) {d d' : Hosts Tri} {z z' : Z} {K : Bytes → Prop} {y : Bytes} {j : Sit}
include sd
theorem path_real {β : Type} {p : Prog (ByteMove Tri) Reply β} {b} (t : Approvals.Path (Mk o h (Mv L)) p z b z') :
    Approvals.Path (Wit.Answers' kit tab) p ((z.1, z.2.1), z.2.2) b ((z'.1, z'.2.1), z'.2.2) := by
  have mv {x z y z'} (m : Mv L x z y z') : Wit.Answers kit tab ((z.1, z.2.1), z.2.2) x y ((z'.1, z'.2.1), z'.2.2) :=
    Wit.answers_of_walk kit tab ((z.1, z.2.1), z.2.2) x y z'.1 z'.2 (walk_of sd m.1 m.2)
  refine path_map (fun z : Z => (((z.1, z.2.1), z.2.2) : Wit.St kit)) (fun x z y z' m => ?_) t
  cases x with
  | ora a => obtain ⟨rfl, rfl⟩ := m; exact mv (x := .ora a) ⟨fun _ => trivial, _, _, L.ora a _, rfl, rfl⟩
  | fn f => cases f with
    | hash a => obtain ⟨rfl, rfl⟩ := m; exact mv (x := .fn (.hash a)) ⟨fun _ => trivial, _, _, L.fn a _, rfl, rfl⟩
    | _ => exact mv m
  | _ => exact mv m
theorem Rch.step (r : Rch tab d z) (x : Call Tri) {y} (t : Approvals.Path (Mk o h (Mv L)) (Approvals.answer kit x d) z (y, d') z') : Rch tab d' z' :=
  Wit.Gated.step (z := (d, (z.1, z.2.1), z.2.2)) (z' := (d', (z'.1, z'.2.1), z'.2.2)) x r (path_real sd t)
def Kept' (K : Bytes → Prop) (y : Bytes) (disk : List (Sit × Report)) (d : Hosts Tri) : Prop :=
  (∀ a ∈ d.seen, K a) ∧ d.committees = [(0, y)] ∧ d.disk = disk
theorem gate_roster {data} (r : Rch tab d z) (k : K (encode [label "cohort", data])) (e : d.seen = [] ∧ d.committees = [] ∧ d.disk = [])
    (m : L.Makes (.committee 0 data) z (some []) z') : ∃ d', Rch tab d' z' ∧ Kept' K (hashOf h "cohort" [data]) [] d' ∧ d'.traces = d.traces := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (p := Approvals.act kit (.committee 0 data)) (d := d) (z := z) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some [] ∧ z₁ = z' ∧ Kept' K (hashOf h "cohort" [data]) [] d' ∧ d'.traces = d.traces) fun u => by
      simp only [Approvals.act, wq_bind, wq_pass, wq_hashed, wq_modify, wq_pure, id] at u
      exact u _ _ (mv_of L m) ⟨rfl, rfl, ⟨by simpa [Hosts.saw, e.1] using k, by simp [Hosts.saw, e.2.1], e.2.2⟩, rfl⟩
  exact ⟨d', r.step sd (.inr (.committee 0 data)) t, v⟩
theorem gate_key {data b} (e : y = hashOf h "cohort" [data]) (k : K (encode [label "cohort", data])) (r : Rch tab d z) (s : Kept' K y [] d)
    (m : L.Makes (.start j (encode (keyTask y))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K y [] d' ∧
      d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] := by
  obtain ⟨s1, s4, s5⟩ := s
  obtain ⟨_, d₁, z₁, t, rfl, rfl, t1, t2, l, t3⟩ := can (o := o) (h := h) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.key j data).answer kit)
    (Φ := fun a d₁ z₁ => a = some () ∧ z₁ = z ∧ Kept' K y [] d₁ ∧ d₁.traces = d.traces ∧ ∃ l, d₁.grants = ⟨j, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: l) fun v => by
      simp only [OperatorCall.answer, wq_bind, wq_hashed, wq_get, wq_need, wq_modify] at v
      exact v.1 (by simp [Hosts.read, Hosts.saw, s5]) ⟨trivial, trivial, ⟨fun a m => (List.mem_cons.1 m).elim (· ▸ k) (s1 a), s4, s5⟩, rfl, _, by rw [e]⟩
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := Approvals.act kit (.start j (encode (keyTask y)))) (d := d₁) (z := z₁) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K y [] d' ∧ d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩]) fun v => by
      simp only [Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [keyTask, home_zero, t1.2.1, t3, kit, id] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, List.mem_singleton, and_self, decide_true, List.find?_cons_of_pos, if_true,
        Option.map_some, not_true_eq_false, wq_bind, wq_need, wq_pass, wq_modify, wq_pure, id] at v
      exact v.1 (.inr ⟨_, rfl, trivial⟩) _ _ (mv_of L m) ⟨rfl, rfl, t1, by rw [t2]⟩
  exact ⟨d', (r.step sd (.inl (.key j data)) t).step sd (.inr (.start ..)) t', v⟩
omit sd in
theorem read_at {r₀ : Report} (a : ∀ e ∈ d.disk, e.2 = r₀) (a' : (j, r₀) ∈ d.disk) : d.read kit j r₀.committee = some (j, r₀) := by
  rcases u : d.read kit j r₀.committee with _ | e'
  · exact (read_none u _ a' ⟨rfl, rfl⟩).elim
  · obtain ⟨b1, b2, -⟩ := read_some u; rw [← a e' b1, ← show e'.1 = j from b2]
theorem gate_batch {r₀ : Report} {disk b} (e : r₀.committee = y) (l : y.length = 64 ∧ r₀.name.length = 64) (k : K (keyIn o h r₀) ∧ K (imageIn o r₀))
    (r : Rch tab d z) (s : Kept' K y disk d) (a : ∀ e ∈ disk, e.2 = r₀) (a' : (j, r₀) ∈ disk)
    (m : L.Makes (.start j (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t)))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩] := by
  obtain ⟨s1, s4, s5⟩ := s
  have dc : decodeParts (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t))) = some _ := decode_short (by simp [batchTask]) (by
    simp only [batchTask, List.forall_mem_cons, l.1, l.2, Approvals.keyOf, hashOf_length]; decide)
  have rd : d.read kit j y = some (j, r₀) := e ▸ read_at (s5 ▸ a) (s5 ▸ a')
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := Approvals.act kit (.start j (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t))))) (d := d) (z := z)
    (o := o) (h := h) (M := Mv L) (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩]) fun v => by
      simp only [Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [batchTask, show kit.host j = j from rfl, rd] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, not_true_eq_false, false_and, decide_false, if_true, Bool.false_eq_true, Option.filter_some,
        decide_true, Option.map_some, wq_bind, wq_need, wq_keyHash, wq_pass, wq_modify, wq_pure, id] at v
      exact (v.1 (.inl trivial)).1 ⟨e, trivial, rfl⟩ _ _ (mv_of L m) ⟨rfl, rfl, ⟨fun a m => by
        simp only [Hosts.saw, List.cons_append, List.nil_append, List.mem_cons] at m
        rcases m with rfl | rfl | m; exacts [k.1, k.2, s1 a m], s4, s5⟩, rfl⟩
  exact ⟨d', r.step sd (.inr (.start ..)) t', v⟩
theorem gate_reply {c τ a b} (r : Rch tab d z) (e : d.traces[c]? = some τ) (lv : τ.live) (free : τ.stores → d.read kit (kit.host τ.party) τ.new = none)
    (m : L.Makes (.reply c a b) z (some y) z') :
    Rch tab (Wit.Pass.Held.replied o h d c τ a b (τ.stores ∧ ∃ x ∈ some y, 1 < x.length)) z' := by
  obtain ⟨_, d', _, t, rfl, rfl, rfl⟩ := can (p := Approvals.act kit (.reply c a b)) (d := d) (z := z) (o := o) (h := h) (M := Mv L) (Φ := fun x d' z₁ => x = some y ∧
    d' = Wit.Pass.Held.replied o h d c τ a b (τ.stores ∧ ∃ x ∈ some y, 1 < x.length) ∧ z₁ = z')
    fun v => (respond_iff e lv free).1 v _ _ (mv_of L m) ⟨rfl, rfl, rfl⟩
  exact r.step sd (.inr (.reply c a b)) t
omit sd in
theorem start_all {t : Task Tri} {parts} {Q : Hosts Tri → Prop} {τ : Sit → Trace Tri} {w : Wires Tri} {m : Below} {z : World Tri} {s : State Tri}
    (gate : ∀ j d x b x', Rch tab d x → Q d → L.Makes (.start j (encode parts)) x (some b) x' → ∃ d', Rch tab d' x' ∧ Q d' ∧ d'.traces = d.traces ++ [τ j])
    (r : Rch tab d (w, m)) (c : L.core m = (z, s)) (q : Q d) (nm : ∀ j, Names o h w j parts t) (room : t.attempts = 0 → 6 ≤ L.room m) (lz : z.runs.length ≤ 3)
    (ok : t.Ok) (all : t.parties = univ) (hold : t.holders = univ) (sh : ∀ j, (s.share t j).isSome) (cap : ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) (cap' : t.cap.2 = 1) :
    ∃ (d' : Hosts Tri) (l : Sit → Link Tri) (m' : Below), Rch tab d' ({ w with links := w.links ++ seats.map l }, m') ∧
      L.core m' = ({ z with runs := z.runs ++ seats.map (begun t) }, s) ∧ Q d' ∧ d'.traces = d.traces ++ seats.map τ ∧
      ∀ j : Sit, Fresh' t parts (z.runs.length + j) j (l j) := by
  have one (j : Sit) (d : Hosts Tri) (A : List (Link Tri)) (B : List (PrepRun Tri)) (m) (lZ : B.length = j) (z0 : j.val = 0 → B = [])
      (r : Rch tab d ({ w with links := w.links ++ A }, m)) (c : L.core m = ({ z with runs := z.runs ++ B }, s)) (q : Q d)
      (room : t.attempts = 0 → 6 ≤ L.room m + 2 * j) :
      ∃ d' l m', Rch tab d' ({ w with links := w.links ++ (A ++ [l]) }, m') ∧ L.core m' = ({ z with runs := z.runs ++ (B ++ [begun t j]) }, s) ∧ Q d' ∧
        d'.traces = d.traces ++ [τ j] ∧ Fresh' t parts (z.runs.length + j) j l ∧ (t.attempts = 0 → 6 ≤ L.room m' + 2 * (j + 1)) := by
    have j3 : j.val < 3 := j.2
    have st : World.Starts { z with runs := z.runs ++ B } j t (s.share t j).isSome := ⟨ok, by simp [all, show Tri.corrupt = ∅ from rfl],
      by simp only [List.length_append]; show _ < 64; omega, sh j, fun ld => by
        rw [z0 (OnBytes.leads_zero hold ld), List.append_nil, cap', List.countP_eq_zero.2 fun a m => by simp [cap a m]]; norm_num⟩
    obtain ⟨b, l, m', mv, e, kp, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, -, l12, l13, -, lsh⟩ := walks.2.1 _ o h L.toLow { w with links := w.links ++ A }
      m j parts t {} _ (nm j) (fun t0 => by have := room t0; omega) (c ▸ does_start st)
    obtain ⟨d', r', q', t'⟩ := gate j d _ b _ r q mv
    have c' : (L.core m).1.runs.length = z.runs.length + j := by simp [c, lZ]
    have c0 (t0 : t.attempts = 0) : t.candidates = 0 := by
      rcases t with ρ | ⟨S, key, ⟨K, kk, ww⟩⟩ | ⟨S, key, ρ⟩
      · rfl
      · exact absurd ok.2.2.2.1 (by simp only [Task.attempts] at t0; omega)
      · rfl
    refine ⟨d', l, m', by simpa only [List.append_assoc] using r', by simpa only [World.begun, List.append_assoc, begun] using e, q', t',
      ⟨l1, l2, l3, c' ▸ l4, c' ▸ l5, l6, l7, l8, l9, l10, l11, lsh, fun t0 => ⟨List.length_eq_zero_iff.1 (by simp [l13, c0 t0]), l12 t0⟩⟩, fun t0 => ?_⟩
    have := kp.1; have := room t0; rw [if_pos t0] at *; omega
  obtain ⟨d₀, l₀, m₀, r₀, c₀, q₀, t₀, f₀, n₀⟩ := one ⟨0, by decide⟩ d [] [] m rfl (fun _ => rfl) (by simpa using r) (by simpa using c) q room
  obtain ⟨d₁, l₁, m₁, r₁, c₁, q₁, t₁, f₁, n₁⟩ := one ⟨1, by decide⟩ d₀ _ _ m₀ rfl (by simp) r₀ c₀ q₀ n₀
  obtain ⟨d₂, l₂, m₂, r₂, c₂, q₂, t₂, f₂, -⟩ := one ⟨2, by decide⟩ d₁ _ _ m₁ rfl (by simp) r₁ c₁ q₁ n₁
  refine ⟨d₂, fun j => [l₀, l₁, l₂].getD j l₀, m₂, r₂, c₂, q₂, by rw [t₂, t₁, t₀]; simp only [List.append_assoc]; rfl, fun j => ?_⟩
  rcases j with ⟨_ | _ | _ | j, hj⟩; exacts [f₀, f₁, f₂, absurd hj (by show ¬ _ < 3; omega)]
end MoulinHelped.ByteMove.Run.Sign
