import MoulinMajority.WithoutKeyFile.Witness.Layer
import MoulinMajority.Witness.SigningOnBytes.Phase
import MoulinMajority.Witness.SigningOnBytes.Ready
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign.NoKeyFile
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.Approvals.Witness
open MoulinMajority.Approvals (hashOf Clash coeffs rhoIn hashOf_length)
open MoulinMajority.Witness (tb)
open MoulinMajority.ByteMove.Run.Gate (Mk)
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.OnBytes (does_start wideAt)
open MoulinMajority.ByteMove.Run.Ideal (code table home_zero decode_short seats seats_length begun Fresh' at_seat dg_mark code_key_rid code_batch_rid code_roster code_key code_image code_holds mark_zero)
open MoulinMajority.ByteMove.Run.Walk (cut_eq heard_eq shape cutOf)
open MoulinMajority.Witness.More (fineTable)

section
variable {o : Oracles} {h : Bytes → Dig} (L : Low2 Below o h) (tab : Wit.Tab kit)
def Rch (d : Hosts Tri) (z : Z) : Prop := Gated kit tab (d, (z.1, z.2.1), z.2.2)
variable {L tab} (sd : OnBytes.Sound tab L.toLow) {d d' : Hosts Tri} {z z' : Z} {K : Bytes → Prop} {y : Bytes} {j : Sit}
include sd
theorem Rch.step (r : Rch tab d z) (x : Call Tri) {y} (t : MoulinMajority.Approvals.Path (Mk o h (Mv L)) (WithoutKeyFile.Approvals.answer kit x d) z (y, d') z')
    (b : Bare x := by trivial) : Rch tab d' z' :=
  Gated.step (z := (d, (z.1, z.2.1), z.2.2)) (z' := (d', (z'.1, z'.2.1), z'.2.2)) x b r (path_real sd t)
def Kept' (K : Bytes → Prop) (y : Bytes) (disk : List (Sit × Report)) (d : Hosts Tri) : Prop :=
  (∀ a ∈ d.seen, K a) ∧ d.committees = [(0, y)] ∧ d.disk = disk
theorem gate_roster {data} (r : Rch tab d z) (k : K (encode [label "cohort", data])) (e : d.seen = [] ∧ d.committees = [] ∧ d.disk = [])
    (m : L.Makes (.committee 0 data) z (some []) z') : ∃ d', Rch tab d' z' ∧ Kept' K (hashOf h "cohort" [data]) [] d' ∧ d'.traces = d.traces := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.committee 0 data)) (d := d) (z := z) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some [] ∧ z₁ = z' ∧ Kept' K (hashOf h "cohort" [data]) [] d' ∧ d'.traces = d.traces) fun u => by
      simp only [WithoutKeyFile.Approvals.act, wq_bind, wq_pass, wq_hashed, wq_modify, wq_pure, id] at u
      exact u _ _ (mv_of L m) ⟨rfl, rfl, ⟨by simpa [Hosts.noted, e.1] using k, by simp [Hosts.noted, e.2.1], e.2.2⟩, rfl⟩
  exact ⟨d', r.step sd (.inr (.committee 0 data)) t, v⟩
theorem gate_key {data b} (e : y = hashOf h "cohort" [data]) (k : K (encode [label "cohort", data])) (r : Rch tab d z) (s : Kept' K y [] d)
    (m : L.Makes (.start j (encode (keyTask y))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K y [] d' ∧
      d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] := by
  obtain ⟨s1, s4, s5⟩ := s
  obtain ⟨_, d₁, z₁, t, rfl, rfl, t1, t2, l, t3⟩ := can (o := o) (h := h) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.key j data).answer kit)
    (Φ := fun a d₁ z₁ => a = some () ∧ z₁ = z ∧ Kept' K y [] d₁ ∧ d₁.traces = d.traces ∧ ∃ l, d₁.grants = ⟨j, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: l) fun v => by
      simp only [OperatorCall.answer, wq_bind, wq_hashed, wq_get, wq_need, wq_modify] at v
      exact v.1 (by simp [Hosts.read, Hosts.noted, s5]) ⟨trivial, trivial, ⟨fun a m => (List.mem_cons.1 m).elim (· ▸ k) (s1 a), s4, s5⟩, rfl, _, by rw [e]⟩
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.start j (encode (keyTask y)))) (d := d₁) (z := z₁) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K y [] d' ∧ d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩]) fun v => by
      simp only [WithoutKeyFile.Approvals.act, starting, wq_bind, wq_get, dc] at v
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
    (m : L.Makes (.start j (encode (batchTask y r₀.name (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t)))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩] := by
  obtain ⟨s1, s4, s5⟩ := s
  have dc : decodeParts (encode (batchTask y r₀.name (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t))) = some _ := decode_short (by simp [batchTask]) (by
    simp only [batchTask, List.forall_mem_cons, l.1, l.2, MoulinMajority.Approvals.keyOf, hashOf_length]; decide)
  have rd : d.read kit j y = some (j, r₀) := e ▸ read_at (s5 ▸ a) (s5 ▸ a')
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.start j (encode (batchTask y r₀.name (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t))))) (d := d) (z := z)
    (o := o) (h := h) (M := Mv L) (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩]) fun v => by
      simp only [WithoutKeyFile.Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [batchTask, show kit.host j = j from rfl, rd] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, not_true_eq_false, false_and, decide_false, if_true, Bool.false_eq_true, Option.filter_some,
        decide_true, Option.map_some, wq_bind, wq_need, wq_keyHash, wq_pass, wq_modify, wq_pure, id] at v
      exact (v.1 (.inl trivial)).1 ⟨e, trivial, rfl⟩ _ _ (mv_of L m) ⟨rfl, rfl, ⟨fun a m => by
        simp only [Hosts.noted, List.cons_append, List.nil_append, List.mem_cons] at m
        rcases m with rfl | rfl | m; exacts [k.1, k.2, s1 a m], s4, s5⟩, rfl⟩
  exact ⟨d', r.step sd (.inr (.start ..)) t', v⟩
theorem gate_reply {c τ a b} (r : Rch tab d z) (e : d.traces[c]? = some τ) (lv : τ.live) (free : τ.writes → d.read kit (kit.host τ.party) τ.new = none)
    (m : L.Makes (.reply c a b) z (some y) z') :
    Rch tab (replied o h d c τ a b (τ.writes ∧ ∃ x ∈ some y, 1 < x.length)) z' := by
  obtain ⟨_, d', _, t, rfl, rfl, rfl⟩ := can (p := WithoutKeyFile.Approvals.act kit (.reply c a b)) (d := d) (z := z) (o := o) (h := h) (M := Mv L) (Φ := fun x d' z₁ => x = some y ∧
    d' = replied o h d c τ a b (τ.writes ∧ ∃ x ∈ some y, 1 < x.length) ∧ z₁ = z')
    fun v => (respond_iff e lv free).1 v _ _ (mv_of L m) ⟨rfl, rfl, rfl⟩
  exact r.step sd (.inr (.reply c a b)) t
omit sd in
theorem start_all {t : Task Tri} {parts} {Q : Hosts Tri → Prop} {τ : Sit → Trace Tri} {w : Wires Tri} {m : Below} {z : World Tri} {s : State Tri}
    (gate : ∀ j d x b x', Rch tab d x → Q d → L.Makes (.start j (encode parts)) x (some b) x' → ∃ d', Rch tab d' x' ∧ Q d' ∧ d'.traces = d.traces ++ [τ j])
    (r : Rch tab d (w, m)) (c : L.core m = (z, s)) (q : Q d) (nm : ∀ j, Names o h w j parts t) (room : t.attempts = 0 → 6 ≤ L.room m) (lz : z.runs.length ≤ 3)
    (ok : t.Ok) (all : t.parties = univ) (sh : ∀ j, (s.share t j).isSome) (cap : ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) (cap' : t.cap.2 = 1) :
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
        rw [z0 (OnBytes.leads_zero all ld), List.append_nil, cap', List.countP_eq_zero.2 fun a m => by simp [cap a m]]; norm_num⟩
    obtain ⟨b, l, m', mv, e, kp, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, -, l12, l13, -⟩ := walks.2.1 _ o h L.toLow { w with links := w.links ++ A }
      m j parts t {} _ (nm j) (fun t0 => by have := room t0; omega) (c ▸ does_start st)
    obtain ⟨d', r', q', t'⟩ := gate j d _ b _ r q mv
    have c' : (L.core m).1.runs.length = z.runs.length + j := by simp [c, lZ]
    have c0 (t0 : t.attempts = 0) : t.candidates = 0 := by
      rcases t with ρ | ⟨S, key, ⟨K, kk, ww⟩⟩ | ⟨S, key, ρ⟩
      · rfl
      · exact absurd ok.2.2.2.1 (by simp only [Task.attempts] at t0; omega)
      · rfl
    refine ⟨d', l, m', by simpa only [List.append_assoc] using r', by simpa only [World.begun, List.append_assoc, begun] using e, q', t',
      ⟨l1, l2, l3, c' ▸ l4, c' ▸ l5, l6, l7, l8, l9, l10, l11, fun t0 => ⟨List.length_eq_zero_iff.1 (by simp [l13, c0 t0]), l12 t0⟩⟩, fun t0 => ?_⟩
    have := kp.1; have := room t0; rw [if_pos t0] at *; omega
  obtain ⟨d₀, l₀, m₀, r₀, c₀, q₀, t₀, f₀, n₀⟩ := one ⟨0, by decide⟩ d [] [] m rfl (fun _ => rfl) (by simpa using r) (by simpa using c) q room
  obtain ⟨d₁, l₁, m₁, r₁, c₁, q₁, t₁, f₁, n₁⟩ := one ⟨1, by decide⟩ d₀ _ _ m₀ rfl (by simp) r₀ c₀ q₀ n₀
  obtain ⟨d₂, l₂, m₂, r₂, c₂, q₂, t₂, f₂, -⟩ := one ⟨2, by decide⟩ d₁ _ _ m₁ rfl (by simp) r₁ c₁ q₁ n₁
  refine ⟨d₂, fun j => [l₀, l₁, l₂].getD j l₀, m₂, r₂, c₂, q₂, by rw [t₂, t₁, t₀]; simp only [List.append_assoc]; rfl, fun j => ?_⟩
  rcases j with ⟨_ | _ | _ | j, hj⟩; exacts [f₀, f₁, f₂, absurd hj (by show ¬ _ < 3; omega)]
end

variable (rid : Dig)
structure Tr (c : ℕ) (parts : List Bytes) (mk : Bool) (r₀ : Report) (j : Sit) (n : ℕ) (τ : Trace Tri) : Prop where
  (live : τ.live) (seat : τ.party = j) (parts : τ.parts = parts) (n' : τ.n = n) (dg : n ≠ 0 → τ.digest = dgm rid (c + n)) (makes : τ.makes = mk)
  (joins : τ.joins = mk) (new : τ.new = r₀.committee) (name : τ.r.name = if mk then [] else r₀.name) (rho : mk → 25 ≤ n → τ.r.rho = r₀.rho)
variable {rid}
theorem Tr.next {c parts mk r₀ j n τ a b} (T : Tr rid c parts mk r₀ j n τ)
    (first : n = 0 → hashOf (table rid) "rid" (parts ++ pieces (.replicate (a.length / 64) 64) a) = dgm rid c)
    (rho : mk → n = 24 → rhoOf (fun l => (τ.fitted a b 0 l).1) = r₀.rho) :
    Tr rid c parts mk r₀ j (n + 1) (τ.after (table rid) a b) ∧ ∀ x ∈ τ.hashes (table rid) a, x = viewIn rid (c + n) a ∨
      n = 0 ∧ x = encode (label "rid" :: (parts ++ pieces (.replicate (a.length / 64) 64) a)) := by
  have D : (if τ.n = 0 then hashOf (table rid) "rid" (τ.parts ++ pieces (.replicate (a.length / 64) 64) a) else τ.digest) = dgm rid (c + n) := by
    rw [T.n', T.parts]; split_ifs with u
    exacts [u ▸ first u, T.dg u]
  refine ⟨⟨T.live, T.seat, T.parts, congrArg (· + 1) T.n', fun _ => (congrArg (hashOf _ "view" [·, a]) D).trans (view_dgm ..), T.makes, T.joins, T.new,
    by rw [← T.name]; simp only [Trace.after]; split_ifs <;> rfl, fun u v => ?_⟩, fun x m => ?_⟩
  · simp only [Trace.after, T.makes, u, T.n', true_and]
    split_ifs with e e'
    exacts [rho u e, T.rho u (by omega), T.rho u (by omega)]
  · simp only [Trace.hashes] at m
    split_ifs at m D with u <;> simp only [List.mem_cons, List.not_mem_nil, or_false, D, T.parts] at m
    · rw [T.parts] at D; rw [D] at m; exact m.imp id fun e => ⟨T.n' ▸ u, e⟩
    · exact .inl m
theorem fitted_key {τ : Trace Tri} {j n} {B : Sit → Message Tri} {ν ct} (s : τ.party = j) (e : τ.n = n + 2) (hν : ∀ i, (ν i).length = 64) :
    τ.fitted (commonOf (.keygen 0) (at' (.keygen 0) (n + 2)) B ν) (privateOf (.keygen 0) (at' (.keygen 0) (n + 2)) B ct j) =
      coeffs (.keygen 0) (listOf (.keygen 0) (at' (.keygen 0) (n + 2)) B) := by
  have S := shape (t := .keygen 0) (.inl rfl)
  let l : Link Tri := { party := j, task := .keygen 0, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n + 2 }
  have c := cut_eq (l := l) (t := .keygen 0) (F := at' (.keygen 0) (n + 2)) (b := B) (ν := ν) (ct := ct) rfl rfl hν
    fun _ _ _ m _ => ((S.late _ _ m).2 _ _ rfl).elim
  have r := heard_eq (l := l) (w := { pk := fun _ => [] }) (t := .keygen 0) (F := at' (.keygen 0) (n + 2)) (b := B) (ν := ν) (ct := ct) (i := j)
    (first := none) rfl rfl ⟨by simp [l], fun m => (S.late _ _ m).1 rfl⟩ rfl
  rw [fitted_eq (l := l) (ρ := 0) rfl s (home_zero j) e rfl c, r]; rfl
variable {S : Sc} (L : Low2 Below S.g (table rid)) (tab : Wit.Tab kit) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes) (f cl : Sit → ℕ)
  (c : ℕ) (mk : Bool) (r₀ : Report) (K : Bytes → Prop) (pk : Sit → Bytes) (len : ℕ)
structure Gt (n : ℕ) (D : Finset Sit) (d : Hosts Tri) (w : Wires Tri) : Prop where
  (seen : ∀ x ∈ d.seen, K x) (traces : ∀ j, ∃ τ ∈ d.traces[cl j]?, Tr rid c parts mk r₀ j (lvl n D j) τ) (rosters : d.committees = [(0, r₀.committee)])
  disk : ∀ e ∈ d.disk, e.2 = r₀ ∧ (mk → 27 ≤ lvl n D e.1)
  full : ∀ j, (mk → 27 ≤ lvl n D j) → (j, r₀) ∈ d.disk ∧ ∃ x ∈ w.stored, x.1 = j
  recs : ∀ x ∈ w.stored, x.2.1 = r₀.name ∧ x.2.2.1 = S.key
  wire : w.pk = pk ∧ w.committees = [(0, rosterOf pk, r₀.committee)] ∧ w.links.length = len ∧ d.traces.length = len
def Here (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Mid ν ct parts f cl L n D w m ∧
  Gt (rid := rid) (S := S) parts cl c mk r₀ K pk len n D d w ∧ (¬ mk → ∀ j, (j, S.key) ∈ (L.core m).2.reports)
structure Passes : Prop where
  (sd : OnBytes.Sound tab L.toLow) (fit : Fit ν parts f cl L) (rid' : ridOf ν (table rid) parts = dgm rid c)
  (sto : ∀ n, passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) ↔ mk ∧ n = 26) (old : r₀.origin = [])
  key : mk → S.t = .keygen 0 ∧ S.N = 5 ∧ c = 0 ∧ r₀.name = dgm rid 27 ∧ r₀.rho = rhoIn S.t (listOf S.t (at' S.t 24) (S.B 24)) ∧
    r₀.t = Moulin.Proof.reduced fun x => (coeffs S.t (listOf S.t (at' S.t 26) (S.B 26)) (x % 2) (x / 2)).1
  known : K (encode (label "rid" :: (parts ++ (univ.sort (· ≤ ·)).map ν))) ∧ K (keyIn S.g (table rid) r₀) ∧ K (imageIn S.g r₀) ∧
    ∀ n < passAt S.t + S.N, K (viewIn rid (c + n) (commonOf S.t (at' S.t n) (S.B n) ν))
variable {L tab ν ct parts f cl c mk r₀ K pk len}
theorem here_step (P : Passes L tab ν parts f cl c mk r₀ K) {n D j} (u : n < passAt S.t + S.N) (hj : j ∉ D)
    (H : Here L tab ν ct parts f cl c mk r₀ K pk len n D) : Here L tab ν ct parts f cl c mk r₀ K pk len n (insert j D) := by
  obtain ⟨d, w, m, r, md, g, rp⟩ := H
  have F := P.fit
  obtain ⟨y, w', m', l', mv, md', -, e1, e2, e3, rp', e4, wt, rd⟩ := md.step F u hj
  obtain ⟨τ, hτ, T⟩ := g.traces j
  rw [lvl_out hj] at T
  have sto : τ.writes ↔ mk ∧ n = 26 := by cases mk <;> simp [Trace.writes, T.makes, T.joins, T.n']
  have free : τ.writes → d.read kit (kit.host τ.party) τ.new = none := fun s => List.find?_eq_none.2 fun e me v => by
    have := (g.disk e me).2 (sto.1 s).1
    rw [show e.1 = j from (of_decide_eq_true v).1.trans T.seat, lvl_out hj] at this; have := (sto.1 s).2; omega
  have r' := gate_reply P.sd r hτ T.live free mv
  have lt := (List.getElem?_eq_some_iff.1 hτ).1
  have fit (i) (v : mk) (e : n = i + 2) : τ.fitted (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) =
      coeffs S.t (listOf S.t (at' S.t n) (S.B n)) := by rw [(P.key v).1, e]; exact fitted_key T.seat (T.n'.trans e) F.nonce
  obtain ⟨T', ins⟩ := T.next (a := commonOf S.t (at' S.t n) (S.B n) ν) (b := privateOf S.t (at' S.t n) (S.B n) ct j)
    (fun n0 => by subst n0; rw [first_common F.task F.nonce]; exact P.rid') fun v e => by rw [fit 22 v e, (P.key v).2.2.2.2.1, e]; rfl
  have ins : ∀ x ∈ τ.hashes (table rid) (commonOf S.t (at' S.t n) (S.B n) ν) ++ d.seen, K x := fun x m => (List.mem_append.1 m).elim (fun m => by
    rcases ins x m with rfl | ⟨rfl, rfl⟩
    exacts [P.known.2.2.2 n u, by rw [first_common F.task F.nonce]; exact P.known.1]) (g.seen x)
  have nT : mk → n = 26 → (τ.after (table rid) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j)).r.t = r₀.t := fun v e => by
    simp only [Trace.after, T.makes, v, T.n', true_and, fit 24 v e]
    rw [if_neg (by omega), if_pos e, (P.key v).2.2.2.2.2, e, T.seat, home_zero]; rfl
  generalize hτ' : τ.after (table rid) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) = τ' at T' nT
  have tr (i) : ∃ x ∈ (d.traces.set (cl j) τ')[cl i]?, Tr rid c parts mk r₀ i (lvl n (insert j D) i) x := by
    by_cases e : i = j
    · subst e; exact ⟨_, List.getElem?_set_self lt, lvl_self i ▸ T'⟩
    · rw [List.getElem?_set_ne (F.apart.ne (Ne.symm e)), lvl_other e]; exact g.traces i
  have wire : w'.pk = pk ∧ w'.committees = [(0, rosterOf pk, r₀.committee)] ∧ w'.links.length = len :=
    ⟨e1.trans g.wire.1, e2.trans g.wire.2.1, by rw [e3, List.length_set, g.wire.2.2.1]⟩
  have old {i} (e : mk → 27 ≤ lvl n D i) : mk → 27 ≤ lvl n (insert j D) i := fun a => by
    have := e a; by_cases e' : i = j
    · subst e'; rw [lvl_out hj] at this; rw [lvl_self]; omega
    · rwa [lvl_other e']
  refine ⟨_, w', m', r', md', ?_, fun v i => rp' (rp v i)⟩
  by_cases s : mk ∧ n = 26
  · obtain ⟨ht, hN, c0, nm, -⟩ := P.key s.1
    rw [if_pos ((P.sto n).2 s)] at e4
    have ny : 1 < y.length := by
      have pa : passAt S.t = 23 := by rw [ht]; rfl
      have := (rd (by omega)).1 "stored" S.t.partyList S.t.partyList [] [] (by
        rw [Link.fields, if_pos wt.2.2.2.2.1, wt.2.2.2.1, wt.2.1, s.2, ht]; rfl) (Script.Kind.olds F.task _)
      rw [List.length_erase_of_mem (Script.Kind.olds F.task _), Task.partyList, Script.Kind.old F.task, length_sort, card_fin] at this
      exact lt_of_lt_of_le (by decide) this
    rw [replied, if_pos (by simp [sto, s, ny])]
    simp only [hτ']
    have er : (⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩ : Report) = r₀ := by
      rw [T'.rho s.1 (by omega), nT s.1 s.2, T'.dg (by omega), T.new, s.2, c0, ← nm, T'.name, if_pos s.1, ← P.old]
    rw [er, T.seat]
    have lj : 27 ≤ lvl n (insert j D) j := by rw [lvl_self, s.2]
    have nd : dgOf S.t ν S.B (table rid) parts (n + 1) = r₀.name := by
      rw [dg_mark (c := 0) (by rw [P.rid', c0]; rfl), nm, s.2, zero_add]; rfl
    refine ⟨fun x m => ?_, tr, g.rosters, fun e m => ?_, fun i a => ?_, fun x m => ?_, wire.1, wire.2.1, wire.2.2, by simp [Hosts.noted, g.wire.2.2.2]⟩
    · simp only [Hosts.noted, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · simpa only [keyIn, T'.rho s.1 (by omega), nT s.1 s.2] using P.known.2.1
      · simpa only [imageIn, T'.rho s.1 (by omega), nT s.1 s.2] using P.known.2.2.1
      · exact ins x m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, fun _ => lj⟩, ⟨(g.disk e m).1, old (g.disk e m).2⟩]
    · by_cases e' : i = j
      · subst e'; exact ⟨List.mem_cons_self, (i, _, _, _), by rw [e4]; exact List.mem_cons_self, rfl⟩
      · obtain ⟨b, x, c, c'⟩ := g.full i fun b => lvl_other e' ▸ a b
        exact ⟨List.mem_cons_of_mem _ b, x, e4 ▸ List.mem_cons_of_mem _ c, c'⟩
    · rw [e4] at m; rcases List.mem_cons.1 m with rfl | m
      exacts [⟨nd, rfl⟩, g.recs x m]
  · rw [if_neg (mt (P.sto n).1 s), List.nil_append] at e4
    rw [replied, if_neg (by simp [sto, s])]
    simp only [hτ']
    refine ⟨ins, tr, g.rosters, fun e m => ⟨(g.disk e m).1, old (g.disk e m).2⟩, fun i a => e4 ▸ g.full i fun b => ?_, e4 ▸ g.recs,
      wire.1, wire.2.1, wire.2.2, by simp [g.wire.2.2.2]⟩
    have := a b; by_cases e' : i = j
    · subst e'; rw [lvl_self] at this; rw [lvl_out hj]; by_contra v; exact s ⟨b, by omega⟩
    · rwa [lvl_other e'] at this
theorem here_all (P : Passes L tab ν parts f cl c mk r₀ K) (H : Here L tab ν ct parts f cl c mk r₀ K pk len 0 ∅) :
    Here L tab ν ct parts f cl c mk r₀ K pk len (passAt S.t + S.N) ∅ :=
  all_rounds (fun _ u _ _ hj => here_step P u hj) (fun n _ ⟨d, w, z, r, m, g, rp⟩ => ⟨d, w, z, r, m.next, ⟨g.seen, fun j => lvl_next n j ▸ g.traces j, g.rosters,
    fun e a => lvl_next n e.1 ▸ g.disk e a, fun j => lvl_next n j ▸ g.full j, g.recs, g.wire⟩, rp⟩) H _ le_rfl

def Ready : Prop := ∃ (rid : Dig) (tab : Wit.Tab kit) (S : Sc) (_ : S.g = fineTable) (L : Low2 Below S.g (table rid)) (T₁ T₂ : Table Tri) (rid₂ wd : _)
    (κ : PrepResult Tri) (p : Sit → ReadyBatch) (x : ℕ → Moulin.Fp) (r₀ : Report) (f₁ f₂ f₃ : ℕ → Bytes) (ν : Sit → Bytes) (parts : List Bytes) (f cl : Sit → ℕ) (pk : Sit → Bytes),
  Mach2 S.g T₁ T₂ rid rid₂ wd tab (table rid) L ∧ S.t = tb S.key ∧ S.N = 2 ∧ S.key.committee = 0 ∧ S.key.t = 0 ∧ S.κ = (fun _ => κ) ∧ S.fin = (fun j => some (p j)) ∧
  S.sto = none ∧ S.before.length = 1 ∧ (S.r 3).word = 0 ∧ (∃ c : ℕ → Vals, c 0 = 0 ∧ ∀ j, S.own j .key = curve 1 c (Tri.point j) ∧ S.v j = curve 1 c (Tri.point j)) ∧
  κ.revealed 0 = some x ∧ (∀ g < 2816, x g = 0) ∧ Witness.More.Lined S.own ∧ S.Quiet ∧ (∀ j k, (S.own j (.nonce 0) k).2 = 0) ∧
  (∀ j, (p j).key = S.key ∧ (p j).A = 0 ∧ (p j).image 0 ≠ none ∧ ∀ i, (p j).maskedKey = (p i).maskedKey) ∧ r₀.origin = [] ∧ r₀.Reads ∧ r₀.rho = S.key.rho ∧ r₀.t = S.key.t ∧
  Tag rid 200 204 f₃ (keyIn S.g (table rid) r₀) ∧ Tag rid 200 204 f₃ (imageIn S.g r₀) ∧ Tag rid 200 204 f₃ (holdsIn r₀) ∧
  Here L tab ν (fun _ _ => []) parts f cl 100 false r₀ (fun y => (Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) pk 6 19 ∅
theorem ready : Ready := by
  obtain ⟨S₁, rid, g₁, t₁, N₁, s₁, F₁, own₁, wide, home, T0, ⟨Ky, Ky0, hKy⟩, rep⟩ := key_full
  obtain ⟨S₂, κ, p, x, g₂, t₂, N₂, s₂, k₂, v₂, wd₂, κ₂, fin₂, F₂, own₂, hx, hx0, lined, quiet, nx0, hp⟩ := batch_run S₁.key S₁.v home hKy
  obtain ⟨S', eS⟩ : ∃ S' : Sc, S₂ = { S' with g := S₁.g } := ⟨S₂, set_g (g₂.trans g₁.symm)⟩
  obtain ⟨p₁, ok₁⟩ := F₁.ok
  obtain ⟨p₂, ok₂⟩ := F₂.ok
  subst eS
  set S₂ : Sc := { S' with g := S₁.g }
  let h := table rid
  obtain ⟨tab, L, M⟩ := Mach.machine2 S₁.g S₁.T S₂.T rid (Ideal.mark rid 100) S₁.wd h F₁.early.1 F₂.early.1 (g₁ ▸ wide) (by
    simp [Ideal.mark, List.ofFn_succ])
  obtain ⟨pk, m₀, first, ky, c₀, room⟩ := M.first
  let data := rosterOf pk; let y := hashOf h "cohort" [data]
  let r₀ : Report := ⟨y, dgm rid 27, S₁.key.rho, S₁.key.t, []⟩
  let f₃ (i : ℕ) : Bytes := if i = 200 then encode [label "cohort", data] else if i = 201 then imageIn S₁.g r₀ else if i = 202 then keyIn S₁.g h r₀ else holdsIn r₀
  have k1 : Tag rid 200 204 f₃ (encode [label "cohort", data]) := ⟨200, by omega, by omega, rfl, code_roster _⟩
  have k2 : Tag rid 200 204 f₃ (keyIn S₁.g h r₀) := ⟨202, by omega, by omega, rfl, code_key _⟩
  have k3 : Tag rid 200 204 f₃ (imageIn S₁.g r₀) := ⟨201, by omega, by omega, rfl, code_image _⟩
  have k4 : Tag rid 200 204 f₃ (holdsIn r₀) := ⟨203, by omega, by omega, rfl, code_holds _⟩
  obtain ⟨m₁, mv, c₁, kp₁⟩ := walks.1 _ S₁.g h L.toLow { pk := pk } m₀ ky rfl rfl
  obtain ⟨d₁, r₁, q₁, tr₁⟩ := gate_roster M.sound (K := Tag rid 200 204 f₃) (d := { pk := pk }) (z := ({ pk := pk }, m₀)) (.first first) k1 ⟨rfl, rfl, rfl⟩ mv
  let w₁ : Wires Tri := { pk := pk, committees := [(0, data, y)] }
  obtain ⟨d₂, l, m₂, r₂, c₂, q₂, tr₂, fr⟩ := start_all (L := L) (t := S₁.t) (parts := keyTask y) (z := ⟨[], [], [], []⟩) (s := GameState.init.2) (w := w₁)
    (Q := Kept' (Tag rid 200 204 f₃) y []) (fun j d x b x' r q m => gate_key M.sound (data := data) rfl k1 r q m) r₁ (c₁.trans c₀) q₁
    (fun _ => ⟨ky, rfl, .inl ⟨rfl, t₁⟩⟩) (fun _ => room.trans kp₁.1) (by simp) F₁.kind.ok F₁.kind.old (fun _ => by rw [t₁]; rfl) (by simp) (by rw [t₁]; rfl)
  let ν (j : Sit) := (l j).nonce
  have ρ₁ : ridOf ν h (keyTask y) = List.ofFn rid := (congrArg (fun c => List.ofFn (Ideal.mark rid c)) (code_key_rid _)).trans (by rw [mark_zero])
  let R₁ (n : ℕ) := heard S₁.t (at' S₁.t n) (S₁.B n) ν (ridOf ν h (keyTask y)) (if n = 0 then some Fin.val else none)
  let A := S₁.on p₁ R₁ [] 3
  have pa₁ : passAt S₁.t = 23 := by rw [t₁]; rfl
  have okA : A.Ok := ok₁ R₁ [] 3 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl fun j s of _ z => by
    rw [enter_make (ρ := 0) t₁, z rfl]
    have : ((⟨S₁.t, A.past (passAt S₁.t)⟩ : Transcript Tri).reply 1).sid = rid := by
      refine (congrArg (·.sid) (A.past_reply (passAt S₁.t) 0 (by omega))).trans ?_
      funext n; simp only [A, Sc.on, R₁, heard, ρ₁]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [this, ← own₁]; rfl
  let f₁ := chain rid 0 (encode (label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν))) fun n => commonOf S₁.t (at' S₁.t n) (S₁.B n) ν
  obtain ⟨kr, kT⟩ := F₁.keyed t₁ N₁ s₁
  have P₁ : Passes (S := A) L tab ν (keyTask y) Fin.val (fun j => w₁.links.length + j) 0 true r₀ fun y => Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y :=
    ⟨M.sound, ⟨okA, .inl t₁, fun j => (fr j).2.2.2.2.2.2.2.2.2.2.1, fun i j e => by simpa [Fin.ext_iff] using e, fun _ => rfl,
      fun l r p m e y z a b c d mk u => M.make l r p m e y z a (b.trans t₁) (fun _ => c (by rw [show A.t = _ from t₁]; rfl)) (d.trans ρ₁) mk (pa₁ ▸ u), M.next⟩,
      ρ₁.trans (by rw [dgm, show Fin.ofNat 256 0 = 0 from rfl, mark_zero]),
      fun n => by rw [show passAt A.t = 23 from pa₁, show A.sto = some 4 from s₁]; simp; omega, rfl, fun _ => ⟨t₁, N₁, rfl, rfl, kr, kT⟩,
      .inl ⟨0, le_rfl, by omega, (if_pos rfl).symm, code_key_rid _⟩, .inr k2, .inr k3, fun n u => .inl (tag_view (by omega) (by
        rw [show passAt A.t = 23 from pa₁, show A.N = 5 from N₁] at u; omega))⟩
  have mt₁ : Mates ν (fun j i => ((l j).sent i).1) (keyTask y) Fin.val A { w₁ with links := w₁.links ++ seats.map l } := fun i =>
    ⟨l i, by
      show List.find? _ (seats.map l) = _
      rw [Walk.find_seats _ _ _ i fun a => by by_cases e : a = i <;> simp [(fr a).1, (fr i).1, e, ν], if_pos (show i ∈ seats from List.mem_finRange i)],
      (fr i).2.2.2.2.1.trans (Nat.zero_add _), fun t0 => ⟨(fr i).2.2.1, fun j ne => ⟨rfl, ((fr i).2.2.2.2.2.2.2.2.2.2.2 t0).2 j ne.symm⟩⟩⟩
  obtain ⟨d₃, w₃, m₃, r₃, ⟨-, b₃, A₃, -, q₃⟩, g₃, -⟩ := here_all (pk := pk) (len := 3) P₁ ⟨d₂, _, m₂, r₂,
    mid_start (S := A) okA c₂ fr mt₁ rfl rfl rfl (by simp) ⟨by simp [GameState.init], fun e => by rw [show A.sto = _ from s₁] at e; cases e⟩ rfl,
    ⟨fun x m => .inr (q₂.1 x m), fun j => ⟨_, by rw [tr₂, tr₁]; exact at_seat [] _ j, ⟨rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, rfl, rfl, rfl, by simp [lvl]⟩⟩,
      q₂.2.1, by simp [q₂.2.2], fun j u => by simp [lvl] at u, by simp [w₁], rfl, rfl, by simp [w₁, seats_length], by simp [tr₂, tr₁, seats_length]⟩, by simp⟩
  have n28 : passAt A.t + A.N = 28 := by rw [show passAt A.t = 23 from pa₁, show A.N = 5 from N₁]
  rw [n28] at q₃ g₃
  have full (j) := g₃.full j fun _ => show 27 ≤ 28 by decide
  have late (j) : A.Passed (L.core m₃) j ∧ (j, S₁.key) ∈ (L.core m₃).2.reports ∧ (j, S₁.key, S₁.v j) ∈ (L.core m₃).2.stored := by
    have := (q₃ j).1
    revert this; rcases A₃ j with c | c <;> intro this
    · exact absurd this.1 (by rw [show passAt A.t = 23 from pa₁]; exact show ¬ 28 < 23 by decide)
    · obtain ⟨n, u, e⟩ := rep j
      have a : lvl 28 ∅ j - passAt A.t = 5 := by rw [show passAt A.t = 23 from pa₁]; rfl
      exact ⟨this.2.1, this.2.2.1 n (a ▸ u) e, this.2.2.2.1 4 (by omega) s₁⟩
  let parts := batchTask y r₀.name (MoulinMajority.Approvals.keyOf S₁.g h S₁.key.rho S₁.key.t)
  have nl : r₀.name.length = 64 := List.length_ofFn
  have tasks : ∀ a ∈ (L.core m₃).1.runs, a.transcript.task = .keygen 0 := fun a m => (b₃.tasks a m).elim id (·.trans t₁)
  obtain ⟨d₄, l', m₄, r₄, c₄, q₄, tr₄, fr'⟩ := start_all (L := L) (t := S₂.t) (parts := parts) (z := (L.core m₃).1) (s := (L.core m₃).2) (w := w₃)
    (Q := Kept' (fun y => Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) y d₃.disk)
    (fun j d x b x' r q m => gate_batch M.sound (r₀ := r₀) rfl ⟨hashOf_length .., nl⟩ ⟨.inr k2, .inr k3⟩ r q (fun e m => (g₃.disk e m).1) (full j).1 m) r₃ rfl
    ⟨g₃.seen, g₃.rosters, rfl⟩ (fun j => ⟨g₃.wire.1 ▸ ky, g₃.wire.1 ▸ g₃.wire.2.1, .inr (by
      obtain ⟨x, m, e⟩ := (full j).2
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Sit × Bytes × KeyInfo × (Sit → ℕ) => decide (x.1 = j))).2 ⟨x, m, decide_eq_true e⟩)
      have hx' := List.find?_some hx
      obtain ⟨a, b⟩ := g₃.recs x (List.mem_of_find?_eq_some hx)
      exact ⟨r₀.name, S₁.key, x.2.2.2, nl, home, by rw [hx, ← of_decide_eq_true hx', ← a, ← show _ = S₁.key from b], g₃.recs, by rw [g₃.wire.1], t₂⟩)⟩)
    (fun e => by rw [t₂] at e; cases e) b₃.len.le F₂.kind.ok F₂.kind.old (fun j => by rw [t₂, share_of (key := S₁.key) b₃.recs.1 (late j).2.2]; rfl)
    (fun a m => by rw [tasks a m, t₂]; simp [Task.cap, tb]) (by rw [t₂]; rfl)
  let ν' (j : Sit) := (l' j).nonce
  have mate (i : Sit) : ∃ x, (w₃.links ++ seats.map l').find? (fun x => decide (x.party = i ∧ ν' i = x.nonce)) = some x :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l' i, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)), decide_eq_true ⟨(fr' i).1, rfl⟩⟩)
  choose mt hm using mate
  have ρ₂ : ridOf ν' h parts = dgm rid 100 := congrArg (fun c => List.ofFn (Ideal.mark rid c)) (code_batch_rid _)
  let R₂ (n : ℕ) := heard S₂.t (at' S₂.t n) (S₂.B n) ν' (ridOf ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  let B := S₂.on p₂ R₂ [(A.I, 0)] 6
  have pa₂ : passAt S₂.t = 17 := by rw [t₂]; rfl
  have recs₂ {s : State Tri} (a : ∀ y ∈ s.stored, y.2.1 = S₁.key ∧ y.2.2 = S₁.v y.1) (b : ∀ j, (j, S₁.key, S₁.v j) ∈ s.stored) : B.Recs s :=
    ⟨show ∀ y ∈ s.stored, y.2.1 = S₂.key ∧ y.2.2 = S₂.v y.1 from k₂ ▸ v₂ ▸ a, fun _ => show ∀ j, (j, S₂.key, S₂.v j) ∈ s.stored from k₂ ▸ v₂ ▸ b⟩
  have okB : B.Ok := ok₂ R₂ [(A.I, 0)] 6 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.lookup_eq_none_iff.2 fun x m => by
      obtain rfl := List.mem_singleton.1 m
      simpa using fun e : B.I = A.I => by have : S₂.t = S₁.t := congrArg (·.1) e; rw [t₁, t₂] at this; cases this) fun j s of rc _ => by
    rw [enter_batch t₂]
    have : ((⟨S₂.t, B.past (passAt S₂.t)⟩ : Transcript Tri).reply 4).word = 0 :=
      congrArg (·.word) (B.past_reply (passAt S₂.t) 3 (by omega))
    have sh : s.share (tb S₁.key) j = some (S₁.v j) := share_of (v := S₁.v) (k₂ ▸ v₂ ▸ rc.1) (k₂ ▸ v₂ ▸ rc.2 s₂ j)
    rw [this, sh, Option.getD_some, ← own₂, κ₂]; rfl
  let f₂ := chain rid 100 (encode (label "rid" :: (parts ++ (univ.sort (· ≤ ·)).map ν'))) fun n => commonOf S₂.t (at' S₂.t n) (S₂.B n) ν'
  have n19 : passAt B.t + B.N = 19 := by rw [show passAt B.t = 17 from pa₂, show B.N = 2 from N₂]
  have P₂ : Passes (S := B) L tab ν' parts (fun i => (mt i).first) (fun j => w₃.links.length + j) 100 false r₀
      fun y => (Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y :=
    ⟨M.sound, ⟨okB, .inr ⟨_, home, t₂⟩, fun j => (fr' j).2.2.2.2.2.2.2.2.2.2.1, fun i j e => by simpa [Fin.ext_iff] using e, fun _ => rfl,
      fun l r p m e y z a b _ d mk u => M.batch l r p m e y z a ⟨_, home, b.trans t₂⟩ (d.trans ρ₂) mk (by
        rw [show B.wd = 0 from wd₂, Pi.zero_apply, ite_self] at u; exact u), M.next⟩,
      ρ₂, fun n => by rw [show B.sto = none from s₂]; simp, rfl, nofun,
      .inr ⟨100, le_rfl, by omega, (if_pos rfl).symm, code_batch_rid _⟩, .inl (.inr k2), .inl (.inr k3),
      fun n u => .inr (tag_view (by omega) (by rw [n19] at u; omega))⟩
  have H := here_all (ct := fun _ _ => []) (pk := pk) (len := 6) P₂ ⟨d₄, _, m₄, r₄,
    mid_start (S := B) okB c₄ fr' (fun i => ⟨_, hm i, rfl, fun e => by rw [show B.t = _ from t₂] at e; cases e⟩) b₃.tables (late ⟨0, by decide⟩).1.1
      (by rw [b₃.len]; rfl) tasks (recs₂ b₃.recs.1 fun j => (late j).2.2) b₃.met,
    ⟨fun x m => .inl (q₄.1 x m), fun j => ⟨_, by
        rw [tr₄, show w₃.links.length = d₃.traces.length from g₃.wire.2.2.1.trans g₃.wire.2.2.2.symm]; exact at_seat _ _ j,
        ⟨rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, rfl, rfl, rfl, nofun⟩⟩, q₄.2.1, fun e m => ⟨(g₃.disk e (q₄.2.2 ▸ m)).1, nofun⟩,
      fun j _ => ⟨q₄.2.2 ▸ (full j).1, (full j).2⟩, fun x m => (g₃.recs x m).imp_right (·.trans k₂.symm), g₃.wire.1, g₃.wire.2.1,
      by simp [g₃.wire.2.2.1, seats_length], by simp [tr₄, g₃.wire.2.2.2, seats_length]⟩, fun _ j => by
      rw [c₄, show B.key = _ from k₂]; exact (late j).2.1⟩
  rw [n19] at H
  exact ⟨rid, tab, B, g₁, L, _, _, _, _, κ, p, x, r₀, f₁, f₂, f₃, ν', parts, _, _, pk, M, t₂.trans (congrArg tb k₂.symm), N₂, k₂ ▸ home, k₂ ▸ T0, κ₂, fin₂, s₂,
    rfl, rfl, ⟨Ky, Ky0, fun j => ⟨by rw [show B.own j = _ from own₂ j, update_self, hKy], (congrFun v₂ j).trans (hKy j)⟩⟩, hx, hx0, lined, quiet, nx0,
    fun j => ⟨(hp j).1.trans k₂.symm, (hp j).2⟩, rfl, ⟨hashOf_length .., nl, .inl rfl⟩, congrArg (·.rho) k₂.symm, congrArg (·.t) k₂.symm, k2, k3, k4, H⟩
end MoulinMajority.ByteMove.Run.Sign.NoKeyFile
