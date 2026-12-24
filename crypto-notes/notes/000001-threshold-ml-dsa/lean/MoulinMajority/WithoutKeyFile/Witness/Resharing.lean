import MoulinMajority.WithoutKeyFile.Witness.Layer
import MoulinMajority.Witness.ResharingOnBytes.Approved
noncomputable section
namespace MoulinMajority.ByteMove.Hand.NoKeyFile
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.Approvals.Witness
open MoulinMajority.Approvals (hashOf Clash coeffs rhoIn hashOf_length)
open MoulinMajority.ByteMove.Hand.Walk
open MoulinMajority.ByteMove.Run.Gate (Mk)
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.OnBytes (walk_of)
open MoulinMajority.ByteMove.Run.Ideal (decode_short σ₀)
open MoulinMajority.ByteMove.Run.Sign (path_map)

section
variable {o : Oracles} {h : Bytes → Dig} (L : Low2 Below o h) (tab : Wit.Tab kit)
def Rch (d : Hosts Tri) (z : Z) : Prop := Gated kit tab (d, (z.1, z.2.1), z.2.2)
variable {L tab} (sd : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (Wit.handler kit q m))).support) {d d' : Hosts Tri} {z z' : Z} {K : Bytes → Prop} {y : Bytes} {j : Sit}
include sd
theorem Rch.step (r : Rch tab d z) (x : Call Tri) {y} (t : MoulinMajority.Approvals.Path (Mk o h (Mv L)) (WithoutKeyFile.Approvals.answer kit x d) z (y, d') z')
    (b : Bare x := by trivial) : Rch tab d' z' := by
  have mv {x z y z'} (m : Mv L x z y z') : Wit.Answers kit tab ((z.1, z.2.1), z.2.2) x y ((z'.1, z'.2.1), z'.2.2) :=
    Wit.answers_of_walk kit tab ((z.1, z.2.1), z.2.2) x y z'.1 z'.2 (walk_of sd m.1 m.2)
  refine Gated.step (z := (d, (z.1, z.2.1), z.2.2)) (z' := (d', (z'.1, z'.2.1), z'.2.2)) x b r
    (path_map (fun z : Z => (((z.1, z.2.1), z.2.2) : Wit.St kit)) (fun x z y z' m => ?_) t)
  cases x with
  | ora a => obtain ⟨rfl, rfl⟩ := m; exact mv (x := .ora a) ⟨fun _ => trivial, _, _, L.ora a _, rfl, rfl⟩
  | fn f => cases f with
    | hash a => obtain ⟨rfl, rfl⟩ := m; exact mv (x := .fn (.hash a)) ⟨fun _ => trivial, _, _, L.fn a _, rfl, rfl⟩
    | _ => exact mv m
  | _ => exact mv m
structure Kept' (K : Bytes → Prop) (ρs : List (ℕ × Bytes)) (disk : List (Sit × Report)) (d : Hosts Tri) : Prop where
  (seen : ∀ a ∈ d.seen, K a) (rosters : d.committees = ρs) (disk : d.disk = disk) (grants : d.grants = [])
variable {ρs disk}
theorem gate_roster {ρ data} (r : Rch tab d z) (k : K (encode [label "cohort", data])) (e : Kept' K ρs disk d) (m : L.Makes (.committee ρ data) z (some []) z') :
    ∃ d', Rch tab d' z' ∧ Kept' K ((ρ, hashOf h "cohort" [data]) :: ρs) disk d' ∧ d'.traces = d.traces := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.committee ρ data)) (d := d) (z := z) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some [] ∧ z₁ = z' ∧ Kept' K ((ρ, hashOf h "cohort" [data]) :: ρs) disk d' ∧ d'.traces = d.traces) fun u => by
      simp only [WithoutKeyFile.Approvals.act, wq_bind, wq_pass, wq_hashed, wq_modify, wq_pure, id] at u
      exact u _ _ (mv_of L m) ⟨rfl, rfl, ⟨fun a m => (List.mem_cons.1 m).elim (· ▸ k) (e.seen a), congrArg (_ :: ·) e.rosters, e.disk, e.grants⟩, rfl⟩
  exact ⟨d', r.step sd (.inr (.committee ρ data)) t, v⟩
theorem gate_key {data b} (e : y = hashOf h "cohort" [data]) (k : K (encode [label "cohort", data])) (r : Rch tab d z) (s : Kept' K ρs [] d)
    (hm : (Tri.committee j, y) ∈ ρs) (m : L.Makes (.start j (encode (keyTask y))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K ρs [] d' ∧
      d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] := by
  obtain ⟨_, d₁, z₁, t, rfl, rfl, t1, t4, t5, t2, t3⟩ := can (o := o) (h := h) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.key j data).answer kit)
    (Φ := fun a d₁ z₁ => a = some () ∧ z₁ = z ∧ (∀ a ∈ d₁.seen, K a) ∧ d₁.committees = ρs ∧ d₁.disk = [] ∧ d₁.traces = d.traces ∧
      d₁.grants = [⟨j, true, ⟨[], [], 0, 0, []⟩, y, True⟩]) fun v => by
      simp only [OperatorCall.answer, wq_bind, wq_hashed, wq_get, wq_need, wq_modify] at v
      exact v.1 (by simp [Hosts.read, Hosts.noted, s.disk]) ⟨trivial, trivial, fun a m => (List.mem_cons.1 m).elim (· ▸ k) (s.seen a), s.rosters, s.disk, rfl,
        by simp [Hosts.noted, s.grants, e]⟩
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.start j (encode (keyTask y)))) (d := d₁) (z := z₁) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K ρs [] d' ∧ d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩]) fun v => by
      simp only [WithoutKeyFile.Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [keyTask, t4, t3, kit, id] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, hm, and_self, decide_true, List.find?_cons_of_pos, if_true,
        Option.map_some, not_true_eq_false, wq_bind, wq_need, wq_pass, wq_modify, wq_pure, id] at v
      exact v.1 (.inr ⟨_, rfl, trivial⟩) _ _ (mv_of L m) ⟨rfl, rfl, ⟨t1, t4, t5, by simp [t3]⟩, by rw [t2]⟩
  exact ⟨d', (r.step sd (.inl (.key j data)) t).step sd (.inr (.start ..)) t', v⟩
theorem gate_hand {r₀ : Report} {old new y' b σ} (e : r₀.committee = hashOf h "cohort" [old]) (e' : y' = hashOf h "cohort" [new]) (ne : r₀.committee ≠ y')
    (ti : titleOf old = titleOf new) (la : labelOf old ≠ labelOf new) (ce : Takes' o h (r₀, σ))
    (k : K (encode [label "cohort", old]) ∧ K (encode [label "cohort", new]) ∧ K (keyIn o h r₀) ∧ K (imageIn o r₀) ∧ K (holdsIn r₀))
    (r : Rch tab d z) (s : Kept' K ρs disk d) (a : ∀ e ∈ disk, e.2 = r₀) {jn : Bool} (hj : decide ((Tri.committee j, y') ∈ ρs) = jn) (a' : ¬ jn → (j, r₀) ∈ disk)
    (m : L.Makes (.start j (encode (handTask r₀.committee r₀.name y' (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t)))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K ρs disk d' ∧
      d'.traces = d.traces ++ [⟨j, handTask r₀.committee r₀.name y' (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t), r₀, y', false, jn, 0, [], true⟩] ∧
      ∃ p, d'.spent = (j, ⟨j, jn, r₀, y', p⟩) :: d.spent := by
  have rd (d : Hosts Tri) (u : d.disk = disk) (v : ¬ jn) : d.read kit j r₀.committee = some (j, r₀) := by
    rcases c : d.read kit j r₀.committee with _ | x
    · exact (read_none c _ (u ▸ a' v) ⟨rfl, rfl⟩).elim
    · obtain ⟨b1, b2, -⟩ := read_some c; rw [← a x (u ▸ b1), ← show x.1 = j from b2]
  have free (d : Hosts Tri) (u : d.disk = disk) : d.read kit j y' = none :=
    List.find?_eq_none.2 fun x m c => ne ((a x (u ▸ m)) ▸ (of_decide_eq_true c).2)
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  obtain ⟨_, d₁, z₁, t, rfl, rfl, t1, t4, t5, t2, t6, t3⟩ := can (o := o) (h := h) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.reshare j jn (r₀, if jn then σ else blank) old new 1).answer kit)
    (Φ := fun a d₁ z₁ => a = some () ∧ z₁ = z ∧ (∀ a ∈ d₁.seen, K a) ∧ d₁.committees = ρs ∧ d₁.disk = disk ∧ d₁.traces = d.traces ∧ d₁.spent = d.spent ∧
      d₁.grants = [⟨j, jn, r₀, y', labelOf old ≠ labelOf new⟩]) fun v => by
      simp only [OperatorCall.answer, wq_bind, wq_hashed, wq_certified, wq_need, saw_saw, ← e, ← e'] at v
      replace v := v.1 ⟨fun c => by simpa [c] using ce, trivial, ti⟩
      cases jn
      · simp only [Bool.false_eq_true, if_false, wq_bind, wq_map] at v
        rw [own_iff (e := (j, r₀)) (r := r₀) (by exact rd _ s.disk (by simp)) rfl ce.1] at v
        simp only [Option.map_some, wq_modify] at v
        exact v ⟨trivial, trivial, by simpa [Hosts.noted, k1, k2, k3, k4, k5] using s.seen, s.rosters, s.disk, rfl, rfl, by simp [Hosts.noted, s.grants]⟩
      · simp only [if_true, wq_bind, wq_get, wq_need] at v
        replace v := v.1 (free _ s.disk)
        simp only [Hosts.noted, s.grants, List.find?_nil, wq_bind, wq_pure, wq_modify] at v
        exact v ⟨trivial, trivial, by simpa [k1, k2, k5] using s.seen, s.rosters, s.disk, trivial, trivial, rfl⟩
  have dc : decodeParts (encode (handTask r₀.committee r₀.name y' (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t))) = some _ := decode_short (by simp [handTask]) (by
    simp only [handTask, List.forall_mem_cons, ce.1.1, ce.1.2.1, e', MoulinMajority.Approvals.keyOf, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.start j (encode (handTask r₀.committee r₀.name y' (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t))))) (d := d₁) (z := z₁)
    (o := o) (h := h) (M := Mv L) (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K ρs disk d' ∧
      d'.traces = d.traces ++ [⟨j, handTask r₀.committee r₀.name y' (MoulinMajority.Approvals.keyOf o h r₀.rho r₀.t), r₀, y', false, jn, 0, [], true⟩] ∧
      ∃ p, d'.spent = (j, ⟨j, jn, r₀, y', p⟩) :: d.spent) fun v => by
      have rr : (if jn = true then some r₀ else Option.map (·.2) (Option.filter (fun x => decide (x.1 = j)) (d₁.read kit j r₀.committee))) = some r₀ := by
        split_ifs with c; exacts [rfl, by rw [rd _ t5 c]; simp]
      simp only [WithoutKeyFile.Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [handTask, t4, t3, show kit.host j = j from rfl] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, true_and, List.headD_cons, if_true, hj, and_self, decide_true,
        List.find?_cons_of_pos, Option.map_some, rr, decide_false, wq_bind, wq_need, wq_keyHash, wq_pass, wq_modify, wq_pure, id] at v
      exact (v.1 (.inr ⟨_, rfl, la⟩)).1 rfl _ _ (mv_of L m) ⟨rfl, rfl, ⟨by simpa [Hosts.noted, k3, k4] using t1, t4, t5, by simp [Hosts.noted, t3]⟩,
        by rw [← t2]; rfl, _, by rw [← t6]; rfl⟩
  exact ⟨d', (r.step sd (.inl (.reshare j jn (r₀, if jn then σ else blank) old new 1)) t (by cases jn <;> simp [Bare])).step sd (.inr (.start ..)) t', v⟩
theorem gate_reply {c τ a b} (r : Rch tab d z) (e : d.traces[c]? = some τ) (lv : τ.live) (free : τ.writes → d.read kit (kit.host τ.party) τ.new = none)
    (m : L.Makes (.reply c a b) z (some y) z') :
    Rch tab (replied o h d c τ a b (τ.writes ∧ ∃ x ∈ some y, 1 < x.length)) z' := by
  obtain ⟨_, d', _, t, rfl, rfl, rfl⟩ := can (p := WithoutKeyFile.Approvals.act kit (.reply c a b)) (d := d) (z := z) (o := o) (h := h) (M := Mv L) (Φ := fun x d' z₁ => x = some y ∧
    d' = replied o h d c τ a b (τ.writes ∧ ∃ x ∈ some y, 1 < x.length) ∧ z₁ = z')
    fun v => (respond_iff e lv free).1 v _ _ (mv_of L m) ⟨rfl, rfl, rfl⟩
  exact r.step sd (.inr (.reply c a b)) t
end
variable {rid : Dig}
theorem fitted_key {τ : Trace Tri} {j n} {B : Sit → Message Tri} {ν ct} (u : j ∈ act tK) (s : τ.party = j) (e : τ.n = n + 2) (hν : ∀ i, (ν i).length = 64) :
    τ.fitted (commonOf tK (at' tK (n + 2)) B ν) (privateOf tK (at' tK (n + 2)) B ct j) = coeffs tK (listOf tK (at' tK (n + 2)) B) := by
  have S := shape (t := tK) (.inl rfl)
  let l : Link Tri := { party := j, task := tK, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n + 2 }
  have c := cut_eq (l := l) (t := tK) (F := at' tK (n + 2)) (b := B) (ν := ν) (ct := ct) rfl rfl hν fun _ _ _ m _ => ((S.late _ _ m).2 _ _ rfl).elim
  have r := heard_eq (l := l) (w := { pk := fun _ => [] }) (t := tK) (F := at' tK (n + 2)) (b := B) (ν := ν) (ct := ct) (i := j)
    (first := none) rfl rfl ⟨by simp [l], fun m => (S.late _ _ m).1 rfl⟩ rfl
  rw [fitted_eq (l := l) (ρ := 0) rfl s (mem_filter.1 (show j ∈ Tri.members 0 from act_key ▸ u)).2 e rfl c, r]; rfl
structure Seen where (c : ℕ) (parts : List Bytes) (mk' : Bool) (jn : Sit → Bool) (r₀ R : Report) (st : ℕ)
variable (rid) (E : Seen)
structure Tr (j : Sit) (n : ℕ) (τ : Trace Tri) : Prop where
  (live : τ.live) (seat : τ.party = j) (parts : τ.parts = E.parts) (n' : τ.n = n) (dg : n ≠ 0 → τ.digest = dgm rid (E.c + n)) (makes : τ.makes = E.mk')
  (joins : τ.joins = E.jn j) (new : τ.new = E.R.committee) (r : if E.mk' then τ.r.name = [] ∧ (25 ≤ n → τ.r.rho = E.R.rho) else τ.r = E.r₀)
variable {rid E}
theorem Tr.next {j n τ a b} (T : Tr rid E j n τ) (first : n = 0 → hashOf (table2 rid) "rid" (E.parts ++ pieces (.replicate (a.length / 64) 64) a) = dgm rid E.c)
    (rho : E.mk' → n = 24 → rhoOf (fun l => (τ.fitted a b 0 l).1) = E.R.rho) :
    Tr rid E j (n + 1) (τ.after (table2 rid) a b) ∧ ∀ x ∈ τ.hashes (table2 rid) a, x = viewIn rid (E.c + n) a ∨
      n = 0 ∧ x = encode (label "rid" :: (E.parts ++ pieces (.replicate (a.length / 64) 64) a)) := by
  have D : (if τ.n = 0 then hashOf (table2 rid) "rid" (τ.parts ++ pieces (.replicate (a.length / 64) 64) a) else τ.digest) = dgm rid (E.c + n) := by
    rw [T.n', T.parts]; split_ifs with u
    exacts [u ▸ first u, T.dg u]
  refine ⟨⟨T.live, T.seat, T.parts, congrArg (· + 1) T.n', fun _ => (congrArg (hashOf _ "view" [·, a]) D).trans (view_dgm ..), T.makes, T.joins, T.new, ?_⟩,
    fun x m => ?_⟩
  · have r := T.r
    split_ifs at r ⊢ with u
    · simp only [Trace.after, T.makes, u, T.n', true_and]
      split_ifs with e e'
      exacts [⟨r.1, fun _ => rho u e⟩, ⟨r.1, fun _ => r.2 (by omega)⟩, ⟨r.1, fun _ => r.2 (by omega)⟩]
    · rw [next_r (T.makes ▸ u), r]
  · simp only [Trace.hashes] at m
    split_ifs at m D with u <;> simp only [List.mem_cons, List.not_mem_nil, or_false, D, T.parts] at m
    · rw [T.parts] at D; rw [D] at m; exact m.imp id fun e => ⟨T.n' ▸ u, e⟩
    · exact .inl m
variable (rid E) (S : Sc) (cl : Sit → ℕ) (K : Bytes → Prop) (d₀ : Hosts Tri)
structure Lay (n : ℕ) (D : Finset Sit) (d : Hosts Tri) : Prop where
  (seen : ∀ x ∈ d.seen, K x) (traces : ∀ j ∈ act S.t, ∃ τ ∈ d.traces[cl j]?, Tr rid E j (S.lv n D j) τ)
  (same : d.committees = d₀.committees ∧ d.grants = d₀.grants ∧ d.spent = d₀.spent ∧ d.traces.length = d₀.traces.length ∧ d₀.disk ⊆ d.disk)
  disk : ∀ e ∈ d.disk, e ∈ d₀.disk ∨ e.2 = E.R ∧ e.1 ∈ act S.t ∧ E.st < S.lv n D e.1
  full : ∀ j ∈ act S.t, E.jn j → E.st < S.lv n D j → (j, E.R) ∈ d.disk
variable {rid E S cl K d₀}
theorem Lay.congr {n n' D D' d} (u : ∀ j ∈ act S.t, S.lv n' D' j = S.lv n D j) (g : Lay rid E S cl K d₀ n D d) : Lay rid E S cl K d₀ n' D' d :=
  ⟨g.seen, fun j m => u j m ▸ g.traces j m, g.same, fun e m => (g.disk e m).imp id fun ⟨a, b, c⟩ => ⟨a, b, u _ b ▸ c⟩, fun j m => u j m ▸ g.full j m⟩
theorem Lay.skip {n D j d} (u : j ∉ act S.t ∨ passAt S.t + S.N j ≤ n) (g : Lay rid E S cl K d₀ n D d) : Lay rid E S cl K d₀ n (insert j D) d :=
  g.congr fun x hx => u.elim (fun v => lv_other fun e : x = j => v (e ▸ hx)) (lv_rest · x)
theorem Lay.step {L : Low2 Below S.g (table2 rid)} {tab} (sd : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (Wit.handler kit q m))).support)
    {ν ct n D j d z z' y} (task : Kind S.t) (hν : ∀ i, (ν i).length = 64) (apart : Set.InjOn cl (act S.t)) (rid' : ridOf S.t ν (table2 rid) E.parts = dgm rid E.c)
    (st : E.st = if E.mk' then 26 else 5) (base : ∀ e ∈ d₀.disk, e.2.committee ≠ E.R.committee) (name : E.R.name = dgm rid (E.c + E.st + 1))
    (key : if E.mk' then S.t = tK ∧ E.R.origin = [] ∧ E.R.rho = rhoIn tK (listOf tK (at' tK 24) (S.B 24)) ∧
      E.R.t = Moulin.Proof.reduced fun x => (coeffs tK (listOf tK (at' tK 26) (S.B 26)) (x % 2) (x / 2)).1 else E.R.rho = E.r₀.rho ∧ E.R.t = E.r₀.t ∧ E.R.origin = E.r₀.name)
    (known : K (encode (label "rid" :: (E.parts ++ (S.t.partyList ++ S.t.receiverList).map ν))) ∧ K (keyIn S.g (table2 rid) E.R) ∧ K (imageIn S.g E.R) ∧
      K (viewIn rid (E.c + n) (commonOf S.t (at' S.t n) (S.B n) ν)))
    (hj' : j ∈ act S.t) (u : n < passAt S.t + S.N j) (hj : j ∉ D) (r : Rch tab d z) (g : Lay rid E S cl K d₀ n D d)
    (mv : L.Makes (move ν ct cl S n j) z (some y) z') (ny : E.jn j → n = E.st → 1 < y.length) :
    ∃ d', Rch tab d' z' ∧ Lay rid E S cl K d₀ n (insert j D) d' := by
  obtain ⟨τ, hτ, T⟩ := g.traces j hj'
  have l0 : S.lv n D j = n := by rw [Sc.lv, lvl_out hj]; omega
  have l1 : S.lv n (insert j D) j = n + 1 := by rw [Sc.lv, lvl_self]; omega
  rw [l0] at T
  have sto : τ.writes ↔ E.jn j ∧ n = E.st := by rw [Trace.writes, T.makes, T.joins, T.n', st]
  have free : τ.writes → d.read kit (kit.host τ.party) τ.new = none := fun s => List.find?_eq_none.2 fun e me v => by
    have v := of_decide_eq_true v
    rcases g.disk e me with a | a
    · exact base e a (v.2.trans T.new)
    · have := a.2.2; rw [show e.1 = j from v.1.trans T.seat, l0] at this; have := (sto.1 s).2; omega
  have r' := gate_reply sd r hτ T.live free mv
  have lt := (List.getElem?_eq_some_iff.1 hτ).1
  have fit (i) (v : E.mk') (e : n = i + 2) : τ.fitted (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) =
      coeffs tK (listOf tK (at' tK n) (S.B n)) := by
    rw [if_pos v] at key; rw [key.1, e]; exact fitted_key (key.1 ▸ hj') T.seat (T.n'.trans e) hν
  obtain ⟨T', ins⟩ := T.next (a := commonOf S.t (at' S.t n) (S.B n) ν) (b := privateOf S.t (at' S.t n) (S.B n) ct j)
    (fun n0 => by subst n0; rw [first_common task hν]; exact rid') fun v e => by rw [fit 22 v e, ((if_pos v).mp key).2.2.1, e]; rfl
  have ins : ∀ x ∈ τ.hashes (table2 rid) (commonOf S.t (at' S.t n) (S.B n) ν) ++ d.seen, K x := fun x m => (List.mem_append.1 m).elim (fun m => by
    rcases ins x m with rfl | ⟨rfl, rfl⟩
    exacts [known.2.2.2, by rw [first_common task hν]; exact known.1]) (g.seen x)
  have nT : E.mk' → n = 26 → (τ.after (table2 rid) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j)).r.t = E.R.t := fun v e => by
    simp only [Trace.after, T.makes, v, T.n', true_and, fit 24 v e]
    rw [if_neg (by omega), if_pos e, ((if_pos v).mp key).2.2.2, e, show Tri.f (Tri.committee τ.party) + 1 = 2 by simp [Setup.f, Witness.trio]]
  generalize hτ' : τ.after (table2 rid) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) = τ' at T' nT
  have tr (i) (hi : i ∈ act S.t) : ∃ x ∈ (d.traces.set (cl j) τ')[cl i]?, Tr rid E i (S.lv n (insert j D) i) x := by
    by_cases e : i = j
    · subst e; exact ⟨_, List.getElem?_set_self lt, l1 ▸ T'⟩
    · rw [List.getElem?_set_ne fun c => e (apart hj' hi c).symm, lv_other e]; exact g.traces i hi
  have old (e) (m : e ∈ d.disk) : e ∈ d₀.disk ∨ e.2 = E.R ∧ e.1 ∈ act S.t ∧ E.st < S.lv n (insert j D) e.1 := (g.disk e m).imp id fun v => ⟨v.1, v.2.1, by
    have := v.2.2; by_cases c : e.1 = j
    · rw [c] at this ⊢; omega
    · rwa [lv_other c]⟩
  refine ⟨_, r', ?_⟩
  by_cases s : E.jn j ∧ n = E.st
  · rw [replied, if_pos (by simp [sto, s, ny s.1 s.2])]
    simp only [hτ']
    have kr : τ'.r.rho = E.R.rho ∧ τ'.r.t = E.R.t ∧ τ'.r.name = E.R.origin := by
      have := T'.r
      split_ifs at this key st with v
      exacts [⟨this.2 (by omega), nT v (by omega), this.1.trans key.2.1.symm⟩, this ▸ ⟨key.1.symm, key.2.1.symm, key.2.2.symm⟩]
    have er : (⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩ : Report) = E.R := by
      rw [kr.1, kr.2.1, kr.2.2, T'.dg (by omega), T.new, s.2, ← add_assoc, ← name]
    rw [er, T.seat]
    refine ⟨fun x m => ?_, tr, ⟨g.same.1, g.same.2.1, g.same.2.2.1, by simp [Hosts.noted, g.same.2.2.2.1], fun _ m => List.mem_cons_of_mem _ (g.same.2.2.2.2 m)⟩,
      fun e m => ?_, fun i hi a b => ?_⟩
    · simp only [Hosts.noted, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · simpa only [keyIn, kr.1, kr.2.1] using known.2.1
      · simpa only [imageIn, kr.1, kr.2.1] using known.2.2.1
      · exact ins x m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [.inr ⟨rfl, hj', by rw [l1]; omega⟩, old e m]
    · by_cases e' : i = j
      · subst e'; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (g.full i hi a (lv_other e' ▸ b))
  · rw [replied, if_neg (by simp only [sto, decide_eq_true_eq]; exact fun c => s c.1)]
    simp only [hτ']
    refine ⟨ins, tr, ⟨g.same.1, g.same.2.1, g.same.2.2.1, by simp [g.same.2.2.2.1], g.same.2.2.2.2⟩, old, fun i hi a b => g.full i hi a ?_⟩
    by_cases e' : i = j
    · subst e'; rw [l1] at b; rw [l0]; by_contra v; exact s ⟨a, by omega⟩
    · rwa [lv_other e'] at b
set_option maxHeartbeats 1000000 in
theorem approved_of (machine2 : Machine2) : Reshares := by
  obtain ⟨g', T, B, rid, wd, key, v, K⟩ := keyValues
  replace K : KeyRun (Run.Ideal.flat g') T B rid wd key v := by unfold KeyRun Late' at K ⊢; rw [Run.Ideal.served_flat]; exact K
  set g := Run.Ideal.flat g'
  obtain ⟨ρ₀, T₀⟩ := key_is K
  obtain ⟨κ, A, q, p, ok₁⟩ := key_ok K
  obtain ⟨-, -, -, ⟨pl, -⟩, wide, home, -⟩ := K
  let rid₂ : Dig := Run.Ideal.mark rid 100
  let h := table2 rid
  obtain ⟨tab, L, M⟩ := machine2.2 g T rid rid₂ wd h pl wide (by simp [List.ofFn_succ, rid₂, Run.Ideal.mark])
  obtain ⟨pk, m₀, f₀, ky, c₀, r₀⟩ := M.first
  have sd := M.sound
  let y (ρ) := hashOf h "cohort" [rosterOf pk ρ]
  have ne : y 0 ≠ y 1 := fun e => by
    have := Run.Ideal.mark_inj (List.ofFn_injective e); rw [code_roster, code_roster] at this; exact absurd this (by decide)
  let r₀ : Report := ⟨y 0, dgm rid 27, key.rho, key.t, []⟩
  let r₁ : Report := ⟨y 1, dgm rid 106, key.rho, key.t, r₀.name⟩
  let f₃ (i : ℕ) : Bytes := if i = 204 then encode [label "cohort", rosterOf pk 0] else if i = 205 then encode [label "cohort", rosterOf pk 1]
    else if i = 201 then imageIn g r₀ else if i = 202 then keyIn g h r₀ else holdsIn r₀
  have k0 : Tag rid 200 210 f₃ (encode [label "cohort", rosterOf pk 0]) := ⟨204, by omega, by omega, rfl, code_roster ..⟩
  have k1 : Tag rid 200 210 f₃ (encode [label "cohort", rosterOf pk 1]) := ⟨205, by omega, by omega, rfl, code_roster ..⟩
  have k2 : Tag rid 200 210 f₃ (keyIn g h r₀) := ⟨202, by omega, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_key _)⟩
  have k3 : Tag rid 200 210 f₃ (imageIn g r₀) := ⟨201, by omega, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_image _)⟩
  have k4 : Tag rid 200 210 f₃ (holdsIn r₀) := ⟨203, by omega, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_holds _)⟩
  obtain ⟨m₁, t₁, c₁, k₁⟩ := rosters (L := L.toLow) (w := { pk := pk }) (s := m₀) (.inl rfl) ky (by simp) rfl
  obtain ⟨m₂, t₂, c₂, k₂⟩ := rosters (L := L.toLow) (w := { pk := pk, committees := [(0, rosterOf pk 0, y 0)] }) (s := m₁) (.inr rfl) ky
    (fun x m => by rw [List.mem_singleton.1 m]; exact ⟨Nat.zero_ne_one, fun e => ne (congrArg (hashOf h "cohort" [·]) e)⟩) rfl
  let w₂ : Wires Tri := { pk := pk, committees := [(1, rosterOf pk 1, y 1), (0, rosterOf pk 0, y 0)] }
  let ρs := [(1, y 1), (0, y 0)]
  obtain ⟨d₁, g₁, y₁, tr₁⟩ := gate_roster sd (K := Tag rid 200 210 f₃) (d := { pk := pk }) (z := ({ pk := pk }, m₀)) (.first f₀) k0 ⟨nofun, rfl, rfl, rfl⟩ t₁
  obtain ⟨d₂, g₂, y₂, tr₂⟩ := gate_roster sd g₁ k1 y₁ t₂
  let τ₁ (j : Sit) : Trace Tri := ⟨j, keyTask (y 0), ⟨[], [], 0, 0, []⟩, y 0, true, true, 0, [], true⟩
  have both (w : Wires Tri) (a : w.pk = pk) (b : w.committees = w₂.committees) : Walk.Both h w := by subst a; exact ⟨ky, b, ne⟩
  have on0 (j : Sit) (u : j ∈ Tri.members 0) : [st 0, st 1, st 2][j.val]? = some j := by revert j; decide
  obtain ⟨ls, m₃, ⟨d₃, g₃, y₃, tr₃⟩, c₃, k₃, n₃, fr⟩ := start_all (L := L) (t := tK) (parts := keyTask (y 0)) (s := GameState.init.2)
    (X := fun D w m => ∃ d, Rch tab d (w, m) ∧ Kept' (Tag rid 200 210 f₃) ρs [] d ∧ d.traces = D.map τ₁)
    ⟨subset_rfl, by decide, by decide, trivial⟩ (fun D j _ _ _ _ _ u ⟨d, a, b, c⟩ t => by
      obtain ⟨d', a', b', c'⟩ := gate_key sd rfl k0 a b (by rw [(mem_filter.1 (show j ∈ Tri.members 0 from act_key ▸ u)).2]; simp [ρs, y]) t
      exact ⟨d', a', b', by rw [c', c, List.map_append]; rfl⟩)
    (fun _ => rfl) rfl [st 0, st 1, st 2] [] w₂ m₂ GameState.init.1 ⟨d₂, g₂, y₂, tr₂.trans tr₁⟩
    (c₂.trans (c₁.trans c₀)) (fun _ => ⟨both _ rfl rfl, .inl ⟨rfl, rfl⟩⟩) (by rw [(cost key).1]; have := k₁.1; have := k₂.1; omega) (by decide)
    (by rw [act_key]; decide) (fun j u l => by rw [lead rfl l] at u; revert u; decide) (fun _ _ _ a m => nomatch m)
  rw [(cost key).1] at k₃
  have : Nonempty (Link Tri) := (fr 0 _ rfl).elim fun l _ => ⟨l⟩
  choose! lk hl fl using fun j (u : j ∈ act tK) => fr j j (on0 j (act_key ▸ u))
  let ν (j : Sit) : Bytes := if j ∈ act tK then (lk j).nonce else zeros 64
  have seats : ∀ x ∈ ls, x.party ∈ act tK ∧ x = lk x.party := fun x m => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
    have i3 : i < 3 := (List.getElem?_eq_some_iff.1 hi).1.trans_eq n₃
    let j : Sit := ⟨i, i3.trans (by decide)⟩
    have u : j ∈ act tK := by rw [act_key]; exact mem_filter.2 ⟨mem_univ _, Nat.div_eq_of_lt i3⟩
    have e := Option.some.inj (hi.symm.trans (hl j u))
    have e' : x.party = j := e ▸ (fl j u).1
    rw [e']; exact ⟨u, e⟩
  let r (n) := heard tK (at' tK n) (B n) ν (ridOf tK ν h (keyTask (y 0))) (if n = 0 then some Fin.val else none)
  have rid1 : ridOf tK ν h (keyTask (y 0)) = List.ofFn rid :=
    congrArg List.ofFn ((congrArg (Run.Ideal.mark rid) ((code2_of (by decide) (by decide)).trans (Run.Ideal.code_key_rid _))).trans Run.Ideal.mark_zero)
  have ok := ok₁ r (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (by
    funext i; simp only [r, heard, rid1]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  set S₁ : Sc := ⟨g, tK, T, B, wd, key, κ, _, fun _ => 4, A, q, p, r, [], 3, 4, _, v⟩
  have F : Fit (S := S₁) ν (keyTask (y 0)) Fin.val Fin.val L := ⟨ok, .inl rfl, fun i => by
      simp only [ν]; split_ifs with u; exacts [(fl i u).2.2.2.2.2.2.2.2.2.2.1, List.length_replicate],
    Fin.val_injective.injOn, fun j u n _ => hears_key j u n, fun _ => rfl,
    fun l r p m e y z a b c d e' mk s => M.make l r p m e y z a b c d (e'.trans rid1) mk s, M.next⟩
  let name := dgOf tK ν B h (keyTask (y 0)) 27
  have rd1 : ridOf tK ν h (keyTask (y 0)) = dgm rid 0 := rid1.trans (congrArg List.ofFn Run.Ideal.mark_zero.symm)
  have nm : name = r₀.name := dg_dgm rd1 27
  let E₁ : Seen := ⟨0, keyTask (y 0), true, fun _ => true, r₀, r₀, 26⟩
  let f₁ := chain rid 0 (encode (label "rid" :: (keyTask (y 0) ++ (tK.partyList ++ tK.receiverList).map ν))) fun n => commonOf tK (at' tK n) (B n) ν
  let K₁ (x : Bytes) : Prop := Tag rid 200 210 f₃ x ∨ Tag rid 0 100 f₁ x
  obtain ⟨w₄, m₄, ⟨-, b₄, A₄, -, q₄⟩, ⟨d₄, g₄, y₄⟩, e₄, s₄, l₄, rm₄, rc₄, rc₄'⟩ := run_all (ct := fun j i => ((lk j).sent i).1) F (N := 27)
    (X := fun n D w m => (∃ d, Rch tab d (w, m) ∧ Lay rid E₁ S₁ Fin.val K₁ d₃ n D d) ∧ w.pk = pk ∧ w.committees = w₂.committees ∧ w.links.length = 3 ∧ 24 ≤ L.room m ∧
      (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧ ∀ j ∈ act tK, 27 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j)
    (fun n D j w m y w' m' l' hj u hD ⟨⟨d, a0, a1⟩, a2, a3, a4, a5, a6, a7⟩ mv kp b2 b3 b4 b5 wt rd => ⟨Lay.step sd (.inl rfl) F.nonce F.apart rd1 rfl
      (by rw [y₃.disk]; nofun) rfl ((if_pos rfl).mpr ⟨rfl, rfl, ρ₀, T₀⟩) ⟨.inr ⟨0, le_rfl, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_key_rid _)⟩, .inl k2, .inl k3,
        .inr (tag_view (by omega) (by have : n < 27 := u; omega))⟩ hj u hD a0 a1 mv fun _ e => long rd wt.1 (a := tK.partyList) (by
        rw [Link.fields, if_pos wt.2.2.2.2.1, wt.2.2.2.1, wt.2.1, show n = 26 from e]; rfl) sort0 ((mem_sort _).2 (show j ∈ Tri.members 0 from act_key ▸ hj)), b2.trans a2, b3.trans a3, by simp [b4, a4],
      by have := kp.1; omega, fun x m => by
        rw [b5] at m; rcases List.mem_append.1 m with m | m
        · split_ifs at m with c
          · rw [List.mem_singleton.1 m]; exact ⟨congrArg (dgOf tK ν B h _) c, rfl⟩
          · cases m
        · exact a6 x m, fun i hi c => by
        by_cases e : i = j
        · subst e; rw [lvl_self] at c; rw [b5, if_pos (show n + 1 = passAt S₁.t + S₁.sto from le_antisymm u c)]; exact ⟨_, List.mem_cons_self, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨⟨d, a0, a1⟩, a2, a3, a4, a5, a6, a7⟩ => ⟨⟨d, a0, a1.skip u⟩, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e; have : 27 ≤ n := u.resolve_left (not_not.2 hi); unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨⟨d, a0, a1⟩, a2, a3, a4, a5, a6, a7⟩ => ⟨⟨d, a0, a1.congr fun j _ => lv_next n j⟩, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨_, m₃, mid_start ok (a := Fin.val) c₃ (fun j u => on0 j (act_key ▸ u)) (fun j u => ⟨lk j, hl j u, fl j u, (if_pos u).symm⟩)
      ⟨fun i u => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := ls) (p := fun x => decide (x.party = i ∧ ν i = x.nonce))).2
          ⟨_, List.mem_of_getElem? (hl i u), decide_eq_true ⟨(fl i u).1, if_pos u⟩⟩)
        have a := List.find?_some hx
        obtain rfl : x = lk i := (of_decide_eq_true a).1 ▸ (seats x (List.mem_of_find?_eq_some hx)).2
        exact ⟨_, hx, (fl i u).2.2.2.2.1.trans (zero_add _), (fl i u).2.2.2.2.2.2.2.2.2.2.2.2⟩,
        fun x m => (seats x m).1⟩ rfl rfl rfl nofun nofun,
      ⟨d₃, g₃, fun x m => .inl (y₃.seen x m), fun j u => ⟨τ₁ j, by rw [tr₃, List.nil_append, List.getElem?_map, on0 j (act_key ▸ u)]; rfl,
        rfl, rfl, rfl, rfl, nofun, rfl, rfl, rfl, (if_pos rfl).mpr ⟨rfl, nofun⟩⟩, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, fun _ => .inl, fun j _ _ c => by
          simp [Sc.lv, lvl] at c⟩, rfl, rfl, n₃, by have := k₁.1; have := k₂.1; have := k₃.1; omega, nofun, fun j _ c => by simp [lvl] at c⟩
  have lv₄ (j) : S₁.lv 27 ∅ j = 27 := rfl
  have done₄ (j) (u : j ∈ act tK) : (L.core m₄).1.committed.length = 1 ∧ (∀ x ∈ (L.core m₄).1.committed, x.1.1 = tK) ∧ (j, key, v j) ∈ (L.core m₄).2.stored := by
    have := (q₄ j u).1
    rw [lv₄] at this
    revert this; rcases A₄ j with c | c <;> intro this
    · exact absurd this.1 (show ¬ 27 < 23 by decide)
    · rw [this.2.1]; exact ⟨rfl, fun x m => by rw [List.mem_singleton.1 m]; rfl, this.2.2.1 le_rfl⟩
  have u0 : st 0 ∈ act tK := by rw [act_key]; decide
  have all (j : Sit) : j ∈ act (tH key) := act_hand key ▸ mem_univ j
  let parts := handTask (y 0) r₀.name (y 1) (MoulinMajority.Approvals.keyOf g h key.rho key.t)
  let jn (j : Sit) : Bool := decide (j ∈ Tri.members 1)
  let τ₂ (j : Sit) : Trace Tri := ⟨j, parts, r₀, y 1, false, jn j, 0, [], true⟩
  have disk₄ : ∀ e ∈ d₄.disk, e.2 = r₀ := fun e m => (y₄.disk e m).elim (by rw [y₃.disk]; nofun) (·.1)
  have has₄ (j) (u : j ∈ Tri.members 0) : (j, r₀) ∈ d₄.disk := y₄.full j (act_key ▸ u) rfl (by rw [lv₄]; exact Nat.lt_succ_self 26)
  have ce : Takes' g h (r₀, σ₀) := ⟨⟨hashOf_length .., List.length_ofFn, .inl rfl⟩, verifies g' _ _⟩
  have other (j : Sit) (u : ¬ jn j) : j ∈ Tri.members 0 := by revert u; simp only [jn]; revert j; decide
  let z := (L.core m₄).1
  let s := (L.core m₄).2
  have tasks : ∀ a ∈ z.runs, a.transcript.task = tK := fun a m => (b₄.tasks a m).elim id id
  have z3 : z.runs.length = 3 := b₄.len
  have fin (j : Sit) : (List.finRange 6)[j.val]? = some j := by
    rw [List.getElem?_eq_getElem (by simp; exact j.2), List.getElem_finRange]; rfl
  obtain ⟨ls', m₅, ⟨d₅, g₅, y₅, tr₅, sp₅⟩, c₅, -, n₅, fr'⟩ := start_all (L := L) (t := tH key) (parts := parts) (s := s)
    (X := fun D w m => ∃ d, Rch tab d (w, m) ∧ Kept' K₁ ρs d₄.disk d ∧ d.traces = d₄.traces ++ D.map τ₂ ∧ ∀ j ∈ D, ∃ p, (j, ⟨j, jn j, r₀, y 1, p⟩) ∈ d.spent)
    ⟨by show Tri.members 0 ⊆ Tri.members key.committee; rw [home], ⟨st 0, show _ ∈ Tri.members 0 by decide⟩, show 3 ≤ #(Tri.members 0) by decide, by rw [home]; decide, rfl,
      ⟨st 3, by decide⟩⟩ (fun D j _ _ _ _ _ _ ⟨d, a, b, c, e⟩ t => by
      obtain ⟨d', a', b', c', p, e'⟩ := gate_hand sd (r₀ := r₀) (jn := jn j) rfl rfl ne (title ky) (labels ky) ce ⟨.inl k0, .inl k1, .inl k2, .inl k3, .inl k4⟩ a b disk₄
        (decide_eq_decide.2 (joins ne j)) (fun u => has₄ j (other j u)) t
      refine ⟨d', a', b', by rw [c', c, List.map_append, List.append_assoc]; rfl, fun i m => ?_⟩
      rcases List.mem_append.1 m with m | m
      exacts [(e i m).imp fun _ v => e' ▸ List.mem_cons_of_mem _ v, List.mem_singleton.1 m ▸ ⟨p, e' ▸ List.mem_cons_self⟩]) (fun j => by
      simp only [State.share]; split_ifs with u
      · rw [Option.isSome_map]; exact List.find?_isSome.2 ⟨_, (done₄ j (act_key ▸ (u : j ∈ Tri.members 0))).2.2, by simp⟩
      · rfl) rfl (List.finRange 6) [] w₄ m₄ z
    ⟨d₄, g₄, ⟨y₄.seen, y₄.same.1.trans y₃.rosters, rfl, y₄.same.2.1.trans y₃.grants⟩, by simp, nofun⟩ rfl
    (fun j => ⟨both _ e₄ s₄, .inr ⟨r₀.name, key, List.length_ofFn, home, nm ▸ rc₄, by
      by_cases u : j ∈ Tri.members 0
      exacts [(rc₄' j (act_key ▸ u) le_rfl).imp fun _ v => ⟨v.1, fun _ => v.2⟩, (rc₄' _ u0 le_rfl).imp fun _ v => ⟨v.1, (u · |>.elim)⟩], by rw [e₄], rfl⟩⟩)
    (by rw [(cost key).2]; exact rm₄) (by rw [z3]; decide) (fun j _ => all j) (fun j u l => by rw [lead rfl l] at u; revert u; decide)
    (fun _ _ _ a m => by rw [tasks a m]; simp [Task.cap])
  choose lk' hl' fl' using fun j : Sit => fr' j j (fin j)
  let ν' (j : Sit) : Bytes := (lk' j).nonce
  let w₅ : Wires Tri := { w₄ with links := w₄.links ++ ls' }
  have at₅ (j : Sit) : w₅.links[3 + j.val]? = some (lk' j) := by
    rw [List.getElem?_append_right (by omega), l₄, Nat.add_sub_cancel_left]; exact hl' j
  choose mt hm using fun i : Sit => Option.isSome_iff_exists.1 ((List.find?_isSome (xs := w₅.links) (p := fun x => decide (x.party = i ∧ ν' i = x.nonce))).2
    ⟨_, List.mem_of_getElem? (at₅ i), decide_eq_true ⟨(fl' i).1, rfl⟩⟩)
  let r' (n) := heard (tH key) (at' (tH key) n) (handB key v n) ν' (ridOf (tH key) ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  have rid2 : ridOf (tH key) ν' h parts = List.ofFn rid₂ := congrArg (fun c => List.ofFn (Run.Ideal.mark rid c)) (code_hand _)
  let S₂ := handSc g key v r' z.committed
  have ok₂ : S₂.Ok := hand_ok g v (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (done₄ _ u0).1
    (List.lookup_eq_none_iff.2 fun x m => by simpa using fun e : S₂.I = x.1 => nomatch (e ▸ (done₄ _ u0).2.1 x m : S₂.I.1 = tK))
  have F₂ : Fit (S := S₂) ν' parts (fun i => (mt i).first) (fun j => 3 + j.val) L := ⟨ok₂, .inr ⟨key, home, rfl⟩, fun i => (fl' i).2.2.2.2.2.2.2.2.2.2.1,
    fun i _ j _ e => Fin.ext (by simpa using e), fun j _ n u => hears_hand key j n u, fun _ => rfl,
    fun l r p m e y z a b _ d e' mk s => M.hand l key r p m e y z a b d (e'.trans rid2) mk (by
      rw [show (if l.n = passAt S₂.t then S₂.wd l.party else 0) = 0 by split_ifs <;> rfl] at s; exact s), M.next⟩
  let key' : KeyInfo := { key with runNo := 1, committee := 1 }
  let E₂ : Seen := ⟨100, parts, false, jn, r₀, r₁, 5⟩
  let f₂ := chain rid 100 (encode (label "rid" :: (parts ++ ((tH key).partyList ++ (tH key).receiverList).map ν'))) fun n => commonOf (tH key) (at' (tH key) n) (handB key v n) ν'
  let K₂ (x : Bytes) : Prop := K₁ x ∨ Tag rid 100 200 f₂ x
  have t3 : d₄.traces.length = 3 := by rw [y₄.same.2.2.2.1, tr₃]; rfl
  let name' := dgOf (tH key) ν' (handB key v) h parts 6
  obtain ⟨w₆, m₆, ⟨-, b₆, A₆, -, q₆⟩, ⟨d₆, g₆, y₆⟩, o₆, k₆, n₆⟩ := run_all (ct := fun j i => ((lk' j).sent i).1) F₂ (N := 6)
    (X := fun n D w m => (∃ d, Rch tab d (w, m) ∧ Lay rid E₂ S₂ (fun j => 3 + j.val) K₂ d₅ n D d) ∧ (∀ c < 3, w.links[c]? = w₄.links[c]?) ∧ w₄.stored ⊆ w.stored ∧
      ∀ j ∉ Tri.members 0, 6 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j ∧ x.2.1 = name' ∧ x.2.2.1 = key')
    (fun n D j w m y w' m' l' hj u hD ⟨⟨d, a0, a1⟩, a2, a3, a7⟩ mv kp b2 b3 b4 b5 wt rd => ⟨Lay.step sd (.inr ⟨key, home, rfl⟩) F₂.nonce F₂.apart rid2 rfl
      (fun e m => by rw [disk₄ e (y₅.disk ▸ m)]; exact ne) rfl ((if_neg Bool.false_ne_true).mpr ⟨rfl, rfl, rfl⟩)
      ⟨.inr ⟨100, le_rfl, by omega, rfl, code_hand _⟩, .inl (.inl k2), .inl (.inl k3), .inr (tag_view (by omega) (by
        have : n < 3 + if j ∈ Tri.members 0 then 2 else 3 := u; split_ifs at this <;> omega))⟩ hj u hD a0 a1 mv fun a e => long rd wt.1 (a := (tH key).receiverList) (by
        rw [Link.fields, if_pos wt.2.2.2.2.1, wt.2.2.2.1, wt.2.1, show n = 5 from e]; rfl) sort1 ((mem_sort _).2 (of_decide_eq_true a)),
      fun c v => by rw [b4, List.getElem?_set_ne (by omega)]; exact a2 c v, fun _ m => b5 ▸ List.mem_append_right _ (a3 m), fun i hi c => by
        by_cases e : i = j
        · subst e
          have u : n < 3 + if i ∈ Tri.members 0 then 2 else 3 := u
          rw [lvl_self] at c; rw [if_neg hi] at u
          obtain rfl : n = 5 := by omega
          rw [b5, if_pos (show 5 + 1 = passAt S₂.t + S₂.sto from rfl)]; exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨⟨d, a0, a1⟩, a2, a3, a7⟩ => ⟨⟨d, a0, a1.skip u⟩, a2, a3, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e
        have : 3 + (if i ∈ Tri.members 0 then 2 else 3) ≤ n := u.resolve_left (not_not.2 (all i))
        rw [if_neg hi] at this; unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨⟨d, a0, a1⟩, a2, a3, a7⟩ => ⟨⟨d, a0, a1.congr fun j _ => lv_next n j⟩, a2, a3, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨w₅, m₅, mid_start ok₂ (a := Fin.val) c₅ (fun j _ => fin j) (fun j _ => ⟨lk' j, at₅ j, fl' j, rfl⟩)
      ⟨fun i _ => ⟨_, hm i, rfl, (fl' i).2.2.2.2.2.2.2.2.2.2.2.2⟩, fun x _ => all _⟩ b₄.tables rfl (by rw [z3]; rfl) tasks
      ⟨fun y m _ => ⟨(b₄.recs y m).1, (b₄.recs y m).2.1⟩, fun j u => (done₄ j (act_key ▸ u)).2.2⟩,
      ⟨d₅, g₅, fun x m => .inl (y₅.seen x m), fun j _ => ⟨τ₂ j, by
          rw [tr₅, List.getElem?_append_right (by omega), t3, Nat.add_sub_cancel_left]
          exact List.getElem?_map.trans (congrArg (Option.map τ₂) (fin j)),
        rfl, rfl, rfl, rfl, nofun, rfl, rfl, rfl, (if_neg Bool.false_ne_true).mpr rfl⟩, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, fun _ => .inl, fun j _ _ c => by
          simp [Sc.lv, lvl] at c⟩, fun c v => List.getElem?_append_left (by omega), fun _ => id, fun j _ c => by simp [lvl] at c⟩
  have hh : Wit.hashAt kit tab = h := funext M.hash
  have rs : d₆.committees = ρs := y₆.same.1.trans y₅.rosters
  refine ⟨Tri, kit, tab, d₆, _, 0, 1, key.keyNo, r₀, r₁, machine2.1, M.fair, g₆, hh ▸ clean y₆.seen, by decide, ⟨st 0, by decide⟩, ⟨st 3, by decide⟩, injective_id, rfl, rfl, rfl, rfl,
    fun j u => ?_, fun j u => ?_, fun j _ => ?_⟩
  · have u := (mem_sdiff.1 u).1
    obtain ⟨l, hl, W, -⟩ := (q₆ j (all j)).2
    exact ⟨⟨y₆.same.2.2.2.2 (y₅.disk ▸ has₄ j u), by rw [rs, (mem_filter.1 u).2]; simp [ρs, r₀], _, M.core m₆ ▸ b₆.recs.2 j u, rfl, rfl, rfl, rfl⟩,
      l, List.mem_of_getElem? hl, key, W.1, W.2.1, W.2.2.2.1.trans (by show min 6 (3 + if j ∈ Tri.members 0 then 2 else 3) = 5; rw [if_pos u]; rfl)⟩
  · have u := (mem_sdiff.1 u).1
    have u' : j ∉ Tri.members 0 := by revert u; revert j; decide
    have lv : S₂.lv 6 ∅ j = 6 := by show min 6 (3 + if j ∈ Tri.members 0 then 2 else 3) = 6; rw [if_neg u']; rfl
    have := (q₆ j (all j)).1
    rw [lv] at this
    refine ⟨y₆.full j (all j) (decide_eq_true u) (by rw [lv]; exact Nat.lt_succ_self 5), by rw [rs, (mem_filter.1 u).2]; simp [ρs, r₁], (j, key', S₂.v j), ?_, rfl, rfl, rfl, rfl⟩
    revert this; rcases A₆ j with c | c <;> intro this
    exacts [absurd this.1 (show ¬ 6 < 3 by decide), M.core m₆ ▸ this.2.2.1 le_rfl]
  · obtain ⟨p, m⟩ := sp₅ j (List.mem_finRange j)
    exact ⟨_, y₆.same.2.2.1 ▸ m, rfl, rfl, rfl, decide_eq_true_iff⟩
theorem reshares : Reshares := approved_of Mach.machine2
end MoulinMajority.ByteMove.Hand.NoKeyFile
