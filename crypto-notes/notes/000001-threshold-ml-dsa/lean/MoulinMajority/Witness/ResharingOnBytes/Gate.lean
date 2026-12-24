import MoulinMajority.Witness.ResharingOnBytes.BLow
import MoulinMajority.Witness.SigningOnBytes.Here
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Approvals MoulinMajority.ByteMove.Run.Gate
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.OnBytes (walk_of still_answer)
open MoulinMajority.ByteMove.Run.Ideal (code decode_short label_ne)
open MoulinMajority.ByteMove.Run.Sign (path_map)

variable (rid : Dig)
def code2 (x : Bytes) : Fin 256 := if ∃ l, x = encode (label "cohort" :: l) then 204 + x.reverse.getD 64 0 else code rid x
def table2 (x : Bytes) : Dig := Run.Ideal.mark rid (code2 rid x)
def dgm (n : ℕ) : Bytes := List.ofFn (Run.Ideal.mark rid (.ofNat 256 n))
def viewIn (n : ℕ) (common : Bytes) : Bytes := encode [label "view", dgm rid n, common]
def Tag (lo hi : ℕ) (f : ℕ → Bytes) (x : Bytes) : Prop := ∃ i, lo ≤ i ∧ i < hi ∧ x = f i ∧ code2 rid x = .ofNat 256 i
def chain (c : ℕ) (first : Bytes) (common : ℕ → Bytes) (i : ℕ) : Bytes := if i = c then first else viewIn rid (i - 1) (common (i - 1 - c))
variable {rid}
theorem code2_of {w : String} {l} (u : label w ≠ label "cohort" := by decide) (a : w.length < 100 := by decide) :
    code2 rid (encode (label w :: l)) = code rid (encode (label w :: l)) := if_neg fun ⟨_, e⟩ => label_ne e u a
theorem code_viewIn (n common) : code2 rid (viewIn rid n common) = .ofNat 256 (n + 1) := by
  rw [viewIn, code2_of, dgm, Run.Ideal.code_view]; ext; simp [Fin.val_add]
theorem code_roster (pk ρ) : code2 rid (encode [label "cohort", rosterOf pk ρ]) = 204 + .ofNat 256 ρ := by
  rw [code2, if_pos ⟨_, rfl⟩]
  simp [encode_cons, encode_nil, rosterOf, zeros, ← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append]
theorem code_hand (l) : code2 rid (encode (label "rid" :: version :: [3] :: l)) = 100 := by
  rw [code2_of, code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg, if_pos ⟨_, rfl⟩]
  rintro ⟨_, e⟩
  have := (encode_head (by decide) (by decide) (encode_head (by decide) (by decide) (encode_head (label_short (by decide)) (label_short (by decide)) e).2).2).1
  simp at this
theorem view_dgm (n common) : hashOf (table2 rid) "view" [dgm rid n, common] = dgm rid (n + 1) :=
  congrArg (fun c => List.ofFn (Run.Ideal.mark rid c)) (code_viewIn n common)
theorem dg_dgm {t ν B parts c} (e : ridOf t ν (table2 rid) parts = dgm rid c) : ∀ n, dgOf t ν B (table2 rid) parts n = dgm rid (c + n)
  | 0 => e
  | n + 1 => by rw [dgOf, dg_dgm e n, view_dgm]; rfl
theorem tag_view {lo hi c first common n} (a : lo ≤ c + n + 1) (b : c + n + 1 < hi) :
    Tag rid lo hi (chain rid c first common) (viewIn rid (c + n) (common n)) := ⟨c + n + 1, a, b, by rw [chain, if_neg (by omega)]; simp, code_viewIn ..⟩
theorem clean {f₁ f₂ f₃ : ℕ → Bytes} {l : List Bytes} (u : ∀ x ∈ l, (Tag rid 200 210 f₃ x ∨ Tag rid 0 100 f₁ x) ∨ Tag rid 100 200 f₂ x) :
    ¬ Clash (table2 rid) l := by
  rintro ⟨a, m, b, m', ne, e⟩
  have e := Run.Ideal.mark_inj e
  rcases u a m with (⟨i, a1, a2, a3, a4⟩ | ⟨i, a1, a2, a3, a4⟩) | ⟨i, a1, a2, a3, a4⟩ <;>
    rcases u b m' with (⟨j, b1, b2, b3, b4⟩ | ⟨j, b1, b2, b3, b4⟩) | ⟨j, b1, b2, b3, b4⟩ <;>
    have := congrArg Fin.val (a4.symm.trans (e.trans b4)) <;> simp only [Fin.val_ofNat] at this <;>
    first | omega | exact ne (by rw [a3, b3, show i = j by omega])

variable {o : Oracles} {h : Bytes → Dig} (L : Low2 Below o h) (tab : Wit.Tab kit)
abbrev Z := Wires Tri × Below
def Mv (x : ByteMove Tri) (z : Z) (y : x.Reply) (z' : Z) : Prop := Run.OnBytes.Still (z.1.answer kit x) ∧ L.Makes x z y z'
theorem mv_of {x z y z'} (m : L.Makes x z y z') (p : Run.OnBytes.Plainly x := by trivial) : Mv L x z y z' := ⟨still_answer kit x p _, m⟩
def Rch (d : Hosts Tri) (z : Z) : Prop := Wit.Gated kit tab (d, (z.1, z.2.1), z.2.2)
variable {L tab} (sd : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (Wit.handler kit q m))).support) {d d' : Hosts Tri} {z z' : Z} {K : Bytes → Prop} {y : Bytes} {j : Sit}
include sd
theorem Rch.step (r : Rch tab d z) (x : Call Tri) {y} (t : Approvals.Path (Mk o h (Mv L)) (Approvals.answer kit x d) z (y, d') z') : Rch tab d' z' := by
  have mv {x z y z'} (m : Mv L x z y z') : Wit.Answers kit tab ((z.1, z.2.1), z.2.2) x y ((z'.1, z'.2.1), z'.2.2) :=
    Wit.answers_of_walk kit tab ((z.1, z.2.1), z.2.2) x y z'.1 z'.2 (walk_of sd m.1 m.2)
  refine Wit.Gated.step (z := (d, (z.1, z.2.1), z.2.2)) (z' := (d', (z'.1, z'.2.1), z'.2.2)) x r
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
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (p := Approvals.act kit (.committee ρ data)) (d := d) (z := z) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some [] ∧ z₁ = z' ∧ Kept' K ((ρ, hashOf h "cohort" [data]) :: ρs) disk d' ∧ d'.traces = d.traces) fun u => by
      simp only [Approvals.act, wq_bind, wq_pass, wq_hashed, wq_modify, wq_pure, id] at u
      exact u _ _ (mv_of L m) ⟨rfl, rfl, ⟨fun a m => (List.mem_cons.1 m).elim (· ▸ k) (e.seen a), congrArg (_ :: ·) e.rosters, e.disk, e.grants⟩, rfl⟩
  exact ⟨d', r.step sd (.inr (.committee ρ data)) t, v⟩
theorem gate_key {data b} (e : y = hashOf h "cohort" [data]) (k : K (encode [label "cohort", data])) (r : Rch tab d z) (s : Kept' K ρs [] d)
    (hm : (Tri.committee j, y) ∈ ρs) (m : L.Makes (.start j (encode (keyTask y))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K ρs [] d' ∧
      d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] := by
  obtain ⟨_, d₁, z₁, t, rfl, rfl, t1, t4, t5, t2, t3⟩ := can (o := o) (h := h) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.key j data).answer kit)
    (Φ := fun a d₁ z₁ => a = some () ∧ z₁ = z ∧ (∀ a ∈ d₁.seen, K a) ∧ d₁.committees = ρs ∧ d₁.disk = [] ∧ d₁.traces = d.traces ∧
      d₁.grants = [⟨j, true, ⟨[], [], 0, 0, []⟩, y, True⟩]) fun v => by
      simp only [OperatorCall.answer, wq_bind, wq_hashed, wq_get, wq_need, wq_modify] at v
      exact v.1 (by simp [Hosts.read, Hosts.saw, s.disk]) ⟨trivial, trivial, fun a m => (List.mem_cons.1 m).elim (· ▸ k) (s.seen a), s.rosters, s.disk, rfl,
        by simp [Hosts.saw, s.grants, e]⟩
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := Approvals.act kit (.start j (encode (keyTask y)))) (d := d₁) (z := z₁) (o := o) (h := h) (M := Mv L)
    (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K ρs [] d' ∧ d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩]) fun v => by
      simp only [Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [keyTask, t4, t3, kit, id] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, hm, and_self, decide_true, List.find?_cons_of_pos, if_true,
        Option.map_some, not_true_eq_false, wq_bind, wq_need, wq_pass, wq_modify, wq_pure, id] at v
      exact v.1 (.inr ⟨_, rfl, trivial⟩) _ _ (mv_of L m) ⟨rfl, rfl, ⟨t1, t4, t5, by simp [t3]⟩, by rw [t2]⟩
  exact ⟨d', (r.step sd (.inl (.key j data)) t).step sd (.inr (.start ..)) t', v⟩
theorem gate_hand {r₀ : Report} {old new y' b σ} (e : r₀.committee = hashOf h "cohort" [old]) (e' : y' = hashOf h "cohort" [new]) (ne : r₀.committee ≠ y')
    (ti : titleOf old = titleOf new) (la : labelOf old ≠ labelOf new) (ce : Takes' o h (r₀, σ))
    (k : K (encode [label "cohort", old]) ∧ K (encode [label "cohort", new]) ∧ K (keyIn o h r₀) ∧ K (imageIn o r₀) ∧ K (holdsIn r₀))
    (r : Rch tab d z) (s : Kept' K ρs disk d) (a : ∀ e ∈ disk, e.2 = r₀) {jn : Bool} (hj : decide ((Tri.committee j, y') ∈ ρs) = jn) (a' : ¬ jn → (j, r₀) ∈ disk)
    (m : L.Makes (.start j (encode (handTask r₀.committee r₀.name y' (Approvals.keyOf o h r₀.rho r₀.t)))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K ρs disk d' ∧
      d'.traces = d.traces ++ [⟨j, handTask r₀.committee r₀.name y' (Approvals.keyOf o h r₀.rho r₀.t), r₀, y', false, jn, 0, [], true⟩] ∧
      ∃ p, d'.spent = (j, ⟨j, jn, r₀, y', p⟩) :: d.spent := by
  have rd (d : Hosts Tri) (u : d.disk = disk) (v : ¬ jn) : d.read kit j r₀.committee = some (j, r₀) := by
    rcases c : d.read kit j r₀.committee with _ | x
    · exact (read_none c _ (u ▸ a' v) ⟨rfl, rfl⟩).elim
    · obtain ⟨b1, b2, -⟩ := read_some c; rw [← a x (u ▸ b1), ← show x.1 = j from b2]
  have free (d : Hosts Tri) (u : d.disk = disk) : d.read kit j y' = none :=
    List.find?_eq_none.2 fun x m c => ne ((a x (u ▸ m)) ▸ (of_decide_eq_true c).2)
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  obtain ⟨_, d₁, z₁, t, rfl, rfl, t1, t4, t5, t2, t6, t3⟩ := can (o := o) (h := h) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.reshare j jn (r₀, σ) old new 1).answer kit)
    (Φ := fun a d₁ z₁ => a = some () ∧ z₁ = z ∧ (∀ a ∈ d₁.seen, K a) ∧ d₁.committees = ρs ∧ d₁.disk = disk ∧ d₁.traces = d.traces ∧ d₁.spent = d.spent ∧
      d₁.grants = [⟨j, jn, r₀, y', labelOf old ≠ labelOf new⟩]) fun v => by
      simp only [OperatorCall.answer, wq_bind, wq_hashed, wq_certified, wq_need, ce, decide_true, saw_saw, ← e, ← e'] at v
      replace v := v.1 ⟨trivial, trivial, ti⟩
      cases jn
      · simp only [Bool.false_eq_true, if_false, wq_bind, wq_map] at v
        rw [own_iff (e := (j, r₀)) (r := r₀) (by exact rd _ s.disk (by simp)) rfl ce.1] at v
        simp only [Option.map_some, wq_modify] at v
        exact v ⟨trivial, trivial, by simpa [Hosts.saw, k1, k2, k3, k4, k5] using s.seen, s.rosters, s.disk, rfl, rfl, by simp [Hosts.saw, s.grants]⟩
      · simp only [if_true, wq_bind, wq_get, wq_need] at v
        replace v := v.1 (free _ s.disk)
        simp only [Hosts.saw, s.grants, List.find?_nil, wq_bind, wq_pure, wq_modify] at v
        exact v ⟨trivial, trivial, by simpa [k1, k2, k5] using s.seen, s.rosters, s.disk, trivial, trivial, rfl⟩
  have dc : decodeParts (encode (handTask r₀.committee r₀.name y' (Approvals.keyOf o h r₀.rho r₀.t))) = some _ := decode_short (by simp [handTask]) (by
    simp only [handTask, List.forall_mem_cons, ce.1.1, ce.1.2.1, e', Approvals.keyOf, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, rfl, v⟩ := can (p := Approvals.act kit (.start j (encode (handTask r₀.committee r₀.name y' (Approvals.keyOf o h r₀.rho r₀.t))))) (d := d₁) (z := z₁)
    (o := o) (h := h) (M := Mv L) (Φ := fun a d' z₁ => a = some b ∧ z₁ = z' ∧ Kept' K ρs disk d' ∧
      d'.traces = d.traces ++ [⟨j, handTask r₀.committee r₀.name y' (Approvals.keyOf o h r₀.rho r₀.t), r₀, y', false, jn, 0, [], true⟩] ∧
      ∃ p, d'.spent = (j, ⟨j, jn, r₀, y', p⟩) :: d.spent) fun v => by
      have rr : (if jn = true then some r₀ else Option.map (·.2) (Option.filter (fun x => decide (x.1 = j)) (d₁.read kit j r₀.committee))) = some r₀ := by
        split_ifs with c; exacts [rfl, by rw [rd _ t5 c]; simp]
      simp only [Approvals.act, starting, wq_bind, wq_get, dc] at v
      simp only [handTask, t4, t3, show kit.host j = j from rfl] at v
      simp only [Fin.reduceEq, or_false, if_false, ne_eq, not_false_eq_true, true_and, List.headD_cons, if_true, hj, and_self, decide_true,
        List.find?_cons_of_pos, Option.map_some, rr, decide_false, wq_bind, wq_need, wq_keyHash, wq_pass, wq_modify, wq_pure, id] at v
      exact (v.1 (.inr ⟨_, rfl, la⟩)).1 rfl _ _ (mv_of L m) ⟨rfl, rfl, ⟨by simpa [Hosts.saw, k3, k4] using t1, t4, t5, by simp [Hosts.saw, t3]⟩,
        by rw [← t2]; rfl, _, by rw [← t6]; rfl⟩
  exact ⟨d', (r.step sd (.inl (.reshare j jn (r₀, σ) old new 1)) t).step sd (.inr (.start ..)) t', v⟩
theorem gate_reply {c τ a b} (r : Rch tab d z) (e : d.traces[c]? = some τ) (lv : τ.live) (free : τ.stores → d.read kit (kit.host τ.party) τ.new = none)
    (m : L.Makes (.reply c a b) z (some y) z') :
    Rch tab (Wit.Pass.Held.replied o h d c τ a b (τ.stores ∧ ∃ x ∈ some y, 1 < x.length)) z' := by
  obtain ⟨_, d', _, t, rfl, rfl, rfl⟩ := can (p := Approvals.act kit (.reply c a b)) (d := d) (z := z) (o := o) (h := h) (M := Mv L) (Φ := fun x d' z₁ => x = some y ∧
    d' = Wit.Pass.Held.replied o h d c τ a b (τ.stores ∧ ∃ x ∈ some y, 1 < x.length) ∧ z₁ = z')
    fun v => (respond_iff e lv free).1 v _ _ (mv_of L m) ⟨rfl, rfl, rfl⟩
  exact r.step sd (.inr (.reply c a b)) t
end MoulinMajority.ByteMove.Hand
