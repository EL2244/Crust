import MoulinMajority.Witness.OnBytes.RunBytesLap
import MoulinMajority.Witness.OnBytes.RunIdealStart
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteMove.Run
open Moulin.Proof.Box (Ora)
variable {σ α β : Type} (o : (z : Ora) → z.Ans) (h : Bytes → Dig) (mv : (x : ByteMove Tri) → σ → x.Reply → σ → Prop)

def Below : (x : ByteMove Tri) → σ → x.Reply → σ → Prop
  | .ora z, s, y, s' => y = o z ∧ s' = s
  | .fn (.hash x), s, y, s' => y = h x ∧ s' = s
  | x, s, y, s' => mv x s y s'
def Way {Q : Type} {R : Q → Type} (act : (x : Q) → σ → R x → σ → Prop) : Prog Q R β → σ → β → σ → Prop
  | .ret a, z, b, z' => b = a ∧ z' = z
  | .draw .., _, _, _ => False
  | .ask x f, z, b, z' => ∃ y z₁, act x z y z₁ ∧ Way act (f y) z₁ b z'
theorem way_bind {Q : Type} {R : Q → Type} {act : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {z b z'} :
    Way act (p >>= f) z b z' ↔ ∃ a z₁, Way act p z a z₁ ∧ Way act (f a) z₁ b z' := by
  induction p generalizing z with
  | ret a => exact ⟨fun u => ⟨a, z, ⟨rfl, rfl⟩, u⟩, fun ⟨_, _, ⟨e, e'⟩, u⟩ => by subst e e'; exact u⟩
  | draw p g ih => exact ⟨False.elim, fun ⟨_, _, u, _⟩ => u⟩
  | ask x g ih => exact ⟨fun ⟨y, z₀, t, u⟩ => let ⟨a, z₁, v, w⟩ := (ih y).1 u; ⟨a, z₁, ⟨y, z₀, t, v⟩, w⟩,
      fun ⟨a, z₁, ⟨y, z₀, t, v⟩, w⟩ => ⟨y, z₀, t, (ih y).2 ⟨a, z₁, v, w⟩⟩⟩
def All (p : D Tri β) (d : Hosts Tri) (z : σ) (P : Option β → Hosts Tri → σ → Prop) : Prop :=
  ∀ r d' z', Way (Below o h mv) (p d) z (r, d') z' → P r d' z'
variable {o h mv} {d : Hosts Tri} {z z' : σ} {P : Option β → Hosts Tri → σ → Prop}
theorem all_ret {r : Option β} {d' : Hosts Tri} {p : D Tri β} (e : p d = .ret (r, d')) : All o h mv p d z P ↔ P r d' z :=
  ⟨fun u => u r d' z (e ▸ ⟨rfl, rfl⟩), fun u r₁ d₁ z₁ v => by rw [e] at v; obtain ⟨e₁, rfl⟩ := v; cases e₁; exact u⟩
theorem all_pure (a : β) : All o h mv (pure a) d z P ↔ P (some a) d z := all_ret rfl
theorem all_failure : All o h mv failure d z P ↔ P none d z := all_ret rfl
theorem all_get {P} : All o h mv get d z P ↔ P (some d) d z := all_ret rfl
theorem all_modify {P} (f : Hosts Tri → Hosts Tri) : All o h mv (modify f) d z P ↔ P (some ⟨⟩) (f d) z := all_ret rfl
theorem all_need {P} (c : Prop) : All o h mv (Approvals.need c) d z P ↔ (c → P (some ()) d z) ∧ (¬ c → P none d z) := by
  unfold Approvals.need; split_ifs with u <;> simp [all_pure, all_failure, u]
theorem all_bind (p : D Tri α) (f : α → D Tri β) : All o h mv (p >>= f) d z P ↔
    All o h mv p d z fun r d₁ z₁ => match r with | some a => All o h mv (f a) d₁ z₁ P | none => P none d₁ z₁ := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  unfold All; rw [e]; simp only [way_bind]
  constructor
  · intro u r d₁ z₁ v; cases r
    · exact u _ _ _ ⟨_, _, v, rfl, rfl⟩
    · exact fun r' d' z' w => u _ _ _ ⟨_, _, v, w⟩
  · rintro u r d' z' ⟨⟨r₁, d₁⟩, z₁, v, w⟩; have := u _ _ _ v; cases r₁
    · obtain ⟨e₁, rfl⟩ := w; cases e₁; exact this
    · exact this _ _ _ w
theorem all_pass (x : ByteMove Tri) (f : x.Reply → Option β) : All o h mv (Approvals.pass x f) d z P ↔ ∀ y z', Below o h mv x z y z' → P (f y) d z' :=
  ⟨fun u y z' v => u _ _ _ ⟨y, z', v, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, v, e, e'⟩ => by cases e; cases e'; exact u _ _ v⟩
theorem all_a (x) {P : Option Mat → Hosts Tri → σ → Prop} : All (β := Mat) o h mv (ora (.a x)) d z P ↔ P (some (o (.a x))) d z :=
  (all_pass _ _).trans ⟨fun u => u _ _ ⟨rfl, rfl⟩, fun u _ _ ⟨a, b⟩ => by subst a b; exact u⟩
theorem all_hashed {P} (w : String) (parts : List Bytes) :
    All o h mv (hashed w parts) d z P ↔ P (some (hashOf h w parts)) (d.saw [encode (label w :: parts)]) z :=
  ⟨fun u => u _ _ _ ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, ⟨a, b⟩, e, e'⟩ => by subst a b; cases e; cases e'; exact u⟩
theorem all_ite {c : Prop} [Decidable c] (p q : D Tri β) : All o h mv (if c then p else q) d z P ↔
    (c → All o h mv p d z P) ∧ (¬ c → All o h mv q d z P) := by split_ifs with u <;> simp [u]
theorem can {p : D Tri β} {Φ : Option β → Hosts Tri → σ → Prop} (u : ¬ All o h mv p d z fun r d' z' => ¬ Φ r d' z') :
    ∃ r d' z', Way (Below o h mv) (p d) z (r, d') z' ∧ Φ r d' z' :=
  by_contra fun n => u fun r d' z' t v => n ⟨r, d', z', t, v⟩

variable (o h mv) in
def Passes (x : Call Tri) (d : Hosts Tri) (z : σ) (d' : Hosts Tri) (z' : σ) : Prop :=
  ∃ y, Way (Below o h mv) (Approvals.answer kit x d) z (y, d') z'
structure Gate (y : Bytes) (cnt : Sit → ℕ) (n : ℕ) (d : Hosts Tri) : Prop where
  rosters : d.committees = [(0, y)]
  disk : ∀ e ∈ d.disk, 26 < cnt e.1
  len : d.traces.length = n
  traces : ∀ (c : ℕ) (τ : Trace Tri), d.traces[c]? = some τ → τ.party.val = c ∧ τ.live ∧ τ.makes ∧ τ.n = cnt τ.party
variable {y : Bytes} {cnt : Sit → ℕ} {n : ℕ}
theorem gate_roster {pk data b} (m : mv (.committee 0 data) z (some b) z') :
    ∃ d', Passes o h mv (.inr (.committee 0 data)) { pk := pk } z d' z' ∧ Gate (hashOf h "cohort" [data]) 0 0 d' := by
  obtain ⟨_, d', _, t, rfl, v⟩ := can (o := o) (h := h) (mv := mv) (p := Approvals.act kit (.committee 0 data)) (d := { pk := pk }) (z := z)
    (Φ := fun _ d' z₁ => z₁ = z' ∧ Gate (hashOf h "cohort" [data]) 0 0 d') fun v => by
      simp only [Approvals.act, all_bind, all_pass, all_hashed, all_modify, all_pure, id] at v
      exact v _ _ m ⟨rfl, rfl, nofun, rfl, nofun⟩
  exact ⟨d', ⟨_, t⟩, v⟩
theorem gate_start {data b} (j : Sit) (e : y = hashOf h "cohort" [data]) (g : Gate y 0 j.val d)
    (m : mv (.start j (encode (keyTask y))) z (some b) z') : ∃ d₁ d', Passes o h mv (.inl (.key j data)) d z d₁ z ∧
      Passes o h mv (.inr (.start j (encode (keyTask y)))) d₁ z d' z' ∧ Gate y 0 (j.val + 1) d' := by
  have s5 : d.disk = [] := List.eq_nil_iff_forall_not_mem.2 fun a u => Nat.not_lt_zero _ (g.disk a u)
  obtain ⟨_, d₁, z₁, t, rfl, t1, l, t3⟩ := can (o := o) (h := h) (mv := mv) (p := (OperatorCall.key j data).answer kit) (d := d) (z := z)
    (Φ := fun _ d₁ z₁ => z₁ = z ∧ Gate y 0 j.val d₁ ∧ ∃ l, d₁.grants = ⟨j, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: l) fun v => by
      simp only [OperatorCall.answer, all_bind, all_hashed, all_get, all_need, all_modify] at v
      exact v.1 (by simp [Hosts.read, Hosts.saw, s5]) ⟨trivial, ⟨g.1, g.2, g.3, g.4⟩, _, by rw [e]⟩
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := Ideal.decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  obtain ⟨_, d', _, t', rfl, v⟩ := can (o := o) (h := h) (mv := mv) (p := Approvals.act kit (.start j (encode (keyTask y)))) (d := d₁) (z := z₁)
    (Φ := fun _ d' z₁ => z₁ = z' ∧ Gate y 0 (j.val + 1) d') fun v => by
      simp only [Approvals.act, starting, all_bind, all_get, dc] at v
      simp only [keyTask, Ideal.home_zero, t1.rosters, t3, kit, id] at v
      simp only [Fin.reduceEq, or_self, false_or, if_false, ne_eq, not_false_eq_true, List.mem_singleton, and_self, decide_true, List.find?_cons_of_pos, if_true,
        Option.map_some, not_true_eq_false, all_bind, all_need, all_pass, all_modify, all_pure, id] at v
      refine v.1 ⟨_, rfl, trivial⟩ _ _ m ⟨rfl, t1.rosters, t1.disk, by simp [t1.len], fun c τ u => ?_⟩
      rcases OnBytes.get_snoc u with q | ⟨q, rfl⟩
      exacts [t1.traces c τ q, ⟨(q.trans t1.len).symm, rfl, rfl, rfl⟩]
  exact ⟨d₁, d', ⟨_, t⟩, ⟨_, t'⟩, v⟩
theorem gate_reply {u v b} (j : Sit) (g : Gate y cnt n d) (hj : j.val < n) (lt : cnt j ≤ 26) (m : mv (.reply j.val u v) z (some b) z') :
    ∃ d', Passes o h mv (.inr (.reply j.val u v)) d z d' z' ∧ Gate y (update cnt j (cnt j + 1)) n d' := by
  obtain ⟨τ, e⟩ : ∃ τ, d.traces[j.val]? = some τ := ⟨_, List.getElem?_eq_getElem (g.len ▸ hj)⟩
  obtain ⟨t1, t2, t3, t4⟩ := g.traces _ τ e
  obtain rfl : τ.party = j := Fin.ext t1
  have free : d.read kit (kit.host τ.party) τ.new = none := List.find?_eq_none.2 fun a ha w => by
    have := g.disk a ha
    rw [show a.1 = τ.party from (of_decide_eq_true w).1] at this; omega
  have next (d' : Hosts Tri) (τ' : Trace Tri) (a1 : d'.committees = d.committees) (a2 : ∀ a ∈ d'.disk, a ∈ d.disk ∨ a.1 = τ.party ∧ τ.n = 26)
      (a3 : d'.traces = d.traces.set τ.party.val τ') (a4 : τ'.party = τ.party ∧ τ'.live = τ.live ∧ τ'.makes = τ.makes ∧ τ'.n = τ.n + 1) :
      Gate y (update cnt τ.party (cnt τ.party + 1)) n d' := by
    refine ⟨a1.trans g.rosters, fun a ha => ?_, by rw [a3, List.length_set, g.len], fun c τ₁ w => ?_⟩
    · by_cases k : a.1 = τ.party
      · rw [k, update_self]
        rcases a2 a ha with w | w
        · have := g.disk a w; rw [k] at this; omega
        · omega
      · rw [update_of_ne k]
        exact (a2 a ha).elim (g.disk a) fun w => (k w.1).elim
    · rw [a3] at w
      by_cases k : c = τ.party.val
      · subst k
        rw [List.getElem?_set_self (g.len ▸ hj)] at w
        cases w
        exact ⟨congrArg _ a4.1, a4.2.1 ▸ t2, a4.2.2.1 ▸ t3, by rw [a4.1, update_self, a4.2.2.2, t4]⟩
      · rw [List.getElem?_set_ne (Ne.symm k)] at w
        obtain ⟨b1, b2⟩ := g.traces c τ₁ w
        rw [update_of_ne fun q => k (b1.symm.trans (congrArg _ q))]; exact ⟨b1, b2⟩
  obtain ⟨_, d', _, t, rfl, w⟩ := can (o := o) (h := h) (mv := mv) (p := Approvals.act kit (.reply τ.party.val u v)) (d := d) (z := z)
    (Φ := fun _ d' z₁ => z₁ = z' ∧ Gate y (update cnt τ.party (cnt τ.party + 1)) n d') fun w => by
      simp only [Approvals.act, respond, all_bind, all_get, e, all_need, free, ne_eq, not_true_eq_false, and_false, if_false] at w
      have w := w.1 t2
      by_cases k : τ.n = 0 <;> simp only [k, if_true, if_false, all_bind, all_hashed, all_pure, all_modify, all_pass, id] at w <;>
        have w := w _ _ m <;> simp only [all_ite, all_bind, Report.keyHash, all_a, all_hashed, all_modify, all_pure] at w
      all_goals
        by_cases s : (τ.joins ∧ τ.n = if τ.makes then 26 else 5) ∧ 1 < b.length
        · refine w.1 (by simpa only [k] using s) ⟨trivial, next _ _ rfl (fun a ha => (List.mem_cons.1 ha).elim (fun q => .inr ⟨congrArg Prod.fst q, ?_⟩) .inl) rfl
            ⟨rfl, rfl, rfl, by simp only [k]⟩⟩
          simpa only [t3, if_true] using s.1.2
        · exact w.2 (by simpa only [k] using s) ⟨trivial, next _ _ rfl (fun _ => .inl) rfl ⟨rfl, rfl, rfl, by simp only [k]⟩⟩
  exact ⟨d', ⟨_, t⟩, w⟩
end MoulinMajority.Counted.Cheaters.Witness
